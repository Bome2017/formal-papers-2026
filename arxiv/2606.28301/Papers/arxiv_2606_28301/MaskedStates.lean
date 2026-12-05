module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masked Diffusion States, Completion Values, and Exact Target Identities

Shared masked-state setup for the VGB family of Markov chains on sequences of length `n` over a
finite vocabulary `V`: masked configurations `Fin n → Option V` (`none` = `[mask]`), full leaf
configurations `Fin n → V`, revealed coordinate sets `R(z)`, depths `k(z)`, compatible completions
`C(z)`, single-site and block reveal/re-mask operators, reference completion masses `M_ref`,
tilted completion masses `U*`, ideal values `V*`, target distribution `π*`, reachable support
`Z_reach`, positive target support `Z_+`, depth-normalization coefficients `s_{k,r}`, and
single-site and block partition/Bellman/target-conditional identities.

## Main declarations

- `Papers.«arxiv-2606.28301».LeafSeq`, `Papers.«arxiv-2606.28301».MaskedState`,
  `Papers.«arxiv-2606.28301».MomentumDir`: canonical carriers for leaves, masked states, and
  momentum directions.
- `Papers.«arxiv-2606.28301».revealSite`, `Papers.«arxiv-2606.28301».remaskSite`,
  `Papers.«arxiv-2606.28301».revealBlock`, `Papers.«arxiv-2606.28301».remaskBlock`: single-site
  and multi-coordinate reveal and re-mask updates with structural injectivity and depth laws.
- `Papers.«arxiv-2606.28301».refMass`, `Papers.«arxiv-2606.28301».tiltedMass`,
  `Papers.«arxiv-2606.28301».idealValue`, `Papers.«arxiv-2606.28301».tiltedTarget`,
  `Papers.«arxiv-2606.28301».reachableStates`, `Papers.«arxiv-2606.28301».posSupport`: reference
  and reward-tilted quantities on compatible completion sets.
- `Papers.«arxiv-2606.28301».aoar_partition_tiltedMass`,
  `Papers.«arxiv-2606.28301».aoar_bellman`,
  `Papers.«arxiv-2606.28301».aoar_exact_target_conditional`: single-site AOAR identities.
- `Papers.«arxiv-2606.28301».balanced_mdm_partition_tiltedMass`,
  `Papers.«arxiv-2606.28301».balanced_mdm_bellman`,
  `Papers.«arxiv-2606.28301».balanced_mdm_exact_conditional`: block-update MDM identities.

## Source correspondence

From `arXiv:2606.28301v1`:
- `main/preliminaries.tex` (`\label{main:sec:preliminaries}`) &
  `appendix/shared_setup_verifier_training.tex` (`\label{app:sec:shared_setup_verifier_training}`):
  `LeafSeq`, `MaskedState`, `revealedSet`, `depth`, `compatCompletions`, `refMass`, `tiltedMass`,
  `normConst`, `idealValue`, `tiltedTarget`, `reachableStates`, `condRefSingle`, `condRefBlock`.
- `appendix/aoar_vgb.tex`:
  - `\label{lem:aoar_partition}`: `aoar_partition_tiltedMass`, `aoar_partition_refMass`,
    `compatCompletions_revealSite_disjoint`, `biUnion_compatCompletions_revealSite`.
  - `\label{prop:aoar_bellman}`: `aoar_bellman`.
  - `\label{prop:aoar_exact_target_conditional}`: `aoar_exact_target_conditional`.
- `appendix/balanced_parallel_mdms.tex`:
  - `\label{lem:balanced_mdm_partition}`: `balanced_mdm_partition_tiltedMass`,
    `balanced_mdm_partition_refMass`, `compatCompletions_revealBlock_disjoint`,
    `biUnion_compatCompletions_revealBlock`.
  - `\label{prop:balanced_mdm_bellman}`: `balanced_mdm_bellman`.
  - `\label{prop:balanced_mdm_exact_conditional}`: `balanced_mdm_exact_conditional`.
  - `\label{eq:balanced_mdm_skr}`, `\label{eq:balanced_mdm_skr_identity}`: `sCoeff`,
    `choose_mul_sCoeff_eq`.
-/

public section

open MeasureTheory Finset

namespace Papers.arxiv_2606_28301

/-! ### Canonical Masked State Spaces and Momentum Directions -/

/-- A fully revealed sequence of length `n` over vocabulary `V`: `Y = V^n`. -/
abbrev LeafSeq (n : ℕ) (V : Type*) : Type _ := Fin n → V

/-- A masked sequence of length `n` over vocabulary `V`: `Z = (V ∪ {[mask]})^n`, where `none`
represents `[mask]` and `some a` represents a revealed token `a : V`. -/
abbrev MaskedState (n : ℕ) (V : Type*) : Type _ := Fin n → Option V

/-- Momentum direction labels `{↓, ↑}` for lifted VGB samplers: `down` enables forward reveal
moves and `up` enables backward re-mask moves. -/
inductive MomentumDir : Type
  | down
  | up
  deriving DecidableEq, Repr

instance : Fintype MomentumDir :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .down else .up
      invFun := fun d ↦ match d with | .down => true | .up => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun d ↦ by cases d <;> rfl }

instance : MeasurableSpace MomentumDir := ⊤

instance : MeasurableSingletonClass MomentumDir where
  measurableSet_singleton _ := trivial

/-- Embeds a full configuration `y : LeafSeq n V` into `MaskedState n V` with all tokens
revealed. -/
def embedLeaf {n : ℕ} {V : Type*} (y : LeafSeq n V) : MaskedState n V :=
  fun i ↦ some (y i)

theorem embedLeaf_def {n : ℕ} {V : Type*} (y : LeafSeq n V) :
    embedLeaf y = fun i ↦ some (y i) := by rfl

@[simp] theorem embedLeaf_apply {n : ℕ} {V : Type*} (y : LeafSeq n V) (i : Fin n) :
    embedLeaf y i = some (y i) := by rfl

theorem embedLeaf_injective {n : ℕ} {V : Type*} :
    Function.Injective (embedLeaf (n := n) (V := V)) := by
  intro y₁ y₂ h
  ext i
  have hi := congrFun h i
  simpa using hi

@[simp] theorem embedLeaf_inj {n : ℕ} {V : Type*} {y₁ y₂ : LeafSeq n V} :
    embedLeaf y₁ = embedLeaf y₂ ↔ y₁ = y₂ :=
  embedLeaf_injective.eq_iff

/-- Predicate asserting that `z : MaskedState n V` is a fully revealed leaf in `Y = V^n`. -/
def isLeaf {n : ℕ} {V : Type*} (z : MaskedState n V) : Prop :=
  ∀ i : Fin n, (z i).isSome

theorem isLeaf_def {n : ℕ} {V : Type*} (z : MaskedState n V) :
    isLeaf z ↔ ∀ i : Fin n, (z i).isSome := by rfl

instance {n : ℕ} {V : Type*} : DecidablePred (isLeaf (n := n) (V := V)) :=
  fun z ↦ inferInstanceAs (Decidable (∀ i : Fin n, Option.isSome (z i)))

@[simp] theorem isLeaf_embedLeaf {n : ℕ} {V : Type*} (y : LeafSeq n V) :
    isLeaf (embedLeaf y) := fun _ ↦ rfl

theorem exists_embedLeaf_of_isLeaf {n : ℕ} {V : Type*} {z : MaskedState n V} (hz : isLeaf z) :
    ∃ y : LeafSeq n V, embedLeaf y = z := by
  refine ⟨fun i ↦ Option.get (z i) (hz i), ?_⟩
  ext i
  simp

/-- Canonical equivalence between the subtype of leaf states and `LeafSeq n V`. -/
noncomputable def leafSubtypeEquiv {n : ℕ} {V : Type*} :
    {z : MaskedState n V // isLeaf z} ≃ LeafSeq n V where
  toFun z := fun i ↦ Option.get (z.1 i) (z.2 i)
  invFun y := ⟨embedLeaf y, isLeaf_embedLeaf y⟩
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext i
    simp

@[simp] theorem leafSubtypeEquiv_apply {n : ℕ} {V : Type*}
    (z : {z : MaskedState n V // isLeaf z}) (i : Fin n) :
    leafSubtypeEquiv z i = Option.get (z.1 i) ((isLeaf_def z.1).mp z.2 i) := by rfl

@[simp] theorem leafSubtypeEquiv_symm_apply {n : ℕ} {V : Type*} (y : LeafSeq n V) :
    leafSubtypeEquiv.symm y = ⟨embedLeaf y, isLeaf_embedLeaf y⟩ := by rfl

/-- The fully masked root state `∅ = ([mask], ..., [mask])`. -/
def rootState (n : ℕ) (V : Type*) : MaskedState n V :=
  fun _ ↦ none

theorem rootState_def (n : ℕ) (V : Type*) :
    rootState n V = fun _ ↦ (none : Option V) := by rfl

@[simp] theorem rootState_apply {n : ℕ} {V : Type*} (i : Fin n) :
    rootState n V i = none := by rfl

/-- Set of revealed coordinates `R(z) = {i ∈ [n] | z_i ≠ [mask]}`. -/
def revealedSet {n : ℕ} {V : Type*} (z : MaskedState n V) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (z i).isSome

theorem revealedSet_def {n : ℕ} {V : Type*} (z : MaskedState n V) :
    revealedSet z = Finset.univ.filter fun i ↦ (z i).isSome := by rfl

@[simp] theorem mem_revealedSet_iff {n : ℕ} {V : Type*} {z : MaskedState n V} {i : Fin n} :
    i ∈ revealedSet z ↔ (z i).isSome := by
  simp [revealedSet]

theorem notMem_revealedSet_iff {n : ℕ} {V : Type*} {z : MaskedState n V} {i : Fin n} :
    i ∉ revealedSet z ↔ z i = none := by
  simp [revealedSet]

@[simp] theorem revealedSet_rootState (n : ℕ) (V : Type*) :
    revealedSet (rootState n V) = ∅ := by
  ext i
  simp

@[simp] theorem revealedSet_embedLeaf {n : ℕ} {V : Type*} (y : LeafSeq n V) :
    revealedSet (embedLeaf y) = Finset.univ := by
  ext i
  simp

theorem isLeaf_iff_revealedSet_eq_univ {n : ℕ} {V : Type*} {z : MaskedState n V} :
    isLeaf z ↔ revealedSet z = Finset.univ := by
  simp [isLeaf_def, Finset.eq_univ_iff_forall]

/-- Depth `k(z) = |R(z)|` of a masked state `z`. -/
def depth {n : ℕ} {V : Type*} (z : MaskedState n V) : ℕ :=
  (revealedSet z).card

theorem depth_def {n : ℕ} {V : Type*} (z : MaskedState n V) :
    depth z = (revealedSet z).card := by rfl

@[simp] theorem depth_rootState (n : ℕ) (V : Type*) :
    depth (rootState n V) = 0 := by
  simp [depth]

@[simp] theorem depth_embedLeaf {n : ℕ} {V : Type*} (y : LeafSeq n V) :
    depth (embedLeaf y) = n := by
  simp [depth]

theorem depth_le {n : ℕ} {V : Type*} (z : MaskedState n V) : depth z ≤ n := by
  simpa [depth] using (revealedSet z).card_le_univ

theorem depth_eq_zero_iff {n : ℕ} {V : Type*} {z : MaskedState n V} :
    depth z = 0 ↔ z = rootState n V := by
  rw [depth, Finset.card_eq_zero]
  constructor
  · intro h
    ext i
    have hi : i ∉ revealedSet z := by rw [h]; exact Finset.notMem_empty i
    rw [notMem_revealedSet_iff.mp hi, rootState_apply]
  · rintro rfl
    simp

theorem depth_eq_iff_isLeaf {n : ℕ} {V : Type*} {z : MaskedState n V} :
    depth z = n ↔ isLeaf z := by
  rw [depth, isLeaf_iff_revealedSet_eq_univ]
  constructor
  · intro h
    exact Finset.eq_univ_of_card (revealedSet z) (by simpa using h)
  · intro h
    simp [h]

theorem not_isLeaf_iff_depth_lt {n : ℕ} {V : Type*} {z : MaskedState n V} :
    ¬ isLeaf z ↔ depth z < n := by
  rw [← depth_eq_iff_isLeaf]
  exact ⟨fun h ↦ lt_of_le_of_ne (depth_le z) h, ne_of_lt⟩

theorem depth_pos_iff_ne_root {n : ℕ} {V : Type*} {z : MaskedState n V} :
    0 < depth z ↔ z ≠ rootState n V := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, depth_eq_zero_iff]

/-! ### Single-Site and Block Reveal / Re-Mask Updates -/

/-- Single-site reveal `z^{j ← a}` setting coordinate `j` to `some a`. -/
def revealSite {n : ℕ} {V : Type*} (z : MaskedState n V) (j : Fin n) (a : V) :
    MaskedState n V :=
  fun i ↦ if i = j then some a else z i

theorem revealSite_def {n : ℕ} {V : Type*} (z : MaskedState n V) (j : Fin n) (a : V) :
    revealSite z j a = fun i ↦ if i = j then some a else z i := by rfl

@[simp] theorem revealSite_apply_self {n : ℕ} {V : Type*}
    (z : MaskedState n V) (j : Fin n) (a : V) :
    revealSite z j a j = some a := by
  simp [revealSite]

theorem revealSite_apply_of_ne {n : ℕ} {V : Type*}
    (z : MaskedState n V) {i j : Fin n} (hij : i ≠ j) (a : V) :
    revealSite z j a i = z i := by
  simp [revealSite, hij]

@[simp] theorem revealedSet_revealSite {n : ℕ} {V : Type*}
    (z : MaskedState n V) (j : Fin n) (a : V) :
    revealedSet (revealSite z j a) = insert j (revealedSet z) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [revealSite_apply_of_ne z hi, hi]

theorem depth_revealSite_of_notMem {n : ℕ} {V : Type*}
    {z : MaskedState n V} {j : Fin n} (hj : j ∉ revealedSet z) (a : V) :
    depth (revealSite z j a) = depth z + 1 := by
  rw [depth, revealedSet_revealSite, Finset.card_insert_of_notMem hj, depth]

theorem revealSite_inj_of_notMem {n : ℕ} {V : Type*} {z : MaskedState n V}
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∉ revealedSet z) {a₁ a₂ : V}
    (heq : revealSite z j₁ a₁ = revealSite z j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  have h1 := congrFun heq j₁
  rw [revealSite_apply_self] at h1
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [revealSite_apply_self, Option.some.injEq] at h1
    exact ⟨rfl, h1⟩
  · rw [revealSite_apply_of_ne z hj] at h1
    have hnone := notMem_revealedSet_iff.mp hj₁
    rw [hnone] at h1
    cases h1

/-- Single-site re-mask `z^{-i}` setting coordinate `i` to `[mask]` (`none`). -/
def remaskSite {n : ℕ} {V : Type*} (z : MaskedState n V) (i : Fin n) :
    MaskedState n V :=
  fun l ↦ if l = i then none else z l

theorem remaskSite_def {n : ℕ} {V : Type*} (z : MaskedState n V) (i : Fin n) :
    remaskSite z i = fun l ↦ if l = i then none else z l := by rfl

@[simp] theorem remaskSite_apply_self {n : ℕ} {V : Type*}
    (z : MaskedState n V) (i : Fin n) :
    remaskSite z i i = none := by
  simp [remaskSite]

theorem remaskSite_apply_of_ne {n : ℕ} {V : Type*}
    (z : MaskedState n V) {l i : Fin n} (hli : l ≠ i) :
    remaskSite z i l = z l := by
  simp [remaskSite, hli]

@[simp] theorem revealedSet_remaskSite {n : ℕ} {V : Type*}
    (z : MaskedState n V) (i : Fin n) :
    revealedSet (remaskSite z i) = (revealedSet z).erase i := by
  ext l
  by_cases hl : l = i
  · subst hl; simp
  · simp [remaskSite_apply_of_ne z hl, hl]

theorem depth_remaskSite_of_mem {n : ℕ} {V : Type*}
    {z : MaskedState n V} {i : Fin n} (hi : i ∈ revealedSet z) :
    depth (remaskSite z i) + 1 = depth z := by
  rw [depth, revealedSet_remaskSite, Finset.card_erase_add_one hi, depth]

theorem remaskSite_revealSite_of_notMem {n : ℕ} {V : Type*}
    {z : MaskedState n V} {j : Fin n} (hj : j ∉ revealedSet z) (a : V) :
    remaskSite (revealSite z j a) j = z := by
  ext l
  by_cases hl : l = j
  · subst hl
    rw [remaskSite_apply_self, notMem_revealedSet_iff.mp hj]
  · simp [remaskSite_apply_of_ne _ hl, revealSite_apply_of_ne _ hl]

theorem revealSite_remaskSite_of_mem {n : ℕ} {V : Type*}
    {z : MaskedState n V} {i : Fin n} (hi : i ∈ revealedSet z) :
    ∃ a : V, z i = some a ∧ revealSite (remaskSite z i) i a = z := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_revealedSet_iff.mp hi)
  refine ⟨a, ha, ?_⟩
  ext l
  by_cases hl : l = i
  · subst hl; simp [ha]
  · simp [revealSite_apply_of_ne _ hl, remaskSite_apply_of_ne _ hl]

theorem remaskSite_inj_of_mem {n : ℕ} {V : Type*} {z : MaskedState n V}
    {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ revealedSet z)
    (heq : remaskSite z i₁ = remaskSite z i₂) : i₁ = i₂ := by
  by_contra hne
  have h1 := congrFun heq i₁
  rw [remaskSite_apply_self, remaskSite_apply_of_ne z hne] at h1
  have hsome := mem_revealedSet_iff.mp hi₁
  rw [← h1] at hsome
  simp at hsome

/-- Block reveal `z^{B ← a_B}` filling all coordinates in `B` with `aB : B → V`. -/
def revealBlock {n : ℕ} {V : Type*} (z : MaskedState n V) (B : Finset (Fin n))
    (aB : B → V) : MaskedState n V :=
  fun i ↦ if h : i ∈ B then some (aB ⟨i, h⟩) else z i

theorem revealBlock_def {n : ℕ} {V : Type*} (z : MaskedState n V) (B : Finset (Fin n))
    (aB : B → V) :
    revealBlock z B aB = fun i ↦ if h : i ∈ B then some (aB ⟨i, h⟩) else z i := by rfl

@[simp] theorem revealBlock_apply_mem {n : ℕ} {V : Type*} (z : MaskedState n V)
    {B : Finset (Fin n)} (aB : B → V) {i : Fin n} (hi : i ∈ B) :
    revealBlock z B aB i = some (aB ⟨i, hi⟩) := by
  simp [revealBlock, hi]

@[simp] theorem revealBlock_apply_notMem {n : ℕ} {V : Type*} (z : MaskedState n V)
    {B : Finset (Fin n)} (aB : B → V) {i : Fin n} (hi : i ∉ B) :
    revealBlock z B aB i = z i := by
  simp [revealBlock, hi]

theorem revealedSet_revealBlock {n : ℕ} {V : Type*} (z : MaskedState n V)
    (B : Finset (Fin n)) (aB : B → V) :
    revealedSet (revealBlock z B aB) = revealedSet z ∪ B := by
  ext i
  by_cases hi : i ∈ B
  · simp [hi]
  · simp [hi]

theorem depth_revealBlock_of_disjoint {n : ℕ} {V : Type*} {z : MaskedState n V}
    {B : Finset (Fin n)} (hdisj : Disjoint (revealedSet z) B) (aB : B → V) :
    depth (revealBlock z B aB) = depth z + B.card := by
  rw [depth, revealedSet_revealBlock, Finset.card_union_of_disjoint hdisj, depth]

/-- Block re-mask `z^{-B}` setting all coordinates in `B` to `[mask]` (`none`). -/
def remaskBlock {n : ℕ} {V : Type*} (z : MaskedState n V) (B : Finset (Fin n)) :
    MaskedState n V :=
  fun i ↦ if i ∈ B then none else z i

theorem remaskBlock_def {n : ℕ} {V : Type*} (z : MaskedState n V) (B : Finset (Fin n)) :
    remaskBlock z B = fun i ↦ if i ∈ B then none else z i := by rfl

@[simp] theorem remaskBlock_apply_mem {n : ℕ} {V : Type*} (z : MaskedState n V)
    {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    remaskBlock z B i = none := by
  simp [remaskBlock, hi]

@[simp] theorem remaskBlock_apply_notMem {n : ℕ} {V : Type*} (z : MaskedState n V)
    {B : Finset (Fin n)} {i : Fin n} (hi : i ∉ B) :
    remaskBlock z B i = z i := by
  simp [remaskBlock, hi]

theorem revealedSet_remaskBlock {n : ℕ} {V : Type*} (z : MaskedState n V)
    (B : Finset (Fin n)) :
    revealedSet (remaskBlock z B) = revealedSet z \ B := by
  ext i
  by_cases hi : i ∈ B
  · simp [hi]
  · simp [hi]

theorem depth_remaskBlock_of_subset {n : ℕ} {V : Type*} {z : MaskedState n V}
    {B : Finset (Fin n)} (hsub : B ⊆ revealedSet z) :
    depth (remaskBlock z B) + B.card = depth z := by
  rw [depth, revealedSet_remaskBlock, depth, Finset.card_sdiff_add_card_eq_card hsub]

theorem remaskBlock_revealBlock_of_disjoint {n : ℕ} {V : Type*} {z : MaskedState n V}
    {B : Finset (Fin n)} (hdisj : Disjoint (revealedSet z) B) (aB : B → V) :
    remaskBlock (revealBlock z B aB) B = z := by
  ext i
  by_cases hi : i ∈ B
  · rw [remaskBlock_apply_mem _ hi, notMem_revealedSet_iff.mp (Finset.disjoint_right.mp hdisj hi)]
  · simp [hi]

theorem revealBlock_remaskBlock_of_subset {n : ℕ} {V : Type*} {z : MaskedState n V}
    {B : Finset (Fin n)} (hsub : B ⊆ revealedSet z) :
    ∃ aB : B → V,
      (∀ i : B, z i.1 = some (aB i)) ∧ revealBlock (remaskBlock z B) B aB = z := by
  have hmem : ∀ i : B, (z i.1).isSome := fun i ↦ mem_revealedSet_iff.mp (hsub i.2)
  refine ⟨fun i ↦ Option.get (z i.1) (hmem i), fun i ↦ by simp, ?_⟩
  ext l
  by_cases hl : l ∈ B
  · simp [hl]
  · simp [hl]

theorem revealBlock_inj_of_disjoint {n : ℕ} {V : Type*} {z : MaskedState n V}
    {B₁ B₂ : Finset (Fin n)} (h₁ : Disjoint B₁ (revealedSet z))
    (h₂ : Disjoint B₂ (revealedSet z)) {a₁ : B₁ → V} {a₂ : B₂ → V}
    (heq : revealBlock z B₁ a₁ = revealBlock z B₂ a₂) :
    ∃ hB : B₁ = B₂, ∀ i (hi : i ∈ B₁), a₁ ⟨i, hi⟩ = a₂ ⟨i, hB ▸ hi⟩ := by
  have hR := congrArg revealedSet heq
  rw [revealedSet_revealBlock, revealedSet_revealBlock] at hR
  have hB : B₁ = B₂ := by
    ext i
    constructor <;> intro hi
    · have himem : i ∈ revealedSet z ∪ B₂ := hR ▸ Finset.mem_union_right _ hi
      rcases Finset.mem_union.mp himem with hir | hi2
      · exact False.elim (Finset.disjoint_left.mp h₁ hi hir)
      · exact hi2
    · have himem : i ∈ revealedSet z ∪ B₁ := hR.symm ▸ Finset.mem_union_right _ hi
      rcases Finset.mem_union.mp himem with hir | hi1
      · exact False.elim (Finset.disjoint_left.mp h₂ hi hir)
      · exact hi1
  refine ⟨hB, fun i hi ↦ ?_⟩
  have hi2 : i ∈ B₂ := hB ▸ hi
  have hval := congrFun heq i
  rw [revealBlock_apply_mem _ _ hi, revealBlock_apply_mem _ _ hi2] at hval
  exact Option.some.inj hval

theorem remaskBlock_inj_of_subset {n : ℕ} {V : Type*} {z : MaskedState n V}
    {B₁ B₂ : Finset (Fin n)} (h₁ : B₁ ⊆ revealedSet z) (h₂ : B₂ ⊆ revealedSet z)
    (heq : remaskBlock z B₁ = remaskBlock z B₂) : B₁ = B₂ := by
  have hR := congrArg revealedSet heq
  rw [revealedSet_remaskBlock, revealedSet_remaskBlock] at hR
  ext i
  constructor <;> intro hi
  · by_contra hi2
    have hmem : i ∈ revealedSet z \ B₂ := Finset.mem_sdiff.mpr ⟨h₁ hi, hi2⟩
    rw [← hR] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 hi
  · by_contra hi1
    have hmem : i ∈ revealedSet z \ B₁ := Finset.mem_sdiff.mpr ⟨h₂ hi, hi1⟩
    rw [hR] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 hi

theorem revealBlock_singleton {n : ℕ} {V : Type*} (z : MaskedState n V) (j : Fin n)
    (a : {x // x ∈ ({j} : Finset (Fin n))} → V) :
    revealBlock z {j} a = revealSite z j (a ⟨j, Finset.mem_singleton_self j⟩) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi, revealSite_apply_of_ne]

theorem remaskBlock_singleton {n : ℕ} {V : Type*} (z : MaskedState n V) (i : Fin n) :
    remaskBlock z {i} = remaskSite z i := by
  ext l
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl, remaskSite_apply_of_ne]

/-! ### Compatible Completions and Double-Counting Identities -/

section Completions

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Compatible leaf completion set `C(z) = {y ∈ V^n | ∀ i ∈ R(z), z_i = some (y_i)}`. -/
def compatCompletions (z : MaskedState n V) : Finset (LeafSeq n V) :=
  Finset.univ.filter fun y ↦ ∀ i : Fin n, ∀ a : V, z i = some a → y i = a

theorem compatCompletions_def (z : MaskedState n V) :
    compatCompletions z =
      Finset.univ.filter fun y ↦ ∀ i : Fin n, ∀ a : V, z i = some a → y i = a := by rfl

@[simp] theorem mem_compatCompletions_iff {z : MaskedState n V} {y : LeafSeq n V} :
    y ∈ compatCompletions z ↔ ∀ i : Fin n, ∀ a : V, z i = some a → y i = a := by
  simp [compatCompletions]

theorem mem_compatCompletions_iff_revealedSet {z : MaskedState n V} {y : LeafSeq n V} :
    y ∈ compatCompletions z ↔ ∀ i ∈ revealedSet z, z i = some (y i) := by
  rw [mem_compatCompletions_iff]
  constructor
  · intro h i hi
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_revealedSet_iff.mp hi)
    rw [ha, h i a ha]
  · intro h i a ha
    have hi : i ∈ revealedSet z := mem_revealedSet_iff.mpr (by simp [ha])
    have hi' := h i hi
    rw [ha, Option.some.injEq] at hi'
    exact hi'.symm

@[simp] theorem compatCompletions_rootState :
    compatCompletions (rootState n V) = Finset.univ := by
  ext y
  simp

@[simp] theorem compatCompletions_embedLeaf (y : LeafSeq n V) :
    compatCompletions (embedLeaf y) = {y} := by
  ext y'
  rw [mem_compatCompletions_iff, Finset.mem_singleton]
  constructor
  · intro h
    ext i
    exact h i (y i) (embedLeaf_apply y i)
  · rintro rfl i a ha
    rw [embedLeaf_apply, Option.some.injEq] at ha
    exact ha

theorem compatCompletions_subset_of_le {z₁ z₂ : MaskedState n V}
    (h : ∀ i a, z₁ i = some a → z₂ i = some a) :
    compatCompletions z₂ ⊆ compatCompletions z₁ := by
  intro y hy
  rw [mem_compatCompletions_iff] at hy ⊢
  intro i a ha
  exact hy i a (h i a ha)

theorem compatCompletions_revealSite_subset (z : MaskedState n V) {j : Fin n}
    (hj : j ∉ revealedSet z) (a : V) :
    compatCompletions (revealSite z j a) ⊆ compatCompletions z := by
  refine compatCompletions_subset_of_le fun i b hb ↦ ?_
  by_cases hi : i = j
  · subst hi; rw [notMem_revealedSet_iff.mp hj] at hb; cases hb
  · rwa [revealSite_apply_of_ne z hi]

theorem compatCompletions_subset_remaskSite (z : MaskedState n V) (i : Fin n) :
    compatCompletions z ⊆ compatCompletions (remaskSite z i) := by
  refine compatCompletions_subset_of_le fun l a ha ↦ ?_
  by_cases hl : l = i
  · subst hl; rw [remaskSite_apply_self] at ha; cases ha
  · rwa [remaskSite_apply_of_ne z hl] at ha

theorem compatCompletions_revealBlock_subset (z : MaskedState n V) {B : Finset (Fin n)}
    (hdisj : Disjoint (revealedSet z) B) (aB : B → V) :
    compatCompletions (revealBlock z B aB) ⊆ compatCompletions z := by
  refine compatCompletions_subset_of_le fun i b hb ↦ ?_
  have hi : i ∉ B := fun hiB ↦ Finset.disjoint_left.mp hdisj
    (mem_revealedSet_iff.mpr (by simp [hb])) hiB
  rwa [revealBlock_apply_notMem z aB hi]

theorem compatCompletions_subset_remaskBlock (z : MaskedState n V) (B : Finset (Fin n)) :
    compatCompletions z ⊆ compatCompletions (remaskBlock z B) := by
  refine compatCompletions_subset_of_le fun i a ha ↦ ?_
  by_cases hi : i ∈ B
  · rw [remaskBlock_apply_mem z hi] at ha; cases ha
  · rwa [remaskBlock_apply_notMem z hi] at ha

theorem mem_compatCompletions_revealSite_iff {z : MaskedState n V} {j : Fin n}
    (hj : j ∉ revealedSet z) (a : V) {y : LeafSeq n V} :
    y ∈ compatCompletions (revealSite z j a) ↔ y ∈ compatCompletions z ∧ y j = a := by
  rw [mem_compatCompletions_iff, mem_compatCompletions_iff]
  constructor
  · intro h
    refine ⟨fun i b hb ↦ ?_, h j a (revealSite_apply_self z j a)⟩
    have hij : i ≠ j := fun heq ↦ by subst heq; rw [notMem_revealedSet_iff.mp hj] at hb; cases hb
    exact h i b (by rw [revealSite_apply_of_ne z hij]; exact hb)
  · rintro ⟨hz, hyj⟩ i b hb
    by_cases hij : i = j
    · subst hij
      rw [revealSite_apply_self, Option.some.injEq] at hb
      rw [hyj, hb]
    · rw [revealSite_apply_of_ne z hij] at hb
      exact hz i b hb

theorem mem_compatCompletions_revealBlock_iff {z : MaskedState n V} {B : Finset (Fin n)}
    (hdisj : Disjoint (revealedSet z) B) (aB : B → V) {y : LeafSeq n V} :
    y ∈ compatCompletions (revealBlock z B aB) ↔
      y ∈ compatCompletions z ∧ ∀ i : B, y i.1 = aB i := by
  rw [mem_compatCompletions_iff, mem_compatCompletions_iff]
  constructor
  · intro h
    refine ⟨fun i b hb ↦ ?_, fun i ↦ h i.1 (aB i) (revealBlock_apply_mem z aB i.2)⟩
    have hiB : i ∉ B := fun hiB ↦ Finset.disjoint_left.mp hdisj
      (mem_revealedSet_iff.mpr (by simp [hb])) hiB
    exact h i b (by rw [revealBlock_apply_notMem z aB hiB]; exact hb)
  · rintro ⟨hz, hyB⟩ i b hb
    by_cases hiB : i ∈ B
    · rw [revealBlock_apply_mem z aB hiB, Option.some.injEq] at hb
      rw [hyB ⟨i, hiB⟩, hb]
    · rw [revealBlock_apply_notMem z aB hiB] at hb
      exact hz i b hb

theorem compatCompletions_revealSite_disjoint {z : MaskedState n V} {j : Fin n}
    (hj : j ∉ revealedSet z) :
    Pairwise (Function.onFun Disjoint fun a : V ↦ compatCompletions (revealSite z j a)) := by
  intro a₁ a₂ ha
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_compatCompletions_revealSite_iff hj a₁] at hy₁
  rw [mem_compatCompletions_revealSite_iff hj a₂] at hy₂
  exact ha (hy₁.2.symm.trans hy₂.2)

theorem biUnion_compatCompletions_revealSite {z : MaskedState n V} {j : Fin n}
    (hj : j ∉ revealedSet z) :
    Finset.univ.biUnion (fun a : V ↦ compatCompletions (revealSite z j a)) =
      compatCompletions z := by
  ext y
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ((mem_compatCompletions_revealSite_iff hj a).mp ha).1
  · intro hy
    exact ⟨y j, Finset.mem_univ _, (mem_compatCompletions_revealSite_iff hj (y j)).mpr ⟨hy, rfl⟩⟩

theorem compatCompletions_revealBlock_disjoint {z : MaskedState n V} {B : Finset (Fin n)}
    (hdisj : Disjoint (revealedSet z) B) :
    Pairwise
      (Function.onFun Disjoint fun aB : B → V ↦ compatCompletions (revealBlock z B aB)) := by
  intro a₁ a₂ ha
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_compatCompletions_revealBlock_iff hdisj a₁] at hy₁
  rw [mem_compatCompletions_revealBlock_iff hdisj a₂] at hy₂
  apply ha
  ext i
  exact (hy₁.2 i).symm.trans (hy₂.2 i)

theorem biUnion_compatCompletions_revealBlock {z : MaskedState n V} {B : Finset (Fin n)}
    (hdisj : Disjoint (revealedSet z) B) :
    Finset.univ.biUnion (fun aB : B → V ↦ compatCompletions (revealBlock z B aB)) =
      compatCompletions z := by
  ext y
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨aB, _, haB⟩
    exact ((mem_compatCompletions_revealBlock_iff hdisj aB).mp haB).1
  · intro hy
    refine ⟨fun i ↦ y i.1, Finset.mem_univ _, ?_⟩
    exact (mem_compatCompletions_revealBlock_iff hdisj _).mpr ⟨hy, fun _ ↦ rfl⟩

/-- Double-counting lemma: a full sequence `y : LeafSeq n V` belongs to `C(z)` for exactly
`C(n, k)` masked states `z` of depth `k`. -/
theorem card_depth_eq_and_mem_compatCompletions (y : LeafSeq n V) (k : ℕ) :
    (Finset.univ.filter fun z : MaskedState n V ↦
      depth z = k ∧ y ∈ compatCompletions z).card = Nat.choose n k := by
  let S : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hS : S.card = Nat.choose n k := by
    simp [S]
  rw [← hS]
  refine Finset.card_bij
    (fun z _ ↦ revealedSet z)
    (fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ hR ↦ ?_)
    (fun R hR ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    simpa [depth] using hz.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    ext i
    by_cases hi : i ∈ revealedSet z₁
    · have hi2 : i ∈ revealedSet z₂ := hR ▸ hi
      rw [(mem_compatCompletions_iff_revealedSet.mp hz₁.2) i hi,
        (mem_compatCompletions_iff_revealedSet.mp hz₂.2) i hi2]
    · have hi2 : i ∉ revealedSet z₂ := fun h ↦ hi (hR.symm ▸ h)
      rw [notMem_revealedSet_iff.mp hi, notMem_revealedSet_iff.mp hi2]
  · simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hR
    let z : MaskedState n V := fun i ↦ if i ∈ R then some (y i) else none
    have hzR : revealedSet z = R := by
      ext i
      by_cases hi : i ∈ R <;> simp [z, hi]
    refine ⟨z, ?_, hzR⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp [depth, hzR, hR], mem_compatCompletions_iff_revealedSet.mpr fun i hi ↦ ?_⟩
    rw [hzR] at hi
    simp [z, hi]

end Completions

/-! ### Reference Masses, Tilted Masses, Ideal Values, and Support Sets -/

section NormConst

variable {n : ℕ} {V : Type*} [Fintype V]

/-- Normalizing constant `Z(x) = ∑ y ∈ Y, π_ref(y | x) τ(x, y)`. -/
def normConst (piRef tau : LeafSeq n V → ℝ) : ℝ :=
  ∑ y : LeafSeq n V, piRef y * tau y

theorem normConst_def (piRef tau : LeafSeq n V → ℝ) :
    normConst piRef tau = ∑ y : LeafSeq n V, piRef y * tau y := by rfl

/-- Reward-tilted target distribution `π*(y | x) = π_ref(y | x) τ(x, y) / Z(x)`. -/
noncomputable def tiltedTarget (piRef tau : LeafSeq n V → ℝ) (y : LeafSeq n V) : ℝ :=
  if normConst piRef tau = 0 then 0 else (piRef y * tau y) / normConst piRef tau

theorem tiltedTarget_def (piRef tau : LeafSeq n V → ℝ) (y : LeafSeq n V) :
    tiltedTarget piRef tau y =
      if normConst piRef tau = 0 then 0 else (piRef y * tau y) / normConst piRef tau := by rfl

theorem tiltedTarget_eq_div {piRef tau : LeafSeq n V → ℝ} (hZ : normConst piRef tau ≠ 0)
    (y : LeafSeq n V) :
    tiltedTarget piRef tau y = (piRef y * tau y) / normConst piRef tau := by
  simp only [tiltedTarget, hZ, ↓reduceIte]

theorem tiltedTarget_nonneg {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (y : LeafSeq n V) :
    0 ≤ tiltedTarget piRef tau y := by
  by_cases hZ : normConst piRef tau = 0
  · simp [tiltedTarget, hZ]
  · rw [tiltedTarget_eq_div hZ]
    exact div_nonneg (mul_nonneg (hpi y) (htau y))
      (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (hpi y') (htau y'))

theorem sum_tiltedTarget {piRef tau : LeafSeq n V → ℝ} (hZ : normConst piRef tau ≠ 0) :
    ∑ y : LeafSeq n V, tiltedTarget piRef tau y = 1 := by
  simp_rw [tiltedTarget_eq_div hZ, ← Finset.sum_div, ← normConst_def]
  exact div_self hZ

end NormConst

section ValueDefinitions

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Reference completion mass `M_ref(x, z) = ∑ y ∈ C(z), π_ref(y | x)`. -/
def refMass (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) : ℝ :=
  ∑ y ∈ compatCompletions z, piRef y

theorem refMass_def (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) :
    refMass piRef z = ∑ y ∈ compatCompletions z, piRef y := by rfl

@[simp] theorem refMass_embedLeaf (piRef : LeafSeq n V → ℝ) (y : LeafSeq n V) :
    refMass piRef (embedLeaf y) = piRef y := by
  simp [refMass]

theorem refMass_rootState (piRef : LeafSeq n V → ℝ) :
    refMass piRef (rootState n V) = ∑ y : LeafSeq n V, piRef y := by
  simp [refMass]

theorem refMass_nonneg {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    (z : MaskedState n V) : 0 ≤ refMass piRef z :=
  Finset.sum_nonneg fun y _ ↦ hpi y

theorem refMass_le_of_compl {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {z₁ z₂ : MaskedState n V} (hsub : compatCompletions z₁ ⊆ compatCompletions z₂) :
    refMass piRef z₁ ≤ refMass piRef z₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hpi y

/-- Unnormalized tilted completion mass `U*(x, z) = ∑ y ∈ C(z), π_ref(y | x) τ(x, y)`. -/
def tiltedMass (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) : ℝ :=
  ∑ y ∈ compatCompletions z, piRef y * tau y

theorem tiltedMass_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) :
    tiltedMass piRef tau z = ∑ y ∈ compatCompletions z, piRef y * tau y := by rfl

@[simp] theorem tiltedMass_embedLeaf (piRef tau : LeafSeq n V → ℝ) (y : LeafSeq n V) :
    tiltedMass piRef tau (embedLeaf y) = piRef y * tau y := by
  simp [tiltedMass]

@[simp] theorem tiltedMass_rootState (piRef tau : LeafSeq n V → ℝ) :
    tiltedMass piRef tau (rootState n V) = normConst piRef tau := by
  simp [tiltedMass, normConst]

theorem tiltedMass_nonneg {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (z : MaskedState n V) :
    0 ≤ tiltedMass piRef tau z :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hpi y) (htau y)

theorem tiltedMass_le_of_subset {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) {z₁ z₂ : MaskedState n V}
    (hsub : compatCompletions z₁ ⊆ compatCompletions z₂) :
    tiltedMass piRef tau z₁ ≤ tiltedMass piRef tau z₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ mul_nonneg (hpi y) (htau y)

theorem tiltedMass_le_normConst {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (z : MaskedState n V) :
    tiltedMass piRef tau z ≤ normConst piRef tau := by
  rw [← tiltedMass_rootState]
  exact tiltedMass_le_of_subset hpi htau (by simp)

/-- Ideal value function `V*(x, z) = U*(x, z) / M_ref(x, z)` (totalized to `0` when `M_ref = 0`). -/
noncomputable def idealValue (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) : ℝ :=
  if refMass piRef z = 0 then 0 else tiltedMass piRef tau z / refMass piRef z

theorem idealValue_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) :
    idealValue piRef tau z =
      if refMass piRef z = 0 then 0 else tiltedMass piRef tau z / refMass piRef z := by rfl

theorem idealValue_eq_div {piRef tau : LeafSeq n V → ℝ} {z : MaskedState n V}
    (hz : refMass piRef z ≠ 0) :
    idealValue piRef tau z = tiltedMass piRef tau z / refMass piRef z := by
  simp only [idealValue, hz, ↓reduceIte]

theorem idealValue_embedLeaf_of_pos {piRef tau : LeafSeq n V → ℝ} {y : LeafSeq n V}
    (hy : 0 < piRef y) :
    idealValue piRef tau (embedLeaf y) = tau y := by
  have hne : refMass piRef (embedLeaf y) ≠ 0 := by simpa using hy.ne'
  rw [idealValue_eq_div hne, tiltedMass_embedLeaf, refMass_embedLeaf,
    mul_div_cancel_left₀ _ hy.ne']

theorem refMass_mul_idealValue {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (_htau : ∀ y, 0 ≤ tau y) (z : MaskedState n V) :
    refMass piRef z * idealValue piRef tau z = tiltedMass piRef tau z := by
  by_cases hz : refMass piRef z = 0
  · have hzero : ∀ y ∈ compatCompletions z, piRef y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hpi y).mp hz
    have hU : tiltedMass piRef tau z = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hzero y hy]
    simp [idealValue, hz, hU]
  · rw [idealValue_eq_div hz, mul_div_cancel₀ _ hz]

theorem idealValue_nonneg {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (z : MaskedState n V) :
    0 ≤ idealValue piRef tau z := by
  by_cases hz : refMass piRef z = 0
  · simp [idealValue, hz]
  · rw [idealValue_eq_div hz]
    exact div_nonneg (tiltedMass_nonneg hpi htau z) (refMass_nonneg hpi z)

theorem idealValue_pos_iff_tiltedMass_pos {piRef tau : LeafSeq n V → ℝ}
    (_hpi : ∀ y, 0 ≤ piRef y) (_htau : ∀ y, 0 ≤ tau y) {z : MaskedState n V}
    (hz : 0 < refMass piRef z) :
    0 < idealValue piRef tau z ↔ 0 < tiltedMass piRef tau z := by
  rw [idealValue_eq_div hz.ne', div_pos_iff_of_pos_right hz]

theorem idealValue_eq_zero_iff_tiltedMass_eq_zero {piRef tau : LeafSeq n V → ℝ}
    (_hpi : ∀ y, 0 ≤ piRef y) (_htau : ∀ y, 0 ≤ tau y) {z : MaskedState n V}
    (hz : 0 < refMass piRef z) :
    idealValue piRef tau z = 0 ↔ tiltedMass piRef tau z = 0 := by
  rw [idealValue_eq_div hz.ne', div_eq_zero_iff, or_iff_left hz.ne']

/-- Target marginal `π*(z | x) = ∑ y ∈ C(z), π*(y | x)`. -/
noncomputable def tiltedTargetMarginal (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) : ℝ :=
  ∑ y ∈ compatCompletions z, tiltedTarget piRef tau y

theorem tiltedTargetMarginal_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V) :
    tiltedTargetMarginal piRef tau z =
      ∑ y ∈ compatCompletions z, tiltedTarget piRef tau y := by rfl

theorem tiltedTargetMarginal_eq_tiltedMass_div {piRef tau : LeafSeq n V → ℝ}
    (hZ : normConst piRef tau ≠ 0) (z : MaskedState n V) :
    tiltedTargetMarginal piRef tau z = tiltedMass piRef tau z / normConst piRef tau := by
  simp_rw [tiltedTargetMarginal, tiltedTarget_eq_div hZ, ← Finset.sum_div, tiltedMass]

/-- Reachable masked-state set `Z_reach(x) = {z ∈ Z | M_ref(x, z) > 0}`. -/
noncomputable def reachableStates (piRef : LeafSeq n V → ℝ) : Finset (MaskedState n V) :=
  Finset.univ.filter fun z ↦ 0 < refMass piRef z

theorem reachableStates_def (piRef : LeafSeq n V → ℝ) :
    reachableStates piRef = Finset.univ.filter fun z ↦ 0 < refMass piRef z := by rfl

@[simp] theorem mem_reachableStates_iff {piRef : LeafSeq n V → ℝ} {z : MaskedState n V} :
    z ∈ reachableStates piRef ↔ 0 < refMass piRef z := by
  simp [reachableStates]

theorem rootState_mem_reachableStates {piRef : LeafSeq n V → ℝ}
    (hsum : ∑ y : LeafSeq n V, piRef y = 1) :
    rootState n V ∈ reachableStates piRef := by
  rw [mem_reachableStates_iff, refMass_rootState, hsum]
  exact zero_lt_one

theorem remaskSite_mem_reachableStates {piRef : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef) (i : Fin n) :
    remaskSite z i ∈ reachableStates piRef := by
  rw [mem_reachableStates_iff] at hz ⊢
  exact lt_of_lt_of_le hz (refMass_le_of_compl hpi (compatCompletions_subset_remaskSite z i))

theorem remaskBlock_mem_reachableStates {piRef : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef) (B : Finset (Fin n)) :
    remaskBlock z B ∈ reachableStates piRef := by
  rw [mem_reachableStates_iff] at hz ⊢
  exact lt_of_lt_of_le hz (refMass_le_of_compl hpi (compatCompletions_subset_remaskBlock z B))

/-- Positive target-support component `Z_+(x) = {z ∈ Z_reach(x) | U*(x, z) > 0}`. -/
noncomputable def posSupport (piRef tau : LeafSeq n V → ℝ) : Finset (MaskedState n V) :=
  Finset.univ.filter fun z ↦ z ∈ reachableStates piRef ∧ 0 < tiltedMass piRef tau z

theorem posSupport_def (piRef tau : LeafSeq n V → ℝ) :
    posSupport piRef tau =
      Finset.univ.filter fun z ↦ z ∈ reachableStates piRef ∧ 0 < tiltedMass piRef tau z := by rfl

@[simp] theorem mem_posSupport_iff {piRef tau : LeafSeq n V → ℝ} {z : MaskedState n V} :
    z ∈ posSupport piRef tau ↔ z ∈ reachableStates piRef ∧ 0 < tiltedMass piRef tau z := by
  simp [posSupport]

theorem posSupport_subset_reachableStates {piRef tau : LeafSeq n V → ℝ} :
    posSupport piRef tau ⊆ reachableStates piRef := by
  intro z hz
  exact (mem_posSupport_iff.mp hz).1

theorem rootState_mem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (_htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) :
    rootState n V ∈ posSupport piRef tau := by
  rw [mem_posSupport_iff, mem_reachableStates_iff, refMass_rootState, tiltedMass_rootState]
  refine ⟨?_, hZ⟩
  by_contra hle
  have hle0 : ∑ y : LeafSeq n V, piRef y ≤ 0 := not_lt.mp hle
  have h0 : ∀ y : LeafSeq n V, piRef y = 0 := fun y ↦
    le_antisymm ((Finset.single_le_sum (fun y' _ ↦ hpi y') (Finset.mem_univ y)).trans hle0) (hpi y)
  have hZ0 : normConst piRef tau = 0 := Finset.sum_eq_zero fun y _ ↦ by simp [h0 y]
  linarith

theorem remaskSite_mem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau) (i : Fin n) :
    remaskSite z i ∈ posSupport piRef tau := by
  rw [mem_posSupport_iff] at hz ⊢
  refine ⟨remaskSite_mem_reachableStates hpi hz.1 i, ?_⟩
  exact lt_of_lt_of_le hz.2
    (tiltedMass_le_of_subset hpi htau (compatCompletions_subset_remaskSite z i))

theorem remaskBlock_mem_posSupport {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau) (B : Finset (Fin n)) :
    remaskBlock z B ∈ posSupport piRef tau := by
  rw [mem_posSupport_iff] at hz ⊢
  refine ⟨remaskBlock_mem_reachableStates hpi hz.1 B, ?_⟩
  exact lt_of_lt_of_le hz.2
    (tiltedMass_le_of_subset hpi htau (compatCompletions_subset_remaskBlock z B))

/-- Single-site reference conditional `π_ref(Y_j = a | x, z) = M_ref(x, z^{j ← a}) / M_ref(x, z)`.
Totalized to `0` when `M_ref(x, z) = 0`. -/
noncomputable def condRefSingle (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) (j : Fin n)
    (a : V) : ℝ :=
  if refMass piRef z = 0 then 0 else refMass piRef (revealSite z j a) / refMass piRef z

theorem condRefSingle_def (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) (j : Fin n)
    (a : V) :
    condRefSingle piRef z j a =
      if refMass piRef z = 0 then 0
      else refMass piRef (revealSite z j a) / refMass piRef z := by rfl

theorem condRefSingle_eq_div {piRef : LeafSeq n V → ℝ} {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef) (j : Fin n) (a : V) :
    condRefSingle piRef z j a = refMass piRef (revealSite z j a) / refMass piRef z := by
  have hne : refMass piRef z ≠ 0 := (mem_reachableStates_iff.mp hz).ne'
  simp only [condRefSingle, hne, ↓reduceIte]

theorem condRefSingle_nonneg {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    (z : MaskedState n V) (j : Fin n) (a : V) :
    0 ≤ condRefSingle piRef z j a := by
  by_cases hz : refMass piRef z = 0
  · simp only [condRefSingle, hz, ↓reduceIte, le_refl]
  · simp only [condRefSingle, hz, ↓reduceIte]
    exact div_nonneg (refMass_nonneg hpi _) (refMass_nonneg hpi _)

/-- Block reference conditional `π_ref(Y_B = a_B | x, z) = M_ref(x, z^{B ← a_B}) / M_ref(x, z)`.
Totalized to `0` when `M_ref(x, z) = 0`. -/
noncomputable def condRefBlock (piRef : LeafSeq n V → ℝ) (z : MaskedState n V)
    (B : Finset (Fin n)) (aB : B → V) : ℝ :=
  if refMass piRef z = 0 then 0 else refMass piRef (revealBlock z B aB) / refMass piRef z

theorem condRefBlock_def (piRef : LeafSeq n V → ℝ) (z : MaskedState n V) (B : Finset (Fin n))
    (aB : B → V) :
    condRefBlock piRef z B aB =
      if refMass piRef z = 0 then 0
      else refMass piRef (revealBlock z B aB) / refMass piRef z := by rfl

theorem condRefBlock_eq_div {piRef : LeafSeq n V → ℝ} {z : MaskedState n V}
    (hz : z ∈ reachableStates piRef) (B : Finset (Fin n)) (aB : B → V) :
    condRefBlock piRef z B aB = refMass piRef (revealBlock z B aB) / refMass piRef z := by
  have hne : refMass piRef z ≠ 0 := (mem_reachableStates_iff.mp hz).ne'
  simp only [condRefBlock, hne, ↓reduceIte]

theorem condRefBlock_nonneg {piRef : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    (z : MaskedState n V) (B : Finset (Fin n)) (aB : B → V) :
    0 ≤ condRefBlock piRef z B aB := by
  by_cases hz : refMass piRef z = 0
  · simp only [condRefBlock, hz, ↓reduceIte, le_refl]
  · simp only [condRefBlock, hz, ↓reduceIte]
    exact div_nonneg (refMass_nonneg hpi _) (refMass_nonneg hpi _)

/-- Single-site target conditional `π*(Y_j = a | x, z) = U*(x, z^{j ← a}) / U*(x, z)`. -/
noncomputable def condTargetSingle (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V)
    (j : Fin n) (a : V) : ℝ :=
  if tiltedMass piRef tau z = 0 then 0
  else tiltedMass piRef tau (revealSite z j a) / tiltedMass piRef tau z

theorem condTargetSingle_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V)
    (j : Fin n) (a : V) :
    condTargetSingle piRef tau z j a =
      if tiltedMass piRef tau z = 0 then 0
      else tiltedMass piRef tau (revealSite z j a) / tiltedMass piRef tau z := by rfl

/-- Block target conditional `π*(Y_B = a_B | x, z) = U*(x, z^{B ← a_B}) / U*(x, z)`. -/
noncomputable def condTargetBlock (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V)
    (B : Finset (Fin n)) (aB : B → V) : ℝ :=
  if tiltedMass piRef tau z = 0 then 0
  else tiltedMass piRef tau (revealBlock z B aB) / tiltedMass piRef tau z

theorem condTargetBlock_def (piRef tau : LeafSeq n V → ℝ) (z : MaskedState n V)
    (B : Finset (Fin n)) (aB : B → V) :
    condTargetBlock piRef tau z B aB =
      if tiltedMass piRef tau z = 0 then 0
      else tiltedMass piRef tau (revealBlock z B aB) / tiltedMass piRef tau z := by rfl

end ValueDefinitions

/-! ### Partition, Bellman, and Exact Target Conditional Identities -/

section Identities

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma (`lem:aoar_partition`)**, `U*` version: for `j ∉ R(z)`, summing `U*(x, z^{j ← a})`
over `a ∈ V` equals `U*(x, z)`. -/
theorem aoar_partition_tiltedMass (piRef tau : LeafSeq n V → ℝ)
    {z : MaskedState n V} {j : Fin n} (hj : j ∉ revealedSet z) :
    ∑ a : V, tiltedMass piRef tau (revealSite z j a) = tiltedMass piRef tau z := by
  simp_rw [tiltedMass]
  rw [← Finset.sum_biUnion (fun a₁ _ a₂ _ h ↦ compatCompletions_revealSite_disjoint hj h),
    biUnion_compatCompletions_revealSite hj]

/-- **Lemma (`lem:aoar_partition`)**, `M_ref` version: for `j ∉ R(z)`, summing `M_ref(x, z^{j ← a})`
over `a ∈ V` equals `M_ref(x, z)`. -/
theorem aoar_partition_refMass (piRef : LeafSeq n V → ℝ)
    {z : MaskedState n V} {j : Fin n} (hj : j ∉ revealedSet z) :
    ∑ a : V, refMass piRef (revealSite z j a) = refMass piRef z := by
  simpa [tiltedMass, refMass] using aoar_partition_tiltedMass piRef (fun _ ↦ (1 : ℝ)) hj

/-- **Proposition (`prop:aoar_bellman`)**: for every reachable state `z` and `j ∉ R(z)`,
`V*(x, z) = ∑_{a ∈ V} π_ref(Y_j = a | x, z) V*(x, z^{j ← a})`. -/
theorem aoar_bellman {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    {j : Fin n} (hj : j ∉ revealedSet z) :
    idealValue piRef tau z =
      ∑ a : V, condRefSingle piRef z j a * idealValue piRef tau (revealSite z j a) := by
  have hzpos : 0 < refMass piRef z := mem_reachableStates_iff.mp hz
  have hterm : ∀ a : V,
      condRefSingle piRef z j a * idealValue piRef tau (revealSite z j a) =
        tiltedMass piRef tau (revealSite z j a) / refMass piRef z := fun a ↦ by
    rw [condRefSingle_eq_div hz, div_mul_eq_mul_div,
      refMass_mul_idealValue hpi htau (revealSite z j a)]
  simp_rw [hterm, ← Finset.sum_div, aoar_partition_tiltedMass piRef tau hj,
    idealValue_eq_div hzpos.ne']

/-- **Proposition (`prop:aoar_exact_target_conditional`)**: for every reachable state `z` with
`U*(x, z) > 0`, `j ∉ R(z)`, and `a ∈ V`,
`π*(Y_j = a | x, z) = U*(x, z^{j ← a}) / U*(x, z)` and equals
`π_ref(Y_j = a | x, z) V*(x, z^{j ← a}) / V*(x, z)`. -/
theorem aoar_exact_target_conditional {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau)
    {j : Fin n} (_hj : j ∉ revealedSet z) (a : V) :
    condTargetSingle piRef tau z j a =
        tiltedMass piRef tau (revealSite z j a) / tiltedMass piRef tau z ∧
      tiltedMass piRef tau (revealSite z j a) / tiltedMass piRef tau z =
        condRefSingle piRef z j a *
          (idealValue piRef tau (revealSite z j a) / idealValue piRef tau z) := by
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  have hzM : 0 < refMass piRef z := mem_reachableStates_iff.mp hzr
  have hzU : 0 < tiltedMass piRef tau z := (mem_posSupport_iff.mp hz).2
  refine ⟨by simp only [condTargetSingle, hzU.ne', ↓reduceIte], ?_⟩
  rw [condRefSingle_eq_div hzr, idealValue_eq_div hzM.ne',
    ← mul_div_assoc, div_mul_eq_mul_div, ← refMass_mul_idealValue hpi htau (revealSite z j a)]
  field_simp [hzM.ne', hzU.ne']

/-- **Lemma (`lem:balanced_mdm_partition`)**, `U*` version: for any block `B ⊆ [n] \ R(z)`,
`∑_{a_B ∈ V^B} U*(x, z^{B ← a_B}) = U*(x, z)`. -/
theorem balanced_mdm_partition_tiltedMass (piRef tau : LeafSeq n V → ℝ)
    {z : MaskedState n V} {B : Finset (Fin n)} (hdisj : Disjoint (revealedSet z) B) :
    ∑ aB : B → V, tiltedMass piRef tau (revealBlock z B aB) = tiltedMass piRef tau z := by
  simp_rw [tiltedMass]
  rw [← Finset.sum_biUnion (fun a₁ _ a₂ _ h ↦ compatCompletions_revealBlock_disjoint hdisj h),
    biUnion_compatCompletions_revealBlock hdisj]

/-- **Lemma (`lem:balanced_mdm_partition`)**, `M_ref` version: for any block `B ⊆ [n] \ R(z)`,
`∑_{a_B ∈ V^B} M_ref(x, z^{B ← a_B}) = M_ref(x, z)`. -/
theorem balanced_mdm_partition_refMass (piRef : LeafSeq n V → ℝ)
    {z : MaskedState n V} {B : Finset (Fin n)} (hdisj : Disjoint (revealedSet z) B) :
    ∑ aB : B → V, refMass piRef (revealBlock z B aB) = refMass piRef z := by
  simpa [tiltedMass, refMass] using
    balanced_mdm_partition_tiltedMass piRef (fun _ ↦ (1 : ℝ)) hdisj

/-- **Proposition (`prop:balanced_mdm_bellman`)**: for every reachable state `z` and block
`B ⊆ [n] \ R(z)`, `V*(x, z) = ∑_{a_B ∈ V^B} π_ref(Y_B = a_B | x, z) V*(x, z^{B ← a_B})`. -/
theorem balanced_mdm_bellman {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    {B : Finset (Fin n)} (hdisj : Disjoint (revealedSet z) B) :
    idealValue piRef tau z =
      ∑ aB : B → V, condRefBlock piRef z B aB * idealValue piRef tau (revealBlock z B aB) := by
  have hzpos : 0 < refMass piRef z := mem_reachableStates_iff.mp hz
  have hterm : ∀ aB : B → V,
      condRefBlock piRef z B aB * idealValue piRef tau (revealBlock z B aB) =
        tiltedMass piRef tau (revealBlock z B aB) / refMass piRef z := fun aB ↦ by
    rw [condRefBlock_eq_div hz, div_mul_eq_mul_div,
      refMass_mul_idealValue hpi htau (revealBlock z B aB)]
  simp_rw [hterm, ← Finset.sum_div, balanced_mdm_partition_tiltedMass piRef tau hdisj,
    idealValue_eq_div hzpos.ne']

/-- **Proposition (`prop:balanced_mdm_exact_conditional`)**: for every reachable state `z` with
`U*(x, z) > 0`, block `B ⊆ [n] \ R(z)`, and assignment `a_B ∈ V^B`,
`π*(Y_B = a_B | x, z) = U*(x, z^{B ← a_B}) / U*(x, z)` and equals
`π_ref(Y_B = a_B | x, z) V*(x, z^{B ← a_B}) / V*(x, z)`. -/
theorem balanced_mdm_exact_conditional {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau)
    {B : Finset (Fin n)} (_hdisj : Disjoint (revealedSet z) B) (aB : B → V) :
    condTargetBlock piRef tau z B aB =
        tiltedMass piRef tau (revealBlock z B aB) / tiltedMass piRef tau z ∧
      tiltedMass piRef tau (revealBlock z B aB) / tiltedMass piRef tau z =
        condRefBlock piRef z B aB *
          (idealValue piRef tau (revealBlock z B aB) / idealValue piRef tau z) := by
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  have hzM : 0 < refMass piRef z := mem_reachableStates_iff.mp hzr
  have hzU : 0 < tiltedMass piRef tau z := (mem_posSupport_iff.mp hz).2
  refine ⟨by simp only [condTargetBlock, hzU.ne', ↓reduceIte], ?_⟩
  rw [condRefBlock_eq_div hzr, idealValue_eq_div hzM.ne',
    ← mul_div_assoc, div_mul_eq_mul_div, ← refMass_mul_idealValue hpi htau (revealBlock z B aB)]
  field_simp [hzM.ne', hzU.ne']

end Identities

/-! ### Depth-Normalization Coefficients -/

section DepthCoefficients

/-- Depth-size balancing coefficient `s_{k,r} = C(n - r, k)^{-1}`. -/
noncomputable def sCoeff (n k r : ℕ) : ℝ :=
  ((Nat.choose (n - r) k : ℝ))⁻¹

theorem sCoeff_def (n k r : ℕ) :
    sCoeff n k r = ((Nat.choose (n - r) k : ℝ))⁻¹ := by rfl

theorem sCoeff_pos {n k r : ℕ} (h : k ≤ n - r) : 0 < sCoeff n k r := by
  rw [sCoeff, inv_pos]
  exact Nat.cast_pos.mpr (Nat.choose_pos h)

theorem sCoeff_nonneg (n k r : ℕ) : 0 ≤ sCoeff n k r := by
  rw [sCoeff, inv_nonneg]
  exact Nat.cast_nonneg _

theorem sCoeff_single (n k : ℕ) :
    sCoeff n k 1 = ((Nat.choose (n - 1) k : ℝ))⁻¹ := by rfl

/-- Binomial depth-balance identity `C(n - k, r) s_{k, r} = C(k, r) s_{k - r, r}` whenever
`r ≤ k` and `k + r ≤ n`. -/
theorem choose_mul_sCoeff_eq {n k r : ℕ} (hrk : r ≤ k) (hkn : k + r ≤ n) :
    (Nat.choose (n - k) r : ℝ) * sCoeff n k r =
      (Nat.choose k r : ℝ) * sCoeff n (k - r) r := by
  have hk_nr : k ≤ n - r := Nat.le_sub_of_add_le hkn
  have hkr_nr : k - r ≤ n - r := le_trans (Nat.sub_le k r) hk_nr
  have hpos1 : (Nat.choose (n - r) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk_nr).ne'
  have hpos2 : (Nat.choose (n - r) (k - r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkr_nr).ne'
  have h2 : Nat.choose n k * Nat.choose k r =
      Nat.choose n r * Nat.choose (n - r) (k - r) :=
    Nat.choose_mul (n := n) (k := k) (s := r) hrk
  have h4 : Nat.choose n k * Nat.choose (n - k) r =
      Nat.choose n r * Nat.choose (n - r) k := by
    have hm := Nat.choose_mul (n := n) (k := n - k) (s := r) (by omega)
    rw [Nat.choose_symm (by omega : k ≤ n)] at hm
    have hsub2 : n - k - r = n - (k + r) := by omega
    have hsub3 : (n - r).choose (n - (k + r)) = (n - r).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ n - r)]
      congr 1
      omega
    rw [hsub2, hsub3] at hm
    exact hm
  have hnr_pos : 0 < Nat.choose n r := Nat.choose_pos (by omega)
  have hid : Nat.choose (n - k) r * Nat.choose (n - r) (k - r) =
      Nat.choose k r * Nat.choose (n - r) k := by
    apply Nat.mul_left_cancel hnr_pos
    calc Nat.choose n r * (Nat.choose (n - k) r * Nat.choose (n - r) (k - r))
        = Nat.choose (n - k) r * (Nat.choose n r * Nat.choose (n - r) (k - r)) := by ring
      _ = Nat.choose (n - k) r * (Nat.choose n k * Nat.choose k r) := by rw [← h2]
      _ = Nat.choose k r * (Nat.choose n k * Nat.choose (n - k) r) := by ring
      _ = Nat.choose k r * (Nat.choose n r * Nat.choose (n - r) k) := by rw [h4]
      _ = Nat.choose n r * (Nat.choose k r * Nat.choose (n - r) k) := by ring
  have hidR : (Nat.choose (n - k) r : ℝ) * (Nat.choose (n - r) (k - r) : ℝ) =
      (Nat.choose k r : ℝ) * (Nat.choose (n - r) k : ℝ) := by
    exact_mod_cast hid
  simp only [sCoeff, ← div_eq_mul_inv]
  rw [div_eq_div_iff hpos1 hpos2]
  exact hidR

end DepthCoefficients

end Papers.arxiv_2606_28301
