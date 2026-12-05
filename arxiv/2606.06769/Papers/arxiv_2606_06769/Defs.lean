module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Stopping

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions for Conditionally Constrained Sequential Testing

This module defines the fundamental probability-theoretic, filtration, process, support-function,
and predictable-affine-product objects for `arXiv:2606.06769v2` (*Sequential testing of
conditionally constrained hypotheses*).

## Main declarations

- `Papers.arxiv_2606_06769.seqPrefix`, `Papers.arxiv_2606_06769.seqTail`,
  `Papers.arxiv_2606_06769.seqCons`, `Papers.arxiv_2606_06769.seqPrepend`,
  `Papers.arxiv_2606_06769.finPrefix`, `Papers.arxiv_2606_06769.seqFiltration`,
  `Papers.arxiv_2606_06769.finFiltration`: finite-prefix projections, path prepending, and the
  0-indexed natural filtration (`seqFiltration X 0 = ⊥`,
  `seqFiltration X (n + 1) = Filtration.piLE n`).
- `Papers.arxiv_2606_06769.IsNonnegProcess`,
  `Papers.arxiv_2606_06769.IsBoundedStoppingTime`,
  `Papers.arxiv_2606_06769.evalProcessAt`,
  `Papers.arxiv_2606_06769.shiftProcess`: nonnegative Borel processes, bounded stopping times,
  stopped-process evaluation, and path-shifted continuation processes.
- `Papers.arxiv_2606_06769.singleHyp`, `Papers.arxiv_2606_06769.condHyp`,
  `Papers.arxiv_2606_06769.finCondHyp`, `Papers.arxiv_2606_06769.IsSingleEVar`,
  `Papers.arxiv_2606_06769.IsSeqEProcess`: single-step and conditional constrained hypotheses
  `ℋ_{Φ,S}`, `ℋ_{Φ,S}^∞`, `ℋ_{Φ,S}^T`, e-variables, and e-processes.
- `Papers.arxiv_2606_06769.effDomain`, `Papers.arxiv_2606_06769.supportFun`,
  `Papers.arxiv_2606_06769.affineParamSet`, `Papers.arxiv_2606_06769.singleAffineEVar`,
  `Papers.arxiv_2606_06769.singleAffineEVarClass`: effective domain `𝒳_{Φ,S}`, support
  function `σ_{Φ,S}`, parameter set `Λ_{Φ,S}`, affine e-variables `e_λ`, and class `ℰ_{Λ_{Φ,S}}`.
- `Papers.arxiv_2606_06769.mulTop`, `Papers.arxiv_2606_06769.seqDom`,
  `Papers.arxiv_2606_06769.IsSeqAffineParam`,
  `Papers.arxiv_2606_06769.seqAffineProcess`,
  `Papers.arxiv_2606_06769.seqAffineEProcessClass`,
  `Papers.arxiv_2606_06769.DominatesAtLevel`: the `0 · ∞ = ∞` extended product `mulTop`,
  predictable parameter sequences `Λ_{Φ,S}^∞`, product processes `E^{λ^∞}` (`ℰ_{Λ_{Φ,S}}^∞`),
  and level-`T` domination.

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Section 2 (`Setting`): `seqPrefix`, `seqTail`, `seqFiltration`, `IsNonnegProcess`,
  `IsBoundedStoppingTime`, `evalProcessAt`, `singleHyp`, `condHyp`, `finCondHyp`, `IsSingleEVar`,
  `IsSeqEProcess`.
- Section 3 (`Single-step e-variable characterisation`): `effDomain`, `supportFun`,
  `affineParamSet`, `singleAffineEVar`, `singleAffineEVarClass`.
- Section 4 (`E-process characterisation`): `mulTop`, `seqDom`, `IsSeqAffineParam`,
  `seqAffineProcess`, `seqAffineEProcessClass`, `shiftProcess`, `DominatesAtLevel`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Path Projections, Prepending, and Filtrations -/

section PathFiltrations

variable {X : Type*}

/-- Projection of an infinite path `x : ℕ → X` onto its first `t` coordinates `Fin t → X`. -/
def seqPrefix (t : ℕ) (x : ℕ → X) : Fin t → X :=
  fun i ↦ x i.1

theorem seqPrefix_def (t : ℕ) : seqPrefix (X := X) t = fun x i ↦ x i.1 := by
  rfl

@[simp]
theorem seqPrefix_apply (t : ℕ) (x : ℕ → X) (i : Fin t) :
    seqPrefix t x i = x i.1 := by
  rfl

/-- Suffix of an infinite path `x : ℕ → X` starting at index `t`. -/
def seqTail (t : ℕ) (x : ℕ → X) : ℕ → X :=
  fun n ↦ x (t + n)

theorem seqTail_def (t : ℕ) : seqTail (X := X) t = fun x n ↦ x (t + n) := by
  rfl

@[simp]
theorem seqTail_apply (t : ℕ) (x : ℕ → X) (n : ℕ) :
    seqTail t x n = x (t + n) := by
  rfl

@[simp]
theorem seqTail_zero (x : ℕ → X) : seqTail 0 x = x := by
  ext n
  simp [seqTail]

/-- Prepend a single observation `x` onto an infinite tail `y : ℕ → X`. -/
def seqCons (x : X) (y : ℕ → X) : ℕ → X
  | 0 => x
  | n + 1 => y n

theorem seqCons_def (x : X) (y : ℕ → X) :
    seqCons x y = fun n ↦ Nat.casesOn n x y := by
  funext n
  cases n <;> rfl

@[simp]
theorem seqCons_zero (x : X) (y : ℕ → X) : seqCons x y 0 = x := by
  rfl

@[simp]
theorem seqCons_succ (x : X) (y : ℕ → X) (n : ℕ) : seqCons x y (n + 1) = y n := by
  rfl

@[simp]
theorem seqTail_one_seqCons (x : X) (y : ℕ → X) : seqTail 1 (seqCons x y) = y := by
  ext n
  simp [Nat.add_comm]

@[simp]
theorem seqCons_head_tail (x : ℕ → X) : seqCons (x 0) (seqTail 1 x) = x := by
  ext n
  cases n with
  | zero => simp
  | succ k => simp [Nat.add_comm]

/-- Concatenate a finite prefix `x : Fin t → X` and an infinite tail `y : ℕ → X`. -/
def seqPrepend (t : ℕ) (x : Fin t → X) (y : ℕ → X) : ℕ → X :=
  fun n ↦ if h : n < t then x ⟨n, h⟩ else y (n - t)

theorem seqPrepend_def (t : ℕ) (x : Fin t → X) (y : ℕ → X) :
    seqPrepend t x y = fun n ↦ if h : n < t then x ⟨n, h⟩ else y (n - t) := by
  rfl

@[simp]
theorem seqPrepend_lt {t n : ℕ} (h : n < t) (x : Fin t → X) (y : ℕ → X) :
    seqPrepend t x y n = x ⟨n, h⟩ := by
  simp [seqPrepend, h]

@[simp]
theorem seqPrepend_ge {t n : ℕ} (h : t ≤ n) (x : Fin t → X) (y : ℕ → X) :
    seqPrepend t x y n = y (n - t) := by
  simp [seqPrepend, not_lt_of_ge h]

@[simp]
theorem seqPrefix_seqPrepend (t : ℕ) (x : Fin t → X) (y : ℕ → X) :
    seqPrefix t (seqPrepend t x y) = x := by
  ext i
  simp [i.isLt]

@[simp]
theorem seqTail_seqPrepend (t : ℕ) (x : Fin t → X) (y : ℕ → X) :
    seqTail t (seqPrepend t x y) = y := by
  ext n
  simp

@[simp]
theorem seqPrepend_seqPrefix_seqTail (t : ℕ) (z : ℕ → X) :
    seqPrepend t (seqPrefix t z) (seqTail t z) = z := by
  ext n
  by_cases h : n < t
  · simp [h]
  · have hge : t ≤ n := le_of_not_gt h
    simp [hge, Nat.add_sub_cancel' hge]

@[simp]
theorem seqPrepend_zero (x : Fin 0 → X) (y : ℕ → X) :
    seqPrepend 0 x y = y := by
  ext n
  simp

theorem seqPrepend_one (x : X) (y : ℕ → X) :
    seqPrepend 1 (fun _ : Fin 1 ↦ x) y = seqCons x y := by
  ext n
  cases n with
  | zero => simp
  | succ k => simp

/-- Prefix projection from `Fin T → X` onto `Fin (min t T) → X`. -/
def finPrefix (T t : ℕ) (x : Fin T → X) : Fin (min t T) → X :=
  fun i ↦ x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_right t T)⟩

theorem finPrefix_def (T t : ℕ) :
    finPrefix (X := X) T t =
      fun x i ↦ x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_right t T)⟩ := by
  rfl

@[simp]
theorem finPrefix_apply (T t : ℕ) (x : Fin T → X) (i : Fin (min t T)) :
    finPrefix T t x i = x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_right t T)⟩ := by
  rfl

/-- Cylinder of `t`-tuples whose coordinates all belong to `D : Set X`. -/
def seqDom (D : Set X) (t : ℕ) : Set (Fin t → X) :=
  {x | ∀ i : Fin t, x i ∈ D}

theorem seqDom_def (D : Set X) (t : ℕ) : seqDom D t = {x | ∀ i : Fin t, x i ∈ D} := by
  rfl

@[simp]
theorem mem_seqDom_iff {D : Set X} {t : ℕ} {x : Fin t → X} :
    x ∈ seqDom D t ↔ ∀ i : Fin t, x i ∈ D := by
  exact Iff.rfl

@[simp]
theorem seqDom_zero (D : Set X) : seqDom D 0 = Set.univ := by
  ext x
  simp

section Measurable

variable [MeasurableSpace X]

@[fun_prop]
theorem measurable_seqPrefix (t : ℕ) : Measurable (seqPrefix (X := X) t) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

@[fun_prop]
theorem measurable_seqTail (t : ℕ) : Measurable (seqTail (X := X) t) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (t + n)

@[fun_prop]
theorem measurable_seqCons :
    Measurable (fun p : X × (ℕ → X) ↦ seqCons p.1 p.2) := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

@[fun_prop]
theorem measurable_seqCons_const (x : X) : Measurable (seqCons x) :=
  measurable_seqCons.comp (measurable_const.prodMk measurable_id)

@[fun_prop]
theorem measurable_seqPrepend (t : ℕ) :
    Measurable (fun p : (Fin t → X) × (ℕ → X) ↦ seqPrepend t p.1 p.2) := by
  refine Measurable.of_eval fun n ↦ ?_
  by_cases h : n < t
  · simp only [seqPrepend_def, h, ↓reduceDIte]
    exact (measurable_pi_apply (⟨n, h⟩ : Fin t)).comp measurable_fst
  · simp only [seqPrepend_def, h, ↓reduceDIte]
    exact (measurable_pi_apply (n - t)).comp measurable_snd

@[fun_prop]
theorem measurable_seqPrepend_const {t : ℕ} (x : Fin t → X) :
    Measurable (seqPrepend t x) :=
  (measurable_seqPrepend t).comp (measurable_const.prodMk measurable_id)

@[fun_prop]
theorem measurable_finPrefix (T t : ℕ) : Measurable (finPrefix (X := X) T t) :=
  Measurable.of_eval fun i ↦
    measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.isLt (Nat.min_le_right t T)⟩ : Fin T)

theorem measurableSet_seqDom {D : Set X} (hD : MeasurableSet D) (t : ℕ) :
    MeasurableSet (seqDom D t) := by
  have heq : seqDom D t = ⋂ i : Fin t, (fun x : Fin t → X ↦ x i) ⁻¹' D := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ hD.preimage (measurable_pi_apply i)

end Measurable

end PathFiltrations

section Filtrations

variable (X : Type*) [MeasurableSpace X]

/-- Natural 0-indexed filtration on `ℕ → X`, where stage `0` is `⊥` (trivial history `X^0`)
and stage `t ≥ 1` is `σ(X_1, …, X_t)`. -/
def seqFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → X)) where
  seq t := MeasurableSpace.pi.comap (seqPrefix t)
  mono' s t hst := by
    dsimp only
    have hcomp : seqPrefix (X := X) s =
        (fun (y : Fin t → X) (i : Fin s) ↦ y (Fin.castLE hst i)) ∘ seqPrefix t := by
      ext x i
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hst i)).comap_le
  le' t := (measurable_seqPrefix t).comap_le

theorem seqFiltration_apply (t : ℕ) :
    seqFiltration X t = MeasurableSpace.pi.comap (seqPrefix t) := by
  rfl

@[simp]
theorem seqFiltration_zero : seqFiltration X 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro s ⟨u, -, rfl⟩
  by_cases h : (Fin.elim0 : Fin 0 → X) ∈ u
  · convert MeasurableSet.univ
    ext x
    have hx : seqPrefix 0 x = Fin.elim0 := Subsingleton.elim _ _
    simp [hx, h]
  · convert MeasurableSet.empty
    ext x
    have hx : seqPrefix 0 x = Fin.elim0 := Subsingleton.elim _ _
    simp [hx, h]

theorem seqFiltration_succ (n : ℕ) :
    seqFiltration X (n + 1) = Filtration.piLE n := by
  rw [seqFiltration_apply, Filtration.piLE_eq_comap_frestrictLe]
  refine le_antisymm (Measurable.comap_le ?_) (Measurable.comap_le ?_)
  · let φ₁ : (Finset.Iic n → X) → (Fin (n + 1) → X) := fun f i ↦
      f ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
    have hφ₁ : Measurable φ₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hcomp : seqPrefix (X := X) (n + 1) =
        φ₁ ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ X) n := by
      ext x i
      rfl
    rw [hcomp]
    exact hφ₁.comp (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ X) n))
  · let φ₂ : (Fin (n + 1) → X) → (Finset.Iic n → X) := fun f i ↦
      f ⟨i.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp i.2)⟩
    have hφ₂ : Measurable φ₂ := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hcomp : Preorder.frestrictLe (π := fun _ : ℕ ↦ X) n =
        φ₂ ∘ seqPrefix (X := X) (n + 1) := by
      ext x i
      rfl
    rw [hcomp]
    exact hφ₂.comp (comap_measurable (seqPrefix (X := X) (n + 1)))

/-- Natural 0-indexed filtration on `Fin T → X`. -/
def finFiltration (T : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin T → X)) where
  seq t := MeasurableSpace.pi.comap (finPrefix T t)
  mono' s t hst := by
    dsimp only
    have hmin : min s T ≤ min t T := min_le_min_right T hst
    have hcomp : finPrefix (X := X) T s =
        (fun (y : Fin (min t T) → X) (i : Fin (min s T)) ↦ y (Fin.castLE hmin i)) ∘
          finPrefix T t := by
      ext x i
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hmin i)).comap_le
  le' t := (measurable_finPrefix T t).comap_le

theorem finFiltration_apply (T t : ℕ) :
    finFiltration X T t = MeasurableSpace.pi.comap (finPrefix T t) := by
  rfl

@[simp]
theorem finFiltration_zero (T : ℕ) : finFiltration X T 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro s ⟨u, -, rfl⟩
  have finPrefix_eq : ∀ y : Fin (min 0 T) → X, ∀ x : Fin T → X, finPrefix T 0 x = y := fun y x ↦
    funext fun i ↦ absurd (lt_of_lt_of_le i.isLt (Nat.min_le_left 0 T)) (Nat.not_lt_zero i.1)
  by_cases h : ∃ y : Fin (min 0 T) → X, y ∈ u
  · obtain ⟨y, hy⟩ := h
    convert MeasurableSet.univ
    ext x
    simp [finPrefix_eq y x, hy]
  · convert MeasurableSet.empty
    ext x
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h ⟨finPrefix T 0 x, hx⟩

end Filtrations

/-! ### Nonnegative Processes, Bounded Stopping Times, and Stopped Evaluation -/

section Processes

variable {X : Type*}

/-- A nonnegative Borel process `(E_t)_{t ≥ 0}` on `X`. -/
def IsNonnegProcess [MeasurableSpace X] (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) : Prop :=
  ∀ t : ℕ, Measurable (E t)

theorem isNonnegProcess_def [MeasurableSpace X] (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) :
    IsNonnegProcess E = ∀ t : ℕ, Measurable (E t) := by
  rfl

@[simp]
theorem isNonnegProcess_iff [MeasurableSpace X] {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    IsNonnegProcess E ↔ ∀ t : ℕ, Measurable (E t) := by
  exact Iff.rfl

/-- A bounded stopping time with respect to `seqFiltration X`. -/
def IsBoundedStoppingTime [MeasurableSpace X] (τ : (ℕ → X) → WithTop ℕ) : Prop :=
  IsStoppingTime (seqFiltration X) τ ∧ ∃ T : ℕ, ∀ x, τ x ≤ T

theorem isBoundedStoppingTime_def [MeasurableSpace X] (τ : (ℕ → X) → WithTop ℕ) :
    IsBoundedStoppingTime τ = (IsStoppingTime (seqFiltration X) τ ∧ ∃ T : ℕ, ∀ x, τ x ≤ T) := by
  rfl

@[simp]
theorem isBoundedStoppingTime_iff [MeasurableSpace X] {τ : (ℕ → X) → WithTop ℕ} :
    IsBoundedStoppingTime τ ↔ IsStoppingTime (seqFiltration X) τ ∧ ∃ T : ℕ, ∀ x, τ x ≤ T := by
  exact Iff.rfl

theorem isBoundedStoppingTime_const [MeasurableSpace X] (T : ℕ) :
    IsBoundedStoppingTime (fun _ : ℕ → X ↦ (T : WithTop ℕ)) :=
  ⟨isStoppingTime_const (seqFiltration X) T, T, fun _ ↦ le_rfl⟩

/-- Evaluate a nonnegative process `E` at a random time `τ : (ℕ → X) → WithTop ℕ`, returning
`0` if `τ x = ⊤`. -/
def evalProcessAt (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) (τ : (ℕ → X) → WithTop ℕ)
    (x : ℕ → X) : ℝ≥0∞ :=
  match τ x with
  | ⊤ => 0
  | (t : ℕ) => E t (seqPrefix t x)

theorem evalProcessAt_def (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) (τ : (ℕ → X) → WithTop ℕ) :
    evalProcessAt E τ = fun x ↦ match τ x with | ⊤ => 0 | (t : ℕ) => E t (seqPrefix t x) := by
  rfl

theorem evalProcessAt_coe {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} {τ : (ℕ → X) → WithTop ℕ}
    {x : ℕ → X} {t : ℕ} (h : τ x = t) :
    evalProcessAt E τ x = E t (seqPrefix t x) := by
  simp [evalProcessAt, h]

@[simp]
theorem evalProcessAt_const (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) (t : ℕ) (x : ℕ → X) :
    evalProcessAt E (fun _ ↦ (t : WithTop ℕ)) x = E t (seqPrefix t x) := by
  rfl

theorem evalProcessAt_top {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} {τ : (ℕ → X) → WithTop ℕ}
    {x : ℕ → X} (h : τ x = ⊤) :
    evalProcessAt E τ x = 0 := by
  simp [evalProcessAt, h]

theorem measurable_evalProcessAt [MeasurableSpace X]
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsNonnegProcess E)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (seqFiltration X) τ) :
    Measurable (evalProcessAt E τ) := by
  classical
  intro s hs
  have hpre : evalProcessAt E τ ⁻¹' s =
      (if (0 : ℝ≥0∞) ∈ s then {x | τ x = ⊤} else ∅) ∪
        ⋃ t : ℕ, {x | τ x = t} ∩ (seqPrefix t) ⁻¹' (E t ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    cases hx : τ x with
    | top =>
      rw [evalProcessAt_top hx]
      by_cases h0 : (0 : ℝ≥0∞) ∈ s <;> simp [hx, h0]
    | coe t =>
      rw [evalProcessAt_coe hx]
      by_cases h0 : (0 : ℝ≥0∞) ∈ s <;> simp [hx, h0]
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun t ↦ ?_)
  · by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · simp only [h0, ↓reduceIte]
      have htop : {x : ℕ → X | τ x = ⊤} = (⋃ t : ℕ, {x | τ x = t})ᶜ := by
        ext x
        cases hτx : τ x with
        | top => simp [hτx]
        | coe a => exact ⟨fun h ↦ absurd (hτx.symm.trans h) WithTop.coe_ne_top,
            fun h ↦ absurd (Set.mem_iUnion.mpr ⟨a, hτx⟩) h⟩
      rw [htop]
      refine MeasurableSet.compl (MeasurableSet.iUnion fun t ↦ ?_)
      exact (seqFiltration X).le t _ (hτ.measurableSet_eq_of_countable t)
    · simp [h0]
  · exact ((seqFiltration X).le t _ (hτ.measurableSet_eq_of_countable t)).inter
      ((hE t hs).preimage (measurable_seqPrefix t))

/-- Continuation process `E^{x^t}` obtained by conditioning the first `t` steps on
`x : Fin t → X`. -/
def shiftProcess {t : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (x : Fin t → X) :
    (s : ℕ) → (Fin s → X) → ℝ≥0∞ :=
  fun s y ↦ E (t + s) (Fin.append x y)

theorem shiftProcess_def {t : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (x : Fin t → X) :
    shiftProcess E x = fun s y ↦ E (t + s) (Fin.append x y) := by
  rfl

@[simp]
theorem shiftProcess_apply {t : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (x : Fin t → X)
    (s : ℕ) (y : Fin s → X) :
    shiftProcess E x s y = E (t + s) (Fin.append x y) := by
  rfl

theorem shiftProcess_zero {t : ℕ} (E : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (x : Fin t → X)
    (y : Fin 0 → X) :
    shiftProcess E x 0 y = E t x := by
  have heq : Fin.append x y = x := by
    ext i
    rw [show i = Fin.castAdd 0 ⟨i.1, i.isLt⟩ from Fin.ext rfl, Fin.append_left]
    rfl
  simp [shiftProcess, heq]

theorem IsNonnegProcess.shift [MeasurableSpace X] {t : ℕ}
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsNonnegProcess E) (x : Fin t → X) :
    IsNonnegProcess (shiftProcess E x) := by
  intro s
  have happ : Measurable (fun y : Fin s → X ↦ Fin.append x y) := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
    · simp
    · simpa using measurable_pi_apply k
  exact (hE (t + s)).comp happ

end Processes

/-! ### Constrained Hypotheses, E-Variables, and E-Processes -/

section Hypotheses

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Single-step constrained hypothesis `ℋ_{Φ, S}` of probability measures with integrable `Φ`
and mean `E_P[Φ] ∈ S`. -/
def singleHyp (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (Measure X) :=
  {P | IsProbabilityMeasure P ∧ Integrable Phi P ∧ (∫ x, Phi x ∂P) ∈ S}

theorem singleHyp_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    singleHyp Phi S =
      {P | IsProbabilityMeasure P ∧ Integrable Phi P ∧ (∫ x, Phi x ∂P) ∈ S} := by
  rfl

@[simp]
theorem mem_singleHyp_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {P : Measure X} :
    P ∈ singleHyp Phi S ↔
      IsProbabilityMeasure P ∧ Integrable Phi P ∧ (∫ x, Phi x ∂P) ∈ S := by
  exact Iff.rfl

theorem singleHyp_mono {Phi : X → Fin m → ℝ} {S₁ S₂ : Set (Fin m → ℝ)} (hS : S₁ ⊆ S₂) :
    singleHyp Phi S₁ ⊆ singleHyp Phi S₂ :=
  fun _ hP ↦ ⟨hP.1, hP.2.1, hS hP.2.2⟩

/-- Infinite-horizon conditional constrained hypothesis `ℋ_{Φ, S}^∞`. -/
def condHyp (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (Measure (ℕ → X)) :=
  {P | IsProbabilityMeasure P ∧ ∀ t : ℕ,
    Integrable (fun ω ↦ Phi (ω t)) P ∧
      ∀ᵐ ω ∂P, P[fun ω' ↦ Phi (ω' t) | seqFiltration X t] ω ∈ S}

theorem condHyp_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    condHyp Phi S =
      {P | IsProbabilityMeasure P ∧ ∀ t : ℕ,
        Integrable (fun ω ↦ Phi (ω t)) P ∧
          ∀ᵐ ω ∂P, P[fun ω' ↦ Phi (ω' t) | seqFiltration X t] ω ∈ S} := by
  rfl

@[simp]
theorem mem_condHyp_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {P : Measure (ℕ → X)} :
    P ∈ condHyp Phi S ↔
      IsProbabilityMeasure P ∧ ∀ t : ℕ,
        Integrable (fun ω ↦ Phi (ω t)) P ∧
          ∀ᵐ ω ∂P, P[fun ω' ↦ Phi (ω' t) | seqFiltration X t] ω ∈ S := by
  exact Iff.rfl

theorem condHyp_mono {Phi : X → Fin m → ℝ} {S₁ S₂ : Set (Fin m → ℝ)} (hS : S₁ ⊆ S₂) :
    condHyp Phi S₁ ⊆ condHyp Phi S₂ := fun _ hP ↦
  ⟨hP.1, fun t ↦ ⟨(hP.2 t).1, (hP.2 t).2.mono fun _ hω ↦ hS hω⟩⟩

theorem map_eval_zero_mem_singleHyp_of_mem_condHyp {Phi : X → Fin m → ℝ}
    {S : Set (Fin m → ℝ)} {P : Measure (ℕ → X)} (hPhi : Measurable Phi)
    (hP : P ∈ condHyp Phi S) :
    P.map (fun ω ↦ ω 0) ∈ singleHyp Phi S := by
  have : IsProbabilityMeasure P := hP.1
  have hmeas0 : Measurable (fun ω : ℕ → X ↦ ω 0) := measurable_pi_apply 0
  have hint0 : Integrable (fun ω ↦ Phi (ω 0)) P := (hP.2 0).1
  have hint_map : Integrable Phi (P.map fun ω ↦ ω 0) :=
    (integrable_map_measure hPhi.aestronglyMeasurable hmeas0.aemeasurable).mpr hint0
  have heq : ∫ x, Phi x ∂(P.map fun ω ↦ ω 0) = ∫ ω, Phi (ω 0) ∂P :=
    integral_map hmeas0.aemeasurable hPhi.aestronglyMeasurable
  have hcond0 : P[fun ω' ↦ Phi (ω' 0) | seqFiltration X 0] =
      fun _ ↦ ∫ ω, Phi (ω 0) ∂P := by
    rw [seqFiltration_zero, condExp_bot']
    simp
  have hS0 : ∀ᵐ ω ∂P, (∫ ω', Phi (ω' 0) ∂P) ∈ S := by
    simpa [hcond0] using (hP.2 0).2
  exact ⟨(Measure.isProbabilityMeasure_map_iff hmeas0.aemeasurable).mpr hP.1, hint_map,
    heq ▸ hS0.exists.choose_spec⟩

/-- Finite-horizon conditional constrained hypothesis `ℋ_{Φ, S}^T`. -/
def finCondHyp (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ) :
    Set (Measure (Fin T → X)) :=
  {P | IsProbabilityMeasure P ∧ ∀ t : Fin T,
    Integrable (fun x ↦ Phi (x t)) P ∧
      ∀ᵐ x ∂P, P[fun y ↦ Phi (y t) | finFiltration X T t.1] x ∈ S}

theorem finCondHyp_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ) :
    finCondHyp Phi S T =
      {P | IsProbabilityMeasure P ∧ ∀ t : Fin T,
        Integrable (fun x ↦ Phi (x t)) P ∧
          ∀ᵐ x ∂P, P[fun y ↦ Phi (y t) | finFiltration X T t.1] x ∈ S} := by
  rfl

@[simp]
theorem mem_finCondHyp_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {P : Measure (Fin T → X)} :
    P ∈ finCondHyp Phi S T ↔
      IsProbabilityMeasure P ∧ ∀ t : Fin T,
        Integrable (fun x ↦ Phi (x t)) P ∧
          ∀ᵐ x ∂P, P[fun y ↦ Phi (y t) | finFiltration X T t.1] x ∈ S := by
  exact Iff.rfl

theorem finCondHyp_mono {Phi : X → Fin m → ℝ} {S₁ S₂ : Set (Fin m → ℝ)} {T : ℕ}
    (hS : S₁ ⊆ S₂) :
    finCondHyp Phi S₁ T ⊆ finCondHyp Phi S₂ T := fun _ hP ↦
  ⟨hP.1, fun t ↦ ⟨(hP.2 t).1, (hP.2 t).2.mono fun _ hx ↦ hS hx⟩⟩

/-- A single-step e-variable `E : X → [0, ∞]` for a hypothesis `H ⊆ 𝒫(X)`. -/
def IsSingleEVar (H : Set (Measure X)) (E : X → ℝ≥0∞) : Prop :=
  Measurable E ∧ ∀ P ∈ H, ∫⁻ x, E x ∂P ≤ 1

theorem isSingleEVar_def (H : Set (Measure X)) (E : X → ℝ≥0∞) :
    IsSingleEVar H E = (Measurable E ∧ ∀ P ∈ H, ∫⁻ x, E x ∂P ≤ 1) := by
  rfl

@[simp]
theorem isSingleEVar_iff {H : Set (Measure X)} {E : X → ℝ≥0∞} :
    IsSingleEVar H E ↔ Measurable E ∧ ∀ P ∈ H, ∫⁻ x, E x ∂P ≤ 1 := by
  exact Iff.rfl

theorem IsSingleEVar.mono {H₁ H₂ : Set (Measure X)} (hH : H₁ ⊆ H₂)
    {E : X → ℝ≥0∞} (hE : IsSingleEVar H₂ E) :
    IsSingleEVar H₁ E :=
  ⟨hE.1, fun P hP ↦ hE.2 P (hH hP)⟩

/-- A sequential e-process `E = (E_t)_{t ≥ 0}` for a hypothesis `H ⊆ 𝒫(X^∞)`. -/
def IsSeqEProcess (H : Set (Measure (ℕ → X))) (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) : Prop :=
  IsNonnegProcess E ∧ (∀ x₀ : Fin 0 → X, E 0 x₀ ≤ 1) ∧
    ∀ P ∈ H, ∀ τ : (ℕ → X) → WithTop ℕ, IsBoundedStoppingTime τ →
      ∫⁻ ω, evalProcessAt E τ ω ∂P ≤ 1

theorem isSeqEProcess_def (H : Set (Measure (ℕ → X)))
    (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞) :
    IsSeqEProcess H E = (IsNonnegProcess E ∧ (∀ x₀ : Fin 0 → X, E 0 x₀ ≤ 1) ∧
      ∀ P ∈ H, ∀ τ : (ℕ → X) → WithTop ℕ, IsBoundedStoppingTime τ →
        ∫⁻ ω, evalProcessAt E τ ω ∂P ≤ 1) := by
  rfl

@[simp]
theorem isSeqEProcess_iff {H : Set (Measure (ℕ → X))}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    IsSeqEProcess H E ↔ IsNonnegProcess E ∧ (∀ x₀ : Fin 0 → X, E 0 x₀ ≤ 1) ∧
      ∀ P ∈ H, ∀ τ : (ℕ → X) → WithTop ℕ, IsBoundedStoppingTime τ →
        ∫⁻ ω, evalProcessAt E τ ω ∂P ≤ 1 := by
  exact Iff.rfl

theorem IsSeqEProcess.mono {H₁ H₂ : Set (Measure (ℕ → X))} (hH : H₁ ⊆ H₂)
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsSeqEProcess H₂ E) :
    IsSeqEProcess H₁ E :=
  ⟨hE.1, hE.2.1, fun P hP τ hτ ↦ hE.2.2 P (hH hP) τ hτ⟩

theorem IsSeqEProcess.init_le_one {H : Set (Measure (ℕ → X))}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} (hE : IsSeqEProcess H E) (x₀ : Fin 0 → X) :
    E 0 x₀ ≤ 1 :=
  hE.2.1 x₀

end Hypotheses

/-! ### Effective Domain, Support Function, Affine E-Variables, and Product Processes -/

section AffineEProcesses

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Effective domain `𝒳_{Φ, S}` of points receiving positive mass under some `P ∈ ℋ_{Φ, S}`. -/
def effDomain (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set X :=
  {x | ∃ P ∈ singleHyp Phi S, 0 < P {x}}

theorem effDomain_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    effDomain Phi S = {x | ∃ P ∈ singleHyp Phi S, 0 < P {x}} := by
  rfl

@[simp]
theorem mem_effDomain_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {x : X} :
    x ∈ effDomain Phi S ↔ ∃ P ∈ singleHyp Phi S, 0 < P {x} := by
  exact Iff.rfl

/-- Support function `σ_{Φ, S}(λ) = sup_{y ∈ S ∩ aff Φ(𝒳_{Φ, S})} λ · y` in `[-∞, ∞]`. -/
noncomputable def supportFun (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : Fin m → ℝ) : EReal :=
  ⨆ y ∈ S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)),
    ((dotProduct lam y : ℝ) : EReal)

theorem supportFun_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    supportFun Phi S = fun lam ↦
      ⨆ y ∈ S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)),
        ((dotProduct lam y : ℝ) : EReal) := by
  rfl

theorem supportFun_apply (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (lam : Fin m → ℝ) :
    supportFun Phi S lam =
      ⨆ y ∈ S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)),
        ((dotProduct lam y : ℝ) : EReal) := by
  rfl

theorem lowerSemicontinuous_supportFun (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    LowerSemicontinuous (supportFun Phi S) := by
  rw [supportFun_def]
  refine lowerSemicontinuous_iSup fun y ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  refine Continuous.lowerSemicontinuous ?_
  refine continuous_coe_real_ereal.comp ?_
  simp only [dotProduct]
  fun_prop

@[fun_prop]
theorem measurable_supportFun (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    Measurable (supportFun Phi S) :=
  (lowerSemicontinuous_supportFun Phi S).measurable

/-- Parameter set `Λ_{Φ, S} = {λ ∈ ℝ^m | ∀ x ∈ 𝒳_{Φ, S}, σ_{Φ, S}(λ) ≤ 1 + λ · Φ(x)}`. -/
def affineParamSet (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {lam | ∀ x ∈ effDomain Phi S,
    supportFun Phi S lam ≤ ((1 + dotProduct lam (Phi x) : ℝ) : EReal)}

theorem affineParamSet_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    affineParamSet Phi S =
      {lam | ∀ x ∈ effDomain Phi S,
        supportFun Phi S lam ≤ ((1 + dotProduct lam (Phi x) : ℝ) : EReal)} := by
  rfl

@[simp]
theorem mem_affineParamSet_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {lam : Fin m → ℝ} :
    lam ∈ affineParamSet Phi S ↔
      ∀ x ∈ effDomain Phi S,
        supportFun Phi S lam ≤ ((1 + dotProduct lam (Phi x) : ℝ) : EReal) := by
  exact Iff.rfl

theorem zero_mem_affineParamSet (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    (0 : Fin m → ℝ) ∈ affineParamSet Phi S := by
  intro x _
  rw [supportFun_apply]
  simp only [_root_.zero_dotProduct, EReal.coe_zero, add_zero, EReal.coe_one]
  exact iSup₂_le fun _ _ ↦ zero_le_one

/-- Single-step affine e-variable `e_λ` valued in `[0, ∞]`, equal to `+∞` outside `𝒳_{Φ, S}`
(and guarding `σ_{Φ, S}(λ) = ±∞` without real totalization). -/
noncomputable def singleAffineEVar (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : Fin m → ℝ) (x : X) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  if x ∈ effDomain Phi S then
    if supportFun Phi S lam = ⊤ then 0
    else if supportFun Phi S lam = ⊥ then ⊤
    else ENNReal.ofReal ((1 : ℝ) + dotProduct lam (Phi x) - (supportFun Phi S lam).toReal)
  else ⊤

theorem singleAffineEVar_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (lam : Fin m → ℝ) :
    singleAffineEVar Phi S lam = fun x ↦
      let _ := Classical.propDecidable
      if x ∈ effDomain Phi S then
        if supportFun Phi S lam = ⊤ then 0
        else if supportFun Phi S lam = ⊥ then ⊤
        else ENNReal.ofReal ((1 : ℝ) + dotProduct lam (Phi x) - (supportFun Phi S lam).toReal)
      else ⊤ := by
  rfl

theorem singleAffineEVar_of_mem_of_ne {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : Fin m → ℝ} {x : X} (hx : x ∈ effDomain Phi S)
    (hbot : supportFun Phi S lam ≠ ⊥) (htop : supportFun Phi S lam ≠ ⊤) :
    singleAffineEVar Phi S lam x =
      ENNReal.ofReal ((1 : ℝ) + dotProduct lam (Phi x) - (supportFun Phi S lam).toReal) := by
  classical
  simp [singleAffineEVar_def, hx, hbot, htop]

theorem singleAffineEVar_of_notMem {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : Fin m → ℝ} {x : X} (hx : x ∉ effDomain Phi S) :
    singleAffineEVar Phi S lam x = ⊤ := by
  classical
  simp [singleAffineEVar, hx]

@[fun_prop]
theorem measurable_singleAffineEVar {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hXP : MeasurableSet (effDomain Phi S)) (lam : Fin m → ℝ) :
    Measurable (singleAffineEVar Phi S lam) := by
  classical
  rw [singleAffineEVar_def]
  refine Measurable.ite hXP ?_ measurable_const
  by_cases htop : supportFun Phi S lam = ⊤
  · simp [htop]
  · by_cases hbot : supportFun Phi S lam = ⊥
    · simp [hbot]
    · simp only [htop, hbot, ↓reduceIte]
      refine ENNReal.measurable_ofReal.comp ?_
      have hdot : Measurable fun x : X ↦ dotProduct lam (Phi x) := by
        simp only [dotProduct]
        fun_prop
      exact (measurable_const.add hdot).sub measurable_const

theorem measurable_singleAffineEVar_uncurry {Y : Type*} [MeasurableSpace Y]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hXP : MeasurableSet (effDomain Phi S))
    {lam : Y → Fin m → ℝ} (hlam : Measurable lam) :
    Measurable (fun p : Y × X ↦ singleAffineEVar Phi S (lam p.1) p.2) := by
  classical
  have hrewrite : (fun p : Y × X ↦ singleAffineEVar Phi S (lam p.1) p.2) = fun p : Y × X ↦
      if p.2 ∈ effDomain Phi S then
        if supportFun Phi S (lam p.1) = ⊤ then 0
        else if supportFun Phi S (lam p.1) = ⊥ then ⊤
        else ENNReal.ofReal
          ((1 : ℝ) + dotProduct (lam p.1) (Phi p.2) - (supportFun Phi S (lam p.1)).toReal)
      else ⊤ := by
    ext ⟨y, x⟩
    rw [singleAffineEVar_def]
    by_cases hx : x ∈ effDomain Phi S <;>
      by_cases htop : supportFun Phi S (lam y) = ⊤ <;>
      by_cases hbot : supportFun Phi S (lam y) = ⊥ <;>
      simp [hx, htop, hbot]
  rw [hrewrite]
  have hsup_meas : Measurable fun p : Y × X ↦ supportFun Phi S (lam p.1) :=
    (measurable_supportFun Phi S).comp (hlam.comp measurable_fst)
  have htop : MeasurableSet {p : Y × X | supportFun Phi S (lam p.1) = ⊤} :=
    hsup_meas (measurableSet_singleton ⊤)
  have hbot : MeasurableSet {p : Y × X | supportFun Phi S (lam p.1) = ⊥} :=
    hsup_meas (measurableSet_singleton ⊥)
  have hdot : Measurable fun p : Y × X ↦ dotProduct (lam p.1) (Phi p.2) := by
    simp only [dotProduct]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp (hlam.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp (hPhi.comp measurable_snd))
  have hreal : Measurable fun p : Y × X ↦
      ENNReal.ofReal
        ((1 : ℝ) + dotProduct (lam p.1) (Phi p.2) - (supportFun Phi S (lam p.1)).toReal) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.add hdot).sub (measurable_ereal_toReal.comp hsup_meas))
  exact Measurable.ite (hXP.preimage measurable_snd)
    (Measurable.ite htop measurable_const (Measurable.ite hbot measurable_const hreal))
    measurable_const

/-- Class `ℰ_{Λ_{Φ, S}}` of single-step affine e-variables. -/
def singleAffineEVarClass (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (X → ℝ≥0∞) :=
  {E | ∃ lam ∈ affineParamSet Phi S, E = singleAffineEVar Phi S lam}

theorem singleAffineEVarClass_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    singleAffineEVarClass Phi S =
      {E | ∃ lam ∈ affineParamSet Phi S, E = singleAffineEVar Phi S lam} := by
  rfl

@[simp]
theorem mem_singleAffineEVarClass_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {E : X → ℝ≥0∞} :
    E ∈ singleAffineEVarClass Phi S ↔
      ∃ lam ∈ affineParamSet Phi S, E = singleAffineEVar Phi S lam := by
  exact Iff.rfl

/-- Extended multiplication on `[0, ∞]` satisfying the paper's `0 · ∞ = ∞` convention. -/
noncomputable def mulTop (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = ⊤ ∨ b = ⊤ then ⊤ else a * b

theorem mulTop_def (a b : ℝ≥0∞) :
    mulTop a b = if a = ⊤ ∨ b = ⊤ then ⊤ else a * b := by
  rfl

@[simp]
theorem mulTop_top_left (b : ℝ≥0∞) : mulTop ⊤ b = ⊤ := by
  simp [mulTop]

@[simp]
theorem mulTop_top_right (a : ℝ≥0∞) : mulTop a ⊤ = ⊤ := by
  simp [mulTop]

theorem mulTop_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    mulTop a b = a * b := by
  simp [mulTop, ha, hb]

theorem mulTop_comm (a b : ℝ≥0∞) : mulTop a b = mulTop b a := by
  by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤ <;> simp [mulTop, ha, hb, mul_comm]

theorem mulTop_assoc (a b c : ℝ≥0∞) : mulTop (mulTop a b) c = mulTop a (mulTop b c) := by
  by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤ <;> by_cases hc : c = ⊤ <;>
    simp [mulTop, ha, hb, hc, ENNReal.mul_eq_top, mul_assoc]

@[simp]
theorem mulTop_one_left (b : ℝ≥0∞) : mulTop 1 b = b := by
  by_cases hb : b = ⊤ <;> simp [mulTop, hb]

@[simp]
theorem mulTop_one_right (a : ℝ≥0∞) : mulTop a 1 = a := by
  by_cases ha : a = ⊤ <;> simp [mulTop, ha]

theorem mulTop_mono {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    mulTop a₁ b₁ ≤ mulTop a₂ b₂ := by
  by_cases h1 : a₁ = ⊤ ∨ b₁ = ⊤
  · rcases h1 with rfl | rfl
    · rw [top_le_iff.mp ha]; simp
    · rw [top_le_iff.mp hb]; simp
  · push Not at h1
    rw [mulTop_of_ne_top h1.1 h1.2]
    by_cases h2 : a₂ = ⊤ ∨ b₂ = ⊤
    · simp [mulTop, h2]
    · push Not at h2
      rw [mulTop_of_ne_top h2.1 h2.2]
      exact mul_le_mul' ha hb

theorem measurable_mulTop {Y : Type*} [MeasurableSpace Y] {f g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y ↦ mulTop (f y) (g y) := by
  have htop : MeasurableSet {y : Y | f y = ⊤ ∨ g y = ⊤} :=
    (hf (measurableSet_singleton ⊤)).union (hg (measurableSet_singleton ⊤))
  simp_rw [mulTop_def]
  exact Measurable.ite htop measurable_const (hf.mul hg)

/-- Admissible predictable affine parameter sequence `λ^∞ ∈ Λ_{Φ, S}^∞`, represented at step
`t` (`λ_{t+1}`) by Borel maps `(Fin t → X) → ℝ^m` taking values in `Λ_{Φ, S}` on `𝒳_{Φ, S}^t`. -/
def IsSeqAffineParam (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) : Prop :=
  ∀ t : ℕ, Measurable (lam t) ∧ ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S

theorem isSeqAffineParam_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) :
    IsSeqAffineParam Phi S lam =
      (∀ t : ℕ, Measurable (lam t) ∧
        ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S) := by
  rfl

@[simp]
theorem isSeqAffineParam_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} :
    IsSeqAffineParam Phi S lam ↔
      ∀ t : ℕ, Measurable (lam t) ∧
        ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S := by
  exact Iff.rfl

/-- Predictable product process `E^{λ^∞}` defined recursively using `mulTop` (`0 · ∞ = ∞`). -/
noncomputable def seqAffineProcess (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) :
    (t : ℕ) → (Fin t → X) → ℝ≥0∞
  | 0, _ => 1
  | t + 1, x =>
      let _ := Classical.propDecidable
      let prev : Fin t → X := fun i ↦ x i.castSucc
      if prev ∈ seqDom (effDomain Phi S) t then
        mulTop (seqAffineProcess Phi S lam t prev)
          (singleAffineEVar Phi S (lam t prev) (x (Fin.last t)))
      else ⊤

theorem seqAffineProcess_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) :
    seqAffineProcess Phi S lam = fun t ↦ Nat.rec (fun _ ↦ 1)
      (fun t ih x ↦
        let _ := Classical.propDecidable
        let prev : Fin t → X := fun i ↦ x i.castSucc
        if prev ∈ seqDom (effDomain Phi S) t then
          mulTop (ih prev) (singleAffineEVar Phi S (lam t prev) (x (Fin.last t)))
        else ⊤) t := by
  funext t x
  induction t with
  | zero => rfl
  | succ t ih => simp [seqAffineProcess, ih]

@[simp]
theorem seqAffineProcess_zero (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) (x : Fin 0 → X) :
    seqAffineProcess Phi S lam 0 x = 1 := by
  rfl

@[simp]
theorem seqAffineProcess_succ (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) (t : ℕ) (x : Fin (t + 1) → X) :
    seqAffineProcess Phi S lam (t + 1) x =
      let _ := Classical.propDecidable
      let prev : Fin t → X := fun i ↦ x i.castSucc
      if prev ∈ seqDom (effDomain Phi S) t then
        mulTop (seqAffineProcess Phi S lam t prev)
          (singleAffineEVar Phi S (lam t prev) (x (Fin.last t)))
      else ⊤ := by
  rfl

theorem seqAffineProcess_of_notMem_seqDom {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} :
    ∀ {t : ℕ} {x : Fin t → X}, x ∉ seqDom (effDomain Phi S) t →
      seqAffineProcess Phi S lam t x = ⊤
  | 0, x, hx => by simp at hx
  | t + 1, x, hx => by
    classical
    rw [seqAffineProcess_succ]
    by_cases hprev : (fun i : Fin t ↦ x i.castSucc) ∈ seqDom (effDomain Phi S) t
    · have hlast : x (Fin.last t) ∉ effDomain Phi S := by
        intro hmem
        apply hx
        intro i
        refine Fin.lastCases ?_ (fun j ↦ hprev j) i
        exact hmem
      simp [hprev, singleAffineEVar_of_notMem hlast]
    · simp [hprev]

theorem seqAffineProcess_congr_lt {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {lam₁ lam₂ : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} {T : ℕ}
    (hcongr : ∀ t < T, lam₁ t = lam₂ t) :
    ∀ t ≤ T, seqAffineProcess Phi S lam₁ t = seqAffineProcess Phi S lam₂ t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := seqAffineProcess_congr_lt (Phi := Phi) (S := S) hcongr t (Nat.le_of_succ_le ht)
    have hlam : lam₁ t = lam₂ t := hcongr t ht
    ext x
    simp only [seqAffineProcess_succ, ih, hlam]

theorem isNonnegProcess_seqAffineProcess {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hXP : MeasurableSet (effDomain Phi S))
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} (hlam : ∀ t, Measurable (lam t)) :
    IsNonnegProcess (seqAffineProcess Phi S lam) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    classical
    have hprev : Measurable (fun x : Fin (t + 1) → X ↦ fun i : Fin t ↦ x i.castSucc) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have hlast : Measurable (fun x : Fin (t + 1) → X ↦ x (Fin.last t)) :=
      measurable_pi_apply (Fin.last t)
    have hsingle : Measurable fun x : Fin (t + 1) → X ↦
        singleAffineEVar Phi S (lam t fun i ↦ x i.castSucc) (x (Fin.last t)) :=
      (measurable_singleAffineEVar_uncurry hPhi hXP (hlam t)).comp (hprev.prodMk hlast)
    have hfun : seqAffineProcess Phi S lam (t + 1) = fun x ↦
        if (fun i : Fin t ↦ x i.castSucc) ∈ seqDom (effDomain Phi S) t then
          mulTop (seqAffineProcess Phi S lam t fun i ↦ x i.castSucc)
            (singleAffineEVar Phi S (lam t fun i ↦ x i.castSucc) (x (Fin.last t)))
        else ⊤ := by
      funext x
      exact seqAffineProcess_succ Phi S lam t x
    rw [hfun]
    exact Measurable.ite ((measurableSet_seqDom hXP t).preimage hprev)
      (measurable_mulTop (ih.comp hprev) hsingle) measurable_const

/-- Class `ℰ_{Λ_{Φ, S}}^∞` of predictable affine e-processes. -/
def seqAffineEProcessClass (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    Set ((t : ℕ) → (Fin t → X) → ℝ≥0∞) :=
  {E | ∃ lam, IsSeqAffineParam Phi S lam ∧ E = seqAffineProcess Phi S lam}

theorem seqAffineEProcessClass_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    seqAffineEProcessClass Phi S =
      {E | ∃ lam, IsSeqAffineParam Phi S lam ∧ E = seqAffineProcess Phi S lam} := by
  rfl

@[simp]
theorem mem_seqAffineEProcessClass_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞} :
    E ∈ seqAffineEProcessClass Phi S ↔
      ∃ lam, IsSeqAffineParam Phi S lam ∧ E = seqAffineProcess Phi S lam := by
  exact Iff.rfl

/-- Domination of `E` at level `T` by a predictable sequence `λ`: for all `1 ≤ t ≤ T`, all
histories `x^t ∈ X^t`, all `Q ∈ ℋ_{Φ, S}^∞`, and all bounded stopping times `τ`,
`E_Q[E^{x^t}_τ] ≤ E_t^λ(x^t)`. -/
def DominatesAtLevel (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞)
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) (T : ℕ) : Prop :=
  (∀ t < T, Measurable (lam t) ∧
    ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S) ∧
    ∀ t, 1 ≤ t → t ≤ T → ∀ x : Fin t → X,
      ∀ Q ∈ condHyp Phi S, ∀ τ : (ℕ → X) → WithTop ℕ, IsBoundedStoppingTime τ →
        ∫⁻ ω, evalProcessAt (shiftProcess E x) τ ω ∂Q ≤ seqAffineProcess Phi S lam t x

theorem dominatesAtLevel_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ))
    (E : (t : ℕ) → (Fin t → X) → ℝ≥0∞)
    (lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)) (T : ℕ) :
    DominatesAtLevel Phi S E lam T =
      ((∀ t < T, Measurable (lam t) ∧
        ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S) ∧
        ∀ t, 1 ≤ t → t ≤ T → ∀ x : Fin t → X,
          ∀ Q ∈ condHyp Phi S, ∀ τ : (ℕ → X) → WithTop ℕ, IsBoundedStoppingTime τ →
            ∫⁻ ω, evalProcessAt (shiftProcess E x) τ ω ∂Q ≤ seqAffineProcess Phi S lam t x) := by
  rfl

@[simp]
theorem dominatesAtLevel_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞}
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} {T : ℕ} :
    DominatesAtLevel Phi S E lam T ↔
      (∀ t < T, Measurable (lam t) ∧
        ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S) ∧
        ∀ t, 1 ≤ t → t ≤ T → ∀ x : Fin t → X,
          ∀ Q ∈ condHyp Phi S, ∀ τ : (ℕ → X) → WithTop ℕ, IsBoundedStoppingTime τ →
            ∫⁻ ω, evalProcessAt (shiftProcess E x) τ ω ∂Q ≤ seqAffineProcess Phi S lam t x := by
  exact Iff.rfl

theorem dominatesAtLevel_mono {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞}
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (hdom : DominatesAtLevel Phi S E lam T₂) :
    DominatesAtLevel Phi S E lam T₁ :=
  ⟨fun t ht ↦ hdom.1 t (lt_of_lt_of_le ht hT),
   fun t ht1 ht2 ↦ hdom.2 t ht1 (le_trans ht2 hT)⟩

end AffineEProcesses

end Papers.arxiv_2606_06769
