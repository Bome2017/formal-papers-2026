module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Papers.arxiv_2608_19158.Regularity

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Query-Weight Conjectures and Implications

This module formalizes the open conjectures and conditional implications of Sections 1, 2, 5, 6,
and 7 (`intro.tex:101-118`, `get-rid-of-n.tex:105-115`, `query-weight-conj.tex:15-37`,
`AA-implies-us.tex:5-56`) of `arXiv:2608.19158` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

## Main definitions

* `Papers.arxiv_2608_19158.ParallelQuantumAlg.flattenToSequential`: flattens a `d`-round
  `t`-parallel quantum algorithm into a `(d * t)`-round sequential algorithm with the same
  acceptance probability and at most `t`-times larger query weights.
* `Papers.arxiv_2608_19158.SimulationConjecture`, `StrongSimulationConjecture`: classical
  decision-tree simulation conjectures (`intro.tex:101-103`, `query-weight-conj.tex:36`).
* `Papers.arxiv_2608_19158.AaronsonAmbainisConjecture`: bounded low-degree polynomials have
  influential variables (`intro.tex:113-118`).
* `Papers.arxiv_2608_19158.HeavyVariableConjecture` (`conj:our conjecture`) and
  `StrongHeavyVariableConjecture` (`conj:our conjecture strong`).

## Main results

* `Papers.arxiv_2608_19158.eps_dependent_conjecture` and
  `strong_eps_dependent_conjecture` (`claim:eps-dependent-conjecture`).
* `Papers.arxiv_2608_19158.heavyVariable_implies_simulation` and
  `strongHeavyVariable_implies_strongSimulation`
  (`claim:our conjecture implies simulation conjecture`, `query-weight-conj.tex:36`).
* `Papers.arxiv_2608_19158.query_weight_ge_influence_div` (`prop:query-weight-to-inf`).
* `Papers.arxiv_2608_19158.aaronsonAmbainis_implies_heavyVariable` (`claim:AA-to-us`).
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString

namespace Papers.arxiv_2608_19158

/-! ### Self-Contained Isometry Helpers & Flattening Parallel Algorithms -/

private noncomputable def slotPushVal {α β : Type*} (φ : α ↪ β)
    (ψ : EuclideanSpace ℂ α) (b : β) : ℂ :=
  @dite _ (∃ a, φ a = b) (Classical.propDecidable _) (fun h ↦ ψ.ofLp h.choose) (fun _ ↦ 0)

private lemma slotPushVal_map {α β : Type*} (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) (a : α) :
    slotPushVal φ ψ (φ a) = ψ.ofLp a := by
  unfold slotPushVal
  have hex : ∃ a', φ a' = φ a := ⟨a, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg ψ.ofLp (φ.injective hex.choose_spec)

private lemma slotPushVal_not_mem {α β : Type*} (φ : α ↪ β) (ψ : EuclideanSpace ℂ α) {b : β}
    (hb : ¬ ∃ a, φ a = b) : slotPushVal φ ψ b = 0 := by
  unfold slotPushVal; rw [dite_eq_right hb]

private noncomputable def slotPush {α β : Type*} [Fintype α] [Fintype β] (φ : α ↪ β) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (slotPushVal φ ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext b
        by_cases hb : ∃ a, φ a = b
        · obtain ⟨a, rfl⟩ := hb; simp [slotPushVal_map]
        · simp [slotPushVal_not_mem _ _ hb]
      map_smul' := fun c ψ ↦ by
        ext b
        by_cases hb : ∃ a, φ a = b
        · obtain ⟨a, rfl⟩ := hb; simp [slotPushVal_map]
        · simp [slotPushVal_not_mem _ _ hb] }
  norm_map' := fun ψ ↦ by
    classical
    have hsq : ‖WithLp.toLp 2 (slotPushVal φ ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ ∃ a, φ a = b)]
      have hzero : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ¬ ∃ a, φ a = b),
          ‖slotPushVal φ ψ b‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          rw [slotPushVal_not_mem _ _ (Finset.mem_filter.mp hb).2]; simp
      rw [hzero, add_zero]
      symm
      refine Finset.sum_nbij (fun a ↦ φ a) ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro a₁ _ a₂ _ h; exact φ.injective h
      · intro b hb
        obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hb).2
        exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
      · intro a _; simp only [slotPushVal_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma slotPush_apply_map {α β : Type*} [Fintype α] [Fintype β] (φ : α ↪ β)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    (slotPush φ ψ).ofLp (φ a) = ψ.ofLp a := slotPushVal_map φ ψ a

private lemma slotPush_apply_not_mem {α β : Type*} [Fintype α] [Fintype β] (φ : α ↪ β)
    (ψ : EuclideanSpace ℂ α) {b : β} (hb : ¬ ∃ a, φ a = b) :
    (slotPush φ ψ).ofLp b = 0 := slotPushVal_not_mem φ ψ hb

private def slotPull {α β : Type*} (φ : α ↪ β) :
    EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ α where
  toFun := fun ψ ↦ WithLp.toLp 2 fun a ↦ ψ.ofLp (φ a)
  map_add' := fun _ _ ↦ by ext a; rfl
  map_smul' := fun _ _ ↦ by ext a; rfl

private lemma slotPull_slotPush {α β : Type*} [Fintype α] [Fintype β] (φ : α ↪ β)
    (ψ : EuclideanSpace ℂ α) : slotPull φ (slotPush φ ψ) = ψ := by
  ext a; exact slotPush_apply_map φ ψ a

private lemma norm_slotPull_le {α β : Type*} [Fintype α] [Fintype β] (φ : α ↪ β)
    (ψ : EuclideanSpace ℂ β) : ‖slotPull φ ψ‖ ≤ ‖ψ‖ := by
  classical
  have hsq : ‖slotPull φ ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hmap : ∑ a : α, ‖(slotPull φ ψ).ofLp a‖ ^ 2 =
        ∑ b ∈ Finset.univ.image φ, ‖ψ.ofLp b‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ φ.injective h)]; rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (slotPull φ ψ), norm_nonneg ψ]

private noncomputable def slotExtendVal {α β : Type*} [Fintype α]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ β) (b : β) : ℂ :=
  @dite _ (∃ a, φ a = b) (Classical.propDecidable _)
    (fun h ↦ (U (slotPull φ ψ)).ofLp h.choose) (fun _ ↦ ψ.ofLp b)

private noncomputable def slotExtend {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (slotExtendVal φ U ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext b
        simp only [PiLp.add_apply, slotExtendVal]
        by_cases hb : ∃ a, φ a = b
        · rw [dite_eq_left hb, dite_eq_left hb, dite_eq_left hb, map_add, map_add]; rfl
        · rw [dite_eq_right hb, dite_eq_right hb, dite_eq_right hb]
      map_smul' := fun c ψ ↦ by
        ext b
        simp only [PiLp.smul_apply, RingHom.id_apply, slotExtendVal]
        by_cases hb : ∃ a, φ a = b
        · rw [dite_eq_left hb, dite_eq_left hb, map_smul, map_smul]; rfl
        · rw [dite_eq_right hb, dite_eq_right hb] }
  norm_map' := fun ψ ↦ by
    classical
    have hsq : ‖WithLp.toLp 2 (slotExtendVal φ U ψ)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ ∃ a, φ a = b),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ ∃ a, φ a = b)]
      congr 1
      · have hL : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ∃ a, φ a = b),
            ‖slotExtendVal φ U ψ b‖ ^ 2 = ‖U (slotPull φ ψ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          symm
          refine Finset.sum_nbij (fun a ↦ φ a) ?_ ?_ ?_ ?_
          · intro a _; simp
          · intro a₁ _ a₂ _ h; exact φ.injective h
          · intro b hb
            obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hb).2
            exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
          · intro a _
            unfold slotExtendVal
            have hex : ∃ a', φ a' = φ a := ⟨a, rfl⟩
            rw [dite_eq_left hex, φ.injective hex.choose_spec]
        have hR : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ∃ a, φ a = b),
            ‖ψ.ofLp b‖ ^ 2 = ‖slotPull φ ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          symm
          refine Finset.sum_nbij (fun a ↦ φ a) ?_ ?_ ?_ ?_
          · intro a _; simp
          · intro a₁ _ a₂ _ h; exact φ.injective h
          · intro b hb
            obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hb).2
            exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
          · intro a _; rfl
        rw [hL, hR, U.norm_map]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp only [slotExtendVal]
        rw [dite_eq_right (Finset.mem_filter.mp hb).2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma slotExtend_slotPush {α β : Type*} [Fintype α] [Fintype β]
    (φ : α ↪ β) (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    slotExtend φ U (slotPush φ ψ) = slotPush φ (U ψ) := by
  ext b
  change slotExtendVal φ U (slotPush φ ψ) b = _
  unfold slotExtendVal
  by_cases hb : ∃ a, φ a = b
  · obtain ⟨a, rfl⟩ := hb
    have hex : ∃ a', φ a' = φ a := ⟨a, rfl⟩
    rw [dite_eq_left hex, φ.injective hex.choose_spec, slotPull_slotPush, slotPush_apply_map]
  · rw [dite_eq_right hb, slotPush_apply_not_mem _ _ hb, slotPush_apply_not_mem _ _ hb]

private noncomputable def slotReindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun b ↦ ψ.ofLp (e.symm b)
      map_add' := fun _ _ ↦ by ext b; rfl
      map_smul' := fun _ _ ↦ by ext b; rfl }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 fun b ↦ ψ.ofLp (e.symm b)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm fun a ↦ ‖ψ.ofLp a‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma slotReindex_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ α) (b : β) : (slotReindex e ψ).ofLp b = ψ.ofLp (e.symm b) := by rfl

private def embedSlot {N t : ℕ} {W : Type*} (j : Fin t) :
    QueryTuple N t × W ↪ QueryTuple N 1 × (QueryTuple N t × W) :=
  ⟨fun p ↦ (fun _ ↦ p.1 j, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private noncomputable def shiftSlotEquiv {N t : ℕ} {W : Type*} (j₁ j₂ : Fin t) :
    QueryTuple N 1 × (QueryTuple N t × W) ≃ QueryTuple N 1 × (QueryTuple N t × W) :=
  let : DecidableEq (QueryTuple N 1) := Classical.decEq _
  { toFun := fun ⟨q₁, q, w⟩ ↦ (Equiv.swap (fun _ : Fin 1 ↦ q j₁) (fun _ : Fin 1 ↦ q j₂) q₁, (q, w))
    invFun := fun ⟨q₁, q, w⟩ ↦ (Equiv.swap (fun _ : Fin 1 ↦ q j₁) (fun _ : Fin 1 ↦ q j₂) q₁, (q, w))
    left_inv := fun ⟨q₁, q, w⟩ ↦ by simp
    right_inv := fun ⟨q₁, q, w⟩ ↦ by simp }

private lemma shiftSlot_slotPush {N t : ℕ} {W : Type*} [Fintype W]
    (j₁ j₂ : Fin t) (ψ : ParallelState N t W) :
    slotReindex (shiftSlotEquiv j₁ j₂) (slotPush (embedSlot j₁) ψ) =
      slotPush (embedSlot j₂) ψ := by
  ext ⟨q₁, q, w⟩
  rw [slotReindex_apply]
  let : DecidableEq (QueryTuple N 1) := Classical.decEq _
  by_cases hq : q₁ = fun _ : Fin 1 ↦ q j₂
  · subst hq
    have h1 : (shiftSlotEquiv j₁ j₂).symm (fun _ ↦ q j₂, (q, w)) = embedSlot j₁ (q, w) := by
      change (Equiv.swap (fun _ : Fin 1 ↦ q j₁) (fun _ : Fin 1 ↦ q j₂) (fun _ ↦ q j₂), (q, w)) =
        (fun _ ↦ q j₁, (q, w))
      rw [Equiv.swap_apply_right]
    rw [h1, slotPush_apply_map]
    exact (slotPush_apply_map (embedSlot j₂) ψ (q, w)).symm
  · have hno1 : ¬ ∃ a : QueryTuple N t × W, embedSlot j₁ a =
        (shiftSlotEquiv j₁ j₂).symm (q₁, (q, w)) := by
      rintro ⟨⟨q', w'⟩, heq⟩
      have heq' : ((fun _ : Fin 1 ↦ q' j₁), (q', w')) =
          (Equiv.swap (fun _ : Fin 1 ↦ q j₁) (fun _ : Fin 1 ↦ q j₂) q₁, (q, w)) := heq
      obtain ⟨hqeq, hpw⟩ := Prod.mk.inj heq'
      obtain ⟨hq', hw'⟩ := Prod.mk.inj hpw
      subst hq'; subst hw'
      have := Equiv.swap_apply_eq_iff.mp hqeq.symm
      rw [Equiv.swap_apply_left] at this
      exact hq this
    have hno2 : ¬ ∃ a : QueryTuple N t × W, embedSlot j₂ a = (q₁, (q, w)) := by
      rintro ⟨⟨q', w'⟩, heq⟩
      have heq' : ((fun _ : Fin 1 ↦ q' j₂), (q', w')) = (q₁, (q, w)) := heq
      obtain ⟨hqeq, hpw⟩ := Prod.mk.inj heq'
      obtain ⟨hq', hw'⟩ := Prod.mk.inj hpw
      subst hq'; subst hw'
      exact hq hqeq.symm
    rw [slotPush_apply_not_mem _ _ hno1, slotPush_apply_not_mem _ _ hno2]

private def slotPhase {N : ℕ} (x : Fin N → Bool) (slot : Option (Fin N) × Bool) : ℂ :=
  match slot.1 with
  | none => 1
  | some i => if slot.2 && x i then -1 else 1

private lemma norm_slotPhase {N : ℕ} (x : Fin N → Bool) (slot : Option (Fin N) × Bool) :
    ‖slotPhase x slot‖ = 1 := by
  unfold slotPhase
  cases slot.1 with
  | none => simp
  | some i => dsimp only; split_ifs <;> simp

private lemma parallelPhase_singleton {N : ℕ} (x : Fin N → Bool) (slot : Option (Fin N) × Bool) :
    parallelPhase x (fun _ : Fin 1 ↦ slot) = slotPhase x slot := by
  rw [parallelPhase_eq_prod]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, slotPhase]
  cases slot.1 <;> simp [Bool.and_eq_true]

/-- Flatten a `d`-round `t`-parallel quantum query algorithm (`t ≥ 1`) into a `(d * t)`-round
`1`-parallel (sequential) quantum query algorithm with the exact same acceptance probability and
total index query weight bounded by `t` times the original. -/
noncomputable def ParallelQuantumAlg.flattenToSequential {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (ht : 1 ≤ t) :
    ParallelQuantumAlg N 1 (d * t) (QueryTuple N t × W) :=
  let lastSlot : Fin t := ⟨t - 1, by omega⟩
  let firstSlot : Fin t := ⟨0, ht⟩
  { initState := slotPush (embedSlot lastSlot) A.initState
    norm_initState := by rw [LinearIsometry.norm_map, A.norm_initState]
    unitary := fun m ↦
      let r := m.val / t
      let j := m.val % t
      have hr : r < d := Nat.div_lt_of_lt_mul (mul_comm d t ▸ m.isLt)
      have hj : j < t := Nat.mod_lt m.val ht
      if hj0 : j = 0 then
        (slotReindex (shiftSlotEquiv lastSlot firstSlot)).comp
          (slotExtend (embedSlot lastSlot) (A.unitary ⟨r, hr⟩))
      else
        slotReindex (shiftSlotEquiv ⟨j - 1, by omega⟩ ⟨j, hj⟩)
    measOp := (slotPush (embedSlot lastSlot)).toLinearMap.comp
      (A.measOp.comp (slotPull (embedSlot lastSlot)))
    measOp_contractive := fun ψ ↦ by
      simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
      exact (A.measOp_contractive _).trans (norm_slotPull_le _ _) }

private lemma flattenToSequential_state {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (ht : 1 ≤ t) (x : Fin N → Bool) :
    ∀ (m : ℕ) (hm : m ≤ d * t),
      (A.flattenToSequential ht).stateAfterRounds x m hm =
        if hmod : m % t = 0 then
          slotPush (embedSlot ⟨t - 1, by omega⟩)
            (A.stateAfterRounds x (m / t) (Nat.div_le_of_le_mul (by rwa [mul_comm])))
        else
          slotPush (embedSlot ⟨m % t - 1, by have := Nat.mod_lt m ht; omega⟩)
            (WithLp.toLp 2 fun p ↦
              (∏ s : Fin (m % t), slotPhase x (p.1 ⟨s.val, lt_trans s.isLt (Nat.mod_lt m ht)⟩)) *
                (A.preQueryState x ⟨m / t, by
                  have hlt : m < d * t := lt_of_le_of_ne hm (by
                    intro heq; subst heq; exact hmod (Nat.mul_mod_left d t))
                  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩).ofLp p) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [Nat.zero_mod, ↓reduceDIte, Nat.zero_div]
    rw [ParallelQuantumAlg.stateAfterRounds_zero, ParallelQuantumAlg.stateAfterRounds_zero]
    rfl
  | succ m ih =>
    intro hm
    have hm_lt : m < d * t := hm
    have hprev := ih (Nat.le_of_succ_le hm)
    rw [ParallelQuantumAlg.stateAfterRounds_succ]
    set r := m / t
    set j := m % t
    have hr : r < d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm_lt)
    have hj : j < t := Nat.mod_lt m ht
    have hpre : (A.flattenToSequential ht).unitary ⟨m, hm_lt⟩
        ((A.flattenToSequential ht).stateAfterRounds x m (Nat.le_of_succ_le hm)) =
        slotPush (embedSlot ⟨j, hj⟩)
          (WithLp.toLp 2 fun p ↦
            (∏ s : Fin j, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt hj⟩)) *
              (A.preQueryState x ⟨r, hr⟩).ofLp p) := by
      rw [hprev]
      by_cases hj0 : j = 0
      · have hm0 : m % t = 0 := hj0
        have hU : (A.flattenToSequential ht).unitary ⟨m, hm_lt⟩ =
            (slotReindex (shiftSlotEquiv ⟨t - 1, by omega⟩ ⟨0, ht⟩)).comp
              (slotExtend (embedSlot ⟨t - 1, by omega⟩) (A.unitary ⟨r, hr⟩)) := by
          change (if h : m % t = 0 then _ else _) = _
          rw [dite_eq_left hm0]
        rw [hU, dite_eq_left hm0]
        change slotReindex _ (slotExtend _ _ (slotPush _ _)) = _
        rw [slotExtend_slotPush, shiftSlot_slotPush]
        have hjfin : (⟨j, hj⟩ : Fin t) = ⟨0, ht⟩ := Fin.ext hj0
        rw [hjfin]
        congr 1
        ext p
        rw [ParallelQuantumAlg.preQueryState_eq]
        have hprod1 : ∏ s : Fin j, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt hj⟩) = 1 :=
          Finset.prod_eq_one fun s _ ↦ (by have := s.isLt; omega : False).elim
        simp only [hprod1, one_mul]
        rfl
      · have hmne : m % t ≠ 0 := hj0
        have hU : (A.flattenToSequential ht).unitary ⟨m, hm_lt⟩ =
            slotReindex (shiftSlotEquiv ⟨j - 1, by omega⟩ ⟨j, hj⟩) := by
          change (if h : m % t = 0 then _ else _) = _
          rw [dite_eq_right hmne]
        rw [hU, dite_eq_right hmne, shiftSlot_slotPush]
    rw [hpre]
    have hafter : parallelPhaseOracle x (slotPush (embedSlot ⟨j, hj⟩)
        (WithLp.toLp 2 fun p ↦
          (∏ s : Fin j, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt hj⟩)) *
            (A.preQueryState x ⟨r, hr⟩).ofLp p)) =
        slotPush (embedSlot ⟨j, hj⟩)
          (WithLp.toLp 2 fun p ↦
            (∏ s : Fin (j + 1),
              slotPhase x (p.1 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hj)⟩)) *
              (A.preQueryState x ⟨r, hr⟩).ofLp p) := by
      ext ⟨q₁, q, w⟩
      rw [parallelPhaseOracle_apply]
      by_cases hmem : ∃ a : QueryTuple N t × W, embedSlot ⟨j, hj⟩ a = (q₁, (q, w))
      · obtain ⟨⟨q', w'⟩, heq⟩ := hmem
        have hq' : q' = q ∧ w' = w := Prod.mk.inj (Prod.mk.inj heq).2
        obtain ⟨hq', hw'⟩ := hq'
        subst hq'; subst hw'
        have hq1 : q₁ = fun _ : Fin 1 ↦ q' ⟨j, hj⟩ := (Prod.mk.inj heq).1.symm
        subst hq1
        change parallelPhase x (fun _ : Fin 1 ↦ q' ⟨j, hj⟩) *
            (slotPush (embedSlot ⟨j, hj⟩) _).ofLp (embedSlot ⟨j, hj⟩ (q', w')) =
          (slotPush (embedSlot ⟨j, hj⟩) _).ofLp (embedSlot ⟨j, hj⟩ (q', w'))
        rw [slotPush_apply_map, slotPush_apply_map, parallelPhase_singleton]
        change slotPhase x (q' ⟨j, hj⟩) *
            ((∏ s : Fin j, slotPhase x (q' ⟨s.val, lt_trans s.isLt hj⟩)) *
              (A.preQueryState x ⟨r, hr⟩).ofLp (q', w')) =
          (∏ s : Fin (j + 1),
            slotPhase x (q' ⟨s.val, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hj)⟩)) *
            (A.preQueryState x ⟨r, hr⟩).ofLp (q', w')
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        ring
      · rw [slotPush_apply_not_mem _ _ hmem, slotPush_apply_not_mem _ _ hmem, mul_zero]
    rw [hafter]
    by_cases hmod' : (m + 1) % t = 0
    · rw [dite_eq_left hmod']
      have hj_last : j = t - 1 := by
        have h1 : (j + 1) % t = 0 := by rwa [Nat.mod_add_mod]
        have h2 : j + 1 ≤ t := hj
        have h3 : j + 1 = t := by
          by_contra hne
          have : j + 1 < t := lt_of_le_of_ne h2 hne
          rw [Nat.mod_eq_of_lt this] at h1
          omega
        omega
      have hdiv : (m + 1) / t = r + 1 := by
        have hm_eq : m = t * r + j := (Nat.div_add_mod m t).symm
        have hm1 : m + 1 = t * (r + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [hm1, Nat.mul_div_right _ ht]
      have hfin : (⟨j, hj⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hj_last
      rw [hfin]
      congr 1
      ext p
      have hst_congr : ∀ (k : ℕ) (hk : k ≤ d), k = r + 1 →
          A.stateAfterRounds x k hk = A.stateAfterRounds x (r + 1) hr := by
        rintro k hk rfl; rfl
      rw [hst_congr _ _ hdiv, ParallelQuantumAlg.stateAfterRounds_succ, parallelPhaseOracle_apply,
        ← ParallelQuantumAlg.preQueryState_eq, parallelPhase_eq_prod]
      change (∏ s : Fin (j + 1),
          slotPhase x (p.1 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hj)⟩)) *
          (A.preQueryState x ⟨r, hr⟩).ofLp p =
        (∏ s : Fin t, slotPhase x (p.1 s)) * (A.preQueryState x ⟨r, hr⟩).ofLp p
      congr 1
      refine Finset.prod_bij (fun (s : Fin (j + 1)) _ ↦
        (⟨s.val, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hj)⟩ : Fin t)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ _ s₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro s _
        exact ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    · rw [dite_eq_right hmod']
      have hmod_eq : (m + 1) % t = j + 1 := by
        have h1 : (m + 1) % t = (j + 1) % t := (Nat.mod_add_mod m t 1).symm
        have h2 : j + 1 < t := by
          by_contra hge
          have : j + 1 = t := by omega
          rw [this, Nat.mod_self] at h1
          exact hmod' h1
        rw [h1, Nat.mod_eq_of_lt h2]
      have hdiv_eq : (m + 1) / t = r := by
        have hm_eq : m = t * r + j := (Nat.div_add_mod m t).symm
        have hlt : j + 1 < t := by
          have := Nat.mod_lt (m + 1) ht; omega
        calc (m + 1) / t = (t * r + (j + 1)) / t := by congr 1; omega
          _ = r + (j + 1) / t := Nat.mul_add_div ht r (j + 1)
          _ = r := by rw [Nat.div_eq_of_lt hlt, add_zero]
      have hfin : (⟨(m + 1) % t - 1, by have := Nat.mod_lt (m + 1) ht; omega⟩ : Fin t) =
          ⟨j, hj⟩ := Fin.ext (by simp [hmod_eq])
      rw [hfin]
      congr 1
      ext p
      change (∏ s : Fin (j + 1),
          slotPhase x (p.1 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt hj)⟩)) *
          (A.preQueryState x ⟨r, hr⟩).ofLp p =
        (∏ s : Fin ((m + 1) % t),
          slotPhase x (p.1 ⟨s.val, lt_trans s.isLt (Nat.mod_lt (m + 1) ht)⟩)) *
          (A.preQueryState x ⟨(m + 1) / t, _⟩).ofLp p
      congr 1
      · refine Finset.prod_bij
          (fun (s : Fin (j + 1)) _ ↦ (⟨s.val, by omega⟩ : Fin ((m + 1) % t))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro s₁ _ s₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro s _; exact ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      · exact congrArg (fun r' ↦ (A.preQueryState x r').ofLp p) (Fin.ext hdiv_eq.symm)

/-- Exact acceptance probability of `flattenToSequential`. -/
theorem flattenToSequential_acceptProb {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (ht : 1 ≤ t) (x : Fin N → Bool) :
    (A.flattenToSequential ht).acceptProb x = A.acceptProb x := by
  rw [ParallelQuantumAlg.acceptProb_eq, ParallelQuantumAlg.finalState_eq,
    flattenToSequential_state A ht x (d * t) le_rfl, dite_eq_left (Nat.mul_mod_left d t)]
  simp only [ParallelQuantumAlg.flattenToSequential, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map, slotPull_slotPush]
  have hdiv : d * t / t = d := Nat.mul_div_cancel d ht
  have hst : ∀ (k : ℕ) (hk : k ≤ d), k = d →
      A.stateAfterRounds x k hk = A.stateAfterRounds x d le_rfl := by
    rintro k hk rfl; rfl
  rw [ParallelQuantumAlg.acceptProb_eq, ParallelQuantumAlg.finalState_eq, hst _ _ hdiv]

/-- Total index query weight of `flattenToSequential` is at most `t` times that of `A`. -/
theorem flattenToSequential_totalIndexWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (ht : 1 ≤ t) (x : Fin N → Bool) (i : Fin N) :
    (A.flattenToSequential ht).totalIndexWeight x i ≤ (t : ℝ) * A.totalIndexWeight x i := by
  rw [ParallelQuantumAlg.totalIndexWeight_eq_sum, ParallelQuantumAlg.totalIndexWeight_eq_sum,
    Finset.mul_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  calc ∑ j : Fin t, (A.flattenToSequential ht).roundIndexWeight x (finProdFinEquiv (r, j)) i
      ≤ ∑ _j : Fin t, A.roundIndexWeight x r i := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [ParallelQuantumAlg.roundIndexWeight_eq_sum, ParallelQuantumAlg.roundIndexWeight_eq_sum]
        set m := finProdFinEquiv (r, j)
        have hm_val : m.val = r.val * t + j.val := by simp [m, finProdFinEquiv]; ring
        have hm_div : m.val / t = r.val := by
          rw [hm_val, mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, add_zero]
        have hm_mod : m.val % t = j.val := by
          rw [hm_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hpre : (A.flattenToSequential ht).preQueryState x m =
            slotPush (embedSlot j) (WithLp.toLp 2 fun p ↦
              (∏ s : Fin j.val, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt j.isLt⟩)) *
                (A.preQueryState x r).ofLp p) := by
          rw [ParallelQuantumAlg.preQueryState_eq,
            flattenToSequential_state A ht x m.val m.isLt.le]
          by_cases hj0 : j.val = 0
          · have hmod0 : m.val % t = 0 := hm_mod.trans hj0
            have hU : (A.flattenToSequential ht).unitary m =
                (slotReindex (shiftSlotEquiv ⟨t - 1, by omega⟩ ⟨0, ht⟩)).comp
                  (slotExtend (embedSlot ⟨t - 1, by omega⟩) (A.unitary ⟨m.val / t,
                    Nat.div_lt_of_lt_mul (mul_comm d t ▸ m.isLt)⟩)) := by
              change (if h : m.val % t = 0 then _ else _) = _
              rw [dite_eq_left hmod0]
            rw [hU, dite_eq_left hmod0]
            change slotReindex _ (slotExtend _ _ (slotPush _ _)) = _
            rw [slotExtend_slotPush, shiftSlot_slotPush]
            have hjfin : (⟨0, ht⟩ : Fin t) = j := Fin.ext hj0.symm
            rw [hjfin]
            congr 1
            ext p
            have hprod1 : ∏ s : Fin j.val, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt j.isLt⟩) = 1 :=
              Finset.prod_eq_one fun s _ ↦ (by have := s.isLt; omega : False).elim
            simp only [hprod1, one_mul, ParallelQuantumAlg.preQueryState_eq]
            exact congrArg (fun r' ↦ (A.unitary r' (A.stateAfterRounds x r'.val r'.isLt.le)).ofLp p)
              (Fin.ext hm_div)
          · have hmodne : m.val % t ≠ 0 := by omega
            have hU : (A.flattenToSequential ht).unitary m =
                slotReindex (shiftSlotEquiv ⟨m.val % t - 1, by
                  have := Nat.mod_lt m.val ht; omega⟩ ⟨m.val % t, Nat.mod_lt m.val ht⟩) := by
              change (if h : m.val % t = 0 then _ else _) = _
              rw [dite_eq_right hmodne]
            rw [hU, dite_eq_right hmodne, shiftSlot_slotPush]
            have hjfin : (⟨m.val % t, Nat.mod_lt m.val ht⟩ : Fin t) = j := Fin.ext hm_mod
            rw [hjfin]
            congr 1
            ext p
            change (∏ s : Fin (m.val % t),
                slotPhase x (p.1 ⟨s.val, lt_trans s.isLt (Nat.mod_lt m.val ht)⟩)) *
                (A.preQueryState x ⟨m.val / t, _⟩).ofLp p =
              (∏ s : Fin j.val, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt j.isLt⟩)) *
                (A.preQueryState x r).ofLp p
            congr 1
            · refine Finset.prod_bij (fun (s : Fin (m.val % t)) _ ↦ (⟨s.val, by omega⟩ : Fin j.val))
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro s₁ _ s₂ _ h; exact Fin.ext (Fin.mk.inj h)
              · intro s _; exact ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro _ _; rfl
            · exact congrArg (fun r' ↦ (A.preQueryState x r').ofLp p) (Fin.ext hm_div)
        set ψ' : ParallelState N t W := WithLp.toLp 2 fun p ↦
          (∏ s : Fin j.val, slotPhase x (p.1 ⟨s.val, lt_trans s.isLt j.isLt⟩)) *
            (A.preQueryState x r).ofLp p
        rw [hpre]
        classical
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : QueryTuple N 1 × (QueryTuple N t × W) ↦ ∃ a, embedSlot j a = p)]
        have hzero : ∑ p ∈ Finset.univ.filter
            (fun p : QueryTuple N 1 × (QueryTuple N t × W) ↦ ¬ ∃ a, embedSlot j a = p),
            (if i ∈ queriedSet p.1 then ‖(slotPush (embedSlot j) ψ').ofLp p‖ ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [slotPush_apply_not_mem _ _ (Finset.mem_filter.mp hp).2]; simp
        rw [hzero, add_zero]
        have hbij : ∑ p ∈ Finset.univ.filter
            (fun p : QueryTuple N 1 × (QueryTuple N t × W) ↦ ∃ a, embedSlot j a = p),
            (if i ∈ queriedSet p.1 then ‖(slotPush (embedSlot j) ψ').ofLp p‖ ^ 2 else 0) =
            ∑ a : QueryTuple N t × W,
              if (a.1 j).1 = some i then ‖(A.preQueryState x r).ofLp a‖ ^ 2 else 0 := by
          symm
          refine Finset.sum_nbij (fun a ↦ embedSlot j a) ?_ ?_ ?_ ?_
          · intro a _; simp
          · intro a₁ _ a₂ _ h; exact (embedSlot j).injective h
          · intro p hp
            obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hp).2
            exact ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩
          · intro a _
            rw [slotPush_apply_map]
            have hmem_iff : i ∈ queriedSet (embedSlot j a).1 ↔ (a.1 j).1 = some i := by
              rw [mem_queriedSet]
              constructor
              · rintro ⟨_, hs⟩; exact hs
              · intro hs; exact ⟨0, hs⟩
            simp only [hmem_iff]
            split_ifs
            · change ‖(A.preQueryState x r).ofLp a‖ ^ 2 =
                ‖(∏ s : Fin j.val, slotPhase x (a.1 ⟨s.val, lt_trans s.isLt j.isLt⟩)) *
                  (A.preQueryState x r).ofLp a‖ ^ 2
              rw [norm_mul, norm_prod]
              have hprod1 : ∏ s : Fin j.val,
                  ‖slotPhase x (a.1 ⟨s.val, lt_trans s.isLt j.isLt⟩)‖ = 1 :=
                Finset.prod_eq_one fun s _ ↦ norm_slotPhase _ _
              rw [hprod1, one_mul]
            · rfl
        rw [hbij]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases hq : (a.1 j).1 = some i
        · have hm : i ∈ queriedSet a.1 := mem_queriedSet.mpr ⟨j, hq⟩
          simp [hq, hm]
        · simp only [hq, ↓reduceIte]
          split_ifs <;> positivity
    _ = (t : ℝ) * A.roundIndexWeight x r i := by simp

/-! ### Open Conjectures (`intro.tex:101-118`, `query-weight-conj.tex`, `AA-implies-us.tex`) -/

/-- **The Simulation Conjecture** (`intro.tex:101-103`): every `t`-query sequential quantum
algorithm can be approximated within `ε` on a `1 - δ` fraction of inputs by a classical decision
tree of depth `poly(t, 1/ε, 1/δ)`. -/
def SimulationConjecture : Prop :=
  ∃ (C c : ℕ), 1 ≤ C ∧
    ∀ {N t : ℕ} {W : Type} [Fintype W] (A : ParallelQuantumAlg N 1 t W)
      {ε δ : ℝ}, 1 ≤ t → 0 < ε → 0 < δ →
      ∃ T : DecisionTree (Fin N) ℝ,
        (T.depth : ℝ) ≤ (C : ℝ) * ((t : ℝ) / (min 1 ε * min 1 δ)) ^ c ∧
        unifProbPred (fun x : Fin N → Bool ↦ ε ≤ |T.eval x - A.acceptProb x|) ≤ δ

/-- **Strong Simulation Conjecture** (`query-weight-conj.tex:36`): classical query complexity with
`poly(t, 1/ε, log(1/δ))` dependence. -/
def StrongSimulationConjecture : Prop :=
  ∃ (C c : ℕ), 1 ≤ C ∧
    ∀ {N t : ℕ} {W : Type} [Fintype W] (A : ParallelQuantumAlg N 1 t W)
      {ε δ : ℝ}, 1 ≤ t → 0 < ε → 0 < δ →
      ∃ T : DecisionTree (Fin N) ℝ,
        (T.depth : ℝ) ≤ (C : ℝ) * ((t : ℝ) * max 1 (Real.log (1 / δ)) / min 1 ε) ^ c ∧
        unifProbPred (fun x : Fin N → Bool ↦ ε ≤ |T.eval x - A.acceptProb x|) ≤ δ

/-- **The Aaronson–Ambainis Conjecture** (`intro.tex:113-118`, `AA-implies-us.tex:43-47`):
every bounded degree-`D` polynomial `p : {0,1}^N → [0, 1]` has a variable of influence at least
`poly(Var(p) / D)`. -/
def AaronsonAmbainisConjecture : Prop :=
  ∃ (C c : ℕ), 1 ≤ C ∧
    ∀ {N D : ℕ} (p : (Fin N → Bool) → ℝ),
      1 ≤ D → p ∈ lowDegree ℝ (Fin N) D →
      (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
      let v := 𝔼 x : Fin N → Bool, (p x - 𝔼 y : Fin N → Bool, p y) ^ 2
      0 < v →
      ∃ i : Fin N, (C : ℝ)⁻¹ * (v / (D : ℝ)) ^ c ≤ 4 * influence i p

/-- **Conjecture 1 (`conj:our conjecture`, `intro.tex:144-150`)**:
every `t`-query quantum algorithm has a variable with expected query weight `≥ poly(δ / t)`,
where `δ = min(Pr[f(x) ≥ 2/3], Pr[f(x) ≤ 1/3])`. -/
def HeavyVariableConjecture : Prop :=
  ∃ (C c : ℕ), 1 ≤ C ∧
    ∀ {N t : ℕ} {W : Type} [Fintype W] (A : ParallelQuantumAlg N 1 t W),
      1 ≤ t →
      let δ := min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))
      0 < δ →
      ∃ i : Fin N, (C : ℝ)⁻¹ * (δ / (t : ℝ)) ^ c ≤ 𝔼 x : Fin N → Bool, A.totalIndexWeight x i

/-- **Strong Conjecture 1 (`conj:our conjecture strong`, `query-weight-conj.tex:27-33`)**:
expected query weight lower bound `≥ poly(1 / (t log(1/δ)))`. -/
def StrongHeavyVariableConjecture : Prop :=
  ∃ (C c : ℕ), 1 ≤ C ∧
    ∀ {N t : ℕ} {W : Type} [Fintype W] (A : ParallelQuantumAlg N 1 t W),
      1 ≤ t →
      let δ := min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))
      0 < δ →
      ∃ i : Fin N,
        (C : ℝ)⁻¹ * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (-(c : ℤ)) ≤
          𝔼 x : Fin N → Bool, A.totalIndexWeight x i

/-! ### `claim:eps-dependent-conjecture` and Strong Variant -/

private lemma eps_le_one_of_dev_pos {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {ε : ℝ}
    (hδ_pos : 0 < unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)) : ε ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h0 : unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) = 0 := by
    classical
    rw [unifProbPred_eq_expect]
    have hz : ∀ x : Fin N → Bool,
        (if ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| then (1 : ℝ) else 0) = 0 :=
      fun x ↦ by
        have hμ0 : 0 ≤ 𝔼 y : Fin N → Bool, A.acceptProb y :=
          Finset.expect_nonneg fun y _ ↦ A.acceptProb_nonneg y
        have hμ1 : 𝔼 y : Fin N → Bool, A.acceptProb y ≤ 1 :=
          (Finset.expect_le_expect fun y _ ↦ A.acceptProb_le_one y).trans (by simp)
        have habs : |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| ≤ 1 :=
          abs_le.mpr ⟨by linarith [A.acceptProb_nonneg x], by linarith [A.acceptProb_le_one x]⟩
        simp [not_le.mpr (lt_of_le_of_lt habs hgt)]
    simp_rw [hz]; simp
  linarith

private lemma pos_of_min_acc_rej_pos {N t' d : ℕ} {W : Type*} [Fintype W]
    (B : ParallelQuantumAlg N t' d W)
    (hpos : 0 < min (unifProb (accSet B.acceptProb)) (unifProb (rejSet B.acceptProb))) :
    1 ≤ t' := by
  by_contra h0
  have ht0 : t' = 0 := by omega
  subst ht0
  have hconst : ∀ x : Fin N → Bool, B.acceptProb x = B.acceptProb (fun _ ↦ false) := by
    have hst : ∀ (r : ℕ) (hr : r ≤ d) (x : Fin N → Bool),
        B.stateAfterRounds x r hr = B.stateAfterRounds (fun _ ↦ false) r hr := by
      intro r
      induction r with
      | zero => intro hr x; simp [ParallelQuantumAlg.stateAfterRounds_zero]
      | succ r ih =>
        intro hr x
        rw [ParallelQuantumAlg.stateAfterRounds_succ, ParallelQuantumAlg.stateAfterRounds_succ,
          ih (Nat.le_of_succ_le hr) x]
        ext p
        rw [parallelPhaseOracle_apply, parallelPhaseOracle_apply,
          parallelPhase_eq_prod, parallelPhase_eq_prod]
        simp
    intro x
    rw [ParallelQuantumAlg.acceptProb_eq, ParallelQuantumAlg.acceptProb_eq,
      ParallelQuantumAlg.finalState_eq, ParallelQuantumAlg.finalState_eq, hst d le_rfl x]
  by_cases hge : (2 / 3 : ℝ) ≤ B.acceptProb (fun _ ↦ false)
  · have hrej0 : unifProb (rejSet B.acceptProb) = 0 := by
      classical
      rw [unifProb_eq_unifProbPred, unifProbPred_eq_expect]
      have hz : ∀ x : Fin N → Bool, (if x ∈ rejSet B.acceptProb then (1 : ℝ) else 0) = 0 := by
        intro x
        have hlt : ¬ B.acceptProb (fun _ ↦ false) ≤ 1 / 3 := not_le.mpr (by linarith)
        simp only [mem_rejSet, hconst x, hlt, ↓reduceIte]
      simp_rw [hz]; simp
    have : 0 < unifProb (rejSet B.acceptProb) := lt_of_lt_of_le hpos (min_le_right _ _)
    linarith
  · have hacc0 : unifProb (accSet B.acceptProb) = 0 := by
      classical
      rw [unifProb_eq_unifProbPred, unifProbPred_eq_expect]
      have hz : ∀ x : Fin N → Bool, (if x ∈ accSet B.acceptProb then (1 : ℝ) else 0) = 0 := by
        intro x
        simp only [mem_accSet, hconst x, hge, ↓reduceIte]
      simp_rw [hz]; simp
    have : 0 < unifProb (accSet B.acceptProb) := lt_of_lt_of_le hpos (min_le_left _ _)
    linarith

private lemma ceil_128_div_sq_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let k := Nat.ceil (128 / ε ^ 2)
    128 / ε ^ 2 ≤ (k : ℝ) ∧ (0 : ℝ) < (k : ℝ) ∧ 1 ≤ k ∧ (k : ℝ) ≤ 129 / ε ^ 2 := by
  intro k
  have hk_ge : 128 / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : (0 : ℝ) < (k : ℝ) := (by positivity : (0 : ℝ) < 128 / ε ^ 2).trans_le hk_ge
  have hk1 : 1 ≤ k := by
    have h1 : (128 : ℝ) ≤ 128 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hk_le : (k : ℝ) ≤ 129 / ε ^ 2 := by
    have hlt : (k : ℝ) < 128 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
    have heq : 128 / ε ^ 2 + 1 / ε ^ 2 = 129 / ε ^ 2 := by ring
    linarith
  exact ⟨hk_ge, hk_pos, hk1, hk_le⟩

/-- **Claim (`claim:eps-dependent-conjecture`, `get-rid-of-n.tex:105-115`)**:
`HeavyVariableConjecture` upgrades to an `ε`-deviation heavy-variable lower bound
`poly(ε δ / t)`. -/
theorem eps_dependent_conjecture (hHV : HeavyVariableConjecture) :
    ∃ (C c : ℕ), 1 ≤ C ∧
      ∀ {N t : ℕ} {W : Type} [Fintype W] (A : ParallelQuantumAlg N 1 t W)
        {ε : ℝ}, 1 ≤ t → 0 < ε →
        let δ := unifProbPred (fun x : Fin N → Bool ↦
          ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)
        0 < δ →
        ∃ i : Fin N,
          (C : ℝ)⁻¹ * (min 1 ε * δ / (t : ℝ)) ^ c ≤
            𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  obtain ⟨C₀, c₀, hC₀, hHV⟩ := hHV
  refine ⟨C₀ * 516 ^ (c₀ + 2), 3 * c₀ + 4,
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro N t W _ A ε ht hε δ hδ_pos
  have hε_le1 : ε ≤ 1 := eps_le_one_of_dev_pos A hδ_pos
  rw [min_eq_right hε_le1]
  set k := Nat.ceil (128 / ε ^ 2)
  obtain ⟨_, hk_pos, hk1, hk_le⟩ := ceil_128_div_sq_bounds hε hε_le1
  let η_fn : ℕ → ℕ → ℝ → ℝ := fun d t' δB ↦
    (t' : ℝ)⁻¹ * ((C₀ : ℝ)⁻¹ * (δB / ((d * t' : ℕ) : ℝ)) ^ c₀)
  have hbound : ∀ (t' : ℕ) (W' : Type) [Fintype W'] (B : ParallelQuantumAlg N t' t W'),
      let δB := min (unifProb (accSet B.acceptProb)) (unifProb (rejSet B.acceptProb))
      0 < δB → ∃ i : Fin N, η_fn t t' δB ≤ 𝔼 x : Fin N → Bool, B.totalIndexWeight x i := by
    intro t' W' _ B δB hδB_pos
    have ht' : 1 ≤ t' := pos_of_min_acc_rej_pos B hδB_pos
    let B' := B.flattenToSequential ht'
    have hB'_acc : B'.acceptProb = B.acceptProb :=
      funext fun x ↦ flattenToSequential_acceptProb B ht' x
    have hδB' : 0 < min (unifProb (accSet B'.acceptProb)) (unifProb (rejSet B'.acceptProb)) := by
      simpa only [hB'_acc] using hδB_pos
    obtain ⟨i, hi⟩ := hHV B' (Nat.mul_pos ht ht') hδB'
    refine ⟨i, ?_⟩
    rw [hB'_acc] at hi
    have hwt : 𝔼 x : Fin N → Bool, B'.totalIndexWeight x i ≤
        (t' : ℝ) * 𝔼 x : Fin N → Bool, B.totalIndexWeight x i := by
      rw [Finset.mul_expect]
      exact Finset.expect_le_expect fun x _ ↦ flattenToSequential_totalIndexWeight_le B ht' x i
    have ht'_pos : (0 : ℝ) < (t' : ℝ) := Nat.cast_pos.mpr ht'
    have h1 := hi.trans hwt
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht'_pos.le)
    have heq : (t' : ℝ)⁻¹ * ((t' : ℝ) * 𝔼 x : Fin N → Bool, B.totalIndexWeight x i) =
        𝔼 x : Fin N → Bool, B.totalIndexWeight x i := by field_simp [ht'_pos.ne']
    linarith
  have hmono : ∀ t' δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → η_fn t t' δ₁ ≤ η_fn t t' δ₂ := by
    intro t' δ₁ δ₂ hδ₁ hle
    dsimp only [η_fn]
    gcongr
  obtain ⟨i, hi⟩ := eps_dependence_heavy_variable η_fn hbound hmono A hε hδ_pos
  refine ⟨i, ?_⟩
  have hδ_le1 : δ ≤ 1 := by
    classical
    rw [show δ = unifProbPred (fun x : Fin N → Bool ↦
        ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) from rfl,
      unifProbPred_eq_expect]
    calc 𝔼 x : Fin N → Bool,
          (if ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| then (1 : ℝ) else 0)
        ≤ 𝔼 _x : Fin N → Bool, (1 : ℝ) :=
          Finset.expect_le_expect fun x _ ↦ by split_ifs <;> norm_num
      _ = 1 := by simp
  have hmin_ge : ε * δ / 2 ≤ min (ε / 2) (δ / 2) := le_min (by nlinarith) (by nlinarith)
  have htk : 1 ≤ t * k := Nat.mul_pos ht hk1
  have hratio : ε ^ 3 * δ / (258 * (t : ℝ)) ≤
      min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ) := by
    have htk_le : ((t * k : ℕ) : ℝ) ≤ 129 * (t : ℝ) / ε ^ 2 := by
      rw [Nat.cast_mul]
      have h1 := mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg t)
      have heq : (t : ℝ) * (129 / ε ^ 2) = 129 * (t : ℝ) / ε ^ 2 := by ring
      linarith
    have htk_pos : (0 : ℝ) < ((t * k : ℕ) : ℝ) := Nat.cast_pos.mpr htk
    have h1 : ε * δ / 2 / (129 * (t : ℝ) / ε ^ 2) ≤
        min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ) :=
      div_le_div₀ (by positivity) hmin_ge htk_pos htk_le
    have heq : ε * δ / 2 / (129 * (t : ℝ) / ε ^ 2) = ε ^ 3 * δ / (258 * (t : ℝ)) := by
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hε.ne', ht0]; ring
    linarith
  have hlow : ((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ)⁻¹ * (ε * δ / (t : ℝ)) ^ (3 * c₀ + 4) ≤
      (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
        (min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ)) ^ c₀) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hpow_step : (ε * δ / (t : ℝ)) ^ (3 * c₀ + 4) ≤
        ε ^ 4 * (ε ^ 3 * δ / (t : ℝ)) ^ c₀ := by
      have h1 : (ε * δ / (t : ℝ)) ^ (3 * c₀ + 4) =
          (ε * δ / (t : ℝ)) ^ 4 * ((ε * δ / (t : ℝ)) ^ 3) ^ c₀ := by
        rw [pow_add, pow_mul, mul_comm]
      have h2 : (ε * δ / (t : ℝ)) ^ 4 ≤ ε ^ 4 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 4
        rw [div_le_iff₀ (by positivity)]
        have : ε * δ ≤ ε * 1 := mul_le_mul_of_nonneg_left hδ_le1 hε.le
        nlinarith
      have h3 : (ε * δ / (t : ℝ)) ^ 3 ≤ ε ^ 3 * δ / (t : ℝ) := by
        have h3a : (ε * δ / (t : ℝ)) ^ 3 = (ε ^ 3 * δ / (t : ℝ)) * (δ / (t : ℝ)) ^ 2 := by
          have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [ht0]
        have h3b : (δ / (t : ℝ)) ^ 2 ≤ 1 := by
          have : δ / (t : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith [div_nonneg hδ_pos.le (by positivity : (0 : ℝ) ≤ (t : ℝ))]
        rw [h3a]
        nlinarith [show (0 : ℝ) ≤ ε ^ 3 * δ / (t : ℝ) by positivity]
      have h4 : ((ε * δ / (t : ℝ)) ^ 3) ^ c₀ ≤ (ε ^ 3 * δ / (t : ℝ)) ^ c₀ :=
        pow_le_pow_left₀ (by positivity) h3 c₀
      rw [h1]
      exact mul_le_mul h2 h4 (by positivity) (by positivity)
    have hk_inv2 : ε ^ 4 / 129 ^ 2 ≤ (k : ℝ)⁻¹ ^ 2 := by
      have h1 : (129 / ε ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos hk_le
      have h2 : ((129 / ε ^ 2)⁻¹) ^ 2 ≤ (k : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have heq : ((129 / ε ^ 2)⁻¹) ^ 2 = ε ^ 4 / 129 ^ 2 := by field_simp [hε.ne']
      linarith
    have hconst : (129 : ℝ) ^ 2 * (258 : ℝ) ^ c₀ ≤ (516 : ℝ) ^ (c₀ + 2) := by
      calc (129 : ℝ) ^ 2 * (258 : ℝ) ^ c₀
          ≤ (516 : ℝ) ^ 2 * (516 : ℝ) ^ c₀ := by gcongr <;> norm_num
        _ = (516 : ℝ) ^ (c₀ + 2) := by rw [← pow_add, add_comm]
    have hratio_pow : (ε ^ 3 * δ / (t : ℝ)) ^ c₀ / (258 : ℝ) ^ c₀ ≤
        (min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ)) ^ c₀ := by
      have h1 : (ε ^ 3 * δ / (258 * (t : ℝ))) ^ c₀ ≤
          (min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ)) ^ c₀ :=
        pow_le_pow_left₀ (by positivity) hratio c₀
      have heq : (ε ^ 3 * δ / (258 * (t : ℝ))) ^ c₀ =
          (ε ^ 3 * δ / (t : ℝ)) ^ c₀ / (258 : ℝ) ^ c₀ := by
        rw [show ε ^ 3 * δ / (258 * (t : ℝ)) = (ε ^ 3 * δ / (t : ℝ)) / 258 by ring, div_pow]
      linarith
    have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀
    calc ((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ)⁻¹ * (ε * δ / (t : ℝ)) ^ (3 * c₀ + 4)
        = (C₀ : ℝ)⁻¹ * ((516 : ℝ) ^ (c₀ + 2))⁻¹ * (ε * δ / (t : ℝ)) ^ (3 * c₀ + 4) := by
          push_cast; rw [mul_inv]
      _ ≤ (C₀ : ℝ)⁻¹ * ((129 : ℝ) ^ 2 * (258 : ℝ) ^ c₀)⁻¹ *
            (ε ^ 4 * (ε ^ 3 * δ / (t : ℝ)) ^ c₀) := by
          have hinv := inv_anti₀ (by positivity) hconst
          gcongr
      _ = (ε ^ 4 / 129 ^ 2) * ((C₀ : ℝ)⁻¹ * ((ε ^ 3 * δ / (t : ℝ)) ^ c₀ / (258 : ℝ) ^ c₀)) := by
          field_simp [hC0_pos.ne']
      _ ≤ (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
            (min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ)) ^ c₀) := by gcongr
  have hi' : (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
      (min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ)) ^ c₀) ≤
      𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
    have heq : (k : ℝ)⁻¹ * η_fn t (k * 1) (min (ε / 2) (δ / 2)) =
        (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ * (min (ε / 2) (δ / 2) / ((t * k : ℕ) : ℝ)) ^ c₀) := by
      simp only [η_fn, mul_one]; ring
    linarith
  exact hlow.trans hi'

/-- Strong (`polylog(1/δ)`) variant of `claim:eps-dependent-conjecture`
(`query-weight-conj.tex:36`): `StrongHeavyVariableConjecture` upgrades to
`poly(ε / (t log(1/δ)))`. -/
theorem strong_eps_dependent_conjecture (hSHV : StrongHeavyVariableConjecture) :
    ∃ (C c : ℕ), 1 ≤ C ∧
      ∀ {N t : ℕ} {W : Type} [Fintype W] (A : ParallelQuantumAlg N 1 t W)
        {ε : ℝ}, 1 ≤ t → 0 < ε →
        let δ := unifProbPred (fun x : Fin N → Bool ↦
          ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)
        0 < δ →
        ∃ i : Fin N,
          (C : ℝ)⁻¹ * ((t : ℝ) * max 1 (Real.log (1 / δ)) / min 1 ε) ^ (-(c : ℤ)) ≤
            𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  obtain ⟨C₀, c₀, hC₀, hSHV⟩ := hSHV
  refine ⟨C₀ * 516 ^ (c₀ + 2), 3 * c₀ + 4,
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro N t W _ A ε ht hε δ hδ_pos
  have hε_le1 : ε ≤ 1 := eps_le_one_of_dev_pos A hδ_pos
  rw [min_eq_right hε_le1]
  set k := Nat.ceil (128 / ε ^ 2)
  obtain ⟨_, hk_pos, hk1, hk_le⟩ := ceil_128_div_sq_bounds hε hε_le1
  let η_fn : ℕ → ℕ → ℝ → ℝ := fun d t' δB ↦
    (t' : ℝ)⁻¹ * ((C₀ : ℝ)⁻¹ * (((d * t' : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ (-(c₀ : ℤ)))
  have hbound : ∀ (t' : ℕ) (W' : Type) [Fintype W'] (B : ParallelQuantumAlg N t' t W'),
      let δB := min (unifProb (accSet B.acceptProb)) (unifProb (rejSet B.acceptProb))
      0 < δB → ∃ i : Fin N, η_fn t t' δB ≤ 𝔼 x : Fin N → Bool, B.totalIndexWeight x i := by
    intro t' W' _ B δB hδB_pos
    have ht' : 1 ≤ t' := pos_of_min_acc_rej_pos B hδB_pos
    let B' := B.flattenToSequential ht'
    have hB'_acc : B'.acceptProb = B.acceptProb :=
      funext fun x ↦ flattenToSequential_acceptProb B ht' x
    have hδB' : 0 < min (unifProb (accSet B'.acceptProb)) (unifProb (rejSet B'.acceptProb)) := by
      simpa only [hB'_acc] using hδB_pos
    obtain ⟨i, hi⟩ := hSHV B' (Nat.mul_pos ht ht') hδB'
    refine ⟨i, ?_⟩
    rw [hB'_acc] at hi
    have hwt : 𝔼 x : Fin N → Bool, B'.totalIndexWeight x i ≤
        (t' : ℝ) * 𝔼 x : Fin N → Bool, B.totalIndexWeight x i := by
      rw [Finset.mul_expect]
      exact Finset.expect_le_expect fun x _ ↦ flattenToSequential_totalIndexWeight_le B ht' x i
    have ht'_pos : (0 : ℝ) < (t' : ℝ) := Nat.cast_pos.mpr ht'
    have h1 := hi.trans hwt
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht'_pos.le)
    have heq : (t' : ℝ)⁻¹ * ((t' : ℝ) * 𝔼 x : Fin N → Bool, B.totalIndexWeight x i) =
        𝔼 x : Fin N → Bool, B.totalIndexWeight x i := by field_simp [ht'_pos.ne']
    linarith
  have hmono : ∀ t' δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → η_fn t t' δ₁ ≤ η_fn t t' δ₂ := by
    intro t' δ₁ δ₂ hδ₁ hle
    dsimp only [η_fn]
    by_cases ht'0 : t' = 0
    · subst ht'0; simp
    · have ht'_pos : (0 : ℝ) < ((t * t' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ht (by omega))
      have hδ₂ : 0 < δ₂ := hδ₁.trans_le hle
      have hlog : max 1 (Real.log (1 / δ₂)) ≤ max 1 (Real.log (1 / δ₁)) :=
        max_le_max_left 1 (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ₁ hle))
      have hpos2 : 0 < ((t * t' : ℕ) : ℝ) * max 1 (Real.log (1 / δ₂)) :=
        mul_pos ht'_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hpow : (((t * t' : ℕ) : ℝ) * max 1 (Real.log (1 / δ₁))) ^ (-(c₀ : ℤ)) ≤
          (((t * t' : ℕ) : ℝ) * max 1 (Real.log (1 / δ₂))) ^ (-(c₀ : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hpos2 _) (pow_le_pow_left₀ hpos2.le (by gcongr) _)
      gcongr
  obtain ⟨i, hi⟩ := eps_dependence_heavy_variable η_fn hbound hmono A hε hδ_pos
  refine ⟨i, ?_⟩
  set δB := min (ε / 2) (δ / 2)
  have hδ'_pos : 0 < δB := lt_min (by linarith) (by linarith)
  have htk : 1 ≤ t * k := Nat.mul_pos ht hk1
  set L_δ := max 1 (Real.log (1 / δ))
  have hLδ1 : 1 ≤ L_δ := le_max_left _ _
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_δB : max 1 (Real.log (1 / δB)) ≤ (4 / ε) * L_δ := by
    have h3 : Real.log (1 / δB) ≤ max (2 / ε) (2 * L_δ) := by
      by_cases h : ε / 2 ≤ δ / 2
      · rw [show δB = ε / 2 from min_eq_left h]
        have heq : 1 / (ε / 2) = 2 / ε := by field_simp [hε.ne']
        rw [heq]
        exact ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)).trans
          (le_max_left _ _)
      · push Not at h
        rw [show δB = δ / 2 from min_eq_right h.le]
        have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ_pos.ne']
        rw [heq, Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
        have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        have hlogδ : Real.log (1 / δ) ≤ L_δ := le_max_right _ _
        exact (by linarith : Real.log 2 + Real.log (1 / δ) ≤ 2 * L_δ).trans (le_max_right _ _)
    have h2ε : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
    have h4ε : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
    have hmax : max (2 / ε) (2 * L_δ) ≤ (4 / ε) * L_δ := by
      refine max_le ?_ ?_
      · have h1' : (2 / ε) * 1 ≤ (2 / ε) * (2 * L_δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have heq : (2 / ε) * (2 * L_δ) = (4 / ε) * L_δ := by ring
        linarith
      · have h1' : 1 * (2 * L_δ) ≤ (2 / ε) * (2 * L_δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have heq : (2 / ε) * (2 * L_δ) = (4 / ε) * L_δ := by ring
        linarith
    refine max_le ?_ (h3.trans hmax)
    have : 1 * 1 ≤ (4 / ε) * L_δ := mul_le_mul (by linarith) hLδ1 zero_le_one (by positivity)
    linarith
  set M := (t : ℝ) * L_δ / ε
  have hM1 : 1 ≤ M := by
    rw [le_div_iff₀ hε]
    have : (1 : ℝ) ≤ (t : ℝ) * L_δ := by nlinarith
    linarith
  have hεinv_le_M : 1 / ε ≤ M := by
    simp only [M, div_eq_mul_inv]
    have : 1 ≤ (t : ℝ) * L_δ := by nlinarith
    have : 1 * ε⁻¹ ≤ ((t : ℝ) * L_δ) * ε⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have harg_le : ((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB)) ≤ 516 * M ^ 3 := by
    have htk_le : ((t * k : ℕ) : ℝ) ≤ 129 * (t : ℝ) / ε ^ 2 := by
      rw [Nat.cast_mul]
      have h1 := mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg t)
      have heq : (t : ℝ) * (129 / ε ^ 2) = 129 * (t : ℝ) / ε ^ 2 := by ring
      linarith
    calc ((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))
        ≤ (129 * (t : ℝ) / ε ^ 2) * ((4 / ε) * L_δ) :=
          mul_le_mul htk_le hlog_δB (le_trans zero_le_one (le_max_left _ _)) (by positivity)
      _ = 516 * M * (1 / ε) ^ 2 := by simp only [M]; ring
      _ ≤ 516 * M * M ^ 2 := by gcongr
      _ = 516 * M ^ 3 := by ring
  have hdenom_le : (k : ℝ) ^ 2 * ((C₀ : ℝ) *
      (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ c₀) ≤
      ((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ) * M ^ (3 * c₀ + 4) := by
    have hk2 : (k : ℝ) ^ 2 ≤ (516 : ℝ) ^ 2 * M ^ 4 := by
      have h1 : (k : ℝ) ≤ 516 * M ^ 2 := by
        calc (k : ℝ) ≤ 129 / ε ^ 2 := hk_le
          _ = 129 * (1 / ε) ^ 2 := by ring
          _ ≤ 516 * M ^ 2 := by gcongr; norm_num
      calc (k : ℝ) ^ 2 ≤ (516 * M ^ 2) ^ 2 := pow_le_pow_left₀ hk_pos.le h1 2
        _ = (516 : ℝ) ^ 2 * M ^ 4 := by ring
    have hpow : (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ c₀ ≤
        (516 : ℝ) ^ c₀ * M ^ (3 * c₀) := by
      calc (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ c₀
          ≤ (516 * M ^ 3) ^ c₀ := pow_le_pow_left₀ (by positivity) harg_le c₀
        _ = (516 : ℝ) ^ c₀ * M ^ (3 * c₀) := by rw [mul_pow, ← pow_mul]
    calc (k : ℝ) ^ 2 * ((C₀ : ℝ) * (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ c₀)
        ≤ ((516 : ℝ) ^ 2 * M ^ 4) * ((C₀ : ℝ) * ((516 : ℝ) ^ c₀ * M ^ (3 * c₀))) := by gcongr
      _ = (C₀ : ℝ) * ((516 : ℝ) ^ 2 * (516 : ℝ) ^ c₀) * (M ^ 4 * M ^ (3 * c₀)) := by ring
      _ = ((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ) * M ^ (3 * c₀ + 4) := by
          rw [← pow_add, ← pow_add, add_comm 2 c₀, add_comm 4 (3 * c₀)]; push_cast; ring
  have hinv_le : ((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ)⁻¹ * M ^ (-((3 * c₀ + 4 : ℕ) : ℤ)) ≤
      (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
        (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ (-(c₀ : ℤ))) := by
    have hL : ((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ)⁻¹ * M ^ (-((3 * c₀ + 4 : ℕ) : ℤ)) =
        (((C₀ * 516 ^ (c₀ + 2) : ℕ) : ℝ) * M ^ (3 * c₀ + 4))⁻¹ := by
      rw [zpow_neg, zpow_natCast, mul_inv]
    have hR : (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
          (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ (-(c₀ : ℤ))) =
        ((k : ℝ) ^ 2 * ((C₀ : ℝ) * (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ c₀))⁻¹ := by
      rw [zpow_neg, zpow_natCast, mul_inv, mul_inv, inv_pow]
    have hpos : 0 < (k : ℝ) ^ 2 * ((C₀ : ℝ) *
        (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ c₀) := by
      have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀
      have htk_pos : (0 : ℝ) < ((t * k : ℕ) : ℝ) := Nat.cast_pos.mpr htk
      have hmax_pos : (0 : ℝ) < max 1 (Real.log (1 / δB)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    rw [hL, hR]
    exact inv_anti₀ hpos hdenom_le
  have hi' : (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
      (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ (-(c₀ : ℤ))) ≤
      𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
    have heq : (k : ℝ)⁻¹ * η_fn t (k * 1) δB =
        (k : ℝ)⁻¹ ^ 2 * ((C₀ : ℝ)⁻¹ *
          (((t * k : ℕ) : ℝ) * max 1 (Real.log (1 / δB))) ^ (-(c₀ : ℤ))) := by
      simp only [η_fn, mul_one]; ring
    linarith
  exact hinv_le.trans hi'

/-! ### `claim:our conjecture implies simulation conjecture` and Strong Variant -/

/-- **Claim (`claim:our conjecture implies simulation conjecture`, `query-weight-conj.tex:15-23`)**:
`HeavyVariableConjecture` implies `SimulationConjecture`. -/
theorem heavyVariable_implies_simulation (hHV : HeavyVariableConjecture) :
    SimulationConjecture := by
  obtain ⟨C, c, hC, heps⟩ := eps_dependent_conjecture hHV
  refine ⟨16 * (2 * C * 2 ^ c) ^ 2 + 8, 2 * c + 3, by omega, ?_⟩
  intro N t W _ A ε δ ht hε hδ
  set ε₀ := min 1 ε
  set δ₀ := min 1 δ
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one hε
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one hδ
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left 1 ε
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left 1 δ
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set η : ℝ := (C : ℝ)⁻¹ * (ε₀ * (δ₀ / 2) / (t : ℝ)) ^ c / 2
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hη_pos : 0 < η := by positivity
  set D : ℕ := Nat.ceil (2 * ((t : ℝ) * (1 : ℝ)) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) / η ^ 2) +
    Nat.ceil (2 * ((t : ℝ) * (1 : ℝ)) / η) + 1
  let choose := exactRegularSelector A η
  let T := greedyRegularityTree A.acceptProb choose (fun _ ↦ none) D
  refine ⟨T, ?_, ?_⟩
  · have hdepth_le : (T.depth : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast greedyRegularityTree_depth_le A.acceptProb choose (fun _ ↦ none) D
    set B : ℝ := (t : ℝ) / (ε₀ * δ₀)
    have hB1 : 1 ≤ B := by
      rw [le_div_iff₀ (by positivity)]
      have : ε₀ * δ₀ ≤ 1 := by nlinarith
      linarith
    have hη_inv : η⁻¹ = (2 * (C : ℝ) * (2 : ℝ) ^ c) * B ^ c := by
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [η, div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow]
      rw [show ε₀⁻¹ * (δ₀⁻¹ * 2) * (t : ℝ) = 2 * B by
        simp only [B]; field_simp [hε₀_pos.ne', hδ₀_pos.ne', ht0], mul_pow]
      ring
    have hlog_le : max 1 (Real.log (1 / (δ₀ / 2))) ≤ 2 * B := by
      refine max_le (by linarith) ?_
      have h1 : Real.log (1 / (δ₀ / 2)) ≤ 1 / (δ₀ / 2) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h2 : 1 / (δ₀ / 2) ≤ 2 * B := by
        have heq : 1 / (δ₀ / 2) = 2 * (1 / δ₀) := by field_simp [hδ₀_pos.ne']
        rw [heq]
        have h3 : 1 / δ₀ ≤ B := by
          simp only [B]
          rw [div_le_div_iff₀ hδ₀_pos (by positivity)]
          have : ε₀ ≤ (t : ℝ) := hε₀_le1.trans ht1
          nlinarith
        linarith
      exact h1.trans h2
    have ht_le_B : (t : ℝ) ≤ B := by
      simp only [B]
      rw [le_div_iff₀ (by positivity)]
      have : ε₀ * δ₀ ≤ 1 := by nlinarith
      nlinarith
    set K : ℝ := 2 * (C : ℝ) * (2 : ℝ) ^ c
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      have : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
      nlinarith
    have hterm1 : 2 * ((t : ℝ) * 1) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) / η ^ 2 ≤
        4 * K ^ 2 * B ^ (2 * c + 3) := by
      have heq : 2 * ((t : ℝ) * 1) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) / η ^ 2 =
          2 * (t : ℝ) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) * (η⁻¹) ^ 2 := by ring
      rw [heq, hη_inv]
      calc 2 * (t : ℝ) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) * (K * B ^ c) ^ 2
          ≤ 2 * B ^ 2 * (2 * B) * (K * B ^ c) ^ 2 := by gcongr
        _ = 4 * K ^ 2 * (B ^ (2 * c) * B ^ 3) := by rw [mul_pow, ← pow_mul, mul_comm c 2]; ring
        _ = 4 * K ^ 2 * B ^ (2 * c + 3) := by rw [← pow_add]
    have hterm2 : 2 * ((t : ℝ) * 1) / η ≤ 2 * K ^ 2 * B ^ (2 * c + 3) := by
      have heq : 2 * ((t : ℝ) * 1) / η = 2 * (t : ℝ) * η⁻¹ := by ring
      rw [heq, hη_inv]
      have hK_le : K ≤ K ^ 2 := by nlinarith
      have hB_pow : B ^ (c + 1) ≤ B ^ (2 * c + 3) := pow_le_pow_right₀ hB1 (by omega)
      calc 2 * (t : ℝ) * (K * B ^ c)
          ≤ 2 * B * (K ^ 2 * B ^ c) := by gcongr
        _ = 2 * K ^ 2 * B ^ (c + 1) := by rw [pow_succ]; ring
        _ ≤ 2 * K ^ 2 * B ^ (2 * c + 3) := by gcongr
    have hc1 : (Nat.ceil (2 * ((t : ℝ) * 1) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) / η ^ 2) : ℝ) <
        2 * ((t : ℝ) * 1) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) / η ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc2 : (Nat.ceil (2 * ((t : ℝ) * 1) / η) : ℝ) < 2 * ((t : ℝ) * 1) / η + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hDcast : (D : ℝ) =
        (Nat.ceil (2 * ((t : ℝ) * 1) ^ 2 * max 1 (Real.log (1 / (δ₀ / 2))) / η ^ 2) : ℝ) +
        (Nat.ceil (2 * ((t : ℝ) * 1) / η) : ℝ) + 1 := by simp only [D, Nat.cast_add, Nat.cast_one]
    have hB_big : 1 ≤ B ^ (2 * c + 3) := one_le_pow₀ hB1
    have hK_cast : ((16 * (2 * C * 2 ^ c) ^ 2 + 8 : ℕ) : ℝ) = 16 * K ^ 2 + 8 := by
      simp only [K]; push_cast; ring
    rw [hK_cast]
    have hfin : (D : ℝ) ≤ (16 * K ^ 2 + 8) * B ^ (2 * c + 3) := by
      have : 0 ≤ K ^ 2 * B ^ (2 * c + 3) := by positivity
      nlinarith
    exact hdepth_le.trans hfin
  · have hreg_prob := regularity_lemma A ht le_rfl hη_pos (by linarith : 0 < δ₀ / 2)
    simp only [Nat.cast_one] at hreg_prob
    have hconc : ∀ π : Restriction N, (A.restrictAlg π).IsRegular η →
        unifProbPred (fun y : Fin N → Bool ↦
          ε ≤ |(A.restrictAlg π).acceptProb y -
            𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|) ≤ δ₀ / 2 := by
      intro π hπreg
      by_contra hgt
      push Not at hgt
      have hδ_pos : 0 < unifProbPred (fun y : Fin N → Bool ↦
          ε ≤ |(A.restrictAlg π).acceptProb y -
            𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|) :=
        (by positivity : (0 : ℝ) < δ₀ / 2).trans hgt
      obtain ⟨i, hi⟩ := heps (A.restrictAlg π) ht hε hδ_pos
      have h1 : (C : ℝ)⁻¹ * (ε₀ * (δ₀ / 2) / (t : ℝ)) ^ c ≤
          (C : ℝ)⁻¹ * (ε₀ * unifProbPred (fun y : Fin N → Bool ↦
            ε ≤ |(A.restrictAlg π).acceptProb y -
              𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|) / (t : ℝ)) ^ c := by
        gcongr
      have h2 := hπreg.le i
      have h3 : 2 * η = (C : ℝ)⁻¹ * (ε₀ * (δ₀ / 2) / (t : ℝ)) ^ c := by simp only [η]; ring
      linarith
    have happrox := regularityTree_approx A choose
      (fun π i hi ↦ (exactRegularSelector_some A η π i hi).1) D (by linarith : 0 ≤ δ₀ / 2)
      hreg_prob hconc
    have hδ₀_le : δ₀ ≤ δ := min_le_right 1 δ
    linarith

/-- **Strong implication (`query-weight-conj.tex:36`)**:
`StrongHeavyVariableConjecture` implies `StrongSimulationConjecture`. -/
theorem strongHeavyVariable_implies_strongSimulation (hSHV : StrongHeavyVariableConjecture) :
    StrongSimulationConjecture := by
  obtain ⟨C, c, hC, heps⟩ := strong_eps_dependent_conjecture hSHV
  refine ⟨16 * (2 * C * 2 ^ c) ^ 2 + 8, 2 * c + 3, by omega, ?_⟩
  intro N t W _ A ε δ ht hε hδ
  set ε₀ := min 1 ε
  set L_δ := max 1 (Real.log (1 / δ))
  set L_δ2 := max 1 (Real.log (1 / (δ / 2)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one hε
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left 1 ε
  have hLδ1 : 1 ≤ L_δ := le_max_left _ _
  have hLδ2_1 : 1 ≤ L_δ2 := le_max_left _ _
  have hLδ2_le : L_δ2 ≤ 2 * L_δ := by
    have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ.ne']
    have hlog_mul : Real.log (2 * (1 / δ)) = Real.log 2 + Real.log (1 / δ) :=
      Real.log_mul (by norm_num) (ne_of_gt (by positivity))
    simp only [L_δ2, heq, hlog_mul]
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hlogδ : Real.log (1 / δ) ≤ L_δ := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  set η : ℝ := (C : ℝ)⁻¹ * ((t : ℝ) * L_δ2 / ε₀) ^ (-(c : ℤ)) / 2
  have hη_pos : 0 < η := by positivity
  set D : ℕ := Nat.ceil (2 * ((t : ℝ) * (1 : ℝ)) ^ 2 * L_δ2 / η ^ 2) +
    Nat.ceil (2 * ((t : ℝ) * (1 : ℝ)) / η) + 1
  let choose := exactRegularSelector A η
  let T := greedyRegularityTree A.acceptProb choose (fun _ ↦ none) D
  refine ⟨T, ?_, ?_⟩
  · have hdepth_le : (T.depth : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast greedyRegularityTree_depth_le A.acceptProb choose (fun _ ↦ none) D
    set B : ℝ := (t : ℝ) * L_δ / ε₀
    have hB1 : 1 ≤ B := by
      rw [le_div_iff₀ hε₀_pos]
      have : (1 : ℝ) ≤ (t : ℝ) * L_δ := by nlinarith
      linarith
    have ht_le_B : (t : ℝ) ≤ B := by
      rw [le_div_iff₀ hε₀_pos]
      calc (t : ℝ) * ε₀ ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left hε₀_le1 (by positivity)
        _ ≤ (t : ℝ) * L_δ := mul_le_mul_of_nonneg_left hLδ1 (by positivity)
    have hLδ_le_B : L_δ ≤ B := by
      rw [le_div_iff₀ hε₀_pos]
      calc L_δ * ε₀ ≤ L_δ * 1 := mul_le_mul_of_nonneg_left hε₀_le1 (by positivity)
        _ = 1 * L_δ := by ring
        _ ≤ (t : ℝ) * L_δ := mul_le_mul_of_nonneg_right ht1 (by positivity)
    set K : ℝ := 2 * (C : ℝ) * (2 : ℝ) ^ c
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      have : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
      nlinarith
    have hη_inv : η⁻¹ ≤ K * B ^ c := by
      have heq : η⁻¹ = 2 * (C : ℝ) * ((t : ℝ) * L_δ2 / ε₀) ^ c := by
        simp only [η, div_eq_mul_inv, mul_inv, inv_inv, zpow_neg, zpow_natCast]
        ring
      rw [heq]
      have harg : (t : ℝ) * L_δ2 / ε₀ ≤ 2 * B := by
        have h1 : (t : ℝ) * L_δ2 / ε₀ ≤ (t : ℝ) * (2 * L_δ) / ε₀ := by gcongr
        have heq2 : (t : ℝ) * (2 * L_δ) / ε₀ = 2 * B := by simp only [B]; ring
        linarith
      calc 2 * (C : ℝ) * ((t : ℝ) * L_δ2 / ε₀) ^ c
          ≤ 2 * (C : ℝ) * (2 * B) ^ c := by gcongr
        _ = K * B ^ c := by simp only [K, mul_pow]; ring
    have hterm1 : 2 * ((t : ℝ) * 1) ^ 2 * L_δ2 / η ^ 2 ≤ 4 * K ^ 2 * B ^ (2 * c + 3) := by
      have heq : 2 * ((t : ℝ) * 1) ^ 2 * L_δ2 / η ^ 2 =
          2 * (t : ℝ) ^ 2 * L_δ2 * (η⁻¹) ^ 2 := by ring
      rw [heq]
      have hL2B : L_δ2 ≤ 2 * B := hLδ2_le.trans (by linarith)
      calc 2 * (t : ℝ) ^ 2 * L_δ2 * (η⁻¹) ^ 2
          ≤ 2 * B ^ 2 * (2 * B) * (K * B ^ c) ^ 2 := by gcongr
        _ = 4 * K ^ 2 * (B ^ (2 * c) * B ^ 3) := by rw [mul_pow, ← pow_mul, mul_comm c 2]; ring
        _ = 4 * K ^ 2 * B ^ (2 * c + 3) := by rw [← pow_add]
    have hterm2 : 2 * ((t : ℝ) * 1) / η ≤ 2 * K ^ 2 * B ^ (2 * c + 3) := by
      have heq : 2 * ((t : ℝ) * 1) / η = 2 * (t : ℝ) * η⁻¹ := by ring
      rw [heq]
      have hK_le : K ≤ K ^ 2 := by nlinarith
      have hB_pow : B ^ (c + 1) ≤ B ^ (2 * c + 3) := pow_le_pow_right₀ hB1 (by omega)
      calc 2 * (t : ℝ) * η⁻¹
          ≤ 2 * B * (K ^ 2 * B ^ c) := by gcongr; exact hη_inv.trans (by gcongr)
        _ = 2 * K ^ 2 * B ^ (c + 1) := by rw [pow_succ]; ring
        _ ≤ 2 * K ^ 2 * B ^ (2 * c + 3) := by gcongr
    have hc1 : (Nat.ceil (2 * ((t : ℝ) * 1) ^ 2 * L_δ2 / η ^ 2) : ℝ) <
        2 * ((t : ℝ) * 1) ^ 2 * L_δ2 / η ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hc2 : (Nat.ceil (2 * ((t : ℝ) * 1) / η) : ℝ) < 2 * ((t : ℝ) * 1) / η + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hDcast : (D : ℝ) =
        (Nat.ceil (2 * ((t : ℝ) * 1) ^ 2 * L_δ2 / η ^ 2) : ℝ) +
        (Nat.ceil (2 * ((t : ℝ) * 1) / η) : ℝ) + 1 := by simp only [D, Nat.cast_add, Nat.cast_one]
    have hB_big : 1 ≤ B ^ (2 * c + 3) := one_le_pow₀ hB1
    have hK_cast : ((16 * (2 * C * 2 ^ c) ^ 2 + 8 : ℕ) : ℝ) = 16 * K ^ 2 + 8 := by
      simp only [K]; push_cast; ring
    rw [hK_cast]
    have hfin : (D : ℝ) ≤ (16 * K ^ 2 + 8) * B ^ (2 * c + 3) := by
      have : 0 ≤ K ^ 2 * B ^ (2 * c + 3) := by positivity
      nlinarith
    exact hdepth_le.trans hfin
  · have hreg_prob := regularity_lemma A ht le_rfl hη_pos (by linarith : 0 < δ / 2)
    simp only [Nat.cast_one] at hreg_prob
    have hconc : ∀ π : Restriction N, (A.restrictAlg π).IsRegular η →
        unifProbPred (fun y : Fin N → Bool ↦
          ε ≤ |(A.restrictAlg π).acceptProb y -
            𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|) ≤ δ / 2 := by
      intro π hπreg
      by_contra hgt
      push Not at hgt
      set δ_π := unifProbPred (fun y : Fin N → Bool ↦
        ε ≤ |(A.restrictAlg π).acceptProb y -
          𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|)
      have hδ_pos : 0 < δ_π := (by positivity : (0 : ℝ) < δ / 2).trans hgt
      obtain ⟨i, hi⟩ := heps (A.restrictAlg π) ht hε hδ_pos
      have hlog_le : max 1 (Real.log (1 / δ_π)) ≤ L_δ2 :=
        max_le_max_left 1 (Real.log_le_log (by positivity)
          (one_div_le_one_div_of_le (by positivity) hgt.le))
      have hpow_le : ((t : ℝ) * L_δ2 / ε₀) ^ (-(c : ℤ)) ≤
          ((t : ℝ) * max 1 (Real.log (1 / δ_π)) / ε₀) ^ (-(c : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        have hpos : 0 < (t : ℝ) * max 1 (Real.log (1 / δ_π)) / ε₀ :=
          div_pos (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hε₀_pos
        exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le (by gcongr) _)
      have h1 : (C : ℝ)⁻¹ * ((t : ℝ) * L_δ2 / ε₀) ^ (-(c : ℤ)) ≤
          (C : ℝ)⁻¹ * ((t : ℝ) * max 1 (Real.log (1 / δ_π)) / ε₀) ^ (-(c : ℤ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have h2 := hπreg.le i
      have h3 : 2 * η = (C : ℝ)⁻¹ * ((t : ℝ) * L_δ2 / ε₀) ^ (-(c : ℤ)) := by simp only [η]; ring
      linarith
    have happrox := regularityTree_approx A choose
      (fun π i hi ↦ (exactRegularSelector_some A η π i hi).1) D (by linarith : 0 ≤ δ / 2)
      hreg_prob hconc
    linarith

/-! ### `prop:query-weight-to-inf` and `claim:AA-to-us` (`AA-implies-us.tex`) -/

/-- **Proposition (`prop:query-weight-to-inf`, `AA-implies-us.tex:11-35`)**:
for every `d`-round `t`-parallel quantum algorithm `A` and coordinate `i`,
`𝔼_x[(f(x) - f(x^{⊕ i}))^2] = 4 · Inf_i(f) ≤ 16 d · 𝔼_x[W_i(x)]`. -/
theorem query_weight_ge_influence_div {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (i : Fin N) :
    4 * influence i A.acceptProb ≤ 16 * (d : ℝ) * 𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  have hpt : ∀ x : Fin N → Bool,
      4 * derivative i A.acceptProb x ^ 2 ≤ 16 * (d : ℝ) * A.totalIndexWeight x i := fun x ↦ by
    let y : Fin N → Bool := Function.update x i (!x i)
    have hderiv_sq : 4 * derivative i A.acceptProb x ^ 2 =
        (A.acceptProb x - A.acceptProb y) ^ 2 := by
      unfold derivative
      cases hx : x i
      · have hx0 : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
        have hx1 : Function.update x i true = y := by simp [y, hx]
        rw [hx0, hx1]; ring
      · have hx1 : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
        have hx0 : Function.update x i false = y := by simp [y, hx]
        rw [hx0, hx1]; ring
    have hdist_diff : ∀ r : Fin d,
        distW (A.roundIndexWeight x r) x y = A.roundIndexWeight x r i := fun r ↦ by
      rw [distW_eq_sum]
      rw [Finset.sum_eq_single i]
      · intro j hj hji
        rw [mem_hammingDiff] at hj
        exact absurd (by simp [y, hji]) hj
      · intro hi
        rw [mem_hammingDiff] at hi
        exact absurd (by simp [y]) hi
    have hq := (A.quantum_model_distinguish x y).1.trans (A.quantum_model_distinguish x y).2
    simp_rw [hdist_diff] at hq
    have hcs : (∑ r : Fin d, Real.sqrt (A.roundIndexWeight x r i)) ^ 2 ≤
        (d : ℝ) * A.totalIndexWeight x i := by
      rw [A.totalIndexWeight_eq_sum]
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun r ↦ Real.sqrt (A.roundIndexWeight x r i))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      have hsq : ∀ r : Fin d, Real.sqrt (A.roundIndexWeight x r i) ^ 2 =
          A.roundIndexWeight x r i := fun r ↦ Real.sq_sqrt (A.roundIndexWeight_nonneg x r i)
      simp_rw [hsq] at h
      exact h
    have hsqrt_le : (A.acceptProb x - A.acceptProb y) ^ 2 ≤
        4 * (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 := by
      have hfx0 := A.acceptProb_nonneg x
      have hfx1 := A.acceptProb_le_one x
      have hfy0 := A.acceptProb_nonneg y
      have hfy1 := A.acceptProb_le_one y
      have hdiff : A.acceptProb x - A.acceptProb y =
          (Real.sqrt (A.acceptProb x) + Real.sqrt (A.acceptProb y)) *
            (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) := by
        have hx2 := Real.sq_sqrt hfx0
        have hy2 := Real.sq_sqrt hfy0
        nlinarith
      have hsum_le2 : Real.sqrt (A.acceptProb x) + Real.sqrt (A.acceptProb y) ≤ 2 := by
        have hx1 : Real.sqrt (A.acceptProb x) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hfx1
        have hy1 : Real.sqrt (A.acceptProb y) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hfy1
        linarith
      have hsum_nn : 0 ≤ Real.sqrt (A.acceptProb x) + Real.sqrt (A.acceptProb y) := by positivity
      have hsum_sq : (Real.sqrt (A.acceptProb x) + Real.sqrt (A.acceptProb y)) ^ 2 ≤ 4 := by
        nlinarith
      rw [hdiff, mul_pow]
      exact mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
    rw [hderiv_sq]
    have h4 : (2 * ∑ r : Fin d, Real.sqrt (A.roundIndexWeight x r i)) ^ 2 =
        4 * (∑ r : Fin d, Real.sqrt (A.roundIndexWeight x r i)) ^ 2 := by ring
    linarith
  unfold influence
  rw [Finset.mul_expect, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ ↦ hpt x

/-- **Claim (`claim:AA-to-us`, `AA-implies-us.tex:5-56`)**:
the Aaronson–Ambainis conjecture implies `HeavyVariableConjecture` (`conj:our conjecture`). -/
theorem aaronsonAmbainis_implies_heavyVariable (hAA : AaronsonAmbainisConjecture) :
    HeavyVariableConjecture := by
  obtain ⟨C, c, hC, hAA⟩ := hAA
  refine ⟨16 * C * 72 ^ c, c + 1, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro N t W _ A ht δ hδ_pos
  have hdeg : A.acceptProb ∈ lowDegree ℝ (Fin N) (2 * t) := by
    have h := A.acceptProb_mem_lowDegree
    simpa [mul_one] using h
  set v := 𝔼 x : Fin N → Bool, (A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y) ^ 2
  have hv_ge : δ / 36 ≤ v := by
    have hmarkov : (1 / 6 : ℝ) ^ 2 * unifProbPred (fun x : Fin N → Bool ↦
        1 / 6 ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) ≤ v := by
      classical
      rw [unifProbPred_eq_expect, Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ ↦ ?_
      by_cases hx : 1 / 6 ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|
      · simp only [hx, ↓reduceIte, mul_one]
        rw [← sq_abs (A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y)]
        exact pow_le_pow_left₀ (by norm_num) hx 2
      · simp only [hx, ↓reduceIte, mul_zero]; exact sq_nonneg _
    have hmin := min_acc_rej_le_dev_one_sixth A.acceptProb
    linarith
  have hv_pos : 0 < v := (by positivity : (0 : ℝ) < δ / 36).trans_le hv_ge
  obtain ⟨i, hi⟩ := hAA A.acceptProb (by omega) hdeg A.acceptProb_nonneg A.acceptProb_le_one hv_pos
  refine ⟨i, ?_⟩
  have hqw := query_weight_ge_influence_div A i
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (unifProb_le_one _)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hratio : δ / (72 * (t : ℝ)) ≤ v / ((2 * t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (δ / 36) / (2 * (t : ℝ)) ≤ v / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_right hv_ge (by positivity)
    have heq : (δ / 36) / (2 * (t : ℝ)) = δ / (72 * (t : ℝ)) := by ring
    linarith
  have hpow : (δ / (t : ℝ)) ^ (c + 1) / (72 : ℝ) ^ c ≤ (v / ((2 * t : ℕ) : ℝ)) ^ c / (t : ℝ) := by
    have h1 : (δ / (72 * (t : ℝ))) ^ c ≤ (v / ((2 * t : ℕ) : ℝ)) ^ c :=
      pow_le_pow_left₀ (by positivity) hratio c
    have heq1 : (δ / (72 * (t : ℝ))) ^ c = (δ / (t : ℝ)) ^ c / (72 : ℝ) ^ c := by
      rw [show δ / (72 * (t : ℝ)) = (δ / (t : ℝ)) / 72 by ring, div_pow]
    have h2 : (δ / (t : ℝ)) ^ (c + 1) ≤ (δ / (t : ℝ)) ^ c / (t : ℝ) := by
      rw [pow_succ, div_eq_mul_inv ((δ / (t : ℝ)) ^ c) (t : ℝ)]
      have hδt : δ / (t : ℝ) ≤ (t : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hδ_le1 (inv_nonneg.mpr (Nat.cast_nonneg t))
      exact mul_le_mul_of_nonneg_left hδt (by positivity)
    have h3 : (δ / (t : ℝ)) ^ (c + 1) / (72 : ℝ) ^ c ≤
        ((δ / (t : ℝ)) ^ c / (t : ℝ)) / (72 : ℝ) ^ c :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : ((δ / (t : ℝ)) ^ c / (t : ℝ)) / (72 : ℝ) ^ c =
        ((δ / (t : ℝ)) ^ c / (72 : ℝ) ^ c) / (t : ℝ) := by ring
    have h5 : ((δ / (t : ℝ)) ^ c / (72 : ℝ) ^ c) / (t : ℝ) ≤
        (v / ((2 * t : ℕ) : ℝ)) ^ c / (t : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hstep : ((16 * C * 72 ^ c : ℕ) : ℝ)⁻¹ * (δ / (t : ℝ)) ^ (c + 1) ≤
      (16 * (t : ℝ))⁻¹ * ((C : ℝ)⁻¹ * (v / ((2 * t : ℕ) : ℝ)) ^ c) := by
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heqL : ((16 * C * 72 ^ c : ℕ) : ℝ)⁻¹ * (δ / (t : ℝ)) ^ (c + 1) =
        (16 * (C : ℝ))⁻¹ * ((δ / (t : ℝ)) ^ (c + 1) / (72 : ℝ) ^ c) := by
      push_cast; field_simp [hC_pos.ne']
    have heqR : (16 * (t : ℝ))⁻¹ * ((C : ℝ)⁻¹ * (v / ((2 * t : ℕ) : ℝ)) ^ c) =
        (16 * (C : ℝ))⁻¹ * ((v / ((2 * t : ℕ) : ℝ)) ^ c / (t : ℝ)) := by
      field_simp [hC_pos.ne', ht0]
    rw [heqL, heqR]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hfin : (16 * (t : ℝ))⁻¹ * ((C : ℝ)⁻¹ * (v / ((2 * t : ℕ) : ℝ)) ^ c) ≤
      𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
    have h1 := hi.trans hqw
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (16 * (t : ℝ))⁻¹)
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (16 * (t : ℝ))⁻¹ * (16 * (t : ℝ) * 𝔼 x : Fin N → Bool, A.totalIndexWeight x i) =
        𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by field_simp [ht0]
    linarith
  exact hstep.trans hfin

end Papers.arxiv_2608_19158
