module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.TPigeonBasic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry, Stabilizer Transitivity, and Uniform Extension for `t-Pigeon` (`t-PPP`)

This module formalizes the permutation-group symmetry action of
`Perm (Fin ((t - 1) * N + 1)) × Perm (Fin N)` on `tPigeonInst N t`, the consistency
characterization (`tPigeon_consistentOn_iff`), stabilizer transitivity on strata
(`exists_stab_perm_tPigeon`), and Condition (2c) (`tPigeon_uniformExtension`) for Section 4.3
(`arxiv_1.tex:676-748`).
-/

public section

namespace Papers.arxiv_2606_04697

/-! ### Symmetry Action of `Perm (Fin ((t - 1) * N + 1)) × Perm (Fin N)` -/

/-- Action of `(σ, π)` on `tPigeonInst N t` inputs. -/
def tPigeonActInput {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1))) (π : Equiv.Perm (Fin N)) :
    (tPigeonInst N t).Input ≃ (tPigeonInst N t).Input where
  toFun x i := (x (σ.symm i)).map π
  invFun y i := (y (σ i)).map π.symm
  left_inv x := by funext i; simp [Option.map_map]
  right_inv y := by funext i; simp [Option.map_map]

/-- Action of `(σ, π)` on `tPigeonInst N t` partial assignments. -/
def tPigeonActPA {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1))) (π : Equiv.Perm (Fin N)) :
    (tPigeonInst N t).PA ≃ (tPigeonInst N t).PA where
  toFun ρ i := (ρ (σ.symm i)).map (Option.map π)
  invFun ρ i := (ρ (σ i)).map (Option.map π.symm)
  left_inv ρ := by
    funext i
    cases h : ρ i with
    | none => simp [h]
    | some a => cases a <;> simp [h]
  right_inv ρ := by
    funext i
    cases h : ρ i with
    | none => simp [h]
    | some a => cases a <;> simp [h]

theorem tPigeonActInput_fiber {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (x : (tPigeonInst N t).Input) (h : Fin N) :
    tPigeonFiberInput (tPigeonActInput σ π x) h =
      (tPigeonFiberInput x (π.symm h)).map σ.toEmbedding := by
  ext i
  simp only [mem_tPigeonFiberInput_iff, Finset.mem_map, Equiv.coe_toEmbedding, tPigeonActInput,
    Equiv.coe_fn_mk]
  constructor
  · intro hi
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    cases hx : x (σ.symm i) with
    | none => simp [hx] at hi
    | some h' =>
      simp only [hx, Option.map_some, Option.some.injEq] at hi
      rw [← hi, Equiv.symm_apply_apply]
  · rintro ⟨j, hj, rfl⟩
    simp [hj]

theorem tPigeonActInput_hard_iff {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (x : (tPigeonInst N t).Input) :
    tPigeonActInput σ π x ∈ tPigeonHard N t ↔ x ∈ tPigeonHard N t := by
  have h1 : (∃! i, tPigeonActInput σ π x i = none) ↔ (∃! i, x i = none) := by
    constructor
    · rintro ⟨i, hi, huniq⟩
      refine ⟨σ.symm i, ?_, fun j hj ↦ ?_⟩
      · simp only [tPigeonActInput, Equiv.coe_fn_mk, Option.map_eq_none_iff] at hi
        exact hi
      · have hσj : tPigeonActInput σ π x (σ j) = none := by simp [tPigeonActInput, hj]
        have := huniq (σ j) hσj
        rw [← this, Equiv.symm_apply_apply]
    · rintro ⟨i, hi, huniq⟩
      refine ⟨σ i, by simp [tPigeonActInput, hi], fun j hj ↦ ?_⟩
      simp only [tPigeonActInput, Equiv.coe_fn_mk, Option.map_eq_none_iff] at hj
      have := huniq (σ.symm j) hj
      rw [← this, Equiv.apply_symm_apply]
  have h2 : (∀ h, (tPigeonFiberInput (tPigeonActInput σ π x) h).card = t - 1) ↔
      (∀ h, (tPigeonFiberInput x h).card = t - 1) := by
    simp only [tPigeonActInput_fiber, Finset.card_map]
    exact ⟨fun H h ↦ by simpa using H (π h), fun H h ↦ H (π.symm h)⟩
  exact and_congr h1 h2

theorem tPigeonAct_extends_iff {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (x : (tPigeonInst N t).Input) (ρ : (tPigeonInst N t).PA) :
    PartialAssignment.Extends (tPigeonActInput σ π x) (tPigeonActPA σ π ρ) ↔
      PartialAssignment.Extends x ρ := by
  simp only [PartialAssignment.extends_iff, tPigeonActInput, tPigeonActPA, Equiv.coe_fn_mk]
  constructor
  · intro h i a hρi
    have h1 := h (σ i) (a.map π) (by simp [hρi])
    simp only [Equiv.symm_apply_apply] at h1
    exact (Equiv.optionCongr π).injective h1
  · intro h i b hρi
    cases h' : ρ (σ.symm i) with
    | none => simp [h'] at hρi
    | some a =>
      simp only [h', Option.map_some, Option.some.injEq] at hρi
      rw [← hρi, h (σ.symm i) a h']

theorem tPigeonAct_extendsPA_iff {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (ρ₁ ρ₂ : (tPigeonInst N t).PA) :
    PartialAssignment.ExtendsPA (tPigeonActPA σ π ρ₁) (tPigeonActPA σ π ρ₂) ↔
      PartialAssignment.ExtendsPA ρ₁ ρ₂ := by
  simp only [PartialAssignment.extendsPA_iff, tPigeonActPA, Equiv.coe_fn_mk]
  constructor
  · intro h i a h2
    have h1 := h (σ i) (a.map π) (by simp [h2])
    simp only [Equiv.symm_apply_apply] at h1
    cases h' : ρ₁ i with
    | none => simp [h'] at h1
    | some b =>
      simp only [h', Option.map_some, Option.some.injEq] at h1
      rw [(Equiv.optionCongr π).injective h1]
  · intro h i b h2
    cases h' : ρ₂ (σ.symm i) with
    | none => simp [h'] at h2
    | some a =>
      simp only [h', Option.map_some, Option.some.injEq] at h2
      rw [h (σ.symm i) a h', Option.map_some, h2]

theorem tPigeonAct_consistentOn_iff {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (ρ₁ ρ₂ : (tPigeonInst N t).PA) :
    PartialAssignment.ConsistentOn (tPigeonHard N t) (tPigeonActPA σ π ρ₁) (tPigeonActPA σ π ρ₂) ↔
      PartialAssignment.ConsistentOn (tPigeonHard N t) ρ₁ ρ₂ := by
  simp only [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    let x := (tPigeonActInput σ π).symm y
    have hyx : tPigeonActInput σ π x = y := (tPigeonActInput σ π).apply_symm_apply y
    rw [← hyx] at hy h1 h2
    exact ⟨x, (tPigeonActInput_hard_iff σ π x).mp hy,
      (tPigeonAct_extends_iff σ π x ρ₁).mp h1, (tPigeonAct_extends_iff σ π x ρ₂).mp h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨tPigeonActInput σ π x, (tPigeonActInput_hard_iff σ π x).mpr hx,
      (tPigeonAct_extends_iff σ π x ρ₁).mpr h1, (tPigeonAct_extends_iff σ π x ρ₂).mpr h2⟩

theorem tPigeonActPA_fiber {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (ρ : (tPigeonInst N t).PA) (h : Fin N) :
    tPigeonFiber (tPigeonActPA σ π ρ) h =
      (tPigeonFiber ρ (π.symm h)).map σ.toEmbedding := by
  ext i
  simp only [mem_tPigeonFiber_iff, Finset.mem_map, Equiv.coe_toEmbedding, tPigeonActPA,
    Equiv.coe_fn_mk]
  constructor
  · intro hi
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    cases hρ : ρ (σ.symm i) with
    | none => simp [hρ] at hi
    | some a =>
      cases a with
      | none => simp [hρ] at hi
      | some h' =>
        simp only [hρ, Option.map_some, Option.some.injEq] at hi
        rw [← hi, Equiv.symm_apply_apply]
  · rintro ⟨j, hj, rfl⟩
    simp [hj]

theorem tPigeonActPA_usedHoles {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (ρ : (tPigeonInst N t).PA) :
    tPigeonUsedHoles (tPigeonActPA σ π ρ) = (tPigeonUsedHoles ρ).map π.toEmbedding := by
  ext h
  rw [← tPigeonFiber_nonempty_iff, tPigeonActPA_fiber, Finset.map_nonempty,
    tPigeonFiber_nonempty_iff]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hm ↦ ⟨π.symm h, hm, π.apply_symm_apply h⟩, by rintro ⟨h', hh', rfl⟩; simpa using hh'⟩

theorem tPigeonActPA_fullGroup_iff {N t : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (ρ : (tPigeonInst N t).PA) :
    IsTPigeonFullGroup N t (tPigeonActPA σ π ρ) ↔ IsTPigeonFullGroup N t ρ := by
  have h1 : (∀ i, tPigeonActPA σ π ρ i ≠ some none) ↔ (∀ i, ρ i ≠ some none) := by
    constructor
    · intro h i hi
      exact h (σ i) (by simp [tPigeonActPA, hi])
    · intro h i hi
      simp only [tPigeonActPA, Equiv.coe_fn_mk] at hi
      cases hρ : ρ (σ.symm i) with
      | none => simp [hρ] at hi
      | some a =>
        cases a with
        | none => exact h (σ.symm i) hρ
        | some h' => simp [hρ] at hi
  have h2 :
      (∀ h, (tPigeonFiber (tPigeonActPA σ π ρ) h).card = 0 ∨
        (tPigeonFiber (tPigeonActPA σ π ρ) h).card = t - 1) ↔
      (∀ h, (tPigeonFiber ρ h).card = 0 ∨ (tPigeonFiber ρ h).card = t - 1) := by
    simp only [tPigeonActPA_fiber, Finset.card_map]
    exact ⟨fun H h ↦ by simpa using H (π h), fun H h ↦ H (π.symm h)⟩
  exact and_congr h1 h2

theorem tPigeonActPA_mem_tPigeonP_iff {N t m : ℕ} (σ : Equiv.Perm (Fin ((t - 1) * N + 1)))
    (π : Equiv.Perm (Fin N)) (ρ : (tPigeonInst N t).PA) :
    tPigeonActPA σ π ρ ∈ tPigeonP N t m ↔ ρ ∈ tPigeonP N t m := by
  rw [mem_tPigeonP_iff, mem_tPigeonP_iff, tPigeonActPA_fullGroup_iff, tPigeonActPA_usedHoles,
    Finset.card_map]

/-- Characterization of consistency on `tPigeonHard N t` between two full-group partial assignments:
they agree on all common coordinates, and every hole used by both has the exact same fiber. -/
theorem tPigeon_consistentOn_iff {N t : ℕ}
    {κ τ : (tPigeonInst N t).PA}
    (hκ : IsTPigeonFullGroup N t κ) (hτ : IsTPigeonFullGroup N t τ) :
    PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ↔
      (∀ i a b, κ i = some a → τ i = some b → a = b) ∧
      (∀ h ∈ tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ, tPigeonFiber κ h = tPigeonFiber τ h) := by
  rw [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨x, hxHard, hxk, hxt⟩
    refine ⟨fun i a b h1 h2 ↦ (PartialAssignment.extends_iff.mp hxk i a h1).symm.trans
      (PartialAssignment.extends_iff.mp hxt i b h2), fun h hh ↦ ?_⟩
    obtain ⟨hhκ, hhτ⟩ := Finset.mem_inter.mp hh
    have hsubκ : tPigeonFiber κ h ⊆ tPigeonFiberInput x h := fun i hi ↦
      mem_tPigeonFiberInput_iff.mpr
        (PartialAssignment.extends_iff.mp hxk i (some h) (mem_tPigeonFiber_iff.mp hi))
    have hsubτ : tPigeonFiber τ h ⊆ tPigeonFiberInput x h := fun i hi ↦
      mem_tPigeonFiberInput_iff.mpr
        (PartialAssignment.extends_iff.mp hxt i (some h) (mem_tPigeonFiber_iff.mp hi))
    have heqκ : tPigeonFiber κ h = tPigeonFiberInput x h :=
      Finset.eq_of_subset_of_card_le hsubκ
        (by rw [hxHard.2 h, tPigeonFullGroup_fiber_card hκ hhκ])
    have heqτ : tPigeonFiber τ h = tPigeonFiberInput x h :=
      Finset.eq_of_subset_of_card_le hsubτ
        (by rw [hxHard.2 h, tPigeonFullGroup_fiber_card hτ hhτ])
    exact heqκ.trans heqτ.symm
  · rintro ⟨hagree, hfib⟩
    let ρ := PartialAssignment.union κ τ
    have hρ : IsTPigeonValid N t ρ := by
      refine ⟨fun i hnone ↦ ?_, fun h ↦ ?_⟩
      · simp only [ρ, PartialAssignment.union_apply] at hnone
        cases hκi : κ i with
        | none => simp only [hκi, Option.none_or] at hnone; exact hτ.1 i hnone
        | some a => simp only [hκi, Option.some_or] at hnone; exact hκ.1 i (hnone ▸ hκi)
      · by_cases hhκ : h ∈ tPigeonUsedHoles κ
        · have hsub : tPigeonFiber ρ h ⊆ tPigeonFiber κ h := by
            intro i hi
            rw [mem_tPigeonFiber_iff] at hi ⊢
            simp only [ρ, PartialAssignment.union_apply] at hi
            cases hκi : κ i with
            | none =>
              simp only [hκi, Option.none_or] at hi
              have hhτ : h ∈ tPigeonUsedHoles τ := mem_tPigeonUsedHoles_iff.mpr ⟨i, hi⟩
              have hf := hfib h (Finset.mem_inter.mpr ⟨hhκ, hhτ⟩)
              have hiκ : κ i = some (some h) :=
                mem_tPigeonFiber_iff.mp (hf ▸ mem_tPigeonFiber_iff.mpr hi)
              rw [hκi] at hiκ
              cases hiκ
            | some a =>
              simp only [hκi, Option.some_or] at hi
              exact hi
          exact (Finset.card_le_card hsub).trans (hκ.isValid.2 h)
        · have hsub : tPigeonFiber ρ h ⊆ tPigeonFiber τ h := by
            intro i hi
            rw [mem_tPigeonFiber_iff] at hi ⊢
            simp only [ρ, PartialAssignment.union_apply] at hi
            cases hκi : κ i with
            | none => simpa [hκi] using hi
            | some a =>
              simp only [hκi, Option.some_or] at hi
              exact False.elim (hhκ (mem_tPigeonUsedHoles_iff.mpr ⟨i, hi ▸ hκi⟩))
          exact (Finset.card_le_card hsub).trans (hτ.isValid.2 h)
    obtain ⟨x, hxHard, hxρ⟩ := tPigeon_exists_hard_extends hρ
    refine ⟨x, hxHard, PartialAssignment.extends_of_extendsPA hxρ
      (PartialAssignment.extendsPA_union_left κ τ), ?_⟩
    rw [PartialAssignment.extends_iff]
    intro i a hτi
    cases hκi : κ i with
    | none =>
      exact PartialAssignment.extends_iff.mp hxρ i a
        (by simp [ρ, PartialAssignment.union_apply, hκi, hτi])
    | some b =>
      have hba : b = a := hagree i b a hκi hτi
      exact PartialAssignment.extends_iff.mp hxρ i a
        (by simp [ρ, PartialAssignment.union_apply, hκi, hba])

/-- Helper: given two full-group partial assignments `ρ₁, ρ₂` and an equivalence
`eH : tPigeonUsedHoles ρ₁ ≃ tPigeonUsedHoles ρ₂`, construct `(σ, π)` mapping `ρ₁` to `ρ₂` such
that `π` extends `eH` and `σ` maps each fiber `tPigeonFiber ρ₁ h` onto `tPigeonFiber ρ₂ (eH h)`. -/
theorem exists_perm_map_tPigeon_of_holeEquiv {N t : ℕ}
    {ρ₁ ρ₂ : (tPigeonInst N t).PA}
    (h₁ : IsTPigeonFullGroup N t ρ₁) (h₂ : IsTPigeonFullGroup N t ρ₂)
    (eH : tPigeonUsedHoles ρ₁ ≃ tPigeonUsedHoles ρ₂) :
    ∃ (σ : Equiv.Perm (Fin ((t - 1) * N + 1))) (π : Equiv.Perm (Fin N)),
      (∀ h (hh : h ∈ tPigeonUsedHoles ρ₁), π h = (eH ⟨h, hh⟩).val) ∧
      tPigeonActPA σ π ρ₁ = ρ₂ := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_extending_equiv eH
  -- Build a bijection `eS : ρ₁.support ≃ ρ₂.support` fiberwise over `eH`.
  have hfib_card : ∀ h : tPigeonUsedHoles ρ₁,
      Fintype.card (tPigeonFiber ρ₁ h.val) = Fintype.card (tPigeonFiber ρ₂ (eH h).val) := fun h ↦ by
    rw [Fintype.card_coe, Fintype.card_coe,
      tPigeonFullGroup_fiber_card h₁ h.property, tPigeonFullGroup_fiber_card h₂ (eH h).property]
  let eF (h : tPigeonUsedHoles ρ₁) :
      tPigeonFiber ρ₁ h.val ≃ tPigeonFiber ρ₂ (eH h).val :=
    Fintype.equivOfCardEq (hfib_card h)
  -- Equivalence `ρ.support ≃ Σ h : tPigeonUsedHoles ρ, tPigeonFiber ρ h.val`.
  let splitSupp (ρ : (tPigeonInst N t).PA) (hρ : IsTPigeonFullGroup N t ρ) :
      ρ.support ≃ Σ h : tPigeonUsedHoles ρ, tPigeonFiber ρ h.val :=
    { toFun := fun i ↦
        have hex : ∃ h : Fin N, ρ i.val = some (some h) := by
          cases hρi : ρ i.val with
          | none =>
            have := PartialAssignment.mem_support_iff.mp i.property
            rw [hρi] at this; simp at this
          | some a =>
            cases a with
            | none => exact False.elim (hρ.1 i.val hρi)
            | some h => exact ⟨h, rfl⟩
        ⟨⟨hex.choose, mem_tPigeonUsedHoles_iff.mpr ⟨i.val, hex.choose_spec⟩⟩,
          ⟨i.val, mem_tPigeonFiber_iff.mpr hex.choose_spec⟩⟩
      invFun := fun p ↦
        ⟨p.2.val, PartialAssignment.mem_support_iff.mpr
          (by rw [mem_tPigeonFiber_iff.mp p.2.property]; simp)⟩
      left_inv := fun i ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨h, hh⟩, ⟨i, hi⟩⟩ ↦ by
        have hρi : ρ i = some (some h) := mem_tPigeonFiber_iff.mp hi
        have hch : ∀ (hex : ∃ h' : Fin N, ρ i = some (some h')), hex.choose = h := fun hex ↦
          Option.some.inj (Option.some.inj (hex.choose_spec.symm.trans hρi))
        refine Sigma.ext (Subtype.ext (hch _)) ?_
        have hheq : ∀ (h' : tPigeonUsedHoles ρ) (hi' : i ∈ tPigeonFiber ρ h'.val),
            h' = ⟨h, hh⟩ →
              HEq (⟨i, hi'⟩ : tPigeonFiber ρ h'.val) (⟨i, hi⟩ : tPigeonFiber ρ h) := by
          rintro _ _ rfl
          rfl
        exact hheq _ _ (Subtype.ext (hch _)) }
  let eSigma :
      (Σ h : tPigeonUsedHoles ρ₁, tPigeonFiber ρ₁ h.val) ≃
      (Σ h : tPigeonUsedHoles ρ₂, tPigeonFiber ρ₂ h.val) :=
    Equiv.sigmaCongr eH eF
  let eS : ρ₁.support ≃ ρ₂.support :=
    ((splitSupp ρ₁ h₁).trans eSigma).trans (splitSupp ρ₂ h₂).symm
  obtain ⟨σ, hσ⟩ := exists_perm_extending_equiv eS
  refine ⟨σ, π, hπ, ?_⟩
  funext j
  by_cases hj : j ∈ ρ₂.support
  · let i : ρ₁.support := eS.symm ⟨j, hj⟩
    have hσi : σ i.val = j := by rw [hσ i.val i.property]; simp [i]
    have hsymm : σ.symm j = i.val := by rw [← hσi, Equiv.symm_apply_apply]
    let p₁ := splitSupp ρ₁ h₁ i
    have hρ₁i : ρ₁ i.val = some (some p₁.1.val) := mem_tPigeonFiber_iff.mp p₁.2.property
    have hEq_p2 : splitSupp ρ₂ h₂ ⟨j, hj⟩ = eSigma p₁ := by
      have hi_eq : eS i = ⟨j, hj⟩ := eS.apply_symm_apply ⟨j, hj⟩
      simpa [eS, p₁, Equiv.trans_apply] using congrArg (splitSupp ρ₂ h₂) hi_eq.symm
    have hρ₂j : ρ₂ j = some (some (eH p₁.1).val) := by
      have h1 := mem_tPigeonFiber_iff.mp (splitSupp ρ₂ h₂ ⟨j, hj⟩).2.property
      have hfst : (splitSupp ρ₂ h₂ ⟨j, hj⟩).1 = eH p₁.1 := by
        rw [hEq_p2]; rfl
      have hsnd : (splitSupp ρ₂ h₂ ⟨j, hj⟩).2.val = j := rfl
      rw [hsnd, hfst] at h1
      exact h1
    simp only [tPigeonActPA, Equiv.coe_fn_mk, hsymm, hρ₁i, Option.map_some]
    rw [hπ p₁.1.val p₁.1.property, hρ₂j]
  · have hnot : σ.symm j ∉ ρ₁.support := fun hmem ↦ by
      have hσin : σ (σ.symm j) ∈ ρ₂.support := by
        rw [hσ (σ.symm j) hmem]; exact (eS ⟨σ.symm j, hmem⟩).property
      rw [Equiv.apply_symm_apply] at hσin
      exact hj hσin
    have h1n : ρ₁ (σ.symm j) = none :=
      Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
    have h2n : ρ₂ j = none :=
      Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
    simp [tPigeonActPA, h1n, h2n]

/-- Stabilizer transitivity on strata for `tPigeonInst N t`: given `τ ∈ tPigeonP N t r` and two
`κ₁, κ₂ ∈ tPigeonP N t k` consistent with `τ` on `tPigeonHard N t` sharing the same number `l` of
common holes with `τ`, there exist `(σ, π)` fixing `τ` and sending `κ₁` to `κ₂`. -/
theorem exists_stab_perm_tPigeon {N t r k l : ℕ}
    {τ κ₁ κ₂ : (tPigeonInst N t).PA}
    (hτ : τ ∈ tPigeonP N t r) (hκ₁ : κ₁ ∈ tPigeonP N t k) (hκ₂ : κ₂ ∈ tPigeonP N t k)
    (hc₁ : PartialAssignment.ConsistentOn (tPigeonHard N t) κ₁ τ)
    (hc₂ : PartialAssignment.ConsistentOn (tPigeonHard N t) κ₂ τ)
    (hl₁ : (tPigeonUsedHoles κ₁ ∩ tPigeonUsedHoles τ).card = l)
    (hl₂ : (tPigeonUsedHoles κ₂ ∩ tPigeonUsedHoles τ).card = l) :
    ∃ (σ : Equiv.Perm (Fin ((t - 1) * N + 1))) (π : Equiv.Perm (Fin N)),
      tPigeonActPA σ π τ = τ ∧ tPigeonActPA σ π κ₁ = κ₂ := by
  classical
  have hτp := (mem_tPigeonP_iff.mp hτ).1
  have hκ₁p := (mem_tPigeonP_iff.mp hκ₁).1
  have hκ₂p := (mem_tPigeonP_iff.mp hκ₂).1
  have hκ₁c := (mem_tPigeonP_iff.mp hκ₁).2
  have hκ₂c := (mem_tPigeonP_iff.mp hκ₂).2
  have hcons₁ := (tPigeon_consistentOn_iff hκ₁p hτp).mp hc₁
  have hcons₂ := (tPigeon_consistentOn_iff hκ₂p hτp).mp hc₂
  let ρ₁ := PartialAssignment.union τ κ₁
  let ρ₂ := PartialAssignment.union τ κ₂
  have hρ_full : ∀ (κ : (tPigeonInst N t).PA) (hκp : IsTPigeonFullGroup N t κ),
      (∀ i a b, κ i = some a → τ i = some b → a = b) →
      (∀ h ∈ tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ, tPigeonFiber κ h = tPigeonFiber τ h) →
      IsTPigeonFullGroup N t (PartialAssignment.union τ κ) ∧
        tPigeonUsedHoles (PartialAssignment.union τ κ) =
          tPigeonUsedHoles τ ∪ tPigeonUsedHoles κ := by
    intro κ hκp hagree hfib
    have hnone : ∀ i, PartialAssignment.union τ κ i ≠ some none := fun i hnone ↦ by
      simp only [PartialAssignment.union_apply] at hnone
      cases hτi : τ i with
      | none => simp only [hτi, Option.none_or] at hnone; exact hκp.1 i hnone
      | some a => simp only [hτi, Option.some_or] at hnone; exact hτp.1 i (hnone ▸ hτi)
    have hfib_eq : ∀ h : Fin N,
        tPigeonFiber (PartialAssignment.union τ κ) h =
          if h ∈ tPigeonUsedHoles τ then tPigeonFiber τ h else tPigeonFiber κ h := fun h ↦ by
      ext i
      by_cases hhτ : h ∈ tPigeonUsedHoles τ
      · simp only [hhτ, ↓reduceIte, mem_tPigeonFiber_iff, PartialAssignment.union_apply]
        cases hτi : τ i with
        | none =>
          simp only [Option.none_or, reduceCtorEq, iff_false]
          intro hκi
          have hhκ : h ∈ tPigeonUsedHoles κ := mem_tPigeonUsedHoles_iff.mpr ⟨i, hκi⟩
          have heq := hfib h (Finset.mem_inter.mpr ⟨hhκ, hhτ⟩)
          have hiτ : τ i = some (some h) :=
            mem_tPigeonFiber_iff.mp (heq ▸ mem_tPigeonFiber_iff.mpr hκi)
          rw [hτi] at hiτ; cases hiτ
        | some a => simp
      · simp only [hhτ, ↓reduceIte, mem_tPigeonFiber_iff, PartialAssignment.union_apply]
        cases hτi : τ i with
        | none => simp
        | some a =>
          simp only [Option.some_or]
          constructor
          · intro h1; exact False.elim (hhτ (mem_tPigeonUsedHoles_iff.mpr ⟨i, h1 ▸ hτi⟩))
          · intro h1
            have := hagree i (some h) a h1 hτi
            exact False.elim (hhτ (mem_tPigeonUsedHoles_iff.mpr ⟨i, this ▸ hτi⟩))
    refine ⟨⟨hnone, fun h ↦ ?_⟩, ?_⟩
    · rw [hfib_eq h]; split_ifs
      · exact hτp.2 h
      · exact hκp.2 h
    · ext h
      rw [← tPigeonFiber_nonempty_iff, hfib_eq h, Finset.mem_union]
      by_cases hhτ : h ∈ tPigeonUsedHoles τ
      · simp [hhτ, tPigeonFiber_nonempty_iff.mpr hhτ]
      · simp [hhτ, tPigeonFiber_nonempty_iff]
  obtain ⟨hρ₁_full, hρ₁_holes⟩ := hρ_full κ₁ hκ₁p hcons₁.1 hcons₁.2
  obtain ⟨hρ₂_full, hρ₂_holes⟩ := hρ_full κ₂ hκ₂p hcons₂.1 hcons₂.2
  -- Build a hole bijection `eH : used(ρ₁) ≃ used(ρ₂)` preserving `used(τ)` and mapping
  -- `used(κ₁)` onto `used(κ₂)`.
  let C₁ := tPigeonUsedHoles κ₁ ∩ tPigeonUsedHoles τ
  let C₂ := tPigeonUsedHoles κ₂ ∩ tPigeonUsedHoles τ
  let A₁ := tPigeonUsedHoles τ \ C₁
  let A₂ := tPigeonUsedHoles τ \ C₂
  let B₁ := tPigeonUsedHoles κ₁ \ C₁
  let B₂ := tPigeonUsedHoles κ₂ \ C₂
  have hC : C₁.card = C₂.card := hl₁.trans hl₂.symm
  have hA : A₁.card = A₂.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hC]
  have hB : B₁.card = B₂.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset Finset.inter_subset_left, hκ₁c, hκ₂c, hC]
  let eC : C₁ ≃ C₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC])
  let eA : A₁ ≃ A₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA])
  let eB : B₁ ≃ B₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hB])
  let U₁ := tPigeonUsedHoles τ ∪ tPigeonUsedHoles κ₁
  let U₂ := tPigeonUsedHoles τ ∪ tPigeonUsedHoles κ₂
  let eU_to : U₁ → U₂ := fun x ↦
    if h1 : x.val ∈ C₁ then ⟨(eC ⟨x.val, h1⟩).val,
      Finset.mem_union_left _ (Finset.mem_inter.mp (eC ⟨x.val, h1⟩).property).2⟩
    else if h2 : x.val ∈ tPigeonUsedHoles τ then
      ⟨(eA ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val,
        Finset.mem_union_left _ (Finset.mem_sdiff.mp (eA ⟨x.val, _⟩).property).1⟩
    else ⟨(eB ⟨x.val,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩).val,
      Finset.mem_union_right _ (Finset.mem_sdiff.mp (eB ⟨x.val, _⟩).property).1⟩
  let eU_inv : U₂ → U₁ := fun y ↦
    if h1 : y.val ∈ C₂ then ⟨(eC.symm ⟨y.val, h1⟩).val,
      Finset.mem_union_left _ (Finset.mem_inter.mp (eC.symm ⟨y.val, h1⟩).property).2⟩
    else if h2 : y.val ∈ tPigeonUsedHoles τ then
      ⟨(eA.symm ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val,
        Finset.mem_union_left _ (Finset.mem_sdiff.mp (eA.symm ⟨y.val, _⟩).property).1⟩
    else ⟨(eB.symm ⟨y.val,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩).val,
      Finset.mem_union_right _ (Finset.mem_sdiff.mp (eB.symm ⟨y.val, _⟩).property).1⟩
  let eU : U₁ ≃ U₂ :=
    { toFun := eU_to
      invFun := eU_inv
      left_inv := fun x ↦ by
        apply Subtype.ext
        by_cases h1 : x.val ∈ C₁
        · have hmem : (eC ⟨x.val, h1⟩).val ∈ C₂ := (eC ⟨x.val, h1⟩).property
          simp [eU_to, eU_inv, h1, hmem]
        · by_cases h2 : x.val ∈ tPigeonUsedHoles τ
          · set a := eA ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
            have hnotC : a.val ∉ C₂ := (Finset.mem_sdiff.mp a.property).2
            have hmemT : a.val ∈ tPigeonUsedHoles τ := (Finset.mem_sdiff.mp a.property).1
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eA.symm_apply_apply ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
          · set b := eB ⟨x.val,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩
            have hnotC : b.val ∉ C₂ := (Finset.mem_sdiff.mp b.property).2
            have hnotT : b.val ∉ tPigeonUsedHoles τ := fun ht' ↦
              hnotC (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp b.property).1, ht'⟩)
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eB.symm_apply_apply ⟨x.val, Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩)
      right_inv := fun y ↦ by
        apply Subtype.ext
        by_cases h1 : y.val ∈ C₂
        · have hmem : (eC.symm ⟨y.val, h1⟩).val ∈ C₁ := (eC.symm ⟨y.val, h1⟩).property
          simp [eU_to, eU_inv, h1, hmem]
        · by_cases h2 : y.val ∈ tPigeonUsedHoles τ
          · set a := eA.symm ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
            have hnotC : a.val ∉ C₁ := (Finset.mem_sdiff.mp a.property).2
            have hmemT : a.val ∈ tPigeonUsedHoles τ := (Finset.mem_sdiff.mp a.property).1
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eA.apply_symm_apply ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
          · set b := eB.symm ⟨y.val,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩
            have hnotC : b.val ∉ C₁ := (Finset.mem_sdiff.mp b.property).2
            have hnotT : b.val ∉ tPigeonUsedHoles τ := fun ht' ↦
              hnotC (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp b.property).1, ht'⟩)
            simp only [eU_to, eU_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eB.apply_symm_apply ⟨y.val, Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩) }
  let eH : tPigeonUsedHoles ρ₁ ≃ tPigeonUsedHoles ρ₂ :=
    ((Equiv.subtypeEquivRight fun h ↦ by rw [hρ₁_holes]).trans eU).trans
      (Equiv.subtypeEquivRight fun h ↦ by rw [hρ₂_holes]).symm
  obtain ⟨σ, π, hπ, hact_ρ⟩ := exists_perm_map_tPigeon_of_holeEquiv hρ₁_full hρ₂_full eH
  -- Check `π` maps `used(τ) ↔ used(τ)` and `used(κ₁) ↔ used(κ₂)`.
  have hπ_τ : ∀ h : Fin N, π.symm h ∈ tPigeonUsedHoles τ ↔ h ∈ tPigeonUsedHoles τ := by
    intro h
    constructor
    · intro hm
      have h1 : π.symm h ∈ tPigeonUsedHoles ρ₁ := by
        rw [hρ₁_holes]; exact Finset.mem_union_left _ hm
      have hEq : h = (eU ⟨π.symm h, Finset.mem_union_left _ hm⟩).val :=
        (Equiv.apply_symm_apply π h).symm.trans (hπ (π.symm h) h1)
      rw [hEq]
      dsimp only [eU, eU_to, Equiv.coe_fn_mk]
      split_ifs with hc
      · exact (Finset.mem_inter.mp (eC ⟨π.symm h, hc⟩).property).2
      · exact (Finset.mem_sdiff.mp (eA ⟨π.symm h, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
    · intro hm
      have h2 : h ∈ U₂ := Finset.mem_union_left _ hm
      let x := eU.symm ⟨h, h2⟩
      have hx1 : x.val ∈ tPigeonUsedHoles ρ₁ := by rw [hρ₁_holes]; exact x.property
      have hπx : π x.val = h := by
        rw [hπ x.val hx1]
        have := eU.apply_symm_apply ⟨h, h2⟩
        exact congrArg Subtype.val this
      have hsymm : π.symm h = x.val := by rw [← hπx, Equiv.symm_apply_apply]
      rw [hsymm]
      dsimp only [x, eU, eU_inv, Equiv.coe_fn_symm_mk]
      split_ifs with hc
      · exact (Finset.mem_inter.mp (eC.symm ⟨h, hc⟩).property).2
      · exact (Finset.mem_sdiff.mp (eA.symm ⟨h, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
  have hπ_κ : ∀ h : Fin N, π.symm h ∈ tPigeonUsedHoles κ₁ ↔ h ∈ tPigeonUsedHoles κ₂ := by
    intro h
    constructor
    · intro hm
      have h1 : π.symm h ∈ tPigeonUsedHoles ρ₁ := by
        rw [hρ₁_holes]; exact Finset.mem_union_right _ hm
      have hEq : h = (eU ⟨π.symm h, Finset.mem_union_right _ hm⟩).val :=
        (Equiv.apply_symm_apply π h).symm.trans (hπ (π.symm h) h1)
      rw [hEq]
      dsimp only [eU, eU_to, Equiv.coe_fn_mk]
      split_ifs with hc ht'
      · exact (Finset.mem_inter.mp (eC ⟨π.symm h, hc⟩).property).1
      · exact False.elim (hc (Finset.mem_inter.mpr ⟨hm, ht'⟩))
      · exact (Finset.mem_sdiff.mp (eB ⟨π.symm h, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
    · intro hm
      have h2 : h ∈ U₂ := Finset.mem_union_right _ hm
      let x := eU.symm ⟨h, h2⟩
      have hx1 : x.val ∈ tPigeonUsedHoles ρ₁ := by rw [hρ₁_holes]; exact x.property
      have hπx : π x.val = h := by
        rw [hπ x.val hx1]
        exact congrArg Subtype.val (eU.apply_symm_apply ⟨h, h2⟩)
      have hsymm : π.symm h = x.val := by rw [← hπx, Equiv.symm_apply_apply]
      rw [hsymm]
      dsimp only [x, eU, eU_inv, Equiv.coe_fn_symm_mk]
      split_ifs with hc ht'
      · exact (Finset.mem_inter.mp (eC.symm ⟨h, hc⟩).property).1
      · exact False.elim (hc (Finset.mem_inter.mpr ⟨hm, ht'⟩))
      · exact (Finset.mem_sdiff.mp (eB.symm ⟨h, Finset.mem_sdiff.mpr ⟨hm, hc⟩⟩).property).1
  -- Recover `tPigeonActPA σ π τ = τ` and `tPigeonActPA σ π κ₁ = κ₂` via fibers from `hact_ρ`!
  have hfib_union : ∀ (κ : (tPigeonInst N t).PA) (hκp : IsTPigeonFullGroup N t κ)
      (hcons : (∀ i a b, κ i = some a → τ i = some b → a = b) ∧
        ∀ h ∈ tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ, tPigeonFiber κ h = tPigeonFiber τ h),
      (∀ h ∈ tPigeonUsedHoles τ,
        tPigeonFiber (PartialAssignment.union τ κ) h = tPigeonFiber τ h) ∧
      (∀ h ∈ tPigeonUsedHoles κ,
        tPigeonFiber (PartialAssignment.union τ κ) h = tPigeonFiber κ h) := by
    intro κ hκp hcons
    constructor
    · intro h hhτ
      ext i
      simp only [mem_tPigeonFiber_iff, PartialAssignment.union_apply]
      cases hτi : τ i with
      | none =>
        simp only [Option.none_or, reduceCtorEq, iff_false]
        intro hκi
        have hhκ := mem_tPigeonUsedHoles_iff.mpr ⟨i, hκi⟩
        have hf := hcons.2 h (Finset.mem_inter.mpr ⟨hhκ, hhτ⟩)
        have := mem_tPigeonFiber_iff.mp (hf ▸ mem_tPigeonFiber_iff.mpr hκi)
        rw [hτi] at this; cases this
      | some a => simp
    · intro h hhκ
      ext i
      simp only [mem_tPigeonFiber_iff, PartialAssignment.union_apply]
      cases hτi : τ i with
      | none => simp
      | some a =>
        simp only [Option.some_or]
        constructor
        · intro h1
          have hhτ := mem_tPigeonUsedHoles_iff.mpr ⟨i, h1 ▸ hτi⟩
          have hf := hcons.2 h (Finset.mem_inter.mpr ⟨hhκ, hhτ⟩)
          exact mem_tPigeonFiber_iff.mp (hf.symm ▸ mem_tPigeonFiber_iff.mpr (h1 ▸ hτi))
        · intro h1
          exact congrArg some (hcons.1 i (some h) a h1 hτi).symm
  have hfu₁ := hfib_union κ₁ hκ₁p hcons₁
  have hfu₂ := hfib_union κ₂ hκ₂p hcons₂
  have hpa_eq_of_fibers : ∀ (μ₁ μ₂ : (tPigeonInst N t).PA),
      (∀ i, μ₁ i ≠ some none) → (∀ i, μ₂ i ≠ some none) →
      (∀ h, tPigeonFiber μ₁ h = tPigeonFiber μ₂ h) → μ₁ = μ₂ := by
    intro μ₁ μ₂ hn₁ hn₂ hf
    funext i
    cases h1 : μ₁ i with
    | none =>
      cases h2 : μ₂ i with
      | none => rfl
      | some a =>
        cases a with
        | none => exact False.elim (hn₂ i h2)
        | some h =>
          have := mem_tPigeonFiber_iff.mp ((hf h).symm ▸ mem_tPigeonFiber_iff.mpr h2)
          rw [h1] at this; cases this
    | some a =>
      cases a with
      | none => exact False.elim (hn₁ i h1)
      | some h =>
        exact (mem_tPigeonFiber_iff.mp (hf h ▸ mem_tPigeonFiber_iff.mpr h1)).symm
  refine ⟨σ, π, ?_, ?_⟩
  · refine hpa_eq_of_fibers _ _ ((tPigeonActPA_fullGroup_iff σ π τ).mpr hτp).1 hτp.1 fun h ↦ ?_
    rw [tPigeonActPA_fiber]
    by_cases hh : h ∈ tPigeonUsedHoles τ
    · have hh' : π.symm h ∈ tPigeonUsedHoles τ := (hπ_τ h).mpr hh
      rw [← hfu₁.1 (π.symm h) hh', ← tPigeonActPA_fiber σ π ρ₁ h, hact_ρ, hfu₂.1 h hh]
    · have hh' : π.symm h ∉ tPigeonUsedHoles τ := fun hm ↦ hh ((hπ_τ h).mp hm)
      have he1 : tPigeonFiber τ (π.symm h) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hh' (tPigeonFiber_nonempty_iff.mp hne)
      have he2 : tPigeonFiber τ h = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hh (tPigeonFiber_nonempty_iff.mp hne)
      rw [he1, he2, Finset.map_empty]
  · refine hpa_eq_of_fibers _ _ ((tPigeonActPA_fullGroup_iff σ π κ₁).mpr hκ₁p).1 hκ₂p.1 fun h ↦ ?_
    rw [tPigeonActPA_fiber]
    by_cases hh : h ∈ tPigeonUsedHoles κ₂
    · have hh' : π.symm h ∈ tPigeonUsedHoles κ₁ := (hπ_κ h).mpr hh
      rw [← hfu₁.2 (π.symm h) hh', ← tPigeonActPA_fiber σ π ρ₁ h, hact_ρ, hfu₂.2 h hh]
    · have hh' : π.symm h ∉ tPigeonUsedHoles κ₁ := fun hm ↦ hh ((hπ_κ h).mp hm)
      have he1 : tPigeonFiber κ₁ (π.symm h) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hh' (tPigeonFiber_nonempty_iff.mp hne)
      have he2 : tPigeonFiber κ₂ h = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hh (tPigeonFiber_nonempty_iff.mp hne)
      rw [he1, he2, Finset.map_empty]

/-- Condition (2c) for `tPigeonInst N t` whenever `2 ≤ t` and `k ≤ N`. -/
theorem tPigeon_uniformExtension {N t k : ℕ} (ht : 2 ≤ t) (hk : k ≤ N) :
    UniformExtension (tPigeonHard N t) (tPigeonP N t k) := by
  classical
  -- Construct a witness `κ₀ ∈ tPigeonP N t k` by taking the first `k * (t - 1)` pigeons.
  let κ₀ : (tPigeonInst N t).PA := fun i ↦
    if hi : i.val < k * (t - 1) then
      some (some ⟨i.val / (t - 1), by
        have hlt : i.val / (t - 1) < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
        omega⟩)
    else none
  have hκ₀_fiber : ∀ h : Fin N,
      (tPigeonFiber κ₀ h).card = if h.val < k then t - 1 else 0 := fun h ↦ by
    by_cases hh : h.val < k
    · simp only [hh, ↓reduceIte]
      have hEq : tPigeonFiber κ₀ h =
          (Finset.range (t - 1)).attach.image fun r ↦
            ⟨h.val * (t - 1) + r.val, by
              have hr := Finset.mem_range.mp r.property
              have : (h.val + 1) * (t - 1) ≤ N * (t - 1) := Nat.mul_le_mul_right _ (by omega)
              nlinarith⟩ := by
        ext i
        simp only [mem_tPigeonFiber_iff, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Finset.mem_range, κ₀]
        constructor
        · intro hi
          by_cases hlt : i.val < k * (t - 1)
          · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi
            have hdiv : i.val / (t - 1) = h.val := congrArg Fin.val hi
            refine ⟨i.val % (t - 1), Nat.mod_lt _ (by omega), Fin.ext ?_⟩
            have hmod := Nat.div_add_mod i.val (t - 1)
            rw [hdiv, mul_comm] at hmod
            exact hmod
          · simp [hlt] at hi
        · rintro ⟨r, hr, rfl⟩
          have hlt : h.val * (t - 1) + r < k * (t - 1) := by
            have : (h.val + 1) * (t - 1) ≤ k * (t - 1) := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          simp only [hlt, ↓reduceDIte, Option.some.injEq]
          apply Fin.ext
          dsimp only
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hEq'
        have := congrArg Fin.val hEq'
        dsimp only at this
        exact Subtype.ext (by omega)
    · simp only [hh, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [mem_tPigeonFiber_iff] at hi
      simp only [κ₀] at hi
      by_cases hlt : i.val < k * (t - 1)
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi
        have hdiv : i.val / (t - 1) = h.val := congrArg Fin.val hi
        have hlt2 : i.val / (t - 1) < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
      · simp [hlt] at hi
  have hκ₀_full : IsTPigeonFullGroup N t κ₀ := by
    refine ⟨fun i hnone ↦ ?_, fun h ↦ ?_⟩
    · by_cases hlt : i.val < k * (t - 1) <;> simp [κ₀, hlt] at hnone
    · rw [hκ₀_fiber h]; split_ifs <;> simp
  have hκ₀_used : (tPigeonUsedHoles κ₀).card = k := by
    have hEq : tPigeonUsedHoles κ₀ = Finset.univ.filter fun h : Fin N ↦ h.val < k := by
      ext h
      rw [← tPigeonFiber_nonempty_iff, ← Finset.card_pos, hκ₀_fiber h]
      by_cases hh : h.val < k
      · simp [hh]; omega
      · simp [hh]
    rw [hEq]
    refine (Finset.card_bij (fun (h : Fin N) _ ↦ h.val) (fun h hh ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)).trans (Finset.card_range k)
    · simpa using hh
    · have hm' := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hm'], rfl⟩
  have hκ₀_mem : κ₀ ∈ tPigeonP N t k := mem_tPigeonP_iff.mpr ⟨hκ₀_full, hκ₀_used⟩
  obtain ⟨x₀, hx₀, hext₀⟩ := tPigeon_exists_hard_extends hκ₀_full.isValid
  refine uniformExtension_of_symm hκ₀_mem hx₀ hext₀ ?_ ?_
  · intro κ₁ hκ₁ κ₂ hκ₂
    have h1 := mem_tPigeonP_iff.mp hκ₁
    have h2 := mem_tPigeonP_iff.mp hκ₂
    let eH : tPigeonUsedHoles κ₁ ≃ tPigeonUsedHoles κ₂ :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h1.2, h2.2])
    obtain ⟨σ, π, _, hact⟩ := exists_perm_map_tPigeon_of_holeEquiv h1.1 h2.1 eH
    refine ⟨tPigeonActInput σ π, fun x ↦ tPigeonActInput_hard_iff σ π x, fun x ↦ ?_⟩
    rw [← hact]
    exact tPigeonAct_extends_iff σ π x κ₁
  · intro x₁ hx₁ x₂ hx₂
    -- Build `σ` mapping the unique `none` of `x₁` to that of `x₂`, and each `h`-fiber to `h`-fiber.
    obtain ⟨i₁, hi₁, huniq₁⟩ := hx₁.1
    obtain ⟨i₂, hi₂, huniq₂⟩ := hx₂.1
    have hfib_card : ∀ h : Fin N,
        Fintype.card (tPigeonFiberInput x₁ h) = Fintype.card (tPigeonFiberInput x₂ h) := fun h ↦ by
      rw [Fintype.card_coe, Fintype.card_coe, hx₁.2 h, hx₂.2 h]
    let eF (h : Fin N) : tPigeonFiberInput x₁ h ≃ tPigeonFiberInput x₂ h :=
      Fintype.equivOfCardEq (hfib_card h)
    let splitIn (x : (tPigeonInst N t).Input) (i₀ : Fin ((t - 1) * N + 1)) (hi₀ : x i₀ = none)
        (huniq : ∀ j, x j = none → j = i₀) :
        Fin ((t - 1) * N + 1) ≃ Option (Σ h : Fin N, tPigeonFiberInput x h) :=
      { toFun := fun i ↦
          if hnone : x i = none then none
          else
            let h := (x i).get (Option.isSome_iff_ne_none.mpr hnone)
            some ⟨h, ⟨i, mem_tPigeonFiberInput_iff.mpr (Option.some_get _).symm⟩⟩
        invFun := fun o ↦
          match o with
          | none => i₀
          | some ⟨_, i⟩ => i.val
        left_inv := fun i ↦ by
          dsimp only
          split_ifs with hnone
          · exact (huniq i hnone).symm
          · rfl
        right_inv := fun o ↦ by
          cases o with
          | none => simp [hi₀]
          | some p =>
            rcases p with ⟨h, ⟨i, hi⟩⟩
            have hxi : x i = some h := mem_tPigeonFiberInput_iff.mp hi
            have hne : x i ≠ none := by simp [hxi]
            dsimp only
            simp only [hne, ↓reduceDIte, Option.some.injEq]
            have hget : (x i).get (Option.isSome_iff_ne_none.mpr hne) = h :=
              Option.some.inj (by rw [Option.some_get, hxi])
            refine Sigma.ext hget ?_
            have hheq : ∀ (h' : Fin N) (hi' : i ∈ tPigeonFiberInput x h'),
                h' = h → HEq (⟨i, hi'⟩ : tPigeonFiberInput x h')
                  (⟨i, hi⟩ : tPigeonFiberInput x h) := by
              rintro _ _ rfl
              rfl
            exact hheq _ _ hget }
    let eOpt :
        Option (Σ h : Fin N, tPigeonFiberInput x₁ h) ≃
        Option (Σ h : Fin N, tPigeonFiberInput x₂ h) :=
      Equiv.optionCongr (Equiv.sigmaCongrRight eF)
    let σ : Equiv.Perm (Fin ((t - 1) * N + 1)) :=
      ((splitIn x₁ i₁ hi₁ huniq₁).trans eOpt).trans (splitIn x₂ i₂ hi₂ huniq₂).symm
    have hact : tPigeonActInput σ 1 x₁ = x₂ := by
      funext j
      simp only [tPigeonActInput, Equiv.coe_fn_mk, Equiv.Perm.coe_one, Option.map_id_fun, id_eq]
      cases hx₂j : x₂ j with
      | none =>
        have hj2 : j = i₂ := huniq₂ j hx₂j
        subst hj2
        have hsymm : σ.symm j = i₁ := by
          simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, splitIn, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, hx₂j, ↓reduceDIte, eOpt]
          rfl
        rw [hsymm, hi₁]
      | some h =>
        have hne : x₂ j ≠ none := by simp [hx₂j]
        have hget : (x₂ j).get (Option.isSome_iff_ne_none.mpr hne) = h :=
          Option.some.inj (by rw [Option.some_get, hx₂j])
        have hsplit2 : splitIn x₂ i₂ hi₂ huniq₂ j =
            some ⟨h, ⟨j, mem_tPigeonFiberInput_iff.mpr hx₂j⟩⟩ := by
          dsimp only [splitIn, Equiv.coe_fn_mk]
          simp only [hne, ↓reduceDIte, Option.some.injEq]
          refine Sigma.ext hget ?_
          have hheq : ∀ (h' : Fin N) (hi' : j ∈ tPigeonFiberInput x₂ h'),
              h' = h → HEq (⟨j, hi'⟩ : tPigeonFiberInput x₂ h')
                (⟨j, mem_tPigeonFiberInput_iff.mpr hx₂j⟩ : tPigeonFiberInput x₂ h) := by
            rintro _ _ rfl
            rfl
          exact hheq _ _ hget
        have hsymm : σ.symm j = ((eF h).symm ⟨j, mem_tPigeonFiberInput_iff.mpr hx₂j⟩).val := by
          dsimp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm]
          rw [hsplit2]
          rfl
        rw [hsymm]
        exact mem_tPigeonFiberInput_iff.mp
          ((eF h).symm ⟨j, mem_tPigeonFiberInput_iff.mpr hx₂j⟩).property
    refine ⟨tPigeonActPA σ 1, fun κ ↦ tPigeonActPA_mem_tPigeonP_iff σ 1 κ, fun κ ↦ ?_⟩
    rw [← hact]
    exact tPigeonAct_extends_iff σ 1 x₁ κ

end Papers.arxiv_2606_04697
