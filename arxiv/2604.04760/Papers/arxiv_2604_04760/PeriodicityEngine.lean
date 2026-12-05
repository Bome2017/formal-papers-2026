module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04760.BinomialPeriod
public import Papers.arxiv_2604_04760.CircuitSupport

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Group

/-!
# Unified Support-Periodicity Engine (Sections 3 & 4)

This module establishes the abstract support-periodicity induction engine used for both
`Sym_n`-symmetric circuits (Section 3) and `Aut(T_n^k)`-symmetric circuits (Section 4) of
`arXiv:2604.04760`:

- `gateStabKernel` & `gateStabOrbit`: the subgroup
  `K_g = {σ ∈ G | res σ ∈ Stab•(supp g), σ • g = g}` and its gate orbits.
- `abstract_evalGate_eq_of_hammingWeight_eq`: weight-dependence for gates with support `supp g`.
- `abstract_orbit_grouped_card` (repaired `claim:sizeOfGroupedSets` via canonical `Stab_{K_g}(h*)`
  pattern orbits on `S* → Bool`).
- `abstract_periodicity_induction`: depth-independent period `periodBound m s` on every gate.
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Part 1: Combinatorial Permutation Helpers -/

section PermHelpers

private theorem natModEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Given two pairs of disjoint subsets `(E₀, E₁)` and `(B₀, B₁)` outside `S` with
`|E₀| = |B₀|` and `|E₁| = |B₁|`, there exists a permutation `π ∈ pointwiseStab S` mapping `E₀`
onto `B₀` and `E₁` onto `B₁`. -/
private theorem exists_pointwiseStab_maps_pair {β : Type*} [Finite β] [DecidableEq β]
    {S E₀ E₁ B₀ B₁ : Finset β}
    (hE0S : Disjoint E₀ S) (hE1S : Disjoint E₁ S) (hE01 : Disjoint E₀ E₁)
    (hB0S : Disjoint B₀ S) (hB1S : Disjoint B₁ S) (hB01 : Disjoint B₀ B₁)
    (hc0 : E₀.card = B₀.card) (hc1 : E₁.card = B₁.card) :
    ∃ π : Equiv.Perm β, π ∈ pointwiseStab S ∧ E₀.image π = B₀ ∧ E₁.image π = B₁ := by
  classical
  have : Fintype β := Fintype.ofFinite β
  let R_E : Finset β := (S ∪ E₀ ∪ E₁)ᶜ
  let R_B : Finset β := (S ∪ B₀ ∪ B₁)ᶜ
  have hcard_SE : (S ∪ E₀ ∪ E₁).card = S.card + E₀.card + E₁.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hE0S.symm]
    rw [Finset.disjoint_union_left]
    exact ⟨hE1S.symm, hE01⟩
  have hcard_SB : (S ∪ B₀ ∪ B₁).card = S.card + B₀.card + B₁.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hB0S.symm]
    rw [Finset.disjoint_union_left]
    exact ⟨hB1S.symm, hB01⟩
  have hcR : R_E.card = R_B.card := by
    simp only [R_E, R_B, Finset.card_compl, hcard_SE, hcard_SB, hc0, hc1]
  let e0 : { x : β // x ∈ E₀ } ≃ { x : β // x ∈ B₀ } :=
    Fintype.equivOfCardEq (by simp [hc0])
  let e1 : { x : β // x ∈ E₁ } ≃ { x : β // x ∈ B₁ } :=
    Fintype.equivOfCardEq (by simp [hc1])
  let eR : { x : β // x ∈ R_E } ≃ { x : β // x ∈ R_B } :=
    Fintype.equivOfCardEq (by simp [hcR])
  let toF : β → β := fun x ↦
    if hxS : x ∈ S then x
    else if hx0 : x ∈ E₀ then (e0 ⟨x, hx0⟩).1
    else if hx1 : x ∈ E₁ then (e1 ⟨x, hx1⟩).1
    else (eR ⟨x, by simp [R_E, hxS, hx0, hx1]⟩).1
  let invF : β → β := fun y ↦
    if hyS : y ∈ S then y
    else if hy0 : y ∈ B₀ then (e0.symm ⟨y, hy0⟩).1
    else if hy1 : y ∈ B₁ then (e1.symm ⟨y, hy1⟩).1
    else (eR.symm ⟨y, by simp [R_B, hyS, hy0, hy1]⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    dsimp only [toF, invF]
    by_cases hxS : x ∈ S
    · simp [hxS]
    · by_cases hx0 : x ∈ E₀
      · have hnotS : (e0 ⟨x, hx0⟩).1 ∉ S := Finset.disjoint_left.mp hB0S (e0 ⟨x, hx0⟩).2
        simp [hxS, hx0, hnotS, (e0 ⟨x, hx0⟩).2]
      · by_cases hx1 : x ∈ E₁
        · have hnotS : (e1 ⟨x, hx1⟩).1 ∉ S := Finset.disjoint_left.mp hB1S (e1 ⟨x, hx1⟩).2
          have hnotB0 : (e1 ⟨x, hx1⟩).1 ∉ B₀ := Finset.disjoint_right.mp hB01 (e1 ⟨x, hx1⟩).2
          simp [hxS, hx0, hx1, hnotS, hnotB0, (e1 ⟨x, hx1⟩).2]
        · have hmem : (eR ⟨x, by simp [R_E, hxS, hx0, hx1]⟩).1 ∈ R_B := (eR _).2
          simp only [R_B, Finset.mem_compl, Finset.mem_union, not_or] at hmem
          simp [hxS, hx0, hx1, hmem.1.1, hmem.1.2, hmem.2]
  have hright : Function.RightInverse invF toF := by
    intro y
    dsimp only [toF, invF]
    by_cases hyS : y ∈ S
    · simp [hyS]
    · by_cases hy0 : y ∈ B₀
      · have hnotS : (e0.symm ⟨y, hy0⟩).1 ∉ S := Finset.disjoint_left.mp hE0S (e0.symm ⟨y, hy0⟩).2
        simp [hyS, hy0, hnotS, (e0.symm ⟨y, hy0⟩).2]
      · by_cases hy1 : y ∈ B₁
        · have hnotS : (e1.symm ⟨y, hy1⟩).1 ∉ S := Finset.disjoint_left.mp hE1S (e1.symm ⟨y, hy1⟩).2
          have hnotE0 : (e1.symm ⟨y, hy1⟩).1 ∉ E₀ :=
            Finset.disjoint_right.mp hE01 (e1.symm ⟨y, hy1⟩).2
          simp [hyS, hy0, hy1, hnotS, hnotE0, (e1.symm ⟨y, hy1⟩).2]
        · have hmem : (eR.symm ⟨y, by simp [R_B, hyS, hy0, hy1]⟩).1 ∈ R_E := (eR.symm _).2
          simp only [R_E, Finset.mem_compl, Finset.mem_union, not_or] at hmem
          simp [hyS, hy0, hy1, hmem.1.1, hmem.1.2, hmem.2]
  let π : Equiv.Perm β := ⟨toF, invF, hleft, hright⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [mem_pointwiseStab]
    intro x hx; simp [π, toF, hx]
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxS : x ∉ S := Finset.disjoint_left.mp hE0S hx
      simp [π, toF, hxS, hx]
    · intro hy
      refine ⟨(e0.symm ⟨y, hy⟩).1, (e0.symm ⟨y, hy⟩).2, ?_⟩
      have hxS : (e0.symm ⟨y, hy⟩).1 ∉ S := Finset.disjoint_left.mp hE0S (e0.symm ⟨y, hy⟩).2
      simp [π, toF, hxS, (e0.symm ⟨y, hy⟩).2]
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxS : x ∉ S := Finset.disjoint_left.mp hE1S hx
      have hx0 : x ∉ E₀ := Finset.disjoint_right.mp hE01 hx
      simp [π, toF, hxS, hx0, hx]
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
      have hxS : (e1.symm ⟨y, hy⟩).1 ∉ S := Finset.disjoint_left.mp hE1S (e1.symm ⟨y, hy⟩).2
      have hx0 : (e1.symm ⟨y, hy⟩).1 ∉ E₀ := Finset.disjoint_right.mp hE01 (e1.symm ⟨y, hy⟩).2
      simp [π, toF, hxS, hx0, (e1.symm ⟨y, hy⟩).2]

/-- If `w₁, w₂ : β → Bool` agree on `S` and have the same Hamming weight, then there exists
`π ∈ pointwiseStab S` such that `w₁ (π⁻¹ b) = w₂ b` for all `b : β`. -/
private theorem exists_pointwiseStab_assign_eq {β : Type*} [Fintype β]
    {S : Finset β} {w₁ w₂ : β → Bool}
    (hagree : ∀ b ∈ S, w₁ b = w₂ b) (hwt : hammingWeight w₁ = hammingWeight w₂) :
    ∃ π : Equiv.Perm β, π ∈ pointwiseStab S ∧ ∀ b : β, w₁ (π⁻¹ b) = w₂ b := by
  classical
  let E₁ : Finset β := (Finset.univ \ S).filter (fun b ↦ w₁ b = true)
  let E₀ : Finset β := (Finset.univ \ S).filter (fun b ↦ w₁ b = false)
  let B₁ : Finset β := (Finset.univ \ S).filter (fun b ↦ w₂ b = true)
  let B₀ : Finset β := (Finset.univ \ S).filter (fun b ↦ w₂ b = false)
  have hsplit : ∀ w : β → Bool,
      hammingWeight w = (S.filter (fun b ↦ w b = true)).card +
        ((Finset.univ \ S).filter (fun b ↦ w b = true)).card := by
    intro w
    rw [hammingWeight_eq_card_filter]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      tauto
    · rw [Finset.disjoint_left]
      intro b h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have hS_eq : (S.filter (fun b ↦ w₁ b = true)).card = (S.filter (fun b ↦ w₂ b = true)).card := by
    congr 1; ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb, hw⟩; exact ⟨hb, by rwa [← hagree b hb]⟩
    · rintro ⟨hb, hw⟩; exact ⟨hb, by rwa [hagree b hb]⟩
  have hc1 : E₁.card = B₁.card := by
    have h1 := hsplit w₁
    have h2 := hsplit w₂
    dsimp only [E₁, B₁]
    omega
  have hpart : ∀ w : β → Bool,
      ((Finset.univ \ S).filter (fun b ↦ w b = true)).card +
        ((Finset.univ \ S).filter (fun b ↦ w b = false)).card = (Finset.univ \ S).card := by
    intro w
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      cases w b <;> simp
    · rw [Finset.disjoint_left]
      intro b h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
  have hc0 : E₀.card = B₀.card := by
    have h1 := hpart w₁
    have h2 := hpart w₂
    dsimp only [E₀, B₀, E₁, B₁] at hc1 ⊢
    omega
  have hdisj : ∀ (w : β → Bool), Disjoint ((Finset.univ \ S).filter (fun b ↦ w b = false)) S ∧
      Disjoint ((Finset.univ \ S).filter (fun b ↦ w b = true)) S ∧
      Disjoint ((Finset.univ \ S).filter (fun b ↦ w b = false))
        ((Finset.univ \ S).filter (fun b ↦ w b = true)) := by
    intro w
    refine ⟨Finset.disjoint_left.mpr (fun b hb ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2),
      Finset.disjoint_left.mpr (fun b hb ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2),
      Finset.disjoint_left.mpr (fun b h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all)⟩
  rcases exists_pointwiseStab_maps_pair (hdisj w₁).1 (hdisj w₁).2.1 (hdisj w₁).2.2
    (hdisj w₂).1 (hdisj w₂).2.1 (hdisj w₂).2.2 hc0 hc1 with ⟨π, hπS, hE0, hE1⟩
  refine ⟨π, hπS, fun b ↦ ?_⟩
  by_cases hb : b ∈ S
  · have hinv : π⁻¹ b = b := mem_pointwiseStab.mp ((pointwiseStab S).inv_mem hπS) b hb
    rw [hinv, hagree b hb]
  · cases hw2 : w₂ b
    · have hbB0 : b ∈ B₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, hw2⟩
      dsimp only [B₀] at hbB0
      rw [← hE0] at hbB0
      rcases Finset.mem_image.mp hbB0 with ⟨a, haE0, rfl⟩
      rw [Equiv.Perm.inv_def, π.symm_apply_apply]
      exact (Finset.mem_filter.mp haE0).2
    · have hbB1 : b ∈ B₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, hw2⟩
      dsimp only [B₁] at hbB1
      rw [← hE1] at hbB1
      rcases Finset.mem_image.mp hbB1 with ⟨a, haE1, rfl⟩
      rw [Equiv.Perm.inv_def, π.symm_apply_apply]
      exact (Finset.mem_filter.mp haE1).2

private theorem hammingWeight_comp_perm {β : Type*} [Fintype β]
    (π : Equiv.Perm β) (w : β → Bool) :
    hammingWeight (fun b ↦ w (π b)) = hammingWeight w := by
  rw [hammingWeight_eq_card_filter, hammingWeight_eq_card_filter]
  refine Finset.card_bij (fun b _ ↦ π b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb
  · intro b₁ _ b₂ _ h
    exact π.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨π⁻¹ y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hy

end PermHelpers

/-! ### Part 2: Unified Abstract Support-Periodicity Induction -/

section AbstractPeriodicity

/-- The subgroup of `G` fixing gate `g` and acting pointwise trivially on `supp g`. -/
def gateStabKernel {m n : ℕ} (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) {β : Type*}
    {G : Subgroup Γ} (res : G →* Equiv.Perm β) (supp : C.Gate → Finset β)
    (g : C.Gate) : Subgroup G where
  carrier := { σ : G | res σ ∈ pointwiseStab (supp g) ∧ C.actGate Γ hsym hrig σ.1 g = g }
  mul_mem' := fun {σ₁ σ₂} h₁ h₂ ↦
    ⟨by rw [map_mul]; exact (pointwiseStab (supp g)).mul_mem h₁.1 h₂.1,
     by rw [Subgroup.coe_mul, C.actGate_mul, h₂.2, h₁.2]⟩
  one_mem' := ⟨by rw [map_one]; exact (pointwiseStab (supp g)).one_mem, C.actGate_one _ _ _ _⟩
  inv_mem' := fun {σ} hσ ↦ ⟨by rw [map_inv]; exact (pointwiseStab (supp g)).inv_mem hσ.1, by
    have h1 := congrArg (C.actGate Γ hsym hrig σ.1⁻¹) hσ.2
    rw [← C.actGate_mul, inv_mul_cancel, C.actGate_one] at h1
    exact h1.symm⟩

/-- Membership characterization for `gateStabKernel`. -/
theorem mem_gateStabKernel_iff {m n : ℕ} {C : ModCircuit m n} {Γ : Subgroup (Equiv.Perm (Fin n))}
    {hsym : C.IsSymmetric Γ} {hrig : C.IsRigid} {β : Type*}
    {G : Subgroup Γ} (res : G →* Equiv.Perm β) (supp : C.Gate → Finset β)
    (g : C.Gate) (σ : G) :
    σ ∈ gateStabKernel C Γ hsym hrig res supp g ↔
      res σ ∈ pointwiseStab (supp g) ∧ C.actGate Γ hsym hrig σ.1 g = g := Iff.rfl

/-- The orbit of `hStar` under `gateStabKernel C Γ hsym hrig res supp g`. -/
noncomputable def gateStabOrbit {m n : ℕ} (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) {β : Type*}
    {G : Subgroup Γ} (res : G →* Equiv.Perm β) (supp : C.Gate → Finset β)
    (g hStar : C.Gate) : Finset C.Gate := by
  classical
  exact Finset.univ.filter (fun h : C.Gate ↦
    ∃ σ : gateStabKernel C Γ hsym hrig res supp g, C.actGate Γ hsym hrig σ.1.1 hStar = h)

/-- Membership characterization for `gateStabOrbit`. -/
theorem mem_gateStabOrbit_iff {m n : ℕ} {C : ModCircuit m n} {Γ : Subgroup (Equiv.Perm (Fin n))}
    {hsym : C.IsSymmetric Γ} {hrig : C.IsRigid} {β : Type*}
    {G : Subgroup Γ} (res : G →* Equiv.Perm β) (supp : C.Gate → Finset β)
    (g hStar h : C.Gate) :
    h ∈ gateStabOrbit C Γ hsym hrig res supp g hStar ↔
      ∃ σ : gateStabKernel C Γ hsym hrig res supp g, C.actGate Γ hsym hrig σ.1.1 hStar = h := by
  classical
  simp [gateStabOrbit]

/-- The subset of `gateStabOrbit` whose shifted free-support pattern under `w` matches `γ`. -/
noncomputable def gateStabPatternClass {m n : ℕ} (C : ModCircuit m n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid)
    {β : Type*} [DecidableEq β] {G : Subgroup Γ} (res : G →* Equiv.Perm β)
    (supp : C.Gate → Finset β) (g hStar : C.Gate)
    (γ : { b : β // b ∈ supp hStar \ supp g } → Bool) (w : β → Bool) : Finset C.Gate := by
  classical
  exact (gateStabOrbit C Γ hsym hrig res supp g hStar).filter (fun h ↦
    ∃ σ : gateStabKernel C Γ hsym hrig res supp g,
      C.actGate Γ hsym hrig σ.1.1 hStar = h ∧
      ∀ b : { b : β // b ∈ supp hStar \ supp g }, w (res σ.1 b.1) = γ b)

/-- Membership characterization for `gateStabPatternClass`. -/
theorem mem_gateStabPatternClass_iff {m n : ℕ} {C : ModCircuit m n}
    {Γ : Subgroup (Equiv.Perm (Fin n))} {hsym : C.IsSymmetric Γ} {hrig : C.IsRigid}
    {β : Type*} [DecidableEq β] {G : Subgroup Γ} (res : G →* Equiv.Perm β)
    (supp : C.Gate → Finset β) (g hStar : C.Gate)
    (γ : { b : β // b ∈ supp hStar \ supp g } → Bool) (w : β → Bool) (h : C.Gate) :
    h ∈ gateStabPatternClass C Γ hsym hrig res supp g hStar γ w ↔
      h ∈ gateStabOrbit C Γ hsym hrig res supp g hStar ∧
      ∃ σ : gateStabKernel C Γ hsym hrig res supp g,
        C.actGate Γ hsym hrig σ.1.1 hStar = h ∧
        ∀ b : { b : β // b ∈ supp hStar \ supp g }, w (res σ.1 b.1) = γ b := by
  classical
  simp [gateStabPatternClass]

/-- Weight-dependence: if `w₁, w₂ : β → Bool` agree on `supp g` and have equal Hamming weight,
then `g` evaluates identically on `lift w₁` and `lift w₂`. -/
theorem abstract_evalGate_eq_of_hammingWeight_eq {m n : ℕ} {C : ModCircuit m n}
    {Γ : Subgroup (Equiv.Perm (Fin n))} {hsym : C.IsSymmetric Γ} {hrig : C.IsRigid}
    {β : Type*} [Fintype β] {G : Subgroup Γ}
    (res : G →* Equiv.Perm β) (lift : (β → Bool) → (Fin n → Bool))
    (h_equiv : ∀ (σ : G) (w : β → Bool) (i : Fin n),
      lift w (σ.1.1⁻¹ i) = lift (fun b ↦ w ((res σ)⁻¹ b)) i)
    (supp : C.Gate → Finset β)
    (h_sup : ∀ (g : C.Gate) (π : Equiv.Perm β), π ∈ pointwiseStab (supp g) →
      ∃ σ : G, res σ = π ∧ C.actGate Γ hsym hrig σ.1 g = g)
    (g : C.Gate) {w₁ w₂ : β → Bool}
    (hagree : ∀ b ∈ supp g, w₁ b = w₂ b) (hwt : hammingWeight w₁ = hammingWeight w₂) :
    C.evalGate (lift w₁) g = C.evalGate (lift w₂) g := by
  classical
  rcases exists_pointwiseStab_assign_eq hagree hwt with ⟨π, hπS, hπw⟩
  rcases h_sup g π hπS with ⟨σ, hres, hfix⟩
  have hsem := symmetricCircuitSemantics C Γ hsym hrig (lift w₁) g σ.1
  rw [hfix] at hsem
  have hl : (fun i ↦ lift w₁ (σ.1.1⁻¹ i)) = lift w₂ := by
    funext i
    rw [h_equiv σ w₁ i]
    congr 1
    funext b
    rw [hres, hπw b]
  rw [hsem, hl]

/-- Repaired `claim:sizeOfGroupedSets` (via canonical `K_g`-stabiliser orbits): for any orbit `O`
under `K_g = gateStabKernel C Γ hsym hrig res supp g` with representative `h* ∈ O` and free support
`S* = supp h* \ supp g`, for every pattern `γ : S* → Bool` with `k₁` ones and `k₀` zeros, there is
a constant `λ : ℕ` independent of `w : β → Bool` such that the cardinality of
`O_{w, [γ]} = {h ∈ O | ∃ σ ∈ K_g, σ • h* = h ∧ ∀ b ∈ S*, w (res σ b) = γ b}` equals
`C(W₁(w), k₁) * C(W₀(w), k₀) * λ`. -/
theorem abstract_orbit_grouped_card {m n : ℕ} {C : ModCircuit m n}
    {Γ : Subgroup (Equiv.Perm (Fin n))} {hsym : C.IsSymmetric Γ} {hrig : C.IsRigid}
    {β : Type*} [Fintype β] [DecidableEq β] {G : Subgroup Γ}
    (res : G →* Equiv.Perm β)
    (supp : C.Gate → Finset β)
    (h_sup : ∀ (g : C.Gate) (π : Equiv.Perm β), π ∈ pointwiseStab (supp g) →
      ∃ σ : G, res σ = π ∧ C.actGate Γ hsym hrig σ.1 g = g)
    (h_move : ∀ (g : C.Gate) (σ : G),
      supp (C.actGate Γ hsym hrig σ.1 g) = (supp g).image (res σ))
    (g hStar : C.Gate) (γ : { b : β // b ∈ supp hStar \ supp g } → Bool) :
    let k₁ := (Finset.univ.filter (fun b : { b : β // b ∈ supp hStar \ supp g } ↦ γ b = true)).card
    let k₀ := (Finset.univ.filter (fun b : { b : β // b ∈ supp hStar \ supp g } ↦ γ b = false)).card
    ∃ lam : ℕ, ∀ w : β → Bool,
      (gateStabPatternClass C Γ hsym hrig res supp g hStar γ w).card =
        Nat.choose ((Finset.univ \ supp g).filter (fun b ↦ w b = true)).card k₁ *
          Nat.choose ((Finset.univ \ supp g).filter (fun b ↦ w b = false)).card k₀ * lam := by
  classical
  intro k₁ k₀
  let K := gateStabKernel C Γ hsym hrig res supp g
  let O := gateStabOrbit C Γ hsym hrig res supp g hStar
  have hKstab : ∀ σ : K, res σ.1 ∈ pointwiseStab (supp g) :=
    fun σ ↦ ((mem_gateStabKernel_iff res supp g σ.1).mp σ.2).1
  let SStar : Finset β := supp hStar \ supp g
  let E₁ : Finset β := SStar.attach.filter (fun b ↦ γ b = true) |>.image Subtype.val
  let E₀ : Finset β := SStar.attach.filter (fun b ↦ γ b = false) |>.image Subtype.val
  let Fcanon : Finset C.Gate :=
    O.filter (fun h ↦ ∃ σ : K, C.actGate Γ hsym hrig σ.1.1 hStar = h ∧
      E₁.image (res σ.1) = E₁ ∧ E₀.image (res σ.1) = E₀)
  refine ⟨Fcanon.card, fun w ↦ ?_⟩
  let X₁ : Finset β := (Finset.univ \ supp g).filter (fun b ↦ w b = true)
  let X₀ : Finset β := (Finset.univ \ supp g).filter (fun b ↦ w b = false)
  have hE1_card : E₁.card = k₁ := by
    dsimp only [E₁, k₁]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
  have hE0_card : E₀.card = k₀ := by
    dsimp only [E₀, k₀]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
  have hE1_mem : ∀ x, x ∈ E₁ ↔ ∃ hx : x ∈ SStar, γ ⟨x, hx⟩ = true := by
    intro x
    simp only [E₁, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, hγ, rfl⟩; exact ⟨ha, hγ⟩
    · rintro ⟨hx, hγ⟩; exact ⟨⟨x, hx⟩, hγ, rfl⟩
  have hE0_mem : ∀ x, x ∈ E₀ ↔ ∃ hx : x ∈ SStar, γ ⟨x, hx⟩ = false := by
    intro x
    simp only [E₀, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, hγ, rfl⟩; exact ⟨ha, hγ⟩
    · rintro ⟨hx, hγ⟩; exact ⟨⟨x, hx⟩, hγ, rfl⟩
  have hE1_disjS : Disjoint E₁ (supp g) := Finset.disjoint_left.mpr fun x hx ↦ by
    rcases (hE1_mem x).mp hx with ⟨hxS, _⟩
    exact (Finset.mem_sdiff.mp hxS).2
  have hE0_disjS : Disjoint E₀ (supp g) := Finset.disjoint_left.mpr fun x hx ↦ by
    rcases (hE0_mem x).mp hx with ⟨hxS, _⟩
    exact (Finset.mem_sdiff.mp hxS).2
  have hE01_disj : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦ by
    rcases (hE0_mem x).mp hx0 with ⟨hxS, h0⟩
    rcases (hE1_mem x).mp hx1 with ⟨_, h1⟩
    simp_all
  have hE_union : E₁ ∪ E₀ = SStar := by
    ext x
    simp only [Finset.mem_union, hE1_mem, hE0_mem]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; cases h : γ ⟨x, hx⟩ <;> [right; left] <;> exact ⟨hx, h⟩
  let A : Finset C.Gate := O.filter (fun h ↦ ∃ σ : K, C.actGate Γ hsym hrig σ.1.1 hStar = h ∧
    ∀ b : { b : β // b ∈ SStar }, w (res σ.1 b.1) = γ b)
  have hA_eq : gateStabPatternClass C Γ hsym hrig res supp g hStar γ w = A := by
    ext h
    simp [A, mem_gateStabPatternClass_iff, K, O, SStar]
  rw [hA_eq]
  let Pairs : Finset (Finset β × Finset β) := X₁.powersetCard k₁ ×ˢ X₀.powersetCard k₀
  let proj : C.Gate → Finset β × Finset β :=
    fun h ↦ ((supp h \ supp g) ∩ X₁, (supp h \ supp g) ∩ X₀)
  have hmaps : ∀ h ∈ A, proj h ∈ Pairs := by
    intro h hh
    rcases (Finset.mem_filter.mp hh).2 with ⟨σ, hσh, hσw⟩
    have hsupp_h : supp h \ supp g = SStar.image (res σ.1) := by
      rw [← hσh, h_move hStar σ.1]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_image, SStar]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hnotg⟩
        refine ⟨a, ⟨ha, fun hag ↦ hnotg ?_⟩, rfl⟩
        rwa [mem_pointwiseStab.mp (hKstab σ) a hag]
      · rintro ⟨a, ⟨ha, hnotg⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, fun hg ↦ hnotg ?_⟩
        have hinv := mem_pointwiseStab.mp ((pointwiseStab (supp g)).inv_mem (hKstab σ))
          (res σ.1 a) hg
        rw [Equiv.Perm.inv_def, (res σ.1).symm_apply_apply] at hinv
        rwa [hinv]
    have hB1_eq : (supp h \ supp g) ∩ X₁ = E₁.image (res σ.1) := by
      rw [hsupp_h]
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, X₁, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, hE1_mem]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨_, hwy⟩⟩
        exact ⟨a, ⟨ha, by rw [← hσw ⟨a, ha⟩]; exact hwy⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hγa⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ⟨fun hg ↦ ?_, by rw [hσw ⟨a, ha⟩]; exact hγa⟩⟩
        have hinv := mem_pointwiseStab.mp ((pointwiseStab (supp g)).inv_mem (hKstab σ))
          (res σ.1 a) hg
        rw [Equiv.Perm.inv_def, (res σ.1).symm_apply_apply] at hinv
        exact (Finset.mem_sdiff.mp ha).2 (hinv ▸ hg)
    have hB0_eq : (supp h \ supp g) ∩ X₀ = E₀.image (res σ.1) := by
      rw [hsupp_h]
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, X₀, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, hE0_mem]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨_, hwy⟩⟩
        exact ⟨a, ⟨ha, by rw [← hσw ⟨a, ha⟩]; exact hwy⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hγa⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ⟨fun hg ↦ ?_, by rw [hσw ⟨a, ha⟩]; exact hγa⟩⟩
        have hinv := mem_pointwiseStab.mp ((pointwiseStab (supp g)).inv_mem (hKstab σ))
          (res σ.1 a) hg
        rw [Equiv.Perm.inv_def, (res σ.1).symm_apply_apply] at hinv
        exact (Finset.mem_sdiff.mp ha).2 (hinv ▸ hg)
    simp only [Pairs, proj, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, ?_⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
    · rw [hB1_eq, Finset.card_image_of_injective _ (res σ.1).injective, hE1_card]
    · rw [hB0_eq, Finset.card_image_of_injective _ (res σ.1).injective, hE0_card]
  have hfiber : ∀ p ∈ Pairs, (A.filter (fun h ↦ proj h = p)).card = Fcanon.card := by
    rintro ⟨B₁, B₀⟩ hp
    simp only [Pairs, Finset.mem_product, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hB1sub, hB1c⟩, ⟨hB0sub, hB0c⟩⟩
    have hB1S : Disjoint B₁ (supp g) := Finset.disjoint_left.mpr fun x hx ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hB1sub hx)).1).2
    have hB0S : Disjoint B₀ (supp g) := Finset.disjoint_left.mpr fun x hx ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hB0sub hx)).1).2
    have hB01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦ by
      have h0 := (Finset.mem_filter.mp (hB0sub hx0)).2
      have h1 := (Finset.mem_filter.mp (hB1sub hx1)).2
      simp_all
    rcases exists_pointwiseStab_maps_pair hE0_disjS hE1_disjS hE01_disj hB0S hB1S hB01
      (by rw [hE0_card, hB0c]) (by rw [hE1_card, hB1c]) with ⟨π, hπS, hπE0, hπE1⟩
    rcases h_sup g π hπS with ⟨ρG, hρres, hρfix⟩
    let ρ : K := ⟨ρG, (mem_gateStabKernel_iff res supp g ρG).mpr ⟨hρres ▸ hπS, hρfix⟩⟩
    have hρE1 : E₁.image (res ρ.1) = B₁ := by rw [hρres]; exact hπE1
    have hρE0 : E₀.image (res ρ.1) = B₀ := by rw [hρres]; exact hπE0
    symm
    refine Finset.card_bij (fun h _ ↦ C.actGate Γ hsym hrig ρ.1.1 h) ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨_, σ, hσh, hσE1, hσE0⟩
      let σ' : K := ρ * σ
      have hσ'h : C.actGate Γ hsym hrig σ'.1.1 hStar = C.actGate Γ hsym hrig ρ.1.1 h := by
        change C.actGate Γ hsym hrig (ρ.1.1 * σ.1.1) hStar = _
        rw [C.actGate_mul, hσh]
      have hσ'E1 : E₁.image (res σ'.1) = B₁ := by
        change E₁.image (res (ρ.1 * σ.1)) = B₁
        rw [map_mul, Equiv.Perm.coe_mul, ← Finset.image_image, hσE1, hρE1]
      have hσ'E0 : E₀.image (res σ'.1) = B₀ := by
        change E₀.image (res (ρ.1 * σ.1)) = B₀
        rw [map_mul, Equiv.Perm.coe_mul, ← Finset.image_image, hσE0, hρE0]
      have hσ'w : ∀ b : { b : β // b ∈ SStar }, w (res σ'.1 b.1) = γ b := by
        rintro ⟨b, hb⟩
        cases hγ : γ ⟨b, hb⟩
        · have hbE0 : b ∈ E₀ := (hE0_mem b).mpr ⟨hb, hγ⟩
          have hmemB0 : res σ'.1 b ∈ B₀ := hσ'E0 ▸ Finset.mem_image_of_mem _ hbE0
          exact (Finset.mem_filter.mp (hB0sub hmemB0)).2
        · have hbE1 : b ∈ E₁ := (hE1_mem b).mpr ⟨hb, hγ⟩
          have hmemB1 : res σ'.1 b ∈ B₁ := hσ'E1 ▸ Finset.mem_image_of_mem _ hbE1
          exact (Finset.mem_filter.mp (hB1sub hmemB1)).2
      have hmemO : C.actGate Γ hsym hrig ρ.1.1 h ∈ O :=
        (mem_gateStabOrbit_iff res supp g hStar _).mpr ⟨σ', hσ'h⟩
      have hmemA : C.actGate Γ hsym hrig ρ.1.1 h ∈ A :=
        Finset.mem_filter.mpr ⟨hmemO, σ', hσ'h, hσ'w⟩
      refine Finset.mem_filter.mpr ⟨hmemA, ?_⟩
      have hsupp' : supp (C.actGate Γ hsym hrig ρ.1.1 h) \ supp g = B₁ ∪ B₀ := by
        rw [← hσ'h, h_move hStar σ'.1, ← hσ'E1, ← hσ'E0, ← Finset.image_union, hE_union]
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_image, SStar]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hnotg⟩
          refine ⟨a, ⟨ha, fun hag ↦ hnotg ?_⟩, rfl⟩
          rwa [mem_pointwiseStab.mp (hKstab σ') a hag]
        · rintro ⟨a, ⟨ha, hnotg⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, fun hg ↦ hnotg ?_⟩
          have hinv := mem_pointwiseStab.mp ((pointwiseStab (supp g)).inv_mem (hKstab σ'))
            (res σ'.1 a) hg
          rw [Equiv.Perm.inv_def, (res σ'.1).symm_apply_apply] at hinv
          rwa [hinv]
      refine Prod.ext ?_ ?_
      · dsimp only [proj]; rw [hsupp']
        ext y
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hy1 | hy0, hyX1⟩
          · exact hy1
          · exfalso
            have := (Finset.mem_filter.mp (hB0sub hy0)).2
            have := (Finset.mem_filter.mp hyX1).2
            simp_all
        · intro hy; exact ⟨Or.inl hy, hB1sub hy⟩
      · dsimp only [proj]; rw [hsupp']
        ext y
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hy1 | hy0, hyX0⟩
          · exfalso
            have := (Finset.mem_filter.mp (hB1sub hy1)).2
            have := (Finset.mem_filter.mp hyX0).2
            simp_all
          · exact hy0
        · intro hy; exact ⟨Or.inr hy, hB0sub hy⟩
    · intro h₁ _ h₂ _ heq
      have h1 := congrArg (C.actGate Γ hsym hrig ρ.1.1⁻¹) heq
      rw [← C.actGate_mul, ← C.actGate_mul, inv_mul_cancel, C.actGate_one, C.actGate_one] at h1
      exact h1
    · intro h' hh'
      rcases Finset.mem_filter.mp hh' with ⟨h'A, hproj⟩
      rcases Finset.mem_filter.mp h'A with ⟨_, σ', hσ'h', hσ'w⟩
      have hproj1 : (supp h' \ supp g) ∩ X₁ = B₁ := congrArg Prod.fst hproj
      have hproj0 : (supp h' \ supp g) ∩ X₀ = B₀ := congrArg Prod.snd hproj
      let σ : K := ρ⁻¹ * σ'
      let h : C.Gate := C.actGate Γ hsym hrig σ.1.1 hStar
      have hρh : C.actGate Γ hsym hrig ρ.1.1 h = h' := by
        dsimp only [h, σ]
        rw [← C.actGate_mul]
        have hcancel : ρ.1.1 * (ρ⁻¹ * σ').1.1 = σ'.1.1 := by
          change ρ.1.1 * (ρ.1.1⁻¹ * σ'.1.1) = σ'.1.1; group
        rw [hcancel, hσ'h']
      have hσ'E1 : E₁.image (res σ'.1) = B₁ := by
        rw [← hproj1, ← hσ'h', h_move hStar σ'.1]
        ext y
        simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff, hE1_mem, X₁,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨ha, hγa⟩, rfl⟩
          have hnotg : res σ'.1 a ∉ supp g := fun hg ↦ by
            have hinv := mem_pointwiseStab.mp ((pointwiseStab (supp g)).inv_mem (hKstab σ'))
              (res σ'.1 a) hg
            rw [Equiv.Perm.inv_def, (res σ'.1).symm_apply_apply] at hinv
            exact (Finset.mem_sdiff.mp ha).2 (hinv ▸ hg)
          exact ⟨⟨⟨a, (Finset.mem_sdiff.mp ha).1, rfl⟩, hnotg⟩, hnotg,
            by rw [hσ'w ⟨a, ha⟩]; exact hγa⟩
        · rintro ⟨⟨⟨a, ha, rfl⟩, hnotg⟩, _, hwy⟩
          have haS : a ∈ SStar := Finset.mem_sdiff.mpr ⟨ha, fun hag ↦ hnotg
            (by rwa [mem_pointwiseStab.mp (hKstab σ') a hag])⟩
          exact ⟨a, ⟨haS, by rw [← hσ'w ⟨a, haS⟩]; exact hwy⟩, rfl⟩
      have hσ'E0 : E₀.image (res σ'.1) = B₀ := by
        rw [← hproj0, ← hσ'h', h_move hStar σ'.1]
        ext y
        simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff, hE0_mem, X₀,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨ha, hγa⟩, rfl⟩
          have hnotg : res σ'.1 a ∉ supp g := fun hg ↦ by
            have hinv := mem_pointwiseStab.mp ((pointwiseStab (supp g)).inv_mem (hKstab σ'))
              (res σ'.1 a) hg
            rw [Equiv.Perm.inv_def, (res σ'.1).symm_apply_apply] at hinv
            exact (Finset.mem_sdiff.mp ha).2 (hinv ▸ hg)
          exact ⟨⟨⟨a, (Finset.mem_sdiff.mp ha).1, rfl⟩, hnotg⟩, hnotg,
            by rw [hσ'w ⟨a, ha⟩]; exact hγa⟩
        · rintro ⟨⟨⟨a, ha, rfl⟩, hnotg⟩, _, hwy⟩
          have haS : a ∈ SStar := Finset.mem_sdiff.mpr ⟨ha, fun hag ↦ hnotg
            (by rwa [mem_pointwiseStab.mp (hKstab σ') a hag])⟩
          exact ⟨a, ⟨haS, by rw [← hσ'w ⟨a, haS⟩]; exact hwy⟩, rfl⟩
      have hσE1 : E₁.image (res σ.1) = E₁ := by
        have h1 : (E₁.image (res σ.1)).image (res ρ.1) = E₁.image (res ρ.1) := by
          rw [Finset.image_image]
          have hcomp : ((res ρ.1 : β → β) ∘ (res σ.1 : β → β)) = (res σ'.1 : β → β) := by
            funext x
            change (res ρ.1 * res (ρ.1⁻¹ * σ'.1)) x = res σ'.1 x
            rw [← map_mul, mul_inv_cancel_left]
          rw [hcomp, hσ'E1, hρE1]
        ext x
        have hx := Finset.ext_iff.mp h1 (res ρ.1 x)
        simpa [Finset.mem_image_of_mem, (res ρ.1).injective.eq_iff] using hx
      have hσE0 : E₀.image (res σ.1) = E₀ := by
        have h1 : (E₀.image (res σ.1)).image (res ρ.1) = E₀.image (res ρ.1) := by
          rw [Finset.image_image]
          have hcomp : ((res ρ.1 : β → β) ∘ (res σ.1 : β → β)) = (res σ'.1 : β → β) := by
            funext x
            change (res ρ.1 * res (ρ.1⁻¹ * σ'.1)) x = res σ'.1 x
            rw [← map_mul, mul_inv_cancel_left]
          rw [hcomp, hσ'E0, hρE0]
        ext x
        have hx := Finset.ext_iff.mp h1 (res ρ.1 x)
        simpa [Finset.mem_image_of_mem, (res ρ.1).injective.eq_iff] using hx
      refine ⟨h, Finset.mem_filter.mpr ⟨(mem_gateStabOrbit_iff res supp g hStar h).mpr ⟨σ, rfl⟩,
        σ, rfl, hσE1, hσE0⟩, hρh⟩
  have hA_card : A.card = X₁.card.choose k₁ * X₀.card.choose k₀ * Fcanon.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul]
    simp only [Pairs, Finset.card_product, Finset.card_powersetCard]
  convert hA_card using 2

/-- Unified support-periodicity induction theorem (`lem:inductionPeriodLength` and
`lem:inductionPeriodLengthNested` simultaneously): every gate `g : C.Gate` has period
`Q = periodBound m s` on assignments `lift w` agreeing on `supp g`. -/
theorem abstract_periodicity_induction {m n : ℕ} {C : ModCircuit m n}
    {Γ : Subgroup (Equiv.Perm (Fin n))} {hsym : C.IsSymmetric Γ} {hrig : C.IsRigid}
    {β : Type*} [Fintype β] [DecidableEq β] {G : Subgroup Γ}
    (hm : 0 < m) (s : ℕ)
    (res : G →* Equiv.Perm β) (lift : (β → Bool) → (Fin n → Bool))
    (h_equiv : ∀ (σ : G) (w : β → Bool) (i : Fin n),
      lift w (σ.1.1⁻¹ i) = lift (fun b ↦ w ((res σ)⁻¹ b)) i)
    (supp : C.Gate → Finset β)
    (h_card : ∀ g : C.Gate, (supp g).card ≤ s)
    (h_sup : ∀ (g : C.Gate) (π : Equiv.Perm β), π ∈ pointwiseStab (supp g) →
      ∃ σ : G, res σ = π ∧ C.actGate Γ hsym hrig σ.1 g = g)
    (h_move : ∀ (g : C.Gate) (σ : G),
      supp (C.actGate Γ hsym hrig σ.1 g) = (supp g).image (res σ))
    (h_base : ∀ (i : Fin n) (w₁ w₂ : β → Bool),
      (∀ b ∈ supp (Sum.inl i), w₁ b = w₂ b) → lift w₁ i = lift w₂ i) :
    ∀ (g : C.Gate) (w₁ w₂ : β → Bool),
      (∀ b ∈ supp g, w₁ b = w₂ b) →
      hammingWeight w₂ = hammingWeight w₁ + periodBound m s →
      C.evalGate (lift w₂) g = C.evalGate (lift w₁) g := by
  classical
  set Q := periodBound m s
  intro g
  induction g using C.acyclic.induction with
  | h g ih =>
    intro w₁ w₂ hagree hwt
    cases g with
    | inl i =>
      rw [C.evalGate_inl, C.evalGate_inl]
      exact (h_base i w₁ w₂ hagree).symm
    | inr j =>
      rw [C.evalGate_inr, C.evalGate_inr]
      suffices hmod : (∑ u : C.Gate, C.mult u j * (C.evalGate (lift w₂) u).toNat) ≡
          (∑ u : C.Gate, C.mult u j * (C.evalGate (lift w₁) u).toNat) [MOD m] by
        have hz : ((∑ u : C.Gate, C.mult u j * (C.evalGate (lift w₂) u).toNat : ℕ) : ZMod m) =
            ((∑ u : C.Gate, C.mult u j * (C.evalGate (lift w₁) u).toNat : ℕ) : ZMod m) :=
          (ZMod.natCast_eq_natCast_iff _ _ m).mpr hmod
        rw [hz]
      let g₀ : C.Gate := Sum.inr j
      let K := gateStabKernel C Γ hsym hrig res supp g₀
      have hKstab : ∀ σ : K, res σ.1 ∈ pointwiseStab (supp g₀) :=
        fun σ ↦ ((mem_gateStabKernel_iff res supp g₀ σ.1).mp σ.2).1
      have hKfix : ∀ σ : K, C.actGate Γ hsym hrig σ.1.1 g₀ = g₀ :=
        fun σ ↦ ((mem_gateStabKernel_iff res supp g₀ σ.1).mp σ.2).2
      let orbSetoid : Setoid C.Gate :=
        { r := fun u₁ u₂ ↦ ∃ σ : K, C.actGate Γ hsym hrig σ.1.1 u₁ = u₂
          iseqv :=
            { refl := fun u ↦ ⟨1, C.actGate_one _ _ _ _⟩
              symm := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, by
                have h1 := congrArg (C.actGate Γ hsym hrig σ.1.1⁻¹) hσ
                rw [← C.actGate_mul, inv_mul_cancel, C.actGate_one] at h1
                exact h1.symm⟩
              trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂ * σ₁, by
                change C.actGate Γ hsym hrig (σ₂.1.1 * σ₁.1.1) _ = _
                rw [C.actGate_mul, h₁, h₂]⟩ } }
      have : Fintype (Quotient orbSetoid) := Quotient.fintype orbSetoid
      rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk orbSetoid)
        (fun u _ ↦ Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk orbSetoid)
        (fun u _ ↦ Finset.mem_univ _)]
      apply natModEq_sum
      intro q _
      let hStar : C.Gate := Quotient.out q
      let O := gateStabOrbit C Γ hsym hrig res supp g₀ hStar
      have hfib_eq : Finset.univ.filter (fun u : C.Gate ↦ Quotient.mk orbSetoid u = q) = O := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, O, mem_gateStabOrbit_iff]
        rw [← Quotient.out_eq q, Quotient.eq]
        constructor
        · rintro ⟨σ, hσ⟩
          refine ⟨σ⁻¹, ?_⟩
          have h1 := congrArg (C.actGate Γ hsym hrig σ.1.1⁻¹) hσ
          rw [← C.actGate_mul, inv_mul_cancel, C.actGate_one] at h1
          exact h1.symm
        · rintro ⟨σ, hσ⟩
          exact ⟨σ⁻¹, by
            have h1 := congrArg (C.actGate Γ hsym hrig σ.1.1⁻¹) hσ
            rw [← C.actGate_mul, inv_mul_cancel, C.actGate_one] at h1
            exact h1.symm⟩
      rw [hfib_eq]
      have hmult_const : ∀ h ∈ O, C.mult h j = C.mult hStar j := by
        intro h hh
        rcases (mem_gateStabOrbit_iff res supp g₀ hStar h).mp hh with ⟨σ, rfl⟩
        have haut := ModCircuit.isAut_of_mem_autGroup (C.liftAut Γ hsym hrig σ.1.1).2
        have hfixg : (C.liftAut Γ hsym hrig σ.1.1).1 (Sum.inr j) = Sum.inr j := by
          rw [← C.actGate_eq]; exact hKfix σ
        rw [C.actGate_eq]
        exact haut.map_mult hStar j j hfixg
      have hsum_eq : ∀ w : β → Bool,
          (∑ h ∈ O, C.mult h j * (C.evalGate (lift w) h).toNat) =
            C.mult hStar j * ∑ h ∈ O, (C.evalGate (lift w) h).toNat := by
        intro w
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun h hh ↦ by rw [hmult_const h hh])
      rw [hsum_eq w₂, hsum_eq w₁]
      by_cases hpos : 0 < C.mult hStar j
      · apply Nat.ModEq.mul_left
        let SStar : Finset β := supp hStar \ supp g₀
        have hmem_inv : ∀ (τ : K), C.actGate Γ hsym hrig τ.1.1 hStar = hStar →
            ∀ b : { b : β // b ∈ SStar }, (res τ.1)⁻¹ b.1 ∈ SStar := by
          intro τ hτ b
          have hmove' := h_move hStar τ.1
          rw [hτ] at hmove'
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hb1 : b.1 ∈ supp hStar := (Finset.mem_sdiff.mp b.2).1
            rw [hmove'] at hb1
            rcases Finset.mem_image.mp hb1 with ⟨a, ha, hab⟩
            have ha' : (res τ.1)⁻¹ b.1 = a := by
              rw [← hab, Equiv.Perm.inv_def, (res τ.1).symm_apply_apply]
            rwa [ha']
          · intro hg
            have h1 := mem_pointwiseStab.mp (hKstab τ) _ hg
            rw [Equiv.Perm.inv_def, (res τ.1).apply_symm_apply] at h1
            exact (Finset.mem_sdiff.mp b.2).2 (h1 ▸ hg)
        let patSetoid : Setoid ({ b : β // b ∈ SStar } → Bool) :=
          { r := fun γ₁ γ₂ ↦ ∃ (τ : K) (hτ : C.actGate Γ hsym hrig τ.1.1 hStar = hStar),
              ∀ b : { b : β // b ∈ SStar }, γ₂ b = γ₁ ⟨(res τ.1)⁻¹ b.1, hmem_inv τ hτ b⟩
            iseqv := by
              refine ⟨?_, ?_, ?_⟩
              · intro γ
                exact ⟨1, C.actGate_one _ _ _ _, fun b ↦ by simp⟩
              · rintro γ₁ γ₂ ⟨τ, hτfix, hτeq⟩
                have hτinv : C.actGate Γ hsym hrig τ⁻¹.1.1 hStar = hStar := by
                  change C.actGate Γ hsym hrig τ.1.1⁻¹ hStar = hStar
                  have h1 := congrArg (C.actGate Γ hsym hrig τ.1.1⁻¹) hτfix
                  rw [← C.actGate_mul, inv_mul_cancel, C.actGate_one] at h1
                  exact h1.symm
                refine ⟨τ⁻¹, hτinv, fun b ↦ ?_⟩
                have hb' : res τ.1 b.1 ∈ SStar := by
                  have hmove' := h_move hStar τ.1
                  rw [hτfix] at hmove'
                  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
                  · rw [hmove']; exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp b.2).1
                  · intro hg
                    have h1 := mem_pointwiseStab.mp ((pointwiseStab (supp g₀)).inv_mem (hKstab τ))
                      _ hg
                    rw [Equiv.Perm.inv_def, (res τ.1).symm_apply_apply] at h1
                    exact (Finset.mem_sdiff.mp b.2).2 (h1 ▸ hg)
                have h1 := hτeq ⟨res τ.1 b.1, hb'⟩
                have h2 : (res τ.1)⁻¹ (res τ.1 b.1) = b.1 := by simp
                have h3 : (res τ⁻¹.1)⁻¹ b.1 = res τ.1 b.1 := by
                  change (res τ.1⁻¹)⁻¹ b.1 = _; rw [map_inv, inv_inv]
                have h4 : γ₂ ⟨(res τ⁻¹.1)⁻¹ b.1, hmem_inv τ⁻¹ hτinv b⟩ = γ₂ ⟨res τ.1 b.1, hb'⟩ := by
                  congr 1; exact Subtype.ext h3
                rw [h4, h1]
                congr 1; exact Subtype.ext h2.symm
              · rintro γ₁ γ₂ γ₃ ⟨τ₁, h1fix, h1eq⟩ ⟨τ₂, h2fix, h2eq⟩
                have hmulfix : C.actGate Γ hsym hrig (τ₂ * τ₁).1.1 hStar = hStar := by
                  change C.actGate Γ hsym hrig (τ₂.1.1 * τ₁.1.1) hStar = hStar
                  rw [C.actGate_mul, h1fix, h2fix]
                refine ⟨τ₂ * τ₁, hmulfix, fun b ↦ ?_⟩
                rw [h2eq b, h1eq ⟨(res τ₂.1)⁻¹ b.1, hmem_inv τ₂ h2fix b⟩]
                congr 1
                apply Subtype.ext
                change (res τ₁.1)⁻¹ ((res τ₂.1)⁻¹ b.1) = (res (τ₂.1 * τ₁.1))⁻¹ b.1
                rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply] }
        have : Fintype (Quotient patSetoid) := Quotient.fintype patSetoid
        let pickσ : (h : C.Gate) → h ∈ O → K :=
          fun h hh ↦ ((mem_gateStabOrbit_iff res supp g₀ hStar h).mp hh).choose
        have hpickσ : ∀ (h : C.Gate) (hh : h ∈ O),
            C.actGate Γ hsym hrig (pickσ h hh).1.1 hStar = h :=
          fun h hh ↦ ((mem_gateStabOrbit_iff res supp g₀ hStar h).mp hh).choose_spec
        let orbType (w : β → Bool) (h : C.Gate) : Quotient patSetoid :=
          if hh : h ∈ O then
            Quotient.mk patSetoid (fun b ↦ w (res (pickσ h hh).1 b.1))
          else Quotient.mk patSetoid (fun _ ↦ false)
        have horbType_iff : ∀ (w : β → Bool) (h : C.Gate) (γ : { b : β // b ∈ SStar } → Bool),
            h ∈ O → (orbType w h = Quotient.mk patSetoid γ ↔
              ∃ σ : K, C.actGate Γ hsym hrig σ.1.1 hStar = h ∧
                ∀ b : { b : β // b ∈ SStar }, w (res σ.1 b.1) = γ b) := by
          intro w h γ hh
          simp only [orbType, hh, ↓reduceDIte, Quotient.eq]
          constructor
          · rintro ⟨τ, hτfix, hτeq⟩
            refine ⟨pickσ h hh * τ⁻¹, ?_, fun b ↦ ?_⟩
            · change C.actGate Γ hsym hrig ((pickσ h hh).1.1 * τ.1.1⁻¹) hStar = h
              have hτinv : C.actGate Γ hsym hrig τ.1.1⁻¹ hStar = hStar := by
                have h1 := congrArg (C.actGate Γ hsym hrig τ.1.1⁻¹) hτfix
                rw [← C.actGate_mul, inv_mul_cancel, C.actGate_one] at h1
                exact h1.symm
              rw [C.actGate_mul, hτinv, hpickσ h hh]
            · rw [hτeq b]
              change w (res ((pickσ h hh).1 * τ.1⁻¹) b.1) =
                w (res (pickσ h hh).1 ((res τ.1)⁻¹ b.1))
              rw [map_mul, map_inv, Equiv.Perm.mul_apply]
          · rintro ⟨σ, hσh, hσw⟩
            let τ : K := σ⁻¹ * pickσ h hh
            have hτfix : C.actGate Γ hsym hrig τ.1.1 hStar = hStar := by
              change C.actGate Γ hsym hrig (σ.1.1⁻¹ * (pickσ h hh).1.1) hStar = hStar
              rw [C.actGate_mul, hpickσ h hh, ← hσh, ← C.actGate_mul, inv_mul_cancel,
                C.actGate_one]
            refine ⟨τ, hτfix, fun b ↦ ?_⟩
            rw [← hσw b]
            change w (res σ.1 b.1) =
              w (res (pickσ h hh).1 ((res (σ.1⁻¹ * (pickσ h hh).1))⁻¹ b.1))
            rw [map_mul, map_inv, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
              ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        rw [← Finset.sum_fiberwise_of_maps_to (g := orbType w₂) (fun _ _ ↦ Finset.mem_univ _),
          ← Finset.sum_fiberwise_of_maps_to (g := orbType w₁) (fun _ _ ↦ Finset.mem_univ _)]
        apply natModEq_sum
        intro c _
        let γ : { b : β // b ∈ SStar } → Bool := Quotient.out c
        have hc_eq : Quotient.mk patSetoid γ = c := Quotient.out_eq c
        let F (w : β → Bool) : Finset C.Gate :=
          O.filter (fun h ↦ ∃ σ : K, C.actGate Γ hsym hrig σ.1.1 hStar = h ∧
            ∀ b : { b : β // b ∈ SStar }, w (res σ.1 b.1) = γ b)
        have hF_eq : ∀ w : β → Bool, O.filter (fun h ↦ orbType w h = c) = F w := by
          intro w; ext h
          simp only [Finset.mem_filter, F]
          constructor
          · rintro ⟨hh, heq⟩
            rw [← hc_eq] at heq
            exact ⟨hh, (horbType_iff w h γ hh).mp heq⟩
          · rintro ⟨hh, hex⟩
            rw [← hc_eq]
            exact ⟨hh, (horbType_iff w h γ hh).mpr hex⟩
        rw [hF_eq w₂, hF_eq w₁]
        have hcard_mod : (F w₂).card ≡ (F w₁).card [MOD m] := by
          rcases abstract_orbit_grouped_card (C := C) (Γ := Γ) (hsym := hsym) (hrig := hrig)
            res supp h_sup h_move g₀ hStar γ with ⟨lam, hlam⟩
          have hFeq : ∀ w : β → Bool,
              F w = gateStabPatternClass C Γ hsym hrig res supp g₀ hStar γ w := by
            intro w; ext h
            simp [F, mem_gateStabPatternClass_iff, K, O, SStar]
          have hc1 : (F w₁).card =
              ((Finset.univ \ supp g₀).filter (fun b ↦ w₁ b = true)).card.choose
                (Finset.univ.filter (fun b : { b : β // b ∈ SStar } ↦ γ b = true)).card *
              ((Finset.univ \ supp g₀).filter (fun b ↦ w₁ b = false)).card.choose
                (Finset.univ.filter (fun b : { b : β // b ∈ SStar } ↦ γ b = false)).card * lam := by
            rw [hFeq w₁]; exact hlam w₁
          have hc2 : (F w₂).card =
              ((Finset.univ \ supp g₀).filter (fun b ↦ w₂ b = true)).card.choose
                (Finset.univ.filter (fun b : { b : β // b ∈ SStar } ↦ γ b = true)).card *
              ((Finset.univ \ supp g₀).filter (fun b ↦ w₂ b = false)).card.choose
                (Finset.univ.filter (fun b : { b : β // b ∈ SStar } ↦ γ b = false)).card * lam := by
            rw [hFeq w₂]; exact hlam w₂
          rw [hc2, hc1]
          let X₁ (w : β → Bool) := (Finset.univ \ supp g₀).filter (fun b ↦ w b = true)
          let X₀ (w : β → Bool) := (Finset.univ \ supp g₀).filter (fun b ↦ w b = false)
          let k₁ := (Finset.univ.filter (fun b : { b : β // b ∈ SStar } ↦ γ b = true)).card
          let k₀ := (Finset.univ.filter (fun b : { b : β // b ∈ SStar } ↦ γ b = false)).card
          have hk1_le : k₁ ≤ s := by
            calc k₁ ≤ Fintype.card { b : β // b ∈ SStar } := Finset.card_filter_le _ _
              _ = SStar.card := Fintype.card_coe SStar
              _ ≤ (supp hStar).card := Finset.card_le_card Finset.sdiff_subset
              _ ≤ s := h_card hStar
          have hk0_le : k₀ ≤ s := by
            calc k₀ ≤ Fintype.card { b : β // b ∈ SStar } := Finset.card_filter_le _ _
              _ = SStar.card := Fintype.card_coe SStar
              _ ≤ (supp hStar).card := Finset.card_le_card Finset.sdiff_subset
              _ ≤ s := h_card hStar
          have hsplit : ∀ w : β → Bool,
              hammingWeight w = ((supp g₀).filter (fun b ↦ w b = true)).card + (X₁ w).card := by
            intro w
            rw [hammingWeight_eq_card_filter]
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext b
              simp only [X₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_sdiff]
              tauto
            · rw [Finset.disjoint_left]
              intro b h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hS_eq : ((supp g₀).filter (fun b ↦ w₁ b = true)).card =
              ((supp g₀).filter (fun b ↦ w₂ b = true)).card := by
            congr 1; ext b
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hb, hw⟩; exact ⟨hb, by rwa [← hagree b hb]⟩
            · rintro ⟨hb, hw⟩; exact ⟨hb, by rwa [hagree b hb]⟩
          have hX1_eq : (X₁ w₂).card = (X₁ w₁).card + Q := by
            have h1 := hsplit w₁
            have h2 := hsplit w₂
            omega
          have hpart : ∀ w : β → Bool,
              (X₁ w).card + (X₀ w).card = (Finset.univ \ supp g₀).card := by
            intro w
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext b
              simp only [X₁, X₀, Finset.mem_union, Finset.mem_filter]
              cases w b <;> simp
            · rw [Finset.disjoint_left]
              intro b h1 h2
              have := (Finset.mem_filter.mp h1).2
              have := (Finset.mem_filter.mp h2).2
              simp_all
          have hX0_eq : (X₀ w₁).card = (X₀ w₂).card + Q := by
            have h1 := hpart w₁
            have h2 := hpart w₂
            omega
          have hmod1 : Nat.choose (X₁ w₂).card k₁ ≡ Nat.choose (X₁ w₁).card k₁ [MOD m] := by
            rw [hX1_eq]
            exact choose_add_periodBound_modEq_of_le hm hk1_le (X₁ w₁).card
          have hmod0 : Nat.choose (X₀ w₂).card k₀ ≡ Nat.choose (X₀ w₁).card k₀ [MOD m] := by
            rw [hX0_eq]
            exact (choose_add_periodBound_modEq_of_le hm hk0_le (X₀ w₂).card).symm
          exact (hmod1.mul hmod0).mul_right lam
        have heval_const : ∀ (w : β → Bool) (h₁ h₂ : C.Gate), h₁ ∈ F w → h₂ ∈ F w →
            C.evalGate (lift w) h₁ = C.evalGate (lift w) h₂ := by
          intro w h₁ h₂ hh1 hh2
          rcases (Finset.mem_filter.mp hh1).2 with ⟨σ₁, hσ1, hw1⟩
          rcases (Finset.mem_filter.mp hh2).2 with ⟨σ₂, hσ2, hw2⟩
          have he1 : C.evalGate (lift w) h₁ =
              C.evalGate (lift (fun b ↦ w (res σ₁.1 b))) hStar := by
            have hsem := symmetricCircuitSemantics C Γ hsym hrig (lift w) h₁ σ₁.1.1⁻¹
            have hinv : C.actGate Γ hsym hrig σ₁.1.1⁻¹ h₁ = hStar := by
              rw [← hσ1, ← C.actGate_mul, inv_mul_cancel, C.actGate_one]
            rw [hinv] at hsem
            rw [hsem]
            congr 1; funext i
            have hinv' := h_equiv σ₁.1⁻¹ w i
            simp only [Subgroup.coe_inv, inv_inv, map_inv] at hinv'
            exact hinv'
          have he2 : C.evalGate (lift w) h₂ =
              C.evalGate (lift (fun b ↦ w (res σ₂.1 b))) hStar := by
            have hsem := symmetricCircuitSemantics C Γ hsym hrig (lift w) h₂ σ₂.1.1⁻¹
            have hinv : C.actGate Γ hsym hrig σ₂.1.1⁻¹ h₂ = hStar := by
              rw [← hσ2, ← C.actGate_mul, inv_mul_cancel, C.actGate_one]
            rw [hinv] at hsem
            rw [hsem]
            congr 1; funext i
            have hinv' := h_equiv σ₂.1⁻¹ w i
            simp only [Subgroup.coe_inv, inv_inv, map_inv] at hinv'
            exact hinv'
          rw [he1, he2]
          apply abstract_evalGate_eq_of_hammingWeight_eq res lift h_equiv supp h_sup hStar
          · intro b hb
            by_cases hbg : b ∈ supp g₀
            · rw [mem_pointwiseStab.mp (hKstab σ₁) b hbg, mem_pointwiseStab.mp (hKstab σ₂) b hbg]
            · have hbS : b ∈ SStar := Finset.mem_sdiff.mpr ⟨hb, hbg⟩
              rw [hw1 ⟨b, hbS⟩, hw2 ⟨b, hbS⟩]
          · rw [hammingWeight_comp_perm, hammingWeight_comp_perm]
        by_cases hne1 : (F w₁).Nonempty
        · by_cases hne2 : (F w₂).Nonempty
          · rcases hne1 with ⟨h₁, hh1⟩
            rcases hne2 with ⟨h₂, hh2⟩
            have heval_eq : C.evalGate (lift w₂) h₂ = C.evalGate (lift w₁) h₁ := by
              rcases (Finset.mem_filter.mp hh1).2 with ⟨σ₁, hσ1, hw1⟩
              rcases (Finset.mem_filter.mp hh2).2 with ⟨σ₂, hσ2, hw2⟩
              have he1 : C.evalGate (lift w₁) h₁ =
                  C.evalGate (lift (fun b ↦ w₁ (res σ₁.1 b))) hStar := by
                have hsem := symmetricCircuitSemantics C Γ hsym hrig (lift w₁) h₁ σ₁.1.1⁻¹
                have hinv : C.actGate Γ hsym hrig σ₁.1.1⁻¹ h₁ = hStar := by
                  rw [← hσ1, ← C.actGate_mul, inv_mul_cancel, C.actGate_one]
                rw [hinv] at hsem
                rw [hsem]
                congr 1; funext i
                have hinv' := h_equiv σ₁.1⁻¹ w₁ i
                simp only [Subgroup.coe_inv, inv_inv, map_inv] at hinv'
                exact hinv'
              have he2 : C.evalGate (lift w₂) h₂ =
                  C.evalGate (lift (fun b ↦ w₂ (res σ₂.1 b))) hStar := by
                have hsem := symmetricCircuitSemantics C Γ hsym hrig (lift w₂) h₂ σ₂.1.1⁻¹
                have hinv : C.actGate Γ hsym hrig σ₂.1.1⁻¹ h₂ = hStar := by
                  rw [← hσ2, ← C.actGate_mul, inv_mul_cancel, C.actGate_one]
                rw [hinv] at hsem
                rw [hsem]
                congr 1; funext i
                have hinv' := h_equiv σ₂.1⁻¹ w₂ i
                simp only [Subgroup.coe_inv, inv_inv, map_inv] at hinv'
                exact hinv'
              rw [he1, he2]
              apply ih hStar hpos
              · intro b hb
                by_cases hbg : b ∈ supp g₀
                · rw [mem_pointwiseStab.mp (hKstab σ₁) b hbg,
                    mem_pointwiseStab.mp (hKstab σ₂) b hbg]
                  exact hagree b hbg
                · have hbS : b ∈ SStar := Finset.mem_sdiff.mpr ⟨hb, hbg⟩
                  rw [hw1 ⟨b, hbS⟩, hw2 ⟨b, hbS⟩]
              · rw [hammingWeight_comp_perm, hammingWeight_comp_perm]
                exact hwt
            have hs1 : (∑ h ∈ F w₁, (C.evalGate (lift w₁) h).toNat) =
                (F w₁).card * (C.evalGate (lift w₁) h₁).toNat := by
              rw [Finset.sum_congr rfl (fun h hh ↦ congrArg Bool.toNat
                (heval_const w₁ h h₁ hh hh1)), Finset.sum_const, smul_eq_mul]
            have hs2 : (∑ h ∈ F w₂, (C.evalGate (lift w₂) h).toNat) =
                (F w₂).card * (C.evalGate (lift w₁) h₁).toNat := by
              rw [Finset.sum_congr rfl (fun h hh ↦ congrArg Bool.toNat
                ((heval_const w₂ h h₂ hh hh2).trans heval_eq)), Finset.sum_const, smul_eq_mul]
            rw [hs1, hs2]
            exact hcard_mod.mul_right _
          · rw [Finset.not_nonempty_iff_eq_empty] at hne2
            rw [hne2] at hcard_mod ⊢
            rcases hne1 with ⟨h₁, hh1⟩
            have hs1 : (∑ h ∈ F w₁, (C.evalGate (lift w₁) h).toNat) =
                (F w₁).card * (C.evalGate (lift w₁) h₁).toNat := by
              rw [Finset.sum_congr rfl (fun h hh ↦ congrArg Bool.toNat
                (heval_const w₁ h h₁ hh hh1)), Finset.sum_const, smul_eq_mul]
            rw [hs1, Finset.sum_empty]
            simpa using hcard_mod.mul_right (C.evalGate (lift w₁) h₁).toNat
        · rw [Finset.not_nonempty_iff_eq_empty] at hne1
          rw [hne1] at hcard_mod ⊢
          by_cases hne2 : (F w₂).Nonempty
          · rcases hne2 with ⟨h₂, hh2⟩
            have hs2 : (∑ h ∈ F w₂, (C.evalGate (lift w₂) h).toNat) =
                (F w₂).card * (C.evalGate (lift w₂) h₂).toNat := by
              rw [Finset.sum_congr rfl (fun h hh ↦ congrArg Bool.toNat
                (heval_const w₂ h h₂ hh hh2)), Finset.sum_const, smul_eq_mul]
            rw [hs2, Finset.sum_empty]
            simpa using hcard_mod.mul_right (C.evalGate (lift w₂) h₂).toNat
          · rw [Finset.not_nonempty_iff_eq_empty] at hne2
            rw [hne2]
            simp [Nat.ModEq]
      · have hz : C.mult hStar j = 0 := Nat.eq_zero_of_not_pos hpos
        simp [hz, Nat.ModEq]

end AbstractPeriodicity

end Papers.arxiv_2604_04760

end
