module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.Symmetries

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Symmetry Subgroups and Cyclic Hopf-Rail Models in $S^3$

This module builds on `Papers.«arxiv-2602.06095».Symmetries` to formalize the symmetry groups of
the specific tubing models in `arXiv:2602.06095v2` under standard Lean axioms:

* $\pm\frac{1}{2}[O \times O]$ (order $576$), the full rotational symmetry group of a single
  24-cell (`v24`, `edges24`, `polytope24`) and its dual (`v24Dual`, `polytope24Dual`);
* $\pm[T \times T]$ (order $288$), the edge-directed rotational symmetry group of the 24-cell
  preserving the cyclic triality index (`trialityIndex`);
* $\pm\frac{1}{6}[O \times O]$ (order $192$), the rotational symmetry group of a single 16-cell
  (`v8`, `polytope16Cell`) and dual tesseract (`v16`, `polytopeTesseract`), preserving the
  three-16-cell partition $V_{24} = V_8 \sqcup V_{16}^+ \sqcup V_{16}^-$ and the three-tesseract
  compound;
* $\pm[C_2 \times C_{11}]$ (order $44$) and $\pm[T \times C_6]$ (order $144$), acting on copies
  of a 16-cell slid along Hopf right-multiplication rails.

## Main declarations

* `Papers.«arxiv-2602.06095».halfOctahedral4DGroup`,
  `Papers.«arxiv-2602.06095».card_halfOctahedral4DGroup`,
  `Papers.«arxiv-2602.06095».halfOctahedral4DGroup_preserves_24cell`: index-2 subgroup
  $\pm\frac{1}{2}[O \times O]$ of order $576$ preserving the 24-cell and its dual.
* `Papers.«arxiv-2602.06095».conwaySmith_tetrahedral_triality`: edge-direction and triality
  invariance of $\pm[T \times T]$ on the 24-cell.
* `Papers.«arxiv-2602.06095».sixthOctahedral4DGroup`,
  `Papers.«arxiv-2602.06095».mem_sixthOctahedral4DGroup_iff_stabilizes_v8`,
  `Papers.«arxiv-2602.06095».card_sixthOctahedral4DGroup`,
  `Papers.«arxiv-2602.06095».sixthOctahedral4DGroup_preserves_16cell_and_compounds`: index-6
  subgroup $\pm\frac{1}{6}[O \times O]$ of order $192$ stabilizing the 16-cell and dual
  tesseract.
* `Papers.«arxiv-2602.06095».cyclicSO3Axis`, `Papers.«arxiv-2602.06095».cyclicSO3`,
  `Papers.«arxiv-2602.06095».card_conwaySmith_cyclic_2_11`,
  `Papers.«arxiv-2602.06095».card_conwaySmith_tetrahedral_cyclic6`,
  `Papers.«arxiv-2602.06095».conwaySmith_tetrahedral_cyclic6_rails`: cyclic groups $C_n$ and the
  rail-slid 16-cell models of symmetry $\pm[C_2 \times C_{11}]$ and $\pm[T \times C_6]$.

## Source correspondence

* `4DLO_bridges.tex`, lines 220–227 and 263–272 (`\label{moremodels}`
  and Conway–Smith symmetry subgroups) in `arXiv:2602.06095v2`.
-/

public section

open Finset MulOpposite
open scoped Quaternion InnerProductSpace Pointwise

namespace Papers.arxiv_2602_06095

private lemma mul_left_right_eq_conj_mul (a b : unitary ℍ) (x : ℍ) :
    (a : ℍ) * x * (b : ℍ) = ((a : ℍ) * x * star (a : ℍ)) * ((a : ℍ) * (b : ℍ)) := by
  calc
    (a : ℍ) * x * (b : ℍ)
        = (a : ℍ) * x * (star (a : ℍ) * (a : ℍ)) * (b : ℍ) := by
            rw [Unitary.star_mul_self_of_mem a.2, mul_one]
    _ = ((a : ℍ) * x * star (a : ℍ)) * ((a : ℍ) * (b : ℍ)) := by simp only [mul_assoc]

private lemma v24_normal_in_v48 {a x : ℍ} (ha : a ∈ v48) (hx : x ∈ v24) :
    a * x * star a ∈ v24 := by
  rcases (mem_v48_iff a).mp ha with ha24 | had
  · exact mul_mem_v24 (mul_mem_v24 ha24 hx) (star_mem_v24_iff.mpr ha24)
  · exact (conj_v24Dual_mem_v24_and_trialityIndex had hx).1

private lemma v8_normal_in_v48 {a x : ℍ} (ha : a ∈ v48) (hx : x ∈ v8) :
    a * x * star a ∈ v8 := by
  have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inr hx)
  have h24 : a * x * star a ∈ v24 := v24_normal_in_v48 ha hx24
  rcases (mem_v48_iff a).mp ha with ha24 | had
  · refine (mem_v8_iff_trialityIndex_eq_zero h24).mpr ?_
    rw [trialityIndex_mul (mul_mem_v24 ha24 hx24) (star_mem_v24_iff.mpr ha24),
      trialityIndex_mul ha24 hx24, trialityIndex_star, trialityIndex_of_mem_v8 hx]
    abel
  · have hc := conj_v24Dual_mem_v24_and_trialityIndex had hx24
    refine (mem_v8_iff_trialityIndex_eq_zero h24).mpr ?_
    rw [hc.2, trialityIndex_of_mem_v8 hx, neg_zero]

/-- The group $\pm\frac{1}{2}[O \times O] \le \mathrm{SO}(4)$ of order $576$, consisting of
elements $x \mapsto a x b$ with $a, b \in O^*$ lying in the same $T^*$-coset ($a b \in V_{24}$). -/
noncomputable def halfOctahedral4DGroup : Subgroup SO4 where
  carrier := {g | ∃ (a b : unitary ℍ), a ∈ v48Unit ∧ b ∈ v48Unit ∧
    (a : ℍ) * (b : ℍ) ∈ v24 ∧ bimulSO4 (a, op b) = g}
  one_mem' := ⟨1, 1, v48Unit.one_mem, v48Unit.one_mem, by simp, map_one bimulSO4⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    rcases h₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩
    refine ⟨a₁ * a₂, b₂ * b₁, v48Unit.mul_mem ha₁ ha₂, v48Unit.mul_mem hb₂ hb₁, ?_, ?_⟩
    · have hconj : (a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * star (a₁ : ℍ) ∈ v24 :=
        v24_normal_in_v48 ((mem_v48Unit_iff a₁).mp ha₁) hab₂
      have heq : ((a₁ * a₂ : unitary ℍ) : ℍ) * ((b₂ * b₁ : unitary ℍ) : ℍ) =
          ((a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * star (a₁ : ℍ)) * ((a₁ : ℍ) * (b₁ : ℍ)) := by
        calc
          ((a₁ * a₂ : unitary ℍ) : ℍ) * ((b₂ * b₁ : unitary ℍ) : ℍ)
              = (a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * (star (a₁ : ℍ) * (a₁ : ℍ)) * (b₁ : ℍ) := by
                  rw [Unitary.star_mul_self_of_mem a₁.2]; simp [mul_assoc]
          _ = ((a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * star (a₁ : ℍ)) * ((a₁ : ℍ) * (b₁ : ℍ)) := by
                  simp only [mul_assoc]
      rw [heq]
      exact mul_mem_v24 hconj hab₁
    · have hprod : (a₁, op b₁) * (a₂, op b₂) = (a₁ * a₂, op (b₂ * b₁)) := by
        ext <;> simp [op_mul]
      rw [← hprod, map_mul]
  inv_mem' {g} hg := by
    rcases hg with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a⁻¹, b⁻¹, v48Unit.inv_mem ha, v48Unit.inv_mem hb, ?_, ?_⟩
    · have hconj : star (a : ℍ) * ((a : ℍ) * (b : ℍ)) * (a : ℍ) ∈ v24 := by
        simpa using v24_normal_in_v48 (star_mem_v48_iff.mpr ((mem_v48Unit_iff a).mp ha)) hab
      have hba : (b : ℍ) * (a : ℍ) ∈ v24 := by
        have heq : star (a : ℍ) * ((a : ℍ) * (b : ℍ)) * (a : ℍ) = (b : ℍ) * (a : ℍ) := by
          rw [← mul_assoc (star (a : ℍ)), Unitary.star_mul_self_of_mem a.2, one_mul]
        rwa [heq] at hconj
      have heq' : ((a⁻¹ : unitary ℍ) : ℍ) * ((b⁻¹ : unitary ℍ) : ℍ) = star ((b : ℍ) * (a : ℍ)) := by
        rw [coe_inv_unitary, coe_inv_unitary, star_mul]
      rw [heq', star_mem_v24_iff]
      exact hba
    · have hinv : (a, op b)⁻¹ = (a⁻¹, op b⁻¹) := by ext <;> simp
      rw [← hinv, map_inv]

@[simp, grind =] theorem mem_halfOctahedral4DGroup_iff {g : SO4} :
    g ∈ halfOctahedral4DGroup ↔
      ∃ (a b : unitary ℍ), a ∈ v48Unit ∧ b ∈ v48Unit ∧
        (a : ℍ) * (b : ℍ) ∈ v24 ∧ bimulSO4 (a, op b) = g := by
  rfl

theorem halfOctahedral4DGroup_le_conwaySmith_octahedral :
    halfOctahedral4DGroup ≤ conwaySmithGroup octahedralSO3 octahedralSO3 := by
  intro g hg
  rcases mem_halfOctahedral4DGroup_iff.mp hg with ⟨a, b, ha, hb, _, rfl⟩
  rw [← binaryLift_octahedralSO3] at ha hb
  exact mem_conwaySmithGroup_iff.mpr ⟨a, b, ha, hb, rfl⟩

/-- $\pm\frac{1}{2}[O \times O]$ has index $2$ in $\pm[O \times O]$ and cardinality $576$. -/
theorem card_halfOctahedral4DGroup :
    Nat.card halfOctahedral4DGroup = 576 := by
  classical
  let O4 := conwaySmithGroup octahedralSO3 octahedralSO3
  let H : Subgroup O4 := halfOctahedral4DGroup.subgroupOf O4
  let d : unitary ℍ := ⟨dualShift, (mem_unitary_quaternion_iff dualShift).mpr norm_dualShift⟩
  have hd_mem : d ∈ v48Unit :=
    (mem_v48Unit_iff d).mpr ((mem_v48_iff dualShift).mpr (Or.inr dualShift_mem_v24Dual))
  let dSO4 : O4 := ⟨bimulSO4 (d, op 1), mem_conwaySmithGroup_iff.mpr
    ⟨d, 1, by rwa [binaryLift_octahedralSO3], (binaryLift octahedralSO3).one_mem, rfl⟩⟩
  have hd_not_mem : dSO4 ∉ H := by
    intro hm
    rcases mem_halfOctahedral4DGroup_iff.mp hm with ⟨a, b, _, _, hab, heq⟩
    have hker : bimulSO4 (d⁻¹ * a, op b) = 1 := by
      have hmul : ((d, op 1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ)⁻¹ * (a, op b) =
          (d⁻¹ * a, op b) := by ext <;> simp
      rw [← hmul, map_mul, map_inv, heq]
      exact inv_mul_cancel (O4.subtype dSO4)
    rcases (bimulSO4_eq_one_iff (d⁻¹ * a) b).mp hker with ⟨ha1, hb1⟩ | ⟨ham1, hbm1⟩
    · have ha_eq : (a : ℍ) = dualShift := by
        have h1 : star dualShift * (a : ℍ) = 1 := ha1
        have h2 := congrArg (dualShift * ·) h1
        rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift,
          Quaternion.coe_one, one_mul, mul_one] at h2
        exact h2
      rw [ha_eq, hb1, mul_one] at hab
      exact Finset.disjoint_left.mp disjoint_v24_v24Dual hab dualShift_mem_v24Dual
    · have ha_eq : (a : ℍ) = -dualShift := by
        have h1 : star dualShift * (a : ℍ) = -1 := ham1
        have h2 := congrArg (dualShift * ·) h1
        rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift,
          Quaternion.coe_one, one_mul, mul_neg, mul_one] at h2
        exact h2
      have hab_eq : (a : ℍ) * (b : ℍ) = dualShift := by rw [ha_eq, hbm1]; simp
      rw [hab_eq] at hab
      exact Finset.disjoint_left.mp disjoint_v24_v24Dual hab dualShift_mem_v24Dual
  have hcosets : ∀ g : O4, g ∈ H ∨ dSO4⁻¹ * g ∈ H := by
    intro g
    rcases mem_conwaySmithGroup_iff.mp g.2 with ⟨a, b, ha, hb, hgab⟩
    rw [binaryLift_octahedralSO3] at ha hb
    rcases (mem_v48_iff ((a : ℍ) * (b : ℍ))).mp
        (mul_mem_v48 ((mem_v48Unit_iff a).mp ha) ((mem_v48Unit_iff b).mp hb)) with h24 | h24d
    · left; exact ⟨a, b, ha, hb, h24, hgab⟩
    · right
      refine ⟨d⁻¹ * a, b, v48Unit.mul_mem (v48Unit.inv_mem hd_mem) ha, hb, ?_, ?_⟩
      · change star dualShift * (a : ℍ) * (b : ℍ) ∈ v24
        rw [mul_assoc]
        exact mul_mem_v24_of_v24Dual (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) h24d
      · have hmul : ((d, op 1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ)⁻¹ * (a, op b) =
            (d⁻¹ * a, op b) := by ext <;> simp
        rw [← hmul, map_mul, map_inv, hgab]; rfl
  have hquot_equiv : (O4 ⧸ H) ≃ Bool :=
    { toFun := fun q => decide (Quotient.out q ∈ H)
      invFun := fun b => if b then QuotientGroup.mk (1 : O4) else QuotientGroup.mk dSO4
      left_inv := fun q => by
        dsimp only
        have hrep : QuotientGroup.mk (Quotient.out q) = q := QuotientGroup.out_eq' q
        by_cases h : Quotient.out q ∈ H
        · rw [decide_eq_true h]
          have h1 : QuotientGroup.mk (1 : O4) = QuotientGroup.mk (Quotient.out q) :=
            QuotientGroup.eq.mpr (by rw [inv_one, one_mul]; exact h)
          exact h1.trans hrep
        · rw [decide_eq_false h]
          have hdinv : dSO4⁻¹ * Quotient.out q ∈ H := (hcosets _).resolve_left h
          exact (QuotientGroup.eq.mpr hdinv).trans hrep
      right_inv := fun b => by
        cases b
        · dsimp
          let qd : O4 ⧸ H := QuotientGroup.mk dSO4
          have hnot : Quotient.out qd ∉ H := by
            intro hin
            have heq : QuotientGroup.mk (Quotient.out qd) =
                (QuotientGroup.mk (1 : O4) : O4 ⧸ H) :=
              QuotientGroup.eq.mpr (by rw [mul_one, Subgroup.inv_mem_iff]; exact hin)
            rw [QuotientGroup.out_eq'] at heq
            have hmem : dSO4⁻¹ * (1 : O4) ∈ H := QuotientGroup.eq.mp heq
            rw [mul_one, Subgroup.inv_mem_iff] at hmem
            exact hd_not_mem hmem
          exact decide_eq_false hnot
        · dsimp only
          let q1 : O4 ⧸ H := QuotientGroup.mk (1 : O4)
          have hin : Quotient.out q1 ∈ H := by
            have heq : QuotientGroup.mk (Quotient.out q1) = q1 := QuotientGroup.out_eq' q1
            have hmem : (Quotient.out q1)⁻¹ * (1 : O4) ∈ H := QuotientGroup.eq.mp heq
            rwa [mul_one, Subgroup.inv_mem_iff] at hmem
          exact decide_eq_true hin }
  have hquot_card : Nat.card (O4 ⧸ H) = 2 := by rw [Nat.card_congr hquot_equiv]; simp
  have hH_card : Nat.card H = Nat.card halfOctahedral4DGroup := by
    have heq : H ≃ halfOctahedral4DGroup :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, halfOctahedral4DGroup_le_conwaySmith_octahedral x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr heq
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [hquot_card, hH_card] at hlag
  have hO4 : Nat.card O4 = 1152 := card_conwaySmith_octahedral
  omega

/-- $\pm\frac{1}{2}[O \times O]$ preserves `v24`, `v24Dual`, and `edges24` (the full rotational
symmetry of a single 24-cell). -/
theorem halfOctahedral4DGroup_preserves_24cell {g : SO4} (hg : g ∈ halfOctahedral4DGroup) :
    (∀ x ∈ v24, g.1 x ∈ v24) ∧
    (∀ y ∈ v24Dual, g.1 y ∈ v24Dual) ∧
    (∀ p q : ℍ, s(p, q) ∈ edges24 ↔ s(g.1 p, g.1 q) ∈ edges24) := by
  have hv24_gen : ∀ {h : SO4}, h ∈ halfOctahedral4DGroup → ∀ x ∈ v24, h.1 x ∈ v24 := by
    intro h hh x hx
    rcases mem_halfOctahedral4DGroup_iff.mp hh with ⟨a, b, ha, _, hab, rfl⟩
    have hconj : (a : ℍ) * x * star (a : ℍ) ∈ v24 :=
      v24_normal_in_v48 ((mem_v48Unit_iff a).mp ha) hx
    have heq := mul_left_right_eq_conj_mul a b x
    simpa [heq] using mul_mem_v24 hconj hab
  have hv24 : ∀ x ∈ v24, g.1 x ∈ v24 := hv24_gen hg
  have hv24d : ∀ y ∈ v24Dual, g.1 y ∈ v24Dual := by
    intro y hy
    have h48 := (conwaySmith_octahedral_preserves_and_transitive_v48.1 _
      (halfOctahedral4DGroup_le_conwaySmith_octahedral hg) y
      ((mem_v48_iff y).mpr (Or.inr hy)))
    rcases (mem_v48_iff _).mp h48 with h24 | h24d
    · exfalso
      have hinv := hv24_gen (halfOctahedral4DGroup.inv_mem hg) _ h24
      have hsymm : (g⁻¹).1 (g.1 y) = y := by simp
      rw [hsymm] at hinv
      exact Finset.disjoint_left.mp disjoint_v24_v24Dual hinv hy
    · exact h24d
  refine ⟨hv24, hv24d, fun p q => ?_⟩
  simp only [mem_edges24_iff, LinearIsometryEquiv.inner_map_map]
  refine ⟨fun ⟨hp, hq, hip⟩ => ⟨hv24 p hp, hv24 q hq, hip⟩, fun ⟨hp, hq, hip⟩ => ⟨?_, ?_, hip⟩⟩
  · have hp' := hv24_gen (halfOctahedral4DGroup.inv_mem hg) _ hp
    have hsymm : (g⁻¹).1 (g.1 p) = p := by simp
    rwa [hsymm] at hp'
  · have hq' := hv24_gen (halfOctahedral4DGroup.inv_mem hg) _ hq
    have hsymm : (g⁻¹).1 (g.1 q) = q := by simp
    rwa [hsymm] at hq'

/-- $\pm[T \times T] \le \pm\frac{1}{2}[O \times O]$, preserves `trialityIndex` up to a constant
shift, preserves the triality-cyclic orientation on `edges24`, and preserves `v8`, `v16Plus`,
`v16Minus` individually whenever `a * b ∈ v8`. -/
theorem conwaySmith_tetrahedral_triality :
    conwaySmithGroup tetrahedralSO3 tetrahedralSO3 ≤ halfOctahedral4DGroup ∧
    (∀ (a b : unitary ℍ), a ∈ v24Unit → b ∈ v24Unit → ∀ x ∈ v24,
      trialityIndex ((a : ℍ) * x * (b : ℍ)) =
        trialityIndex (a : ℍ) + trialityIndex x + trialityIndex (b : ℍ)) ∧
    (∀ (a b : unitary ℍ), a ∈ v24Unit → b ∈ v24Unit → ∀ p ∈ v24, ∀ q ∈ v24,
      (trialityIndex q = trialityIndex p + 1 ↔
        trialityIndex ((a : ℍ) * q * (b : ℍ)) = trialityIndex ((a : ℍ) * p * (b : ℍ)) + 1)) ∧
    (∀ (a b : unitary ℍ), a ∈ v24Unit → b ∈ v24Unit → (a : ℍ) * (b : ℍ) ∈ v8 →
      (∀ x ∈ v8, (a : ℍ) * x * (b : ℍ) ∈ v8) ∧
      (∀ x ∈ v16Plus, (a : ℍ) * x * (b : ℍ) ∈ v16Plus) ∧
      (∀ x ∈ v16Minus, (a : ℍ) * x * (b : ℍ) ∈ v16Minus)) := by
  have hle : conwaySmithGroup tetrahedralSO3 tetrahedralSO3 ≤ halfOctahedral4DGroup := by
    intro g hg
    rcases mem_conwaySmithGroup_iff.mp hg with ⟨a, b, ha, hb, rfl⟩
    rw [binaryLift_tetrahedralSO3] at ha hb
    exact ⟨a, b, v24Unit_le_v48Unit ha, v24Unit_le_v48Unit hb,
      mul_mem_v24 ((mem_v24Unit_iff a).mp ha) ((mem_v24Unit_iff b).mp hb), rfl⟩
  have hti : ∀ (a b : unitary ℍ), a ∈ v24Unit → b ∈ v24Unit → ∀ x ∈ v24,
      trialityIndex ((a : ℍ) * x * (b : ℍ)) =
        trialityIndex (a : ℍ) + trialityIndex x + trialityIndex (b : ℍ) := by
    intro a b ha hb x hx
    rw [trialityIndex_mul (mul_mem_v24 ((mem_v24Unit_iff a).mp ha) hx) ((mem_v24Unit_iff b).mp hb),
      trialityIndex_mul ((mem_v24Unit_iff a).mp ha) hx]
  refine ⟨hle, hti, ?_, ?_⟩
  · intro a b ha hb p hp q hq
    rw [hti a b ha hb p hp, hti a b ha hb q hq]
    constructor <;> intro h <;> linear_combination h
  · intro a b ha hb hab8
    have hsum0 : trialityIndex (a : ℍ) + trialityIndex (b : ℍ) = 0 := by
      rw [← trialityIndex_mul ((mem_v24Unit_iff a).mp ha) ((mem_v24Unit_iff b).mp hb),
        trialityIndex_of_mem_v8 hab8]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inr hx)
      refine (mem_v8_iff_trialityIndex_eq_zero
        (mul_mem_v24 (mul_mem_v24 ((mem_v24Unit_iff a).mp ha) hx24)
          ((mem_v24Unit_iff b).mp hb))).mpr ?_
      rw [hti a b ha hb x hx24, trialityIndex_of_mem_v8 hx]
      linear_combination hsum0
    · intro x hx
      have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inl (by
        classical rw [v16_def]; exact Finset.mem_union_left _ hx))
      rw [← trialityIndex_eq_one_iff, hti a b ha hb x hx24, trialityIndex_eq_one_iff.mpr hx]
      linear_combination hsum0
    · intro x hx
      have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inl (by
        classical rw [v16_def]; exact Finset.mem_union_right _ hx))
      rw [← trialityIndex_eq_two_iff, hti a b ha hb x hx24, trialityIndex_eq_two_iff.mpr hx]
      linear_combination hsum0

/-- The group $\pm\frac{1}{6}[O \times O] \le \mathrm{SO}(4)$ of order $192$, consisting of
elements $x \mapsto a x b$ with $a, b \in O^*$ and $a b \in V_8$. -/
noncomputable def sixthOctahedral4DGroup : Subgroup SO4 where
  carrier := {g | ∃ (a b : unitary ℍ), a ∈ v48Unit ∧ b ∈ v48Unit ∧
    (a : ℍ) * (b : ℍ) ∈ v8 ∧ bimulSO4 (a, op b) = g}
  one_mem' := ⟨1, 1, v48Unit.one_mem, v48Unit.one_mem, by simp [one_mem_v8],
    map_one bimulSO4⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    rcases h₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩
    refine ⟨a₁ * a₂, b₂ * b₁, v48Unit.mul_mem ha₁ ha₂, v48Unit.mul_mem hb₂ hb₁, ?_, ?_⟩
    · have hconj : (a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * star (a₁ : ℍ) ∈ v8 :=
        v8_normal_in_v48 ((mem_v48Unit_iff a₁).mp ha₁) hab₂
      have heq : ((a₁ * a₂ : unitary ℍ) : ℍ) * ((b₂ * b₁ : unitary ℍ) : ℍ) =
          ((a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * star (a₁ : ℍ)) * ((a₁ : ℍ) * (b₁ : ℍ)) := by
        calc
          ((a₁ * a₂ : unitary ℍ) : ℍ) * ((b₂ * b₁ : unitary ℍ) : ℍ)
              = (a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * (star (a₁ : ℍ) * (a₁ : ℍ)) * (b₁ : ℍ) := by
                  rw [Unitary.star_mul_self_of_mem a₁.2]; simp [mul_assoc]
          _ = ((a₁ : ℍ) * ((a₂ : ℍ) * (b₂ : ℍ)) * star (a₁ : ℍ)) * ((a₁ : ℍ) * (b₁ : ℍ)) := by
                  simp only [mul_assoc]
      rw [heq]
      exact mul_mem_v8 hconj hab₁
    · have hprod : (a₁, op b₁) * (a₂, op b₂) = (a₁ * a₂, op (b₂ * b₁)) := by
        ext <;> simp [op_mul]
      rw [← hprod, map_mul]
  inv_mem' {g} hg := by
    rcases hg with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a⁻¹, b⁻¹, v48Unit.inv_mem ha, v48Unit.inv_mem hb, ?_, ?_⟩
    · have hconj : star (a : ℍ) * ((a : ℍ) * (b : ℍ)) * (a : ℍ) ∈ v8 := by
        simpa using v8_normal_in_v48 (star_mem_v48_iff.mpr ((mem_v48Unit_iff a).mp ha)) hab
      have hba : (b : ℍ) * (a : ℍ) ∈ v8 := by
        have heq : star (a : ℍ) * ((a : ℍ) * (b : ℍ)) * (a : ℍ) = (b : ℍ) * (a : ℍ) := by
          rw [← mul_assoc (star (a : ℍ)), Unitary.star_mul_self_of_mem a.2, one_mul]
        rwa [heq] at hconj
      have heq' : ((a⁻¹ : unitary ℍ) : ℍ) * ((b⁻¹ : unitary ℍ) : ℍ) = star ((b : ℍ) * (a : ℍ)) := by
        rw [coe_inv_unitary, coe_inv_unitary, star_mul]
      rw [heq', star_mem_v8_iff]
      exact hba
    · have hinv : (a, op b)⁻¹ = (a⁻¹, op b⁻¹) := by ext <;> simp
      rw [← hinv, map_inv]

@[simp, grind =] theorem mem_sixthOctahedral4DGroup_iff {g : SO4} :
    g ∈ sixthOctahedral4DGroup ↔
      ∃ (a b : unitary ℍ), a ∈ v48Unit ∧ b ∈ v48Unit ∧
        (a : ℍ) * (b : ℍ) ∈ v8 ∧ bimulSO4 (a, op b) = g := by
  rfl

theorem sixthOctahedral4DGroup_le_halfOctahedral4DGroup :
    sixthOctahedral4DGroup ≤ halfOctahedral4DGroup := by
  intro g hg
  rcases mem_sixthOctahedral4DGroup_iff.mp hg with ⟨a, b, ha, hb, hab8, rfl⟩
  exact ⟨a, b, ha, hb, (mem_v24_iff _).mpr (Or.inr hab8), rfl⟩

/-- $\pm\frac{1}{6}[O \times O]$ is precisely the subgroup of $\pm\frac{1}{2}[O \times O]$
stabilizing `v8` (the 16-cell), and has index $3$ and cardinality $192$. -/
theorem mem_sixthOctahedral4DGroup_iff_stabilizes_v8 {g : SO4} :
    g ∈ sixthOctahedral4DGroup ↔ g ∈ halfOctahedral4DGroup ∧ ∀ x ∈ v8, g.1 x ∈ v8 := by
  constructor
  · intro hg
    refine ⟨sixthOctahedral4DGroup_le_halfOctahedral4DGroup hg, ?_⟩
    rcases mem_sixthOctahedral4DGroup_iff.mp hg with ⟨a, b, ha, _, hab8, rfl⟩
    intro x hx
    have hconj : (a : ℍ) * x * star (a : ℍ) ∈ v8 :=
      v8_normal_in_v48 ((mem_v48Unit_iff a).mp ha) hx
    have heq := mul_left_right_eq_conj_mul a b x
    simpa [heq] using mul_mem_v8 hconj hab8
  · rintro ⟨hg, hv8⟩
    rcases mem_halfOctahedral4DGroup_iff.mp hg with ⟨a, b, ha, hb, _, rfl⟩
    have hab8 : (a : ℍ) * (b : ℍ) ∈ v8 := by
      simpa using hv8 1 one_mem_v8
    exact ⟨a, b, ha, hb, hab8, rfl⟩

theorem card_sixthOctahedral4DGroup :
    Nat.card sixthOctahedral4DGroup = 192 := by
  classical
  let H2 := halfOctahedral4DGroup
  let H6 : Subgroup H2 := sixthOctahedral4DGroup.subgroupOf H2
  let om : unitary ℍ := ⟨omegaQuat, (mem_unitary_quaternion_iff omegaQuat).mpr norm_omegaQuat⟩
  have hom24 : om ∈ v24Unit := (mem_v24Unit_iff om).mpr omegaQuat_mem_v24
  have hom_mem : om ∈ v48Unit := v24Unit_le_v48Unit hom24
  let omSO4 : H2 := ⟨bimulSO4 (om, op 1),
    ⟨om, 1, hom_mem, v48Unit.one_mem, by rw [Submonoid.coe_one, mul_one]; exact omegaQuat_mem_v24,
      rfl⟩⟩
  have coe_om_pow (k : ℕ) : ((om ^ k : unitary ℍ) : ℍ) = omegaQuat ^ k := by
    induction k with
    | zero => rfl
    | succ m ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]
  have coe_om_inv_pow (k : ℕ) : ((om⁻¹ ^ k : unitary ℍ) : ℍ) = (star omegaQuat) ^ k := by
    induction k with
    | zero => rfl
    | succ m ih => rw [pow_succ, Submonoid.coe_mul, ih, pow_succ]; rfl
  have hpow_om (k : ℕ) : (omSO4 ^ k : H2).1 = bimulSO4 (om ^ k, op 1) := by
    induction k with
    | zero =>
        rw [pow_zero, OneMemClass.coe_one, pow_zero]
        exact (map_one bimulSO4).symm
    | succ m ih =>
        rw [pow_succ, Subgroup.coe_mul, ih]
        have hmul : ((om ^ m, op 1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ) * (om, op 1) =
            (om ^ (m + 1), op 1) := by ext <;> simp [pow_succ]
        rw [← hmul, map_mul]
  have hpow_ti (k : ℕ) : trialityIndex (omegaQuat ^ k) = (k : ZMod 3) := by
    induction k with
    | zero => simp
    | succ m ih =>
        have hmem_m : omegaQuat ^ m ∈ v24 := (mem_v24Unit_iff _).mp (v24Unit.pow_mem hom24 m)
        rw [pow_succ, trialityIndex_mul hmem_m omegaQuat_mem_v24, ih, trialityIndex_omegaQuat,
          Nat.cast_succ]
  have hs_ti (k : ℕ) : trialityIndex ((star omegaQuat) ^ k) = -(k : ZMod 3) := by
    rw [← star_pow, trialityIndex_star, hpow_ti]
  have hcosets : ∀ g : H2, ∃ i : Fin 3, (omSO4 ^ (i : ℕ))⁻¹ * g ∈ H6 := by
    intro g
    rcases mem_halfOctahedral4DGroup_iff.mp g.2 with ⟨a, b, ha, hb, hab24, hgab⟩
    have hsub (k : ℕ) (hk : trialityIndex ((a : ℍ) * (b : ℍ)) = (k : ZMod 3)) :
        (omSO4 ^ k)⁻¹ * g ∈ H6 := by
      refine ⟨om⁻¹ ^ k * a, b,
        v48Unit.mul_mem (v48Unit.pow_mem (v48Unit.inv_mem hom_mem) k) ha, hb, ?_, ?_⟩
      · have hmem_sk : (star omegaQuat) ^ k ∈ v24 :=
          (mem_v24Unit_iff _).mp (v24Unit.pow_mem (v24Unit.inv_mem hom24) k)
        have hprod24 : (star omegaQuat) ^ k * ((a : ℍ) * (b : ℍ)) ∈ v24 :=
          mul_mem_v24 hmem_sk hab24
        have heq_prod : ((om⁻¹ ^ k * a : unitary ℍ) : ℍ) * (b : ℍ) =
            (star omegaQuat) ^ k * ((a : ℍ) * (b : ℍ)) := by
          rw [Submonoid.coe_mul, coe_om_inv_pow, mul_assoc]
        rw [heq_prod]
        refine (mem_v8_iff_trialityIndex_eq_zero hprod24).mpr ?_
        rw [trialityIndex_mul hmem_sk hab24, hs_ti, hk, neg_add_cancel]
      · apply Subtype.ext
        rw [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, hpow_om, ← hgab]
        have hmul : ((om ^ k, op 1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ)⁻¹ * (a, op b) =
            (om⁻¹ ^ k * a, op b) := by ext <;> simp
        rw [← hmul, map_mul, map_inv]
    generalize hidx : trialityIndex ((a : ℍ) * (b : ℍ)) = idx
    fin_cases idx
    · exact ⟨0, hsub 0 hidx⟩
    · exact ⟨1, hsub 1 hidx⟩
    · exact ⟨2, hsub 2 hidx⟩
  have hdisj {i j : Fin 3} (hij : (omSO4 ^ (i : ℕ))⁻¹ * omSO4 ^ (j : ℕ) ∈ H6) : i = j := by
    rcases mem_sixthOctahedral4DGroup_iff.mp hij with ⟨a, b, _, _, hab8, heq⟩
    have h1 : bimulSO4 ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ) * a⁻¹, op b⁻¹) = 1 := by
      have hlhs : ((omSO4 ^ (i : ℕ))⁻¹ * omSO4 ^ (j : ℕ) : H2).1 =
          bimulSO4 ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ), op 1) := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, hpow_om, hpow_om]
        have hmul : ((om ^ (i : ℕ), op 1) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ)⁻¹ *
            (om ^ (j : ℕ), op 1) = ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ), op 1) := by ext <;> simp
        rw [← hmul, map_mul, map_inv]
      have hcomb :
          bimulSO4 ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ), op 1) * (bimulSO4 (a, op b))⁻¹ = 1 := by
        rw [← hlhs, heq]
        exact mul_inv_cancel (H2.subtype ((omSO4 ^ (i : ℕ))⁻¹ * omSO4 ^ (j : ℕ)))
      have hmul2 : ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ), op 1) *
          ((a, op b) : unitary ℍ × (unitary ℍ)ᵐᵒᵖ)⁻¹ =
          ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ) * a⁻¹, op b⁻¹) := by ext <;> simp
      rwa [← hmul2, map_mul, map_inv]
    have hab_eq : (a : ℍ) * (b : ℍ) = (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) := by
      rcases (bimulSO4_eq_one_iff ((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ) * a⁻¹) b⁻¹).mp h1 with
        ⟨ha1, hb1⟩ | ⟨ham1, hbm1⟩
      · have hb_eq : (b : ℍ) = 1 := by
          have := congrArg star hb1; simpa [coe_inv_unitary] using this
        have ha1' : (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) * star (a : ℍ) = 1 := by
          have hcoe : (((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ) * a⁻¹ : unitary ℍ) : ℍ) =
              (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) * star (a : ℍ) := by
            rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_unitary, coe_inv_unitary,
              coe_om_pow, coe_om_pow, star_pow]
          rwa [hcoe] at ha1
        have ha_eq : (a : ℍ) = (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) := by
          calc
            (a : ℍ) = ((star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) * star (a : ℍ)) *
                (a : ℍ) := by rw [ha1', one_mul]
            _ = (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) := by
                rw [mul_assoc, Unitary.star_mul_self_of_mem a.2, mul_one]
        rw [ha_eq, hb_eq, mul_one]
      · have hb_eq : (b : ℍ) = -1 := by
          have := congrArg star hbm1; simpa [coe_inv_unitary] using this
        have ham1' : (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) * star (a : ℍ) = -1 := by
          have hcoe : (((om ^ (i : ℕ))⁻¹ * om ^ (j : ℕ) * a⁻¹ : unitary ℍ) : ℍ) =
              (star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) * star (a : ℍ) := by
            rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_unitary, coe_inv_unitary,
              coe_om_pow, coe_om_pow, star_pow]
          rwa [hcoe] at ham1
        have ha_eq : (a : ℍ) = -((star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ)) := by
          calc
            (a : ℍ) = ((star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ) * star (a : ℍ)) *
                (-(a : ℍ)) := by rw [ham1']; simp
            _ = -((star omegaQuat) ^ (i : ℕ) * omegaQuat ^ (j : ℕ)) := by
                rw [mul_neg, mul_assoc, Unitary.star_mul_self_of_mem a.2, mul_one]
        rw [ha_eq, hb_eq, neg_mul_neg, mul_one]
    rw [hab_eq] at hab8
    have h0 := trialityIndex_of_mem_v8 hab8
    have hmem_si : (star omegaQuat) ^ (i : ℕ) ∈ v24 :=
      (mem_v24Unit_iff _).mp (v24Unit.pow_mem (v24Unit.inv_mem hom24) _)
    have hmem_oj : omegaQuat ^ (j : ℕ) ∈ v24 :=
      (mem_v24Unit_iff _).mp (v24Unit.pow_mem hom24 _)
    rw [trialityIndex_mul hmem_si hmem_oj, hs_ti, hpow_ti] at h0
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq] at h0 ⊢ <;>
      exact False.elim (by revert h0; decide)
  let f : Fin 3 → H2 ⧸ H6 := fun i => QuotientGroup.mk (omSO4 ^ (i : ℕ))
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij => hdisj (QuotientGroup.eq.mp hij), fun q => ?_⟩
    have hrep : QuotientGroup.mk (Quotient.out q) = q := QuotientGroup.out_eq' q
    obtain ⟨i, hi⟩ := hcosets (Quotient.out q)
    exact ⟨i, (QuotientGroup.eq.mpr hi).trans hrep⟩
  have hquot_card : Nat.card (H2 ⧸ H6) = 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]; simp
  have hH6_card : Nat.card H6 = Nat.card sixthOctahedral4DGroup := by
    have heq : H6 ≃ sixthOctahedral4DGroup :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, sixthOctahedral4DGroup_le_halfOctahedral4DGroup x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr heq
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H6
  rw [hquot_card, hH6_card] at hlag
  have hH2 : Nat.card H2 = 576 := card_halfOctahedral4DGroup
  omega

/-- $\pm\frac{1}{6}[O \times O]$ preserves the 16-cell `v8`, the dual tesseract `v16`, the
three-16-cell partition `v24 = v8 ⊔ v16Plus ⊔ v16Minus`, and the three-tesseract compound
`{tesseract0, tesseract1, tesseract2}`. -/
theorem sixthOctahedral4DGroup_preserves_16cell_and_compounds {g : SO4}
    (hg : g ∈ sixthOctahedral4DGroup) :
    (∀ x ∈ v8, g.1 x ∈ v8) ∧
    (∀ x ∈ v16, g.1 x ∈ v16) ∧
    ((∀ x ∈ v16Plus, g.1 x ∈ v16Plus) ∧ (∀ x ∈ v16Minus, g.1 x ∈ v16Minus) ∨
      (∀ x ∈ v16Plus, g.1 x ∈ v16Minus) ∧ (∀ x ∈ v16Minus, g.1 x ∈ v16Plus)) ∧
    ((∀ x ∈ tesseract1, g.1 x ∈ tesseract1) ∧ (∀ x ∈ tesseract2, g.1 x ∈ tesseract2) ∨
      (∀ x ∈ tesseract1, g.1 x ∈ tesseract2) ∧ (∀ x ∈ tesseract2, g.1 x ∈ tesseract1)) := by
  have h8 : ∀ x ∈ v8, g.1 x ∈ v8 := (mem_sixthOctahedral4DGroup_iff_stabilizes_v8.mp hg).2
  have h24 : ∀ x ∈ v24, g.1 x ∈ v24 :=
    (halfOctahedral4DGroup_preserves_24cell (sixthOctahedral4DGroup_le_halfOctahedral4DGroup hg)).1
  have h16 : ∀ x ∈ v16, g.1 x ∈ v16 := by
    intro x hx
    have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inl hx)
    rcases (mem_v24_iff _).mp (h24 x hx24) with h16' | h8'
    · exact h16'
    · exfalso
      have hinv := (mem_sixthOctahedral4DGroup_iff_stabilizes_v8.mp
        (sixthOctahedral4DGroup.inv_mem hg)).2 _ h8'
      have hsymm : (g⁻¹).1 (g.1 x) = x := by simp
      rw [hsymm] at hinv
      exact Finset.disjoint_left.mp disjoint_v16_v8 hx hinv
  rcases mem_sixthOctahedral4DGroup_iff.mp hg with ⟨a, b, ha, hb, hab8, rfl⟩
  have hpm :
      (∀ x ∈ v16Plus, ((bimulSO4 (a, op b) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x ∈ v16Plus) ∧
      (∀ x ∈ v16Minus, ((bimulSO4 (a, op b) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x ∈ v16Minus) ∨
      (∀ x ∈ v16Plus, ((bimulSO4 (a, op b) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x ∈ v16Minus) ∧
      (∀ x ∈ v16Minus, ((bimulSO4 (a, op b) : SO4) : ℍ ≃ₗᵢ[ℝ] ℍ) x ∈ v16Plus) := by
    rcases (mem_v48_iff (a : ℍ)).mp ((mem_v48Unit_iff a).mp ha) with ha24 | had
    · left
      have hb24 : (b : ℍ) ∈ v24 := by
        have hinv := star_mem_v24_iff.mpr ha24
        simpa [← mul_assoc, Quaternion.star_mul_self, normSq_coe_unitary] using
          mul_mem_v24 hinv ((mem_v24_iff _).mpr (Or.inr hab8))
      simpa only [coe_bimulSO4_apply] using
        (conwaySmith_tetrahedral_triality.2.2.2 a b
          ((mem_v24Unit_iff a).mpr ha24) ((mem_v24Unit_iff b).mpr hb24) hab8).2
    · right
      have htri_conj (x : ℍ) (hx : x ∈ v24) :
          trialityIndex ((a : ℍ) * x * (b : ℍ)) = -trialityIndex x := by
        have hconj := conj_v24Dual_mem_v24_and_trialityIndex had hx
        have heq : (a : ℍ) * x * (b : ℍ) =
            ((a : ℍ) * x * star (a : ℍ)) * ((a : ℍ) * (b : ℍ)) := by
          calc
            (a : ℍ) * x * (b : ℍ)
                = (a : ℍ) * x * (star (a : ℍ) * (a : ℍ)) * (b : ℍ) := by
                    rw [Unitary.star_mul_self_of_mem a.2, mul_one]
            _ = ((a : ℍ) * x * star (a : ℍ)) * ((a : ℍ) * (b : ℍ)) := by simp only [mul_assoc]
        rw [heq, trialityIndex_mul hconj.1 ((mem_v24_iff _).mpr (Or.inr hab8)), hconj.2,
          trialityIndex_of_mem_v8 hab8, add_zero]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inl (by
          classical rw [v16_def]; exact Finset.mem_union_left _ hx))
        rw [coe_bimulSO4_apply, ← trialityIndex_eq_two_iff, htri_conj x hx24,
          trialityIndex_eq_one_iff.mpr hx]
        decide
      · have hx24 : x ∈ v24 := (mem_v24_iff x).mpr (Or.inl (by
          classical rw [v16_def]; exact Finset.mem_union_right _ hx))
        rw [coe_bimulSO4_apply, ← trialityIndex_eq_one_iff, htri_conj x hx24,
          trialityIndex_eq_two_iff.mpr hx]
        decide
  refine ⟨h8, h16, hpm, ?_⟩
  rcases hpm with ⟨hP, hM⟩ | ⟨hPM, hMP⟩
  · left
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · classical
      rw [tesseract1_def, Finset.mem_union] at hx ⊢
      exact hx.elim (fun hx8 => Or.inl (h8 x hx8)) (fun hxP => Or.inr (hP x hxP))
    · classical
      rw [tesseract2_def, Finset.mem_union] at hx ⊢
      exact hx.elim (fun hx8 => Or.inl (h8 x hx8)) (fun hxM => Or.inr (hM x hxM))
  · right
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · classical
      rw [tesseract1_def, Finset.mem_union] at hx
      rw [tesseract2_def, Finset.mem_union]
      exact hx.elim (fun hx8 => Or.inl (h8 x hx8)) (fun hxP => Or.inr (hPM x hxP))
    · classical
      rw [tesseract2_def, Finset.mem_union] at hx
      rw [tesseract1_def, Finset.mem_union]
      exact hx.elim (fun hx8 => Or.inl (h8 x hx8)) (fun hxM => Or.inr (hMP x hxM))

/-! ### Cyclic Groups $C_n$ and Tubing Models $\pm[C_2 \times C_{11}]$ and $\pm[T \times C_6]$ -/

/-- The cyclic 3D rotation subgroup $C_n \le \mathrm{SO}(3)$ of order `n` generated by a $2\pi / n$
rotation about a unit imaginary axis `u`. -/
noncomputable def cyclicSO3Axis (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (n : ℕ) :
    Subgroup SO3 :=
  Subgroup.zpowers (quatToSO3 (railQuat u hu_re hu_norm (Real.pi / n)))

/-- The standard cyclic 3D rotation subgroup $C_n \le \mathrm{SO}(3)$ about the
$\mathbf{i}$-axis. -/
noncomputable def cyclicSO3 (n : ℕ) : Subgroup SO3 :=
  cyclicSO3Axis qi re_qi norm_qi n

theorem cyclicSO3Axis_def (u : ℍ) (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1) (n : ℕ) :
    cyclicSO3Axis u hu_re hu_norm n =
      Subgroup.zpowers (quatToSO3 (railQuat u hu_re hu_norm (Real.pi / n))) := by rfl

theorem cyclicSO3_def (n : ℕ) : cyclicSO3 n = cyclicSO3Axis qi re_qi norm_qi n := by rfl

@[simp, grind =] theorem card_cyclicSO3Axis {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    Nat.card (cyclicSO3Axis u hu_re hu_norm n) = n := by
  rw [cyclicSO3Axis_def, Nat.card_zpowers]
  set r := railQuat u hu_re hu_norm (Real.pi / n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hr_pow_n : r ^ n = -1 := by
    rw [← railQuat_natMul, mul_div_cancel₀ _ hn_ne, railQuat_pi]
  have hpow_n : (quatToSO3 r) ^ n = 1 := by
    rw [← map_pow, hr_pow_n]
    exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
  have hmin : ∀ m : ℕ, 0 < m → m < n → (quatToSO3 r) ^ m ≠ 1 := by
    intro m hm0 hmn h1
    rw [← map_pow, quatToSO3_eq_one_iff] at h1
    have hm_coe : ((r ^ m : unitary ℍ) : ℍ) =
        (railQuat u hu_re hu_norm (m * (Real.pi / n)) : ℍ) := by
      rw [railQuat_natMul]
    have hre : Real.cos ((m : ℝ) * (Real.pi / n)) = 1 ∨
        Real.cos ((m : ℝ) * (Real.pi / n)) = -1 := by
      rcases h1 with h | h <;> [left; right] <;>
        · have hc := congrArg (fun q : ℍ => q.re) (hm_coe.symm.trans h)
          rw [re_railQuat] at hc
          simpa using hc
    have h0_lt : 0 < (m : ℝ) * (Real.pi / n) := by positivity
    have h_lt_pi : (m : ℝ) * (Real.pi / n) < Real.pi := by
      rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hn)]
      have hm_lt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos ((m : ℝ) * (Real.pi / n)) < 1 := by
      have hle : Real.cos ((m : ℝ) * (Real.pi / n)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt h0_lt, le_of_lt h_lt_pi⟩ h0_lt
      simpa using hle
    have hcos_gt : -1 < Real.cos ((m : ℝ) * (Real.pi / n)) := by
      have hlt : Real.cos Real.pi < Real.cos ((m : ℝ) * (Real.pi / n)) :=
        Real.strictAntiOn_cos ⟨le_of_lt h0_lt, le_of_lt h_lt_pi⟩
          ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩ h_lt_pi
      simpa using hlt
    rcases hre with h | h <;> linarith
  exact (orderOf_eq_iff hn).mpr ⟨hpow_n, fun m hm hpos => hmin m hpos hm⟩

@[simp, grind =] theorem card_cyclicSO3 {n : ℕ} (hn : 0 < n) :
    Nat.card (cyclicSO3 n) = n :=
  card_cyclicSO3Axis re_qi norm_qi hn

/-- The binary lift $C_n^* \le \mathrm{unitary}(\mathbb{H})$ is the cyclic group of order $2n$
generated by `railQuat u hu_re hu_norm (π / n)`. -/
theorem binaryLift_cyclicSO3Axis_eq_zpowers {u : ℍ} (hu_re : u.re = 0) (hu_norm : ‖u‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    binaryLift (cyclicSO3Axis u hu_re hu_norm n) =
      Subgroup.zpowers (railQuat u hu_re hu_norm (Real.pi / n)) := by
  set r := railQuat u hu_re hu_norm (Real.pi / n)
  have hsub : Subgroup.zpowers r ≤ binaryLift (cyclicSO3Axis u hu_re hu_norm n) := by
    rw [Subgroup.zpowers_le, mem_binaryLift_iff]
    exact Subgroup.mem_zpowers (quatToSO3 r)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hr_pow_n : r ^ n = -1 := by
    rw [← railQuat_natMul, mul_div_cancel₀ _ hn_ne, railQuat_pi]
  have hr_pow_2n : r ^ (2 * n) = 1 := by
    rw [mul_comm 2 n, pow_mul, hr_pow_n, neg_one_sq]
  have hmin : ∀ m : ℕ, 0 < m → m < 2 * n → r ^ m ≠ 1 := by
    intro m hm0 hm2n hm1
    have hre : Real.cos ((m : ℝ) * (Real.pi / n)) = 1 := by
      have hc := congrArg (fun q : ℍ => q.re) (congrArg Subtype.val hm1)
      rw [← railQuat_natMul, re_railQuat] at hc
      simpa using hc
    have h0_lt : 0 < (m : ℝ) * (Real.pi / n) := by positivity
    rcases le_or_gt (m : ℝ) n with hmn | hmn
    · have hle_pi : (m : ℝ) * (Real.pi / n) ≤ Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [Real.pi_pos]
      have hlt : Real.cos ((m : ℝ) * (Real.pi / n)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt h0_lt, hle_pi⟩ h0_lt
      simp only [Real.cos_zero] at hlt
      linarith
    · have hgt_pi : Real.pi < (m : ℝ) * (Real.pi / n) := by
        rw [mul_div_assoc', lt_div_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [Real.pi_pos]
      have h_lt_2pi : (m : ℝ) * (Real.pi / n) < 2 * Real.pi := by
        rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hn)]
        have hm_lt : (m : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hm2n
        push_cast at hm_lt
        nlinarith [Real.pi_pos]
      have hneg_lt : Real.cos (2 * Real.pi - (m : ℝ) * (Real.pi / n)) =
          Real.cos ((m : ℝ) * (Real.pi / n)) := by
        rw [Real.cos_two_pi_sub]
      have hd0 : 0 < 2 * Real.pi - (m : ℝ) * (Real.pi / n) := by linarith
      have hdpi : 2 * Real.pi - (m : ℝ) * (Real.pi / n) < Real.pi := by linarith
      have hlt : Real.cos (2 * Real.pi - (m : ℝ) * (Real.pi / n)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hd0, le_of_lt hdpi⟩ hd0
      simp only [Real.cos_zero] at hlt
      linarith
  have hord : orderOf r = 2 * n := (orderOf_eq_iff (by omega)).mpr
    ⟨hr_pow_2n, fun m hm hpos => hmin m hpos hm⟩
  have hcard_z : Nat.card (Subgroup.zpowers r) = 2 * n := by
    rw [Nat.card_zpowers, hord]
  have hcard_b : Nat.card (binaryLift (cyclicSO3Axis u hu_re hu_norm n)) = 2 * n := by
    rw [card_binaryLift, card_cyclicSO3Axis hu_re hu_norm hn]
  have hfin : Finite (binaryLift (cyclicSO3Axis u hu_re hu_norm n)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_b]; omega)
  exact (Subgroup.eq_of_le_of_card_ge hsub (by rw [hcard_b, hcard_z])).symm

/-- Cardinality of $\pm[C_2 \times C_{11}]$ (Figure 7, left) is $44$. -/
theorem card_conwaySmith_cyclic_2_11 :
    Nat.card (conwaySmithGroup (cyclicSO3 2) (cyclicSO3 11)) = 44 := by
  rw [card_conwaySmithGroup, card_cyclicSO3 (by decide), card_cyclicSO3 (by decide)]

/-- Cardinality of $\pm[T \times C_6]$ (Figure 7, middle) is $144$ for any unit imaginary axis
`u`. -/
theorem card_conwaySmith_tetrahedral_cyclic6 {u : ℍ} (hu_re : u.re = 0)
    (hu_norm : ‖u‖ = 1) :
    Nat.card (conwaySmithGroup tetrahedralSO3 (cyclicSO3Axis u hu_re hu_norm 6)) = 144 := by
  rw [card_conwaySmithGroup, card_tetrahedralSO3, card_cyclicSO3Axis hu_re hu_norm (by decide)]

/-- Action of $\pm[T \times C_6]$ along the $\mathbf{i}$-axis Hopf right-multiplication rail
$\zeta = \mathrm{railQuat}\ \mathbf{i}\ (\pi/6)$:
1. $\zeta^3 = \mathbf{i} \in V_8$, so sliding the 16-cell `v8` along the right rail yields three
   congruent 16-cells `v8.image (· * (ζ ^ k : ℍ))` (`k : Fin 3`, periodic mod 3) and together
   with `v16Plus.image (· * (ζ ^ k : ℍ))` six congruent 16-cells (`48` vertices) lying on four
   12-vertex Hopf rails;
2. The full 144-element group $\pm[T \times C_6]$ preserves the 72-vertex union
   $\bigcup_{k \in \mathrm{Fin}\ 3} V_{24} \cdot \zeta^k$ of all nine congruent 16-cells
   $\omega^j \cdot V_8 \cdot \zeta^k$. -/
theorem conwaySmith_tetrahedral_cyclic6_rails :
    let zeta : unitary ℍ := railQuat qi re_qi norm_qi (Real.pi / 6)
    ((zeta ^ 3 : unitary ℍ) : ℍ) = qi ∧
    (∀ k : ℕ, ((by classical exact v8.image (fun x => x * ((zeta ^ (k + 3) : unitary ℍ) : ℍ))) :
        Finset ℍ) =
      ((by classical exact v8.image (fun x => x * ((zeta ^ k : unitary ℍ) : ℍ))) : Finset ℍ)) ∧
    (∀ g ∈ conwaySmithGroup tetrahedralSO3 (cyclicSO3 6),
      ∀ x ∈ (by classical exact ((Finset.univ : Finset (Fin 3)).biUnion fun k =>
        v24.image (fun y => y * ((zeta ^ (k : ℕ) : unitary ℍ) : ℍ))) : Finset ℍ),
        g.1 x ∈ (by classical exact ((Finset.univ : Finset (Fin 3)).biUnion fun k =>
          v24.image (fun y => y * ((zeta ^ (k : ℕ) : unitary ℍ) : ℍ))) : Finset ℍ)) := by
  classical
  let zeta : unitary ℍ := railQuat qi re_qi norm_qi (Real.pi / 6)
  have hzeta3 : ((zeta ^ 3 : unitary ℍ) : ℍ) = qi := by
    have h3 : (zeta ^ 3 : unitary ℍ) = railQuat qi re_qi norm_qi (Real.pi / 2) := by
      rw [← railQuat_natMul]; congr 1; push_cast; ring
    rw [h3, coe_railQuat, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hzeta12 : zeta ^ 12 = 1 := by
    rw [← railQuat_natMul,
      show ((12 : ℕ) : ℝ) * (Real.pi / 6) = 2 * Real.pi by push_cast; ring, railQuat_two_pi]
  have hperiod : ∀ k : ℕ, (v8.image (fun x => x * ((zeta ^ (k + 3) : unitary ℍ) : ℍ))) =
      (v8.image (fun x => x * ((zeta ^ k : unitary ℍ) : ℍ))) := by
    intro k
    ext y
    simp only [Finset.mem_image]
    have hpow : ((zeta ^ (k + 3) : unitary ℍ) : ℍ) = qi * ((zeta ^ k : unitary ℍ) : ℍ) := by
      rw [show k + 3 = 3 + k by omega, pow_add, Submonoid.coe_mul, hzeta3]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u * qi, mul_mem_v8 hu qi_mem_v8, ?_⟩
      rw [hpow, mul_assoc]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u * (-qi), mul_mem_v8 hu neg_qi_mem_v8, ?_⟩
      rw [hpow, ← mul_assoc, mul_assoc u, neg_mul, qi_mul_qi, neg_neg, mul_one]
  have hcomm_v8 (u : ℍ) (hu : u ∈ v8) :
      ∃ u' ∈ v8, (zeta : ℍ) * u = u' * (zeta : ℍ) ∨
        (zeta : ℍ) * u = u' * ((zeta ^ 2 : unitary ℍ) : ℍ) := by
    have hstar_zeta : star (zeta : ℍ) = (-qi) * ((zeta ^ 2 : unitary ℍ) : ℍ) := by
      have hs11 : star (zeta : ℍ) = ((zeta ^ 11 : unitary ℍ) : ℍ) := by
        have h1 : zeta * zeta ^ 11 = 1 := by rw [← pow_succ', hzeta12]
        have hinv : zeta⁻¹ = zeta ^ 11 := inv_eq_of_mul_eq_one_right h1
        rw [← coe_inv_unitary, hinv]
      have h9 : ((zeta ^ 9 : unitary ℍ) : ℍ) = -qi := by
        rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, pow_three, Submonoid.coe_mul,
          Submonoid.coe_mul, hzeta3, qi_mul_qi, mul_neg_one]
      rw [hs11, show (11 : ℕ) = 9 + 2 by rfl, pow_add, Submonoid.coe_mul, h9]
    have hanti_j : (zeta : ℍ) * qj = qj * star (zeta : ℍ) := by
      ext <;> simp [zeta, coe_railQuat]
    have hanti_k : (zeta : ℍ) * qk = qk * star (zeta : ℍ) := by
      ext <;> simp [zeta, coe_railQuat]
    rcases (mem_v8_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, one_mem_v8, Or.inl (by simp)⟩
    · exact ⟨-1, neg_one_mem_v8, Or.inl (by simp)⟩
    · exact ⟨qi, qi_mem_v8, Or.inl (by
        simp only [zeta, coe_railQuat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one])⟩
    · refine ⟨-qi, neg_qi_mem_v8, Or.inl ?_⟩
      rw [neg_mul, mul_neg]
      congr 1
      simp only [zeta, coe_railQuat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
    · refine ⟨qj * (-qi), mul_mem_v8 qj_mem_v8 neg_qi_mem_v8, Or.inr ?_⟩
      rw [hanti_j, hstar_zeta, mul_assoc]
    · refine ⟨(-qj) * (-qi), mul_mem_v8 neg_qj_mem_v8 neg_qi_mem_v8, Or.inr ?_⟩
      rw [mul_neg, hanti_j, hstar_zeta]
      simp only [mul_assoc, neg_mul, mul_neg, neg_neg]
    · refine ⟨qk * (-qi), mul_mem_v8 qk_mem_v8 neg_qi_mem_v8, Or.inr ?_⟩
      rw [hanti_k, hstar_zeta, mul_assoc]
    · refine ⟨(-qk) * (-qi), mul_mem_v8 neg_qk_mem_v8 neg_qi_mem_v8, Or.inr ?_⟩
      rw [mul_neg, hanti_k, hstar_zeta]
      simp only [mul_assoc, neg_mul, mul_neg, neg_neg]
  have hcomm_pow (r : ℕ) (u : ℍ) (hu : u ∈ v8) :
      ∃ (u' : ℍ) (s : Fin 3), u' ∈ v8 ∧
        ((zeta ^ r : unitary ℍ) : ℍ) * u = u' * ((zeta ^ (s : ℕ) : unitary ℍ) : ℍ) := by
    induction r generalizing u with
    | zero => exact ⟨u, 0, hu, by simp⟩
    | succ m ih =>
        obtain ⟨u₁, s₁, hu₁, hstep⟩ := ih u hu
        have hpow_succ : ((zeta ^ (m + 1) : unitary ℍ) : ℍ) * u =
            (zeta : ℍ) * (((zeta ^ m : unitary ℍ) : ℍ) * u) := by
          rw [pow_succ', Submonoid.coe_mul, mul_assoc]
        rw [hpow_succ, hstep, ← mul_assoc]
        obtain ⟨u₂, hu₂, hcase⟩ := hcomm_v8 u₁ hu₁
        rcases hcase with h1 | h2
        · rw [h1, mul_assoc]
          have hmul : ((zeta : unitary ℍ) : ℍ) * ((zeta ^ (s₁ : ℕ) : unitary ℍ) : ℍ) =
              ((zeta ^ ((s₁ : ℕ) + 1) : unitary ℍ) : ℍ) := by
            rw [pow_succ', Submonoid.coe_mul]
          rw [hmul]
          fin_cases s₁
          · exact ⟨u₂, 1, hu₂, rfl⟩
          · exact ⟨u₂, 2, hu₂, rfl⟩
          · refine ⟨u₂ * qi, 0, mul_mem_v8 hu₂ qi_mem_v8, ?_⟩
            dsimp only
            change u₂ * ((zeta ^ 3 : unitary ℍ) : ℍ) = u₂ * qi * 1
            rw [hzeta3, mul_one]
        · rw [h2, mul_assoc]
          have hmul : ((zeta ^ 2 : unitary ℍ) : ℍ) * ((zeta ^ (s₁ : ℕ) : unitary ℍ) : ℍ) =
              ((zeta ^ ((s₁ : ℕ) + 2) : unitary ℍ) : ℍ) := by
            rw [← Submonoid.coe_mul, ← pow_add, add_comm 2]
          rw [hmul]
          fin_cases s₁
          · exact ⟨u₂, 2, hu₂, rfl⟩
          · refine ⟨u₂ * qi, 0, mul_mem_v8 hu₂ qi_mem_v8, ?_⟩
            dsimp only
            change u₂ * ((zeta ^ 3 : unitary ℍ) : ℍ) = u₂ * qi * 1
            rw [hzeta3, mul_one]
          · refine ⟨u₂ * qi, 1, mul_mem_v8 hu₂ qi_mem_v8, ?_⟩
            dsimp only
            rw [show (2 : ℕ) + 2 = 3 + 1 by rfl, pow_add, pow_one, Submonoid.coe_mul,
              hzeta3, mul_assoc]
            simp only [Fin.val_one, pow_one]
  refine ⟨hzeta3, hperiod, ?_⟩
  intro g hg x hx
  rcases mem_conwaySmithGroup_iff.mp hg with ⟨a, b, ha, hb, rfl⟩
  rw [binaryLift_tetrahedralSO3, mem_v24Unit_iff] at ha
  rw [cyclicSO3_def, binaryLift_cyclicSO3Axis_eq_zpowers re_qi norm_qi (by decide),
    Subgroup.mem_zpowers_iff] at hb
  obtain ⟨z, rfl⟩ := hb
  have hz_nat : ∃ m : ℕ, zeta ^ z = zeta ^ m := by
    let m := (z % 12).toNat
    have hm_eq : (m : ℤ) = z % 12 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
    refine ⟨m, ?_⟩
    have hdiv : z = ((12 : ℕ) : ℤ) * (z / 12) + (m : ℤ) := by
      rw [hm_eq]; exact (Int.mul_ediv_add_emod z 12).symm
    calc
      zeta ^ z = zeta ^ (((12 : ℕ) : ℤ) * (z / 12) + (m : ℤ)) := by rw [← hdiv]
      _ = (zeta ^ (12 : ℕ)) ^ (z / 12) * zeta ^ m := by
          rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
      _ = zeta ^ m := by rw [hzeta12, one_zpow, one_mul]
  obtain ⟨m, hm_eq⟩ := hz_nat
  rw [coe_bimulSO4_apply]
  change (a : ℍ) * x * ((zeta ^ z : unitary ℍ) : ℍ) ∈ _
  rw [hm_eq]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hx ⊢
  obtain ⟨k, y, hy24, rfl⟩ := hx
  let q := m / 3
  let r := m % 3
  have hm_decomp : m = 3 * q + r := (Nat.div_add_mod m 3).symm
  have hr_lt : r < 3 := Nat.mod_lt m (by decide)
  have hzeta_3q : ((zeta ^ (3 * q) : unitary ℍ) : ℍ) = qi ^ q := by
    induction q with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, Submonoid.coe_mul, ih, hzeta3, pow_succ]
  have hzeta_m : ((zeta ^ m : unitary ℍ) : ℍ) =
      qi ^ q * ((zeta ^ r : unitary ℍ) : ℍ) := by
    rw [hm_decomp, pow_add, Submonoid.coe_mul, hzeta_3q]
  have hqi_q_v8 : qi ^ q ∈ v8 := by
    induction q with
    | zero => simp [one_mem_v8]
    | succ n ih => rw [pow_succ]; exact mul_mem_v8 ih qi_mem_v8
  obtain ⟨u', s, hu', hcomm⟩ := hcomm_pow (k : ℕ) (qi ^ q) hqi_q_v8
  have hu'_v24 : u' ∈ v24 := (mem_v24_iff u').mpr (Or.inr hu')
  have hsr_lt : (s : ℕ) + r < 6 := by omega
  rcases lt_or_ge ((s : ℕ) + r) 3 with hlt3 | hge3
  · refine ⟨⟨(s : ℕ) + r, hlt3⟩, (a : ℍ) * y * u',
      mul_mem_v24 (mul_mem_v24 ha hy24) hu'_v24, ?_⟩
    change ((a : ℍ) * y * u') * ((zeta ^ ((s : ℕ) + r) : unitary ℍ) : ℍ) =
      (a : ℍ) * (y * ((zeta ^ (k : ℕ) : unitary ℍ) : ℍ)) * ((zeta ^ m : unitary ℍ) : ℍ)
    rw [hzeta_m, pow_add, Submonoid.coe_mul, ← mul_assoc ((a : ℍ) * y * u'),
      mul_assoc ((a : ℍ) * y) u', ← hcomm]
    simp only [mul_assoc]
  · refine ⟨⟨(s : ℕ) + r - 3, by omega⟩, (a : ℍ) * y * u' * qi,
      mul_mem_v24 (mul_mem_v24 (mul_mem_v24 ha hy24) hu'_v24)
        ((mem_v24_iff qi).mpr (Or.inr qi_mem_v8)), ?_⟩
    have hsplit : (s : ℕ) + r = 3 + ((s : ℕ) + r - 3) := by omega
    change ((a : ℍ) * y * u' * qi) * ((zeta ^ ((s : ℕ) + r - 3) : unitary ℍ) : ℍ) =
      (a : ℍ) * (y * ((zeta ^ (k : ℕ) : unitary ℍ) : ℍ)) * ((zeta ^ m : unitary ℍ) : ℍ)
    have hpow_sr : ((zeta ^ ((s : ℕ) + r) : unitary ℍ) : ℍ) =
        qi * ((zeta ^ ((s : ℕ) + r - 3) : unitary ℍ) : ℍ) := by
      conv_lhs => rw [hsplit]
      rw [pow_add, Submonoid.coe_mul, hzeta3]
    rw [mul_assoc ((a : ℍ) * y * u'), ← hpow_sr, pow_add, Submonoid.coe_mul,
      ← mul_assoc ((a : ℍ) * y * u'), mul_assoc ((a : ℍ) * y) u', ← hcomm, hzeta_m]
    simp only [mul_assoc]

end Papers.arxiv_2602_06095
