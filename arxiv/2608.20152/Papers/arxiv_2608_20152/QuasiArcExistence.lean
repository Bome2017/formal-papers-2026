module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2608_20152.Model
public import Papers.arxiv_2608_20152.QuasiArc
public import Papers.arxiv_2608_20152.QuasiArcExpectation

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Generalized Random Access Problem: Constructive Existence of Balanced Quasi-Arcs

Formalizes under standard Lean axioms a constructive prime-field instantiation witnessing
Definition 7.1 of Gruica, Petrillo, and Zullo, "The Generalized Random Access Problem for Linear
Codes" (`arXiv:2608.20152v1`), constructing balanced quasi-arcs in `ℙ(𝔽_p^3)` of arbitrary weight
`x` for all primes `p > x^3 + 1` (via the non-collinearity condition `a b c + 1 ≠ 0` on
`{1, ..., x}^3`).

## Main declarations

- **Explicit prime-field construction**: `balancedQuasiArcOfPrime`.
- **Unconditional existence for every weight**: `exists_balancedQuasiArc_forall`,
  `exists_balancedQuasiArc_generatorMatrix`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 7: constructive prime-field instantiation witnessing
    Definition 7.1 and non-vacuity of Propositions 7.2–7.4 for every weight `x`:
    `balancedQuasiArcOfPrime`, `exists_balancedQuasiArc_forall`,
    `exists_balancedQuasiArc_generatorMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix
open scoped LinearAlgebra.Projectivization

section QuasiArcExistence

private def quasiArcPt01 (F : Type*) [Field F] (a : F) : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![1, a, 0] (fun h ↦ by have h0 := congrFun h 0; simp at h0)

private def quasiArcPt12 (F : Type*) [Field F] (b : F) : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![0, 1, b] (fun h ↦ by have h1 := congrFun h 1; simp at h1)

private def quasiArcPt20 (F : Type*) [Field F] (c : F) : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![c, 0, 1] (fun h ↦ by have h2 := congrFun h 2; simp at h2)

private lemma quasiArcPt01_injective (F : Type*) [Field F] :
    Function.Injective (quasiArcPt01 F) := by
  intro a₁ a₂ heq
  rw [quasiArcPt01, quasiArcPt01, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  have h0 : (u : F) * 1 = 1 := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 0
  have h1 : (u : F) * a₂ = a₁ := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 1
  rw [mul_one] at h0
  rw [h0, one_mul] at h1
  exact h1.symm

private lemma quasiArcPt12_injective (F : Type*) [Field F] :
    Function.Injective (quasiArcPt12 F) := by
  intro b₁ b₂ heq
  rw [quasiArcPt12, quasiArcPt12, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  have h1 : (u : F) * 1 = 1 := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 1
  have h2 : (u : F) * b₂ = b₁ := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 2
  rw [mul_one] at h1
  rw [h1, one_mul] at h2
  exact h2.symm

private lemma quasiArcPt20_injective (F : Type*) [Field F] :
    Function.Injective (quasiArcPt20 F) := by
  intro c₁ c₂ heq
  rw [quasiArcPt20, quasiArcPt20, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  have h2 : (u : F) * 1 = 1 := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 2
  have h0 : (u : F) * c₂ = c₁ := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 0
  rw [mul_one] at h2
  rw [h2, one_mul] at h0
  exact h0.symm

private lemma quasiArcPt01_mem_joinLine {F : Type*} [Field F] (a : F) :
    quasiArcPt01 F a ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) 0) (fundamentalPoint (F := F) 1) := by
  have hvec : ![1, a, (0 : F)] = (1 : F) • Pi.single 0 1 + a • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [quasiArcPt01, Projectivization.joinLine_def,
    ← Projectivization.Subspace.mem_submodule_iff, Projectivization.Subspace.submodule_span, hvec]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fundamentalPoint 0)
      (Submodule.mem_iSup_of_mem (Set.mem_insert _ _) (by simp))))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fundamentalPoint 1)
      (Submodule.mem_iSup_of_mem (Set.mem_insert_of_mem _ rfl) (by simp))))

private lemma quasiArcPt12_mem_joinLine {F : Type*} [Field F] (b : F) :
    quasiArcPt12 F b ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) 1) (fundamentalPoint (F := F) 2) := by
  have hvec : ![(0 : F), 1, b] = (1 : F) • Pi.single 1 1 + b • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [quasiArcPt12, Projectivization.joinLine_def,
    ← Projectivization.Subspace.mem_submodule_iff, Projectivization.Subspace.submodule_span, hvec]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fundamentalPoint 1)
      (Submodule.mem_iSup_of_mem (Set.mem_insert _ _) (by simp))))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fundamentalPoint 2)
      (Submodule.mem_iSup_of_mem (Set.mem_insert_of_mem _ rfl) (by simp))))

private lemma quasiArcPt20_mem_joinLine {F : Type*} [Field F] (c : F) :
    quasiArcPt20 F c ∈ Projectivization.joinLine
      (fundamentalPoint (F := F) 2) (fundamentalPoint (F := F) 0) := by
  have hvec : ![c, (0 : F), 1] = (1 : F) • Pi.single 2 1 + c • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [quasiArcPt20, Projectivization.joinLine_def,
    ← Projectivization.Subspace.mem_submodule_iff, Projectivization.Subspace.submodule_span, hvec]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fundamentalPoint 2)
      (Submodule.mem_iSup_of_mem (Set.mem_insert _ _) (by simp))))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (fundamentalPoint 0)
      (Submodule.mem_iSup_of_mem (Set.mem_insert_of_mem _ rfl) (by simp))))

private lemma fundamentalPoint_ne_quasiArcPt01 {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    (i : Fin 3) : fundamentalPoint (F := F) i ≠ quasiArcPt01 F a := by
  intro heq
  rw [fundamentalPoint_def, quasiArcPt01, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  fin_cases i
  · have h1 : (u : F) * a = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 1
    exact ha ((mul_eq_zero.mp h1).resolve_left u.ne_zero)
  · have h0 : (u : F) * 1 = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 0
    rw [mul_one] at h0
    exact u.ne_zero h0
  · have h0 : (u : F) * 1 = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 0
    rw [mul_one] at h0
    exact u.ne_zero h0

private lemma fundamentalPoint_ne_quasiArcPt12 {F : Type*} [Field F] {b : F} (hb : b ≠ 0)
    (i : Fin 3) : fundamentalPoint (F := F) i ≠ quasiArcPt12 F b := by
  intro heq
  rw [fundamentalPoint_def, quasiArcPt12, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  fin_cases i
  · have h1 : (u : F) * 1 = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 1
    rw [mul_one] at h1
    exact u.ne_zero h1
  · have h2 : (u : F) * b = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 2
    exact hb ((mul_eq_zero.mp h2).resolve_left u.ne_zero)
  · have h1 : (u : F) * 1 = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 1
    rw [mul_one] at h1
    exact u.ne_zero h1

private lemma fundamentalPoint_ne_quasiArcPt20 {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (i : Fin 3) : fundamentalPoint (F := F) i ≠ quasiArcPt20 F c := by
  intro heq
  rw [fundamentalPoint_def, quasiArcPt20, Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  fin_cases i
  · have h2 : (u : F) * 1 = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 2
    rw [mul_one] at h2
    exact u.ne_zero h2
  · have h2 : (u : F) * 1 = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 2
    rw [mul_one] at h2
    exact u.ne_zero h2
  · have h0 : (u : F) * c = 0 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu 0
    exact hc ((mul_eq_zero.mp h0).resolve_left u.ne_zero)

private lemma not_collinear_quasiArcPts {F : Type*} [Field F] {a b c : F}
    (habc : a * b * c + 1 ≠ 0) (L : Projectivization.Subspace F (Fin 3 → F))
    (hL2 : Module.finrank F L.submodule = 2)
    (h1 : quasiArcPt01 F a ∈ L) (h2 : quasiArcPt12 F b ∈ L) (h3 : quasiArcPt20 F c ∈ L) :
    False := by
  have hv1 : ![1, a, (0 : F)] ∈ L.submodule :=
    (Projectivization.Subspace.mem_submodule_iff L _).mpr h1
  have hv2 : ![(0 : F), 1, b] ∈ L.submodule :=
    (Projectivization.Subspace.mem_submodule_iff L _).mpr h2
  have hv3 : ![c, (0 : F), 1] ∈ L.submodule :=
    (Projectivization.Subspace.mem_submodule_iff L _).mpr h3
  let v : Fin 3 → L.submodule := ![⟨![1, a, 0], hv1⟩, ⟨![0, 1, b], hv2⟩, ⟨![c, 0, 1], hv3⟩]
  have hnot : ¬ LinearIndependent F v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hL2] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  rcases hnot with ⟨f, hfsum, m, hm⟩
  have hsum_vec :
      f 0 • ![1, a, (0 : F)] + f 1 • ![(0 : F), 1, b] + f 2 • ![c, (0 : F), 1] = 0 := by
    have hval := congrArg Subtype.val hfsum
    simpa [v, Fin.sum_univ_three, add_assoc] using hval
  have hc0 : f 0 + f 2 * c = 0 := by simpa using congrFun hsum_vec 0
  have hc1 : f 0 * a + f 1 = 0 := by simpa using congrFun hsum_vec 1
  have hc2 : f 1 * b + f 2 = 0 := by simpa using congrFun hsum_vec 2
  have hprod : (a * b * c + 1) * f 2 = 0 := by
    linear_combination a * b * hc0 - b * hc1 + hc2
  have hf2 : f 2 = 0 := (mul_eq_zero.mp hprod).resolve_left habc
  have hf0 : f 0 = 0 := by linear_combination hc0 - c * hf2
  have hf1 : f 1 = 0 := by linear_combination hc1 - a * hf0
  fin_cases m <;> exact hm (by assumption)

/-- Constructive family of balanced quasi-arcs of arbitrary weight `x` over prime fields `ZMod p`
whenever `x ^ 3 + 1 < p`. -/
noncomputable def balancedQuasiArcOfPrime (p : ℕ) [Fact p.Prime] (x : ℕ) (hp : x ^ 3 + 1 < p) :
    BalancedQuasiArc (ZMod p) x := by
  classical
  let G₁ : Finset (Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
    (Finset.range x).image (fun i ↦ quasiArcPt01 (ZMod p) ((i + 1 : ℕ) : ZMod p))
  let G₂ : Finset (Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
    (Finset.range x).image (fun j ↦ quasiArcPt12 (ZMod p) ((j + 1 : ℕ) : ZMod p))
  let G₃ : Finset (Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
    (Finset.range x).image (fun k ↦ quasiArcPt20 (ZMod p) ((k + 1 : ℕ) : ZMod p))
  have hx_lt_p : ∀ i ∈ Finset.range x, i + 1 < p := fun i hi ↦ by
    have hix : i < x := Finset.mem_range.mp hi
    have hx3 : x ≤ x ^ 3 := Nat.le_self_pow (by decide) x
    omega
  have hnat_inj : Set.InjOn (fun i : ℕ ↦ ((i + 1 : ℕ) : ZMod p)) (Finset.range x : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ + 1 < p := hx_lt_p i₁ hi₁
    have h2 : i₂ + 1 < p := hx_lt_p i₂ hi₂
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    omega
  have hnat_ne0 : ∀ i ∈ Finset.range x, ((i + 1 : ℕ) : ZMod p) ≠ 0 := fun i hi h0 ↦ by
    have h1 : i + 1 < p := hx_lt_p i hi
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_zero] at hval
    omega
  refine
    { G₁ := G₁
      G₂ := G₂
      G₃ := G₃
      card_G₁ := by
        dsimp only [G₁]
        rw [Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq ↦
          hnat_inj hi₁ hi₂ (quasiArcPt01_injective (ZMod p) heq)), Finset.card_range]
      card_G₂ := by
        dsimp only [G₂]
        rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ heq ↦
          hnat_inj hj₁ hj₂ (quasiArcPt12_injective (ZMod p) heq)), Finset.card_range]
      card_G₃ := by
        dsimp only [G₃]
        rw [Finset.card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ heq ↦
          hnat_inj hk₁ hk₂ (quasiArcPt20_injective (ZMod p) heq)), Finset.card_range]
      subset_line₀₁ := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
        exact quasiArcPt01_mem_joinLine _
      subset_line₁₂ := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        exact quasiArcPt12_mem_joinLine _
      subset_line₂₀ := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
        exact quasiArcPt20_mem_joinLine _
      not_mem_fund₀ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
        exact fundamentalPoint_ne_quasiArcPt01 (hnat_ne0 i hi) m heq.symm
      not_mem_fund₁ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
        exact fundamentalPoint_ne_quasiArcPt12 (hnat_ne0 j hj) m heq.symm
      not_mem_fund₂ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨k, hk, heq⟩
        exact fundamentalPoint_ne_quasiArcPt20 (hnat_ne0 k hk) m heq.symm
      secant_le_two := fun L hL2 hL01 hL12 hL20 S hS ↦ ?_ }
  by_contra hgt
  have hS3 : 3 ≤ S.card := by omega
  let L₀₁ := Projectivization.joinLine (fundamentalPoint (F := ZMod p) (0 : Fin 3))
    (fundamentalPoint 1)
  let L₁₂ := Projectivization.joinLine (fundamentalPoint (F := ZMod p) (1 : Fin 3))
    (fundamentalPoint 2)
  let L₂₀ := Projectivization.joinLine (fundamentalPoint (F := ZMod p) (2 : Fin 3))
    (fundamentalPoint 0)
  have hline_card_le1 : ∀ (a b : Fin 3), a ≠ b →
      L ≠ Projectivization.joinLine (fundamentalPoint (F := ZMod p) a) (fundamentalPoint b) →
      (S.filter (fun q ↦ q ∈ Projectivization.joinLine
        (fundamentalPoint (F := ZMod p) a) (fundamentalPoint b))).card ≤ 1 := by
    intro a b hab hLne
    rw [Finset.card_le_one_iff]
    intro q₁ q₂ hq₁ hq₂
    rw [Finset.mem_filter] at hq₁ hq₂
    by_contra hqq
    have hle1 : Projectivization.joinLine q₁ q₂ ≤
        Projectivization.joinLine (fundamentalPoint (F := ZMod p) a) (fundamentalPoint b) :=
      Projectivization.joinLine_le_iff.mpr ⟨hq₁.2, hq₂.2⟩
    have hle2 : Projectivization.joinLine q₁ q₂ ≤ L :=
      Projectivization.joinLine_le_iff.mpr ⟨(hS q₁ hq₁.1).2, (hS q₂ hq₂.1).2⟩
    have h2q : Module.finrank (ZMod p) (Projectivization.joinLine q₁ q₂).submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hqq
    have heq1 : Projectivization.joinLine q₁ q₂ =
        Projectivization.joinLine (fundamentalPoint (F := ZMod p) a) (fundamentalPoint b) := by
      apply Projectivization.Subspace.submodule.injective
      exact Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle1)
        (h2q.trans (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
          (fundamentalPoint_injective.ne hab)).symm)
    have heq2 : Projectivization.joinLine q₁ q₂ = L := by
      apply Projectivization.Subspace.submodule.injective
      exact Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle2)
        (h2q.trans hL2.symm)
    exact hLne (heq2.symm.trans heq1)
  let S₀₁ := S.filter (fun q ↦ q ∈ L₀₁)
  let S₁₂ := S.filter (fun q ↦ q ∈ L₁₂)
  let S₂₀ := S.filter (fun q ↦ q ∈ L₂₀)
  have hS01_le : S₀₁.card ≤ 1 := hline_card_le1 0 1 (by decide) hL01
  have hS12_le : S₁₂.card ≤ 1 := hline_card_le1 1 2 (by decide) hL12
  have hS20_le : S₂₀.card ≤ 1 := hline_card_le1 2 0 (by decide) hL20
  have hSunion : S = S₀₁ ∪ (S₁₂ ∪ S₂₀) := by
    ext q
    simp only [S₀₁, S₁₂, S₂₀, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hqS
      rcases (hS q hqS).1 with rfl | rfl | rfl | hq1 | hq2 | hq3
      · exact Or.inl ⟨hqS, Projectivization.mem_joinLine_left _ _⟩
      · exact Or.inl ⟨hqS, Projectivization.mem_joinLine_right _ _⟩
      · exact Or.inr (Or.inl ⟨hqS, Projectivization.mem_joinLine_right _ _⟩)
      · rcases Finset.mem_image.mp hq1 with ⟨i, _, rfl⟩
        exact Or.inl ⟨hqS, quasiArcPt01_mem_joinLine _⟩
      · rcases Finset.mem_image.mp hq2 with ⟨j, _, rfl⟩
        exact Or.inr (Or.inl ⟨hqS, quasiArcPt12_mem_joinLine _⟩)
      · rcases Finset.mem_image.mp hq3 with ⟨k, _, rfl⟩
        exact Or.inr (Or.inr ⟨hqS, quasiArcPt20_mem_joinLine _⟩)
    · rintro (⟨hqS, _⟩ | ⟨hqS, _⟩ | ⟨hqS, _⟩) <;> exact hqS
  have hS_le3 : S.card ≤ S₀₁.card + S₁₂.card + S₂₀.card := by
    calc S.card = (S₀₁ ∪ (S₁₂ ∪ S₂₀)).card := by rw [hSunion]
      _ ≤ S₀₁.card + (S₁₂ ∪ S₂₀).card := Finset.card_union_le _ _
      _ ≤ S₀₁.card + (S₁₂.card + S₂₀.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S₀₁.card + S₁₂.card + S₂₀.card := by ring
  have hS01_eq : S₀₁.card = 1 := by omega
  have hS12_eq : S₁₂.card = 1 := by omega
  have hS20_eq : S₂₀.card = 1 := by omega
  obtain ⟨q₁, hq₁⟩ := Finset.card_eq_one.mp hS01_eq
  obtain ⟨q₂, hq₂⟩ := Finset.card_eq_one.mp hS12_eq
  obtain ⟨q₃, hq₃⟩ := Finset.card_eq_one.mp hS20_eq
  have hq₁_mem : q₁ ∈ S ∧ q₁ ∈ L₀₁ :=
    Finset.mem_filter.mp (show q₁ ∈ S₀₁ by rw [hq₁]; exact Finset.mem_singleton_self q₁)
  have hq₂_mem : q₂ ∈ S ∧ q₂ ∈ L₁₂ :=
    Finset.mem_filter.mp (show q₂ ∈ S₁₂ by rw [hq₂]; exact Finset.mem_singleton_self q₂)
  have hq₃_mem : q₃ ∈ S ∧ q₃ ∈ L₂₀ :=
    Finset.mem_filter.mp (show q₃ ∈ S₂₀ by rw [hq₃]; exact Finset.mem_singleton_self q₃)
  have hnot_S01 : ∀ {u : Projectivization (ZMod p) (Fin 3 → ZMod p)},
      u ∈ S → u ∈ L₀₁ → u ≠ q₁ → False := fun {u} huS huL hne ↦ by
    have hm : u ∈ S₀₁ := Finset.mem_filter.mpr ⟨huS, huL⟩
    rw [hq₁, Finset.mem_singleton] at hm
    exact hne hm
  have hnot_S12 : ∀ {u : Projectivization (ZMod p) (Fin 3 → ZMod p)},
      u ∈ S → u ∈ L₁₂ → u ≠ q₂ → False := fun {u} huS huL hne ↦ by
    have hm : u ∈ S₁₂ := Finset.mem_filter.mpr ⟨huS, huL⟩
    rw [hq₂, Finset.mem_singleton] at hm
    exact hne hm
  have hnot_S20 : ∀ {u : Projectivization (ZMod p) (Fin 3 → ZMod p)},
      u ∈ S → u ∈ L₂₀ → u ≠ q₃ → False := fun {u} huS huL hne ↦ by
    have hm : u ∈ S₂₀ := Finset.mem_filter.mpr ⟨huS, huL⟩
    rw [hq₃, Finset.mem_singleton] at hm
    exact hne hm
  have hq12_ne : q₁ ≠ q₂ := by
    intro heq
    have hsub : S ⊆ {q₂, q₃} := by
      rw [hSunion, hq₁, hq₂, hq₃, heq]
      intro u hu
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hq13_ne : q₁ ≠ q₃ := by
    intro heq
    have hsub : S ⊆ {q₂, q₃} := by
      rw [hSunion, hq₁, hq₂, hq₃, heq]
      intro u hu
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hq23_ne : q₂ ≠ q₃ := by
    intro heq
    have hsub : S ⊆ {q₁, q₃} := by
      rw [hSunion, hq₁, hq₂, hq₃, heq]
      intro u hu
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hq1_G1 : q₁ ∈ G₁ := by
    rcases (hS q₁ hq₁_mem.1).1 with rfl | rfl | rfl | hq1 | hq2 | hq3
    · exact False.elim (hnot_S20 hq₁_mem.1 (Projectivization.mem_joinLine_right _ _) hq13_ne)
    · exact False.elim (hnot_S12 hq₁_mem.1 (Projectivization.mem_joinLine_left _ _) hq12_ne)
    · exact False.elim (hnot_S12 hq₁_mem.1 (Projectivization.mem_joinLine_right _ _) hq12_ne)
    · exact hq1
    · rcases Finset.mem_image.mp hq2 with ⟨j, _, rfl⟩
      exact False.elim (hnot_S12 hq₁_mem.1 (quasiArcPt12_mem_joinLine _) hq12_ne)
    · rcases Finset.mem_image.mp hq3 with ⟨k, _, rfl⟩
      exact False.elim (hnot_S20 hq₁_mem.1 (quasiArcPt20_mem_joinLine _) hq13_ne)
  have hq2_G2 : q₂ ∈ G₂ := by
    rcases (hS q₂ hq₂_mem.1).1 with rfl | rfl | rfl | hq1 | hq2 | hq3
    · exact False.elim (hnot_S01 hq₂_mem.1 (Projectivization.mem_joinLine_left _ _) hq12_ne.symm)
    · exact False.elim (hnot_S01 hq₂_mem.1 (Projectivization.mem_joinLine_right _ _) hq12_ne.symm)
    · exact False.elim (hnot_S20 hq₂_mem.1 (Projectivization.mem_joinLine_left _ _) hq23_ne)
    · rcases Finset.mem_image.mp hq1 with ⟨i, _, rfl⟩
      exact False.elim (hnot_S01 hq₂_mem.1 (quasiArcPt01_mem_joinLine _) hq12_ne.symm)
    · exact hq2
    · rcases Finset.mem_image.mp hq3 with ⟨k, _, rfl⟩
      exact False.elim (hnot_S20 hq₂_mem.1 (quasiArcPt20_mem_joinLine _) hq23_ne)
  have hq3_G3 : q₃ ∈ G₃ := by
    rcases (hS q₃ hq₃_mem.1).1 with rfl | rfl | rfl | hq1 | hq2 | hq3
    · exact False.elim (hnot_S01 hq₃_mem.1 (Projectivization.mem_joinLine_left _ _) hq13_ne.symm)
    · exact False.elim (hnot_S01 hq₃_mem.1 (Projectivization.mem_joinLine_right _ _) hq13_ne.symm)
    · exact False.elim (hnot_S12 hq₃_mem.1 (Projectivization.mem_joinLine_right _ _) hq23_ne.symm)
    · rcases Finset.mem_image.mp hq1 with ⟨i, _, rfl⟩
      exact False.elim (hnot_S01 hq₃_mem.1 (quasiArcPt01_mem_joinLine _) hq13_ne.symm)
    · rcases Finset.mem_image.mp hq2 with ⟨j, _, rfl⟩
      exact False.elim (hnot_S12 hq₃_mem.1 (quasiArcPt12_mem_joinLine _) hq23_ne.symm)
    · exact hq3
  rcases Finset.mem_image.mp hq1_G1 with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hq2_G2 with ⟨j, hj, rfl⟩
  rcases Finset.mem_image.mp hq3_G3 with ⟨k, hk, rfl⟩
  have hix : i < x := Finset.mem_range.mp hi
  have hjx : j < x := Finset.mem_range.mp hj
  have hkx : k < x := Finset.mem_range.mp hk
  have habc_nat : (i + 1) * (j + 1) * (k + 1) + 1 ≤ x ^ 3 + 1 := by
    have h1 : (i + 1) * (j + 1) ≤ x * x := Nat.mul_le_mul hix hjx
    have h2 : (i + 1) * (j + 1) * (k + 1) ≤ x * x * x := Nat.mul_le_mul h1 hkx
    have hx3 : x * x * x = x ^ 3 := by ring
    omega
  have habc_ne0 :
      ((i + 1 : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) + 1 ≠ 0 := by
    have hcast : ((i + 1 : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) + 1 =
        (((i + 1) * (j + 1) * (k + 1) + 1 : ℕ) : ZMod p) := by
      push_cast
      ring
    rw [hcast]
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  exact not_collinear_quasiArcPts habc_ne0 L hL2
    (hS _ hq₁_mem.1).2 (hS _ hq₂_mem.1).2 (hS _ hq₃_mem.1).2

/-- For every weight `x : ℕ`, there exists a prime field `ZMod p` admitting a balanced
quasi-arc of weight `x`. -/
theorem exists_balancedQuasiArc_forall (x : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), Nonempty (BalancedQuasiArc (ZMod p) x) := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x ^ 3 + 2)
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, ⟨hp⟩, ⟨balancedQuasiArcOfPrime p x (by omega)⟩⟩

/-- End-to-end constructive instantiation: for every weight `x : ℕ`, there exist a prime `p` and
a full-rank `3 × (3 * x + 3)` generator matrix `G` over `ZMod p` induced by a balanced quasi-arc
achieving `quasiArcExpectedValue m x` across all three demand sizes `m ∈ {1, 2, 3}`. -/
theorem exists_balancedQuasiArc_generatorMatrix (x : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Matrix (Fin 3) (Fin (3 * x + 3)) (ZMod p)),
      G.rank = 3 ∧
      maxExpectedRecoveryTime G 1 = quasiArcExpectedValue 1 x ∧
      avgExpectedRecoveryTime G 1 = quasiArcExpectedValue 1 x ∧
      maxExpectedRecoveryTime G 2 = quasiArcExpectedValue 2 x ∧
      avgExpectedRecoveryTime G 2 = quasiArcExpectedValue 2 x ∧
      maxExpectedRecoveryTime G 3 = quasiArcExpectedValue 3 x ∧
      avgExpectedRecoveryTime G 3 = quasiArcExpectedValue 3 x := by
  classical
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x ^ 3 + 2)
  have : Fact p.Prime := ⟨hp⟩
  let Q : BalancedQuasiArc (ZMod p) x := balancedQuasiArcOfPrime p x (by omega)
  exact ⟨p, ⟨hp⟩, Q.generatorMatrix, Q.rank_generatorMatrix,
    maxExpectedRecoveryTime_quasiArc_singleton Q,
    avgExpectedRecoveryTime_quasiArc_singleton Q,
    maxExpectedRecoveryTime_quasiArc_pair Q,
    avgExpectedRecoveryTime_quasiArc_pair Q,
    maxExpectedRecoveryTime_quasiArc_univ Q,
    avgExpectedRecoveryTime_quasiArc_univ Q⟩

end QuasiArcExistence

end Papers.arxiv_2608_20152
