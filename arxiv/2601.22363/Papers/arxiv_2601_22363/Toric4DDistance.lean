module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.Toric4DCode
public import Papers.arxiv_2601_22363.KunnethHomology

import Mathlib.Tactic.FinCases

/-!
# General `(4, 2, 1)` / `(3, 2, 0)` QBP Branches and Exact 4D Toric Code Distance `L ^ 2`

Formalizes the general-code branch structure of `(4, 2, 1)` QBP, the structural comparison
between `(3, 2, 0)` QBP and 3D HGP (`(3, 2, 1)` QBP), and the exact `Z`, `X`, and CSS distances
`d_Z = L ^ 2`, `d_X = L ^ 2`, `d = L ^ 2` of the 4D toric code `toric4DCode L` for all `[NeZero L]`
(`arXiv:2601.22363v1`, `QBP20260129.tex:235, 244, 267-272, 1198-1203`, Figs. 1 and 4) under
standard Lean axioms:

1. **General `(4, 2, 1)` QBP branches (`qbp421_general_branches`)**:
   for four general classical linear codes, `C_1^{(4,2,1)} = C_2^{TP}`, `C_0^{(4,2,1)} = C_1^{TP}`,
   `∂₁^{(4,2,1)} = ∑ i, δ^i`, each 3-element support `I` has a unique bootstrap branch `elemSym I 1`
   (`finrank (primSpace 4 2 1 I) = 1`), `primSpace 4 2 1 univ` vanishes, and QBP homology matches
   `tpHomology C 2`.
2. **`(3, 2, 0)` QBP vs. 3D HGP comparison (`qbp320_vs_hgp3D_comparison`)**:
   shared qubit space `C_2^{TP}`, `X`-check space `C_0^{TP}` vs. `C_1^{TP}`, `∂₁^{(3,2,0)} =
   δ⁰δ¹ + δ⁰δ² + δ¹δ²`, the three candidate `δ^a + δ^b` bootstrap solutions on `Finset.univ`,
   and redundancy of `xcubeBranch12` relative to `{xcubeBranch01, xcubeBranch02}`.
3. **Exact 4D toric code distance `L ^ 2` (`zMembrane4D`, `xMembrane4D`, `toric4DCode_zDist`,
   `toric4DCode_xDist`, `toric4DCode_dist`, `toric4DCode_params`)**:
   constructs dual weight-`L ^ 2` flat torus membrane operators `zMembrane4D L` and `xMembrane4D L`
   with dot product `1`, establishes 4D Poincaré self-duality (`hZ` ↔ `hX`), and proves the matching
   lower bound `L ^ 2 ≤ hammingNorm z` for every nontrivial logical `Z`-operator via the Künneth
   contracting homotopy `tpBoundaryMap_comp_tpHomotopy_add` and coboundary invariance across
   all `L ^ 2` disjoint cocycle sheets.

## Main declarations

* `Papers.«arxiv-2601.22363».qbp421_general_branches`, `qbp320_vs_hgp3D_comparison`.
* `Papers.«arxiv-2601.22363».zPlaquette`, `dualPlaquette`, `zMembrane4D`, `xMembrane4D`,
  `hammingNorm_zMembrane4D`, `hammingNorm_xMembrane4D`, `xMembrane4D_dotProduct_zMembrane4D`,
  `zMembrane4D_mem_zNormalizerCode`, `xMembrane4D_mem_xNormalizerCode`.
* `Papers.«arxiv-2601.22363».toric4DCode_zDistENat`, `toric4DCode_xDistENat`,
  `toric4DCode_zDist`, `toric4DCode_xDist`, `toric4DCode_dist`, `toric4DCode_params`.

## Source correspondence

* `QBP20260129.tex:235`: `(4, 2, 1)` QBP of four general classical linear codes.
* `QBP20260129.tex:1198-1203` (Fig. 1): 3D HGP vs. `(3, 2, 0)` QBP comparison.
* `QBP20260129.tex:244, 267-272` (Fig. 4): 4D toric code parameters `[[6 L^4, 6, L^2]]`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. General `(4, 2, 1)` QBP Branches and `(3, 2, 0)` vs. 3D HGP Comparison -/

section GeneralQBPBranches

/-- For the `(4, 2, 1)` QBP of four general classical linear codes `C`, the qubit and `X`-check
spaces are `C_2^{TP}` and `C_1^{TP}`, `∂₁^{(4,2,1)} = ∑ i, δ^i`, every 3-element support `I`
has unique bootstrap solution `elemSym I 1 = ∑ j ∈ I, δ^j` (`finrank (primSpace 4 2 1 I) = 1`,
branch domain `sectorSubmodule Bit Check I`), `primSpace 4 2 1 univ` is subsingleton, and the
resulting QBP homology is isomorphic to `tpHomology C 2`. -/
theorem qbp421_general_branches {Bit Check : Fin 4 → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin 4, ClassicalCode (Bit i) (Check i)) :
    qbpQubitSpace Bit Check 2 = tpChainGroup Bit Check 2 ∧
      qbpXCheckSpace Bit Check 1 = tpChainGroup Bit Check 1 ∧
      qbpBoundary1Poly 4 2 1 = ∑ i : Fin 4, delta 4 i ∧
      (∀ (I : Finset (Fin 4)) (hI : I.card = 3),
        solSpace 4 2 1 I = Submodule.span (ZMod 2) {elemSym I 1} ∧
          Module.finrank (ZMod 2) (primSpace 4 2 1 I) = 1 ∧
          (hgpBranch (by decide : 1 ≤ 2) hI).poly = ∑ j ∈ I, delta 4 j ∧
          (hgpBranch (by decide : 1 ≤ 2) hI).domain Bit Check = sectorSubmodule Bit Check I) ∧
      Subsingleton (primSpace 4 2 1 (Finset.univ : Finset (Fin 4))) ∧
      Nonempty (qbpHomology1 C (by decide : 1 ≤ 2)
        (fun I : {I : Finset (Fin 4) // I.card = 3} ↦ hgpBranch (by decide : 1 ≤ 2) I.2) ≃ₗ[ZMod 2]
        tpHomology C 2) := by
  refine ⟨rfl, rfl, ?_, fun I hI ↦ ?_, primSpace_hgp_subsingleton (by decide) (by decide),
    ⟨qbpHomology1_hgp_equiv_tpHomology C (by decide)⟩⟩
  · rw [qbpBoundary1Poly_def, show 2 - 1 = 1 from rfl, elemSym_one]
  · exact ⟨solSpace_hgp_eq_span (by decide) hI, primSpace_hgp_base_finrank (by decide) hI,
      by rw [hgpBranch_poly, elemSym_one],
      by rw [BootstrapBranch.domain_def, hgpBranch_support]⟩

/-- Structural comparison between `(3, 2, 0)` QBP and 3D HGP (`(3, 2, 1)` QBP) of three general
classical linear codes `C`: both share `C_2^{TP}` as qubit space, while `(3, 2, 0)` places
`X`-checks in `C_0^{TP}` with boundary `δ⁰δ¹ + δ⁰δ² + δ¹δ²`, admits the three candidate `Z`-check
solutions `δ⁰ + δ¹`, `δ⁰ + δ²`, `δ¹ + δ²` on `Finset.univ` (`xcubeBranch12` redundant relative to
`{xcubeBranch01, xcubeBranch02}`), whereas 3D HGP places `X`-checks in `C_1^{TP}` with boundary
`δ⁰ + δ¹ + δ²`. -/
theorem qbp320_vs_hgp3D_comparison {Bit Check : Fin 3 → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin 3, ClassicalCode (Bit i) (Check i)) :
    qbpQubitSpace Bit Check 2 = tpChainGroup Bit Check 2 ∧
      qbpXCheckSpace Bit Check 0 = tpChainGroup Bit Check 0 ∧
      qbpXCheckSpace Bit Check 1 = tpChainGroup Bit Check 1 ∧
      qbpBoundary1Poly 3 2 0 =
        delta 3 0 * delta 3 1 + delta 3 0 * delta 3 2 + delta 3 1 * delta 3 2 ∧
      qbpBoundary1Poly 3 2 1 = delta 3 0 + delta 3 1 + delta 3 2 ∧
      IsBootstrapSolution 3 2 0 Finset.univ (delta 3 0 + delta 3 1) ∧
      IsBootstrapSolution 3 2 0 Finset.univ (delta 3 0 + delta 3 2) ∧
      IsBootstrapSolution 3 2 0 Finset.univ (delta 3 1 + delta 3 2) ∧
      (delta 3 0 + delta 3 1) + (delta 3 0 + delta 3 2) = delta 3 1 + delta 3 2 ∧
      xcubeBranch01.support = Finset.univ ∧
      xcubeBranch02.support = Finset.univ ∧
      xcubeBranch12.support = Finset.univ ∧
      IsBootstrapSolution 3 2 0 xcubeBranch01.support xcubeBranch01.poly ∧
      IsBootstrapSolution 3 2 0 xcubeBranch02.support xcubeBranch02.poly ∧
      IsBootstrapSolution 3 2 0 xcubeBranch12.support xcubeBranch12.poly ∧
      LinearMap.range (xcubeBranch12.branchMap C) ≤
        ⨆ l : Bool, LinearMap.range ((cond l xcubeBranch01 xcubeBranch02).branchMap C) := by
  have hpair (a b : Fin 3) (hab : a ≠ b) :
      delta 3 a * delta 3 b = monomial ({a, b} : Finset (Fin 3)) := by
    rw [← monomial_singleton b, delta_mul_monomial_of_notMem (by simp [hab])]
  have hpoly320 : qbpBoundary1Poly 3 2 0 =
      delta 3 0 * delta 3 1 + delta 3 0 * delta 3 2 + delta 3 1 * delta 3 2 := by
    rw [qbpBoundary1Poly_def, Nat.sub_zero, elemSym_def]
    have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
        ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide), add_assoc]
  have hpoly321 : qbpBoundary1Poly 3 2 1 = delta 3 0 + delta 3 1 + delta 3 2 := by
    rw [qbpBoundary1Poly_def, show 2 - 1 = 1 from rfl, elemSym_one, Fin.sum_univ_three, add_assoc]
  have hsol (a b : Fin 3) : IsBootstrapSolution 3 2 0 Finset.univ (delta 3 a + delta 3 b) := by
    classical
    have h1 : delta 3 a ∈ polyGrade 3 1 := by
      rw [← monomial_singleton]; exact monomial_mem_polyGrade {a}
    have h2 : delta 3 b ∈ polyGrade 3 1 := by
      rw [← monomial_singleton]; exact monomial_mem_polyGrade {b}
    have hsupp1 : delta 3 a ∈ supportSubalg (Finset.univ : Finset (Fin 3)) := by
      rw [← monomial_singleton, monomial_mem_supportSubalg_iff]; exact Finset.subset_univ _
    have hsupp2 : delta 3 b ∈ supportSubalg (Finset.univ : Finset (Fin 3)) := by
      rw [← monomial_singleton, monomial_mem_supportSubalg_iff]; exact Finset.subset_univ _
    have hmul (c : Fin 3) :
        qbpBoundary1Poly 3 2 0 * delta 3 c = monomial (Finset.univ : Finset (Fin 3)) := by
      rw [hpoly320, add_mul, add_mul, hpair 0 1 (by decide), hpair 0 2 (by decide),
        hpair 1 2 (by decide), ← monomial_singleton c, monomial_mul, monomial_mul, monomial_mul]
      fin_cases c <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
          show ({1, 2} : Finset (Fin 3)) ∪ {0} = Finset.univ by decide, zero_add, zero_add]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          show ({0, 2} : Finset (Fin 3)) ∪ {1} = Finset.univ by decide, zero_add, add_zero]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          show ({0, 1} : Finset (Fin 3)) ∪ {2} = Finset.univ by decide, add_zero, add_zero]
    rw [isBootstrapSolution_def]
    refine ⟨by decide, Submodule.add_mem _ hsupp1 hsupp2, ?_, ?_⟩
    · rw [show (Finset.univ : Finset (Fin 3)).card - 2 = 1 from rfl]
      exact Submodule.add_mem _ h1 h2
    rw [restrictPoly_qbpBoundary1Poly, ← qbpBoundary1Poly_def, mul_add, hmul a, hmul b,
      ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hsum : (delta 3 0 + delta 3 1) + (delta 3 0 + delta 3 2) = delta 3 1 + delta 3 2 := by
    calc (delta 3 0 + delta 3 1) + (delta 3 0 + delta 3 2)
        = (delta 3 0 + delta 3 0) + (delta 3 1 + delta 3 2) := by abel
      _ = ((1 + 1 : ZMod 2) • delta 3 0) + (delta 3 1 + delta 3 2) := by rw [add_smul, one_smul]
      _ = delta 3 1 + delta 3 2 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul, zero_add]
  have hsupp_univ (b : BootstrapBranch 3 2 0) : b.support = Finset.univ :=
    Finset.eq_univ_of_card b.support (by
      have := b.support_card_gt
      have := Finset.card_le_univ b.support
      simp at *; omega)
  exact ⟨rfl, rfl, rfl, hpoly320, hpoly321, hsol 0 1, hsol 0 2, hsol 1 2, hsum,
    hsupp_univ xcubeBranch01, hsupp_univ xcubeBranch02, hsupp_univ xcubeBranch12,
    xcubeBranch01.isBootstrapSolution, xcubeBranch02.isBootstrapSolution,
    xcubeBranch12.isBootstrapSolution, xcubeBranch12_redundant C⟩

end GeneralQBPBranches

/-! ### 2. Logical Membrane Operators and 4D Poincaré Self-Duality -/

section Toric4DMembranesAndDuality

private abbrev Rep4Idx (L : ℕ) := Π _ : Fin 4, Fin L ⊕ Fin L
private abbrev T4Idx (L d : ℕ) := TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) d
private lemma one_le_two : 1 ≤ 2 := by decide

private noncomputable def bMat4D (L : ℕ) [NeZero L] (x y : Rep4Idx L) : ZMod 2 :=
  (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
    (tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) (globalBasis x)) y

/-- Primal `(0, 1)`-sector plaquette `(x₀, x₁, 0, 0)` in the 4D toric lattice. -/
def zPlaquette {L : ℕ} [NeZero L] (x₀ x₁ : Fin L) :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 :=
  ⟨![.inl x₀, .inl x₁, .inr 0, .inr 0], by
    have hb : bitSupport (![.inl x₀, .inl x₁, .inr 0, .inr 0] : Rep4Idx L) = {0, 1} := by
      ext i; fin_cases i <;> simp [mem_bitSupport_iff]
    rw [hb]; decide⟩

/-- Definitional unfolding of `zPlaquette`. -/
theorem zPlaquette_def {L : ℕ} [NeZero L] (x₀ x₁ : Fin L) :
    zPlaquette x₀ x₁ =
      ⟨![.inl x₀, .inl x₁, .inr 0, .inr 0], by
        have hb : bitSupport (![.inl x₀, .inl x₁, .inr 0, .inr 0] : Rep4Idx L) = {0, 1} := by
          ext i; fin_cases i <;> simp [mem_bitSupport_iff]
        rw [hb]; decide⟩ := (rfl)

/-- Coordinate vector of `zPlaquette x₀ x₁`. -/
@[simp]
theorem zPlaquette_val {L : ℕ} [NeZero L] (x₀ x₁ : Fin L) :
    (zPlaquette x₀ x₁).1 = ![.inl x₀, .inl x₁, .inr 0, .inr 0] := (rfl)

/-- Dual `(0, 1)`-sector plaquette `(0, 0, y₂, y₃)` in the 4D toric lattice. -/
def dualPlaquette {L : ℕ} [NeZero L] (y₂ y₃ : Fin L) :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 :=
  ⟨![.inl 0, .inl 0, .inr y₂, .inr y₃], by
    have hb : bitSupport (![.inl 0, .inl 0, .inr y₂, .inr y₃] : Rep4Idx L) = {0, 1} := by
      ext i; fin_cases i <;> simp [mem_bitSupport_iff]
    rw [hb]; decide⟩

/-- Definitional unfolding of `dualPlaquette`. -/
theorem dualPlaquette_def {L : ℕ} [NeZero L] (y₂ y₃ : Fin L) :
    dualPlaquette y₂ y₃ =
      ⟨![.inl 0, .inl 0, .inr y₂, .inr y₃], by
        have hb : bitSupport (![.inl 0, .inl 0, .inr y₂, .inr y₃] : Rep4Idx L) = {0, 1} := by
          ext i; fin_cases i <;> simp [mem_bitSupport_iff]
        rw [hb]; decide⟩ := (rfl)

/-- Coordinate vector of `dualPlaquette y₂ y₃`. -/
@[simp]
theorem dualPlaquette_val {L : ℕ} [NeZero L] (y₂ y₃ : Fin L) :
    (dualPlaquette y₂ y₃).1 = ![.inl 0, .inl 0, .inr y₂, .inr y₃] := (rfl)

/-- Flat torus logical `Z`-membrane on sector `{0, 1}` with `.inr 0` at coordinates `2, 3`. -/
def zMembrane4D (L : ℕ) [NeZero L] :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 → ZMod 2 :=
  fun q ↦ if ∃ x₀ x₁ : Fin L, q = zPlaquette x₀ x₁ then 1 else 0

/-- Definitional unfolding of `zMembrane4D`. -/
theorem zMembrane4D_def (L : ℕ) [NeZero L] :
    zMembrane4D L =
      fun q ↦ if ∃ x₀ x₁ : Fin L, q = zPlaquette x₀ x₁ then 1 else 0 := (rfl)

/-- Pointwise evaluation of `zMembrane4D`. -/
@[simp]
theorem zMembrane4D_apply (L : ℕ) [NeZero L]
    (q : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) :
    zMembrane4D L q = if ∃ x₀ x₁ : Fin L, q = zPlaquette x₀ x₁ then 1 else 0 := (rfl)

/-- Flat dual torus logical `X`-membrane on sector `{0, 1}` with `.inl 0` at coordinates `0, 1`. -/
def xMembrane4D (L : ℕ) [NeZero L] :
    TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 → ZMod 2 :=
  fun q ↦ if ∃ y₂ y₃ : Fin L, q = dualPlaquette y₂ y₃ then 1 else 0

/-- Definitional unfolding of `xMembrane4D`. -/
theorem xMembrane4D_def (L : ℕ) [NeZero L] :
    xMembrane4D L =
      fun q ↦ if ∃ y₂ y₃ : Fin L, q = dualPlaquette y₂ y₃ then 1 else 0 := (rfl)

/-- Pointwise evaluation of `xMembrane4D`. -/
@[simp]
theorem xMembrane4D_apply (L : ℕ) [NeZero L]
    (q : TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) :
    xMembrane4D L q = if ∃ y₂ y₃ : Fin L, q = dualPlaquette y₂ y₃ then 1 else 0 := (rfl)

private lemma zPlaquette_injective {L : ℕ} [NeZero L] :
    Function.Injective (fun p : Fin L × Fin L ↦ zPlaquette p.1 p.2) := fun _ _ h ↦ by
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  simp only [zPlaquette_val, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.inl.injEq] at h0 h1
  exact Prod.ext h0 h1

private lemma dualPlaquette_injective {L : ℕ} [NeZero L] :
    Function.Injective (fun p : Fin L × Fin L ↦ dualPlaquette p.1 p.2) := fun _ _ h ↦ by
  have h2 := congrFun (congrArg Subtype.val h) 2
  have h3 := congrFun (congrArg Subtype.val h) 3
  simp only [dualPlaquette_val, Matrix.cons_val, Sum.inr.injEq] at h2 h3
  exact Prod.ext h2 h3

/-- Hamming weight of `zMembrane4D L` is `L ^ 2`. -/
theorem hammingNorm_zMembrane4D (L : ℕ) [NeZero L] : hammingNorm (zMembrane4D L) = L ^ 2 := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (zMembrane4D L) =
      Finset.univ.image (fun p : Fin L × Fin L ↦ zPlaquette p.1 p.2) := by
    ext q
    rw [CSSCode.mem_support_iff, zMembrane4D_apply, Finset.mem_image]
    by_cases h : ∃ x₀ x₁ : Fin L, q = zPlaquette x₀ x₁
    · rcases h with ⟨x₀, x₁, rfl⟩
      refine ⟨fun _ ↦ ⟨(x₀, x₁), Finset.mem_univ _, rfl⟩, fun _ ↦ ?_⟩
      rw [ite_eq_left_iff.mpr fun hno ↦ absurd ⟨x₀, x₁, rfl⟩ hno]
      exact one_ne_zero
    · refine ⟨fun hne ↦ absurd ?_ hne, fun ⟨⟨x₀, x₁⟩, _, hq⟩ ↦ absurd ⟨x₀, x₁, hq.symm⟩ h⟩
      exact ite_eq_right_iff.mpr fun hno ↦ absurd hno h
  rw [hsupp, Finset.card_image_of_injective _ zPlaquette_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- Hamming weight of `xMembrane4D L` is `L ^ 2`. -/
theorem hammingNorm_xMembrane4D (L : ℕ) [NeZero L] : hammingNorm (xMembrane4D L) = L ^ 2 := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (xMembrane4D L) =
      Finset.univ.image (fun p : Fin L × Fin L ↦ dualPlaquette p.1 p.2) := by
    ext q
    rw [CSSCode.mem_support_iff, xMembrane4D_apply, Finset.mem_image]
    by_cases h : ∃ y₂ y₃ : Fin L, q = dualPlaquette y₂ y₃
    · rcases h with ⟨y₂, y₃, rfl⟩
      refine ⟨fun _ ↦ ⟨(y₂, y₃), Finset.mem_univ _, rfl⟩, fun _ ↦ ?_⟩
      rw [ite_eq_left_iff.mpr fun hno ↦ absurd ⟨y₂, y₃, rfl⟩ hno]
      exact one_ne_zero
    · refine ⟨fun hne ↦ absurd ?_ hne, fun ⟨⟨y₂, y₃⟩, _, hq⟩ ↦ absurd ⟨y₂, y₃, hq.symm⟩ h⟩
      exact ite_eq_right_iff.mpr fun hno ↦ absurd hno h
  rw [hsupp, Finset.card_image_of_injective _ dualPlaquette_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- `xMembrane4D L` and `zMembrane4D L` anticommute: their symplectic dot product is `1`. -/
theorem xMembrane4D_dotProduct_zMembrane4D (L : ℕ) [NeZero L] :
    xMembrane4D L ⬝ᵥ zMembrane4D L = 1 := by
  classical
  let q₀ := zPlaquette (0 : Fin L) 0
  have hq₀_dual : q₀ = dualPlaquette (0 : Fin L) 0 :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [q₀, zPlaquette_val, dualPlaquette_val])
  rw [dotProduct, Finset.sum_eq_single q₀]
  · have hx : xMembrane4D L q₀ = 1 := by
      rw [hq₀_dual, xMembrane4D_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, 0, rfl⟩ h
    have hz : zMembrane4D L q₀ = 1 := by
      rw [zMembrane4D_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, 0, rfl⟩ h
    rw [hx, hz, mul_one]
  · intro q _ hq
    by_cases hz : zMembrane4D L q = 0
    · rw [hz, mul_zero]
    · obtain ⟨x₀, x₁, rfl⟩ : ∃ x₀ x₁ : Fin L, q = zPlaquette x₀ x₁ := by
        by_contra hno; exact hz (by simp [zMembrane4D_apply, hno])
      have hx0 : xMembrane4D L (zPlaquette x₀ x₁) = 0 := by
        rw [xMembrane4D_apply]
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨y₂, y₃, heq⟩
        have h0 := congrFun (congrArg Subtype.val heq) 0
        have h1 := congrFun (congrArg Subtype.val heq) 1
        simp only [zPlaquette_val, dualPlaquette_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, Sum.inl.injEq] at h0 h1
        exact absurd (by subst h0; subst h1; rfl) hq
      rw [hx0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ q₀) hm

private def dualLocal {L : ℕ} : Fin L ⊕ Fin L → Fin L ⊕ Fin L
  | .inl b => .inr (-b)
  | .inr c => .inl (-c)

private lemma dualLocal_involutive {L : ℕ} (x : Fin L ⊕ Fin L) :
    dualLocal (dualLocal x) = x := by cases x <;> simp [dualLocal]

private def dualRep4 {L : ℕ} (x : Rep4Idx L) : Rep4Idx L := fun i ↦ dualLocal (x i)

private lemma dualRep4_involutive {L : ℕ} (x : Rep4Idx L) : dualRep4 (dualRep4 x) = x :=
  funext fun i ↦ dualLocal_involutive (x i)

private lemma card_bitSupport_dualRep4 {L : ℕ} (x : Rep4Idx L) :
    (bitSupport (dualRep4 x)).card = 4 - (bitSupport x).card := by
  have hcomp : bitSupport (dualRep4 x) = (bitSupport x)ᶜ := by
    ext i; rw [Finset.mem_compl, mem_bitSupport_iff, mem_bitSupport_iff]
    cases hxi : x i <;> simp [dualRep4, dualLocal, hxi]
  rw [hcomp, Finset.card_compl, Fintype.card_fin]

private lemma rep1DCode_δ_single_neg (L : ℕ) [NeZero L] (b c : Fin L) :
    (rep1DCode L).δ (Pi.single (-c) 1) (-b) = (rep1DCode L).δ (Pi.single b 1) c := by
  have h1 : (fun i : Fin L ↦ Pi.single (M := fun _ ↦ ZMod 2) c 1 (-i)) = Pi.single (-c) 1 := by
    ext i; simp [Pi.single_apply, neg_eq_iff_eq_neg]
  rw [← h1, ← rep1DCode_dual_intertwine, ClassicalCode.dual_δ_apply,
    Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [hc'])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp

private lemma bMat4D_dualRep4 (L : ℕ) [NeZero L] (x y : Rep4Idx L) :
    bMat4D L (dualRep4 y) (dualRep4 x) = bMat4D L x y := by
  classical
  rw [bMat4D, bMat4D, repr_tpBoundaryMap_globalBasis, repr_tpBoundaryMap_globalBasis]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : (∀ i ≠ k, dualRep4 x i = dualRep4 y i) ↔ ∀ i ≠ k, y i = x i :=
    ⟨fun h i hi ↦ (Function.Involutive.injective dualLocal_involutive (h i hi)).symm,
     fun h i hi ↦ congrArg dualLocal (h i hi).symm⟩
  by_cases ho : ∀ i ≠ k, y i = x i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ho) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ho h]
    cases hxk : x k <;> cases hyk : y k
    all_goals simp only [dualRep4, dualLocal, hxk, hyk]
    exact rep1DCode_δ_single_neg L _ _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) ho,
      ite_eq_right_iff.mpr fun h ↦ absurd h ho]

private noncomputable def zCheckEquivT4Idx3 (L : ℕ) :
    (Σ I : {I : Finset (Fin 4) // I.card = 3},
      SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
        (hgpBranch one_le_two I.2).support) ≃ T4Idx L 3 where
  toFun z := ⟨z.2.1, by rw [z.2.2.trans (hgpBranch_support one_le_two z.1.2)]; exact z.1.2⟩
  invFun s := ⟨⟨bitSupport s.1, s.2⟩, ⟨s.1, (hgpBranch_support one_le_two s.2).symm⟩⟩
  left_inv := fun ⟨⟨I₁, hI₁⟩, ⟨s₁, hs₁⟩⟩ ↦ by
    have h1 : bitSupport s₁ = I₁ := hs₁.trans (hgpBranch_support one_le_two hI₁)
    subst h1; rfl
  right_inv _ := rfl

private def dualQubit4D (L : ℕ) : T4Idx L 2 ≃ T4Idx L 2 where
  toFun q := ⟨dualRep4 q.1, by rw [card_bitSupport_dualRep4, q.2]⟩
  invFun q := ⟨dualRep4 q.1, by rw [card_bitSupport_dualRep4, q.2]⟩
  left_inv q := Subtype.ext (dualRep4_involutive q.1)
  right_inv q := Subtype.ext (dualRep4_involutive q.1)

private lemma dualQubit4D_involutive (L : ℕ) (q : T4Idx L 2) :
    dualQubit4D L (dualQubit4D L q) = q :=
  Subtype.ext (dualRep4_involutive q.1)

private noncomputable def dualCheck4D (L : ℕ) :
    T4Idx L 1 ≃
      Σ I : {I : Finset (Fin 4) // I.card = 3},
        SectorBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)
          (hgpBranch one_le_two I.2).support :=
  (Equiv.mk
    (fun j : T4Idx L 1 ↦ ⟨dualRep4 j.1, by rw [card_bitSupport_dualRep4, j.2]⟩)
    (fun s : T4Idx L 3 ↦ ⟨dualRep4 s.1, by rw [card_bitSupport_dualRep4, s.2]⟩)
    (fun j ↦ Subtype.ext (dualRep4_involutive j.1))
    (fun s ↦ Subtype.ext (dualRep4_involutive s.1))).trans (zCheckEquivT4Idx3 L).symm

private lemma toric4DCode_hZ_dualCheck4D (L : ℕ) [NeZero L] (j : T4Idx L 1) (q : T4Idx L 2) :
    (toric4DCode L).hZ (dualCheck4D L j) (dualQubit4D L q) = (toric4DCode L).hX j q := by
  rw [toric4DCode_hZ_apply, toric4DCode_hX_apply]
  exact bMat4D_dualRep4 L q.1 j.1

private lemma mem_xNormalizerCode_iff_comp_dualQubit4D (L : ℕ) [NeZero L]
    (x : T4Idx L 2 → ZMod 2) :
    x ∈ (toric4DCode L).xNormalizerCode ↔
      (x ∘ dualQubit4D L) ∈ (toric4DCode L).zNormalizerCode := by
  rw [CSSCode.mem_xNormalizerCode_iff, CSSCode.mem_zNormalizerCode_iff]
  refine ⟨fun hx ↦ funext fun j ↦ ?_, fun hz ↦ funext fun z ↦ ?_⟩
  · have hj := congrFun hx (dualCheck4D L j)
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at hj ⊢
    rw [← Equiv.sum_comp (dualQubit4D L)] at hj
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [toric4DCode_hZ_dualCheck4D]; rfl).symm.trans hj
  · have hj := congrFun hz ((dualCheck4D L).symm z)
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at hj ⊢
    rw [← Equiv.sum_comp (dualQubit4D L)]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      have hhz := toric4DCode_hZ_dualCheck4D L ((dualCheck4D L).symm z) i
      rw [Equiv.apply_symm_apply] at hhz
      rw [hhz]; rfl).trans hj

private lemma mem_xStabilizerCode_iff_comp_dualQubit4D (L : ℕ) [NeZero L]
    (x : T4Idx L 2 → ZMod 2) :
    x ∈ (toric4DCode L).xStabilizerCode ↔
      (x ∘ dualQubit4D L) ∈ (toric4DCode L).zStabilizerCode := by
  rw [CSSCode.mem_xStabilizerCode_iff, CSSCode.mem_zStabilizerCode_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a ∘ (dualCheck4D L).symm, funext fun q ↦ ?_⟩,
    fun ⟨b, hb⟩ ↦ ⟨b ∘ dualCheck4D L, funext fun q ↦ ?_⟩⟩
  · have hq := congrFun ha (dualQubit4D L q)
    simp only [Matrix.vecMul, dotProduct] at hq ⊢
    rw [← Equiv.sum_comp (dualCheck4D L)]
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      conv_lhs => rw [← dualQubit4D_involutive L q, toric4DCode_hZ_dualCheck4D]).trans hq
  · have hq := congrFun hb (dualQubit4D L q)
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply, dualQubit4D_involutive] at hq ⊢
    rw [← Equiv.sum_comp (dualCheck4D L)] at hq
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [← toric4DCode_hZ_dualCheck4D]).trans hq

private lemma hammingNorm_comp_dualQubit4D (L : ℕ) (x : T4Idx L 2 → ZMod 2) :
    hammingNorm (x ∘ dualQubit4D L) = hammingNorm x := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm, ← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (x ∘ dualQubit4D L) =
      (CSSCode.support x).map (dualQubit4D L).symm.toEmbedding := by
    ext q
    simp only [CSSCode.mem_support_iff, Function.comp_apply, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun hx ↦ ⟨dualQubit4D L q, hx, (dualQubit4D L).symm_apply_apply q⟩,
      fun ⟨q', hx, hq⟩ ↦ by subst hq; simpa using hx⟩
  rw [hsupp, Finset.card_map]

private lemma toric4DCode_xDistENat_eq_zDistENat (L : ℕ) [NeZero L] :
    (toric4DCode L).xDistENat = (toric4DCode L).zDistENat := by
  rw [CSSCode.xDistENat_def, CSSCode.zDistENat_def]
  congr 1; ext d
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hd⟩ ↦ ⟨x ∘ dualQubit4D L,
      ⟨(mem_xNormalizerCode_iff_comp_dualQubit4D L x).mp hx1,
       fun h ↦ hx2 ((mem_xStabilizerCode_iff_comp_dualQubit4D L x).mpr h)⟩,
      by rwa [hammingNorm_comp_dualQubit4D]⟩,
    fun ⟨z, ⟨hz1, hz2⟩, hd⟩ ↦ ⟨z ∘ (dualQubit4D L).symm, ?_, ?_⟩⟩
  · have hcomp : (z ∘ (dualQubit4D L).symm) ∘ dualQubit4D L = z := by ext q; simp
    exact ⟨(mem_xNormalizerCode_iff_comp_dualQubit4D L _).mpr (by rwa [hcomp]),
      fun h ↦ hz2 (by rwa [← hcomp, ← mem_xStabilizerCode_iff_comp_dualQubit4D])⟩
  · rw [← hammingNorm_comp_dualQubit4D L (z ∘ (dualQubit4D L).symm)]
    have hcomp : (z ∘ (dualQubit4D L).symm) ∘ dualQubit4D L = z := by ext q; simp
    rwa [hcomp]

private def eVec {L : ℕ} (i : Fin L) : Fin L → ZMod 2 := Pi.single i 1

private noncomputable def pureSectorVec {L : ℕ}
    (S : Finset (Fin 4)) (b : S → Fin L → ZMod 2) (c : ↑(Sᶜ) → Fin L → ZMod 2) :
    GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) :=
  ⨂ₜ[ZMod 2] i : Fin 4,
    if hi : i ∈ S then (b ⟨i, hi⟩, 0) else (0, c ⟨i, Finset.mem_compl.mpr hi⟩)

private lemma pureSectorVec_mem_tpChainGroup {L : ℕ}
    {S : Finset (Fin 4)} (hS : S.card = 2)
    (b : S → Fin L → ZMod 2) (c : ↑(Sᶜ) → Fin L → ZMod 2) :
    pureSectorVec S b c ∈ tpChainGroup (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2 := by
  rw [tpChainGroup_eq_iSup_sector]
  refine Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩) ?_)
  exact tprod_mem_sectorSubmodule S _ (fun i hi ↦ by simp [hi]) (fun j hj ↦ by simp [hj])

private lemma pureSectorVec_mem_zNormalizerCode {L : ℕ} [NeZero L]
    {S : Finset (Fin 4)} (hS : S.card = 2)
    (b : S → Fin L → ZMod 2) (hb : ∀ u : S, (rep1DCode L).δ (b u) = 0)
    (c : ↑(Sᶜ) → Fin L → ZMod 2) :
    tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2
      ⟨pureSectorVec S b c, pureSectorVec_mem_tpChainGroup hS b c⟩ ∈
      (toric4DCode L).zNormalizerCode := by
  classical
  rw [CSSCode.mem_zNormalizerCode_iff_zSyndrome, toric4DCode_def,
    qbpExplicitCSSCode_zSyndrome, LinearEquiv.symm_apply_apply]
  have h0 : qbpBoundary1 (fun _ : Fin 4 ↦ rep1DCode L) 2 1 one_le_two
      ⟨pureSectorVec S b c, pureSectorVec_mem_tpChainGroup hS b c⟩ = 0 := by
    apply Subtype.ext
    rw [coe_qbpBoundary1_apply, qbpBoundary1Poly_def, ← tpBoundaryPoly_def, ← tpBoundaryMap_def,
      tpBoundaryMap_def, tpBoundaryPoly_eq_sum_delta, map_sum, LinearMap.sum_apply,
      Submodule.coe_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [polyRep_delta]
    change monomialOp (fun _ : Fin 4 ↦ rep1DCode L) {k} (pureSectorVec S b c) = 0
    unfold pureSectorVec
    rw [monomialOp_tprod, PiTensorProduct.tprod_eq_tprodCoeff_one]
    refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ k ?_
    by_cases hk : k ∈ S <;> simp [hk, extDiff_apply, hb]
  rw [h0, map_zero]

private lemma tpBasisEquiv_pureSectorVec_const {L : ℕ} [NeZero L]
    {S : Finset (Fin 4)} (hS : S.card = 2) (q : T4Idx L 2) :
    tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2
      ⟨pureSectorVec S (fun _ _ ↦ 1) (fun _ ↦ eVec 0),
       pureSectorVec_mem_tpChainGroup hS _ _⟩ q =
      if bitSupport q.1 = S ∧ ∀ i ∉ S, q.1 i = .inr 0 then 1 else 0 := by
  classical
  rw [tpBasisEquiv_apply]
  change (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
    (pureSectorVec S (fun _ _ ↦ 1) (fun _ ↦ eVec 0)) q.1 = _
  unfold pureSectorVec
  rw [globalBasis_repr_tprod]
  by_cases hcond : bitSupport q.1 = S ∧ ∀ i ∉ S, q.1 i = .inr 0
  · obtain ⟨hbs, hinr⟩ := hcond
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hbs, hinr⟩ h]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · obtain ⟨b, hqi⟩ := (mem_bitSupport_iff q.1 i).mp (hbs.symm ▸ hi)
      simp [hi, hqi, localSpaceBasis_repr_apply]
    · simp [hi, hinr i hi, eVec, localSpaceBasis_repr_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    have hbad : ∃ i : Fin 4,
        (localSpaceBasis (Fin L) (Fin L)).repr
          (if hi : i ∈ S then (fun _ : Fin L ↦ (1 : ZMod 2), (0 : Fin L → ZMod 2))
           else ((0 : Fin L → ZMod 2), eVec 0)) (q.1 i) = 0 := by
      by_contra hall
      push Not at hall
      have hinr : ∀ i ∉ S, q.1 i = .inr 0 := fun i hi ↦ by
        have hi' := hall i
        cases hqi : q.1 i with
        | inl _ => simp [hi, hqi, localSpaceBasis_repr_apply] at hi'
        | inr c =>
          by_cases hc : c = 0
          · subst hc; rfl
          · simp [hi, hqi, eVec, localSpaceBasis_repr_apply, hc] at hi'
      have hbs : bitSupport q.1 = S :=
        Finset.eq_of_subset_of_card_le
          (fun i hi ↦ by_contra fun hiS ↦ by
            obtain ⟨_, hb⟩ := (mem_bitSupport_iff q.1 i).mp hi
            rw [hinr i hiS] at hb; cases hb)
          (by rw [q.2, hS])
      exact hcond ⟨hbs, hinr⟩
    obtain ⟨i, hi⟩ := hbad
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

private lemma rep1D_const_one_delta_zero (L : ℕ) [NeZero L] :
    (rep1DCode L).δ (fun _ ↦ (1 : ZMod 2)) = 0 := by
  rw [← ClassicalCode.mem_codeSubspace_iff, ker_rep1DCode_eq_repetitionCode,
    TauCeti.mem_repetitionCode]
  exact ⟨1, rfl⟩

/-- `zMembrane4D L` lies in `(toric4DCode L).zNormalizerCode` for all `[NeZero L]`. -/
theorem zMembrane4D_mem_zNormalizerCode (L : ℕ) [NeZero L] :
    zMembrane4D L ∈ (toric4DCode L).zNormalizerCode := by
  let S : Finset (Fin 4) := {0, 1}
  have hS : S.card = 2 := by decide
  have heq : tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2
      ⟨pureSectorVec S (fun _ _ ↦ 1) (fun _ ↦ eVec 0),
       pureSectorVec_mem_tpChainGroup hS _ _⟩ = zMembrane4D L := by
    ext q
    rw [tpBasisEquiv_pureSectorVec_const hS q, zMembrane4D_apply]
    congr 1; apply propext
    refine ⟨fun ⟨hbs, hinr⟩ ↦ ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := (mem_bitSupport_iff q.1 0).mp (hbs.symm ▸ by decide)
      obtain ⟨x₁, hx₁⟩ := (mem_bitSupport_iff q.1 1).mp (hbs.symm ▸ by decide)
      exact ⟨x₀, x₁, Subtype.ext (funext fun i ↦ by
        fin_cases i <;> simp [zPlaquette_val, hx₀, hx₁, hinr 2 (by decide), hinr 3 (by decide)])⟩
    · rintro ⟨x₀, x₁, rfl⟩
      exact ⟨by ext i; fin_cases i <;> simp [S, zPlaquette_val, mem_bitSupport_iff],
        fun i hi ↦ by fin_cases i <;> simp [S, zPlaquette_val] at hi ⊢⟩
  rw [← heq]
  exact pureSectorVec_mem_zNormalizerCode hS _ (fun _ ↦ rep1D_const_one_delta_zero L) _

/-- `xMembrane4D L` lies in `(toric4DCode L).xNormalizerCode` for all `[NeZero L]`. -/
theorem xMembrane4D_mem_xNormalizerCode (L : ℕ) [NeZero L] :
    xMembrane4D L ∈ (toric4DCode L).xNormalizerCode := by
  rw [mem_xNormalizerCode_iff_comp_dualQubit4D]
  let S : Finset (Fin 4) := {2, 3}
  have hS : S.card = 2 := by decide
  have heq : tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2
      ⟨pureSectorVec S (fun _ _ ↦ 1) (fun _ ↦ eVec 0),
       pureSectorVec_mem_tpChainGroup hS _ _⟩ = xMembrane4D L ∘ dualQubit4D L := by
    ext q
    rw [tpBasisEquiv_pureSectorVec_const hS q, Function.comp_apply, xMembrane4D_apply]
    congr 1; apply propext
    refine ⟨fun ⟨hbs, hinr⟩ ↦ ?_, ?_⟩
    · obtain ⟨b₂, hb₂⟩ := (mem_bitSupport_iff q.1 2).mp (hbs.symm ▸ by decide)
      obtain ⟨b₃, hb₃⟩ := (mem_bitSupport_iff q.1 3).mp (hbs.symm ▸ by decide)
      exact ⟨-b₂, -b₃, Subtype.ext (funext fun i ↦ by
        fin_cases i <;> simp [dualQubit4D, dualRep4, dualLocal, dualPlaquette_val,
          hinr 0 (by decide), hinr 1 (by decide), hb₂, hb₃])⟩
    · rintro ⟨y₂, y₃, hy⟩
      have hq : q = (dualQubit4D L).symm (dualPlaquette y₂ y₃) := by
        rw [← hy, Equiv.symm_apply_apply]
      subst hq
      exact ⟨by ext i; fin_cases i <;>
          simp [S, dualQubit4D, dualRep4, dualLocal, dualPlaquette_val, mem_bitSupport_iff],
        fun i hi ↦ by
          fin_cases i <;> simp [S, dualQubit4D, dualRep4, dualLocal, dualPlaquette_val] at hi ⊢⟩
  rw [← heq]
  exact pureSectorVec_mem_zNormalizerCode hS _ (fun _ ↦ rep1D_const_one_delta_zero L) _

/-- `zMembrane4D L` is not a `Z`-stabilizer in `toric4DCode L`. -/
theorem zMembrane4D_notMem_zStabilizerCode (L : ℕ) [NeZero L] :
    zMembrane4D L ∉ (toric4DCode L).zStabilizerCode := by
  intro hz
  have hx := xMembrane4D_mem_xNormalizerCode L
  rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual] at hx
  have h0 := hx _ hz
  rw [dotProduct_comm, xMembrane4D_dotProduct_zMembrane4D] at h0
  exact one_ne_zero h0

/-- `xMembrane4D L` is not an `X`-stabilizer in `toric4DCode L`. -/
theorem xMembrane4D_notMem_xStabilizerCode (L : ℕ) [NeZero L] :
    xMembrane4D L ∉ (toric4DCode L).xStabilizerCode := by
  intro hx
  have hz := zMembrane4D_mem_zNormalizerCode L
  rw [CSSCode.zNormalizerCode_eq_euclideanDual_xStabilizerCode, Submodule.mem_euclideanDual] at hz
  have h0 := hz _ hx
  rw [xMembrane4D_dotProduct_zMembrane4D] at h0
  exact one_ne_zero h0

end Toric4DMembranesAndDuality

/-! ### 3. Künneth Homotopy Lower Bound and Exact 4D Toric Code Distance `L ^ 2` -/

section Toric4DExactDistance

private def rep1DW0 (L : ℕ) [NeZero L] : Submodule (ZMod 2) (Fin L → ZMod 2) where
  carrier := {b | b 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by change c * a 0 = 0; rw [ha, mul_zero]

private noncomputable def rep1DQ0 (L : ℕ) [NeZero L] : Submodule (ZMod 2) (Fin L → ZMod 2) :=
  Submodule.span (ZMod 2) {eVec (0 : Fin L)}

private lemma isCompl_rep1DW0 (L : ℕ) [NeZero L] :
    IsCompl (rep1DCode L).codeSubspace (rep1DW0 L) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun b ⟨hbU, hbW⟩ ↦ ?_, fun b _ ↦ Submodule.mem_sup.mpr
    ⟨Function.const (Fin L) (b 0), ?_, b - Function.const (Fin L) (b 0), ?_, by ext v; simp⟩⟩
  · change b ∈ (rep1DCode L).codeSubspace at hbU
    rw [ker_rep1DCode_eq_repetitionCode, TauCeti.mem_repetitionCode] at hbU
    obtain ⟨a, rfl⟩ := hbU
    have ha : a = 0 := hbW
    subst ha; rfl
  · rw [ker_rep1DCode_eq_repetitionCode, TauCeti.mem_repetitionCode]
    exact ⟨b 0, rfl⟩
  · change (b - Function.const (Fin L) (b 0)) 0 = 0; simp

private lemma isCompl_rep1DQ0 (L : ℕ) [NeZero L] :
    IsCompl (rep1DCode L).syndromeImage (rep1DQ0 L) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun c ⟨hcR, hcQ⟩ ↦ ?_, fun c _ ↦ Submodule.mem_sup.mpr ?_⟩
  · change c ∈ (rep1DCode L).syndromeImage at hcR
    rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode] at hcR
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hcQ
    have hsum : ∑ i : Fin L, (a • eVec (0 : Fin L)) i = a := by simp [eVec, Pi.single_apply]
    rw [hsum] at hcR; subst hcR; simp
  · let s : ZMod 2 := ∑ i : Fin L, c i
    refine ⟨c - s • eVec 0, ?_, s • eVec 0, Submodule.mem_span_singleton.mpr ⟨s, rfl⟩,
      by ext v; simp⟩
    rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin L, s * eVec (0 : Fin L) i = s := by
      rw [← Finset.mul_sum]; simp [eVec]
    rw [hsum, sub_self]

private noncomputable def rep1DDecomp0 (L : ℕ) [NeZero L] : ClassicalCode.Decomp (rep1DCode L) where
  W := rep1DW0 L
  isCompl_W := isCompl_rep1DW0 L
  Q := rep1DQ0 L
  isCompl_Q := isCompl_rep1DQ0 L

private noncomputable def decomp4D (L : ℕ) [NeZero L] :
    Π _ : Fin 4, ClassicalCode.Decomp (rep1DCode L) :=
  fun _ ↦ rep1DDecomp0 L

private lemma localProj_rep1DDecomp0_inl_zero (L : ℕ) [NeZero L] :
    localProj (rep1DDecomp0 L) (localSpaceBasis (Fin L) (Fin L) (.inl 0)) =
      (fun _ ↦ 1, 0) := by
  rw [localSpaceBasis_inl, localProj_apply]
  change ((rep1DCode L).codeSubspace.projection (rep1DW0 L) (isCompl_rep1DW0 L) (eVec 0),
    (rep1DQ0 L).projection (rep1DCode L).syndromeImage (isCompl_rep1DQ0 L).symm 0) = _
  ext i
  · have hsplit : eVec (0 : Fin L) =
        (fun _ : Fin L ↦ (1 : ZMod 2)) + (eVec (0 : Fin L) - fun _ : Fin L ↦ (1 : ZMod 2)) := by
      ext j; simp
    have h1 : (fun _ : Fin L ↦ (1 : ZMod 2)) ∈ (rep1DCode L).codeSubspace := by
      rw [ker_rep1DCode_eq_repetitionCode, TauCeti.mem_repetitionCode]
      exact ⟨1, rfl⟩
    have h2 : (eVec (0 : Fin L) - fun _ : Fin L ↦ (1 : ZMod 2)) ∈ rep1DW0 L := by
      change (eVec (0 : Fin L) - fun _ : Fin L ↦ (1 : ZMod 2)) 0 = 0; simp [eVec]
    rw [hsplit, map_add, Submodule.projection_apply_of_mem_left (isCompl_rep1DW0 L) h1,
      Submodule.projection_apply_of_mem_right (isCompl_rep1DW0 L) h2, add_zero]
  · simp

private lemma localProj_rep1DDecomp0_inl_of_ne (L : ℕ) [NeZero L] {b : Fin L} (hb : b ≠ 0) :
    localProj (rep1DDecomp0 L) (localSpaceBasis (Fin L) (Fin L) (.inl b)) = 0 := by
  rw [localSpaceBasis_inl, localProj_apply]
  change ((rep1DCode L).codeSubspace.projection (rep1DW0 L) (isCompl_rep1DW0 L) (eVec b),
    (rep1DQ0 L).projection (rep1DCode L).syndromeImage (isCompl_rep1DQ0 L).symm 0) = 0
  have hbW : eVec b ∈ rep1DW0 L := by change eVec b 0 = 0; simp [eVec, hb.symm]
  rw [Submodule.projection_apply_of_mem_right (isCompl_rep1DW0 L) hbW, map_zero]
  rfl

private lemma localProj_rep1DDecomp0_inr (L : ℕ) [NeZero L] (c : Fin L) :
    localProj (rep1DDecomp0 L) (localSpaceBasis (Fin L) (Fin L) (.inr c)) = (0, eVec 0) := by
  rw [localSpaceBasis_inr, localProj_apply]
  change ((rep1DCode L).codeSubspace.projection (rep1DW0 L) (isCompl_rep1DW0 L) 0,
    (rep1DQ0 L).projection (rep1DCode L).syndromeImage (isCompl_rep1DQ0 L).symm (eVec c)) = _
  ext i
  · simp
  · have hsplit : eVec c = eVec 0 + (eVec c - eVec 0) := by ext j; simp
    have h1 : eVec (0 : Fin L) ∈ rep1DQ0 L := Submodule.subset_span rfl
    have h2 : (eVec c - eVec 0) ∈ (rep1DCode L).syndromeImage := by
      rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode]
      simp [eVec]
    rw [hsplit, map_add, Submodule.projection_apply_of_mem_left (isCompl_rep1DQ0 L).symm h1,
      Submodule.projection_apply_of_mem_right (isCompl_rep1DQ0 L).symm h2, add_zero]

private noncomputable def harmonicSectorVec (L : ℕ) [NeZero L] (S : Finset (Fin 4)) :
    GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) :=
  ⨂ₜ[ZMod 2] i : Fin 4,
    if i ∈ S then (fun _ : Fin L ↦ (1 : ZMod 2), (0 : Fin L → ZMod 2))
    else ((0 : Fin L → ZMod 2), eVec 0)

private def zCocycle4D {L : ℕ} (S : Finset (Fin 4)) (m : S → Fin L) :
    T4Idx L 2 → ZMod 2 :=
  fun q ↦ if bitSupport q.1 = S ∧ ∀ (i : Fin 4) (hi : i ∈ S), q.1 i = .inl (m ⟨i, hi⟩)
    then 1 else 0

private lemma tpHomologyProj_globalBasis (L : ℕ) [NeZero L] (q : T4Idx L 2) :
    tpHomologyProj (decomp4D L) (globalBasis q.1) =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        zCocycle4D S 0 q • harmonicSectorVec L S := by
  classical
  let S₀ := bitSupport q.1
  have hS₀ : S₀ ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, q.2⟩
  rw [Finset.sum_eq_single S₀ (fun S _ hS ↦ by
      rw [zCocycle4D, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hS, zero_smul])
    (fun h ↦ absurd hS₀ h)]
  rw [globalBasis_apply, tpHomologyProj_tprod]
  by_cases h0 : ∀ (i : Fin 4) (hi : i ∈ S₀), q.1 i = .inl 0
  · rw [zCocycle4D, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, h0⟩ h, one_smul]
    refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
    by_cases hi : i ∈ S₀
    · rw [h0 i hi, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      exact localProj_rep1DDecomp0_inl_zero L
    · cases hqi : q.1 i with
      | inl b => exact absurd ((mem_bitSupport_iff q.1 i).mpr ⟨b, hqi⟩) hi
      | inr c =>
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact localProj_rep1DDecomp0_inr L c
  · rw [zCocycle4D, ite_eq_right_iff.mpr fun h ↦ absurd h.2 h0, zero_smul]
    push Not at h0
    obtain ⟨i, hi, hne⟩ := h0
    obtain ⟨b, hqi⟩ := (mem_bitSupport_iff q.1 i).mp hi
    rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
    refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ i ?_
    change localProj (rep1DDecomp0 L) (localSpaceBasis (Fin L) (Fin L) (q.1 i)) = 0
    rw [hqi]
    exact localProj_rep1DDecomp0_inl_of_ne L (fun hb0 ↦ hne (hb0 ▸ hqi))

private lemma coe_tpBasisEquiv_symm {d : ℕ} (L : ℕ) (u : T4Idx L d → ZMod 2) :
    ((tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) d).symm u :
      GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)) =
      ∑ x : T4Idx L d, u x • globalBasis x.1 := by
  classical
  let eSymm := (tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) d).symm.toLinearMap
  have hu : u = ∑ x : T4Idx L d, u x • Pi.single x (1 : ZMod 2) := by
    funext x'; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : eSymm u = ∑ x : T4Idx L d, u x • eSymm (Pi.single x (1 : ZMod 2)) := by
    conv_lhs => rw [hu]
    simp_rw [map_sum, map_smul]
  rw [show ((tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) d).symm u :
      GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)) = (eSymm u).1 from rfl,
    h1, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Submodule.coe_smul_of_tower, LinearEquiv.coe_toLinearMap, tpBasisEquiv_symm_single]

private lemma tpBoundaryMap_mem_zStabilizerCode (L : ℕ) [NeZero L]
    {w : GlobalSpace (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L)}
    (hw : w ∈ tpChainGroup (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 3) :
    tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2
      ⟨tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) w,
       tpBoundaryMap_mem_tpChainGroup _ 2 hw⟩ ∈ (toric4DCode L).zStabilizerCode := by
  classical
  let e3 := tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 3
  let u := e3 ⟨w, hw⟩
  have hw_eq : w = ∑ x : T4Idx L 3, u x • globalBasis x.1 :=
    (congrArg Subtype.val (e3.symm_apply_apply ⟨w, hw⟩)).symm.trans (coe_tpBasisEquiv_symm L u)
  rw [CSSCode.mem_zStabilizerCode_iff]
  refine ⟨u ∘ zCheckEquivT4Idx3 L, funext fun q ↦ ?_⟩
  rw [Matrix.vecMul, dotProduct, ← Equiv.sum_comp (zCheckEquivT4Idx3 L).symm, tpBasisEquiv_apply]
  have hrhs : (globalBasis (Bit := fun _ : Fin 4 ↦ Fin L) (Check := fun _ : Fin 4 ↦ Fin L)).repr
      (tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) w) q.1 =
      ∑ x : T4Idx L 3, u x * bMat4D L x.1 q.1 := by
    conv_lhs => rw [hw_eq]
    rw [map_sum, ← Module.Basis.coord_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [map_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.comp_apply, Equiv.apply_symm_apply, toric4DCode_hZ_apply]
  rfl

private lemma exists_zCocycle4D_dotProduct_ne_zero (L : ℕ) [NeZero L]
    {z : T4Idx L 2 → ZMod 2}
    (hz_norm : z ∈ (toric4DCode L).zNormalizerCode)
    (hz_nStab : z ∉ (toric4DCode L).zStabilizerCode) :
    ∃ (S : Finset (Fin 4)) (_ : S.card = 2), zCocycle4D S 0 ⬝ᵥ z ≠ 0 := by
  classical
  let e2 := tpBasisEquiv (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2
  let zv := e2.symm z
  have hbd : tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L) zv.1 = 0 := by
    have hsyn : (toric4DCode L).zSyndrome z = 0 :=
      (CSSCode.mem_zNormalizerCode_iff_zSyndrome _ z).mp hz_norm
    rw [toric4DCode_def, qbpExplicitCSSCode_zSyndrome] at hsyn
    have hq0 : qbpBoundary1 (fun _ : Fin 4 ↦ rep1DCode L) 2 1 one_le_two zv = 0 :=
      (tpBasisEquiv _ _ 1).injective (by simpa [zv] using hsyn)
    have hcoe := congrArg Subtype.val hq0
    rwa [coe_qbpBoundary1_apply, qbpBoundary1Poly_def, ← tpBoundaryPoly_def,
      ← tpBoundaryMap_def] at hcoe
  by_contra hno
  push Not at hno
  have hproj0 : tpHomologyProj (decomp4D L) zv.1 = 0 := by
    rw [coe_tpBasisEquiv_symm L z, map_sum]
    simp_rw [map_smul, tpHomologyProj_globalBasis, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hsum : (∑ q : T4Idx L 2, z q • (zCocycle4D S 0 q • harmonicSectorVec L S)) =
        (zCocycle4D S 0 ⬝ᵥ z) • harmonicSectorVec L S := by
      rw [dotProduct, Finset.sum_smul]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, mul_comm]
    rw [hsum, hno S (Finset.mem_powersetCard.mp hS).2, zero_smul]
  have hhom := LinearMap.congr_fun
    (tpBoundaryMap_comp_tpHomotopy_add (decomp4D L) (C := fun _ : Fin 4 ↦ rep1DCode L)) zv.1
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hbd, map_zero, add_zero, hproj0, sub_zero] at hhom
  have hw_mem := tpHomotopy_mem_tpChainGroup (decomp4D L) (C := fun _ : Fin 4 ↦ rep1DCode L) 2 zv.2
  have hzv_sub : zv = ⟨tpBoundaryMap (fun _ : Fin 4 ↦ rep1DCode L)
      (tpHomotopy (decomp4D L) zv.1), tpBoundaryMap_mem_tpChainGroup _ 2 hw_mem⟩ :=
    Subtype.ext hhom.symm
  exact hz_nStab (by
    rw [← e2.apply_symm_apply z]
    change e2 zv ∈ _
    rw [hzv_sub]
    exact tpBoundaryMap_mem_zStabilizerCode L hw_mem)

private lemma sum_rep1D_δ_single (L : ℕ) [NeZero L] (b : Fin L) :
    ∑ c : Fin L, (rep1DCode L).δ (Pi.single b 1) c = 0 := by
  have hmem : (rep1DCode L).δ (Pi.single b 1) ∈ (rep1DCode L).syndromeImage := by
    rw [ClassicalCode.syndromeImage_def]; exact ⟨Pi.single b 1, rfl⟩
  rwa [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode] at hmem

private lemma zCocycle4D_update_dotProduct (L : ℕ) [NeZero L]
    {z : T4Idx L 2 → ZMod 2} (hz_norm : z ∈ (toric4DCode L).zNormalizerCode)
    {S : Finset (Fin 4)} (hS : S.card = 2) (m : S → Fin L) (u₀ : S) :
    zCocycle4D S (Function.update m u₀ (m u₀ + 1)) ⬝ᵥ z = zCocycle4D S m ⬝ᵥ z := by
  classical
  have herase_card : (S.erase u₀.1).card = 1 := by rw [Finset.card_erase_of_mem u₀.2, hS]
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp herase_card
  have hi₁_mem : i₁ ∈ S.erase u₀.1 := hi₁_eq ▸ Finset.mem_singleton_self i₁
  have hi₁_ne : i₁ ≠ u₀.1 := (Finset.mem_erase.mp hi₁_mem).1
  have hi₁S : i₁ ∈ S := (Finset.mem_erase.mp hi₁_mem).2
  let u₁ : S := ⟨i₁, hi₁S⟩
  have hu₁_ne : u₁ ≠ u₀ := fun h ↦ hi₁_ne (congrArg Subtype.val h)
  have hS_eq : S = insert u₀.1 {i₁} := by rw [← hi₁_eq, Finset.insert_erase u₀.2]
  have hS_elem {i : Fin 4} (hiS : i ∈ S) (h0 : i ≠ u₀.1) : i = i₁ := by
    have hi' := hiS; rw [hS_eq] at hi'
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hi').resolve_left h0)
  let rawLink (t : ↑(Sᶜ) → Fin L) (i : Fin 4) : Fin L ⊕ Fin L :=
    if h1 : i = i₁ then .inl (m u₁)
    else if h0 : i = u₀.1 then .inr (m u₀ + 1)
    else .inr (t ⟨i, Finset.mem_compl.mpr fun hiS ↦ h1 (hS_elem hiS h0)⟩)
  let linkOf (t : ↑(Sᶜ) → Fin L) : T4Idx L 1 := ⟨rawLink t, by
    have hbs : bitSupport (rawLink t) = {i₁} := by
      ext i; rw [mem_bitSupport_iff, Finset.mem_singleton]
      by_cases h1 : i = i₁
      · subst h1; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨m u₁, by simp [rawLink]⟩⟩
      · by_cases h0 : i = u₀.1 <;> simp [rawLink, h1, h0, hi₁_ne.symm]
    rw [hbs, Finset.card_singleton]⟩
  have hlink_i1 (t) : (linkOf t).1 i₁ = .inl (m u₁) := by
    simp [linkOf, rawLink]
  have hlink_i0 (t) : (linkOf t).1 u₀.1 = .inr (m u₀ + 1) := by
    simp [linkOf, rawLink, hi₁_ne.symm]
  have hlink_out (t) {k : Fin 4} (hkS : k ∉ S) :
      (linkOf t).1 k = .inr (t ⟨k, Finset.mem_compl.mpr hkS⟩) := by
    have hk1 : k ≠ i₁ := fun h ↦ hkS (h ▸ hi₁S)
    have hk0 : k ≠ u₀.1 := fun h ↦ hkS (h ▸ u₀.2)
    simp [linkOf, rawLink, hk1, hk0]
  have hcob (q : T4Idx L 2) :
      (∑ t : ↑(Sᶜ) → Fin L, (toric4DCode L).hX (linkOf t) q) =
        zCocycle4D S m q + zCocycle4D S (Function.update m u₀ (m u₀ + 1)) q := by
    let term (t : ↑(Sᶜ) → Fin L) (k : Fin 4) : ZMod 2 :=
      if ∀ i ≠ k, (linkOf t).1 i = q.1 i then
        match q.1 k, (linkOf t).1 k with
        | .inl b, .inr c => (rep1DCode L).δ (Pi.single b 1) c
        | _, _ => 0
      else 0
    have hb_eq (t) : (toric4DCode L).hX (linkOf t) q = ∑ k : Fin 4, term t k := by
      rw [toric4DCode_hX_apply, repr_tpBoundaryMap_globalBasis]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]
      split_ifs <;> cases q.1 k <;> cases (linkOf t).1 k <;> rfl
    simp_rw [hb_eq]; rw [Finset.sum_comm]
    have hsplit : (∑ k : Fin 4, ∑ t : ↑(Sᶜ) → Fin L, term t k) =
        ∑ t : ↑(Sᶜ) → Fin L, term t u₀.1 := by
      refine Finset.sum_eq_single u₀.1 (fun k _ hku ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      by_cases hkS : k ∈ S
      · have hki1 : k = i₁ := hS_elem hkS hku
        subst k
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        dsimp only [term]
        split_ifs
        · cases q.1 i₁ <;> simp [hlink_i1 t]
        · rfl
      · let k' : ↑(Sᶜ) := ⟨k, Finset.mem_compl.mpr hkS⟩
        by_cases hex : ∃ t₀ : ↑(Sᶜ) → Fin L, ∀ i ≠ k, (linkOf t₀).1 i = q.1 i
        · obtain ⟨t₀, ht₀⟩ := hex
          have hqk_inl : ∃ b : Fin L, q.1 k = .inl b := by
            cases hqk : q.1 k with
            | inl b => exact ⟨b, rfl⟩
            | inr c =>
              exfalso
              have hbs_sub : bitSupport q.1 ⊆ {i₁} := fun i hi ↦ by
                rw [Finset.mem_singleton]; by_contra hne
                obtain ⟨b', hqi⟩ := (mem_bitSupport_iff q.1 i).mp hi
                by_cases hik : i = k
                · subst hik; rw [hqk] at hqi; cases hqi
                · have hli := ht₀ i hik; rw [hqi] at hli
                  by_cases hiS : i ∈ S
                  · have hi' := hiS; rw [hS_eq] at hi'
                    rcases Finset.mem_insert.mp hi' with hiu0 | hii1
                    · rw [hiu0, hlink_i0 t₀] at hli; cases hli
                    · exact hne (Finset.mem_singleton.mp hii1)
                  · rw [hlink_out t₀ hiS] at hli; cases hli
              have hcard := Finset.card_le_card hbs_sub
              rw [q.2, Finset.card_singleton] at hcard; omega
          obtain ⟨b, hqb⟩ := hqk_inl
          have hfilt : (∑ t : ↑(Sᶜ) → Fin L, term t k) =
              ∑ t ∈ Finset.univ.filter (fun t : ↑(Sᶜ) → Fin L ↦
                ∀ i ≠ k, (linkOf t).1 i = q.1 i), term t k := by
            symm
            refine Finset.sum_filter_of_ne fun t _ ht ↦ ?_
            by_contra hnot
            exact ht (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
          have hbij : (∑ t ∈ Finset.univ.filter (fun t : ↑(Sᶜ) → Fin L ↦
                ∀ i ≠ k, (linkOf t).1 i = q.1 i), term t k) =
              ∑ c : Fin L, (rep1DCode L).δ (Pi.single b 1) c := by
            refine Finset.sum_bij (fun t _ ↦ t k') (fun _ _ ↦ Finset.mem_univ _)
              (fun t₁ ht₁ t₂ ht₂ heq ↦ funext fun ⟨j, hj⟩ ↦ ?_)
              (fun c _ ↦ ⟨Function.update t₀ k' c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun i hik ↦ ?_⟩, by simp⟩) (fun t ht ↦ ?_)
            · by_cases hjk : j = k
              · exact (congrArg t₁ (Subtype.ext hjk)).trans
                  (heq.trans (congrArg t₂ (Subtype.ext hjk.symm)))
              · have h1 := (Finset.mem_filter.mp ht₁).2 j hjk
                have h2 := (Finset.mem_filter.mp ht₂).2 j hjk
                rw [hlink_out t₁ (Finset.mem_compl.mp hj)] at h1
                rw [hlink_out t₂ (Finset.mem_compl.mp hj)] at h2
                exact Sum.inr.inj (h1.trans h2.symm)
            · by_cases hiS : i ∈ S
              · by_cases h1 : i = i₁
                · subst i; simpa [hlink_i1] using ht₀ i₁ hik
                · have hiu0 : i = u₀.1 := by
                    have hi' := hiS; rw [hS_eq] at hi'
                    exact (Finset.mem_insert.mp hi').resolve_right
                      (Finset.notMem_singleton.mpr h1)
                  subst i; simpa [hlink_i0] using ht₀ u₀.1 hik
              · have hne' : (⟨i, Finset.mem_compl.mpr hiS⟩ : ↑(Sᶜ)) ≠ k' :=
                  fun h ↦ hik (congrArg Subtype.val h)
                rw [hlink_out _ hiS, Function.update_of_ne hne', ← hlink_out t₀ hiS]
                exact ht₀ i hik
            · dsimp only [term]
              split_ifs with hcond
              · rw [hqb, hlink_out t hkS]
              · exact absurd (Finset.mem_filter.mp ht).2 hcond
          rw [hfilt, hbij, sum_rep1D_δ_single]
        · refine Finset.sum_eq_zero fun t _ ↦ ?_
          dsimp only [term]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨t, h⟩ hex
    rw [hsplit]
    by_cases hbase : bitSupport q.1 = S ∧ q.1 i₁ = .inl (m u₁)
    · obtain ⟨hbs, hqi₁⟩ := hbase
      obtain ⟨b, hqu₀⟩ := (mem_bitSupport_iff q.1 u₀.1).mp (hbs.symm ▸ u₀.2)
      have hc_ex : ∀ j : ↑(Sᶜ), ∃ c : Fin L, q.1 j.1 = .inr c := fun ⟨j, hj⟩ ↦ by
        cases hqj : q.1 j with
        | inl b' =>
          exact absurd (hbs ▸ (mem_bitSupport_iff q.1 j).mpr ⟨b', hqj⟩) (Finset.mem_compl.mp hj)
        | inr c => exact ⟨c, rfl⟩
      let c_q : ↑(Sᶜ) → Fin L := fun j ↦ (hc_ex j).choose
      have hc_q : ∀ j : ↑(Sᶜ), q.1 j.1 = .inr (c_q j) := fun j ↦ (hc_ex j).choose_spec
      have huniq (t : ↑(Sᶜ) → Fin L) : (∀ i ≠ u₀.1, (linkOf t).1 i = q.1 i) ↔ t = c_q := by
        refine ⟨fun ht ↦ funext fun ⟨j, hj⟩ ↦ ?_, fun ht i hi ↦ ?_⟩
        · have hj0 : j ≠ u₀.1 := fun h ↦ Finset.mem_compl.mp hj (h ▸ u₀.2)
          have htj := ht j hj0
          rw [hlink_out t (Finset.mem_compl.mp hj), hc_q ⟨j, hj⟩] at htj
          exact Sum.inr.inj htj
        · subst ht
          by_cases hiS : i ∈ S
          · have hii1 : i = i₁ := hS_elem hiS hi
            rw [hii1, hlink_i1, hqi₁]
          · rw [hlink_out c_q hiS, hc_q ⟨i, Finset.mem_compl.mpr hiS⟩]
      rw [Finset.sum_eq_single c_q (fun t _ ht ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ((huniq t).mp h) ht)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp only [term]
      split_ifs with hcond
      · rw [hqu₀, hlink_i0 c_q]
        dsimp only
        rw [rep1DCode_δ_single]
        have hcond1 : (bitSupport q.1 = S ∧ ∀ (i : Fin 4) (hi : i ∈ S), q.1 i = .inl (m ⟨i, hi⟩)) ↔
            m u₀ + 1 = b + 1 := by
          refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun heq ↦ ⟨hbs, fun i hi ↦ ?_⟩⟩
          · have h0 := hall u₀.1 u₀.2; rw [hqu₀, Sum.inl.injEq] at h0; rw [h0]
          · by_cases hi0 : i = u₀.1
            · subst i; exact hqu₀.trans (congrArg Sum.inl (add_right_cancel heq.symm))
            · have hii1 : i = i₁ := hS_elem hi hi0
              subst i; exact hqi₁
        have hcond2 : (bitSupport q.1 = S ∧
            ∀ (i : Fin 4) (hi : i ∈ S), q.1 i = .inl (Function.update m u₀ (m u₀ + 1) ⟨i, hi⟩)) ↔
            m u₀ + 1 = b := by
          refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun heq ↦ ⟨hbs, fun i hi ↦ ?_⟩⟩
          · have h0 := hall u₀.1 u₀.2
            simp only [Function.update_self, hqu₀, Sum.inl.injEq] at h0; exact h0.symm
          · by_cases hi0 : i = u₀.1
            · subst i; simp [hqu₀, heq]
            · have hii1 : i = i₁ := hS_elem hi hi0
              subst i
              change q.1 i₁ = .inl (Function.update m u₀ (m u₀ + 1) u₁)
              rw [Function.update_of_ne hu₁_ne, hqi₁]
        have h1_eq : zCocycle4D S m q = if m u₀ + 1 = b + 1 then 1 else 0 := by
          by_cases hc : m u₀ + 1 = b + 1
          · rw [zCocycle4D, ite_eq_left_iff.mpr fun h ↦ absurd (hcond1.mpr hc) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          · rw [zCocycle4D, ite_eq_right_iff.mpr fun h ↦ absurd (hcond1.mp h) hc,
              ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        have h2_eq : zCocycle4D S (Function.update m u₀ (m u₀ + 1)) q =
            if m u₀ + 1 = b then 1 else 0 := by
          by_cases hc : m u₀ + 1 = b
          · rw [zCocycle4D, ite_eq_left_iff.mpr fun h ↦ absurd (hcond2.mpr hc) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          · rw [zCocycle4D, ite_eq_right_iff.mpr fun h ↦ absurd (hcond2.mp h) hc,
              ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        rw [h1_eq, h2_eq, add_comm]
      · exact absurd ((huniq c_q).mpr rfl) hcond
    · have hno_t : ∀ t : ↑(Sᶜ) → Fin L, ¬ (∀ i ≠ u₀.1, (linkOf t).1 i = q.1 i) := fun t ht ↦ by
        apply hbase
        refine ⟨Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [q.2, hS]), ?_⟩
        · by_contra hiS
          have hi0 : i ≠ u₀.1 := fun h ↦ hiS (h ▸ u₀.2)
          obtain ⟨b', hqi⟩ := (mem_bitSupport_iff q.1 i).mp hi
          have hti := ht i hi0; rw [hlink_out t hiS, hqi] at hti; cases hti
        · have ht1 := ht i₁ hi₁_ne; rw [hlink_i1 t] at ht1; exact ht1.symm
      have hlhs : (∑ t : ↑(Sᶜ) → Fin L, term t u₀.1) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno_t t)
      have hz1 : zCocycle4D S m q = 0 := ite_eq_right_iff.mpr fun ⟨hbs, hall⟩ ↦
        absurd ⟨hbs, by simpa using hall i₁ hi₁S⟩ hbase
      have hz2 : zCocycle4D S (Function.update m u₀ (m u₀ + 1)) q = 0 :=
        ite_eq_right_iff.mpr fun ⟨hbs, hall⟩ ↦
          absurd ⟨hbs, by simpa [u₁, Function.update_of_ne hu₁_ne] using hall i₁ hi₁S⟩ hbase
      rw [hlhs, hz1, hz2, add_zero]
  have hdot_sum : (zCocycle4D S m + zCocycle4D S (Function.update m u₀ (m u₀ + 1))) ⬝ᵥ z = 0 := by
    rw [dotProduct]
    have hrew : (∑ q : T4Idx L 2,
          (zCocycle4D S m + zCocycle4D S (Function.update m u₀ (m u₀ + 1))) q * z q) =
        ∑ t : ↑(Sᶜ) → Fin L, ∑ q : T4Idx L 2, (toric4DCode L).hX (linkOf t) q * z q := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [Pi.add_apply, ← hcob q, Finset.sum_mul]
    rw [hrew]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hx := congrFun ((CSSCode.mem_zNormalizerCode_iff _ z).mp hz_norm) (linkOf t)
    rwa [Matrix.mulVec_apply, dotProduct] at hx
  rw [add_dotProduct] at hdot_sum
  calc zCocycle4D S (Function.update m u₀ (m u₀ + 1)) ⬝ᵥ z
      = (zCocycle4D S m ⬝ᵥ z + zCocycle4D S m ⬝ᵥ z) +
          zCocycle4D S (Function.update m u₀ (m u₀ + 1)) ⬝ᵥ z := by
        rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, zero_add]
    _ = zCocycle4D S m ⬝ᵥ z := by rw [add_assoc, hdot_sum, add_zero]

private lemma fin_induction {L : ℕ} [NeZero L] {P : Fin L → Prop}
    (h0 : P 0) (hstep : ∀ x : Fin L, P x → P (x + 1)) (x : Fin L) : P x := by
  have hnat : ∀ n : ℕ, P (Fin.ofNat L n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hsucc : Fin.ofNat L n + 1 = Fin.ofNat L (n + 1) := by
        ext
        simp [Fin.val_add, Nat.add_mod]
      exact hsucc ▸ hstep _ ih
  have hx : Fin.ofNat L x.1 = x := Fin.ext (Nat.mod_eq_of_lt x.2)
  exact hx ▸ hnat x.1

private lemma zCocycle4D_all_dotProduct_ne_zero (L : ℕ) [NeZero L]
    {z : T4Idx L 2 → ZMod 2} (hz_norm : z ∈ (toric4DCode L).zNormalizerCode)
    {S : Finset (Fin 4)} (hS : S.card = 2) (h0 : zCocycle4D S 0 ⬝ᵥ z ≠ 0) :
    ∀ m : S → Fin L, zCocycle4D S m ⬝ᵥ z ≠ 0 := by
  intro m
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let u₀ : S := ⟨i₀, hi₀⟩
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi₀, hS])
  have hi₁_mem : i₁ ∈ S.erase i₀ := hi₁_eq ▸ Finset.mem_singleton_self i₁
  have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_mem).1
  let u₁ : S := ⟨i₁, (Finset.mem_erase.mp hi₁_mem).2⟩
  have hu₁_ne : u₁ ≠ u₀ := fun h ↦ hi₁_ne (congrArg Subtype.val h)
  have hS_eq : S = insert i₀ {i₁} := by rw [← hi₁_eq, Finset.insert_erase hi₀]
  have hstep1 : zCocycle4D S (Function.update (0 : S → Fin L) u₀ (m u₀)) ⬝ᵥ z ≠ 0 := by
    refine fin_induction
      (P := fun a ↦ zCocycle4D S (Function.update (0 : S → Fin L) u₀ a) ⬝ᵥ z ≠ 0)
      ?_ (fun a ih ↦ ?_) (m u₀)
    · have hupd0 : Function.update (0 : S → Fin L) u₀ 0 = (0 : S → Fin L) :=
        funext fun u ↦ by by_cases h : u = u₀ <;> simp [h]
      rwa [hupd0]
    · have hinv :=
        zCocycle4D_update_dotProduct L hz_norm hS (Function.update (0 : S → Fin L) u₀ a) u₀
      simp only [Function.update_self, Function.update_idem] at hinv
      rwa [hinv]
  have hstep2 :
      zCocycle4D S (Function.update (Function.update (0 : S → Fin L) u₀ (m u₀)) u₁ (m u₁)) ⬝ᵥ z ≠
        0 := by
    refine fin_induction
      (P := fun b ↦ zCocycle4D S
        (Function.update (Function.update (0 : S → Fin L) u₀ (m u₀)) u₁ b) ⬝ᵥ z ≠ 0)
      ?_ (fun b ih ↦ ?_) (m u₁)
    · have hupd0 : Function.update (Function.update (0 : S → Fin L) u₀ (m u₀)) u₁ 0 =
          Function.update (0 : S → Fin L) u₀ (m u₀) := funext fun u ↦ by
        by_cases h1 : u = u₁
        · subst h1; rw [Function.update_self, Function.update_of_ne hu₁_ne]; rfl
        · rw [Function.update_of_ne h1]
      rwa [hupd0]
    · have hinv := zCocycle4D_update_dotProduct L hz_norm hS
        (Function.update (Function.update (0 : S → Fin L) u₀ (m u₀)) u₁ b) u₁
      simp only [Function.update_self, Function.update_idem] at hinv
      rwa [hinv]
  have hm_eq : Function.update (Function.update (0 : S → Fin L) u₀ (m u₀)) u₁ (m u₁) = m :=
    funext fun ⟨i, hi⟩ ↦ by
      have hi' := hi; rw [hS_eq] at hi'
      rcases Finset.mem_insert.mp hi' with h_eq0 | hi''
      · have hu_eq : (⟨i, hi⟩ : S) = u₀ := Subtype.ext h_eq0
        rw [hu_eq, Function.update_of_ne hu₁_ne.symm, Function.update_self]
      · have hu_eq : (⟨i, hi⟩ : S) = u₁ := Subtype.ext (Finset.mem_singleton.mp hi'')
        rw [hu_eq, Function.update_self]
  rwa [← hm_eq]

private lemma le_hammingNorm_of_mem_zNormalizerCode (L : ℕ) [NeZero L]
    {z : T4Idx L 2 → ZMod 2}
    (hz_norm : z ∈ (toric4DCode L).zNormalizerCode)
    (hz_nStab : z ∉ (toric4DCode L).zStabilizerCode) :
    L ^ 2 ≤ hammingNorm z := by
  classical
  obtain ⟨S, hS, h0⟩ := exists_zCocycle4D_dotProduct_ne_zero L hz_norm hz_nStab
  have hall := zCocycle4D_all_dotProduct_ne_zero L hz_norm hS h0
  have hex_q : ∀ m : S → Fin L, ∃ q : {q : T4Idx L 2 // q ∈ CSSCode.support z},
      zCocycle4D S m q.1 ≠ 0 := fun m ↦ by
    have hne := hall m; rw [dotProduct] at hne
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [mul_ne_zero_iff] at hq
    exact ⟨⟨q, CSSCode.mem_support_iff.mpr hq.2⟩, hq.1⟩
  choose f hf using hex_q
  have hinj : Function.Injective f := fun m₁ m₂ heq ↦ funext fun ⟨i, hi⟩ ↦ by
    have h1 := hf m₁; have h2 := hf m₂; rw [heq] at h1
    have hc1 : ∀ (j : Fin 4) (hj : j ∈ S), (f m₂).1.1 j = .inl (m₁ ⟨j, hj⟩) := by
      by_contra hno; exact h1 (ite_eq_right_iff.mpr fun h ↦ absurd h.2 hno)
    have hc2 : ∀ (j : Fin 4) (hj : j ∈ S), (f m₂).1.1 j = .inl (m₂ ⟨j, hj⟩) := by
      by_contra hno; exact h2 (ite_eq_right_iff.mpr fun h ↦ absurd h.2 hno)
    exact Sum.inl.inj ((hc1 i hi).symm.trans (hc2 i hi))
  calc L ^ 2 = L ^ S.card := by rw [hS]
    _ = Fintype.card (S → Fin L) := by simp
    _ ≤ Fintype.card {q : T4Idx L 2 // q ∈ CSSCode.support z} :=
      Fintype.card_le_of_injective f hinj
    _ = (CSSCode.support z).card := Fintype.card_coe _
    _ = hammingNorm z := CSSCode.card_support_eq_hammingNorm z

/-- **Exact `Z`-distance in `ℕ∞` of `toric4DCode L`**: `(toric4DCode L).zDistENat = (L ^ 2 : ℕ)`. -/
theorem toric4DCode_zDistENat (L : ℕ) [NeZero L] :
    (toric4DCode L).zDistENat = (L ^ 2 : ℕ) := by
  refine le_antisymm ?_ ?_
  · calc (toric4DCode L).zDistENat
        ≤ (hammingNorm (zMembrane4D L) : ℕ∞) :=
          CSSCode.zDistENat_le_hammingNorm
            (zMembrane4D_mem_zNormalizerCode L)
            (zMembrane4D_notMem_zStabilizerCode L)
      _ = (L ^ 2 : ℕ) := by rw [hammingNorm_zMembrane4D]
  · rw [CSSCode.le_zDistENat_iff]
    intro z hz_norm hz_nStab
    exact Nat.cast_le.mpr (le_hammingNorm_of_mem_zNormalizerCode L hz_norm hz_nStab)

/-- **Exact `X`-distance in `ℕ∞` of `toric4DCode L`**: `(toric4DCode L).xDistENat = (L ^ 2 : ℕ)`. -/
theorem toric4DCode_xDistENat (L : ℕ) [NeZero L] :
    (toric4DCode L).xDistENat = (L ^ 2 : ℕ) := by
  rw [toric4DCode_xDistENat_eq_zDistENat, toric4DCode_zDistENat]

/-- **Exact `Z`-distance of `toric4DCode L`**: `(toric4DCode L).zDist = L ^ 2`. -/
theorem toric4DCode_zDist (L : ℕ) [NeZero L] : (toric4DCode L).zDist = L ^ 2 := by
  rw [CSSCode.zDist_def, toric4DCode_zDistENat, ENat.toNat_natCast]

/-- **Exact `X`-distance of `toric4DCode L`**: `(toric4DCode L).xDist = L ^ 2`. -/
theorem toric4DCode_xDist (L : ℕ) [NeZero L] : (toric4DCode L).xDist = L ^ 2 := by
  rw [CSSCode.xDist_def, toric4DCode_xDistENat, ENat.toNat_natCast]

/-- **Exact CSS distance of `toric4DCode L`**: `(toric4DCode L).dist = L ^ 2`. -/
theorem toric4DCode_dist (L : ℕ) [NeZero L] : (toric4DCode L).dist = L ^ 2 := by
  rw [CSSCode.dist_def, toric4DCode_xDist, toric4DCode_zDist, min_self]

/-- Complete code parameters `[[6 * L ^ 4, 6, L ^ 2]]` of the 4D toric code `toric4DCode L`. -/
theorem toric4DCode_params (L : ℕ) [NeZero L] :
    (toric4DCode L).Commutes ∧
      Fintype.card (TPBasisIdx (fun _ : Fin 4 ↦ Fin L) (fun _ : Fin 4 ↦ Fin L) 2) = 6 * L ^ 4 ∧
      (toric4DCode L).logicalDim = 6 ∧
      (toric4DCode L).zDist = L ^ 2 ∧
      (toric4DCode L).xDist = L ^ 2 ∧
      (toric4DCode L).dist = L ^ 2 :=
  ⟨toric4DCode_commutes L, toric4DCode_card_qubits L, toric4DCode_logicalDim L,
    toric4DCode_zDist L, toric4DCode_xDist L, toric4DCode_dist L⟩

end Toric4DExactDistance

end Papers.arxiv_2601_22363
