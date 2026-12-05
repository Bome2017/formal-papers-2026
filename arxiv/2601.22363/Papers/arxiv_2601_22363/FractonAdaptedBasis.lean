module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.FractonQBP

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Pivot-Adapted Bases for `(p, p - 1, 0)` Fracton QBP Codes

Formalizes the `(p, p - 1, 0)` fracton QBP code `fractonQBPCode p L` built from `p` copies of
`rep1DCode L`, proves CSS commutativity and physical qubit count `p * L ^ p`, and constructs
pivot-adapted `rep1DCode` decompositions and tensor product bases parameterized by
`m : Fin p → Fin L` (`arXiv:2601.22363v1`, `QBP20260129.tex:182, 265`).

## Main declarations

* `Papers.arxiv_2601_22363.fractonQBPCode`, `fractonQBPCode_commutes`,
  `card_fractonQBPCode_qubits`.
* `Papers.arxiv_2601_22363.rep1DW`, `rep1DQ`, `rep1DDecomp`, `rep1DBitBasis`, `rep1DCheckBasis`,
  `adaptedLocalBasis`, `adaptedGlobalBasis`, `adaptedTPBasis`, `adaptedEBasis`, `adaptedCBasis`,
  `adaptedTopBasis`.
* `Papers.arxiv_2601_22363.qbpBoundary1_adaptedEBasis`, `branchMap_adaptedTopBasis`.

## Source correspondence

* `QBP20260129.tex:182, 265`: `(p, p - 1, 0)` QBP code from `p` copies of `C^{1D}` with
  `n = p L^p` physical qubits.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Definition of `fractonQBPCode` and Qubit Count -/

section CodeAndQubitCount

/-- The `(p, p - 1, 0)` fracton QBP CSS code built from `p` copies of `rep1DCode L`. -/
noncomputable def fractonQBPCode (p L : ℕ) [NeZero L] :
    CSSCode (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1))
      (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) 0)
      (Σ l : FractonBranchIdx p (p - 1),
        SectorBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)
          (fractonBranches p (p - 1) l).support) :=
  (fractonQBPComplex (q := p - 1) (fun _ : Fin p ↦ rep1DCode L)).toCSSCode

/-- Definitional unfolding of `fractonQBPCode`. -/
theorem fractonQBPCode_def (p L : ℕ) [NeZero L] :
    fractonQBPCode p L =
      (fractonQBPComplex (q := p - 1) (fun _ : Fin p ↦ rep1DCode L)).toCSSCode :=
  (rfl)

/-- For all `p` and `[NeZero L]`, `fractonQBPCode p L` satisfies CSS commutativity. -/
theorem fractonQBPCode_commutes (p L : ℕ) [NeZero L] :
    (fractonQBPCode p L).Commutes :=
  fractonQBPComplex_commutes _

/-- Number of physical qubits of `fractonQBPCode p L` (`2 ≤ p`): `p * L ^ p`. -/
theorem card_fractonQBPCode_qubits (p L : ℕ) (hp : 2 ≤ p) :
    Fintype.card (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) =
      p * L ^ p := by
  have hfin := finrank_tpChainGroup_uniform (p := p) (L := L) (p - 1)
  rw [finrank_tpChainGroup] at hfin
  have hch : Nat.choose p (p - 1) = p := by
    rw [Nat.choose_symm (by omega)]
    simp
  rwa [hch] at hfin

end CodeAndQubitCount

/-! ### 2. Pivot-Adapted `rep1DCode` Decomposition and Adapted Tensor Bases -/

section AdaptedDecomposition

/-- Complement `W(m₀) = {b : Fin L → ZMod 2 | b m₀ = 0}` of `(rep1DCode L).codeSubspace`. -/
def rep1DW (L : ℕ) (m₀ : Fin L) : Submodule (ZMod 2) (Fin L → ZMod 2) where
  carrier := {b | b m₀ = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a m₀ + b m₀ = 0; rw [ha, hb, add_zero]
  smul_mem' r {a} ha := by change r * a m₀ = 0; rw [ha, mul_zero]

/-- Membership characterization of `rep1DW L m₀`. -/
@[simp, grind =]
theorem mem_rep1DW_iff (L : ℕ) (m₀ : Fin L) (b : Fin L → ZMod 2) :
    b ∈ rep1DW L m₀ ↔ b m₀ = 0 :=
  Iff.rfl

/-- Cokernel complement `Q(m₀) = ZMod 2 ∙ Pi.single m₀ 1` of `(rep1DCode L).syndromeImage`. -/
noncomputable def rep1DQ (L : ℕ) (m₀ : Fin L) :
    Submodule (ZMod 2) (Fin L → ZMod 2) :=
  Submodule.span (ZMod 2) {Pi.single m₀ (1 : ZMod 2)}

/-- Membership characterization of `rep1DQ L m₀`. -/
@[simp, grind =]
theorem mem_rep1DQ_iff (L : ℕ) (m₀ : Fin L) (c : Fin L → ZMod 2) :
    c ∈ rep1DQ L m₀ ↔ ∃ a : ZMod 2, a • Pi.single m₀ (1 : ZMod 2) = c := by
  rw [rep1DQ, Submodule.mem_span_singleton]

private lemma isCompl_rep1DW (L : ℕ) [NeZero L] (m₀ : Fin L) :
    IsCompl (rep1DCode L).codeSubspace (rep1DW L m₀) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun b hb ↦ ?_, fun b _ ↦ ?_⟩
  · rcases hb with ⟨hbU, hbW⟩
    change b ∈ (rep1DCode L).codeSubspace at hbU
    rw [ker_rep1DCode_eq_repetitionCode, TauCeti.mem_repetitionCode] at hbU
    obtain ⟨a, rfl⟩ := hbU
    have ha : a = 0 := by simpa using (mem_rep1DW_iff L m₀ _).mp hbW
    subst ha
    rfl
  · rw [Submodule.mem_sup]
    refine ⟨Function.const (Fin L) (b m₀), ?_, b - Function.const (Fin L) (b m₀), ?_, ?_⟩
    · rw [ker_rep1DCode_eq_repetitionCode, TauCeti.mem_repetitionCode]
      exact ⟨b m₀, rfl⟩
    · simp [mem_rep1DW_iff]
    · ext v; simp

private lemma isCompl_rep1DQ (L : ℕ) [NeZero L] (m₀ : Fin L) :
    IsCompl (rep1DCode L).syndromeImage (rep1DQ L m₀) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun c hc ↦ ?_, fun c _ ↦ ?_⟩
  · rcases hc with ⟨hcR, hcQ⟩
    change c ∈ (rep1DCode L).syndromeImage at hcR
    rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode] at hcR
    obtain ⟨a, rfl⟩ := (mem_rep1DQ_iff L m₀ c).mp hcQ
    have ha : a = 0 := by
      have hsum : ∑ i : Fin L, (a • Pi.single m₀ (1 : ZMod 2)) i = a := by
        simp [Pi.single_apply]
      rwa [hsum] at hcR
    subst ha
    simp
  · rw [Submodule.mem_sup]
    let s : ZMod 2 := ∑ i : Fin L, c i
    refine ⟨c - s • Pi.single m₀ (1 : ZMod 2), ?_, s • Pi.single m₀ (1 : ZMod 2), ?_, ?_⟩
    · rw [range_rep1DCode_eq_singleParityCheckCode, TauCeti.mem_singleParityCheckCode]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
      have hsum : ∑ i : Fin L, s * (Pi.single m₀ (1 : ZMod 2) : Fin L → ZMod 2) i = s := by
        rw [← Finset.mul_sum]
        simp
      rw [hsum]
      exact sub_self s
    · rw [mem_rep1DQ_iff]; exact ⟨s, rfl⟩
    · ext v; simp

/-- Canonical pivot-adapted `ClassicalCode.Decomp` of `rep1DCode L` at `m₀ : Fin L`. -/
noncomputable def rep1DDecomp (L : ℕ) [NeZero L] (m₀ : Fin L) :
    ClassicalCode.Decomp (rep1DCode L) where
  W := rep1DW L m₀
  isCompl_W := isCompl_rep1DW L m₀
  Q := rep1DQ L m₀
  isCompl_Q := isCompl_rep1DQ L m₀

private def rep1DBitVec (L : ℕ) (m₀ v : Fin L) : Fin L → ZMod 2 :=
  if v = m₀ then fun _ ↦ 1 else Pi.single v 1

private lemma linearIndependent_rep1DBitVec (L : ℕ) (m₀ : Fin L) :
    LinearIndependent (ZMod 2) (rep1DBitVec L m₀) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm₀ : c m₀ = 0 := by
    have h0 := congrFun hc m₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single m₀] at h0
    · simpa [rep1DBitVec] using h0
    · intro v _ hvm
      simp [rep1DBitVec, hvm, Ne.symm hvm]
    · intro hm; exact absurd (Finset.mem_univ m₀) hm
  intro u
  by_cases hum : u = m₀
  · exact hum ▸ hm₀
  · have hu := congrFun hc u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu
    rw [Finset.sum_eq_single u] at hu
    · simpa [rep1DBitVec, hum] using hu
    · intro v _ hvu
      by_cases hvm : v = m₀
      · subst hvm; simp [hm₀]
      · simp [rep1DBitVec, hvm, Ne.symm hvu]
    · intro hm; exact absurd (Finset.mem_univ u) hm

/-- Bit-space basis of `Fin L → ZMod 2` adapted to `ker δ ⊕ W(m₀)`: sends `m₀ ↦ fun _ ↦ 1`
and `v ≠ m₀` to `Pi.single v 1`. -/
noncomputable def rep1DBitBasis (L : ℕ) [NeZero L] (m₀ : Fin L) :
    Basis (Fin L) (ZMod 2) (Fin L → ZMod 2) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rep1DBitVec L m₀) (by simp)

@[simp]
theorem rep1DBitBasis_self (L : ℕ) [NeZero L] (m₀ : Fin L) :
    rep1DBitBasis L m₀ m₀ = fun _ ↦ 1 := by
  rw [rep1DBitBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  simp [rep1DBitVec]

@[simp]
theorem rep1DBitBasis_of_ne (L : ℕ) [NeZero L] {m₀ v : Fin L} (hv : v ≠ m₀) :
    rep1DBitBasis L m₀ v = Pi.single v 1 := by
  rw [rep1DBitBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  simp [rep1DBitVec, hv]

private def rep1DCheckVec (L : ℕ) [NeZero L] (m₀ v : Fin L) : Fin L → ZMod 2 :=
  if v = m₀ then Pi.single m₀ 1 else (rep1DCode L).δ (Pi.single v 1)

private lemma linearIndependent_rep1DCheckVec (L : ℕ) [NeZero L] (m₀ : Fin L) :
    LinearIndependent (ZMod 2) (rep1DCheckVec L m₀) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum_single : ∀ v : Fin L,
      ∑ u : Fin L, (rep1DCode L).δ (Pi.single v 1) u = 0 := fun v ↦ by
    have hs : (rep1DCode L).δ (Pi.single v 1) ∈ (rep1DCode L).syndromeImage := by
      rw [ClassicalCode.syndromeImage_def]; exact ⟨Pi.single v 1, rfl⟩
    rw [range_rep1DCode_eq_singleParityCheckCode] at hs
    exact (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin L)).mp hs
  have hm₀ : c m₀ = 0 := by
    have hsum := congrArg (fun f : Fin L → ZMod 2 ↦ ∑ u : Fin L, f u) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at hsum
    rw [Finset.sum_comm] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    rw [Finset.sum_eq_single m₀] at hsum
    · simpa [rep1DCheckVec] using hsum
    · intro v _ hvm
      have hv0 : ∑ u : Fin L, rep1DCheckVec L m₀ v u = 0 := by
        rw [← hsum_single v]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [rep1DCheckVec, hvm]
      rw [hv0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ m₀) hm
  let w : Fin L → ZMod 2 := ∑ v ∈ Finset.univ.erase m₀, c v • Pi.single v (1 : ZMod 2)
  have hw_ker : w ∈ (rep1DCode L).codeSubspace := by
    rw [ClassicalCode.mem_codeSubspace_iff, map_sum]
    simp_rw [map_smul]
    calc
      ∑ v ∈ Finset.univ.erase m₀, c v • (rep1DCode L).δ (Pi.single v 1)
          = ∑ v : Fin L, c v • rep1DCheckVec L m₀ v := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), hm₀, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            simp [rep1DCheckVec, Finset.ne_of_mem_erase hv]
      _ = 0 := hc
  rw [ker_rep1DCode_eq_repetitionCode, TauCeti.mem_repetitionCode] at hw_ker
  obtain ⟨a, ha⟩ := hw_ker
  have ha0 : a = 0 := by
    have h0 := congrFun ha m₀
    dsimp only [Function.const_apply] at h0
    have hwm : w m₀ = 0 := by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hv).symm, mul_zero]
    exact h0.trans hwm
  subst ha0
  intro u
  by_cases hum : u = m₀
  · exact hum ▸ hm₀
  · have hu := congrFun ha u
    have hwu : w u = c u := by
      dsimp only [w]
      rw [Finset.sum_apply, Finset.sum_eq_single u]
      · simp
      · intro v _ hvu
        simp [Ne.symm hvu]
      · intro hnu
        exact absurd (Finset.mem_erase.mpr ⟨hum, Finset.mem_univ u⟩) hnu
    exact hwu.symm.trans hu.symm

/-- Check-space basis of `Fin L → ZMod 2` adapted to `Q(m₀) ⊕ range δ`: sends `m₀ ↦ Pi.single m₀ 1`
and `v ≠ m₀` to `(rep1DCode L).δ (Pi.single v 1)`. -/
noncomputable def rep1DCheckBasis (L : ℕ) [NeZero L] (m₀ : Fin L) :
    Basis (Fin L) (ZMod 2) (Fin L → ZMod 2) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rep1DCheckVec L m₀) (by simp)

@[simp]
theorem rep1DCheckBasis_self (L : ℕ) [NeZero L] (m₀ : Fin L) :
    rep1DCheckBasis L m₀ m₀ = Pi.single m₀ 1 := by
  rw [rep1DCheckBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  simp [rep1DCheckVec]

@[simp]
theorem rep1DCheckBasis_of_ne (L : ℕ) [NeZero L] {m₀ v : Fin L} (hv : v ≠ m₀) :
    rep1DCheckBasis L m₀ v = (rep1DCode L).δ (Pi.single v 1) := by
  rw [rep1DCheckBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  simp [rep1DCheckVec, hv]

/-- Pivot-adapted basis of `LocalSpace (Fin L) (Fin L)`. -/
noncomputable def adaptedLocalBasis (L : ℕ) [NeZero L] (m₀ : Fin L) :
    Basis (Fin L ⊕ Fin L) (ZMod 2) (LocalSpace (Fin L) (Fin L)) :=
  (rep1DBitBasis L m₀).prod (rep1DCheckBasis L m₀)

@[simp]
theorem adaptedLocalBasis_inl (L : ℕ) [NeZero L] (m₀ v : Fin L) :
    adaptedLocalBasis L m₀ (.inl v) = (rep1DBitBasis L m₀ v, 0) := by
  simp [adaptedLocalBasis]

@[simp]
theorem adaptedLocalBasis_inr (L : ℕ) [NeZero L] (m₀ c : Fin L) :
    adaptedLocalBasis L m₀ (.inr c) = (0, rep1DCheckBasis L m₀ c) := by
  simp [adaptedLocalBasis]

private lemma rep1D_const_one_δ_eq_zero (L : ℕ) [NeZero L] :
    (rep1DCode L).δ (fun _ ↦ (1 : ZMod 2)) = 0 := by
  rw [← ClassicalCode.mem_codeSubspace_iff, ker_rep1DCode_eq_repetitionCode,
    TauCeti.mem_repetitionCode]
  exact ⟨1, rfl⟩

/-- Action of `extDiff (rep1DCode L)` on bit vectors of `adaptedLocalBasis L m₀`. -/
theorem extDiff_adaptedLocalBasis_inl (L : ℕ) [NeZero L] (m₀ v : Fin L) :
    extDiff (rep1DCode L) (adaptedLocalBasis L m₀ (.inl v)) =
      if v = m₀ then 0 else adaptedLocalBasis L m₀ (.inr v) := by
  rw [adaptedLocalBasis_inl, extDiff_apply]
  by_cases hvm : v = m₀
  · subst hvm
    rw [rep1DBitBasis_self, rep1D_const_one_δ_eq_zero L, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rfl
  · rw [rep1DBitBasis_of_ne L hvm, ite_eq_right_iff.mpr fun h ↦ absurd h hvm,
      adaptedLocalBasis_inr, rep1DCheckBasis_of_ne L hvm]

/-- Action of `extDiff (rep1DCode L)` on check vectors of `adaptedLocalBasis L m₀`. -/
theorem extDiff_adaptedLocalBasis_inr (L : ℕ) [NeZero L] (m₀ c : Fin L) :
    extDiff (rep1DCode L) (adaptedLocalBasis L m₀ (.inr c)) = 0 := by
  rw [adaptedLocalBasis_inr, extDiff_check]

/-- Pivot-adapted product basis of `GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)`.
-/
noncomputable def adaptedGlobalBasis {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Basis (Fin p → Fin L ⊕ Fin L) (ZMod 2)
      (GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) :=
  Basis.piTensorProduct fun i ↦ adaptedLocalBasis L (m i)

@[simp]
theorem adaptedGlobalBasis_apply {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (x : Fin p → Fin L ⊕ Fin L) :
    adaptedGlobalBasis L m x = ⨂ₜ[ZMod 2] i, adaptedLocalBasis L (m i) (x i) :=
  Basis.piTensorProduct_apply _ x

@[simp]
theorem adaptedGlobalBasis_repr_tprod {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (v : Fin p → LocalSpace (Fin L) (Fin L)) (y : Fin p → Fin L ⊕ Fin L) :
    (adaptedGlobalBasis L m).repr (⨂ₜ[ZMod 2] i, v i) y =
      ∏ i : Fin p, (adaptedLocalBasis L (m i)).repr (v i) (y i) := by
  rw [adaptedGlobalBasis, Basis.piTensorProduct_repr_tprod_apply]

private lemma adaptedGlobalBasis_mem_tpChainGroup {p k : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (x : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k) :
    adaptedGlobalBasis L m x.1 ∈
      tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k := by
  rw [tpChainGroup_eq_iSup_sector]
  refine Submodule.mem_iSup_of_mem (bitSupport x.1)
    (Submodule.mem_iSup_of_mem (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩) ?_)
  rw [adaptedGlobalBasis_apply]
  refine tprod_mem_sectorSubmodule (bitSupport x.1) _ ?_ ?_
  · intro i hi
    obtain ⟨b, hb⟩ := (mem_bitSupport_iff x.1 i).mp hi
    simp [hb]
  · intro j hj
    cases hxj : x.1 j with
    | inl b => exact absurd ((mem_bitSupport_iff x.1 j).mpr ⟨b, hxj⟩) hj
    | inr c => simp

private lemma span_adaptedGlobalBasis_eq_tpChainGroup {p k : ℕ} (L : ℕ) [NeZero L]
    (m : Fin p → Fin L) :
    Submodule.span (ZMod 2)
        (Set.range fun x : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k ↦
          adaptedGlobalBasis L m x.1) =
      tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k := by
  have : Module.Finite (ZMod 2)
      (GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) :=
    Module.Finite.of_basis globalBasis
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩; exact adaptedGlobalBasis_mem_tpChainGroup L m x
  · change Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (⇑(adaptedGlobalBasis L m) ∘ Subtype.val))) =
      Module.finrank (ZMod 2) (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k)
    rw [finrank_span_eq_card
      ((adaptedGlobalBasis L m).linearIndependent.comp Subtype.val Subtype.val_injective),
      finrank_tpChainGroup]

/-- Adapted basis of `tpChainGroup k` indexed by `TPBasisIdx ... k`. -/
noncomputable def adaptedTPBasis {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L) (k : ℕ) :
    Basis (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k) (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k) :=
  (Basis.span ((adaptedGlobalBasis L m).linearIndependent.comp Subtype.val
    Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ (span_adaptedGlobalBasis_eq_tpChainGroup L m))

@[simp]
theorem coe_adaptedTPBasis_apply {p k : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (x : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) k) :
    (adaptedTPBasis L m k x : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
      adaptedGlobalBasis L m x.1 := by
  rw [adaptedTPBasis, Module.Basis.coe_map, Function.comp_apply, LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val
    (Basis.span_apply ((adaptedGlobalBasis L m).linearIndependent.comp Subtype.val
      Subtype.val_injective) x)

private lemma bitSupport_single_inr {p L : ℕ} (j : Fin p) (b : Fin p → Fin L) :
    bitSupport (fun i ↦ if i = j then Sum.inr (b j) else Sum.inl (b i)) =
      Finset.univ.erase j := by
  ext i
  rw [mem_bitSupport_iff, Finset.mem_erase]
  by_cases hij : i = j <;> simp [hij]

private lemma card_bitSupport_single_inr {p L : ℕ} (j : Fin p) (b : Fin p → Fin L) :
    (bitSupport (fun i ↦ if i = j then Sum.inr (b j) else Sum.inl (b i))).card = p - 1 := by
  rw [bitSupport_single_inr, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

private lemma min'_eq_of_eq_singleton {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) {j₀ : α} (h : s = {j₀}) : s.min' hs = j₀ := by
  subst h; simp

/-- Equivalence between `Fin p × (Fin p → Fin L)` and `(p - 1)`-bit basis indices. -/
def tpBasisIdxPredEquiv (p L : ℕ) (hp : 1 ≤ p) :
    Fin p × (Fin p → Fin L) ≃
      TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) where
  toFun jb := ⟨fun i ↦ if i = jb.1 then .inr (jb.2 jb.1) else .inl (jb.2 i),
    card_bitSupport_single_inr jb.1 jb.2⟩
  invFun x :=
    let j : Fin p := ((bitSupport x.1)ᶜ).min' (Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin, x.2]; omega))
    (j, fun i ↦ (x.1 i).elim id id)
  left_inv jb := by
    rcases jb with ⟨j, b⟩
    dsimp only
    have hbs : (bitSupport (fun i ↦ if i = j then Sum.inr (b j) else Sum.inl (b i)))ᶜ = {j} := by
      rw [bitSupport_single_inr]
      ext i
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true, not_not,
        Finset.mem_singleton]
    refine Prod.ext ?_ ?_
    · exact min'_eq_of_eq_singleton (hbs ▸ Finset.singleton_nonempty j) hbs
    · funext i; by_cases hij : i = j <;> simp [hij]
  right_inv x := by
    apply Subtype.ext
    ext i
    have hcard : (bitSupport x.1)ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, x.2]; omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
    have hmin : ((bitSupport x.1)ᶜ).min' (Finset.card_pos.mp (by omega)) = j₀ :=
      min'_eq_of_eq_singleton _ hj₀
    dsimp only
    rw [hmin]
    by_cases hij : i = j₀
    · subst hij
      have hnot : i ∉ bitSupport x.1 := by
        have := hj₀ ▸ Finset.mem_singleton_self i
        exact (Finset.mem_compl.mp this)
      cases hxi : x.1 i with
      | inl b => exact absurd ((mem_bitSupport_iff x.1 i).mpr ⟨b, hxi⟩) hnot
      | inr c => simp
    · have hin : i ∈ bitSupport x.1 := by
        by_contra hnot
        have hmem : i ∈ (bitSupport x.1)ᶜ := Finset.mem_compl.mpr hnot
        rw [hj₀, Finset.mem_singleton] at hmem
        exact hij hmem
      obtain ⟨b, hb⟩ := (mem_bitSupport_iff x.1 i).mp hin
      simp [hij, hb]

/-- Equivalence between `(Fin p → Fin L)` and `0`-bit basis indices. -/
def tpBasisIdxZeroEquiv (p L : ℕ) :
    (Fin p → Fin L) ≃ TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) 0 where
  toFun b := ⟨fun i ↦ (.inr (b i) : Fin L ⊕ Fin L), by
    have : bitSupport (fun i ↦ (Sum.inr (b i) : Fin L ⊕ Fin L)) = ∅ := by
      ext i; simp [bitSupport_def]
    simp [this]⟩
  invFun x i := (x.1 i).elim id id
  left_inv b := rfl
  right_inv x := by
    apply Subtype.ext; ext i
    have hem : bitSupport x.1 = ∅ := Finset.card_eq_zero.mp x.2
    have hnot : i ∉ bitSupport x.1 := by simp [hem]
    cases hxi : x.1 i with
    | inl b => exact absurd ((mem_bitSupport_iff x.1 i).mpr ⟨b, hxi⟩) hnot
    | inr c => simp [hxi]

/-- Adapted basis of `tpChainGroup (p - 1)` indexed by `(j, b) : Fin p × (Fin p → Fin L)`. -/
noncomputable def adaptedEBasis {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    Basis (Fin p × (Fin p → Fin L)) (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :=
  (adaptedTPBasis L m (p - 1)).reindex (tpBasisIdxPredEquiv p L (by omega)).symm

@[simp]
theorem coe_adaptedEBasis_apply {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p)
    (jb : Fin p × (Fin p → Fin L)) :
    (adaptedEBasis L m hp jb :
        GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
      adaptedGlobalBasis L m (fun i ↦ if i = jb.1 then .inr (jb.2 jb.1) else .inl (jb.2 i)) := by
  rw [adaptedEBasis, Module.Basis.reindex_apply, Equiv.symm_symm, coe_adaptedTPBasis_apply]
  rfl

/-- Adapted basis of `tpChainGroup 0` indexed by `b : Fin p → Fin L`. -/
noncomputable def adaptedCBasis {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Basis (Fin p → Fin L) (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) 0) :=
  (adaptedTPBasis L m 0).reindex (tpBasisIdxZeroEquiv p L).symm

@[simp]
theorem coe_adaptedCBasis_apply {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (b : Fin p → Fin L) :
    (adaptedCBasis L m b :
        GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
      adaptedGlobalBasis L m (fun i ↦ .inr (b i)) := by
  rw [adaptedCBasis, Module.Basis.reindex_apply, Equiv.symm_symm, coe_adaptedTPBasis_apply]
  rfl

private lemma adaptedGlobalBasis_mem_sector_univ {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (b : Fin p → Fin L) :
    adaptedGlobalBasis L m (fun i ↦ .inl (b i)) ∈
      sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ := by
  rw [adaptedGlobalBasis_apply]
  exact tprod_mem_sectorSubmodule Finset.univ _ (fun i _ ↦ by simp)
    (fun j hj ↦ absurd (Finset.mem_univ j) hj)

private lemma span_adaptedGlobalBasis_univ_eq_sector {p : ℕ} (L : ℕ) [NeZero L]
    (m : Fin p → Fin L) :
    Submodule.span (ZMod 2)
        (Set.range fun b : Fin p → Fin L ↦ adaptedGlobalBasis L m (fun i ↦ .inl (b i))) =
      sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ := by
  have : Module.Finite (ZMod 2)
      (GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) :=
    Module.Finite.of_basis globalBasis
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨b, rfl⟩; exact adaptedGlobalBasis_mem_sector_univ L m b
  · have hinj : Function.Injective
        (fun b : Fin p → Fin L ↦ fun i ↦ (.inl (b i) : Fin L ⊕ Fin L)) :=
      fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range (⇑(adaptedGlobalBasis L m) ∘
          fun b : Fin p → Fin L ↦ fun i ↦ (.inl (b i) : Fin L ⊕ Fin L)))) =
      Module.finrank (ZMod 2)
        (sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ)
    rw [finrank_span_eq_card ((adaptedGlobalBasis L m).linearIndependent.comp _ hinj),
      finrank_sectorSubmodule]
    simp [Fintype.card_pi]

/-- Adapted basis of the top sector `sectorSubmodule Finset.univ` indexed by `b : Fin p → Fin L`. -/
noncomputable def adaptedTopBasis {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Basis (Fin p → Fin L) (ZMod 2)
      (sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ) :=
  (Basis.span ((adaptedGlobalBasis L m).linearIndependent.comp
      (fun b : Fin p → Fin L ↦ fun i ↦ (.inl (b i) : Fin L ⊕ Fin L))
      (fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)))).map
    (LinearEquiv.ofEq _ _ (span_adaptedGlobalBasis_univ_eq_sector L m))

@[simp]
theorem coe_adaptedTopBasis_apply {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (b : Fin p → Fin L) :
    (adaptedTopBasis L m b :
        GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
      adaptedGlobalBasis L m (fun i ↦ .inl (b i)) := by
  rw [adaptedTopBasis, Module.Basis.coe_map, Function.comp_apply, LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val
    (Basis.span_apply ((adaptedGlobalBasis L m).linearIndependent.comp
      (fun b : Fin p → Fin L ↦ fun i ↦ (.inl (b i) : Fin L ⊕ Fin L))
      (fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i))) b)

end AdaptedDecomposition

/-! ### 3. Boundary Actions in Pivot-Adapted Bases -/

section BoundaryActions

/-- Action of `qbpBoundary1` on `adaptedEBasis L m hp (j, b)`. -/
theorem qbpBoundary1_adaptedEBasis {p L : ℕ} [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p)
    (j : Fin p) (b : Fin p → Fin L) :
    qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)
        (adaptedEBasis L m hp (j, b)) =
      if (∀ i : Fin p, i ≠ j → b i ≠ m i) then adaptedCBasis L m b else 0 := by
  classical
  apply Subtype.ext
  rw [coe_qbpBoundary1_apply, coe_adaptedEBasis_apply, qbpBoundary1Poly_def, Nat.sub_zero,
    elemSym_def, map_sum, LinearMap.sum_apply]
  let x : Fin p → Fin L ⊕ Fin L := fun i ↦ if i = j then .inr (b j) else .inl (b i)
  have hsingle : ∀ S ∈ (Finset.univ : Finset (Fin p)).powersetCard (p - 1),
      polyRep (fun _ : Fin p ↦ rep1DCode L) (monomial S) (adaptedGlobalBasis L m x) =
        if S = Finset.univ.erase j then
          (if (∀ i : Fin p, i ≠ j → b i ≠ m i) then (adaptedCBasis L m b : GlobalSpace _ _) else 0)
        else 0 := by
    intro S hS
    rw [polyRep_monomial, adaptedGlobalBasis_apply, monomialOp_tprod]
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
    by_cases hSj : S = Finset.univ.erase j
    · subst hSj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hall : ∀ i : Fin p, i ≠ j → b i ≠ m i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, coe_adaptedCBasis_apply,
          adaptedGlobalBasis_apply]
        refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
        by_cases hij : i = j
        · subst hij; simp [x]
        · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          rw [ite_eq_left hi_mem]
          simp only [x, ite_eq_right hij]
          rw [extDiff_adaptedLocalBasis_inl, ite_eq_right (hall i hij)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        push Not at hall
        obtain ⟨i₀, hi₀j, hi₀m⟩ := hall
        rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
        refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ i₀ ?_
        have hi₀_mem : i₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hi₀j, Finset.mem_univ i₀⟩
        rw [ite_eq_left hi₀_mem]
        simp only [x, ite_eq_right hi₀j]
        rw [extDiff_adaptedLocalBasis_inl, ite_eq_left hi₀m]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSj]
      have hjS : j ∈ S := by
        by_contra hjnot
        have hsub : S ⊆ Finset.univ.erase j := fun i hi ↦
          Finset.mem_erase.mpr ⟨fun hij ↦ hjnot (hij ▸ hi), Finset.mem_univ i⟩
        exact hSj (Finset.eq_of_subset_of_card_le hsub
          (by rw [hScard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]))
      rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
      refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j ?_
      rw [ite_eq_left hjS]
      simp only [x, ↓reduceIte, extDiff_adaptedLocalBasis_inr]
  rw [Finset.sum_congr rfl hsingle]
  have her : Finset.univ.erase j ∈ (Finset.univ : Finset (Fin p)).powersetCard (p - 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,
      by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]⟩
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd her h]
  by_cases hall : ∀ i : Fin p, i ≠ j → b i ≠ m i
  · rw [ite_eq_left hall, ite_eq_left hall]
  · rw [ite_eq_right hall, ite_eq_right hall, Submodule.coe_zero]

private lemma monomialOp_singleton_adaptedTop {p L : ℕ} [NeZero L] (m : Fin p → Fin L)
    (hp : 2 ≤ p) (a : Fin p) (b : Fin p → Fin L) :
    monomialOp (fun _ : Fin p ↦ rep1DCode L) {a} (adaptedTopBasis L m b : GlobalSpace _ _) =
      if b a ≠ m a then (adaptedEBasis L m hp (a, b) : GlobalSpace _ _) else 0 := by
  rw [coe_adaptedTopBasis_apply, adaptedGlobalBasis_apply, monomialOp_tprod]
  by_cases hba : b a = m a
  · rw [ite_eq_right (not_not.mpr hba)]
    rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
    refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ a ?_
    rw [ite_eq_left (Finset.mem_singleton_self a), extDiff_adaptedLocalBasis_inl, ite_eq_left hba]
  · rw [ite_eq_left hba, coe_adaptedEBasis_apply, adaptedGlobalBasis_apply]
    refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left (Finset.mem_singleton_self i), extDiff_adaptedLocalBasis_inl,
        ite_eq_right hba, ite_eq_left rfl]
    · simp [hia]

/-- Action of a minimal `(p, p - 1, 0)` fracton branch map on `adaptedTopBasis L m b`. -/
theorem branchMap_adaptedTopBasis {p L : ℕ} [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p)
    (a a' : Fin p) (b : Fin p → Fin L) :
    have hcard : (Finset.univ : Finset (Fin p)).card = (p - 1) + 1 := by simp; omega
    ((fractonBranch hcard (Finset.mem_univ a) (Finset.mem_univ a')).branchMap
        (fun _ : Fin p ↦ rep1DCode L)
        ⟨(adaptedTopBasis L m b : GlobalSpace _ _), by
          rw [BootstrapBranch.domain_def, fractonBranch_support]
          exact (adaptedTopBasis L m b).2⟩ :
        tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) =
      (if b a ≠ m a then adaptedEBasis L m hp (a, b) else 0) +
        (if b a' ≠ m a' then adaptedEBasis L m hp (a', b) else 0) := by
  apply Subtype.ext
  rw [BootstrapBranch.coe_branchMap_apply, fractonBranch_poly, map_add, LinearMap.add_apply,
    polyRep_delta, polyRep_delta, Submodule.coe_add]
  rw [monomialOp_singleton_adaptedTop m hp a b, monomialOp_singleton_adaptedTop m hp a' b]
  by_cases ha : b a ≠ m a <;> by_cases ha' : b a' ≠ m a' <;> simp [ha, ha']

end BoundaryActions

end Papers.arxiv_2601_22363
