module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.PauliGroup

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-!
# Stabilizer Codes, Entanglement-Assisted Stabilizer Extensions, and Puncturing

Formalization of Section 2.3 (lines 320–344) of Guanmin Guo and Ruihu Li, *Construction of EAQECCs
with imperfect ebits* (`arXiv:2605.23119v1`).

## Main declarations

- `Papers.arxiv_2605_23119.mem_pauliCentralizer_iff`,
  `Papers.arxiv_2605_23119.pauli_subgroup_decomp`: API for `pauliCentralizer` (defined in
  `Defs.lean`) and central-product decomposition `𝒮 = 𝒮_I ⊔ 𝒮_E` into isotropic center
  `𝒮_I = 𝒮 ⊓ C(𝒮)` and entanglement subgroup `𝒮_E`.
- `Papers.arxiv_2605_23119.stabilizerCodeSpace`,
  `Papers.arxiv_2605_23119.finrank_stabilizerCodeSpace`,
  `Papers.arxiv_2605_23119.le_stabilizerDistance_of_forall`,
  `Papers.arxiv_2605_23119.logicalErrorWeights_nonempty_of_card_lt`,
  `Papers.arxiv_2605_23119.le_eaStabilizerDistance_of_forall`,
  `Papers.arxiv_2605_23119.knillLaflamme_stabilizerCodeSpace`: complex Hilbert-space stabilizer
  eigenspace `𝒬(𝒮)`, dimension formula `q^{n - m}`, API for logical distances `stabilizerDistance`
  and `eaStabilizerDistance` (defined in `Defs.lean`), and Knill–Laflamme error-correction
  condition.
- `Papers.arxiv_2605_23119.theorem_1_stabilizer_code`,
  `Papers.arxiv_2605_23119.theorem_2_eaqecc`,
  `Papers.arxiv_2605_23119.theorem_2_puncturing_equiv`,
  `Papers.arxiv_2605_23119.theorem_2_eaqecc_aliceDistance`: general Abelian stabilizer QECC
  theorem, entanglement-assisted stabilizer extension to `n + c` qudits, puncturing equivalence,
  and Alice-supported logical distance characterization.

## Source correspondence

`arXiv:2605.23119v1`, Section 2.3 (lines 320–344):
- Pauli decomposition `𝒮 = 𝒮_I × 𝒮_E` (lines 320–321): `mem_pauliCentralizer_iff`,
  `pauli_subgroup_decomp`.
- Theorem 1 (lines 327–330): `stabilizerCodeSpace`, `finrank_stabilizerCodeSpace`,
  `le_stabilizerDistance_of_forall`, `knillLaflamme_stabilizerCodeSpace`,
  `theorem_1_stabilizer_code`.
- Theorem 2 (`\label{thm:eaqec}`, lines 334–338) and puncturing equivalence (lines 342–344):
  `le_eaStabilizerDistance_of_forall`, `theorem_2_eaqecc`, `theorem_2_puncturing_equiv`,
  `theorem_2_eaqecc_aliceDistance`.

## Source notes

- Section 2.3 (lines 320–337, normalizer `𝒩(𝒮)`, scalar cosets in `𝒩(𝒮) \ 𝒮`, and `|𝒮_E|`):
  (1) the group-theoretic normalizer `Subgroup.normalizer (𝒮 : Set _)` equals `⊤` whenever `𝒮`
  contains the scalar center, so `𝒮 ⊓ Subgroup.normalizer (𝒮 : Set _) = 𝒮` is non-isotropic for
  `c ≥ 1` (`erratum_2c_normalizer_eq_top` in `StabilizerCounterexamples.lean`); (2) when `𝒮` is
  scalar-free (`Disjoint 𝒮 Z`), non-identity scalars in `Z \ {1}` lie in
  `pauliCentralizer 𝒮 \ 𝒮` with weight `0` (`erratum_2c_center_in_centralizer_diff` in
  `StabilizerCounterexamples.lean`), so logical distances quotient out scalars
  (`pauliTau U ∉ pauliTau '' 𝒮`); and (3) for `c ≥ 1`, any subgroup `𝒮_E ≤ ℰ_n` lifting a
  `2c`-dimensional symplectic subspace has `|𝒮_E| ≥ p · q^{2c} > q^{2c}`
  (`erratum_2c_entanglement_subgroup_card_gt` in `StabilizerCounterexamples.lean`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_23119

/-! ### 1. Pauli Centralizer, Subgroup Decomposition, and Code Spaces (Section 2.3) -/

section Puncturing

/-- Coordinate projection `SymplecticSpace F (J₁ ⊕ J₂) →ₗ[F] SymplecticSpace F J₁` corresponding
to puncturing the `J₂` qudits. -/
def punctureSymplecticSpace (F J₁ J₂ : Type*) [CommRing F] :
    SymplecticSpace F (J₁ ⊕ J₂) →ₗ[F] SymplecticSpace F J₁ where
  toFun x := (x.1 ∘ Sum.inl, x.2 ∘ Sum.inl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem punctureSymplecticSpace_apply (F J₁ J₂ : Type*) [CommRing F]
    (x : SymplecticSpace F (J₁ ⊕ J₂)) :
    punctureSymplecticSpace F J₁ J₂ x = (x.1 ∘ Sum.inl, x.2 ∘ Sum.inl) := by rfl

/-- Embed a symplectic vector on `J₁` into `J₁ ⊕ J₂` by zero-padding `J₂`. -/
@[expose]
def padSymplecticLeft {F J₁ J₂ : Type*} [Zero F] (x : SymplecticSpace F J₁) :
    SymplecticSpace F (J₁ ⊕ J₂) :=
  (Sum.elim x.1 0, Sum.elim x.2 0)

/-- Embed a symplectic vector on `J₂` into `J₁ ⊕ J₂` by zero-padding `J₁`. -/
@[expose]
def padSymplecticRight {F J₁ J₂ : Type*} [Zero F] (y : SymplecticSpace F J₂) :
    SymplecticSpace F (J₁ ⊕ J₂) :=
  (Sum.elim 0 y.1, Sum.elim 0 y.2)

@[simp]
theorem padSymplecticLeft_fst_inl {F J₁ J₂ : Type*} [Zero F] (x : SymplecticSpace F J₁) (j : J₁) :
    (padSymplecticLeft (J₂ := J₂) x).1 (Sum.inl j) = x.1 j := rfl

@[simp]
theorem padSymplecticLeft_fst_inr {F J₁ J₂ : Type*} [Zero F] (x : SymplecticSpace F J₁) (j : J₂) :
    (padSymplecticLeft (J₂ := J₂) x).1 (Sum.inr j) = 0 := rfl

@[simp]
theorem padSymplecticLeft_snd_inl {F J₁ J₂ : Type*} [Zero F] (x : SymplecticSpace F J₁) (j : J₁) :
    (padSymplecticLeft (J₂ := J₂) x).2 (Sum.inl j) = x.2 j := rfl

@[simp]
theorem padSymplecticLeft_snd_inr {F J₁ J₂ : Type*} [Zero F] (x : SymplecticSpace F J₁) (j : J₂) :
    (padSymplecticLeft (J₂ := J₂) x).2 (Sum.inr j) = 0 := rfl

@[simp]
theorem padSymplecticRight_fst_inl {F J₁ J₂ : Type*} [Zero F] (y : SymplecticSpace F J₂) (j : J₁) :
    (padSymplecticRight (J₁ := J₁) y).1 (Sum.inl j) = 0 := rfl

@[simp]
theorem padSymplecticRight_fst_inr {F J₁ J₂ : Type*} [Zero F] (y : SymplecticSpace F J₂) (j : J₂) :
    (padSymplecticRight (J₁ := J₁) y).1 (Sum.inr j) = y.1 j := rfl

@[simp]
theorem padSymplecticRight_snd_inl {F J₁ J₂ : Type*} [Zero F] (y : SymplecticSpace F J₂) (j : J₁) :
    (padSymplecticRight (J₁ := J₁) y).2 (Sum.inl j) = 0 := rfl

@[simp]
theorem padSymplecticRight_snd_inr {F J₁ J₂ : Type*} [Zero F] (y : SymplecticSpace F J₂) (j : J₂) :
    (padSymplecticRight (J₁ := J₁) y).2 (Sum.inr j) = y.2 j := rfl

theorem punctureSymplecticSpace_padSymplecticLeft (F J₁ J₂ : Type*) [CommRing F]
    (x : SymplecticSpace F J₁) :
    punctureSymplecticSpace F J₁ J₂ (padSymplecticLeft x) = x := by
  ext j <;> rfl

theorem punctureSymplecticSpace_padSymplecticRight (F J₁ J₂ : Type*) [CommRing F]
    (y : SymplecticSpace F J₂) :
    punctureSymplecticSpace F J₁ J₂ (padSymplecticRight y) = 0 := by
  ext j <;> rfl

@[simp]
theorem symplecticWeight_padSymplecticLeft {F J₁ J₂ : Type*} [Field F]
    [Fintype J₁] [Fintype J₂] (x : SymplecticSpace F J₁) :
    symplecticWeight (padSymplecticLeft (J₂ := J₂) x) = symplecticWeight x := by
  classical
  simp only [symplecticWeight_def, Finset.card_filter, Fintype.sum_sum_type,
    padSymplecticLeft_fst_inl, padSymplecticLeft_snd_inl,
    padSymplecticLeft_fst_inr, padSymplecticLeft_snd_inr, ne_eq, not_true_eq_false, or_self,
    ↓reduceIte, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : x.1 i = 0 <;> by_cases h2 : x.2 i = 0 <;> simp [h1, h2]

theorem symplecticInner_padLeft_padLeft {F J₁ J₂ : Type*} [CommRing F]
    [Fintype J₁] [Fintype J₂] (x y : SymplecticSpace F J₁) :
    symplecticInner (padSymplecticLeft (J₂ := J₂) x) (padSymplecticLeft (J₂ := J₂) y) =
      symplecticInner x y := by
  simp [symplecticInner_def, padSymplecticLeft, Fintype.sum_sum_type]

theorem symplecticInner_padRight_padRight {F J₁ J₂ : Type*} [CommRing F]
    [Fintype J₁] [Fintype J₂] (x y : SymplecticSpace F J₂) :
    symplecticInner (padSymplecticRight (J₁ := J₁) x) (padSymplecticRight (J₁ := J₁) y) =
      symplecticInner x y := by
  simp [symplecticInner_def, padSymplecticRight, Fintype.sum_sum_type]

theorem symplecticInner_padLeft_padRight {F J₁ J₂ : Type*} [CommRing F]
    [Fintype J₁] [Fintype J₂] (x : SymplecticSpace F J₁) (y : SymplecticSpace F J₂) :
    symplecticInner (padSymplecticLeft (J₂ := J₂) x) (padSymplecticRight (J₁ := J₁) y) = 0 := by
  simp [symplecticInner_def, padSymplecticLeft, padSymplecticRight, Fintype.sum_sum_type]

theorem symplecticInner_padRight_padLeft {F J₁ J₂ : Type*} [CommRing F]
    [Fintype J₁] [Fintype J₂] (x : SymplecticSpace F J₂) (y : SymplecticSpace F J₁) :
    symplecticInner (padSymplecticRight (J₁ := J₁) x) (padSymplecticLeft (J₂ := J₂) y) = 0 := by
  rw [symplecticInner_neg_swap, symplecticInner_padLeft_padRight, neg_zero]

end Puncturing

section StabilizerTheory

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- Finiteness of `Matrix.quditPauliGroup α β J` from `Matrix.natCard_quditPauliGroup`. -/
theorem finite_quditPauliGroup {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) :
    Finite (Matrix.quditPauliGroup α β J) := by
  let _ := Fintype.ofFinite F
  have hpos : 0 < Nat.card (Matrix.quditPauliGroup α β J) := by
    rw [Matrix.natCard_quditPauliGroup hαβ]
    exact mul_pos (mul_pos (by omega) (Fact.out : p.Prime).pos) (pow_pos Fintype.card_pos _)
  exact Nat.finite_of_card_ne_zero hpos.ne'

@[simp]
theorem pauliCentralizer_bot {J : Type*} [Fintype J] [DecidableEq J] :
    pauliCentralizer (⊥ : Subgroup (Matrix.quditPauliGroup α β J)) = ⊤ := by
  ext U
  rw [pauliCentralizer_def, Subgroup.mem_centralizer_iff]
  simp

theorem mem_pauliCentralizer_iff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) (U : Matrix.quditPauliGroup α β J) :
    U ∈ pauliCentralizer 𝒮 ↔
      ∀ V ∈ 𝒮, traceSymplecticInner p (pauliTau hαβ U) (pauliTau hαβ V) = 0 := by
  rw [pauliCentralizer_def, Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun V _ ↦ ?_
  rw [eq_comm, ← commute_iff_eq, commute_quditPauliGroup_iff hαβ]

/-- When `pauliTau hαβ '' 𝒮` is an `F`-subspace `S`, `pauliCentralizer 𝒮` is the preimage of
`symplecticDual S` under `pauliTau hαβ`. -/
theorem pauliCentralizer_eq_preimage_symplecticDual {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    (U : Matrix.quditPauliGroup α β J) :
    U ∈ pauliCentralizer 𝒮 ↔ pauliTau hαβ U ∈ symplecticDual S := by
  rw [mem_pauliCentralizer_iff hαβ, mem_symplecticDual_iff]
  constructor
  · intro h y hy
    refine (traceForm_nondegenerate (ZMod p) F).1 (symplecticInner (pauliTau hαβ U) y) fun c ↦ ?_
    have hcy : c • y ∈ (S : Set (SymplecticSpace F J)) := S.smul_mem c hy
    rw [← hS] at hcy
    obtain ⟨V, hV, hVy⟩ := hcy
    have htr := h V hV
    rw [hVy, traceSymplecticInner_def, symplecticInner_smul_right] at htr
    rw [Algebra.traceForm_apply, mul_comm]
    exact htr
  · intro h V hV
    have hmem : pauliTau hαβ V ∈ (S : Set (SymplecticSpace F J)) := by
      rw [← hS]; exact ⟨V, hV, rfl⟩
    rw [traceSymplecticInner_def, h (pauliTau hαβ V) hmem, map_zero]

/-- Preimage subgroup `pauliTau hαβ ⁻¹' W` of a `ZMod p`-submodule `W ≤ SymplecticSpace F J`. -/
noncomputable def pauliTauComap {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (W : Submodule (ZMod p) (SymplecticSpace F J)) :
    Subgroup (Matrix.quditPauliGroup α β J) where
  carrier := {U | pauliTau hαβ U ∈ W}
  mul_mem' {U V} hU hV := by
    change pauliTau hαβ (U * V) ∈ W
    rw [pauliTau_mul]
    exact W.add_mem hU hV
  one_mem' := by
    change pauliTau hαβ 1 ∈ W
    rw [pauliTau_one]
    exact W.zero_mem
  inv_mem' {U} hU := by
    change pauliTau hαβ U⁻¹ ∈ W
    rw [pauliTau_inv]
    exact W.neg_mem hU

@[simp]
theorem mem_pauliTauComap_iff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (W : Submodule (ZMod p) (SymplecticSpace F J)) (U : Matrix.quditPauliGroup α β J) :
    U ∈ pauliTauComap hαβ W ↔ pauliTau hαβ U ∈ W := by exact Iff.rfl

/-- Central-product decomposition `𝒮 = 𝒮_I ⊔ 𝒮_E` of any Pauli subgroup `𝒮` projecting onto an
`F`-subspace `S`, with `𝒮_I = 𝒮 ⊓ pauliCentralizer 𝒮` projecting onto `symplecticRadical S` and
`𝒮_E` projecting onto a non-isotropic symplectic complement `S_E`. -/
theorem pauli_subgroup_decomp {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J))) :
    ∃ (𝒮_E : Subgroup (Matrix.quditPauliGroup α β J))
      (S_E : Submodule F (SymplecticSpace F J)),
      let 𝒮_I := 𝒮 ⊓ pauliCentralizer 𝒮
      IsSymplecticNonIsotropic S_E ∧
      Disjoint (symplecticRadical S) S_E ∧
      symplecticRadical S ⊔ S_E = S ∧
      (pauliTau hαβ '' (𝒮_I : Set (Matrix.quditPauliGroup α β J)) =
        (symplecticRadical S : Set (SymplecticSpace F J))) ∧
      (pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J)) =
        (S_E : Set (SymplecticSpace F J))) ∧
      𝒮_I ⊓ 𝒮_E ≤ Subgroup.center (Matrix.quditPauliGroup α β J) ∧
      (∀ u ∈ 𝒮_I, ∀ v ∈ 𝒮_E, Commute u v) ∧
      𝒮_I ⊔ 𝒮_E = 𝒮 := by
  obtain ⟨S_E, hSE_le, hSE_noniso, hdisj, hsup⟩ := exists_symplectic_decomp S
  let 𝒮_I : Subgroup (Matrix.quditPauliGroup α β J) := 𝒮 ⊓ pauliCentralizer 𝒮
  let 𝒮_E : Subgroup (Matrix.quditPauliGroup α β J) :=
    𝒮 ⊓ pauliTauComap hαβ (S_E.restrictScalars (ZMod p))
  have htau_I : pauliTau hαβ '' (𝒮_I : Set (Matrix.quditPauliGroup α β J)) =
      (symplecticRadical S : Set (SymplecticSpace F J)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, 𝒮_I, Subgroup.mem_inf,
      pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS, symplecticRadical_def,
      Submodule.mem_inf]
    constructor
    · rintro ⟨U, ⟨hU, hUdual⟩, rfl⟩
      exact ⟨by rw [← SetLike.mem_coe, ← hS]; exact ⟨U, hU, rfl⟩, hUdual⟩
    · rintro ⟨hxS, hxdual⟩
      have hx' : x ∈ (S : Set (SymplecticSpace F J)) := hxS
      rw [← hS] at hx'
      obtain ⟨U, hU, rfl⟩ := hx'
      exact ⟨U, ⟨hU, hxdual⟩, rfl⟩
  have htau_E : pauliTau hαβ '' (𝒮_E : Set (Matrix.quditPauliGroup α β J)) =
      (S_E : Set (SymplecticSpace F J)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, 𝒮_E, Subgroup.mem_inf, mem_pauliTauComap_iff,
      Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨U, ⟨_, hUE⟩, rfl⟩; exact hUE
    · intro hxE
      have hxS : x ∈ (S : Set (SymplecticSpace F J)) := hSE_le hxE
      rw [← hS] at hxS
      obtain ⟨U, hU, rfl⟩ := hxS
      exact ⟨U, ⟨hU, hxE⟩, rfl⟩
  refine ⟨𝒮_E, S_E, hSE_noniso, hdisj, hsup, htau_I, htau_E, ?_, ?_, ?_⟩
  · intro U ⟨hUI, hUE⟩
    rw [← pauliTau_eq_zero_iff_mem_center hαβ]
    have hxI : pauliTau hαβ U ∈ symplecticRadical S := by
      rw [← SetLike.mem_coe, ← htau_I]; exact ⟨U, hUI, rfl⟩
    have hxE : pauliTau hαβ U ∈ S_E := hUE.2
    exact Submodule.disjoint_def.mp hdisj _ hxI hxE
  · intro u hu v hv
    have hu2 := pauliCentralizer_def 𝒮 ▸ hu.2
    exact (hu2 v hv.1).symm
  · refine le_antisymm (sup_le inf_le_left inf_le_left) fun U hU ↦ ?_
    have hxS : pauliTau hαβ U ∈ S := by
      rw [← SetLike.mem_coe, ← hS]; exact ⟨U, hU, rfl⟩
    rw [← hsup] at hxS
    obtain ⟨xI, hxI, xE, hxE, hx_eq⟩ := Submodule.mem_sup.mp hxS
    have hxE' : xE ∈ (S_E : Set (SymplecticSpace F J)) := hxE
    rw [← htau_E] at hxE'
    obtain ⟨v, hv, hv_eq⟩ := hxE'
    have hcent_mem : U * v⁻¹ ∈ pauliCentralizer 𝒮 := by
      rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS, pauliTau_mul, pauliTau_inv,
        hv_eq, ← hx_eq, add_neg_cancel_right]
      exact (symplecticRadical_def S ▸ hxI).2
    have hu_mem : U * v⁻¹ ∈ 𝒮_I := ⟨𝒮.mul_mem hU (𝒮.inv_mem hv.1), hcent_mem⟩
    have hmul : (U * v⁻¹) * v = U := inv_mul_cancel_right U v
    rw [← hmul]
    exact Subgroup.mul_mem_sup hu_mem hv

/-- Complex Hilbert-space stabilizer code `𝒬(𝒮) = {ψ | ∀ U ∈ 𝒮, U ψ = ψ}` on `J` qudits. -/
noncomputable def stabilizerCodeSpace {J : Type*} [Fintype J] [DecidableEq J]
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
    Submodule ℂ ((J → I → ZMod p) → ℂ) :=
  ⨅ U : 𝒮, LinearMap.ker (Matrix.mulVecLin U.1.1.1 - LinearMap.id)

theorem mem_stabilizerCodeSpace_iff {J : Type*} [Fintype J] [DecidableEq J]
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) (ψ : (J → I → ZMod p) → ℂ) :
    ψ ∈ stabilizerCodeSpace 𝒮 ↔ ∀ U ∈ 𝒮, Matrix.mulVec U.1.1 ψ = ψ := by
  simp only [stabilizerCodeSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall]

/-- Dimension formula `dim_ℂ 𝒬(𝒮) = q^{n - m}` for a scalar-free stabilizer `𝒮` of
cardinality `q^m` (`m ≤ n`). -/
theorem finrank_stabilizerCodeSpace {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hfree : Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)))
    {m : ℕ} (hm : m ≤ Fintype.card J)
    (hcard : Nat.card 𝒮 = Nat.card F ^ m) :
    Module.finrank ℂ (stabilizerCodeSpace 𝒮) = Nat.card F ^ (Fintype.card J - m) := by
  classical
  have : Finite (Matrix.quditPauliGroup α β J) := finite_quditPauliGroup hαβ
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite 𝒮
  let V := (J → I → ZMod p) → ℂ
  have hcardS : Fintype.card 𝒮 = Nat.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hcardS_pos : 0 < Fintype.card 𝒮 := by
    rw [hcardS]; exact pow_pos Finite.card_pos m
  have hcardS_ne : (Fintype.card 𝒮 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcardS_pos.ne'
  let P : V →ₗ[ℂ] V :=
    (Fintype.card 𝒮 : ℂ)⁻¹ • ∑ U : 𝒮, Matrix.mulVecLin U.1.1.1
  have hP_mem : ∀ ψ : V, P ψ ∈ stabilizerCodeSpace 𝒮 := by
    intro ψ
    rw [mem_stabilizerCodeSpace_iff]
    intro W hW
    let wSub : 𝒮 := ⟨W, hW⟩
    have hmul : Matrix.mulVec W.1.1 (P ψ) =
        (Fintype.card 𝒮 : ℂ)⁻¹ • ∑ U : 𝒮, Matrix.mulVecLin (wSub * U).1.1.1 ψ := by
      change Matrix.mulVecLin W.1.1 (P ψ) = _
      dsimp only [P]
      rw [LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      change Matrix.mulVec W.1.1 (Matrix.mulVec U.1.1.1 ψ) =
        Matrix.mulVec (W.1.1 * U.1.1.1) ψ
      rw [Matrix.mulVec_mulVec]
    rw [hmul]
    dsimp only [P]
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    exact Fintype.sum_bijective (fun U : 𝒮 ↦ wSub * U) (Group.mulLeft_bijective wSub)
      (fun U ↦ Matrix.mulVecLin (wSub * U).1.1.1 ψ) (fun U ↦ Matrix.mulVecLin U.1.1.1 ψ)
      fun _ ↦ rfl
  have hP_fix : ∀ ψ : V, ψ ∈ stabilizerCodeSpace 𝒮 → P ψ = ψ := by
    intro ψ hψ
    rw [mem_stabilizerCodeSpace_iff] at hψ
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : ∑ U : 𝒮, Matrix.mulVecLin U.1.1.1 ψ = (Fintype.card 𝒮 : ℂ) • ψ := by
      have hconst : ∀ U : 𝒮, Matrix.mulVecLin U.1.1.1 ψ = ψ := fun U ↦ hψ U.1 U.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ext σ
      rfl
    rw [hsum, smul_smul, inv_mul_cancel₀ hcardS_ne, one_smul]
  have hproj : LinearMap.IsProj (stabilizerCodeSpace 𝒮) P := ⟨hP_mem, hP_fix⟩
  have htr_range : LinearMap.trace ℂ V P = (Module.finrank ℂ (stabilizerCodeSpace 𝒮) : ℂ) :=
    hproj.trace
  have htr_sum : LinearMap.trace ℂ V P =
      (Fintype.card 𝒮 : ℂ)⁻¹ * ∑ U : 𝒮, Matrix.trace U.1.1.1 := by
    simp only [P, map_smul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    exact Matrix.trace_toLin'_eq U.1.1.1
  have htr_elem : ∀ U : 𝒮,
      Matrix.trace U.1.1.1 = if U = 1 then (Fintype.card (J → I → ZMod p) : ℂ) else 0 := by
    intro U
    by_cases hU1 : U = 1
    · subst hU1
      simp [Matrix.trace_one]
    · simp only [hU1, ↓reduceIte]
      have hnot_cent : U.1 ∉ Subgroup.center (Matrix.quditPauliGroup α β J) := by
        intro hc
        exact hU1 (Subtype.ext (Subgroup.disjoint_def.mp hfree U.2 hc))
      have htau_ne : pauliTau hαβ U.1 ≠ 0 := by
        rwa [ne_eq, pauliTau_eq_zero_iff_mem_center hαβ]
      obtain ⟨r, hr⟩ := pauliTau_spec hαβ U.1
      rw [hr, Matrix.trace_smul, Matrix.trace_quditPauli]
      have hnot_zero : ¬ ((pauliTau hαβ U.1).1 = 0 ∧ (pauliTau hαβ U.1).2 = 0) := by
        rintro ⟨h1, h2⟩
        exact htau_ne (Prod.ext h1 h2)
      simp [hnot_zero]
  have hsum_val : ∑ U : 𝒮, Matrix.trace U.1.1.1 = (Fintype.card (J → I → ZMod p) : ℂ) := by
    simp_rw [htr_elem]
    simp
  rw [htr_sum, hsum_val] at htr_range
  have hmul_eq : (Fintype.card 𝒮 : ℂ) * (Module.finrank ℂ (stabilizerCodeSpace 𝒮) : ℂ) =
      (Fintype.card (J → I → ZMod p) : ℂ) := by
    rw [← htr_range, ← mul_assoc, mul_inv_cancel₀ hcardS_ne, one_mul]
  have hnat : Fintype.card 𝒮 * Module.finrank ℂ (stabilizerCodeSpace 𝒮) =
      Fintype.card (J → I → ZMod p) := by
    exact_mod_cast hmul_eq
  have hdim_tot : Fintype.card (J → I → ZMod p) = Nat.card F ^ Fintype.card J := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card p]
    congr 1
    rw [← ZMod.card p, ← Fintype.card_fun, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr α.equivFun.symm.toEquiv
  rw [hcardS, hdim_tot] at hnat
  have hpow : Nat.card F ^ m * Nat.card F ^ (Fintype.card J - m) = Nat.card F ^ Fintype.card J := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Finite.card_pos m) (hnat.trans hpow.symm)

theorem le_stabilizerDistance_of_forall {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hne : (logicalErrorWeights hαβ 𝒮).Nonempty) {d : ℕ}
    (hforall : ∀ U ∈ pauliCentralizer 𝒮,
      pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) →
      d ≤ pauliWeight hαβ U) :
    d ≤ stabilizerDistance hαβ 𝒮 := by
  rw [stabilizerDistance_def]
  refine le_csInf hne ?_
  rintro w ⟨U, hU_cent, hU_not, rfl⟩
  exact hforall U hU_cent hU_not

theorem exists_min_logicalError {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hne : (logicalErrorWeights hαβ 𝒮).Nonempty) :
    ∃ U ∈ pauliCentralizer 𝒮,
      pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) ∧
      pauliWeight hαβ U = stabilizerDistance hαβ 𝒮 := by
  rw [stabilizerDistance_def]
  exact Nat.sInf_mem hne

theorem logicalErrorWeights_nonempty_of_finrank_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    (hlt : Module.finrank F S < Fintype.card J) :
    (logicalErrorWeights hαβ 𝒮).Nonempty := by
  have hdim_dual : Module.finrank F S < Module.finrank F (symplecticDual S) := by
    have hsum := finrank_add_finrank_symplecticDual S
    omega
  have hnot_le : ¬ (symplecticDual S ≤ S) := fun hle ↦
    not_lt_of_ge (Submodule.finrank_mono hle) hdim_dual
  obtain ⟨x, hx_dual, hx_not_S⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  let U : Matrix.quditPauliGroup α β J := pauliLiftGroupElem (α := α) (β := β) x
  have hU_tau : pauliTau hαβ U = x := pauliTau_pauliLiftGroupElem hαβ x
  have hU_cent : U ∈ pauliCentralizer 𝒮 := by
    rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS, hU_tau]
    exact hx_dual
  have hU_not : pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) := by
    rw [hS, hU_tau]
    exact hx_not_S
  exact ⟨pauliWeight hαβ U, U, hU_cent, hU_not, rfl⟩

theorem one_le_stabilizerDistance_of_finrank_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    (hlt : Module.finrank F S < Fintype.card J) :
    1 ≤ stabilizerDistance hαβ 𝒮 := by
  obtain ⟨U, _, hU_not, hU_eq⟩ := Nat.sInf_mem
    (logicalErrorWeights_nonempty_of_finrank_lt hαβ 𝒮 S hS hlt)
  rw [stabilizerDistance_def, ← hU_eq]
  by_contra! h0
  have hw0 : pauliWeight hαβ U = 0 := by omega
  have hcent : U ∈ Subgroup.center (Matrix.quditPauliGroup α β J) :=
    (pauliWeight_eq_zero_iff hαβ U).mp hw0
  apply hU_not
  refine ⟨1, 𝒮.one_mem, ?_⟩
  rw [pauliTau_one, (pauliTau_eq_zero_iff_mem_center hαβ U).mpr hcent]

theorem stabilizerDistance_le_of_mem {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    {U : Matrix.quditPauliGroup α β J} (hcent : U ∈ pauliCentralizer 𝒮)
    (hnot : pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J))) :
    stabilizerDistance hαβ 𝒮 ≤ pauliWeight hαβ U := by
  rw [stabilizerDistance_def]
  exact Nat.sInf_le ⟨U, hcent, hnot, rfl⟩

/-- Knill–Laflamme error-correction condition on `stabilizerCodeSpace 𝒮`: every Pauli error
`E` with `pauliWeight hαβ E < stabilizerDistance hαβ 𝒮` acts as a scalar multiple of the identity
on `stabilizerCodeSpace 𝒮`. -/
theorem knillLaflamme_stabilizerCodeSpace {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (E : Matrix.quditPauliGroup α β J)
    (hwt : pauliWeight hαβ E < stabilizerDistance hαβ 𝒮) :
    ∃ c : ℂ, ∀ ψ φ : stabilizerCodeSpace 𝒮,
      ∑ σ : J → I → ZMod p, star (ψ.1 σ) * Matrix.mulVec E.1.1 φ.1 σ =
        c * ∑ σ : J → I → ZMod p, star (ψ.1 σ) * φ.1 σ := by
  by_cases hcent : E ∈ pauliCentralizer 𝒮
  · have himg : pauliTau hαβ E ∈ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) := by
      by_contra hnot
      exact not_lt_of_ge (stabilizerDistance_le_of_mem hαβ 𝒮 hcent hnot) hwt
    obtain ⟨U, hU, hEU⟩ := himg
    obtain ⟨r₁, hr₁⟩ := pauliTau_spec hαβ E
    obtain ⟨r₂, hr₂⟩ := pauliTau_spec hαβ U
    have hphase_ne : Matrix.quditHalfPhase p ^ r₂.val ≠ 0 := by
      rw [Matrix.quditHalfPhase_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
    let c : ℂ := (Matrix.quditHalfPhase p ^ r₁.val) * (Matrix.quditHalfPhase p ^ r₂.val)⁻¹
    have hmat : E.1.1 = c • U.1.1 := by
      rw [hr₁, hr₂, ← hEU, smul_smul, mul_assoc, inv_mul_cancel₀ hphase_ne, mul_one]
    refine ⟨c, fun ψ φ ↦ ?_⟩
    have hUφ : Matrix.mulVec U.1.1 φ.1 = φ.1 :=
      (mem_stabilizerCodeSpace_iff 𝒮 φ.1).mp φ.2 U hU
    rw [hmat, Matrix.smul_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, congrFun hUφ σ]
    ring
  · rw [mem_pauliCentralizer_iff hαβ] at hcent
    push Not at hcent
    obtain ⟨U, hU, htr_ne⟩ := hcent
    obtain ⟨r₁, hr₁⟩ := pauliTau_spec hαβ E
    obtain ⟨r₂, hr₂⟩ := pauliTau_spec hαβ U
    let θ : ZMod p := -traceSymplecticInner p (pauliTau hαβ E) (pauliTau hαβ U)
    have hcomm_mat : E.1.1 * U.1.1 = WeylHeisenberg.rootOfUnity θ • (U.1.1 * E.1.1) := by
      rw [hr₁, hr₂, smul_mul_smul_comm, smul_mul_smul_comm,
        mul_comm (Matrix.quditHalfPhase p ^ r₁.val), smul_smul,
        Matrix.quditPauli_mul_comm hαβ,
        quditSymplecticTrace_sub_eq_neg_traceSymplecticInner, smul_smul, mul_comm]
    have hroot_ne : WeylHeisenberg.rootOfUnity θ ≠ 1 := by
      intro h1
      have h0 : θ = 0 := (WeylHeisenberg.rootOfUnity_eq_one_iff θ).mp h1
      exact htr_ne (neg_eq_zero.mp h0)
    refine ⟨0, fun ψ φ ↦ ?_⟩
    rw [zero_mul]
    have hUφ : Matrix.mulVec U.1.1 φ.1 = φ.1 :=
      (mem_stabilizerCodeSpace_iff 𝒮 φ.1).mp φ.2 U hU
    have hUψ : Matrix.mulVec U.1.1 ψ.1 = ψ.1 :=
      (mem_stabilizerCodeSpace_iff 𝒮 ψ.1).mp ψ.2 U hU
    have hU_unit : U.1.1ᴴ * U.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.1.2
    let S_ip : ℂ := ∑ σ : J → I → ZMod p, star (ψ.1 σ) * Matrix.mulVec E.1.1 φ.1 σ
    have h1 : S_ip = WeylHeisenberg.rootOfUnity θ * S_ip := by
      calc
        S_ip = ∑ σ, star (ψ.1 σ) * Matrix.mulVec E.1.1 (Matrix.mulVec U.1.1 φ.1) σ := by
            simp only [S_ip, hUφ]
        _ = ∑ σ, star (ψ.1 σ) * Matrix.mulVec (E.1.1 * U.1.1) φ.1 σ := by
            simp only [Matrix.mulVec_mulVec]
        _ = WeylHeisenberg.rootOfUnity θ *
              ∑ σ, star (ψ.1 σ) * Matrix.mulVec U.1.1 (Matrix.mulVec E.1.1 φ.1) σ := by
            rw [hcomm_mat, Matrix.smul_mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
            ring
        _ = WeylHeisenberg.rootOfUnity θ *
              ∑ σ, star (Matrix.mulVec U.1.1 ψ.1 σ) * Matrix.mulVec E.1.1 φ.1 σ := by
            congr 1
            have hadj : ∀ x y : (J → I → ZMod p) → ℂ,
                ∑ σ, star (x σ) * Matrix.mulVec U.1.1 y σ =
                  ∑ σ, star (Matrix.mulVec U.1.1ᴴ x σ) * y σ := fun x y ↦ by
              simp only [Matrix.mulVec, dotProduct, star_sum, star_mul',
                Matrix.conjTranspose_apply, star_star, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
              ring
            rw [hadj]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            have hinv : Matrix.mulVec U.1.1ᴴ ψ.1 = ψ.1 := by
              calc
                Matrix.mulVec U.1.1ᴴ ψ.1 = Matrix.mulVec U.1.1ᴴ (Matrix.mulVec U.1.1 ψ.1) := by
                  rw [hUψ]
                _ = Matrix.mulVec (U.1.1ᴴ * U.1.1) ψ.1 := by rw [Matrix.mulVec_mulVec]
                _ = ψ.1 := by rw [hU_unit, Matrix.one_mulVec]
            rw [congrFun hinv σ, congrFun hUψ σ]
        _ = WeylHeisenberg.rootOfUnity θ * S_ip := by simp only [S_ip, hUψ]
    have hdiff : (1 - WeylHeisenberg.rootOfUnity θ) * S_ip = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hroot_ne.symm)

theorem le_eaStabilizerDistance_of_forall {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hne : (eaLogicalErrorWeights hαβ 𝒮).Nonempty) {d : ℕ}
    (hforall : ∀ U ∈ pauliCentralizer 𝒮,
      pauliTau hαβ U ∉
        pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 :
          Subgroup (Matrix.quditPauliGroup α β J)) :
          Set (Matrix.quditPauliGroup α β J)) →
      d ≤ pauliWeight hαβ U) :
    d ≤ eaStabilizerDistance hαβ 𝒮 := by
  rw [eaStabilizerDistance_def]
  refine le_csInf hne ?_
  rintro w ⟨U, hU_cent, hU_not, rfl⟩
  exact hforall U hU_cent hU_not

theorem exists_min_eaLogicalError {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hne : (eaLogicalErrorWeights hαβ 𝒮).Nonempty) :
    ∃ U ∈ pauliCentralizer 𝒮,
      pauliTau hαβ U ∉
        pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 :
          Subgroup (Matrix.quditPauliGroup α β J)) :
          Set (Matrix.quditPauliGroup α β J)) ∧
      pauliWeight hαβ U = eaStabilizerDistance hαβ 𝒮 := by
  rw [eaStabilizerDistance_def]
  exact Nat.sInf_mem hne

private lemma eaLogicalErrorWeights_nonempty_of_finrank_lt_aux {J : Type*} [Fintype J]
    [DecidableEq J] (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    (hdim_dual : Module.finrank F (symplecticRadical S) < Module.finrank F (symplecticDual S)) :
    (eaLogicalErrorWeights hαβ 𝒮).Nonempty := by
  obtain ⟨_, _, _, _, _, htau_I, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮 S hS
  have hnot_le : ¬ (symplecticDual S ≤ symplecticRadical S) := fun hle ↦
    not_lt_of_ge (Submodule.finrank_mono hle) hdim_dual
  obtain ⟨x, hx_dual, hx_not_I⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  let U : Matrix.quditPauliGroup α β J := pauliLiftGroupElem (α := α) (β := β) x
  have hU_tau : pauliTau hαβ U = x := pauliTau_pauliLiftGroupElem hαβ x
  have hU_cent : U ∈ pauliCentralizer 𝒮 := by
    rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS, hU_tau]
    exact hx_dual
  have hU_not : pauliTau hαβ U ∉
      pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
        Set (Matrix.quditPauliGroup α β J)) := by
    rw [htau_I, hU_tau]
    exact hx_not_I
  exact ⟨pauliWeight hαβ U, U, hU_cent, hU_not, rfl⟩

theorem eaLogicalErrorWeights_nonempty_of_radical_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    (hlt : Module.finrank F S + Module.finrank F (symplecticRadical S) < 2 * Fintype.card J) :
    (eaLogicalErrorWeights hαβ 𝒮).Nonempty := by
  refine eaLogicalErrorWeights_nonempty_of_finrank_lt_aux hαβ 𝒮 S hS ?_
  have hsum := finrank_add_finrank_symplecticDual S
  omega

theorem eaStabilizerDistance_eq_stabilizerDistance_of_abelian {J : Type*} [Fintype J]
    [DecidableEq J] (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hcomm : ∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V) :
    eaStabilizerDistance hαβ 𝒮 = stabilizerDistance hαβ 𝒮 := by
  have hle : 𝒮 ≤ pauliCentralizer 𝒮 := by
    rw [pauliCentralizer_def]
    exact fun U hU V hV ↦ hcomm V hV U hU
  rw [eaStabilizerDistance_def, stabilizerDistance_def]
  congr 1
  ext w
  constructor <;> rintro ⟨U, hU_cent, hU_not, rfl⟩ <;> refine ⟨U, hU_cent, ?_, rfl⟩
  · rwa [inf_of_le_left hle] at hU_not
  · rwa [inf_of_le_left hle]

theorem eaLogicalErrorWeights_nonempty_of_finrank_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (hk : c + l < Fintype.card J) :
    (eaLogicalErrorWeights hαβ 𝒮).Nonempty := by
  refine eaLogicalErrorWeights_nonempty_of_finrank_lt_aux hαβ 𝒮 S hS ?_
  have hsum := finrank_add_finrank_symplecticDual S
  omega

theorem one_le_eaStabilizerDistance_of_finrank_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (hk : c + l < Fintype.card J) :
    1 ≤ eaStabilizerDistance hαβ 𝒮 := by
  obtain ⟨U, _, hU_not, hU_eq⟩ := Nat.sInf_mem
    (eaLogicalErrorWeights_nonempty_of_finrank_lt hαβ 𝒮 S hS hl hdimS hk)
  rw [eaStabilizerDistance_def, ← hU_eq]
  by_contra! h0
  have hw0 : pauliWeight hαβ U = 0 := by omega
  have hcent : U ∈ Subgroup.center (Matrix.quditPauliGroup α β J) :=
    (pauliWeight_eq_zero_iff hαβ U).mp hw0
  apply hU_not
  refine ⟨1, (𝒮 ⊓ pauliCentralizer 𝒮).one_mem, ?_⟩
  rw [pauliTau_one, (pauliTau_eq_zero_iff_mem_center hαβ U).mpr hcent]

theorem eaStabilizerDistance_le_of_mem {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    {U : Matrix.quditPauliGroup α β J} (hcent : U ∈ pauliCentralizer 𝒮)
    (hnot : pauliTau hαβ U ∉
      pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
        Set (Matrix.quditPauliGroup α β J))) :
    eaStabilizerDistance hαβ 𝒮 ≤ pauliWeight hαβ U := by
  rw [eaStabilizerDistance_def]
  exact Nat.sInf_le ⟨U, hcent, hnot, rfl⟩

/-- Any Abelian scalar-free Pauli subgroup `𝒮 ≤ Matrix.quditPauliGroup α β J` of cardinality
`q^m` with `m < |J|` admits a nontrivial logical error in `pauliCentralizer 𝒮`. -/
theorem logicalErrorWeights_nonempty_of_card_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hcomm : ∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V)
    (hfree : Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)))
    {m : ℕ} (hcard : Nat.card 𝒮 = Nat.card F ^ m) (hm_lt : m < Fintype.card J) :
    (logicalErrorWeights hαβ 𝒮).Nonempty := by
  classical
  let _ := Fintype.ofFinite F
  have hS_fin : Finite 𝒮 :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos Finite.card_pos m).ne')
  let S_z : Submodule (ZMod p) (SymplecticSpace F J) :=
    { carrier := pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J))
      zero_mem' := ⟨1, 𝒮.one_mem, pauliTau_one hαβ⟩
      add_mem' := by
        rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
        exact ⟨U * V, 𝒮.mul_mem hU hV, pauliTau_mul hαβ U V⟩
      smul_mem' := by
        rintro c _ ⟨U, hU, rfl⟩
        refine ⟨U ^ c.val, 𝒮.pow_mem hU c.val, ?_⟩
        have hpow : ∀ n : ℕ, pauliTau hαβ (U ^ n) = n • pauliTau hαβ U := fun n ↦ by
          induction n with
          | zero => simp [pauliTau_one]
          | succ n ihn => rw [pow_succ, pauliTau_mul, ihn, succ_nsmul]
        rw [hpow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }
  have hbij : Function.Bijective (fun U : 𝒮 ↦
      (⟨pauliTau hαβ U.1, ⟨U.1, U.2, rfl⟩⟩ : S_z)) := by
    refine ⟨fun U V hUV ↦ ?_, fun ⟨_, U, hU, rfl⟩ ↦ ⟨⟨U, hU⟩, rfl⟩⟩
    have h0 : pauliTau hαβ (U.1 * V.1⁻¹) = 0 := by
      have hUV' : pauliTau hαβ U.1 = pauliTau hαβ V.1 := congrArg Subtype.val hUV
      rw [pauliTau_mul, pauliTau_inv, hUV', add_neg_cancel]
    have h1 : U.1 * V.1⁻¹ = 1 :=
      Subgroup.disjoint_def.mp hfree (𝒮.mul_mem U.2 (𝒮.inv_mem V.2))
        ((pauliTau_eq_zero_iff_mem_center hαβ _).mp h0)
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  let r : ℕ := Module.finrank (ZMod p) F
  have hr_pos : 0 < r := Module.finrank_pos
  have hcard_F : Nat.card F = p ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_eq_fintype_card, ZMod.card]
  have hfin_Sz : Module.finrank (ZMod p) S_z = r * m := by
    have hSz : Nat.card S_z = p ^ Module.finrank (ZMod p) S_z := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := S_z), Nat.card_eq_fintype_card,
        ZMod.card p]
    refine Nat.pow_right_injective (Fact.out : p.Prime).two_le ?_
    dsimp only
    rw [← hSz, ← Nat.card_congr (Equiv.ofBijective _ hbij), hcard, hcard_F, ← pow_mul]
  let traceSympForm : LinearMap.BilinForm (ZMod p) (SymplecticSpace F J) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ traceSymplecticInner p x y
          map_add' := fun y₁ y₂ ↦ by
            rw [traceSymplecticInner_def, symplecticInner_add_right, map_add]; rfl
          map_smul' := fun c y ↦ by
            rw [traceSymplecticInner_def, ← algebraMap_smul F c y, symplecticInner_smul_right,
              ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [traceSymplecticInner_def, symplecticInner_add_left, map_add]; rfl
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [traceSymplecticInner_def, ← algebraMap_smul F c x, symplecticInner_smul_left,
          ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl }
  have htrace_alt : traceSympForm.IsAlt := fun x ↦ by
    change traceSymplecticInner p x x = 0; simp [traceSymplecticInner_def]
  have hsep : traceSympForm.SeparatingLeft := fun x hx ↦
    symplecticBilinForm_nondegenerate.1 x fun y ↦ by
      rw [symplecticBilinForm_apply]
      refine (traceForm_nondegenerate (ZMod p) F).1 (symplecticInner x y) fun c ↦ ?_
      rw [Algebra.traceForm_apply, mul_comm, ← symplecticInner_smul_right]
      exact hx (c • y)
  have htrace_nd : traceSympForm.Nondegenerate :=
    ⟨hsep, fun y hy ↦ hsep y fun x ↦ htrace_alt.isRefl x y (hy x)⟩
  have hfin_amb : Module.finrank (ZMod p) (SymplecticSpace F J) = 2 * (Fintype.card J * r) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← two_mul]
  have hsum_orth := LinearMap.BilinForm.finrank_add_finrank_orthogonal htrace_alt.isRefl S_z
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot htrace_nd, inf_bot_eq, finrank_bot, add_zero,
    hfin_amb, hfin_Sz] at hsum_orth
  have hiso : S_z ≤ traceSympForm.orthogonal S_z := by
    rintro _ ⟨U, hU, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨V, hV, rfl⟩
    exact (commute_quditPauliGroup_iff hαβ V U).mp (hcomm V hV U hU)
  have hne_orth : S_z ≠ traceSympForm.orthogonal S_z := fun heq ↦ by
    rw [← heq, hfin_Sz] at hsum_orth
    have hmul : r * m < Fintype.card J * r :=
      mul_comm r m ▸ Nat.mul_lt_mul_of_pos_right hm_lt hr_pos
    omega
  obtain ⟨x, hx_orth, hx_not⟩ :=
    IsConcreteLE.not_le_iff_exists.mp (lt_of_le_of_ne hiso hne_orth).not_ge
  let U : Matrix.quditPauliGroup α β J := pauliLiftGroupElem (α := α) (β := β) x
  have hU_tau : pauliTau hαβ U = x := pauliTau_pauliLiftGroupElem hαβ x
  have hU_cent : U ∈ pauliCentralizer 𝒮 := by
    rw [mem_pauliCentralizer_iff hαβ]
    intro V hV
    rw [hU_tau]
    exact htrace_alt.isRefl _ x ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx_orth) _ ⟨V, hV, rfl⟩)
  exact ⟨pauliWeight hαβ U, U, hU_cent, hU_tau ▸ hx_not, rfl⟩

private lemma one_le_stabilizerDistance_of_card_lt {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hcomm : ∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V)
    (hfree : Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)))
    {m : ℕ} (hcard : Nat.card 𝒮 = Nat.card F ^ m) (hm_lt : m < Fintype.card J) :
    1 ≤ stabilizerDistance hαβ 𝒮 := by
  refine le_stabilizerDistance_of_forall hαβ 𝒮
    (logicalErrorWeights_nonempty_of_card_lt hαβ 𝒮 hcomm hfree hcard hm_lt)
    fun V _ hV_not ↦ ?_
  by_contra! h0
  have hcent := (pauliWeight_eq_zero_iff hαβ V).mp (by omega : pauliWeight hαβ V = 0)
  exact hV_not ⟨1, 𝒮.one_mem, by rw [pauliTau_one,
    (pauliTau_eq_zero_iff_mem_center hαβ V).mpr hcent]⟩

/-- **Standard Stabilizer QECC Theorem** (`arXiv:2605.23119v1`, Theorem 1, lines 327–330): any
Abelian scalar-free subgroup `𝒮 ≤ Matrix.quditPauliGroup α β J` of cardinality `q^m` (`m ≤ n`)
stabilizes `stabilizerCodeSpace 𝒮` of dimension `q^{n - m}` with distance
`d = stabilizerDistance hαβ 𝒮` (`d ≥ 1` for `m < n`) and satisfies the Knill–Laflamme
condition. -/
theorem theorem_1_stabilizer_code {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hcomm : ∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V)
    (hfree : Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)))
    {m : ℕ} (hcard : Nat.card 𝒮 = Nat.card F ^ m) (hm_le : m ≤ Fintype.card J) :
    Nat.card 𝒮 = Nat.card F ^ m ∧
    Module.finrank ℂ (stabilizerCodeSpace 𝒮) = Nat.card F ^ (Fintype.card J - m) ∧
    (m < Fintype.card J → 1 ≤ stabilizerDistance hαβ 𝒮) ∧
    (∀ E : Matrix.quditPauliGroup α β J, pauliWeight hαβ E < stabilizerDistance hαβ 𝒮 →
      ∃ c : ℂ, ∀ ψ φ : stabilizerCodeSpace 𝒮,
        ∑ σ : J → I → ZMod p, star (ψ.1 σ) * Matrix.mulVec E.1.1 φ.1 σ =
          c * ∑ σ : J → I → ZMod p, star (ψ.1 σ) * φ.1 σ) :=
  ⟨hcard, finrank_stabilizerCodeSpace hαβ 𝒮 hfree hm_le hcard,
    fun hlt ↦ one_le_stabilizerDistance_of_card_lt hαβ 𝒮 hcomm hfree hcard hlt,
    fun E hwt ↦ knillLaflamme_stabilizerCodeSpace hαβ 𝒮 E hwt⟩

/-- Two Pauli subgroups `𝒮_big` on `J ⊕ Fin c` and `𝒮` on `J` are *puncturing equivalent* on
`Fin c` if the coordinate projection `punctureSymplecticSpace` maps `pauliTau '' 𝒮_big` onto
`pauliTau '' 𝒮`. -/
def IsPuncturingEquivalent {J : Type*} [Fintype J] [DecidableEq J] {c : ℕ}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮_big : Subgroup (Matrix.quditPauliGroup α β (J ⊕ Fin c)))
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) : Prop :=
  punctureSymplecticSpace F J (Fin c) ''
    (pauliTau hαβ '' (𝒮_big : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c)))) =
    pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J))

theorem isPuncturingEquivalent_iff {J : Type*} [Fintype J] [DecidableEq J] {c : ℕ}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮_big : Subgroup (Matrix.quditPauliGroup α β (J ⊕ Fin c)))
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J)) :
    IsPuncturingEquivalent hαβ 𝒮_big 𝒮 ↔
      punctureSymplecticSpace F J (Fin c) ''
        (pauliTau hαβ '' (𝒮_big : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c)))) =
        pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) := by exact Iff.rfl

/-- **Entanglement-Assisted Stabilizer Theorem** (`arXiv:2605.23119v1`, Theorem 2): any
EA-stabilizer `𝒮 ≤ Matrix.quditPauliGroup α β J` projecting onto
`S = S_I ⊕ S_E` (`dim S_I = l`, `dim S_E = 2c`, automatically `c + l ≤ n`) extends to an Abelian
scalar-free stabilizer `𝒮_ext ≤ Matrix.quditPauliGroup α β (J ⊕ Fin c)` on `n + c` qudits
stabilizing a code of dimension `q^{n - c - l}` (`k = n - c - l`), puncturing back to `S`, and whose
Alice-supported logical distance equals `eaStabilizerDistance hαβ 𝒮`. -/
theorem theorem_2_eaqecc {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c) :
    ∃ (𝒮_ext : Subgroup (Matrix.quditPauliGroup α β (J ⊕ Fin c)))
      (S_ext : Submodule F (SymplecticSpace F (J ⊕ Fin c))),
      (∀ U ∈ 𝒮_ext, ∀ V ∈ 𝒮_ext, Commute U V) ∧
      Disjoint 𝒮_ext (Subgroup.center (Matrix.quditPauliGroup α β (J ⊕ Fin c))) ∧
      (pauliTau hαβ '' (𝒮_ext : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c))) =
        (S_ext : Set (SymplecticSpace F (J ⊕ Fin c)))) ∧
      Module.finrank F S_ext = l + 2 * c ∧
      Nat.card 𝒮_ext = Nat.card F ^ (l + 2 * c) ∧
      Module.finrank ℂ (stabilizerCodeSpace 𝒮_ext) = Nat.card F ^ (Fintype.card J - c - l) ∧
      IsPuncturingEquivalent hαβ 𝒮_ext 𝒮 ∧
      (∀ w : SymplecticSpace F J,
        padSymplecticLeft (J₂ := Fin c) w ∈
          (symplecticDual S_ext : Set (SymplecticSpace F (J ⊕ Fin c))) \
            (S_ext : Set (SymplecticSpace F (J ⊕ Fin c))) ↔
          w ∈ (symplecticDual S : Set (SymplecticSpace F J)) \
            (symplecticRadical S : Set (SymplecticSpace F J))) := by
  classical
  have hk : c + l ≤ Fintype.card J := by
    have hsum := finrank_add_finrank_symplecticDual S
    have hrad : Module.finrank F (symplecticRadical S) ≤ Module.finrank F (symplecticDual S) :=
      Submodule.finrank_mono (symplecticRadical_def S ▸ inf_le_right)
    omega
  obtain ⟨_, S_E, hSE_noniso, hdisj, hsup, _, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮 S hS
  have hdimSE : Module.finrank F S_E = 2 * c := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (symplecticRadical S) S_E
    rw [hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero, hl, hdimS] at hadd
    omega
  obtain ⟨c', e, f, hdimSE', he_mem, hf_mem, hef, hee, hff, hspan_E, hli_E⟩ :=
    exists_symplectic_basis_of_isSymplecticNonIsotropic hSE_noniso
  have hc_eq : c' = c := by omega
  subst hc_eq
  let e' : Fin c' → SymplecticSpace F (Fin c') := fun i ↦ (Pi.single i 1, 0)
  let f' : Fin c' → SymplecticSpace F (Fin c') := fun i ↦ (0, Pi.single i 1)
  have he'f' : ∀ i j, symplecticInner (e' i) (f' j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [symplecticInner_def, e', f', Pi.zero_apply, mul_zero, sub_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have he'e' : ∀ i j, symplecticInner (e' i) (e' j) = 0 := fun i j ↦ by
    simp [symplecticInner_def, e']
  have hf'f' : ∀ i j, symplecticInner (f' i) (f' j) = 0 := fun i j ↦ by
    simp [symplecticInner_def, f']
  let embedI : SymplecticSpace F J →ₗ[F] SymplecticSpace F (J ⊕ Fin c') :=
    { toFun := padSymplecticLeft (J₂ := Fin c')
      map_add' := fun x y ↦ by ext u <;> rcases u with j | i <;> simp [padSymplecticLeft]
      map_smul' := fun r x ↦ by ext u <;> rcases u with j | i <;> simp [padSymplecticLeft] }
  let genE : Fin c' ⊕ Fin c' → SymplecticSpace F (J ⊕ Fin c') :=
    Sum.elim (fun i ↦ padSymplecticLeft (e i) + padSymplecticRight (f' i))
      (fun i ↦ padSymplecticLeft (f i) + padSymplecticRight (e' i))
  let S_ext : Submodule F (SymplecticSpace F (J ⊕ Fin c')) :=
    (symplecticRadical S).map embedI ⊔ Submodule.span F (Set.range genE)
  have hgenE_orth_I : ∀ (x : SymplecticSpace F J) (_ : x ∈ symplecticRadical S)
      (u : Fin c' ⊕ Fin c'), symplecticInner (embedI x) (genE u) = 0 := by
    intro x hx u
    rcases u with i | i
    · change symplecticInner (padSymplecticLeft x)
        (padSymplecticLeft (e i) + padSymplecticRight (f' i)) = 0
      rw [symplecticInner_add_right, symplecticInner_padLeft_padLeft,
        symplecticInner_padLeft_padRight, add_zero]
      exact mem_symplecticDual_iff.mp (symplecticRadical_def S ▸ hx).2 (e i)
        (hsup ▸ Submodule.mem_sup_right (he_mem i))
    · change symplecticInner (padSymplecticLeft x)
        (padSymplecticLeft (f i) + padSymplecticRight (e' i)) = 0
      rw [symplecticInner_add_right, symplecticInner_padLeft_padLeft,
        symplecticInner_padLeft_padRight, add_zero]
      exact mem_symplecticDual_iff.mp (symplecticRadical_def S ▸ hx).2 (f i)
        (hsup ▸ Submodule.mem_sup_right (hf_mem i))
  have hgenE_orth_E : ∀ u v : Fin c' ⊕ Fin c', symplecticInner (genE u) (genE v) = 0 := by
    intro u v
    rcases u with i | i <;> rcases v with j | j
    · change symplecticInner (padSymplecticLeft (e i) + padSymplecticRight (f' i))
        (padSymplecticLeft (e j) + padSymplecticRight (f' j)) = 0
      rw [symplecticInner_add_left, symplecticInner_add_right, symplecticInner_add_right,
        symplecticInner_padLeft_padLeft, symplecticInner_padLeft_padRight,
        symplecticInner_padRight_padLeft, symplecticInner_padRight_padRight,
        hee i j, hf'f' i j]
      simp
    · change symplecticInner (padSymplecticLeft (e i) + padSymplecticRight (f' i))
        (padSymplecticLeft (f j) + padSymplecticRight (e' j)) = 0
      rw [symplecticInner_add_left, symplecticInner_add_right, symplecticInner_add_right,
        symplecticInner_padLeft_padLeft, symplecticInner_padLeft_padRight,
        symplecticInner_padRight_padLeft, symplecticInner_padRight_padRight,
        hef i j, symplecticInner_neg_swap (e' j) (f' i), he'f' j i]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · change symplecticInner (padSymplecticLeft (f i) + padSymplecticRight (e' i))
        (padSymplecticLeft (e j) + padSymplecticRight (f' j)) = 0
      rw [symplecticInner_add_left, symplecticInner_add_right, symplecticInner_add_right,
        symplecticInner_padLeft_padLeft, symplecticInner_padLeft_padRight,
        symplecticInner_padRight_padLeft, symplecticInner_padRight_padRight,
        symplecticInner_neg_swap (e j) (f i), hef j i, he'f' i j]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · change symplecticInner (padSymplecticLeft (f i) + padSymplecticRight (e' i))
        (padSymplecticLeft (f j) + padSymplecticRight (e' j)) = 0
      rw [symplecticInner_add_left, symplecticInner_add_right, symplecticInner_add_right,
        symplecticInner_padLeft_padLeft, symplecticInner_padLeft_padRight,
        symplecticInner_padRight_padLeft, symplecticInner_padRight_padRight,
        hff i j, he'e' i j]
      simp
  have hSext_iso : IsSymplecticIsotropic S_ext := by
    rw [isSymplecticIsotropic_iff]
    intro x hx y hy
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx₁
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy₁
    have horth_span : ∀ z ∈ Submodule.span F (Set.range genE),
        ∀ w ∈ Submodule.span F (Set.range genE), symplecticInner z w = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨idx, rfl⟩ := hu
        intro w hw
        induction hw using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨jdx, rfl⟩ := hv
          exact hgenE_orth_E idx jdx
        | zero => simp
        | add u₁ u₂ _ _ ih₁ ih₂ => rw [symplecticInner_add_right, ih₁, ih₂, add_zero]
        | smul c u₁ _ ih => rw [symplecticInner_smul_right, ih, mul_zero]
      | zero => intro _ _; simp
      | add z₁ z₂ _ _ ih₁ ih₂ =>
        intro w hw; rw [symplecticInner_add_left, ih₁ w hw, ih₂ w hw, add_zero]
      | smul c z₁ _ ih =>
        intro w hw; rw [symplecticInner_smul_left, ih w hw, mul_zero]
    have horth_cross : ∀ (c₀ : SymplecticSpace F J) (_ : c₀ ∈ symplecticRadical S)
        (z : SymplecticSpace F (J ⊕ Fin c')), z ∈ Submodule.span F (Set.range genE) →
        symplecticInner (embedI c₀) z = 0 := by
      intro c₀ hc₀ z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨idx, rfl⟩ := hu
        exact hgenE_orth_I c₀ hc₀ idx
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [symplecticInner_add_right, ih₁, ih₂, add_zero]
      | smul r z₁ _ ih => rw [symplecticInner_smul_right, ih, mul_zero]
    have hab_eq : symplecticInner (embedI a) (embedI b) = symplecticInner a b :=
      symplecticInner_padLeft_padLeft a b
    rw [symplecticInner_add_left, symplecticInner_add_right, symplecticInner_add_right, hab_eq,
      isSymplecticIsotropic_iff.mp (symplecticRadical_isSymplecticIsotropic S) a ha b hb,
      horth_cross a ha y₂ hy₂,
      symplecticInner_neg_swap (embedI b) x₂, horth_cross b hb x₂ hx₂, neg_zero,
      horth_span x₂ hx₂ y₂ hy₂]
    simp
  have hgenE_li : LinearIndependent F genE := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpunct := congrArg (punctureSymplecticSpace F J (Fin c')) hg
    rw [map_sum, map_zero] at hpunct
    simp_rw [map_smul] at hpunct
    have hsum_eq : ∑ u : Fin c' ⊕ Fin c', g u • punctureSymplecticSpace F J (Fin c') (genE u) =
        ∑ i : Fin c', (g (Sum.inl i) • e i + g (Sum.inr i) • f i) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hl' : punctureSymplecticSpace F J (Fin c') (genE (Sum.inl i)) = e i := by
        ext j <;> simp [genE, padSymplecticLeft, padSymplecticRight]
      have hr' : punctureSymplecticSpace F J (Fin c') (genE (Sum.inr i)) = f i := by
        ext j <;> simp [genE, padSymplecticLeft, padSymplecticRight]
      rw [hl', hr']
    rw [hsum_eq] at hpunct
    have hab := hli_E (fun i ↦ g (Sum.inl i)) (fun i ↦ g (Sum.inr i)) hpunct
    intro u
    rcases u with i | i
    · exact congrFun hab.1 i
    · exact congrFun hab.2 i
  have hdisj_ext : Disjoint ((symplecticRadical S).map embedI)
      (Submodule.span F (Set.range genE)) := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hz₁
    obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hz₂
    have hg0 : ∀ u : Fin c' ⊕ Fin c', g u = 0 := by
      intro u
      rcases u with i | i
      · have h2 := congrFun (congrArg Prod.snd hg) (Sum.inr i)
        rw [Prod.snd_sum, Finset.sum_apply, Fintype.sum_sum_type] at h2
        have hsum1 : ∑ j : Fin c', (g (Sum.inl j) • genE (Sum.inl j)).2 (Sum.inr i) =
            g (Sum.inl i) := by
          rw [Finset.sum_eq_single i]
          · simp [genE, padSymplecticLeft, padSymplecticRight, f']
          · intro j _ hji
            simp [genE, padSymplecticLeft, padSymplecticRight, f', hji.symm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hsum2 : ∑ j : Fin c', (g (Sum.inr j) • genE (Sum.inr j)).2 (Sum.inr i) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [genE, padSymplecticLeft, padSymplecticRight, e']
        rw [hsum1, hsum2, add_zero] at h2
        exact h2
      · have h1 := congrFun (congrArg Prod.fst hg) (Sum.inr i)
        rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_sum_type] at h1
        have hsum1 : ∑ j : Fin c', (g (Sum.inl j) • genE (Sum.inl j)).1 (Sum.inr i) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [genE, padSymplecticLeft, padSymplecticRight, f']
        have hsum2 : ∑ j : Fin c', (g (Sum.inr j) • genE (Sum.inr j)).1 (Sum.inr i) =
            g (Sum.inr i) := by
          rw [Finset.sum_eq_single i]
          · simp [genE, padSymplecticLeft, padSymplecticRight, e']
          · intro j _ hji
            simp [genE, padSymplecticLeft, padSymplecticRight, e', hji.symm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum1, hsum2, zero_add] at h1
        exact h1
    rw [← hg]
    simp [hg0]
  have hembed_inj : Function.Injective embedI := fun x y hxy ↦ by
    ext j
    · exact congrFun (congrArg Prod.fst hxy) (Sum.inl j)
    · exact congrFun (congrArg Prod.snd hxy) (Sum.inl j)
  have hdim_ext : Module.finrank F S_ext = l + 2 * c' := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq ((symplecticRadical S).map embedI)
      (Submodule.span F (Set.range genE))
    rw [disjoint_iff.mp hdisj_ext, finrank_bot, add_zero,
      ((symplecticRadical S).equivMapOfInjective embedI hembed_inj).finrank_eq.symm, hl,
      finrank_span_eq_card hgenE_li, Fintype.card_sum, Fintype.card_fin, ← two_mul] at hadd
    exact hadd
  have htr_iso : ∀ x ∈ S_ext.restrictScalars (ZMod p),
      ∀ y ∈ S_ext.restrictScalars (ZMod p), traceSymplecticInner p x y = 0 := by
    intro x hx y hy
    rw [traceSymplecticInner_def, isSymplecticIsotropic_iff.mp hSext_iso x hx y hy, map_zero]
  obtain ⟨𝒮_ext, hcomm, hfree, htau_ext, hcard_ext⟩ :=
    exists_abelian_pauli_lift hαβ (S_ext.restrictScalars (ZMod p)) htr_iso
  have htau_ext' : pauliTau hαβ '' (𝒮_ext : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c'))) =
      (S_ext : Set (SymplecticSpace F (J ⊕ Fin c'))) := htau_ext
  have hcard_Sext : Nat.card (S_ext.restrictScalars (ZMod p)) = Nat.card F ^ (l + 2 * c') := by
    let b := Module.finBasis F S_ext
    have h_eq : Nat.card (S_ext.restrictScalars (ZMod p)) = Nat.card S_ext := rfl
    rw [h_eq, Nat.card_congr b.equivFun.toEquiv, hdim_ext, Nat.card_fun, Nat.card_fin]
  have hcard_ext' : Nat.card 𝒮_ext = Nat.card F ^ (l + 2 * c') := hcard_ext.trans hcard_Sext
  have hdim_le : l + 2 * c' ≤ Fintype.card (J ⊕ Fin c') := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hfin_code : Module.finrank ℂ (stabilizerCodeSpace 𝒮_ext) =
      Nat.card F ^ (Fintype.card J - c' - l) := by
    rw [finrank_stabilizerCodeSpace hαβ 𝒮_ext hfree hdim_le hcard_ext', Fintype.card_sum,
      Fintype.card_fin]
    congr 1
    omega
  have hpunct : IsPuncturingEquivalent hαβ 𝒮_ext 𝒮 := by
    rw [IsPuncturingEquivalent, htau_ext', hS]
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      refine S.add_mem ?_ ?_
      · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz₁
        have hp : punctureSymplecticSpace F J (Fin c') (embedI x) = x := by
          ext j <;> rfl
        rw [hp]
        exact (symplecticRadical_def S ▸ hx).1
      · obtain ⟨g, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hz₂
        rw [map_sum]
        refine S.sum_mem fun u _ ↦ ?_
        rw [map_smul]
        refine S.smul_mem (g u) ?_
        rcases u with i | i
        · have hp : punctureSymplecticSpace F J (Fin c') (genE (Sum.inl i)) = e i := by
            ext j <;> simp [genE, padSymplecticLeft, padSymplecticRight]
          rw [hp]
          exact hsup ▸ Submodule.mem_sup_right (he_mem i)
        · have hp : punctureSymplecticSpace F J (Fin c') (genE (Sum.inr i)) = f i := by
            ext j <;> simp [genE, padSymplecticLeft, padSymplecticRight]
          rw [hp]
          exact hsup ▸ Submodule.mem_sup_right (hf_mem i)
    · intro hy
      rw [← hsup] at hy
      obtain ⟨yI, hyI, yE, hyE, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a, b, rfl⟩ := hspan_E yE hyE
      let z : SymplecticSpace F (J ⊕ Fin c') :=
        embedI yI + ∑ i : Fin c', (a i • genE (Sum.inl i) + b i • genE (Sum.inr i))
      have hz_mem : z ∈ S_ext := by
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hyI))
          (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ ↦ ?_))
        exact Submodule.add_mem _
          (Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
          (Submodule.smul_mem _ (b i) (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
      refine ⟨z, hz_mem, ?_⟩
      dsimp only [z]
      rw [map_add, map_sum]
      have hpI : punctureSymplecticSpace F J (Fin c') (embedI yI) = yI := by
        ext j <;> rfl
      rw [hpI]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul]
      have hl' : punctureSymplecticSpace F J (Fin c') (genE (Sum.inl i)) = e i := by
        ext j <;> simp [genE, padSymplecticLeft, padSymplecticRight]
      have hr' : punctureSymplecticSpace F J (Fin c') (genE (Sum.inr i)) = f i := by
        ext j <;> simp [genE, padSymplecticLeft, padSymplecticRight]
      rw [hl', hr']
  have hdist_iff : ∀ w : SymplecticSpace F J,
      padSymplecticLeft (J₂ := Fin c') w ∈
        (symplecticDual S_ext : Set (SymplecticSpace F (J ⊕ Fin c'))) \
          (S_ext : Set (SymplecticSpace F (J ⊕ Fin c'))) ↔
        w ∈ (symplecticDual S : Set (SymplecticSpace F J)) \
          (symplecticRadical S : Set (SymplecticSpace F J)) := by
    intro w
    simp only [Set.mem_sdiff, SetLike.mem_coe, mem_symplecticDual_iff]
    constructor
    · rintro ⟨hdual, hnot⟩
      refine ⟨fun y hy ↦ ?_, fun hwI ↦ hnot (Submodule.mem_sup_left ⟨w, hwI, rfl⟩)⟩
      rw [← hsup] at hy
      obtain ⟨yI, hyI, yE, hyE, rfl⟩ := Submodule.mem_sup.mp hy
      rw [symplecticInner_add_right]
      have h1 : symplecticInner w yI = 0 := by
        have := hdual (embedI yI) (Submodule.mem_sup_left ⟨yI, hyI, rfl⟩)
        rwa [← symplecticInner_padLeft_padLeft (J₂ := Fin c') w yI]
      obtain ⟨a, b, rfl⟩ := hspan_E yE hyE
      have h2 : symplecticInner w (∑ i : Fin c', (a i • e i + b i • f i)) = 0 := by
        have hlin : ∀ s : Finset (Fin c'),
            symplecticInner w (∑ i ∈ s, (a i • e i + b i • f i)) =
              ∑ i ∈ s, (a i * symplecticInner w (e i) + b i * symplecticInner w (f i)) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, symplecticInner_add_right, symplecticInner_add_right,
              symplecticInner_smul_right, symplecticInner_smul_right, ih, Finset.sum_insert hk]
        rw [hlin Finset.univ]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hei : symplecticInner w (e i) = 0 := by
          have := hdual (genE (Sum.inl i))
            (Submodule.mem_sup_right (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
          change symplecticInner (padSymplecticLeft w)
            (padSymplecticLeft (e i) + padSymplecticRight (f' i)) = 0 at this
          rwa [symplecticInner_add_right, symplecticInner_padLeft_padLeft,
            symplecticInner_padLeft_padRight, add_zero] at this
        have hfi : symplecticInner w (f i) = 0 := by
          have := hdual (genE (Sum.inr i))
            (Submodule.mem_sup_right (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
          change symplecticInner (padSymplecticLeft w)
            (padSymplecticLeft (f i) + padSymplecticRight (e' i)) = 0 at this
          rwa [symplecticInner_add_right, symplecticInner_padLeft_padLeft,
            symplecticInner_padLeft_padRight, add_zero] at this
        rw [hei, hfi, mul_zero, mul_zero, add_zero]
      rw [h1, h2, add_zero]
    · rintro ⟨hdual, hnotI⟩
      refine ⟨fun z hz ↦ ?_, fun hz_mem ↦ ?_⟩
      · obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
        clear hz
        rw [symplecticInner_add_right]
        have h1 : symplecticInner (padSymplecticLeft (J₂ := Fin c') w) z₁ = 0 := by
          obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz₁
          change symplecticInner (padSymplecticLeft w) (padSymplecticLeft y) = 0
          rw [symplecticInner_padLeft_padLeft]
          exact hdual y (symplecticRadical_def S ▸ hy).1
        have h2 : symplecticInner (padSymplecticLeft (J₂ := Fin c') w) z₂ = 0 := by
          induction hz₂ using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨idx, rfl⟩ := hu
            rcases idx with i | i
            · change symplecticInner (padSymplecticLeft w)
                (padSymplecticLeft (e i) + padSymplecticRight (f' i)) = 0
              rw [symplecticInner_add_right, symplecticInner_padLeft_padLeft,
                symplecticInner_padLeft_padRight, add_zero]
              exact hdual (e i) (hsup ▸ Submodule.mem_sup_right (he_mem i))
            · change symplecticInner (padSymplecticLeft w)
                (padSymplecticLeft (f i) + padSymplecticRight (e' i)) = 0
              rw [symplecticInner_add_right, symplecticInner_padLeft_padLeft,
                symplecticInner_padLeft_padRight, add_zero]
              exact hdual (f i) (hsup ▸ Submodule.mem_sup_right (hf_mem i))
          | zero => simp
          | add u₁ u₂ _ _ ih₁ ih₂ => rw [symplecticInner_add_right, ih₁, ih₂, add_zero]
          | smul r u₁ _ ih => rw [symplecticInner_smul_right, ih, mul_zero]
        rw [h1, h2, add_zero]
      · obtain ⟨z₁, hz₁, z₂, hz₂, heq⟩ := Submodule.mem_sup.mp hz_mem
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz₁
        obtain ⟨g, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hz₂
        have hg0 : ∀ u : Fin c' ⊕ Fin c', g u = 0 := by
          intro u
          rcases u with i | i
          · have h2 := congrFun (congrArg Prod.snd heq) (Sum.inr i)
            rw [Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply,
              Fintype.sum_sum_type] at h2
            have hy0 : (embedI y).2 (Sum.inr i) = 0 := rfl
            have hw0 : (padSymplecticLeft (J₂ := Fin c') w).2 (Sum.inr i) = 0 := rfl
            have hsum1 : ∑ j : Fin c', (g (Sum.inl j) • genE (Sum.inl j)).2 (Sum.inr i) =
                g (Sum.inl i) := by
              rw [Finset.sum_eq_single i]
              · simp [genE, padSymplecticLeft, padSymplecticRight, f']
              · intro j _ hji
                simp [genE, padSymplecticLeft, padSymplecticRight, f', hji.symm]
              · intro h; exact (h (Finset.mem_univ i)).elim
            have hsum2 : ∑ j : Fin c', (g (Sum.inr j) • genE (Sum.inr j)).2 (Sum.inr i) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp [genE, padSymplecticLeft, padSymplecticRight, e']
            rw [hy0, hsum1, hsum2, zero_add, add_zero, hw0] at h2
            exact h2
          · have h1 := congrFun (congrArg Prod.fst heq) (Sum.inr i)
            rw [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply,
              Fintype.sum_sum_type] at h1
            have hy0 : (embedI y).1 (Sum.inr i) = 0 := rfl
            have hw0 : (padSymplecticLeft (J₂ := Fin c') w).1 (Sum.inr i) = 0 := rfl
            have hsum1 : ∑ j : Fin c', (g (Sum.inl j) • genE (Sum.inl j)).1 (Sum.inr i) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp [genE, padSymplecticLeft, padSymplecticRight, f']
            have hsum2 : ∑ j : Fin c', (g (Sum.inr j) • genE (Sum.inr j)).1 (Sum.inr i) =
                g (Sum.inr i) := by
              rw [Finset.sum_eq_single i]
              · simp [genE, padSymplecticLeft, padSymplecticRight, e']
              · intro j _ hji
                simp [genE, padSymplecticLeft, padSymplecticRight, e', hji.symm]
              · intro h; exact (h (Finset.mem_univ i)).elim
            rw [hy0, hsum1, hsum2, zero_add, zero_add, hw0] at h1
            exact h1
        simp only [hg0, zero_smul, Finset.sum_const_zero, add_zero] at heq
        exact hnotI (hembed_inj heq ▸ hy)
  exact ⟨𝒮_ext, S_ext, hcomm, hfree, htau_ext', hdim_ext, hcard_ext', hfin_code, hpunct, hdist_iff⟩

/-- Puncturing equivalence corollary (lines 342–344): the extended stabilizer `𝒮_ext` of
Theorem 2 is puncturing equivalent on `Fin c` to `𝒮`. -/
theorem theorem_2_puncturing_equiv {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c) :
    ∃ 𝒮_ext : Subgroup (Matrix.quditPauliGroup α β (J ⊕ Fin c)),
      IsPuncturingEquivalent hαβ 𝒮_ext 𝒮 := by
  obtain ⟨𝒮_ext, _, _, _, _, _, _, _, hpunct, _⟩ := theorem_2_eaqecc hαβ 𝒮 S hS hl hdimS
  exact ⟨𝒮_ext, hpunct⟩

/-- Companion to `theorem_2_eaqecc` (`arXiv:2605.23119v1`, Theorem 2): the
extended stabilizer `𝒮_ext` on `J ⊕ Fin c` satisfies all properties of `theorem_2_eaqecc` and its
Alice-supported logical distance equals `eaStabilizerDistance hαβ 𝒮`. -/
theorem theorem_2_eaqecc_aliceDistance {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c) :
    ∃ (𝒮_ext : Subgroup (Matrix.quditPauliGroup α β (J ⊕ Fin c)))
      (S_ext : Submodule F (SymplecticSpace F (J ⊕ Fin c))),
      (∀ U ∈ 𝒮_ext, ∀ V ∈ 𝒮_ext, Commute U V) ∧
      Disjoint 𝒮_ext (Subgroup.center (Matrix.quditPauliGroup α β (J ⊕ Fin c))) ∧
      (pauliTau hαβ '' (𝒮_ext : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c))) =
        (S_ext : Set (SymplecticSpace F (J ⊕ Fin c)))) ∧
      Module.finrank F S_ext = l + 2 * c ∧
      Nat.card 𝒮_ext = Nat.card F ^ (l + 2 * c) ∧
      Module.finrank ℂ (stabilizerCodeSpace 𝒮_ext) = Nat.card F ^ (Fintype.card J - c - l) ∧
      IsPuncturingEquivalent hαβ 𝒮_ext 𝒮 ∧
      (∀ w : SymplecticSpace F J,
        padSymplecticLeft (J₂ := Fin c) w ∈
          (symplecticDual S_ext : Set (SymplecticSpace F (J ⊕ Fin c))) \
            (S_ext : Set (SymplecticSpace F (J ⊕ Fin c))) ↔
          w ∈ (symplecticDual S : Set (SymplecticSpace F J)) \
            (symplecticRadical S : Set (SymplecticSpace F J))) ∧
      (∀ U ∈ pauliCentralizer 𝒮_ext,
        pauliTau hαβ U ∉
          pauliTau hαβ '' (𝒮_ext : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c))) →
        (pauliTau hαβ U).1 ∘ Sum.inr = 0 →
        (pauliTau hαβ U).2 ∘ Sum.inr = 0 →
        eaStabilizerDistance hαβ 𝒮 ≤ pauliWeight hαβ U) ∧
      eaStabilizerDistance hαβ 𝒮 =
        sInf {w : ℕ | ∃ U ∈ pauliCentralizer 𝒮_ext,
          pauliTau hαβ U ∉
            pauliTau hαβ '' (𝒮_ext : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c))) ∧
          (pauliTau hαβ U).1 ∘ Sum.inr = 0 ∧
          (pauliTau hαβ U).2 ∘ Sum.inr = 0 ∧
          pauliWeight hαβ U = w} := by
  obtain ⟨𝒮_ext, S_ext, hcomm, hfree, htau_ext, hdim_ext, hcard_ext, hfin_code, hpunct,
      hdist_iff⟩ :=
    theorem_2_eaqecc hαβ 𝒮 S hS hl hdimS
  obtain ⟨_, _, _, _, _, htau_I, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮 S hS
  have hset_eq :
      eaLogicalErrorWeights hαβ 𝒮 =
        {w : ℕ | ∃ U ∈ pauliCentralizer 𝒮_ext,
          pauliTau hαβ U ∉
            pauliTau hαβ '' (𝒮_ext : Set (Matrix.quditPauliGroup α β (J ⊕ Fin c))) ∧
          (pauliTau hαβ U).1 ∘ Sum.inr = 0 ∧
          (pauliTau hαβ U).2 ∘ Sum.inr = 0 ∧
          pauliWeight hαβ U = w} := by
    ext d
    constructor
    · rintro ⟨U₀, hU₀_cent, hU₀_not, rfl⟩
      let w₀ : SymplecticSpace F J := pauliTau hαβ U₀
      have hw₀_mem : w₀ ∈ (symplecticDual S : Set (SymplecticSpace F J)) \
          (symplecticRadical S : Set (SymplecticSpace F J)) := by
        refine ⟨?_, ?_⟩
        · dsimp only [w₀]
          rwa [SetLike.mem_coe, ← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS]
        · dsimp only [w₀]
          rwa [← htau_I]
      have hpad_mem := (hdist_iff w₀).mpr hw₀_mem
      let U : Matrix.quditPauliGroup α β (J ⊕ Fin c) :=
        pauliLiftGroupElem (α := α) (β := β) (padSymplecticLeft (J₂ := Fin c) w₀)
      have hU_tau : pauliTau hαβ U = padSymplecticLeft (J₂ := Fin c) w₀ :=
        pauliTau_pauliLiftGroupElem hαβ _
      refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮_ext S_ext htau_ext, hU_tau]
        exact hpad_mem.1
      · rw [htau_ext, hU_tau]
        exact hpad_mem.2
      · ext i; simp only [Function.comp_apply, hU_tau, padSymplecticLeft_fst_inr, Pi.zero_apply]
      · ext i; simp only [Function.comp_apply, hU_tau, padSymplecticLeft_snd_inr, Pi.zero_apply]
      · rw [pauliWeight_def, hU_tau, symplecticWeight_padSymplecticLeft]
        dsimp only [w₀]
        rw [← pauliWeight_def]
    · rintro ⟨U, hU_cent, hU_not, hr₁, hr₂, rfl⟩
      let w₀ : SymplecticSpace F J :=
        ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl)
      have hpad_eq : padSymplecticLeft (J₂ := Fin c) w₀ = pauliTau hαβ U := by
        ext (j | i)
        · rfl
        · exact (congrFun hr₁ i).symm
        · rfl
        · exact (congrFun hr₂ i).symm
      have hpad_mem : padSymplecticLeft (J₂ := Fin c) w₀ ∈
          (symplecticDual S_ext : Set (SymplecticSpace F (J ⊕ Fin c))) \
            (S_ext : Set (SymplecticSpace F (J ⊕ Fin c))) := by
        rw [hpad_eq]
        refine ⟨?_, ?_⟩
        · rwa [SetLike.mem_coe, ← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮_ext S_ext
            htau_ext]
        · rwa [← htau_ext]
      have hw₀_mem := (hdist_iff w₀).mp hpad_mem
      let U₀ : Matrix.quditPauliGroup α β J := pauliLiftGroupElem (α := α) (β := β) w₀
      have hU₀_tau : pauliTau hαβ U₀ = w₀ := pauliTau_pauliLiftGroupElem hαβ w₀
      refine ⟨U₀, ?_, ?_, ?_⟩
      · rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS, hU₀_tau]
        exact hw₀_mem.1
      · rw [htau_I, hU₀_tau]
        exact hw₀_mem.2
      · rw [pauliWeight_def, hU₀_tau, ← symplecticWeight_padSymplecticLeft (J₂ := Fin c) w₀,
          hpad_eq, ← pauliWeight_def]
  refine ⟨𝒮_ext, S_ext, hcomm, hfree, htau_ext, hdim_ext, hcard_ext, hfin_code, hpunct,
    hdist_iff, fun U hU_cent hU_not hr₁ hr₂ ↦ ?_, by rw [eaStabilizerDistance_def, hset_eq]⟩
  rw [eaStabilizerDistance_def, hset_eq]
  exact Nat.sInf_le ⟨U, hU_cent, hU_not, hr₁, hr₂, rfl⟩

end StabilizerTheory

end Papers.arxiv_2605_23119
