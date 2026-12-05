module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral

/-!
# Coordinate Partitions, Block Decompositions, and Coordinate Freezing on the Hamming Cube

Coordinate bipartitions $\omega = (I_\omega, J_\omega)$ of a finite index set $\iota$ with
$I_\omega = \{i \in \iota \mid \omega_i = \mathrm{false}\}$ and
$J_\omega = \{j \in \iota \mid \omega_j = \mathrm{true}\}$, product hypercube decomposition and
Fubini identities for real and complex uniform expectations, disjoint subset union and Walsh
character factorization across $(I_\omega, J_\omega)$, row and column Walsh polynomials $R_A(y)$
and $L_B(x)$, and coordinate freezing back to the ambient cube $\iota \to \mathrm{Bool}$.

All public declarations avoid `[DecidableEq ι]` so that coordinate restrictions over subtypes
compose seamlessly without auxiliary decidability synthesis.

## Main declarations

- `Papers.«arxiv-2609.12427».partitionGlue`, `Papers.«arxiv-2609.12427».partitionSplitEquiv`,
  `Papers.«arxiv-2609.12427».antipodalSubtypeFalseEquiv`,
  `Papers.«arxiv-2609.12427».antipodalSubtypeTrueEquiv`,
  `Papers.«arxiv-2609.12427».partitionGlue_antipodal`: coordinate gluing across $(I_\omega,
  J_\omega)$, canonical product equivalence with $\iota \to \mathrm{Bool}$, and antipodal swap
  symmetry.
- `Papers.«arxiv-2609.12427».cubeExpect_partitionGlue_left`,
  `Papers.«arxiv-2609.12427».cubeExpect_partitionGlue_right`,
  `Papers.«arxiv-2609.12427».cubeExpectC_partitionGlue_left`,
  `Papers.«arxiv-2609.12427».cubeExpectC_partitionGlue_right`: Fubini identities for `cubeExpect`
  and `cubeExpectC` over coordinate bipartitions.
- `Papers.«arxiv-2609.12427».partitionUnion`, `Papers.«arxiv-2609.12427».card_partitionUnion`,
  `Papers.«arxiv-2609.12427».subtype_left_partitionUnion`,
  `Papers.«arxiv-2609.12427».subtype_right_partitionUnion`,
  `Papers.«arxiv-2609.12427».partitionUnion_subtype`,
  `Papers.«arxiv-2609.12427».card_subtype_left_eq_filter`,
  `Papers.«arxiv-2609.12427».card_subtype_right_eq_filter`,
  `Papers.«arxiv-2609.12427».card_subtype_left_add_right`,
  `Papers.«arxiv-2609.12427».walshChar_partitionUnion_partitionGlue`,
  `Papers.«arxiv-2609.12427».sum_powersetCard_filter_left_card`: subset decomposition $S = A \sqcup
  B$, Walsh character multiplicativity $\chi_{A \sqcup B}(x, y) = \chi_A(x)\,\chi_B(y)$, and
  bijective block-degree summation.
- `Papers.«arxiv-2609.12427».rowPoly`, `Papers.«arxiv-2609.12427».colPoly`,
  `Papers.«arxiv-2609.12427».fourierCoeffC_rowPoly`,
  `Papers.«arxiv-2609.12427».fourierCoeffC_colPoly`, `Papers.«arxiv-2609.12427».rowPoly_eq_sum`,
  `Papers.«arxiv-2609.12427».colPoly_eq_sum`,
  `Papers.«arxiv-2609.12427».partitionGlue_eq_sum_fourierCoeffC`: row and column Walsh polynomials
  $R_A(y)$ and $L_B(x)$ and their spectral expansions.
- `Papers.«arxiv-2609.12427».freezeRight`, `Papers.«arxiv-2609.12427».freezeLeft`,
  `Papers.«arxiv-2609.12427».norm_slice_left_le`, `Papers.«arxiv-2609.12427».norm_slice_right_le`,
  `Papers.«arxiv-2609.12427».norm_freezeRight_le`, `Papers.«arxiv-2609.12427».norm_freezeLeft_le`,
  `Papers.«arxiv-2609.12427».fourierCoeffC_freezeRight`,
  `Papers.«arxiv-2609.12427».fourierCoeffC_freezeLeft`,
  `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_slice_left`,
  `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_slice_right`,
  `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_freezeRight`,
  `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_freezeLeft`,
  `Papers.«arxiv-2609.12427».sum_powersetCard_norm_fourierCoeffC_freezeRight`,
  `Papers.«arxiv-2609.12427».sum_powersetCard_norm_fourierCoeffC_freezeLeft`: coordinate freezing
  back to $\iota \to \mathrm{Bool}$, supremum-norm contractivity, Fourier degree stability, and
  exact level-$d$ Fourier $\ell_p$ preservation.

## Source correspondence

- `arXiv:2609.12427v1`, Section 2 (`\label{sec:proof}`):
  - Coordinate freezing stability (`lines 283–288`): `Papers.«arxiv-2609.12427».freezeRight`,
    `Papers.«arxiv-2609.12427».freezeLeft`, `Papers.«arxiv-2609.12427».norm_slice_left_le`,
    `Papers.«arxiv-2609.12427».norm_slice_right_le`,
    `Papers.«arxiv-2609.12427».norm_freezeRight_le`, `Papers.«arxiv-2609.12427».norm_freezeLeft_le`,
    `Papers.«arxiv-2609.12427».fourierCoeffC_freezeRight`,
    `Papers.«arxiv-2609.12427».fourierCoeffC_freezeLeft`,
    `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_slice_left`,
    `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_slice_right`,
    `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_freezeRight`,
    `Papers.«arxiv-2609.12427».hasFourierDegreeLEC_freezeLeft`,
    `Papers.«arxiv-2609.12427».sum_powersetCard_norm_fourierCoeffC_freezeRight`,
    `Papers.«arxiv-2609.12427».sum_powersetCard_norm_fourierCoeffC_freezeLeft`.
  - Coordinate bipartition $\omega = (I, J)$ and two-variable Walsh expansion (`lines 294–307`):
    `Papers.«arxiv-2609.12427».partitionGlue`, `Papers.«arxiv-2609.12427».partitionSplitEquiv`,
    `Papers.«arxiv-2609.12427».cubeExpect_partitionGlue_left`,
    `Papers.«arxiv-2609.12427».cubeExpect_partitionGlue_right`,
    `Papers.«arxiv-2609.12427».cubeExpectC_partitionGlue_left`,
    `Papers.«arxiv-2609.12427».cubeExpectC_partitionGlue_right`,
    `Papers.«arxiv-2609.12427».partitionUnion`,
    `Papers.«arxiv-2609.12427».walshChar_partitionUnion_partitionGlue`,
    `Papers.«arxiv-2609.12427».sum_powersetCard_filter_left_card`,
    `Papers.«arxiv-2609.12427».partitionGlue_eq_sum_fourierCoeffC`.
  - Row and column Walsh polynomials $R_A(y)$ and $L_B(x)$ (`lines 539–583`, `\eqref{eq:rows}`,
    `\eqref{eq:rowbound}`, `\eqref{eq:colbound}`): `Papers.«arxiv-2609.12427».rowPoly`,
    `Papers.«arxiv-2609.12427».colPoly`, `Papers.«arxiv-2609.12427».fourierCoeffC_rowPoly`,
    `Papers.«arxiv-2609.12427».fourierCoeffC_colPoly`, `Papers.«arxiv-2609.12427».rowPoly_eq_sum`,
    `Papers.«arxiv-2609.12427».colPoly_eq_sum`,
    `Papers.«arxiv-2609.12427».colPoly_eq_rowPoly_antipodal`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

/-! ### Coordinate Partition Gluing and Product Equivalence -/

section PartitionGlue

variable {ι : Type*}

/-- Glue subcube points $x : I_\omega \to \mathrm{Bool}$ and $y : J_\omega \to \mathrm{Bool}$
across the coordinate bipartition $I_\omega = \{i \in \iota \mid \omega_i = \mathrm{false}\}$,
$J_\omega = \{j \in \iota \mid \omega_j = \mathrm{true}\}$ into $\iota \to \mathrm{Bool}$. -/
def partitionGlue (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool)
    (y : {j : ι // ω j = true} → Bool) (k : ι) : Bool :=
  if h : ω k = false then x ⟨k, h⟩ else y ⟨k, Bool.eq_true_of_not_eq_false h⟩

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».partitionGlue`. -/
lemma partitionGlue_def (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool)
    (y : {j : ι // ω j = true} → Bool) (k : ι) :
    partitionGlue ω x y k =
      if h : ω k = false then x ⟨k, h⟩ else y ⟨k, Bool.eq_true_of_not_eq_false h⟩ := rfl

@[simp, grind =]
lemma partitionGlue_left (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool)
    (y : {j : ι // ω j = true} → Bool) (i : {i : ι // ω i = false}) :
    partitionGlue ω x y i.1 = x i := by
  simp [partitionGlue_def, i.2]

@[simp, grind =]
lemma partitionGlue_right (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool)
    (y : {j : ι // ω j = true} → Bool) (j : {j : ι // ω j = true}) :
    partitionGlue ω x y j.1 = y j := by
  have hj : ¬ω j.1 = false := by rw [j.2]; decide
  simp [partitionGlue_def, hj]

/-- Canonical product equivalence between $(I_\omega \to \mathrm{Bool}) \times
(J_\omega \to \mathrm{Bool})$ and the full Hamming cube $\iota \to \mathrm{Bool}$. -/
def partitionSplitEquiv (ω : ι → Bool) :
    (({i : ι // ω i = false} → Bool) × ({j : ι // ω j = true} → Bool)) ≃ (ι → Bool) where
  toFun p := partitionGlue ω p.1 p.2
  invFun z := (fun i ↦ z i.1, fun j ↦ z j.1)
  left_inv p := Prod.ext (funext fun i ↦ partitionGlue_left ω p.1 p.2 i)
    (funext fun j ↦ partitionGlue_right ω p.1 p.2 j)
  right_inv z := funext fun k ↦ by
    dsimp only
    rw [partitionGlue_def]
    split_ifs <;> rfl

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».partitionSplitEquiv`. -/
lemma partitionSplitEquiv_def (ω : ι → Bool) :
    (partitionSplitEquiv ω).toFun = (fun p ↦ partitionGlue ω p.1 p.2) := rfl

@[simp, grind =]
lemma partitionSplitEquiv_apply (ω : ι → Bool)
    (p : ({i : ι // ω i = false} → Bool) × ({j : ι // ω j = true} → Bool)) :
    partitionSplitEquiv ω p = partitionGlue ω p.1 p.2 := rfl

@[simp, grind =]
lemma partitionSplitEquiv_symm_apply (ω : ι → Bool) (z : ι → Bool) :
    (partitionSplitEquiv ω).symm z = (fun i ↦ z i.1, fun j ↦ z j.1) := rfl

/-- Equivalence identifying the left coordinate block of the negated partition `antipodal ω` with
the right coordinate block of `ω`. -/
def antipodalSubtypeFalseEquiv (ω : ι → Bool) :
    {i : ι // antipodal ω i = false} ≃ {j : ι // ω j = true} where
  toFun i := ⟨i.1, by simpa using i.2⟩
  invFun j := ⟨j.1, by simpa using j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».antipodalSubtypeFalseEquiv`. -/
lemma antipodalSubtypeFalseEquiv_def (ω : ι → Bool) (i : {i : ι // antipodal ω i = false}) :
    antipodalSubtypeFalseEquiv ω i = ⟨i.1, by simpa using i.2⟩ := rfl

/-- Underlying coordinate of `Papers.«arxiv-2609.12427».antipodalSubtypeFalseEquiv`. -/
@[grind =]
lemma antipodalSubtypeFalseEquiv_coe (ω : ι → Bool) (i : {i : ι // antipodal ω i = false}) :
    (antipodalSubtypeFalseEquiv ω i).1 = i.1 := rfl

/-- Underlying coordinate of the inverse of `Papers.«arxiv-2609.12427».antipodalSubtypeFalseEquiv`.
-/
@[grind =]
lemma antipodalSubtypeFalseEquiv_symm_coe (ω : ι → Bool) (j : {j : ι // ω j = true}) :
    ((antipodalSubtypeFalseEquiv ω).symm j).1 = j.1 := rfl

/-- Equivalence identifying the right coordinate block of the negated partition `antipodal ω` with
the left coordinate block of `ω`. -/
def antipodalSubtypeTrueEquiv (ω : ι → Bool) :
    {j : ι // antipodal ω j = true} ≃ {i : ι // ω i = false} where
  toFun j := ⟨j.1, by simpa using j.2⟩
  invFun i := ⟨i.1, by simpa using i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».antipodalSubtypeTrueEquiv`. -/
lemma antipodalSubtypeTrueEquiv_def (ω : ι → Bool) (j : {j : ι // antipodal ω j = true}) :
    antipodalSubtypeTrueEquiv ω j = ⟨j.1, by simpa using j.2⟩ := rfl

/-- Underlying coordinate of `Papers.«arxiv-2609.12427».antipodalSubtypeTrueEquiv`. -/
@[grind =]
lemma antipodalSubtypeTrueEquiv_coe (ω : ι → Bool) (j : {j : ι // antipodal ω j = true}) :
    (antipodalSubtypeTrueEquiv ω j).1 = j.1 := rfl

/-- Underlying coordinate of the inverse of `Papers.«arxiv-2609.12427».antipodalSubtypeTrueEquiv`.
-/
@[grind =]
lemma antipodalSubtypeTrueEquiv_symm_coe (ω : ι → Bool) (i : {i : ι // ω i = false}) :
    ((antipodalSubtypeTrueEquiv ω).symm i).1 = i.1 := rfl

/-- Gluing $(y, x)$ along the negated partition `antipodal ω` recovers `partitionGlue ω x y`,
interchanging the roles of $I_\omega$ and $J_\omega$. -/
theorem partitionGlue_antipodal (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool)
    (y : {j : ι // ω j = true} → Bool) :
    partitionGlue (antipodal ω) (y ∘ antipodalSubtypeFalseEquiv ω)
      (x ∘ antipodalSubtypeTrueEquiv ω) = partitionGlue ω x y := by
  ext k
  cases hk : ω k
  · let i : {i : ι // ω i = false} := ⟨k, hk⟩
    have hk' : antipodal ω k = true := by simp [hk]
    let j' : {j : ι // antipodal ω j = true} := ⟨k, hk'⟩
    change partitionGlue (antipodal ω) _ _ j'.1 = partitionGlue ω x y i.1
    rw [partitionGlue_right, partitionGlue_left]
    rfl
  · let j : {j : ι // ω j = true} := ⟨k, hk⟩
    have hk' : antipodal ω k = false := by simp [hk]
    let i' : {i : ι // antipodal ω i = false} := ⟨k, hk'⟩
    change partitionGlue (antipodal ω) _ _ i'.1 = partitionGlue ω x y j.1
    rw [partitionGlue_left, partitionGlue_right]
    rfl

end PartitionGlue

section PartitionFubini

variable {ι : Type*} [Fintype ι]

private lemma card_subtype_false_add_true (ω : ι → Bool) :
    Fintype.card {i : ι // ω i = false} + Fintype.card {j : ι // ω j = true} = Fintype.card ι := by
  let e : {i : ι // ω i = false} ⊕ {j : ι // ω j = true} ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun k ↦ if h : ω k = false then Sum.inl ⟨k, h⟩
        else Sum.inr ⟨k, Bool.eq_true_of_not_eq_false h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨i, hi⟩ | ⟨j, hj⟩
        · simp [hi]
        · have hj' : ¬ω j = false := by rw [hj]; decide
          simp [hj']
      right_inv := fun k ↦ by dsimp; split_ifs <;> rfl }
  rw [← Fintype.card_sum, Fintype.card_congr e]

/-- Fubini identity splitting real uniform expectation on $\iota \to \mathrm{Bool}$ into iterated
subcube expectations over $I_\omega$ and $J_\omega$. -/
theorem cubeExpect_partitionGlue_left (ω : ι → Bool) (g : (ι → Bool) → ℝ) :
    cubeExpect g =
      cubeExpect (fun x : {i : ι // ω i = false} → Bool ↦
        cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦ g (partitionGlue ω x y))) := by
  simp_rw [cubeExpect_def]
  rw [← (partitionSplitEquiv ω).sum_comp g, Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ _) _, ← pow_add,
    card_subtype_false_add_true ω]
  rfl

/-- Fubini identity splitting real uniform expectation on $\iota \to \mathrm{Bool}$ into iterated
subcube expectations over $J_\omega$ and $I_\omega$. -/
theorem cubeExpect_partitionGlue_right (ω : ι → Bool) (g : (ι → Bool) → ℝ) :
    cubeExpect g =
      cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
        cubeExpect (fun x : {i : ι // ω i = false} → Bool ↦ g (partitionGlue ω x y))) := by
  simp_rw [cubeExpect_def]
  rw [← (partitionSplitEquiv ω).sum_comp g, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_div, div_div, ← pow_add, card_subtype_false_add_true ω]
  rfl

/-- Fubini identity splitting complex uniform expectation on $\iota \to \mathrm{Bool}$ into
iterated subcube expectations over $I_\omega$ and $J_\omega$. -/
theorem cubeExpectC_partitionGlue_left (ω : ι → Bool) (g : (ι → Bool) → ℂ) :
    cubeExpectC g =
      cubeExpectC (fun x : {i : ι // ω i = false} → Bool ↦
        cubeExpectC (fun y : {j : ι // ω j = true} → Bool ↦ g (partitionGlue ω x y))) := by
  simp_rw [cubeExpectC_def]
  rw [← (partitionSplitEquiv ω).sum_comp g, Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, mul_comm ((2 : ℂ) ^ _) _, ← pow_add,
    card_subtype_false_add_true ω]
  rfl

/-- Fubini identity splitting complex uniform expectation on $\iota \to \mathrm{Bool}$ into
iterated subcube expectations over $J_\omega$ and $I_\omega$. -/
theorem cubeExpectC_partitionGlue_right (ω : ι → Bool) (g : (ι → Bool) → ℂ) :
    cubeExpectC g =
      cubeExpectC (fun y : {j : ι // ω j = true} → Bool ↦
        cubeExpectC (fun x : {i : ι // ω i = false} → Bool ↦ g (partitionGlue ω x y))) := by
  simp_rw [cubeExpectC_def]
  rw [← (partitionSplitEquiv ω).sum_comp g, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_div, div_div, ← pow_add, card_subtype_false_add_true ω]
  rfl

end PartitionFubini

/-! ### Subset Decomposition Across $(I_\omega, J_\omega)$ and Walsh Character Multiplicativity -/

section PartitionUnion

variable {ι : Type*}

/-- Disjoint union $A \sqcup B \subseteq \iota$ of a subset $A \subseteq I_\omega$ and a subset
$B \subseteq J_\omega$, constructed via `Finset.disjUnion` without `[DecidableEq ι]`. -/
def partitionUnion (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) : Finset ι :=
  Finset.disjUnion (A.map ⟨Subtype.val, Subtype.val_injective⟩)
    (B.map ⟨Subtype.val, Subtype.val_injective⟩) <|
    Finset.disjoint_left.mpr fun _ hkA hkB ↦ by
      rcases Finset.mem_map.mp hkA with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hkB with ⟨j, _, hj⟩
      have hji : j.1 = i.1 := hj
      have hi := i.2
      rw [← hji] at hi
      exact Bool.false_ne_true (hi.symm.trans j.2)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».partitionUnion`. -/
lemma partitionUnion_def (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) :
    partitionUnion ω A B =
      Finset.disjUnion (A.map ⟨Subtype.val, Subtype.val_injective⟩)
        (B.map ⟨Subtype.val, Subtype.val_injective⟩)
        (Finset.disjoint_left.mpr fun _ hkA hkB ↦ by
          rcases Finset.mem_map.mp hkA with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hkB with ⟨j, _, hj⟩
          have hji : j.1 = i.1 := hj
          have hi := i.2
          rw [← hji] at hi
          exact Bool.false_ne_true (hi.symm.trans j.2)) := rfl

lemma mem_partitionUnion (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) (k : ι) :
    k ∈ partitionUnion ω A B ↔
      (∃ h : ω k = false, ⟨k, h⟩ ∈ A) ∨ (∃ h : ω k = true, ⟨k, h⟩ ∈ B) := by
  rw [partitionUnion_def, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨⟨i, hi⟩, hiA, rfl⟩ | ⟨⟨j, hj⟩, hjB, rfl⟩)
    · exact Or.inl ⟨hi, hiA⟩
    · exact Or.inr ⟨hj, hjB⟩
  · rintro (⟨hk, hkA⟩ | ⟨hk, hkB⟩)
    · exact Or.inl ⟨⟨k, hk⟩, hkA, rfl⟩
    · exact Or.inr ⟨⟨k, hk⟩, hkB, rfl⟩

@[simp, grind =]
lemma coe_mem_partitionUnion_left (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) (i : {i : ι // ω i = false}) :
    i.1 ∈ partitionUnion ω A B ↔ i ∈ A := by
  rw [mem_partitionUnion]
  simp [i.2]

@[simp, grind =]
lemma coe_mem_partitionUnion_right (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) (j : {j : ι // ω j = true}) :
    j.1 ∈ partitionUnion ω A B ↔ j ∈ B := by
  rw [mem_partitionUnion]
  simp [j.2]

@[simp, grind =]
lemma card_partitionUnion (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) :
    (partitionUnion ω A B).card = A.card + B.card := by
  rw [partitionUnion_def, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

@[simp, grind =]
lemma subtype_left_partitionUnion (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) :
    (partitionUnion ω A B).subtype (fun i ↦ ω i = false) = A := by
  ext i
  simp [Finset.mem_subtype]

@[simp, grind =]
lemma subtype_right_partitionUnion (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) :
    (partitionUnion ω A B).subtype (fun j ↦ ω j = true) = B := by
  ext j
  simp [Finset.mem_subtype]

@[simp]
lemma partitionUnion_subtype (ω : ι → Bool) (S : Finset ι) :
    partitionUnion ω (S.subtype (fun i ↦ ω i = false)) (S.subtype (fun j ↦ ω j = true)) = S := by
  ext k
  rw [mem_partitionUnion]
  by_cases hk : ω k = false
  · simp [hk, Finset.mem_subtype]
  · have ht : ω k = true := Bool.eq_true_of_not_eq_false hk
    simp [ht, Finset.mem_subtype]

/-- Cardinality of the left subtype projection $S \cap I_\omega$ equals the filter cardinality
$|\{i \in S \mid \omega_i = \mathrm{false}\}|$. -/
lemma card_subtype_left_eq_filter (ω : ι → Bool) (S : Finset ι) :
    (S.subtype (fun i ↦ ω i = false)).card = (S.filter (fun i ↦ ω i = false)).card :=
  Finset.card_subtype (fun i ↦ ω i = false) S

/-- Cardinality of the right subtype projection $S \cap J_\omega$ equals the filter cardinality
$|\{j \in S \mid \omega_j = \mathrm{true}\}|$. -/
lemma card_subtype_right_eq_filter (ω : ι → Bool) (S : Finset ι) :
    (S.subtype (fun j ↦ ω j = true)).card = (S.filter (fun j ↦ ω j = true)).card :=
  Finset.card_subtype (fun j ↦ ω j = true) S

/-- Every finite subset $S \subseteq \iota$ splits size-additively into its intersections with
$I_\omega$ and $J_\omega$. -/
lemma card_subtype_left_add_right (ω : ι → Bool) (S : Finset ι) :
    (S.subtype (fun i ↦ ω i = false)).card + (S.subtype (fun j ↦ ω j = true)).card = S.card := by
  conv_rhs => rw [← partitionUnion_subtype ω S, card_partitionUnion]

/-- Compatibility of `Papers.«arxiv-2609.12427».partitionUnion` with the antipodal swap `antipodal
ω`. -/
lemma partitionUnion_antipodal (ω : ι → Bool) (A : Finset {i : ι // ω i = false})
    (B : Finset {j : ι // ω j = true}) :
    partitionUnion (antipodal ω) (B.map (antipodalSubtypeFalseEquiv ω).symm.toEmbedding)
      (A.map (antipodalSubtypeTrueEquiv ω).symm.toEmbedding) = partitionUnion ω A B := by
  ext k
  by_cases hk : ω k = false
  · let i : {i : ι // ω i = false} := ⟨k, hk⟩
    let j' : {j : ι // antipodal ω j = true} := ⟨k, by simp [hk]⟩
    change j'.1 ∈ partitionUnion _ _ _ ↔ i.1 ∈ partitionUnion ω A B
    rw [coe_mem_partitionUnion_right, coe_mem_partitionUnion_left, Finset.mem_map_equiv]
    rfl
  · have ht : ω k = true := Bool.eq_true_of_not_eq_false hk
    let j : {j : ι // ω j = true} := ⟨k, ht⟩
    let i' : {i : ι // antipodal ω i = false} := ⟨k, by simp [ht]⟩
    change i'.1 ∈ partitionUnion _ _ _ ↔ j.1 ∈ partitionUnion ω A B
    rw [coe_mem_partitionUnion_left, coe_mem_partitionUnion_right, Finset.mem_map_equiv]
    rfl

/-- Multiplicativity of Walsh characters across a coordinate bipartition:
$\chi_{A \sqcup B}(x, y) = \chi_A(x)\,\chi_B(y)$. -/
theorem walshChar_partitionUnion_partitionGlue (ω : ι → Bool)
    (A : Finset {i : ι // ω i = false}) (B : Finset {j : ι // ω j = true})
    (x : {i : ι // ω i = false} → Bool) (y : {j : ι // ω j = true} → Bool) :
    walshChar (partitionUnion ω A B) (partitionGlue ω x y) = walshChar A x * walshChar B y := by
  rw [walshChar_def, partitionUnion_def, Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map,
    walshChar_def, walshChar_def]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp
  · exact Finset.prod_congr rfl fun j _ ↦ by simp

end PartitionUnion

section PartitionBlockSums

variable {ι : Type*} [Fintype ι]

/-- Bijection between subsets $S \subseteq \iota$ of size $d + e$ having $|S \cap I_\omega| = d$
and pairs $(A, B) \in \binom{I_\omega}{d} \times \binom{J_\omega}{e}$ via $S = A \sqcup B$. -/
theorem sum_powersetCard_filter_left_card {M : Type*} [AddCommMonoid M] (ω : ι → Bool) (d e : ℕ)
    (g : Finset ι → M) :
    ∑ S ∈ (Finset.powersetCard (d + e) (Finset.univ : Finset ι)).filter
      (fun S ↦ (S.filter (fun i ↦ ω i = false)).card = d), g S =
      ∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          g (partitionUnion ω A B) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun S _ ↦ (S.subtype (fun i ↦ ω i = false), S.subtype (fun j ↦ ω j = true)))
    (fun p _ ↦ partitionUnion ω p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hScard, hSd⟩
    have hcard : S.card = d + e := (Finset.mem_powersetCard.mp hScard).2
    have hleft : (S.subtype (fun i ↦ ω i = false)).card = d :=
      (card_subtype_left_eq_filter ω S).trans hSd
    have hright : (S.subtype (fun j ↦ ω j = true)).card = e := by
      have hadd := card_subtype_left_add_right ω S
      omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hleft⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hright⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    have hAc : p.1.card = d := (Finset.mem_powersetCard.mp hA).2
    have hBc : p.2.card = e := (Finset.mem_powersetCard.mp hB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [card_partitionUnion, hAc, hBc]
    · rw [← card_subtype_left_eq_filter, subtype_left_partitionUnion, hAc]
  · intro S _
    exact partitionUnion_subtype ω S
  · intro p _
    exact Prod.ext (subtype_left_partitionUnion ω p.1 p.2) (subtype_right_partitionUnion ω p.1 p.2)
  · intro S _
    rw [partitionUnion_subtype]

end PartitionBlockSums

/-! ### Row and Column Walsh Polynomials -/

section RowAndColPoly

variable {ι : Type*} [Fintype ι]

/-- Row Walsh polynomial $R_A(y) := \widehat{f(\,\cdot\,, y)}(A)$ on the right subcube
$J_\omega \to \mathrm{Bool}$ indexed by $A \subseteq I_\omega$. -/
def rowPoly (ω : ι → Bool) (f : (ι → Bool) → ℂ) (A : Finset {i : ι // ω i = false})
    (y : {j : ι // ω j = true} → Bool) : ℂ :=
  fourierCoeffC (fun x ↦ f (partitionGlue ω x y)) A

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».rowPoly`. -/
lemma rowPoly_def (ω : ι → Bool) (f : (ι → Bool) → ℂ) (A : Finset {i : ι // ω i = false})
    (y : {j : ι // ω j = true} → Bool) :
    rowPoly ω f A y = fourierCoeffC (fun x ↦ f (partitionGlue ω x y)) A := rfl

/-- Column Walsh polynomial $L_B(x) := \widehat{f(x, \,\cdot\,)}(B)$ on the left subcube
$I_\omega \to \mathrm{Bool}$ indexed by $B \subseteq J_\omega$. -/
def colPoly (ω : ι → Bool) (f : (ι → Bool) → ℂ) (B : Finset {j : ι // ω j = true})
    (x : {i : ι // ω i = false} → Bool) : ℂ :=
  fourierCoeffC (fun y ↦ f (partitionGlue ω x y)) B

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».colPoly`. -/
lemma colPoly_def (ω : ι → Bool) (f : (ι → Bool) → ℂ) (B : Finset {j : ι // ω j = true})
    (x : {i : ι // ω i = false} → Bool) :
    colPoly ω f B x = fourierCoeffC (fun y ↦ f (partitionGlue ω x y)) B := rfl

/-- The $B$-th Walsh–Fourier coefficient of the row polynomial $R_A$ equals
$\widehat{f}(A \sqcup B)$. -/
@[simp, grind =]
theorem fourierCoeffC_rowPoly (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (A : Finset {i : ι // ω i = false}) (B : Finset {j : ι // ω j = true}) :
    fourierCoeffC (rowPoly ω f A) B = fourierCoeffC f (partitionUnion ω A B) := by
  rw [fourierCoeffC_def, fourierCoeffC_def,
    cubeExpectC_partitionGlue_right ω
      (fun z ↦ f z * (walshChar (partitionUnion ω A B) z : ℂ))]
  congr 1
  ext y
  rw [rowPoly_def, fourierCoeffC_def, mul_comm (cubeExpectC _) _, ← cubeExpectC_smul]
  congr 1
  ext x
  rw [walshChar_partitionUnion_partitionGlue, Complex.ofReal_mul]
  ring

/-- The $A$-th Walsh–Fourier coefficient of the column polynomial $L_B$ equals
$\widehat{f}(A \sqcup B)$. -/
@[simp, grind =]
theorem fourierCoeffC_colPoly (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (B : Finset {j : ι // ω j = true}) (A : Finset {i : ι // ω i = false}) :
    fourierCoeffC (colPoly ω f B) A = fourierCoeffC f (partitionUnion ω A B) := by
  rw [fourierCoeffC_def, fourierCoeffC_def,
    cubeExpectC_partitionGlue_left ω
      (fun z ↦ f z * (walshChar (partitionUnion ω A B) z : ℂ))]
  congr 1
  ext x
  rw [colPoly_def, fourierCoeffC_def, mul_comm (cubeExpectC _) _, ← cubeExpectC_smul]
  congr 1
  ext y
  rw [walshChar_partitionUnion_partitionGlue, Complex.ofReal_mul]
  ring

/-- Walsh–Fourier expansion
$R_A(y) = \sum_{B \subseteq J_\omega} \widehat{f}(A \sqcup B)\,\chi_B(y)$ of the row polynomial. -/
theorem rowPoly_eq_sum (ω : ι → Bool) (f : (ι → Bool) → ℂ) (A : Finset {i : ι // ω i = false})
    (y : {j : ι // ω j = true} → Bool) :
    rowPoly ω f A y =
      ∑ B : Finset {j : ι // ω j = true},
        fourierCoeffC f (partitionUnion ω A B) * (walshChar B y : ℂ) := by
  rw [fourier_inversion_C (rowPoly ω f A) y]
  simp_rw [fourierCoeffC_rowPoly]

/-- Walsh–Fourier expansion
$L_B(x) = \sum_{A \subseteq I_\omega} \widehat{f}(A \sqcup B)\,\chi_A(x)$ of the column polynomial.
-/
theorem colPoly_eq_sum (ω : ι → Bool) (f : (ι → Bool) → ℂ) (B : Finset {j : ι // ω j = true})
    (x : {i : ι // ω i = false} → Bool) :
    colPoly ω f B x =
      ∑ A : Finset {i : ι // ω i = false},
        fourierCoeffC f (partitionUnion ω A B) * (walshChar A x : ℂ) := by
  rw [fourier_inversion_C (colPoly ω f B) x]
  simp_rw [fourierCoeffC_colPoly]

/-- Two-variable Walsh–Fourier expansion across $(I_\omega, J_\omega)$:
$f(x, y) = \sum_{A \subseteq I_\omega} \sum_{B \subseteq J_\omega}
\widehat{f}(A \sqcup B)\,\chi_A(x)\,\chi_B(y)$. -/
theorem partitionGlue_eq_sum_fourierCoeffC (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (x : {i : ι // ω i = false} → Bool) (y : {j : ι // ω j = true} → Bool) :
    f (partitionGlue ω x y) =
      ∑ A : Finset {i : ι // ω i = false},
        ∑ B : Finset {j : ι // ω j = true},
          fourierCoeffC f (partitionUnion ω A B) * (walshChar A x : ℂ) * (walshChar B y : ℂ) := by
  rw [fourier_inversion_C (fun x' ↦ f (partitionGlue ω x' y)) x]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← rowPoly_def, rowPoly_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun B _ ↦ by ring

/-- Column polynomials of $f$ with respect to $\omega$ coincide with row polynomials of $f$ with
respect to the negated partition `antipodal ω`. -/
theorem colPoly_eq_rowPoly_antipodal (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (B : Finset {j : ι // ω j = true}) (x : {i : ι // ω i = false} → Bool) :
    colPoly ω f B x =
      rowPoly (antipodal ω) f (B.map (antipodalSubtypeFalseEquiv ω).symm.toEmbedding)
        (x ∘ antipodalSubtypeTrueEquiv ω) := by
  rw [colPoly_def, rowPoly_def]
  have hreidx := fourierCoeffC_comp_equiv (antipodalSubtypeFalseEquiv ω).symm
    (fun y ↦ f (partitionGlue ω x y)) (B.map (antipodalSubtypeFalseEquiv ω).symm.toEmbedding)
  have hmap :
      (B.map (antipodalSubtypeFalseEquiv ω).symm.toEmbedding).map
        (antipodalSubtypeFalseEquiv ω).symm.symm.toEmbedding = B := by
    ext j
    simp
  rw [hmap] at hreidx
  rw [← hreidx]
  congr 1
  ext u
  have hu : u = (u ∘ (antipodalSubtypeFalseEquiv ω).symm) ∘ antipodalSubtypeFalseEquiv ω := rfl
  conv_rhs => rw [hu]
  rw [partitionGlue_antipodal ω x (u ∘ (antipodalSubtypeFalseEquiv ω).symm)]

end RowAndColPoly

/-! ### Coordinate Freezing Back to the Ambient Hypercube -/

section FreezeDefs

variable {ι : Type*}

/-- Freeze the right coordinates $J_\omega$ of $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ to
$y : J_\omega \to \mathrm{Bool}$, extending the slice $x \mapsto f(x, y)$ to the full cube
$\iota \to \mathrm{Bool}$ independently of $J_\omega$. -/
def freezeRight (ω : ι → Bool) (f : (ι → Bool) → ℂ) (y : {j : ι // ω j = true} → Bool)
    (z : ι → Bool) : ℂ :=
  f (partitionGlue ω (fun i ↦ z i.1) y)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».freezeRight`. -/
lemma freezeRight_def (ω : ι → Bool) (f : (ι → Bool) → ℂ) (y : {j : ι // ω j = true} → Bool) :
    freezeRight ω f y = fun z ↦ f (partitionGlue ω (fun i ↦ z i.1) y) := rfl

@[simp, grind =]
lemma freezeRight_apply (ω : ι → Bool) (f : (ι → Bool) → ℂ) (y : {j : ι // ω j = true} → Bool)
    (z : ι → Bool) :
    freezeRight ω f y z = f (partitionGlue ω (fun i ↦ z i.1) y) := rfl

/-- Freeze the left coordinates $I_\omega$ of $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ to
$x : I_\omega \to \mathrm{Bool}$, extending the slice $y \mapsto f(x, y)$ to the full cube
$\iota \to \mathrm{Bool}$ independently of $I_\omega$. -/
def freezeLeft (ω : ι → Bool) (f : (ι → Bool) → ℂ) (x : {i : ι // ω i = false} → Bool)
    (z : ι → Bool) : ℂ :=
  f (partitionGlue ω x (fun j ↦ z j.1))

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».freezeLeft`. -/
lemma freezeLeft_def (ω : ι → Bool) (f : (ι → Bool) → ℂ) (x : {i : ι // ω i = false} → Bool) :
    freezeLeft ω f x = fun z ↦ f (partitionGlue ω x (fun j ↦ z j.1)) := rfl

@[simp, grind =]
lemma freezeLeft_apply (ω : ι → Bool) (f : (ι → Bool) → ℂ) (x : {i : ι // ω i = false} → Bool)
    (z : ι → Bool) :
    freezeLeft ω f x z = f (partitionGlue ω x (fun j ↦ z j.1)) := rfl

end FreezeDefs

section FreezeProperties

variable {ι : Type*} [Fintype ι]

/-- Supremum-norm contractivity of restricting to the left subcube $I_\omega \to \mathrm{Bool}$
with $y : J_\omega \to \mathrm{Bool}$ fixed. -/
theorem norm_slice_left_le (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (y : {j : ι // ω j = true} → Bool) :
    ‖fun x : {i : ι // ω i = false} → Bool ↦ f (partitionGlue ω x y)‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x ↦ norm_le_pi_norm f (partitionGlue ω x y)

/-- Supremum-norm contractivity of restricting to the right subcube $J_\omega \to \mathrm{Bool}$
with $x : I_\omega \to \mathrm{Bool}$ fixed. -/
theorem norm_slice_right_le (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (x : {i : ι // ω i = false} → Bool) :
    ‖fun y : {j : ι // ω j = true} → Bool ↦ f (partitionGlue ω x y)‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun y ↦ norm_le_pi_norm f (partitionGlue ω x y)

/-- Freezing the right coordinates $J_\omega$ does not increase the supremum norm on
$\iota \to \mathrm{Bool}$. -/
theorem norm_freezeRight_le (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (y : {j : ι // ω j = true} → Bool) :
    ‖freezeRight ω f y‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun z ↦
    norm_le_pi_norm f (partitionGlue ω (fun i ↦ z i.1) y)

/-- Freezing the left coordinates $I_\omega$ does not increase the supremum norm on
$\iota \to \mathrm{Bool}$. -/
theorem norm_freezeLeft_le (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (x : {i : ι // ω i = false} → Bool) :
    ‖freezeLeft ω f x‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun z ↦
    norm_le_pi_norm f (partitionGlue ω x (fun j ↦ z j.1))

/-- Walsh–Fourier coefficients of `Papers.«arxiv-2609.12427».freezeRight`: supported on subsets
$S \subseteq I_\omega$, where they agree with the subcube Fourier coefficients of
$x \mapsto f(x, y)$. -/
theorem fourierCoeffC_freezeRight (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (y : {j : ι // ω j = true} → Bool) (S : Finset ι) :
    fourierCoeffC (freezeRight ω f y) S =
      if ∀ k ∈ S, ω k = false then
        fourierCoeffC (fun x ↦ f (partitionGlue ω x y)) (S.subtype (fun i ↦ ω i = false))
      else 0 := by
  let A : Finset {i : ι // ω i = false} := S.subtype (fun i ↦ ω i = false)
  let B : Finset {j : ι // ω j = true} := S.subtype (fun j ↦ ω j = true)
  rw [fourierCoeffC_def, cubeExpectC_partitionGlue_left ω]
  have hinner : ∀ x : {i : ι // ω i = false} → Bool,
      cubeExpectC (fun y' : {j : ι // ω j = true} → Bool ↦
        freezeRight ω f y (partitionGlue ω x y') * (walshChar S (partitionGlue ω x y') : ℂ)) =
        (f (partitionGlue ω x y) * (walshChar A x : ℂ)) *
          (if B.Nonempty then 0 else 1) := fun x ↦ by
    have hpt : (fun y' : {j : ι // ω j = true} → Bool ↦
        freezeRight ω f y (partitionGlue ω x y') * (walshChar S (partitionGlue ω x y') : ℂ)) =
        fun y' ↦ (f (partitionGlue ω x y) * (walshChar A x : ℂ)) * (walshChar B y' : ℂ) := by
      ext y'
      have hx : (fun i : {i : ι // ω i = false} ↦ partitionGlue ω x y' i.1) = x :=
        funext fun i ↦ partitionGlue_left ω x y' i
      rw [freezeRight_apply, hx, ← partitionUnion_subtype ω S,
        walshChar_partitionUnion_partitionGlue, Complex.ofReal_mul, mul_assoc]
    rw [hpt, cubeExpectC_smul, cubeExpectC_ofReal, cubeExpect_walshChar]
    split_ifs <;> simp
  simp_rw [hinner]
  by_cases hS : ∀ k ∈ S, ω k = false
  · rw [ite_eq_left hS]
    have hB : ¬B.Nonempty := by
      rintro ⟨⟨k, hk_true⟩, hkB⟩
      have hkS : k ∈ S := Finset.mem_subtype.mp hkB
      exact Bool.false_ne_true ((hS k hkS).symm.trans hk_true)
    simp [hB, fourierCoeffC_def, A]
  · rw [ite_eq_right hS]
    push Not at hS
    rcases hS with ⟨k, hkS, hk_ne⟩
    have hB : B.Nonempty :=
      ⟨⟨k, Bool.eq_true_of_not_eq_false hk_ne⟩, Finset.mem_subtype.mpr hkS⟩
    simp [hB]

/-- Walsh–Fourier coefficients of `Papers.«arxiv-2609.12427».freezeLeft`: supported on subsets
$S \subseteq J_\omega$, where they agree with the subcube Fourier coefficients of
$y \mapsto f(x, y)$. -/
theorem fourierCoeffC_freezeLeft (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (x : {i : ι // ω i = false} → Bool) (S : Finset ι) :
    fourierCoeffC (freezeLeft ω f x) S =
      if ∀ k ∈ S, ω k = true then
        fourierCoeffC (fun y ↦ f (partitionGlue ω x y)) (S.subtype (fun j ↦ ω j = true))
      else 0 := by
  let A : Finset {i : ι // ω i = false} := S.subtype (fun i ↦ ω i = false)
  let B : Finset {j : ι // ω j = true} := S.subtype (fun j ↦ ω j = true)
  rw [fourierCoeffC_def, cubeExpectC_partitionGlue_right ω]
  have hinner : ∀ y : {j : ι // ω j = true} → Bool,
      cubeExpectC (fun x' : {i : ι // ω i = false} → Bool ↦
        freezeLeft ω f x (partitionGlue ω x' y) * (walshChar S (partitionGlue ω x' y) : ℂ)) =
        (f (partitionGlue ω x y) * (walshChar B y : ℂ)) *
          (if A.Nonempty then 0 else 1) := fun y ↦ by
    have hpt : (fun x' : {i : ι // ω i = false} → Bool ↦
        freezeLeft ω f x (partitionGlue ω x' y) * (walshChar S (partitionGlue ω x' y) : ℂ)) =
        fun x' ↦ (f (partitionGlue ω x y) * (walshChar B y : ℂ)) * (walshChar A x' : ℂ) := by
      ext x'
      have hy : (fun j : {j : ι // ω j = true} ↦ partitionGlue ω x' y j.1) = y :=
        funext fun j ↦ partitionGlue_right ω x' y j
      rw [freezeLeft_apply, hy, ← partitionUnion_subtype ω S,
        walshChar_partitionUnion_partitionGlue, Complex.ofReal_mul]
      ring
    rw [hpt, cubeExpectC_smul, cubeExpectC_ofReal, cubeExpect_walshChar]
    split_ifs <;> simp
  simp_rw [hinner]
  by_cases hS : ∀ k ∈ S, ω k = true
  · rw [ite_eq_left hS]
    have hA : ¬A.Nonempty := by
      rintro ⟨⟨k, hk_false⟩, hkA⟩
      have hkS : k ∈ S := Finset.mem_subtype.mp hkA
      exact Bool.false_ne_true (hk_false.symm.trans (hS k hkS))
    simp [hA, fourierCoeffC_def, B]
  · rw [ite_eq_right hS]
    push Not at hS
    rcases hS with ⟨k, hkS, hk_ne⟩
    have hA : A.Nonempty :=
      ⟨⟨k, Bool.eq_false_iff.mpr hk_ne⟩, Finset.mem_subtype.mpr hkS⟩
    simp [hA]

/-- Restricting a function of Fourier degree at most $m$ to the left subcube
$I_\omega \to \mathrm{Bool}$ preserves Fourier degree at most $m$. -/
theorem hasFourierDegreeLEC_slice_left {m : ℕ} {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f)
    (ω : ι → Bool) (y : {j : ι // ω j = true} → Bool) :
    HasFourierDegreeLEC m (fun x ↦ f (partitionGlue ω x y)) := by
  rw [hasFourierDegreeLEC_iff]
  intro A hA
  rw [← rowPoly_def, rowPoly_eq_sum]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  have hcard : m < (partitionUnion ω A B).card := by
    rw [card_partitionUnion]
    omega
  rw [hasFourierDegreeLEC_iff.mp hf _ hcard, zero_mul]

/-- Restricting a function of Fourier degree at most $m$ to the right subcube
$J_\omega \to \mathrm{Bool}$ preserves Fourier degree at most $m$. -/
theorem hasFourierDegreeLEC_slice_right {m : ℕ} {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f)
    (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool) :
    HasFourierDegreeLEC m (fun y ↦ f (partitionGlue ω x y)) := by
  rw [hasFourierDegreeLEC_iff]
  intro B hB
  rw [← colPoly_def, colPoly_eq_sum]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  have hcard : m < (partitionUnion ω A B).card := by
    rw [card_partitionUnion]
    omega
  rw [hasFourierDegreeLEC_iff.mp hf _ hcard, zero_mul]

/-- Freezing the right coordinates $J_\omega$ back to $\iota \to \mathrm{Bool}$ preserves Fourier
degree at most $m$. -/
theorem hasFourierDegreeLEC_freezeRight {m : ℕ} {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f)
    (ω : ι → Bool) (y : {j : ι // ω j = true} → Bool) :
    HasFourierDegreeLEC m (freezeRight ω f y) := by
  rw [hasFourierDegreeLEC_iff]
  intro S hS
  rw [fourierCoeffC_freezeRight]
  split_ifs with hsub
  · have hBempty : S.subtype (fun j ↦ ω j = true) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        Bool.false_ne_true ((hsub j.1 (Finset.mem_subtype.mp hj)).symm.trans j.2)
    have hcard : (S.subtype (fun i ↦ ω i = false)).card = S.card := by
      have hadd := card_subtype_left_add_right ω S
      rw [hBempty, Finset.card_empty, add_zero] at hadd
      exact hadd
    exact hasFourierDegreeLEC_iff.mp (hasFourierDegreeLEC_slice_left hf ω y) _ (hcard.symm ▸ hS)
  · rfl

/-- Freezing the left coordinates $I_\omega$ back to $\iota \to \mathrm{Bool}$ preserves Fourier
degree at most $m$. -/
theorem hasFourierDegreeLEC_freezeLeft {m : ℕ} {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f)
    (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool) :
    HasFourierDegreeLEC m (freezeLeft ω f x) := by
  rw [hasFourierDegreeLEC_iff]
  intro S hS
  rw [fourierCoeffC_freezeLeft]
  split_ifs with hsub
  · have hAempty : S.subtype (fun i ↦ ω i = false) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        Bool.false_ne_true (i.2.symm.trans (hsub i.1 (Finset.mem_subtype.mp hi)))
    have hcard : (S.subtype (fun j ↦ ω j = true)).card = S.card := by
      have hadd := card_subtype_left_add_right ω S
      rw [hAempty, Finset.card_empty, zero_add] at hadd
      exact hadd
    exact hasFourierDegreeLEC_iff.mp (hasFourierDegreeLEC_slice_right hf ω x) _ (hcard.symm ▸ hS)
  · rfl

/-- For any $p > 0$ and degree level $d$, the ambient degree-$d$ Fourier $\ell_p^p$ sum of
`Papers.«arxiv-2609.12427».freezeRight` coincides with the subcube degree-$d$ Fourier $\ell_p^p$ sum
of $x \mapsto f(x, y)$. -/
theorem sum_powersetCard_norm_fourierCoeffC_freezeRight (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (y : {j : ι // ω j = true} → Bool) (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι),
      ‖fourierCoeffC (freezeRight ω f y) S‖ ^ p =
      ∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        ‖fourierCoeffC (fun x ↦ f (partitionGlue ω x y)) A‖ ^ p := by
  have hfilt :
      ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι),
        ‖fourierCoeffC (freezeRight ω f y) S‖ ^ p =
      ∑ S ∈ (Finset.powersetCard d (Finset.univ : Finset ι)).filter (fun S ↦ ∀ k ∈ S, ω k = false),
        ‖fourierCoeffC (fun x ↦ f (partitionGlue ω x y))
          (S.subtype (fun i ↦ ω i = false))‖ ^ p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [fourierCoeffC_freezeRight]
    split_ifs <;> simp [Real.zero_rpow hp.ne']
  rw [hfilt]
  refine Finset.sum_bij' (fun S _ ↦ S.subtype (fun i ↦ ω i = false))
    (fun A _ ↦ partitionUnion ω A ∅) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSc, hsub⟩
    have hBempty : S.subtype (fun j ↦ ω j = true) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        Bool.false_ne_true ((hsub j.1 (Finset.mem_subtype.mp hj)).symm.trans j.2)
    have hcard : (S.subtype (fun i ↦ ω i = false)).card = d := by
      have hadd := card_subtype_left_add_right ω S
      rw [hBempty, Finset.card_empty, add_zero, (Finset.mem_powersetCard.mp hSc).2] at hadd
      exact hadd
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  · intro A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [card_partitionUnion, Finset.card_empty, add_zero, (Finset.mem_powersetCard.mp hA).2]
    · intro k hk
      rcases (mem_partitionUnion ω A ∅ k).mp hk with ⟨hkf, _⟩ | ⟨_, hkempty⟩
      · exact hkf
      · exact absurd hkempty (Finset.notMem_empty _)
  · intro S hS
    have hsub := (Finset.mem_filter.mp hS).2
    have hBempty : S.subtype (fun j ↦ ω j = true) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        Bool.false_ne_true ((hsub j.1 (Finset.mem_subtype.mp hj)).symm.trans j.2)
    conv_rhs => rw [← partitionUnion_subtype ω S, hBempty]
  · intro A _
    exact subtype_left_partitionUnion ω A ∅

/-- For any $p > 0$ and degree level $d$, the ambient degree-$d$ Fourier $\ell_p^p$ sum of
`Papers.«arxiv-2609.12427».freezeLeft` coincides with the subcube degree-$d$ Fourier $\ell_p^p$ sum
of $y \mapsto f(x, y)$. -/
theorem sum_powersetCard_norm_fourierCoeffC_freezeLeft (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (x : {i : ι // ω i = false} → Bool) (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι),
      ‖fourierCoeffC (freezeLeft ω f x) S‖ ^ p =
      ∑ B ∈ Finset.powersetCard d (Finset.univ : Finset {j : ι // ω j = true}),
        ‖fourierCoeffC (fun y ↦ f (partitionGlue ω x y)) B‖ ^ p := by
  have hfilt :
      ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι),
        ‖fourierCoeffC (freezeLeft ω f x) S‖ ^ p =
      ∑ S ∈ (Finset.powersetCard d (Finset.univ : Finset ι)).filter (fun S ↦ ∀ k ∈ S, ω k = true),
        ‖fourierCoeffC (fun y ↦ f (partitionGlue ω x y)) (S.subtype (fun j ↦ ω j = true))‖ ^ p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [fourierCoeffC_freezeLeft]
    split_ifs <;> simp [Real.zero_rpow hp.ne']
  rw [hfilt]
  refine Finset.sum_bij' (fun S _ ↦ S.subtype (fun j ↦ ω j = true))
    (fun B _ ↦ partitionUnion ω ∅ B) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSc, hsub⟩
    have hAempty : S.subtype (fun i ↦ ω i = false) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        Bool.false_ne_true (i.2.symm.trans (hsub i.1 (Finset.mem_subtype.mp hi)))
    have hcard : (S.subtype (fun j ↦ ω j = true)).card = d := by
      have hadd := card_subtype_left_add_right ω S
      rw [hAempty, Finset.card_empty, zero_add, (Finset.mem_powersetCard.mp hSc).2] at hadd
      exact hadd
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  · intro B hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [card_partitionUnion, Finset.card_empty, zero_add, (Finset.mem_powersetCard.mp hB).2]
    · intro k hk
      rcases (mem_partitionUnion ω ∅ B k).mp hk with ⟨_, hkempty⟩ | ⟨hkt, _⟩
      · exact absurd hkempty (Finset.notMem_empty _)
      · exact hkt
  · intro S hS
    have hsub := (Finset.mem_filter.mp hS).2
    have hAempty : S.subtype (fun i ↦ ω i = false) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        Bool.false_ne_true (i.2.symm.trans (hsub i.1 (Finset.mem_subtype.mp hi)))
    conv_rhs => rw [← partitionUnion_subtype ω S, hAempty]
  · intro B _
    exact subtype_right_partitionUnion ω ∅ B

end FreezeProperties

end Papers.arxiv_2609_12427
end
