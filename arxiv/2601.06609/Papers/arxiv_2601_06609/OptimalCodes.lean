module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Symplectic
   Hulls over a Non-Unital Ring", arXiv:2601.06609 (v1), https://arxiv.org/abs/2601.06609.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06609.HullVariation

/-!
# Classification of Optimal Free `E`-Linear Codes for Lengths up to 4

This module formalizes the classification of inequivalent free `E`-linear `l_i`-optimal codes
for lengths `2n ≤ 4` (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex`, `arXiv:2601.06609v1`,
Section 5, lines 1085–1170):

* `7` inequivalent `l_0`-optimal free codes (`[2, 2]`: 1; `[4, 2]`: 5; `[4, 4]`: 1),
* `9` inequivalent `l_1`-optimal free codes (`[2, 1]`: 2; `[4, 1]`: 3; `[4, 3]`: 4),
* `2` inequivalent `l_2`-optimal free codes (`[4, 2]`: 2).

We verify that every representative is free with the claimed parameters `[2n, k]`, `l = i`, `d_s`,
and `ECode.IsSympHullOptimal i`, that the representatives in each family are pairwise
permutation-inequivalent (`¬ C.IsPermEquiv D`), and that every nonzero free `l_i`-optimal code
of length `2` or `4` is permutation-equivalent to one of the listed representatives (with `i ≤ 2`
automatically forced).

## Main declarations

* Generator matrices and codes: `l0Mat1`–`l0Mat7`, `l0Code1`–`l0Code7`; `l1Mat1`–`l1Mat9`,
  `l1Code1`–`l1Code9`; `l2Mat1`, `l2Mat2`, `l2Code1`, `l2Code2`.
* Parameter and optimality specifications: `l0Code1_spec`–`l0Code7_spec`,
  `l1Code1_spec`–`l1Code9_spec`, `l2Code1_spec`, `l2Code2_spec`.
* Pairwise inequivalence: `l0Codes_pairwise_not_isPermEquiv`,
  `l1Codes_pairwise_not_isPermEquiv`, `l2Codes_not_isPermEquiv`.
* Exhaustive classification: `classification_l0_optimal_le_four`,
  `classification_l1_optimal_le_four`, `classification_l2_optimal_le_four`,
  `optimal_codes_le_four_classification`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_06609

open Matrix

/-! ### 1. The 18 optimal generator matrices and codes (lines 1089–1168) -/

section OptimalRepresentatives

open ERing (kappa)

/-- Generator matrix of the `[2, 2]` `l_0`-optimal code (line 1089). -/
def l0Mat1 : Matrix (Fin 2) (Fin 2) ERing := !![kappa, 0; 0, kappa]

/-- Generator matrix of the first `[4, 2]` `l_0`-optimal code (line 1093). -/
def l0Mat2 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, 0, 0; 0, 0, kappa, 0]

/-- Generator matrix of the second `[4, 2]` `l_0`-optimal code (line 1097). -/
def l0Mat3 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, 0, kappa; 0, kappa, 0, kappa]

/-- Generator matrix of the third `[4, 2]` `l_0`-optimal code (line 1101). -/
def l0Mat4 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, 0, kappa; 0, kappa, 0, 0]

/-- Generator matrix of the fourth `[4, 2]` `l_0`-optimal code (line 1105). -/
def l0Mat5 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, kappa, kappa; 0, kappa, 0, kappa]

/-- Generator matrix of the fifth `[4, 2]` `l_0`-optimal code (line 1109). -/
def l0Mat6 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, kappa, kappa; 0, kappa, 0, 0]

/-- Generator matrix of the `[4, 4]` `l_0`-optimal code (line 1113). -/
def l0Mat7 : Matrix (Fin 4) (Fin 4) ERing :=
  !![kappa, 0, 0, 0; 0, kappa, 0, 0; 0, 0, kappa, 0; 0, 0, 0, kappa]

/-- Generator matrix of the first `[2, 1]` `l_1`-optimal code (line 1123). -/
def l1Mat1 : Matrix (Fin 1) (Fin 2) ERing := !![kappa, 0]

/-- Generator matrix of the second `[2, 1]` `l_1`-optimal code (line 1126). -/
def l1Mat2 : Matrix (Fin 1) (Fin 2) ERing := !![kappa, kappa]

/-- Generator matrix of the first `[4, 1]` `l_1`-optimal code (line 1129). -/
def l1Mat3 : Matrix (Fin 1) (Fin 4) ERing := !![kappa, 0, kappa, kappa]

/-- Generator matrix of the second `[4, 1]` `l_1`-optimal code (line 1132). -/
def l1Mat4 : Matrix (Fin 1) (Fin 4) ERing := !![kappa, 0, 0, kappa]

/-- Generator matrix of the third `[4, 1]` `l_1`-optimal code (line 1135). -/
def l1Mat5 : Matrix (Fin 1) (Fin 4) ERing := !![kappa, kappa, kappa, kappa]

/-- Generator matrix of the first `[4, 3]` `l_1`-optimal code (line 1138). -/
def l1Mat6 : Matrix (Fin 3) (Fin 4) ERing :=
  !![kappa, kappa, 0, 0; 0, 0, kappa, 0; 0, 0, 0, kappa]

/-- Generator matrix of the second `[4, 3]` `l_1`-optimal code (line 1143). -/
def l1Mat7 : Matrix (Fin 3) (Fin 4) ERing :=
  !![kappa, 0, 0, 0; 0, kappa, 0, 0; 0, 0, 0, kappa]

/-- Generator matrix of the third `[4, 3]` `l_1`-optimal code (line 1148). -/
def l1Mat8 : Matrix (Fin 3) (Fin 4) ERing :=
  !![kappa, 0, 0, kappa; 0, kappa, 0, 0; 0, 0, kappa, kappa]

/-- Generator matrix of the fourth `[4, 3]` `l_1`-optimal code (line 1153). -/
def l1Mat9 : Matrix (Fin 3) (Fin 4) ERing :=
  !![kappa, 0, 0, kappa; 0, kappa, 0, kappa; 0, 0, kappa, kappa]

/-- Generator matrix of the first `[4, 2]` `l_2`-optimal code (line 1162). -/
def l2Mat1 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, 0, kappa; 0, kappa, kappa, kappa]

/-- Generator matrix of the second `[4, 2]` `l_2`-optimal code (line 1165). -/
def l2Mat2 : Matrix (Fin 2) (Fin 4) ERing := !![kappa, 0, 0, kappa; 0, kappa, kappa, 0]

/-- First `l_0`-optimal free code (`[2, 2]`). -/
def l0Code1 : ECode (Fin 1) := generatedBy (l0Mat1.submatrix id finSumFinEquiv)
/-- Second `l_0`-optimal free code (`[4, 2]`). -/
def l0Code2 : ECode (Fin 2) := generatedBy (l0Mat2.submatrix id finSumFinEquiv)
/-- Third `l_0`-optimal free code (`[4, 2]`). -/
def l0Code3 : ECode (Fin 2) := generatedBy (l0Mat3.submatrix id finSumFinEquiv)
/-- Fourth `l_0`-optimal free code (`[4, 2]`). -/
def l0Code4 : ECode (Fin 2) := generatedBy (l0Mat4.submatrix id finSumFinEquiv)
/-- Fifth `l_0`-optimal free code (`[4, 2]`). -/
def l0Code5 : ECode (Fin 2) := generatedBy (l0Mat5.submatrix id finSumFinEquiv)
/-- Sixth `l_0`-optimal free code (`[4, 2]`). -/
def l0Code6 : ECode (Fin 2) := generatedBy (l0Mat6.submatrix id finSumFinEquiv)
/-- Seventh `l_0`-optimal free code (`[4, 4]`). -/
def l0Code7 : ECode (Fin 2) := generatedBy (l0Mat7.submatrix id finSumFinEquiv)
/-- First `l_1`-optimal free code (`[2, 1]`). -/
def l1Code1 : ECode (Fin 1) := generatedBy (l1Mat1.submatrix id finSumFinEquiv)
/-- Second `l_1`-optimal free code (`[2, 1]`). -/
def l1Code2 : ECode (Fin 1) := generatedBy (l1Mat2.submatrix id finSumFinEquiv)
/-- Third `l_1`-optimal free code (`[4, 1]`). -/
def l1Code3 : ECode (Fin 2) := generatedBy (l1Mat3.submatrix id finSumFinEquiv)
/-- Fourth `l_1`-optimal free code (`[4, 1]`). -/
def l1Code4 : ECode (Fin 2) := generatedBy (l1Mat4.submatrix id finSumFinEquiv)
/-- Fifth `l_1`-optimal free code (`[4, 1]`). -/
def l1Code5 : ECode (Fin 2) := generatedBy (l1Mat5.submatrix id finSumFinEquiv)
/-- Sixth `l_1`-optimal free code (`[4, 3]`). -/
def l1Code6 : ECode (Fin 2) := generatedBy (l1Mat6.submatrix id finSumFinEquiv)
/-- Seventh `l_1`-optimal free code (`[4, 3]`). -/
def l1Code7 : ECode (Fin 2) := generatedBy (l1Mat7.submatrix id finSumFinEquiv)
/-- Eighth `l_1`-optimal free code (`[4, 3]`). -/
def l1Code8 : ECode (Fin 2) := generatedBy (l1Mat8.submatrix id finSumFinEquiv)
/-- Ninth `l_1`-optimal free code (`[4, 3]`). -/
def l1Code9 : ECode (Fin 2) := generatedBy (l1Mat9.submatrix id finSumFinEquiv)
/-- First `l_2`-optimal free code (`[4, 2]`). -/
def l2Code1 : ECode (Fin 2) := generatedBy (l2Mat1.submatrix id finSumFinEquiv)
/-- Second `l_2`-optimal free code (`[4, 2]`). -/
def l2Code2 : ECode (Fin 2) := generatedBy (l2Mat2.submatrix id finSumFinEquiv)

theorem l0Code1_def : l0Code1 = generatedBy (l0Mat1.submatrix id finSumFinEquiv) := by rfl
theorem l0Code2_def : l0Code2 = generatedBy (l0Mat2.submatrix id finSumFinEquiv) := by rfl
theorem l0Code3_def : l0Code3 = generatedBy (l0Mat3.submatrix id finSumFinEquiv) := by rfl
theorem l0Code4_def : l0Code4 = generatedBy (l0Mat4.submatrix id finSumFinEquiv) := by rfl
theorem l0Code5_def : l0Code5 = generatedBy (l0Mat5.submatrix id finSumFinEquiv) := by rfl
theorem l0Code6_def : l0Code6 = generatedBy (l0Mat6.submatrix id finSumFinEquiv) := by rfl
theorem l0Code7_def : l0Code7 = generatedBy (l0Mat7.submatrix id finSumFinEquiv) := by rfl
theorem l1Code1_def : l1Code1 = generatedBy (l1Mat1.submatrix id finSumFinEquiv) := by rfl
theorem l1Code2_def : l1Code2 = generatedBy (l1Mat2.submatrix id finSumFinEquiv) := by rfl
theorem l1Code3_def : l1Code3 = generatedBy (l1Mat3.submatrix id finSumFinEquiv) := by rfl
theorem l1Code4_def : l1Code4 = generatedBy (l1Mat4.submatrix id finSumFinEquiv) := by rfl
theorem l1Code5_def : l1Code5 = generatedBy (l1Mat5.submatrix id finSumFinEquiv) := by rfl
theorem l1Code6_def : l1Code6 = generatedBy (l1Mat6.submatrix id finSumFinEquiv) := by rfl
theorem l1Code7_def : l1Code7 = generatedBy (l1Mat7.submatrix id finSumFinEquiv) := by rfl
theorem l1Code8_def : l1Code8 = generatedBy (l1Mat8.submatrix id finSumFinEquiv) := by rfl
theorem l1Code9_def : l1Code9 = generatedBy (l1Mat9.submatrix id finSumFinEquiv) := by rfl
theorem l2Code1_def : l2Code1 = generatedBy (l2Mat1.submatrix id finSumFinEquiv) := by rfl
theorem l2Code2_def : l2Code2 = generatedBy (l2Mat2.submatrix id finSumFinEquiv) := by rfl

end OptimalRepresentatives

/-! ### 2. Structural binary-subspace lemmas -/

private theorem zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem neg_eq_self_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x := by
  rw [← neg_one_smul (ZMod 2) x, show (-1 : ZMod 2) = 1 from by decide, one_smul]

private theorem symplecticForm_self_eq_zero {ι : Type*} [Fintype ι]
    (u : (ι → ZMod 2) × (ι → ZMod 2)) : TauCeti.symplecticForm u u = 0 := by
  rw [TauCeti.symplecticForm_apply, dotProduct_comm u.1 u.2, sub_self]

private theorem sympHull_eRank_le_card {ι : Type*} [Fintype ι] {C : ECode ι}
    (hfree : C.IsFree) : C.sympHull.eRank ≤ Fintype.card ι := by
  have h1 := Submodule.finrank_mono (CodingTheory.symplecticHull_le_self C.resCode)
  have h2 := Submodule.finrank_mono (CodingTheory.symplecticHull_le_symplecticDual C.resCode)
  have hsum := CodingTheory.finrank_add_finrank_symplecticDual C.resCode
  rw [hfree.eRank_sympHull_eq_finrank_symplecticHull]; omega

private theorem eRank_le_two_mul_card {ι : Type*} [Fintype ι] {C : ECode ι}
    (hfree : C.IsFree) : C.eRank ≤ 2 * Fintype.card ι := by
  rw [hfree.eRank_eq_resDim, ECode.resDim_def]
  have hle := Submodule.finrank_le (R := ZMod 2) C.resCode
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hle; omega

private theorem exists_span_singleton_of_finrank_eq_one {ι : Type*} [Finite ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    (hdim : Module.finrank (ZMod 2) B = 1) :
    ∃ u : (ι → ZMod 2) × (ι → ZMod 2), u ∈ B ∧ u ≠ 0 ∧ B = Submodule.span (ZMod 2) {u} := by
  have hne : B ≠ ⊥ := by rintro rfl; simp at hdim
  obtain ⟨u, huB, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨u, huB, hu0, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huB))
    (by rw [hdim, finrank_span_singleton hu0])).symm⟩

private theorem span_pair_eq_of_finrank_eq_two {ι : Type*} [Finite ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    {u v : (ι → ZMod 2) × (ι → ZMod 2)} (hu : u ∈ B) (hv : v ∈ B)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (hdim : Module.finrank (ZMod 2) B = 2) :
    B = Submodule.span (ZMod 2) {u, v} := by
  have := Fintype.ofFinite ι
  have huv0 : u + v ≠ 0 :=
    fun h0 ↦ huv ((add_eq_zero_iff_eq_neg.mp h0).trans (neg_eq_self_zmod2 v))
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr fun x hx ↦ by rcases hx with rfl | rfl <;> assumption) ?_).symm
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have ha' : a 0 • u + a 1 • v = 0 := by simpa [Fin.sum_univ_two] using ha
    rcases zmod2_eq_zero_or_one' (a 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one' (a 1) with h1 | h1
    · fin_cases i <;> simp [h0, h1]
    · exact False.elim (hv0 (by simpa [h0, h1] using ha'))
    · exact False.elim (hu0 (by simpa [h0, h1] using ha'))
    · exact False.elim (huv0 (by simpa [h0, h1] using ha'))
  have hrange : Set.range ![u, v] = ({u, v} : Set _) := by ext x; simp; tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim]

private theorem exists_basis_dim_two {ι : Type*} [Finite ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    (hdim : Module.finrank (ZMod 2) B = 2) :
    ∃ u v : (ι → ZMod 2) × (ι → ZMod 2),
      u ∈ B ∧ v ∈ B ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ B = Submodule.span (ZMod 2) {u, v} := by
  let b := Module.finBasis (ZMod 2) B
  have h01 : (b ⟨0, by omega⟩).1 ≠ (b ⟨1, by omega⟩).1 :=
    fun h ↦ by have := Fin.mk.inj (b.injective (Subtype.ext h)); omega
  exact ⟨(b ⟨0, by omega⟩).1, (b ⟨1, by omega⟩).1, (b _).2, (b _).2,
    Subtype.coe_ne_coe.mpr (b.ne_zero _), Subtype.coe_ne_coe.mpr (b.ne_zero _), h01,
    span_pair_eq_of_finrank_eq_two (b _).2 (b _).2
      (Subtype.coe_ne_coe.mpr (b.ne_zero _)) (Subtype.coe_ne_coe.mpr (b.ne_zero _)) h01 hdim⟩

private theorem finrank_symplecticHull_of_dim_one {ι : Type*} [Fintype ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    (hdim : Module.finrank (ZMod 2) B = 1) :
    Module.finrank (ZMod 2) (TauCeti.symplecticHull B) = 1 := by
  obtain ⟨u, _, _, hspan⟩ := exists_span_singleton_of_finrank_eq_one hdim
  have hle : B ≤ TauCeti.symplecticDual B := by
    rw [hspan]; intro x hx; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [TauCeti.mem_symplecticDual]; intro y hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, symplecticForm_self_eq_zero, mul_zero]
  rw [TauCeti.symplecticHull_def, inf_eq_left.mpr hle, hdim]

private theorem symplecticMinDist_of_dim_one {ι : Type*} [Fintype ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    {u : (ι → ZMod 2) × (ι → ZMod 2)} (hu : u ∈ B) (hu0 : u ≠ 0)
    (hdim : Module.finrank (ZMod 2) B = 1) :
    CodingTheory.symplecticMinDist B = TauCeti.symplecticWeight u := by
  have hspan : B = Submodule.span (ZMod 2) {u} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
      (by rw [hdim, finrank_span_singleton hu0])).symm
  have hBne : B ≠ ⊥ := fun hbot ↦ hu0 ((Submodule.mem_bot (ZMod 2)).mp (hbot ▸ hu))
  refine le_antisymm (CodingTheory.symplecticMinDist_le hu hu0) ?_
  rw [CodingTheory.le_symplecticMinDist_iff hBne]; intro v hv hv0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hv)
  rcases zmod2_eq_zero_or_one' c with rfl | rfl
  · exact False.elim (hv0 (zero_smul _ _))
  · rw [one_smul]

private theorem symplecticMinDist_of_dim_two {ι : Type*} [Fintype ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    {u v : (ι → ZMod 2) × (ι → ZMod 2)} (hu : u ∈ B) (hv : v ∈ B)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (hdim : Module.finrank (ZMod 2) B = 2) :
    CodingTheory.symplecticMinDist B =
      min (TauCeti.symplecticWeight u)
        (min (TauCeti.symplecticWeight v) (TauCeti.symplecticWeight (u + v))) := by
  have huv0 : u + v ≠ 0 := fun h0 ↦
    huv ((add_eq_zero_iff_eq_neg.mp h0).trans (neg_eq_self_zmod2 v))
  have hspan := span_pair_eq_of_finrank_eq_two hu hv hu0 hv0 huv hdim
  have hBne : B ≠ ⊥ := fun hbot ↦ hu0 ((Submodule.mem_bot (ZMod 2)).mp (hbot ▸ hu))
  refine le_antisymm ?_ ?_
  · simp only [le_min_iff]
    exact ⟨CodingTheory.symplecticMinDist_le hu hu0, CodingTheory.symplecticMinDist_le hv hv0,
      CodingTheory.symplecticMinDist_le (B.add_mem hu hv) huv0⟩
  · rw [CodingTheory.le_symplecticMinDist_iff hBne]; intro x hx hx0
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ hx)
    rcases zmod2_eq_zero_or_one' a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one' b with rfl | rfl
    · exact False.elim (hx0 (by simp))
    · simp only [zero_smul, one_smul, zero_add]; exact (min_le_right _ _).trans (min_le_left _ _)
    · simp only [one_smul, zero_smul, add_zero]; exact min_le_left _ _
    · simp only [one_smul]; exact (min_le_right _ _).trans (min_le_right _ _)

private theorem finrank_symplecticHull_of_dim_two {ι : Type*} [Fintype ι]
    {B : Submodule (ZMod 2) ((ι → ZMod 2) × (ι → ZMod 2))}
    {u v : (ι → ZMod 2) × (ι → ZMod 2)} (hu : u ∈ B) (hv : v ∈ B)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (hdim : Module.finrank (ZMod 2) B = 2) :
    Module.finrank (ZMod 2) (TauCeti.symplecticHull B) =
      if TauCeti.symplecticForm u v = 0 then 2 else 0 := by
  have hspan := span_pair_eq_of_finrank_eq_two hu hv hu0 hv0 huv hdim
  by_cases hform : TauCeti.symplecticForm u v = 0
  · have hvu := TauCeti.isRefl_symplecticForm u v hform
    have hle : B ≤ TauCeti.symplecticDual B := by
      rw [hspan, Submodule.span_le]
      rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, TauCeti.mem_symplecticDual] <;> intro y hy <;>
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy <;>
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          symplecticForm_self_eq_zero, hform, hvu, mul_zero, add_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hform),
      TauCeti.symplecticHull_def, inf_eq_left.mpr hle, hdim]
  · have hvu : TauCeti.symplecticForm v u ≠ 0 :=
      fun h ↦ hform (TauCeti.isRefl_symplecticForm v u h)
    have hbot : TauCeti.symplecticHull B = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      rcases TauCeti.mem_symplecticHull.mp hx with ⟨hxB, hxD⟩
      rw [TauCeti.mem_symplecticDual] at hxD
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ hxB)
      have h1 := hxD u hu; have h2 := hxD v hv
      rcases zmod2_eq_zero_or_one' a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one' b with rfl | rfl
      · simp
      · simp only [zero_smul, one_smul, zero_add] at h1; exact False.elim (hform h1)
      · simp only [one_smul, zero_smul, add_zero] at h2; exact False.elim (hvu h2)
      · have h1u : TauCeti.symplecticForm u v = 1 := (zmod2_eq_zero_or_one' _).resolve_left hform
        simp only [one_smul, map_add, symplecticForm_self_eq_zero, h1u] at h1
        exact False.elim (one_ne_zero h1)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hform h), hbot, finrank_bot]

private theorem finrank_symplecticHull_of_fin2_dim_three
    {B : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))}
    (hdim : Module.finrank (ZMod 2) B = 3) :
    Module.finrank (ZMod 2) (TauCeti.symplecticHull B) = 1 ∧
      CodingTheory.symplecticMinDist B = 1 := by
  have hsum := CodingTheory.finrank_add_finrank_symplecticDual B
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hdual_dim : Module.finrank (ZMod 2) (TauCeti.symplecticDual B) = 1 := by omega
  have hhull_dim : Module.finrank (ZMod 2) (TauCeti.symplecticHull B) = 1 := by
    rw [← CodingTheory.symplecticHull_symplecticDual B]
    exact finrank_symplecticHull_of_dim_one hdual_dim
  have hBne : B ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨w, _, _, hspanD⟩ := exists_span_singleton_of_finrank_eq_one hdual_dim
  have hmem_of_orth : ∀ x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
      TauCeti.symplecticForm x w = 0 → x ∈ B := fun x hx ↦ by
    rw [← TauCeti.symplecticDual_symplecticDual B, TauCeti.mem_symplecticDual]
    intro y hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspanD ▸ hy)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, TauCeti.isRefl_symplecticForm _ _ hx,
      mul_zero]
  have go (x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) (hx : TauCeti.symplecticForm x w = 0)
      (hx0 : x ≠ 0) (hxwt : TauCeti.symplecticWeight x = 1) :
      Module.finrank (ZMod 2) (TauCeti.symplecticHull B) = 1 ∧
        CodingTheory.symplecticMinDist B = 1 :=
    ⟨hhull_dim, by
      have hle := hxwt ▸ CodingTheory.symplecticMinDist_le (hmem_of_orth x hx) hx0
      have hpos := CodingTheory.symplecticMinDist_pos_iff.mpr hBne; omega⟩
  rcases zmod2_eq_zero_or_one' (w.2 0) with h2 | h2
  · exact go (![1, 0], ![0, 0])
      (by simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, h2])
      (fun h0 ↦ one_ne_zero (congrFun (congrArg Prod.fst h0) 0))
      (by rw [TauCeti.symplecticWeight_def, hammingNorm]; decide)
  · rcases zmod2_eq_zero_or_one' (w.1 0) with h1 | h1
    · exact go (![0, 0], ![1, 0])
        (by simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, h1])
        (fun h0 ↦ one_ne_zero (congrFun (congrArg Prod.snd h0) 0))
        (by rw [TauCeti.symplecticWeight_def, hammingNorm]; decide)
    · exact go (![1, 0], ![1, 0])
        (by simp [TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, h1, h2])
        (fun h0 ↦ one_ne_zero (congrFun (congrArg Prod.fst h0) 0))
        (by rw [TauCeti.symplecticWeight_def, hammingNorm]; decide)

private theorem top_symplecticMinDist_eq_one {n : ℕ} (hn : 0 < n) :
    CodingTheory.symplecticMinDist
        (⊤ : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) = 1 := by
  let i0 : Fin n := ⟨0, hn⟩; let u : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (Pi.single i0 1, 0)
  have hu0 : u ≠ 0 := fun h0 ↦ by simpa [u] using congrFun (congrArg Prod.fst h0) i0
  have huwt : TauCeti.symplecticWeight u = 1 := by
    rw [TauCeti.symplecticWeight_def, hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (u.1 i, u.2 i) ≠ 0) = {i0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ne_eq, u, Pi.zero_apply]; by_cases hi : i = i0 <;> simp [hi]
    rw [hfilt, Finset.card_singleton]
  have hle := huwt ▸ CodingTheory.symplecticMinDist_le (S := ⊤) Submodule.mem_top hu0
  have hpos := CodingTheory.symplecticMinDist_pos_iff.mpr fun hbot ↦
    hu0 ((Submodule.mem_bot (ZMod 2)).mp (hbot ▸ Submodule.mem_top))
  omega

private theorem hammingNorm_sympPermMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : (ι ⊕ ι) ≃ (κ ⊕ κ)) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) κ (sympPermMap (ZMod 2) e u)) =
      hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) ι u) := by
  rw [sumProdEquiv_sympPermMap, hammingNorm, hammingNorm]
  exact Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun y hy ↦ ⟨e y, by simpa using hy, e.symm_apply_apply y⟩)

private theorem binHammingCount_eq_of_isPermEquiv {ι : Type*} [Fintype ι]
    {C D : ECode ι} (hCD : C.IsPermEquiv D) (w : ℕ) :
    Nat.card {u : C.resCode // hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) ι u.1) = w} =
      Nat.card {v : D.resCode // hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) ι v.1) = w} := by
  rw [ECode.isPermEquiv_def] at hCD; obtain ⟨e, rfl⟩ := hCD
  refine Nat.card_congr
    { toFun := fun ⟨⟨u, hu⟩, hw⟩ ↦ ⟨⟨sympPermMap (ZMod 2) e u,
        by rw [ECode.permMap_resCode]; exact Submodule.mem_map_of_mem hu⟩,
        (hammingNorm_sympPermMap e u).trans hw⟩
      invFun := fun ⟨⟨v, hv⟩, hw⟩ ↦ ⟨⟨sympPermMap (ZMod 2) e.symm v, by
        rw [ECode.permMap_resCode, Submodule.mem_map] at hv; obtain ⟨u, hu, rfl⟩ := hv
        rwa [← sympPermMap_symm, LinearEquiv.coe_coe,
          (sympPermMap (ZMod 2) e).symm_apply_apply]⟩,
        (hammingNorm_sympPermMap e.symm v).trans hw⟩
      left_inv := fun ⟨⟨u, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by
        dsimp only; rw [← sympPermMap_symm]; exact (sympPermMap (ZMod 2) e).symm_apply_apply u))
      right_inv := fun ⟨⟨v, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by
        dsimp only; rw [← sympPermMap_symm]; exact (sympPermMap (ZMod 2) e).apply_symm_apply v)) }

private theorem not_isPermEquiv_of_card_ne {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι ≠ Fintype.card κ) (C : ECode ι) (D : ECode κ) :
    ¬ C.IsPermEquiv D := by
  rw [ECode.isPermEquiv_def]; rintro ⟨e, _⟩
  have h := Fintype.card_congr e; simp only [Fintype.card_sum] at h; omega

private theorem linearIndependent_submatrix_of_vecMul (n : ℕ) {k : ℕ}
    (M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2))
    (h : ∀ a : Fin k → ZMod 2, a ᵥ* M₀ = 0 → a = 0) :
    LinearIndependent (ZMod 2) (M₀.submatrix id finSumFinEquiv).row := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have h0 : a ᵥ* M₀ = 0 := by
    ext j; have hj := congrFun ha (finSumFinEquiv.symm j)
    simpa [Matrix.vecMul_eq_sum, Matrix.submatrix_apply, finSumFinEquiv.apply_symm_apply] using hj
  exact congrFun (h a h0)

private def vecMulToWord (n : ℕ) {k : ℕ} (M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2))
    (a : Fin k → ZMod 2) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)).symm ((a ᵥ* M₀) ∘ finSumFinEquiv)

private theorem vecMulToWord_injective (n : ℕ) {k : ℕ}
    (M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2))
    (hli : ∀ a : Fin k → ZMod 2, a ᵥ* M₀ = 0 → a = 0) :
    Function.Injective (vecMulToWord n M₀) := fun a₁ a₂ h ↦ by
  have h2 := congrArg (CodingTheory.sumProdEquiv (ZMod 2) (Fin n)) h
  simp only [vecMulToWord, LinearEquiv.apply_symm_apply] at h2
  refine sub_eq_zero.mp (hli (a₁ - a₂) (funext fun j ↦ ?_))
  have hj := congrFun h2 (finSumFinEquiv.symm j)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Matrix.vecMul_eq_sum,
    Finset.sum_apply, Pi.smul_apply] at hj
  simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib, Pi.zero_apply]
  rw [hj, sub_self]

private theorem kappaLift_code_eq (n : ℕ) {k : ℕ}
    (M : Matrix (Fin k) (Fin (n + n)) ERing) (M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2))
    (hM : ∀ r c, M r c = M₀ r c • ERing.kappa) :
    generatedBy (M.submatrix id finSumFinEquiv) =
      generatedBy (kappaLiftMatrix (M₀.submatrix id finSumFinEquiv)) := by
  congr 1; refine Matrix.ext fun r c ↦ ?_; simp [Matrix.submatrix_apply, kappaLiftMatrix_apply, hM]

private theorem resCode_equiv_fin_of_vecMul (n : ℕ) {k : ℕ}
    (M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2))
    (hli : ∀ a : Fin k → ZMod 2, a ᵥ* M₀ = 0 → a = 0) :
    let G₀ := M₀.submatrix id finSumFinEquiv
    let C := generatedBy (kappaLiftMatrix G₀)
    C.IsFree ∧ C.eRank = k ∧ Module.finrank (ZMod 2) C.resCode = k ∧
      (∀ u, u ∈ C.resCode ↔ ∃ a : Fin k → ZMod 2, vecMulToWord n M₀ a = u) ∧
      (∀ w : ℕ, Nat.card {u : C.resCode //
          hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) (Fin n) u.1) = w} =
        (Finset.univ.filter fun a : Fin k → ZMod 2 ↦ hammingNorm (a ᵥ* M₀) = w).card) := by
  intro G₀ C
  have hCfree : C.IsFree := isFree_generatedBy_kappaLiftMatrix G₀
  have hG₀li := linearIndependent_submatrix_of_vecMul n M₀ hli
  have hCrank : C.eRank = k := by
    rw [eRank_generatedBy_kappaLiftMatrix, hG₀li.rank_matrix, Fintype.card_fin]
  have hCdim : Module.finrank (ZMod 2) C.resCode = k := by
    rwa [← ECode.resDim_def, ← hCfree.eRank_eq_resDim]
  have hvecMul : ∀ a : Fin k → ZMod 2, a ᵥ* G₀ = (a ᵥ* M₀) ∘ finSumFinEquiv := fun a ↦ by
    ext c; simp [Matrix.vecMul_eq_sum, G₀]
  have hmem : ∀ u, u ∈ C.resCode ↔ ∃ a : Fin k → ZMod 2, vecMulToWord n M₀ a = u := fun u ↦ by
    rw [generatedBy_kappaLiftMatrix_resCode]
    change CodingTheory.sumProdEquiv (ZMod 2) (Fin n) u ∈ G₀.generatedBy ↔ _
    rw [Matrix.mem_generatedBy_iff]
    exact exists_congr fun a ↦ by rw [vecMulToWord, LinearEquiv.symm_apply_eq, hvecMul, eq_comm]
  refine ⟨hCfree, hCrank, hCdim, hmem, fun w ↦ ?_⟩
  have hnorm : ∀ a : Fin k → ZMod 2,
      hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) (Fin n) (vecMulToWord n M₀ a)) =
        hammingNorm (a ᵥ* M₀) := fun a ↦ by
    rw [vecMulToWord, LinearEquiv.apply_symm_apply, hammingNorm, hammingNorm]
    exact Finset.card_bij (fun x _ ↦ finSumFinEquiv x) (fun x hx ↦ by simpa using hx)
      (fun _ _ _ _ h ↦ finSumFinEquiv.injective h)
      (fun y hy ↦ ⟨finSumFinEquiv.symm y, by simpa using hy, finSumFinEquiv.apply_symm_apply y⟩)
  let f : {a : Fin k → ZMod 2 // hammingNorm (a ᵥ* M₀) = w} →
      {u : C.resCode // hammingNorm (CodingTheory.sumProdEquiv (ZMod 2) (Fin n) u.1) = w} :=
    fun ⟨a, ha⟩ ↦ ⟨⟨vecMulToWord n M₀ a, (hmem _).mpr ⟨a, rfl⟩⟩, (hnorm a).trans ha⟩
  refine (Nat.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext
      (vecMulToWord_injective n M₀ hli (congrArg Subtype.val (congrArg Subtype.val h))),
     fun ⟨⟨u, hu⟩, hwu⟩ ↦ by
       obtain ⟨a, rfl⟩ := (hmem u).mp hu
       exact ⟨⟨a, (hnorm a).symm.trans hwu⟩, rfl⟩⟩)).symm.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### 3. Fast `Bool`-tuple engine for length-4 binary phase space -/

private abbrev Vec4 := Bool × Bool × Bool × Bool
private def z2b (x : ZMod 2) : Bool := if x = 0 then false else true
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0
private def toVec4 (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) : Vec4 :=
  (z2b (u.1 0), z2b (u.1 1), z2b (u.2 0), z2b (u.2 1))
private def ofVec4 (v : Vec4) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
  (![b2z v.1, b2z v.2.1], ![b2z v.2.2.1, b2z v.2.2.2])

private theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by cases b <;> decide
private theorem b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;> decide
private theorem ofVec4_toVec4 (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    ofVec4 (toVec4 u) = u := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
    simp [ofVec4, toVec4, b2z_z2b]
private theorem toVec4_inj {u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} :
    toVec4 u = toVec4 v → u = v := fun h ↦ by
  have h1 := congrArg ofVec4 h; rwa [ofVec4_toVec4, ofVec4_toVec4] at h1
private theorem toVec4_zero : toVec4 0 = (false, false, false, false) := by
  simp [toVec4, show z2b 0 = false from by decide]
private theorem toVec4_ne_zero {u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (hu : u ≠ 0) :
    (toVec4 u == (false, false, false, false)) = false :=
  beq_false_of_ne fun h ↦ hu (toVec4_inj (h.trans toVec4_zero.symm))
private theorem toVec4_beq_false {u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (huv : u ≠ v) :
    (toVec4 u == toVec4 v) = false := beq_false_of_ne fun h ↦ huv (toVec4_inj h)

private def add4 (u v : Vec4) : Vec4 :=
  (u.1 ^^ v.1, u.2.1 ^^ v.2.1, u.2.2.1 ^^ v.2.2.1, u.2.2.2 ^^ v.2.2.2)
private theorem z2b_add (x y : ZMod 2) : z2b (x + y) = (z2b x ^^ z2b y) := by
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' y with rfl | rfl <;> decide
private theorem toVec4_add (u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    toVec4 (u + v) = add4 (toVec4 u) (toVec4 v) := by simp [toVec4, add4, z2b_add]

private def sympForm4 (u v : Vec4) : Bool :=
  (u.1 && v.2.2.1) ^^ (u.2.1 && v.2.2.2) ^^ (u.2.2.1 && v.1) ^^ (u.2.2.2 && v.2.1)
private theorem sympForm_eq_zero_iff_sympForm4 (u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    TauCeti.symplecticForm u v = 0 ↔ sympForm4 (toVec4 u) (toVec4 v) = false := by
  rw [← ofVec4_toVec4 u, ← ofVec4_toVec4 v]; generalize toVec4 u = a; generalize toVec4 v = b
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [ofVec4, TauCeti.symplecticForm_apply, dotProduct, Fin.sum_univ_two, sympForm4, toVec4]
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private def sympWt4 (u : Vec4) : ℕ :=
  (if u.1 || u.2.2.1 then 1 else 0) + (if u.2.1 || u.2.2.2 then 1 else 0)
private theorem symplecticWeight_eq_sympWt4 (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    TauCeti.symplecticWeight u = sympWt4 (toVec4 u) := by
  rw [← ofVec4_toVec4 u]; generalize toVec4 u = a; rcases a with ⟨a0, a1, a2, a3⟩
  rw [TauCeti.symplecticWeight_def, hammingNorm, Finset.card_filter, Fin.sum_univ_two]
  simp only [ofVec4, toVec4, sympWt4]; cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

private def permFin4Table : Vector (Fin 4 → Fin 4) 24 :=
  #v[![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
     ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
     ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
     ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]
private def permFin4InvTable : Vector (Fin 4 → Fin 4) 24 :=
  #v[![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 3, 1, 2], ![0, 2, 3, 1], ![0, 3, 2, 1],
     ![1, 0, 2, 3], ![1, 0, 3, 2], ![2, 0, 1, 3], ![3, 0, 1, 2], ![2, 0, 3, 1], ![3, 0, 2, 1],
     ![1, 2, 0, 3], ![1, 3, 0, 2], ![2, 1, 0, 3], ![3, 1, 0, 2], ![2, 3, 0, 1], ![3, 2, 0, 1],
     ![1, 2, 3, 0], ![1, 3, 2, 0], ![2, 1, 3, 0], ![3, 1, 2, 0], ![2, 3, 1, 0], ![3, 2, 1, 0]]
private theorem permFin4_left :
    ∀ k : Fin 24, ∀ i : Fin 4, permFin4InvTable[k] (permFin4Table[k] i) = i := by decide
private theorem permFin4_right :
    ∀ k : Fin 24, ∀ i : Fin 4, permFin4Table[k] (permFin4InvTable[k] i) = i := by decide
private def permFin4 (k : Fin 24) : Equiv.Perm (Fin 4) :=
  ⟨permFin4Table[k], permFin4InvTable[k], permFin4_left k, permFin4_right k⟩
private def perm24 (k : Fin 24) : Equiv.Perm (Fin 2 ⊕ Fin 2) :=
  (finSumFinEquiv (m := 2) (n := 2)).trans
    ((permFin4 k).trans (finSumFinEquiv (m := 2) (n := 2)).symm)
private def get4 (v : Vec4) : Fin 4 → Bool
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2
private def applyPerm4 (k : Fin 24) (v : Vec4) : Vec4 :=
  let q := permFin4InvTable[k]; (get4 v (q 0), get4 v (q 1), get4 v (q 2), get4 v (q 3))
private theorem finSum2_symm_0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = .inl 0 := by decide
private theorem finSum2_symm_1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = .inl 1 := by decide
private theorem finSum2_symm_2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = .inr 0 := by decide
private theorem finSum2_symm_3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = .inr 1 := by decide
private theorem get4_toVec4 (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) (j : Fin 4) :
    get4 (toVec4 u) j = z2b (Sum.elim u.1 u.2 ((finSumFinEquiv (m := 2) (n := 2)).symm j)) := by
  fin_cases j <;>
    simp [get4, toVec4, finSum2_symm_0, finSum2_symm_1, finSum2_symm_2, finSum2_symm_3]
private theorem toVec4_sympPermMap (k : Fin 24) (u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    toVec4 (sympPermMap (ZMod 2) (perm24 k) u) = applyPerm4 k (toVec4 u) := by
  have hcoord (j : Fin 4) :
      z2b (Sum.elim u.1 u.2 ((perm24 k).symm ((finSumFinEquiv (m := 2) (n := 2)).symm j))) =
        get4 (toVec4 u) (permFin4InvTable[k] j) := by
    rw [show (perm24 k).symm ((finSumFinEquiv (m := 2) (n := 2)).symm j) =
      (finSumFinEquiv (m := 2) (n := 2)).symm (permFin4InvTable[k] j) by simp [perm24, permFin4],
      get4_toVec4]
  simp only [toVec4, sympPermMap_fst, sympPermMap_snd, applyPerm4,
    ← finSum2_symm_0, ← finSum2_symm_1, ← finSum2_symm_2, ← finSum2_symm_3,
    hcoord 0, hcoord 1, hcoord 2, hcoord 3]
private theorem toVec4_vecMulToWord {k : ℕ} (M₀ : Matrix (Fin k) (Fin 4) (ZMod 2))
    (a : Fin k → ZMod 2) :
    toVec4 (vecMulToWord 2 M₀ a) =
      (z2b ((a ᵥ* M₀) 0), z2b ((a ᵥ* M₀) 1), z2b ((a ᵥ* M₀) 2), z2b ((a ᵥ* M₀) 3)) := by
  simp [toVec4, vecMulToWord, CodingTheory.sumProdEquiv_symm_apply, ← finSum2_symm_0,
    ← finSum2_symm_1, ← finSum2_symm_2, ← finSum2_symm_3]

private def allBool (p : Bool → Bool) : Bool := p false && p true
private def allVec4 (p : Vec4 → Bool) : Bool :=
  allBool fun a ↦ allBool fun b ↦ allBool fun c ↦ allBool fun d ↦ p (a, b, c, d)
private theorem forall_vec4_of_allVec4 {p : Vec4 → Bool} (h : allVec4 p = true) (v : Vec4) :
    p v = true := by
  rcases v with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [allVec4, allBool]

private def inTargetK1 (t : Fin 3) (v : Vec4) : Bool :=
  match t with
  | 0 => v == (true, false, true, true)
  | 1 => v == (true, false, false, true)
  | 2 => v == (true, true, true, true)
private def targetVecK3 (t : Fin 4) : Vec4 :=
  match t with
  | 0 => (true, true, false, false) | 1 => (false, false, true, false)
  | 2 => (true, false, true, true)  | 3 => (true, true, true, true)
private def inTargetK2L0 (t : Fin 5) (x : Vec4) : Bool :=
  match t with
  | 0 => !x.2.1 && !x.2.2.2
  | 1 => ((x.1 ^^ x.2.1) == x.2.2.2) && !x.2.2.1
  | 2 => (x.1 == x.2.2.2) && !x.2.2.1
  | 3 => (x.1 == x.2.2.1) && ((x.1 ^^ x.2.1) == x.2.2.2)
  | 4 => (x.1 == x.2.2.1) && (x.1 == x.2.2.2)
private def inTargetK2L2 (t : Fin 2) (x : Vec4) : Bool :=
  match t with
  | 0 => (x.2.1 == x.2.2.1) && ((x.1 ^^ x.2.1) == x.2.2.2)
  | 1 => (x.2.1 == x.2.2.1) && (x.1 == x.2.2.2)

private theorem k1_l1_opt_exhaustive_bool :
    allVec4 (fun u ↦ !(sympWt4 u == 2) ||
      ((List.finRange 3).any fun t ↦
        (List.finRange 24).any fun k ↦ inTargetK1 t (applyPerm4 k u))) = true := by decide
private theorem k3_l1_exhaustive_bool :
    allVec4 (fun u ↦ (u == (false, false, false, false)) ||
      ((List.finRange 4).any fun t ↦
        (List.finRange 24).any fun k ↦ applyPerm4 k u == targetVecK3 t)) = true := by decide
private theorem k2_l0_max_ds_bool :
    allVec4 (fun u ↦ allVec4 (fun v ↦
      (u == (false, false, false, false)) || (v == (false, false, false, false)) ||
      (u == v) || !(sympForm4 u v) ||
      (min (sympWt4 u) (min (sympWt4 v) (sympWt4 (add4 u v))) ≤ 1))) = true := by decide
private theorem k2_l0_exhaustive_bool :
    allVec4 (fun u ↦ allVec4 (fun v ↦
      (u == (false, false, false, false)) || (v == (false, false, false, false)) ||
      (u == v) || !(sympForm4 u v) ||
      ((List.finRange 5).any fun t ↦
        (List.finRange 24).any fun k ↦
          inTargetK2L0 t (applyPerm4 k u) && inTargetK2L0 t (applyPerm4 k v)))) = true := by decide
private theorem k2_l2_exhaustive_bool :
    allVec4 (fun u ↦ allVec4 (fun v ↦
      (u == (false, false, false, false)) || (v == (false, false, false, false)) ||
      (u == v) || sympForm4 u v ||
      !(2 ≤ min (sympWt4 u) (min (sympWt4 v) (sympWt4 (add4 u v)))) ||
      ((List.finRange 2).any fun t ↦
        (List.finRange 24).any fun k ↦
          inTargetK2L2 t (applyPerm4 k u) && inTargetK2L2 t (applyPerm4 k v)))) = true := by decide

private theorem k2_l0_symplecticMinDist_le_one
    {B : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))}
    (hdim : Module.finrank (ZMod 2) B = 2)
    (hhull : Module.finrank (ZMod 2) (TauCeti.symplecticHull B) = 0) :
    CodingTheory.symplecticMinDist B ≤ 1 := by
  obtain ⟨u, v, hu, hv, hu0, hv0, huv, _⟩ := exists_basis_dim_two hdim
  have hmd := symplecticMinDist_of_dim_two hu hv hu0 hv0 huv hdim
  have hh := finrank_symplecticHull_of_dim_two hu hv hu0 hv0 huv hdim
  rw [hhull] at hh
  have hform : TauCeti.symplecticForm u v ≠ 0 := fun h0 ↦ by
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0))] at hh; omega
  have hsf4 : sympForm4 (toVec4 u) (toVec4 v) = true := Bool.eq_true_of_not_eq_false fun h ↦
    hform ((sympForm_eq_zero_iff_sympForm4 u v).mpr h)
  have h1 := forall_vec4_of_allVec4
    (forall_vec4_of_allVec4 k2_l0_max_ds_bool (toVec4 u)) (toVec4 v)
  simp only [toVec4_ne_zero hu0, toVec4_ne_zero hv0, toVec4_beq_false huv, hsf4,
    Bool.false_or, Bool.not_true, decide_eq_true_eq] at h1
  rwa [← symplecticWeight_eq_sympWt4, ← symplecticWeight_eq_sympWt4, ← toVec4_add,
    ← symplecticWeight_eq_sympWt4, ← hmd] at h1

/-! ### 4. Parameters, optimality, and Hamming spectra of all 18 representatives -/

private def l0M0_1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]
private def l0M0_2 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 0; 0, 0, 1, 0]
private def l0M0_3 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 0, 1]
private def l0M0_4 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 0, 0]
private def l0M0_5 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 1, 1; 0, 1, 0, 1]
private def l0M0_6 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 1, 1; 0, 1, 0, 0]
private def l0M0_7 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def l1M0_1 : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 0]
private def l1M0_2 : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 1]
private def l1M0_3 : Matrix (Fin 1) (Fin 4) (ZMod 2) := !![1, 0, 1, 1]
private def l1M0_4 : Matrix (Fin 1) (Fin 4) (ZMod 2) := !![1, 0, 0, 1]
private def l1M0_5 : Matrix (Fin 1) (Fin 4) (ZMod 2) := !![1, 1, 1, 1]
private def l1M0_6 : Matrix (Fin 3) (Fin 4) (ZMod 2) := !![1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
private def l1M0_7 : Matrix (Fin 3) (Fin 4) (ZMod 2) := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1]
private def l1M0_8 : Matrix (Fin 3) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 1]
private def l1M0_9 : Matrix (Fin 3) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 0, 1; 0, 0, 1, 1]
private def l2M0_1 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 1, 1]
private def l2M0_2 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 1; 0, 1, 1, 0]

private abbrev binCode (n : ℕ) {k : ℕ} (M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2)) :
    ECode (Fin n) :=
  generatedBy (kappaLiftMatrix (M₀.submatrix id finSumFinEquiv))

private theorem ffs {n : ℕ} {p : Fin (n + 1) → Prop} :
    (∀ i, p i) ↔ p 0 ∧ ∀ i : Fin n, p i.succ := Fin.forall_fin_succ

private theorem kEq {n k : ℕ} {M : Matrix (Fin k) (Fin (n + n)) ERing}
    {M₀ : Matrix (Fin k) (Fin (n + n)) (ZMod 2)} (h : ∀ r c, M r c = M₀ r c • ERing.kappa) :
    generatedBy (M.submatrix id finSumFinEquiv) = binCode n M₀ := kappaLift_code_eq n M M₀ h

private theorem l0Code1_eq : l0Code1 = binCode 1 l0M0_1 := kEq (by simp [l0Mat1, l0M0_1, ffs])
private theorem l0Code2_eq : l0Code2 = binCode 2 l0M0_2 := kEq (by simp [l0Mat2, l0M0_2, ffs])
private theorem l0Code3_eq : l0Code3 = binCode 2 l0M0_3 := kEq (by simp [l0Mat3, l0M0_3, ffs])
private theorem l0Code4_eq : l0Code4 = binCode 2 l0M0_4 := kEq (by simp [l0Mat4, l0M0_4, ffs])
private theorem l0Code5_eq : l0Code5 = binCode 2 l0M0_5 := kEq (by simp [l0Mat5, l0M0_5, ffs])
private theorem l0Code6_eq : l0Code6 = binCode 2 l0M0_6 := kEq (by simp [l0Mat6, l0M0_6, ffs])
private theorem l0Code7_eq : l0Code7 = binCode 2 l0M0_7 := kEq (by simp [l0Mat7, l0M0_7, ffs])
private theorem l1Code1_eq : l1Code1 = binCode 1 l1M0_1 := kEq (by simp [l1Mat1, l1M0_1, ffs])
private theorem l1Code2_eq : l1Code2 = binCode 1 l1M0_2 := kEq (by simp [l1Mat2, l1M0_2, ffs])
private theorem l1Code3_eq : l1Code3 = binCode 2 l1M0_3 := kEq (by simp [l1Mat3, l1M0_3, ffs])
private theorem l1Code4_eq : l1Code4 = binCode 2 l1M0_4 := kEq (by simp [l1Mat4, l1M0_4, ffs])
private theorem l1Code5_eq : l1Code5 = binCode 2 l1M0_5 := kEq (by simp [l1Mat5, l1M0_5, ffs])
private theorem l1Code6_eq : l1Code6 = binCode 2 l1M0_6 := kEq (by simp [l1Mat6, l1M0_6, ffs])
private theorem l1Code7_eq : l1Code7 = binCode 2 l1M0_7 := kEq (by simp [l1Mat7, l1M0_7, ffs])
private theorem l1Code8_eq : l1Code8 = binCode 2 l1M0_8 := kEq (by simp [l1Mat8, l1M0_8, ffs])
private theorem l1Code9_eq : l1Code9 = binCode 2 l1M0_9 := kEq (by simp [l1Mat9, l1M0_9, ffs])
private theorem l2Code1_eq : l2Code1 = binCode 2 l2M0_1 := kEq (by simp [l2Mat1, l2M0_1, ffs])
private theorem l2Code2_eq : l2Code2 = binCode 2 l2M0_2 := kEq (by simp [l2Mat2, l2M0_2, ffs])

private theorem l0M0_1_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l0M0_1 = 0 → a = 0 := by decide
private theorem l0M0_2_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l0M0_2 = 0 → a = 0 := by decide
private theorem l0M0_3_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l0M0_3 = 0 → a = 0 := by decide
private theorem l0M0_4_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l0M0_4 = 0 → a = 0 := by decide
private theorem l0M0_5_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l0M0_5 = 0 → a = 0 := by decide
private theorem l0M0_6_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l0M0_6 = 0 → a = 0 := by decide
private theorem l0M0_7_li : ∀ a : Fin 4 → ZMod 2, a ᵥ* l0M0_7 = 0 → a = 0 := by decide
private theorem l1M0_1_li : ∀ a : Fin 1 → ZMod 2, a ᵥ* l1M0_1 = 0 → a = 0 := by decide
private theorem l1M0_2_li : ∀ a : Fin 1 → ZMod 2, a ᵥ* l1M0_2 = 0 → a = 0 := by decide
private theorem l1M0_3_li : ∀ a : Fin 1 → ZMod 2, a ᵥ* l1M0_3 = 0 → a = 0 := by decide
private theorem l1M0_4_li : ∀ a : Fin 1 → ZMod 2, a ᵥ* l1M0_4 = 0 → a = 0 := by decide
private theorem l1M0_5_li : ∀ a : Fin 1 → ZMod 2, a ᵥ* l1M0_5 = 0 → a = 0 := by decide
private theorem l1M0_6_li : ∀ a : Fin 3 → ZMod 2, a ᵥ* l1M0_6 = 0 → a = 0 := by decide
private theorem l1M0_7_li : ∀ a : Fin 3 → ZMod 2, a ᵥ* l1M0_7 = 0 → a = 0 := by decide
private theorem l1M0_8_li : ∀ a : Fin 3 → ZMod 2, a ᵥ* l1M0_8 = 0 → a = 0 := by decide
private theorem l1M0_9_li : ∀ a : Fin 3 → ZMod 2, a ᵥ* l1M0_9 = 0 → a = 0 := by decide
private theorem l2M0_1_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l2M0_1 = 0 → a = 0 := by decide
private theorem l2M0_2_li : ∀ a : Fin 2 → ZMod 2, a ᵥ* l2M0_2 = 0 → a = 0 := by decide

private theorem rank_full_res_eq_top {n : ℕ} {C : ECode (Fin n)} (hfree : C.IsFree)
    (hrank : C.eRank = n + n) : C.resCode = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← ECode.resDim_def, ← hfree.eRank_eq_resDim, hrank, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem full_l0_spec_helper (n : ℕ) (hn : 0 < n)
    (M₀ : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 2))
    (hli : ∀ a : Fin (n + n) → ZMod 2, a ᵥ* M₀ = 0 → a = 0) :
    let C := binCode n M₀
    C.IsFree ∧ C.eRank = n + n ∧ C.sympHull.eRank = 0 ∧ C.eSympMinDist = 1 ∧
      C.IsSympHullOptimal 0 := by
  intro C
  obtain ⟨hfree, hrank, _, _, _⟩ := resCode_equiv_fin_of_vecMul n M₀ hli
  change C.IsFree at hfree; change C.eRank = n + n at hrank
  have htop : C.resCode = ⊤ := rank_full_res_eq_top hfree hrank
  have hhull : C.sympHull.eRank = 0 := by
    rw [hfree.eRank_sympHull_eq_finrank_symplecticHull, htop, CodingTheory.symplecticHull_top,
      finrank_bot]
  have hds : C.eSympMinDist = 1 := by
    rw [hfree.eSympMinDist_eq_symplecticMinDist_resCode, htop]
    exact top_symplecticMinDist_eq_one hn
  refine ⟨hfree, hrank, hhull, hds, ?_⟩
  rw [ECode.isSympHullOptimal_iff_resCode]
  refine ⟨hfree, by rw [htop, CodingTheory.symplecticHull_top, finrank_bot], fun B hB _ ↦ ?_⟩
  rw [show B = ⊤ from Submodule.eq_top_of_finrank_eq (by rw [hB, htop, finrank_top]), htop]

private theorem fin2_k2_basis_words (M₀ : Matrix (Fin 2) (Fin 4) (ZMod 2))
    (hli : ∀ a : Fin 2 → ZMod 2, a ᵥ* M₀ = 0 → a = 0) :
    let u := vecMulToWord 2 M₀ ![1, 0]; let v := vecMulToWord 2 M₀ ![0, 1]
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  have ha_inj := vecMulToWord_injective 2 M₀ hli
  have hzero : vecMulToWord 2 M₀ 0 = 0 := by simp [vecMulToWord]
  exact ⟨fun h0 ↦ one_ne_zero (congrFun (ha_inj (h0.trans hzero.symm)) 0),
    fun h0 ↦ one_ne_zero (congrFun (ha_inj (h0.trans hzero.symm)) 1),
    fun h ↦ one_ne_zero (congrFun (ha_inj h) 0)⟩

private def row4 {k : ℕ} (M₀ : Matrix (Fin k) (Fin 4) (ZMod 2)) (r : Fin k) : Vec4 :=
  (z2b (M₀ r 0), z2b (M₀ r 1), z2b (M₀ r 2), z2b (M₀ r 3))

private theorem toVec4_vecMul_row0 (M₀ : Matrix (Fin 2) (Fin 4) (ZMod 2)) :
    toVec4 (vecMulToWord 2 M₀ ![1, 0]) = row4 M₀ 0 := by
  rw [toVec4_vecMulToWord]; simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, row4]

private theorem toVec4_vecMul_row1 (M₀ : Matrix (Fin 2) (Fin 4) (ZMod 2)) :
    toVec4 (vecMulToWord 2 M₀ ![0, 1]) = row4 M₀ 1 := by
  rw [toVec4_vecMulToWord]; simp [Matrix.vecMul_eq_sum, Fin.sum_univ_two, row4]

private theorem fin2_k2_spec_helper (M₀ : Matrix (Fin 2) (Fin 4) (ZMod 2))
    (hli : ∀ a : Fin 2 → ZMod 2, a ᵥ* M₀ = 0 → a = 0)
    (hsf : sympForm4 (row4 M₀ 0) (row4 M₀ 1) = true) :
    let C := binCode 2 M₀
    C.IsFree ∧ C.eRank = 2 ∧ C.sympHull.eRank = 0 ∧ C.eSympMinDist = 1 ∧
      C.IsSympHullOptimal 0 := by
  intro C
  obtain ⟨hfree, hrank, hdim, hmem, _⟩ := resCode_equiv_fin_of_vecMul 2 M₀ hli
  change C.IsFree at hfree; change C.eRank = 2 at hrank
  change Module.finrank (ZMod 2) C.resCode = 2 at hdim
  obtain ⟨hu0, hv0, huv⟩ := fin2_k2_basis_words M₀ hli
  have hform : TauCeti.symplecticForm (vecMulToWord 2 M₀ ![1, 0])
      (vecMulToWord 2 M₀ ![0, 1]) ≠ 0 := fun h0 ↦ by
    rw [sympForm_eq_zero_iff_sympForm4, toVec4_vecMul_row0, toVec4_vecMul_row1, hsf] at h0
    exact Bool.noConfusion h0
  have hhull_res : Module.finrank (ZMod 2) (TauCeti.symplecticHull C.resCode) = 0 := by
    rw [finrank_symplecticHull_of_dim_two ((hmem _).mpr ⟨![1, 0], rfl⟩)
        ((hmem _).mpr ⟨![0, 1], rfl⟩) hu0 hv0 huv hdim,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hform h)]
  have hhull : C.sympHull.eRank = 0 := by rwa [hfree.eRank_sympHull_eq_finrank_symplecticHull]
  have hds : C.eSympMinDist = 1 := by
    have h1 : C.eSympMinDist ≤ 1 := by
      rw [hfree.eSympMinDist_eq_symplecticMinDist_resCode]
      exact k2_l0_symplecticMinDist_le_one hdim hhull_res
    have h2 : 0 < C.eSympMinDist := ECode.eSympMinDist_pos_iff.mpr fun hbot ↦ by
      rw [hbot, ECode.eRank_bot] at hrank; omega
    omega
  refine ⟨hfree, hrank, hhull, hds, ?_⟩
  rw [ECode.isSympHullOptimal_iff_resCode]
  refine ⟨hfree, hhull_res, fun B hBdim hBhull ↦ ?_⟩
  rw [hdim] at hBdim; rw [← hfree.eSympMinDist_eq_symplecticMinDist_resCode, hds]
  exact k2_l0_symplecticMinDist_le_one hBdim hBhull

private theorem fin2_k2_l2_spec_helper (M₀ : Matrix (Fin 2) (Fin 4) (ZMod 2))
    (hli : ∀ a : Fin 2 → ZMod 2, a ᵥ* M₀ = 0 → a = 0)
    (hdec : sympForm4 (row4 M₀ 0) (row4 M₀ 1) = false ∧
      ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
        2 ≤ sympWt4 (z2b ((a ᵥ* M₀) 0), z2b ((a ᵥ* M₀) 1),
          z2b ((a ᵥ* M₀) 2), z2b ((a ᵥ* M₀) 3))) :
    let C := binCode 2 M₀
    C.IsFree ∧ C.eRank = 2 ∧ C.sympHull.eRank = 2 ∧ C.eSympMinDist = 2 ∧
      C.IsSympHullOptimal 2 := by
  intro C
  obtain ⟨hfree, hrank, hdim, hmem, _⟩ := resCode_equiv_fin_of_vecMul 2 M₀ hli
  change C.IsFree at hfree; change C.eRank = 2 at hrank
  change Module.finrank (ZMod 2) C.resCode = 2 at hdim
  obtain ⟨hu0, hv0, huv⟩ := fin2_k2_basis_words M₀ hli
  have hform : TauCeti.symplecticForm (vecMulToWord 2 M₀ ![1, 0])
      (vecMulToWord 2 M₀ ![0, 1]) = 0 := by
    rw [sympForm_eq_zero_iff_sympForm4, toVec4_vecMul_row0, toVec4_vecMul_row1]; exact hdec.1
  have hhull_res : Module.finrank (ZMod 2) (TauCeti.symplecticHull C.resCode) = 2 := by
    rw [finrank_symplecticHull_of_dim_two ((hmem _).mpr ⟨![1, 0], rfl⟩)
        ((hmem _).mpr ⟨![0, 1], rfl⟩) hu0 hv0 huv hdim,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hform)]
  have hhull : C.sympHull.eRank = 2 := by rwa [hfree.eRank_sympHull_eq_finrank_symplecticHull]
  have hds : C.eSympMinDist = 2 := by
    have hle : C.eSympMinDist ≤ 2 := by simpa using C.eSympMinDist_le_card
    have hge : 2 ≤ C.eSympMinDist := by
      rw [hfree.eSympMinDist_eq_symplecticMinDist_resCode,
        CodingTheory.le_symplecticMinDist_iff (fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega)]
      intro x hx hx0; obtain ⟨a, rfl⟩ := (hmem x).mp hx
      rw [symplecticWeight_eq_sympWt4, toVec4_vecMulToWord]
      exact hdec.2 a (by rintro rfl; apply hx0; simp [vecMulToWord])
    omega
  refine ⟨hfree, hrank, hhull, hds, ?_⟩
  rw [ECode.isSympHullOptimal_def]; refine ⟨hfree, hhull, fun D _ _ _ ↦ ?_⟩
  rw [hds]; simpa using D.eSympMinDist_le_card

private theorem fin2_k3_spec_helper (M₀ : Matrix (Fin 3) (Fin 4) (ZMod 2))
    (hli : ∀ a : Fin 3 → ZMod 2, a ᵥ* M₀ = 0 → a = 0) :
    let C := binCode 2 M₀
    C.IsFree ∧ C.eRank = 3 ∧ C.sympHull.eRank = 1 ∧ C.eSympMinDist = 1 ∧
      C.IsSympHullOptimal 1 := by
  intro C
  obtain ⟨hfree, hrank, hdim, _, _⟩ := resCode_equiv_fin_of_vecMul 2 M₀ hli
  change C.IsFree at hfree; change C.eRank = 3 at hrank
  change Module.finrank (ZMod 2) C.resCode = 3 at hdim
  obtain ⟨hhull_res, hds_res⟩ := finrank_symplecticHull_of_fin2_dim_three hdim
  have hhull : C.sympHull.eRank = 1 := by rwa [hfree.eRank_sympHull_eq_finrank_symplecticHull]
  have hds : C.eSympMinDist = 1 := by rwa [hfree.eSympMinDist_eq_symplecticMinDist_resCode]
  refine ⟨hfree, hrank, hhull, hds, ?_⟩
  rw [ECode.isSympHullOptimal_iff_resCode]; refine ⟨hfree, hhull_res, fun B hBdim _ ↦ ?_⟩
  rw [hdim] at hBdim; rw [hds_res, (finrank_symplecticHull_of_fin2_dim_three hBdim).2]

private theorem fin_k1_spec_helper (n : ℕ) (M₀ : Matrix (Fin 1) (Fin (n + n)) (ZMod 2))
    (hli : ∀ a : Fin 1 → ZMod 2, a ᵥ* M₀ = 0 → a = 0)
    (hwt : TauCeti.symplecticWeight (vecMulToWord n M₀ ![1]) = n) :
    let C := binCode n M₀
    C.IsFree ∧ C.eRank = 1 ∧ C.sympHull.eRank = 1 ∧ C.eSympMinDist = n ∧
      C.IsSympHullOptimal 1 := by
  intro C
  obtain ⟨hfree, hrank, hdim, hmem, _⟩ := resCode_equiv_fin_of_vecMul n M₀ hli
  change C.IsFree at hfree; change C.eRank = 1 at hrank
  change Module.finrank (ZMod 2) C.resCode = 1 at hdim
  have hhull : C.sympHull.eRank = 1 := by
    rw [hfree.eRank_sympHull_eq_finrank_symplecticHull]
    exact finrank_symplecticHull_of_dim_one hdim
  have hu0 : vecMulToWord n M₀ ![1] ≠ 0 := fun h0 ↦ by
    have hzero : vecMulToWord n M₀ 0 = 0 := by simp [vecMulToWord]
    exact one_ne_zero (congrFun (vecMulToWord_injective n M₀ hli (h0.trans hzero.symm)) 0)
  have hds : C.eSympMinDist = n := by
    rw [hfree.eSympMinDist_eq_symplecticMinDist_resCode,
      symplecticMinDist_of_dim_one ((hmem _).mpr ⟨![1], rfl⟩) hu0 hdim, hwt]
  refine ⟨hfree, hrank, hhull, hds, ?_⟩
  rw [ECode.isSympHullOptimal_def]; refine ⟨hfree, hhull, fun D _ _ _ ↦ ?_⟩
  rw [hds]; simpa using D.eSympMinDist_le_card

private theorem fin1_k1_wt (M₀ : Matrix (Fin 1) (Fin 2) (ZMod 2)) (h1 : M₀ 0 0 = 1) :
    TauCeti.symplecticWeight (vecMulToWord 1 M₀ ![1]) = 1 := by
  have h0 : finSumFinEquiv (m := 1) (n := 1) (.inl 0) = 0 := by decide
  have hvm : ![1] ᵥ* M₀ = M₀ 0 := by rw [Matrix.vecMul_eq_sum, Fin.sum_univ_one]; simp
  rw [TauCeti.symplecticWeight_def, hammingNorm, Finset.card_filter, Fin.sum_univ_one]
  simp [vecMulToWord, CodingTheory.sumProdEquiv_symm_apply, hvm, h0, h1]

private theorem fin2_k1_wt (M₀ : Matrix (Fin 1) (Fin 4) (ZMod 2))
    (hwt : sympWt4 (row4 M₀ 0) = 2) :
    TauCeti.symplecticWeight (vecMulToWord 2 M₀ ![1]) = 2 := by
  have hr : toVec4 (vecMulToWord 2 M₀ ![1]) = row4 M₀ 0 := by
    rw [toVec4_vecMulToWord, Matrix.vecMul_eq_sum, Fin.sum_univ_one]; simp [row4]
  rwa [symplecticWeight_eq_sympWt4, hr]

/-- Parameter and `l_0`-optimality verification for `l0Code1` (`[2, 2]`, `l = 0`, `d_s = 1`). -/
theorem l0Code1_spec : l0Code1.IsFree ∧ l0Code1.eRank = 2 ∧ l0Code1.sympHull.eRank = 0 ∧
    l0Code1.eSympMinDist = 1 ∧ l0Code1.IsSympHullOptimal 0 := by
  rw [l0Code1_eq]; exact full_l0_spec_helper 1 (by decide) l0M0_1 l0M0_1_li
/-- Parameter and `l_0`-optimality verification for `l0Code2` (`[4, 2]`, `l = 0`, `d_s = 1`). -/
theorem l0Code2_spec : l0Code2.IsFree ∧ l0Code2.eRank = 2 ∧ l0Code2.sympHull.eRank = 0 ∧
    l0Code2.eSympMinDist = 1 ∧ l0Code2.IsSympHullOptimal 0 := by
  rw [l0Code2_eq]; exact fin2_k2_spec_helper l0M0_2 l0M0_2_li (by decide)
/-- Parameter and `l_0`-optimality verification for `l0Code3` (`[4, 2]`, `l = 0`, `d_s = 1`). -/
theorem l0Code3_spec : l0Code3.IsFree ∧ l0Code3.eRank = 2 ∧ l0Code3.sympHull.eRank = 0 ∧
    l0Code3.eSympMinDist = 1 ∧ l0Code3.IsSympHullOptimal 0 := by
  rw [l0Code3_eq]; exact fin2_k2_spec_helper l0M0_3 l0M0_3_li (by decide)
/-- Parameter and `l_0`-optimality verification for `l0Code4` (`[4, 2]`, `l = 0`, `d_s = 1`). -/
theorem l0Code4_spec : l0Code4.IsFree ∧ l0Code4.eRank = 2 ∧ l0Code4.sympHull.eRank = 0 ∧
    l0Code4.eSympMinDist = 1 ∧ l0Code4.IsSympHullOptimal 0 := by
  rw [l0Code4_eq]; exact fin2_k2_spec_helper l0M0_4 l0M0_4_li (by decide)
/-- Parameter and `l_0`-optimality verification for `l0Code5` (`[4, 2]`, `l = 0`, `d_s = 1`). -/
theorem l0Code5_spec : l0Code5.IsFree ∧ l0Code5.eRank = 2 ∧ l0Code5.sympHull.eRank = 0 ∧
    l0Code5.eSympMinDist = 1 ∧ l0Code5.IsSympHullOptimal 0 := by
  rw [l0Code5_eq]; exact fin2_k2_spec_helper l0M0_5 l0M0_5_li (by decide)
/-- Parameter and `l_0`-optimality verification for `l0Code6` (`[4, 2]`, `l = 0`, `d_s = 1`). -/
theorem l0Code6_spec : l0Code6.IsFree ∧ l0Code6.eRank = 2 ∧ l0Code6.sympHull.eRank = 0 ∧
    l0Code6.eSympMinDist = 1 ∧ l0Code6.IsSympHullOptimal 0 := by
  rw [l0Code6_eq]; exact fin2_k2_spec_helper l0M0_6 l0M0_6_li (by decide)
/-- Parameter and `l_0`-optimality verification for `l0Code7` (`[4, 4]`, `l = 0`, `d_s = 1`). -/
theorem l0Code7_spec : l0Code7.IsFree ∧ l0Code7.eRank = 4 ∧ l0Code7.sympHull.eRank = 0 ∧
    l0Code7.eSympMinDist = 1 ∧ l0Code7.IsSympHullOptimal 0 := by
  rw [l0Code7_eq]; exact full_l0_spec_helper 2 (by decide) l0M0_7 l0M0_7_li
/-- Parameter and `l_1`-optimality verification for `l1Code1` (`[2, 1]`, `l = 1`, `d_s = 1`). -/
theorem l1Code1_spec : l1Code1.IsFree ∧ l1Code1.eRank = 1 ∧ l1Code1.sympHull.eRank = 1 ∧
    l1Code1.eSympMinDist = 1 ∧ l1Code1.IsSympHullOptimal 1 := by
  rw [l1Code1_eq]; exact fin_k1_spec_helper 1 l1M0_1 l1M0_1_li (fin1_k1_wt l1M0_1 (by decide))
/-- Parameter and `l_1`-optimality verification for `l1Code2` (`[2, 1]`, `l = 1`, `d_s = 1`). -/
theorem l1Code2_spec : l1Code2.IsFree ∧ l1Code2.eRank = 1 ∧ l1Code2.sympHull.eRank = 1 ∧
    l1Code2.eSympMinDist = 1 ∧ l1Code2.IsSympHullOptimal 1 := by
  rw [l1Code2_eq]; exact fin_k1_spec_helper 1 l1M0_2 l1M0_2_li (fin1_k1_wt l1M0_2 (by decide))
/-- Parameter and `l_1`-optimality verification for `l1Code3` (`[4, 1]`, `l = 1`, `d_s = 2`). -/
theorem l1Code3_spec : l1Code3.IsFree ∧ l1Code3.eRank = 1 ∧ l1Code3.sympHull.eRank = 1 ∧
    l1Code3.eSympMinDist = 2 ∧ l1Code3.IsSympHullOptimal 1 := by
  rw [l1Code3_eq]; exact fin_k1_spec_helper 2 l1M0_3 l1M0_3_li (fin2_k1_wt l1M0_3 (by decide))
/-- Parameter and `l_1`-optimality verification for `l1Code4` (`[4, 1]`, `l = 1`, `d_s = 2`). -/
theorem l1Code4_spec : l1Code4.IsFree ∧ l1Code4.eRank = 1 ∧ l1Code4.sympHull.eRank = 1 ∧
    l1Code4.eSympMinDist = 2 ∧ l1Code4.IsSympHullOptimal 1 := by
  rw [l1Code4_eq]; exact fin_k1_spec_helper 2 l1M0_4 l1M0_4_li (fin2_k1_wt l1M0_4 (by decide))
/-- Parameter and `l_1`-optimality verification for `l1Code5` (`[4, 1]`, `l = 1`, `d_s = 2`). -/
theorem l1Code5_spec : l1Code5.IsFree ∧ l1Code5.eRank = 1 ∧ l1Code5.sympHull.eRank = 1 ∧
    l1Code5.eSympMinDist = 2 ∧ l1Code5.IsSympHullOptimal 1 := by
  rw [l1Code5_eq]; exact fin_k1_spec_helper 2 l1M0_5 l1M0_5_li (fin2_k1_wt l1M0_5 (by decide))
/-- Parameter and `l_1`-optimality verification for `l1Code6` (`[4, 3]`, `l = 1`, `d_s = 1`). -/
theorem l1Code6_spec : l1Code6.IsFree ∧ l1Code6.eRank = 3 ∧ l1Code6.sympHull.eRank = 1 ∧
    l1Code6.eSympMinDist = 1 ∧ l1Code6.IsSympHullOptimal 1 := by
  rw [l1Code6_eq]; exact fin2_k3_spec_helper l1M0_6 l1M0_6_li
/-- Parameter and `l_1`-optimality verification for `l1Code7` (`[4, 3]`, `l = 1`, `d_s = 1`). -/
theorem l1Code7_spec : l1Code7.IsFree ∧ l1Code7.eRank = 3 ∧ l1Code7.sympHull.eRank = 1 ∧
    l1Code7.eSympMinDist = 1 ∧ l1Code7.IsSympHullOptimal 1 := by
  rw [l1Code7_eq]; exact fin2_k3_spec_helper l1M0_7 l1M0_7_li
/-- Parameter and `l_1`-optimality verification for `l1Code8` (`[4, 3]`, `l = 1`, `d_s = 1`). -/
theorem l1Code8_spec : l1Code8.IsFree ∧ l1Code8.eRank = 3 ∧ l1Code8.sympHull.eRank = 1 ∧
    l1Code8.eSympMinDist = 1 ∧ l1Code8.IsSympHullOptimal 1 := by
  rw [l1Code8_eq]; exact fin2_k3_spec_helper l1M0_8 l1M0_8_li
/-- Parameter and `l_1`-optimality verification for `l1Code9` (`[4, 3]`, `l = 1`, `d_s = 1`). -/
theorem l1Code9_spec : l1Code9.IsFree ∧ l1Code9.eRank = 3 ∧ l1Code9.sympHull.eRank = 1 ∧
    l1Code9.eSympMinDist = 1 ∧ l1Code9.IsSympHullOptimal 1 := by
  rw [l1Code9_eq]; exact fin2_k3_spec_helper l1M0_9 l1M0_9_li
/-- Parameter and `l_2`-optimality verification for `l2Code1` (`[4, 2]`, `l = 2`, `d_s = 2`). -/
theorem l2Code1_spec : l2Code1.IsFree ∧ l2Code1.eRank = 2 ∧ l2Code1.sympHull.eRank = 2 ∧
    l2Code1.eSympMinDist = 2 ∧ l2Code1.IsSympHullOptimal 2 := by
  rw [l2Code1_eq]; exact fin2_k2_l2_spec_helper l2M0_1 l2M0_1_li (by decide)
/-- Parameter and `l_2`-optimality verification for `l2Code2` (`[4, 2]`, `l = 2`, `d_s = 2`). -/
theorem l2Code2_spec : l2Code2.IsFree ∧ l2Code2.eRank = 2 ∧ l2Code2.sympHull.eRank = 2 ∧
    l2Code2.eSympMinDist = 2 ∧ l2Code2.IsSympHullOptimal 2 := by
  rw [l2Code2_eq]; exact fin2_k2_l2_spec_helper l2M0_2 l2M0_2_li (by decide)

/-! ### 5. Pairwise permutation-inequivalence within each family -/

private theorem not_perm_of_count_ne {n k₁ k₂ : ℕ} (w : ℕ) {C D : ECode (Fin n)}
    {M₁ : Matrix (Fin k₁) (Fin (n + n)) (ZMod 2)}
    {M₂ : Matrix (Fin k₂) (Fin (n + n)) (ZMod 2)}
    (hC : C = binCode n M₁) (hD : D = binCode n M₂)
    (hli₁ : ∀ a : Fin k₁ → ZMod 2, a ᵥ* M₁ = 0 → a = 0)
    (hli₂ : ∀ a : Fin k₂ → ZMod 2, a ᵥ* M₂ = 0 → a = 0)
    (hne : (Finset.univ.filter fun a : Fin k₁ → ZMod 2 ↦ hammingNorm (a ᵥ* M₁) = w).card ≠
      (Finset.univ.filter fun a : Fin k₂ → ZMod 2 ↦ hammingNorm (a ᵥ* M₂) = w).card) :
    ¬ C.IsPermEquiv D := by
  intro hCD
  have h1 := binHammingCount_eq_of_isPermEquiv hCD w
  rw [hC, (resCode_equiv_fin_of_vecMul n M₁ hli₁).2.2.2.2 w] at h1
  rw [hD, (resCode_equiv_fin_of_vecMul n M₂ hli₂).2.2.2.2 w] at h1
  exact hne h1

private theorem np_r {ι κ : Type*} {C : ECode ι} {D : ECode κ} {a b : ℕ}
    (hC : C.eRank = a) (hD : D.eRank = b) (hab : a ≠ b := by decide) :
    ¬ C.IsPermEquiv D := fun h ↦ hab (hC ▸ hD ▸ h.eRank_eq)

private theorem not_perm_fin12 (C : ECode (Fin 1)) (D : ECode (Fin 2)) :
    ¬ C.IsPermEquiv D :=
  not_isPermEquiv_of_card_ne (by decide) C D

/-- All `7` `l_0`-optimal codes are pairwise permutation-inequivalent. -/
theorem l0Codes_pairwise_not_isPermEquiv :
    (¬ l0Code1.IsPermEquiv l0Code2 ∧ ¬ l0Code1.IsPermEquiv l0Code3 ∧
     ¬ l0Code1.IsPermEquiv l0Code4 ∧ ¬ l0Code1.IsPermEquiv l0Code5 ∧
     ¬ l0Code1.IsPermEquiv l0Code6 ∧ ¬ l0Code1.IsPermEquiv l0Code7) ∧
    (¬ l0Code2.IsPermEquiv l0Code3 ∧ ¬ l0Code2.IsPermEquiv l0Code4 ∧
     ¬ l0Code2.IsPermEquiv l0Code5 ∧ ¬ l0Code2.IsPermEquiv l0Code6 ∧
     ¬ l0Code2.IsPermEquiv l0Code7) ∧
    (¬ l0Code3.IsPermEquiv l0Code4 ∧ ¬ l0Code3.IsPermEquiv l0Code5 ∧
     ¬ l0Code3.IsPermEquiv l0Code6 ∧ ¬ l0Code3.IsPermEquiv l0Code7) ∧
    (¬ l0Code4.IsPermEquiv l0Code5 ∧ ¬ l0Code4.IsPermEquiv l0Code6 ∧
     ¬ l0Code4.IsPermEquiv l0Code7) ∧
    (¬ l0Code5.IsPermEquiv l0Code6 ∧ ¬ l0Code5.IsPermEquiv l0Code7) ∧
    (¬ l0Code6.IsPermEquiv l0Code7) :=
  ⟨⟨not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _,
    not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _⟩,
   ⟨not_perm_of_count_ne 1 l0Code2_eq l0Code3_eq l0M0_2_li l0M0_3_li (by decide),
    not_perm_of_count_ne 1 l0Code2_eq l0Code4_eq l0M0_2_li l0M0_4_li (by decide),
    not_perm_of_count_ne 1 l0Code2_eq l0Code5_eq l0M0_2_li l0M0_5_li (by decide),
    not_perm_of_count_ne 1 l0Code2_eq l0Code6_eq l0M0_2_li l0M0_6_li (by decide),
    np_r l0Code2_spec.2.1 l0Code7_spec.2.1⟩,
   ⟨not_perm_of_count_ne 1 l0Code3_eq l0Code4_eq l0M0_3_li l0M0_4_li (by decide),
    not_perm_of_count_ne 3 l0Code3_eq l0Code5_eq l0M0_3_li l0M0_5_li (by decide),
    not_perm_of_count_ne 1 l0Code3_eq l0Code6_eq l0M0_3_li l0M0_6_li (by decide),
    np_r l0Code3_spec.2.1 l0Code7_spec.2.1⟩,
   ⟨not_perm_of_count_ne 1 l0Code4_eq l0Code5_eq l0M0_4_li l0M0_5_li (by decide),
    not_perm_of_count_ne 2 l0Code4_eq l0Code6_eq l0M0_4_li l0M0_6_li (by decide),
    np_r l0Code4_spec.2.1 l0Code7_spec.2.1⟩,
   ⟨not_perm_of_count_ne 1 l0Code5_eq l0Code6_eq l0M0_5_li l0M0_6_li (by decide),
    np_r l0Code5_spec.2.1 l0Code7_spec.2.1⟩,
   np_r l0Code6_spec.2.1 l0Code7_spec.2.1⟩

/-- All `9` `l_1`-optimal codes are pairwise permutation-inequivalent. -/
theorem l1Codes_pairwise_not_isPermEquiv :
    (¬ l1Code1.IsPermEquiv l1Code2 ∧ ¬ l1Code1.IsPermEquiv l1Code3 ∧
     ¬ l1Code1.IsPermEquiv l1Code4 ∧ ¬ l1Code1.IsPermEquiv l1Code5 ∧
     ¬ l1Code1.IsPermEquiv l1Code6 ∧ ¬ l1Code1.IsPermEquiv l1Code7 ∧
     ¬ l1Code1.IsPermEquiv l1Code8 ∧ ¬ l1Code1.IsPermEquiv l1Code9) ∧
    (¬ l1Code2.IsPermEquiv l1Code3 ∧ ¬ l1Code2.IsPermEquiv l1Code4 ∧
     ¬ l1Code2.IsPermEquiv l1Code5 ∧ ¬ l1Code2.IsPermEquiv l1Code6 ∧
     ¬ l1Code2.IsPermEquiv l1Code7 ∧ ¬ l1Code2.IsPermEquiv l1Code8 ∧
     ¬ l1Code2.IsPermEquiv l1Code9) ∧
    (¬ l1Code3.IsPermEquiv l1Code4 ∧ ¬ l1Code3.IsPermEquiv l1Code5 ∧
     ¬ l1Code3.IsPermEquiv l1Code6 ∧ ¬ l1Code3.IsPermEquiv l1Code7 ∧
     ¬ l1Code3.IsPermEquiv l1Code8 ∧ ¬ l1Code3.IsPermEquiv l1Code9) ∧
    (¬ l1Code4.IsPermEquiv l1Code5 ∧ ¬ l1Code4.IsPermEquiv l1Code6 ∧
     ¬ l1Code4.IsPermEquiv l1Code7 ∧ ¬ l1Code4.IsPermEquiv l1Code8 ∧
     ¬ l1Code4.IsPermEquiv l1Code9) ∧
    (¬ l1Code5.IsPermEquiv l1Code6 ∧ ¬ l1Code5.IsPermEquiv l1Code7 ∧
     ¬ l1Code5.IsPermEquiv l1Code8 ∧ ¬ l1Code5.IsPermEquiv l1Code9) ∧
    (¬ l1Code6.IsPermEquiv l1Code7 ∧ ¬ l1Code6.IsPermEquiv l1Code8 ∧
     ¬ l1Code6.IsPermEquiv l1Code9) ∧
    (¬ l1Code7.IsPermEquiv l1Code8 ∧ ¬ l1Code7.IsPermEquiv l1Code9) ∧
    (¬ l1Code8.IsPermEquiv l1Code9) :=
  ⟨⟨not_perm_of_count_ne 1 l1Code1_eq l1Code2_eq l1M0_1_li l1M0_2_li (by decide),
    not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _,
    not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _⟩,
   ⟨not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _,
    not_perm_fin12 _ _, not_perm_fin12 _ _, not_perm_fin12 _ _⟩,
   ⟨not_perm_of_count_ne 3 l1Code3_eq l1Code4_eq l1M0_3_li l1M0_4_li (by decide),
    not_perm_of_count_ne 3 l1Code3_eq l1Code5_eq l1M0_3_li l1M0_5_li (by decide),
    np_r l1Code3_spec.2.1 l1Code6_spec.2.1, np_r l1Code3_spec.2.1 l1Code7_spec.2.1,
    np_r l1Code3_spec.2.1 l1Code8_spec.2.1, np_r l1Code3_spec.2.1 l1Code9_spec.2.1⟩,
   ⟨not_perm_of_count_ne 2 l1Code4_eq l1Code5_eq l1M0_4_li l1M0_5_li (by decide),
    np_r l1Code4_spec.2.1 l1Code6_spec.2.1, np_r l1Code4_spec.2.1 l1Code7_spec.2.1,
    np_r l1Code4_spec.2.1 l1Code8_spec.2.1, np_r l1Code4_spec.2.1 l1Code9_spec.2.1⟩,
   ⟨np_r l1Code5_spec.2.1 l1Code6_spec.2.1, np_r l1Code5_spec.2.1 l1Code7_spec.2.1,
    np_r l1Code5_spec.2.1 l1Code8_spec.2.1, np_r l1Code5_spec.2.1 l1Code9_spec.2.1⟩,
   ⟨not_perm_of_count_ne 1 l1Code6_eq l1Code7_eq l1M0_6_li l1M0_7_li (by decide),
    not_perm_of_count_ne 1 l1Code6_eq l1Code8_eq l1M0_6_li l1M0_8_li (by decide),
    not_perm_of_count_ne 1 l1Code6_eq l1Code9_eq l1M0_6_li l1M0_9_li (by decide)⟩,
   ⟨not_perm_of_count_ne 1 l1Code7_eq l1Code8_eq l1M0_7_li l1M0_8_li (by decide),
    not_perm_of_count_ne 1 l1Code7_eq l1Code9_eq l1M0_7_li l1M0_9_li (by decide)⟩,
   not_perm_of_count_ne 1 l1Code8_eq l1Code9_eq l1M0_8_li l1M0_9_li (by decide)⟩

/-- The `2` `l_2`-optimal codes are permutation-inequivalent. -/
theorem l2Codes_not_isPermEquiv : ¬ l2Code1.IsPermEquiv l2Code2 :=
  not_perm_of_count_ne 2 l2Code1_eq l2Code2_eq l2M0_1_li l2M0_2_li (by decide)

/-! ### 6. Exhaustive completeness for lengths up to 4 -/

private theorem fin1_k1_classify {C : ECode (Fin 1)} (hfree : C.IsFree) (hrank : C.eRank = 1) :
    C.IsPermEquiv l1Code1 ∨ C.IsPermEquiv l1Code2 := by
  have hdim : Module.finrank (ZMod 2) C.resCode = 1 := by
    rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim]
  obtain ⟨u, _, hu0, hCspan⟩ := exists_span_singleton_of_finrank_eq_one hdim
  have h0 : finSumFinEquiv (m := 1) (n := 1) (.inl 0) = 0 := by decide
  have h1 : finSumFinEquiv (m := 1) (n := 1) (.inr 0) = 1 := by decide
  have hmap : ∀ (e : Equiv.Perm (Fin 1 ⊕ Fin 1)) {R : ECode (Fin 1)}
      {M₀ : Matrix (Fin 1) (Fin 2) (ZMod 2)}, R.IsFree → R.eRank = 1 →
      (∀ a : Fin 1 → ZMod 2, a ᵥ* M₀ = 0 → a = 0) → R = binCode 1 M₀ →
      sympPermMap (ZMod 2) e u = vecMulToWord 1 M₀ ![1] → C.IsPermEquiv R := by
    intro e R M₀ hR hRr hli hReq heu
    refine (thm5_isPermEquiv_iff_resCode_map hfree hR).mpr ⟨e, (Submodule.eq_of_le_of_finrank_eq
      ?_ ?_).symm⟩
    · rw [hCspan, Submodule.map_span, Set.image_singleton, Submodule.span_le,
        Set.singleton_subset_iff]
      change sympPermMap (ZMod 2) e u ∈ R.resCode
      rw [heu, hReq]; exact (resCode_equiv_fin_of_vecMul 1 M₀ hli).2.2.2.1 _ |>.mpr ⟨![1], rfl⟩
    · rw [LinearEquiv.finrank_map_eq, hdim, ← ECode.resDim_def, ← hR.eRank_eq_resDim, hRr]
  rcases zmod2_eq_zero_or_one' (u.1 0) with ha | ha <;>
    rcases zmod2_eq_zero_or_one' (u.2 0) with hb | hb
  · exact False.elim (hu0 (by ext i <;> fin_cases i <;> simp [ha, hb]))
  · exact Or.inl (hmap (Equiv.swap (.inl 0) (.inr 0)) l1Code1_spec.1 l1Code1_spec.2.1
      l1M0_1_li l1Code1_eq
      (by ext i <;> fin_cases i <;> simp [vecMulToWord, l1M0_1, ha, hb, h0, h1]))
  · exact Or.inl (hmap (Equiv.refl _) l1Code1_spec.1 l1Code1_spec.2.1 l1M0_1_li l1Code1_eq
      (by ext i <;> fin_cases i <;> simp [vecMulToWord, l1M0_1, ha, hb, h0, h1]))
  · exact Or.inr (hmap (Equiv.refl _) l1Code2_spec.1 l1Code2_spec.2.1 l1M0_2_li l1Code2_eq
      (by ext i <;> fin_cases i <;> simp [vecMulToWord, l1M0_2, ha, hb, h0, h1]))

private theorem mem_resCode_k2 {C : ECode (Fin 2)} {M₀ : Matrix (Fin 2) (Fin 4) (ZMod 2)}
    (hC : C = binCode 2 M₀) (hli : ∀ a : Fin 2 → ZMod 2, a ᵥ* M₀ = 0 → a = 0)
    {x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (f : Vec4 → Fin 2 → ZMod 2)
    (p : Vec4 → Bool) (hp : p (toVec4 x) = true)
    (hdec : ∀ a b c d : Bool, p (a, b, c, d) = true →
      (z2b ((f (a, b, c, d) ᵥ* M₀) 0), z2b ((f (a, b, c, d) ᵥ* M₀) 1),
       z2b ((f (a, b, c, d) ᵥ* M₀) 2), z2b ((f (a, b, c, d) ᵥ* M₀) 3)) = (a, b, c, d)) :
    x ∈ C.resCode := by
  rw [hC, (resCode_equiv_fin_of_vecMul 2 M₀ hli).2.2.2.1]
  refine ⟨f (toVec4 x), toVec4_inj ?_⟩
  rcases hv : toVec4 x with ⟨a, b, c, d⟩
  rw [toVec4_vecMulToWord]; exact hdec a b c d (hv ▸ hp)

private theorem inTargetK2L0_mem_resCode (t : Fin 5) (x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))
    (hx : inTargetK2L0 t (toVec4 x) = true) :
    match t with
    | 0 => x ∈ l0Code2.resCode | 1 => x ∈ l0Code3.resCode
    | 2 => x ∈ l0Code4.resCode | 3 => x ∈ l0Code5.resCode
    | 4 => x ∈ l0Code6.resCode := by
  let f : Vec4 → Fin 2 → ZMod 2 := fun v ↦ ![b2z v.1, b2z v.2.1]
  let f2 : Vec4 → Fin 2 → ZMod 2 := fun v ↦ ![b2z v.1, b2z v.2.2.1]
  fin_cases t <;> dsimp only
  · exact mem_resCode_k2 l0Code2_eq l0M0_2_li f2 _ hx (by decide)
  · exact mem_resCode_k2 l0Code3_eq l0M0_3_li f _ hx (by decide)
  · exact mem_resCode_k2 l0Code4_eq l0M0_4_li f _ hx (by decide)
  · exact mem_resCode_k2 l0Code5_eq l0M0_5_li f _ hx (by decide)
  · exact mem_resCode_k2 l0Code6_eq l0M0_6_li f _ hx (by decide)

private theorem inTargetK2L2_mem_resCode (t : Fin 2) (x : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))
    (hx : inTargetK2L2 t (toVec4 x) = true) :
    match t with | 0 => x ∈ l2Code1.resCode | 1 => x ∈ l2Code2.resCode := by
  let f : Vec4 → Fin 2 → ZMod 2 := fun v ↦ ![b2z v.1, b2z v.2.1]
  fin_cases t <;> dsimp only
  · exact mem_resCode_k2 l2Code1_eq l2M0_1_li f _ hx (by decide)
  · exact mem_resCode_k2 l2Code2_eq l2M0_2_li f _ hx (by decide)

private theorem fin2_k1_classify {C : ECode (Fin 2)} (hopt : C.IsSympHullOptimal 1)
    (hrank : C.eRank = 1) :
    C.IsPermEquiv l1Code3 ∨ C.IsPermEquiv l1Code4 ∨ C.IsPermEquiv l1Code5 := by
  have hfree := hopt.isFree
  have hdim : Module.finrank (ZMod 2) C.resCode = 1 := by
    rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim]
  have hge : 2 ≤ C.eSympMinDist := by
    have hle := hopt.eSympMinDist_le l1Code3_spec.1 (by rw [hrank, l1Code3_spec.2.1])
      l1Code3_spec.2.2.1
    rwa [l1Code3_spec.2.2.2.1] at hle
  obtain ⟨u, hu, hu0, hCspan⟩ := exists_span_singleton_of_finrank_eq_one hdim
  have hwt : TauCeti.symplecticWeight u = 2 := by
    have h1 : C.eSympMinDist = TauCeti.symplecticWeight u := by
      rw [hfree.eSympMinDist_eq_symplecticMinDist_resCode, symplecticMinDist_of_dim_one hu hu0 hdim]
    have h2 : TauCeti.symplecticWeight u ≤ 2 := by
      rw [symplecticWeight_eq_sympWt4]; simp only [sympWt4]; split_ifs <;> omega
    omega
  have hbool := forall_vec4_of_allVec4 k1_l1_opt_exhaustive_bool (toVec4 u)
  have hwt4 : (sympWt4 (toVec4 u) == 2) = true :=
    beq_iff_eq.mpr (by rw [← symplecticWeight_eq_sympWt4, hwt])
  simp only [hwt4, Bool.not_true, Bool.false_or, List.any_eq_true] at hbool
  obtain ⟨t, _, k, _, hkt⟩ := hbool
  rw [← toVec4_sympPermMap] at hkt
  have hmap : ∀ {R : ECode (Fin 2)} {M₀ : Matrix (Fin 1) (Fin 4) (ZMod 2)},
      R.IsFree → R.eRank = 1 → (∀ a : Fin 1 → ZMod 2, a ᵥ* M₀ = 0 → a = 0) →
      R = binCode 2 M₀ →
      toVec4 (sympPermMap (ZMod 2) (perm24 k) u) = toVec4 (vecMulToWord 2 M₀ ![1]) →
      C.IsPermEquiv R := fun {R M₀} hR hRr hli hReq heq ↦ by
    refine (thm5_isPermEquiv_iff_resCode_map hfree hR).mpr ⟨perm24 k,
      (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
    · rw [hCspan, Submodule.map_span, Set.image_singleton, Submodule.span_le,
        Set.singleton_subset_iff]
      change sympPermMap (ZMod 2) (perm24 k) u ∈ R.resCode
      rw [toVec4_inj heq, hReq]
      exact (resCode_equiv_fin_of_vecMul 2 M₀ hli).2.2.2.1 _ |>.mpr ⟨![1], rfl⟩
    · rw [LinearEquiv.finrank_map_eq, hdim, ← ECode.resDim_def, ← hR.eRank_eq_resDim, hRr]
  fin_cases t <;> simp only [inTargetK1, beq_iff_eq] at hkt
  · exact Or.inl (hmap l1Code3_spec.1 l1Code3_spec.2.1 l1M0_3_li l1Code3_eq
      (hkt.trans (by rw [toVec4_vecMulToWord]; decide)))
  · exact Or.inr (Or.inl (hmap l1Code4_spec.1 l1Code4_spec.2.1 l1M0_4_li l1Code4_eq
      (hkt.trans (by rw [toVec4_vecMulToWord]; decide))))
  · exact Or.inr (Or.inr (hmap l1Code5_spec.1 l1Code5_spec.2.1 l1M0_5_li l1Code5_eq
      (hkt.trans (by rw [toVec4_vecMulToWord]; decide))))

private def dotLin4 (w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] ZMod 2 where
  toFun x := CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) x ⬝ᵥ
    CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) w
  map_add' _ _ := by rw [map_add, add_dotProduct]
  map_smul' _ _ := by rw [map_smul, smul_dotProduct]; rfl

private theorem finrank_ker_dotLin4 {w : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (hw : w ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (dotLin4 w)) = 3 := by
  have hw' : CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) w ≠ 0 := fun h0 ↦
    hw ((CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i : Fin 2 ⊕ Fin 2, CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) w i ≠ 0 :=
    by_contra fun h ↦ by push Not at h; exact hw' (funext h)
  have hi1 : CodingTheory.sumProdEquiv (ZMod 2) (Fin 2) w i = 1 :=
    (zmod2_eq_zero_or_one' _).resolve_left hi
  have htop : LinearMap.range (dotLin4 w) = ⊤ := by
    rw [eq_top_iff]; intro c _
    refine ⟨c • (CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)).symm (Pi.single i 1), ?_⟩
    rw [map_smul]; simp only [dotLin4, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, single_dotProduct, hi1, smul_eq_mul, mul_one]
  have hsum := LinearMap.finrank_range_add_finrank_ker (dotLin4 w)
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hsum
  have hz2 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2); omega

private theorem fin2_k3_classify {C : ECode (Fin 2)} (hfree : C.IsFree) (hrank : C.eRank = 3) :
    C.IsPermEquiv l1Code6 ∨ C.IsPermEquiv l1Code7 ∨
      C.IsPermEquiv l1Code8 ∨ C.IsPermEquiv l1Code9 := by
  have hdim : Module.finrank (ZMod 2) C.resCode = 3 := by
    rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim]
  have hsum := CodingTheory.finrank_add_finrank_symplecticDual C.resCode
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hdual_dim : Module.finrank (ZMod 2) (TauCeti.symplecticDual C.resCode) = 1 := by omega
  obtain ⟨w, hwD, hw0, _⟩ := exists_span_singleton_of_finrank_eq_one hdual_dim
  let w' : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := (w.2, w.1)
  have hw'0 : w' ≠ 0 := fun h0 ↦ hw0 (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
  have hC_le : C.resCode ≤ LinearMap.ker (dotLin4 w') := fun x hx ↦ by
    rw [LinearMap.mem_ker, dotLin4, LinearMap.coe_mk, AddHom.coe_mk,
      CodingTheory.sumProdEquiv_dotProduct]
    have hsf := TauCeti.mem_symplecticDual.mp hwD x hx
    rw [TauCeti.symplecticForm_apply] at hsf
    change x.1 ⬝ᵥ w.2 + x.2 ⬝ᵥ w.1 = 0; rwa [sub_eq_add_neg, neg_eq_self_zmod2] at hsf
  have hbool := forall_vec4_of_allVec4 k3_l1_exhaustive_bool (toVec4 w')
  simp only [toVec4_ne_zero hw'0, Bool.false_or, List.any_eq_true] at hbool
  obtain ⟨t, _, k, _, hkt⟩ := hbool
  rw [← toVec4_sympPermMap, beq_iff_eq] at hkt
  have htarget : ∀ (w₀ : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) {R : ECode (Fin 2)}
      {M₀ : Matrix (Fin 3) (Fin 4) (ZMod 2)},
      R.IsFree → R.eRank = 3 → (∀ a : Fin 3 → ZMod 2, a ᵥ* M₀ = 0 → a = 0) →
      R = binCode 2 M₀ → (∀ a : Fin 3 → ZMod 2, ∑ x : Fin 2 ⊕ Fin 2,
        (a ᵥ* M₀) (finSumFinEquiv x) * Sum.elim w₀.1 w₀.2 x = 0) →
      toVec4 (sympPermMap (ZMod 2) (perm24 k) w') = toVec4 w₀ → C.IsPermEquiv R := by
    intro w₀ R M₀ hR hRr hli hReq horth hwmap
    have hw₀ : sympPermMap (ZMod 2) (perm24 k) w' = w₀ := toVec4_inj hwmap
    have hw₀0 : w₀ ≠ 0 := fun h0 ↦ hw'0 ((sympPermMap (ZMod 2) (perm24 k)).injective
      ((hw₀.trans h0).trans (map_zero _).symm))
    have hRdim : Module.finrank (ZMod 2) R.resCode = 3 := by
      rwa [← ECode.resDim_def, ← hR.eRank_eq_resDim]
    have hR_le : R.resCode ≤ LinearMap.ker (dotLin4 w₀) := fun y hy ↦ by
      rw [hReq, (resCode_equiv_fin_of_vecMul 2 M₀ hli).2.2.2.1] at hy; obtain ⟨a, rfl⟩ := hy
      rw [LinearMap.mem_ker, dotLin4, LinearMap.coe_mk, AddHom.coe_mk, vecMulToWord,
        LinearEquiv.apply_symm_apply, CodingTheory.sumProdEquiv_apply]; exact horth a
    have hR_eq := Submodule.eq_of_le_of_finrank_eq hR_le (by rw [hRdim, finrank_ker_dotLin4 hw₀0])
    refine (thm5_isPermEquiv_iff_resCode_map hfree hR).mpr ⟨perm24 k,
      (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
    · rw [hR_eq]; rintro y ⟨x, hx, rfl⟩
      have hx0 : dotLin4 w' x = 0 := LinearMap.mem_ker.mp (hC_le hx)
      rw [LinearMap.mem_ker, dotLin4, LinearMap.coe_mk, AddHom.coe_mk, ← hw₀,
        sumProdEquiv_sympPermMap]
      let f := CodingTheory.sumProdEquiv (ZMod 2) (Fin 2)
      have heq := Fintype.sum_equiv (perm24 k).symm (fun c ↦ f x ((perm24 k).symm c) *
        f w' ((perm24 k).symm c)) (fun c ↦ f x c * f w' c) (fun _ ↦ rfl)
      simpa [dotProduct, Function.comp_apply, f] using heq.trans hx0
    · rw [LinearEquiv.finrank_map_eq, hdim, hRdim]
  fin_cases t
  · exact Or.inl (htarget (![1, 1], ![0, 0]) l1Code6_spec.1 l1Code6_spec.2.1
      l1M0_6_li l1Code6_eq (by decide) (hkt.trans (by decide)))
  · exact Or.inr (Or.inl (htarget (![0, 0], ![1, 0]) l1Code7_spec.1 l1Code7_spec.2.1
      l1M0_7_li l1Code7_eq (by decide) (hkt.trans (by decide))))
  · exact Or.inr (Or.inr (Or.inl (htarget (![1, 0], ![1, 1]) l1Code8_spec.1 l1Code8_spec.2.1
      l1M0_8_li l1Code8_eq (by decide) (hkt.trans (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (htarget (![1, 1], ![1, 1]) l1Code9_spec.1 l1Code9_spec.2.1
      l1M0_9_li l1Code9_eq (by decide) (hkt.trans (by decide)))))

private theorem fin2_k2_isPermEquiv_of_resCode_mem {C R : ECode (Fin 2)}
    {u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)} (hC : C.IsFree) (hR : R.IsFree)
    (hCr : C.eRank = 2) (hRr : R.eRank = 2)
    (hCspan : C.resCode = Submodule.span (ZMod 2) {u, v}) (k : Fin 24)
    (huR : sympPermMap (ZMod 2) (perm24 k) u ∈ R.resCode)
    (hvR : sympPermMap (ZMod 2) (perm24 k) v ∈ R.resCode) : C.IsPermEquiv R := by
  refine (thm5_isPermEquiv_iff_resCode_map hC hR).mpr ⟨perm24 k,
    (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [hCspan, Submodule.map_span, Set.image_pair, Submodule.span_le]
    rintro _ (rfl | rfl) <;> assumption
  · rw [LinearEquiv.finrank_map_eq, ← ECode.resDim_def, ← hC.eRank_eq_resDim,
      ← ECode.resDim_def, ← hR.eRank_eq_resDim, hCr, hRr]

private theorem fin2_k2_l0_classify {C : ECode (Fin 2)} (hfree : C.IsFree) (hrank : C.eRank = 2)
    (hhull : C.sympHull.eRank = 0) :
    C.IsPermEquiv l0Code2 ∨ C.IsPermEquiv l0Code3 ∨ C.IsPermEquiv l0Code4 ∨
      C.IsPermEquiv l0Code5 ∨ C.IsPermEquiv l0Code6 := by
  have hdim : Module.finrank (ZMod 2) C.resCode = 2 := by
    rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim]
  obtain ⟨u, v, hu, hv, hu0, hv0, huv, hCspan⟩ := exists_basis_dim_two hdim
  have hh := finrank_symplecticHull_of_dim_two hu hv hu0 hv0 huv hdim
  rw [← hfree.eRank_sympHull_eq_finrank_symplecticHull, hhull] at hh
  have hform : TauCeti.symplecticForm u v ≠ 0 := fun h0 ↦ by
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0))] at hh; omega
  have hsf4 : sympForm4 (toVec4 u) (toVec4 v) = true := Bool.eq_true_of_not_eq_false fun h ↦
    hform ((sympForm_eq_zero_iff_sympForm4 u v).mpr h)
  have hbool := forall_vec4_of_allVec4
    (forall_vec4_of_allVec4 k2_l0_exhaustive_bool (toVec4 u)) (toVec4 v)
  simp only [toVec4_ne_zero hu0, toVec4_ne_zero hv0, toVec4_beq_false huv, hsf4,
    Bool.false_or, Bool.not_true, List.any_eq_true] at hbool
  obtain ⟨t, _, k, _, hkt⟩ := hbool
  rw [Bool.and_eq_true, ← toVec4_sympPermMap, ← toVec4_sympPermMap] at hkt
  have hU := inTargetK2L0_mem_resCode t (sympPermMap (ZMod 2) (perm24 k) u) hkt.1
  have hV := inTargetK2L0_mem_resCode t (sympPermMap (ZMod 2) (perm24 k) v) hkt.2
  let go {R : ECode (Fin 2)} (hR : R.IsFree) (hRr : R.eRank = 2)
      (a : sympPermMap (ZMod 2) (perm24 k) u ∈ R.resCode)
      (b : sympPermMap (ZMod 2) (perm24 k) v ∈ R.resCode) :=
    fin2_k2_isPermEquiv_of_resCode_mem hfree hR hrank hRr hCspan k a b
  fin_cases t
  · exact Or.inl (go l0Code2_spec.1 l0Code2_spec.2.1 hU hV)
  · exact Or.inr (Or.inl (go l0Code3_spec.1 l0Code3_spec.2.1 hU hV))
  · exact Or.inr (Or.inr (Or.inl (go l0Code4_spec.1 l0Code4_spec.2.1 hU hV)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (go l0Code5_spec.1 l0Code5_spec.2.1 hU hV))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (go l0Code6_spec.1 l0Code6_spec.2.1 hU hV))))

private theorem fin2_k2_l2_classify {C : ECode (Fin 2)} (hopt : C.IsSympHullOptimal 2)
    (hrank : C.eRank = 2) :
    C.IsPermEquiv l2Code1 ∨ C.IsPermEquiv l2Code2 := by
  have hfree := hopt.isFree
  have hdim : Module.finrank (ZMod 2) C.resCode = 2 := by
    rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim]
  have hge : 2 ≤ C.eSympMinDist := by
    have hle := hopt.eSympMinDist_le l2Code1_spec.1 (by rw [hrank, l2Code1_spec.2.1])
      l2Code1_spec.2.2.1
    rwa [l2Code1_spec.2.2.2.1] at hle
  obtain ⟨u, v, hu, hv, hu0, hv0, huv, hCspan⟩ := exists_basis_dim_two hdim
  have hh := finrank_symplecticHull_of_dim_two hu hv hu0 hv0 huv hdim
  rw [← hfree.eRank_sympHull_eq_finrank_symplecticHull, hopt.eRank_sympHull_eq] at hh
  have hform : TauCeti.symplecticForm u v = 0 := by
    by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at hh; omega
  have hsf4 : sympForm4 (toVec4 u) (toVec4 v) = false :=
    (sympForm_eq_zero_iff_sympForm4 u v).mp hform
  let m := min (sympWt4 (toVec4 u))
    (min (sympWt4 (toVec4 v)) (sympWt4 (add4 (toVec4 u) (toVec4 v))))
  have hmin : 2 ≤ m := by
    dsimp only [m]; rw [← symplecticWeight_eq_sympWt4, ← symplecticWeight_eq_sympWt4, ← toVec4_add,
      ← symplecticWeight_eq_sympWt4, ← symplecticMinDist_of_dim_two hu hv hu0 hv0 huv hdim,
      ← hfree.eSympMinDist_eq_symplecticMinDist_resCode]; exact hge
  have hbool := forall_vec4_of_allVec4
    (forall_vec4_of_allVec4 k2_l2_exhaustive_bool (toVec4 u)) (toVec4 v)
  have hwt4 : decide (2 ≤ m) = true := decide_eq_true hmin; dsimp only [m] at hwt4
  simp only [toVec4_ne_zero hu0, toVec4_ne_zero hv0, toVec4_beq_false huv, hsf4, hwt4,
    Bool.false_or, Bool.not_true, List.any_eq_true] at hbool
  obtain ⟨t, _, k, _, hkt⟩ := hbool
  rw [Bool.and_eq_true, ← toVec4_sympPermMap, ← toVec4_sympPermMap] at hkt
  have hU := inTargetK2L2_mem_resCode t (sympPermMap (ZMod 2) (perm24 k) u) hkt.1
  have hV := inTargetK2L2_mem_resCode t (sympPermMap (ZMod 2) (perm24 k) v) hkt.2
  fin_cases t
  · exact Or.inl (fin2_k2_isPermEquiv_of_resCode_mem hfree l2Code1_spec.1 hrank l2Code1_spec.2.1
      hCspan k hU hV)
  · exact Or.inr (fin2_k2_isPermEquiv_of_resCode_mem hfree l2Code2_spec.1 hrank l2Code2_spec.2.1
      hCspan k hU hV)

private theorem sympHull_eRank_of_eRank_eq_one {n : ℕ} {C : ECode (Fin n)}
    (hfree : C.IsFree) (hrank : C.eRank = 1) : C.sympHull.eRank = 1 := by
  rw [hfree.eRank_sympHull_eq_finrank_symplecticHull]
  exact finrank_symplecticHull_of_dim_one (by rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim])

private theorem sympHull_eRank_of_fin2_eRank_eq_three {C : ECode (Fin 2)}
    (hfree : C.IsFree) (hrank : C.eRank = 3) : C.sympHull.eRank = 1 := by
  rw [hfree.eRank_sympHull_eq_finrank_symplecticHull]
  exact (finrank_symplecticHull_of_fin2_dim_three
    (by rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim])).1

private theorem sympHull_eRank_of_eRank_eq_full {n : ℕ} {C : ECode (Fin n)}
    (hfree : C.IsFree) (hrank : C.eRank = n + n) : C.sympHull.eRank = 0 := by
  rw [hfree.eRank_sympHull_eq_finrank_symplecticHull, rank_full_res_eq_top hfree hrank,
    CodingTheory.symplecticHull_top, finrank_bot]

private theorem isPermEquiv_of_eRank_eq_full {n : ℕ} {C R : ECode (Fin n)}
    (hC : C.IsFree) (hR : R.IsFree) (hCr : C.eRank = n + n) (hRr : R.eRank = n + n) :
    C.IsPermEquiv R := by
  refine (thm5_isPermEquiv_iff_resCode_map hC hR).mpr ⟨Equiv.refl _, ?_⟩
  simp [rank_full_res_eq_top hC hCr, rank_full_res_eq_top hR hRr]

private theorem fin1_rank_cases {C : ECode (Fin 1)} (hfree : C.IsFree) (hrank : 1 ≤ C.eRank) :
    C.eRank = 1 ∨ C.eRank = 2 := by
  have := eRank_le_two_mul_card hfree; simp at this; omega

private theorem fin2_rank_cases {C : ECode (Fin 2)} (hfree : C.IsFree) (hrank : 1 ≤ C.eRank) :
    C.eRank = 1 ∨ C.eRank = 2 ∨ C.eRank = 3 ∨ C.eRank = 4 := by
  have := eRank_le_two_mul_card hfree; simp at this; omega

/-- Exhaustive classification of all nonzero free `l_0`-optimal codes for lengths up to `4`. -/
theorem classification_l0_optimal_le_four {n : ℕ} (hn : n = 1 ∨ n = 2) {C : ECode (Fin n)}
    (hrank : 1 ≤ C.eRank) (hopt : C.IsSympHullOptimal 0) :
    C.IsPermEquiv l0Code1 ∨ C.IsPermEquiv l0Code2 ∨ C.IsPermEquiv l0Code3 ∨
      C.IsPermEquiv l0Code4 ∨ C.IsPermEquiv l0Code5 ∨ C.IsPermEquiv l0Code6 ∨
      C.IsPermEquiv l0Code7 := by
  have hfree := hopt.isFree; have hhull := hopt.eRank_sympHull_eq
  rcases hn with rfl | rfl
  · rcases fin1_rank_cases hfree hrank with hr1 | hr2
    · exact False.elim (by have := sympHull_eRank_of_eRank_eq_one hfree hr1; omega)
    · exact Or.inl (isPermEquiv_of_eRank_eq_full hfree l0Code1_spec.1 hr2 l0Code1_spec.2.1)
  · rcases fin2_rank_cases hfree hrank with hr1 | hr2 | hr3 | hr4
    · exact False.elim (by have := sympHull_eRank_of_eRank_eq_one hfree hr1; omega)
    · rcases fin2_k2_l0_classify hfree hr2 hhull with h | h | h | h | h <;> tauto
    · exact False.elim (by have := sympHull_eRank_of_fin2_eRank_eq_three hfree hr3; omega)
    · have := isPermEquiv_of_eRank_eq_full hfree l0Code7_spec.1 hr4 l0Code7_spec.2.1; tauto

/-- Exhaustive classification of all nonzero free `l_1`-optimal codes for lengths up to `4`. -/
theorem classification_l1_optimal_le_four {n : ℕ} (hn : n = 1 ∨ n = 2) {C : ECode (Fin n)}
    (hrank : 1 ≤ C.eRank) (hopt : C.IsSympHullOptimal 1) :
    C.IsPermEquiv l1Code1 ∨ C.IsPermEquiv l1Code2 ∨ C.IsPermEquiv l1Code3 ∨
      C.IsPermEquiv l1Code4 ∨ C.IsPermEquiv l1Code5 ∨ C.IsPermEquiv l1Code6 ∨
      C.IsPermEquiv l1Code7 ∨ C.IsPermEquiv l1Code8 ∨ C.IsPermEquiv l1Code9 := by
  have hfree := hopt.isFree; have hhull := hopt.eRank_sympHull_eq
  rcases hn with rfl | rfl
  · rcases fin1_rank_cases hfree hrank with hr1 | hr2
    · rcases fin1_k1_classify hfree hr1 with h | h <;> tauto
    · exact False.elim (by have := sympHull_eRank_of_eRank_eq_full hfree hr2; omega)
  · rcases fin2_rank_cases hfree hrank with hr1 | hr2 | hr3 | hr4
    · rcases fin2_k1_classify hopt hr1 with h | h | h <;> tauto
    · exfalso
      have hdim2 : Module.finrank (ZMod 2) C.resCode = 2 := by
        rwa [← ECode.resDim_def, ← hfree.eRank_eq_resDim]
      obtain ⟨u, v, hu, hv, hu0, hv0, huv, _⟩ := exists_basis_dim_two hdim2
      have hh := finrank_symplecticHull_of_dim_two hu hv hu0 hv0 huv hdim2
      rw [← hfree.eRank_sympHull_eq_finrank_symplecticHull, hhull] at hh; split_ifs at hh; omega
    · right; right; right; right; right; exact fin2_k3_classify hfree hr3
    · exact False.elim (by have := sympHull_eRank_of_eRank_eq_full hfree hr4; omega)

/-- Exhaustive classification of all nonzero free `l_2`-optimal codes for lengths up to `4`. -/
theorem classification_l2_optimal_le_four {n : ℕ} (hn : n = 1 ∨ n = 2) {C : ECode (Fin n)}
    (hrank : 1 ≤ C.eRank) (hopt : C.IsSympHullOptimal 2) :
    C.IsPermEquiv l2Code1 ∨ C.IsPermEquiv l2Code2 := by
  have hfree := hopt.isFree; have hhull := hopt.eRank_sympHull_eq
  rcases hn with rfl | rfl
  · exfalso; have hle := sympHull_eRank_le_card hfree; simp only [Fintype.card_fin] at hle; omega
  · rcases fin2_rank_cases hfree hrank with hr1 | hr2 | hr3 | hr4
    · exact False.elim (by have := sympHull_eRank_of_eRank_eq_one hfree hr1; omega)
    · exact fin2_k2_l2_classify hopt hr2
    · exact False.elim (by have := sympHull_eRank_of_fin2_eRank_eq_three hfree hr3; omega)
    · exact False.elim (by have := sympHull_eRank_of_eRank_eq_full hfree hr4; omega)

/-- Unified classification of all nonzero free `l_i`-optimal `E`-linear codes for lengths up to
`4`: `i ≤ 2`, and `C` is permutation-equivalent to one of the `7` (`i = 0`), `9` (`i = 1`), or
`2` (`i = 2`) pairwise inequivalent optimal codes. -/
theorem optimal_codes_le_four_classification {n i : ℕ} (hn : n = 1 ∨ n = 2)
    {C : ECode (Fin n)} (hrank : 1 ≤ C.eRank) (hopt : C.IsSympHullOptimal i) :
    i ≤ 2 ∧
      (i = 0 → C.IsPermEquiv l0Code1 ∨ C.IsPermEquiv l0Code2 ∨ C.IsPermEquiv l0Code3 ∨
        C.IsPermEquiv l0Code4 ∨ C.IsPermEquiv l0Code5 ∨ C.IsPermEquiv l0Code6 ∨
        C.IsPermEquiv l0Code7) ∧
      (i = 1 → C.IsPermEquiv l1Code1 ∨ C.IsPermEquiv l1Code2 ∨ C.IsPermEquiv l1Code3 ∨
        C.IsPermEquiv l1Code4 ∨ C.IsPermEquiv l1Code5 ∨ C.IsPermEquiv l1Code6 ∨
        C.IsPermEquiv l1Code7 ∨ C.IsPermEquiv l1Code8 ∨ C.IsPermEquiv l1Code9) ∧
      (i = 2 → C.IsPermEquiv l2Code1 ∨ C.IsPermEquiv l2Code2) := by
  have hi_le : i ≤ 2 := by
    have hle := sympHull_eRank_le_card hopt.isFree
    rw [hopt.eRank_sympHull_eq, Fintype.card_fin] at hle; omega
  refine ⟨hi_le, ?_, ?_, ?_⟩
  · rintro rfl; exact classification_l0_optimal_le_four hn hrank hopt
  · rintro rfl; exact classification_l1_optimal_le_four hn hrank hopt
  · rintro rfl; exact classification_l2_optimal_le_four hn hrank hopt

end Papers.arxiv_2601_06609
