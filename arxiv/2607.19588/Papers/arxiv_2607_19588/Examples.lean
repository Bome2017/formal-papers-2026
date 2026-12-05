module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On a function
   related to the Chermak-Delgado measure of a finite group", arXiv:2607.19588,
   https://arxiv.org/abs/2607.19588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19588.Classification
public import Papers.arxiv_2607_19588.Realization
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.Finite.ChermakDelgado.Extremal
import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSix
import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Concrete Examples, Largest Values, and Extraspecial $p$-Group Realization

Formalizes the concrete examples illustrating Theorem 1.1 (`paper.tex:95`), the largest values
$1, 1/4, 1/8, 1/9$ and mixed-exponent example $S_4$ (`paper.tex:109`), and the extraspecial
$p$-group realization remark (`paper.tex:196`) of Marius Tărnăuceanu, *On a function related to the
Chermak-Delgado measure of a finite group* (`arXiv:2607.19588`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_19588.chermakDelgadoRatio_dihedralGroup_four`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_perm_fin_three`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_alternatingGroup_fin_four`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_alternatingGroup_fin_five`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_sl2_zmod_five`: concrete ratios for $D_8$,
  $S_3$, $A_4$, $A_5$, and $\mathrm{SL}(2, 5)$.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_prod_isMulCommutative`,
  `Papers.arxiv_2607_19588.examples_theorem_1_1_prod`: stability under products with finite
  abelian groups.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_ge_one_ninth_mem`,
  `Papers.arxiv_2607_19588.largest_chermakDelgadoRatio_values_realized`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_perm_fin_four`: largest values
  $1, 1/4, 1/8, 1/9$ and $f(S_4) = 1/24 = 1/(2^3 \cdot 3)$.
- `Papers.arxiv_2607_19588.maxChermakDelgadoMeasure_of_isExtraspecialPGroup`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_of_isExtraspecialPGroup`,
  `Papers.arxiv_2607_19588.exists_prod_extraspecial_chermakDelgadoRatio_eq_inv`: formula
  $f(P) = 1 / p^{2n}$ for extraspecial $p$-groups of order $p^{2n+1}$ and product realization.

## Source correspondence

- Section 1, Theorem 1.1 examples (`paper.tex:95`):
  `chermakDelgadoRatio_dihedralGroup_four`, `chermakDelgadoRatio_perm_fin_three`,
  `chermakDelgadoRatio_alternatingGroup_fin_four`, `chermakDelgadoRatio_alternatingGroup_fin_five`,
  `chermakDelgadoRatio_sl2_zmod_five`, `chermakDelgadoRatio_prod_isMulCommutative`,
  `examples_theorem_1_1_prod`.
- Section 1, largest values and $S_4$ remark (`paper.tex:109`):
  `chermakDelgadoRatio_ge_one_ninth_mem`, `largest_chermakDelgadoRatio_values_realized`,
  `chermakDelgadoRatio_perm_fin_four`, `perm_fin_four_mixed_exponents`.
- Section 2, extraspecial $p$-groups remark (`paper.tex:196`):
  `maxChermakDelgadoMeasure_of_isExtraspecialPGroup`,
  `chermakDelgadoRatio_of_isExtraspecialPGroup`,
  `exists_prod_extraspecial_chermakDelgadoRatio_eq_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19588

section Theorem11Examples

/-- The dihedral group $D_8$ (`DihedralGroup 4`) satisfies $f(D_8) = 1 / 4$. -/
theorem chermakDelgadoRatio_dihedralGroup_four :
    chermakDelgadoRatio (DihedralGroup 4) = 1 / 4 :=
  (chermakDelgadoRatio_eq_one_fourth_iff (G := DihedralGroup 4)).mpr
    ⟨TauCeti.dihedralRotations 4, TauCeti.index_dihedralRotations 4,
      IsPGroup.centralizer_dihedralRotations_four⟩

/-- The symmetric group $S_3$ (`Equiv.Perm (Fin 3)`) satisfies $f(S_3) = 1 / 4$. -/
theorem chermakDelgadoRatio_perm_fin_three :
    chermakDelgadoRatio (Equiv.Perm (Fin 3)) = 1 / 4 := by
  rw [chermakDelgadoRatio_def, Group.maxChermakDelgadoMeasure_perm_fin_three,
    Nat.card_perm, Nat.card_fin]
  norm_num

/-- The alternating group $A_4$ (`alternatingGroup (Fin 4)`) satisfies $f(A_4) = 1 / 9$. -/
theorem chermakDelgadoRatio_alternatingGroup_fin_four :
    chermakDelgadoRatio (alternatingGroup (Fin 4)) = 1 / 9 := by
  let V := alternatingGroup.kleinFour (Fin 4)
  have hV_kf : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour (by simp)
  have _ : IsMulCommutative V := hV_kf.isMulCommutative
  have hV_card : Nat.card V = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hA_card : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hV_idx : V.index = 3 := by
    have hmul := V.card_mul_index
    rw [hV_card, hA_card] at hmul
    omega
  have hle : (1 : ℚ) / 9 ≤ chermakDelgadoRatio (alternatingGroup (Fin 4)) := by
    simpa [hV_idx, show (3 : ℚ) ^ 2 = 9 by norm_num] using
      inv_index_sq_le_chermakDelgadoRatio_of_isMulCommutative V
  have hge : chermakDelgadoRatio (alternatingGroup (Fin 4)) ≤ 1 / 9 := by
    by_contra! hgt
    have hss : Group.IsSupersolvable (alternatingGroup (Fin 4)) :=
      isSupersolvable_of_one_ninth_lt_chermakDelgadoRatio hgt
    exact alternatingGroup.isCoatom_normal_or_isCyclic_and_not_isSupersolvable_fin_four.2.2 hss
  exact le_antisymm hge hle

/-- The alternating group $A_5$ (`alternatingGroup (Fin 5)`) satisfies $f(A_5) = 1 / 60$. -/
theorem chermakDelgadoRatio_alternatingGroup_fin_five :
    chermakDelgadoRatio (alternatingGroup (Fin 5)) = 1 / 60 := by
  rw [chermakDelgadoRatio_eq_one_sixtieth_iff]
  have hZ : Subgroup.center (alternatingGroup (Fin 5)) = ⊥ :=
    Group.IsNonabelianSimple.center_eq_bot
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot⟩

/-- The special linear group $\mathrm{SL}(2, 5)$ satisfies $f(\mathrm{SL}(2, 5)) = 1 / 60$. -/
theorem chermakDelgadoRatio_sl2_zmod_five :
    chermakDelgadoRatio (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 1 / 60 := by
  rw [chermakDelgadoRatio_eq_one_sixtieth_iff]
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : NeZero (2 : ZMod 5) :=
    ⟨by simpa using mt (ZMod.natCast_eq_zero_iff 2 5).mp (by decide)⟩
  have _ : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega)
  have hcard : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) = 60 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero, Nat.card_zmod]
    decide
  exact Equiv.Perm.mulEquiv_alternatingGroup_fin_five_of_simple_card_60 hcard

/-- Taking the direct product with any finite abelian group preserves `chermakDelgadoRatio`. -/
theorem chermakDelgadoRatio_prod_isMulCommutative (G A : Type*) [Group G] [Finite G]
    [Group A] [Finite A] [IsMulCommutative A] :
    chermakDelgadoRatio (G × A) = chermakDelgadoRatio G := by
  rw [chermakDelgadoRatio_prod, (chermakDelgadoRatio_eq_one_iff A).mpr inferInstance, mul_one]

/-- Products of $D_8$, $S_3$, $A_4$, $A_5$, and $\mathrm{SL}(2, 5)$ with any finite abelian group
$A$ (in particular with $(|G|, |A|) = 1$) retain the same Chermak–Delgado ratios and satisfy the
structural properties of Theorem 1.1. -/
theorem examples_theorem_1_1_prod (A : Type*) [Group A] [Finite A] [IsMulCommutative A] :
    (chermakDelgadoRatio (DihedralGroup 4 × A) = 1 / 4 ∧
      ∃ H : Subgroup (DihedralGroup 4 × A),
        H.index = 2 ∧ Subgroup.centralizer (H : Set (DihedralGroup 4 × A)) = H) ∧
    (chermakDelgadoRatio (Equiv.Perm (Fin 3) × A) = 1 / 4 ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 3) × A),
        H.index = 2 ∧ Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3) × A)) = H) ∧
    (chermakDelgadoRatio (alternatingGroup (Fin 4) × A) = 1 / 9 ∧
      ∃ H : Subgroup (alternatingGroup (Fin 4) × A),
        H.index = 3 ∧ Subgroup.centralizer (H : Set (alternatingGroup (Fin 4) × A)) = H) ∧
    (chermakDelgadoRatio (alternatingGroup (Fin 5) × A) = 1 / 60 ∧
      Nonempty (((alternatingGroup (Fin 5) × A) ⧸
        Subgroup.center (alternatingGroup (Fin 5) × A)) ≃* alternatingGroup (Fin 5))) ∧
    (chermakDelgadoRatio (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) × A) = 1 / 60 ∧
      Nonempty (((Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) × A) ⧸
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) × A)) ≃*
          alternatingGroup (Fin 5))) := by
  have hD8 : chermakDelgadoRatio (DihedralGroup 4 × A) = 1 / 4 := by
    rw [chermakDelgadoRatio_prod_isMulCommutative, chermakDelgadoRatio_dihedralGroup_four]
  have hS3 : chermakDelgadoRatio (Equiv.Perm (Fin 3) × A) = 1 / 4 := by
    rw [chermakDelgadoRatio_prod_isMulCommutative, chermakDelgadoRatio_perm_fin_three]
  have hA4 : chermakDelgadoRatio (alternatingGroup (Fin 4) × A) = 1 / 9 := by
    rw [chermakDelgadoRatio_prod_isMulCommutative, chermakDelgadoRatio_alternatingGroup_fin_four]
  have hA5 : chermakDelgadoRatio (alternatingGroup (Fin 5) × A) = 1 / 60 := by
    rw [chermakDelgadoRatio_prod_isMulCommutative, chermakDelgadoRatio_alternatingGroup_fin_five]
  have hSL : chermakDelgadoRatio (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) × A) = 1 / 60 := by
    rw [chermakDelgadoRatio_prod_isMulCommutative, chermakDelgadoRatio_sl2_zmod_five]
  exact ⟨⟨hD8, (chermakDelgadoRatio_eq_one_fourth_iff (G := DihedralGroup 4 × A)).mp hD8⟩,
    ⟨hS3, (chermakDelgadoRatio_eq_one_fourth_iff (G := Equiv.Perm (Fin 3) × A)).mp hS3⟩,
    ⟨hA4, exists_selfCentralizing_index_three_of_chermakDelgadoRatio_eq_one_ninth hA4⟩,
    ⟨hA5, (chermakDelgadoRatio_eq_one_sixtieth_iff (G := alternatingGroup (Fin 5) × A)).mp hA5⟩,
    ⟨hSL, (chermakDelgadoRatio_eq_one_sixtieth_iff
      (G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) × A)).mp hSL⟩⟩

end Theorem11Examples

section LargestValuesAndS4

private lemma squarefree_six : Squarefree 6 := by
  intro x ⟨y, hy⟩
  have hy0 : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hy
  have hle : x ≤ 2 := by nlinarith
  interval_cases x
  · simp at hy
  · exact isUnit_one
  · omega

/-- Every finite group $G$ with $f(G) \ge 1 / 9$ satisfies $f(G) \in \{1, 1/4, 1/8, 1/9\}$. -/
theorem chermakDelgadoRatio_ge_one_ninth_mem {G : Type*} [Group G] [Finite G]
    (hge : (1 : ℚ) / 9 ≤ chermakDelgadoRatio G) :
    chermakDelgadoRatio G = 1 ∨ chermakDelgadoRatio G = 1 / 4 ∨
      chermakDelgadoRatio G = 1 / 8 ∨ chermakDelgadoRatio G = 1 / 9 := by
  set d := (Group.chermakDelgadoMin G).index * (Group.chermakDelgadoMax G).index
  have hd_pos : 0 < d :=
    Nat.mul_pos (Subgroup.index_pos (H := Group.chermakDelgadoMin G))
      (Subgroup.index_pos (H := Group.chermakDelgadoMax G))
  have hf : chermakDelgadoRatio G = 1 / (d : ℚ) := by
    dsimp only [d]
    push_cast
    exact chermakDelgadoRatio_eq_inv_index_min_mul_index_max G
  have hd_le : d ≤ 9 := by
    rw [hf, one_div, one_div] at hge
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    exact_mod_cast (inv_le_inv₀ (by norm_num : (0 : ℚ) < 9) hdq).mp hge
  rw [hf]
  have hnot_sqf : ∀ k : ℕ, 1 < k → Squarefree k → (1 : ℚ) / (d : ℚ) ≠ 1 / (k : ℚ) :=
    fun k hk1 hsq heq ↦ chermakDelgadoRatio_ne_inv_of_squarefree' hk1 hsq G (hf.trans heq)
  interval_cases d
  · left; norm_num
  · exact absurd rfl (hnot_sqf 2 (by decide) Nat.prime_two.squarefree)
  · exact absurd rfl (hnot_sqf 3 (by decide) Nat.prime_three.squarefree)
  · right; left; norm_num
  · exact absurd rfl (hnot_sqf 5 (by decide) Nat.prime_five.squarefree)
  · exact absurd rfl (hnot_sqf 6 (by decide) squarefree_six)
  · exact absurd rfl (hnot_sqf 7 (by decide) (by decide : Nat.Prime 7).squarefree)
  · right; right; left; norm_num
  · right; right; right; norm_num

/-- Each of the four largest values $1$, $1/4$, $1/8$, and $1/9$ of $f$ is realized by an
explicit finite group. -/
theorem largest_chermakDelgadoRatio_values_realized :
    (∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / 4) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / 8) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), chermakDelgadoRatio G = 1 / 9) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, (chermakDelgadoRatio_eq_one_iff PUnit).mpr
      inferInstance⟩,
    ⟨DihedralGroup 4, inferInstance, inferInstance, chermakDelgadoRatio_dihedralGroup_four⟩,
    ⟨RealizationGroup 2 3, inferInstance, inferInstance, ?_⟩,
    ⟨alternatingGroup (Fin 4), inferInstance, inferInstance,
      chermakDelgadoRatio_alternatingGroup_fin_four⟩⟩
  have : NeZero 2 := ⟨by decide⟩
  rw [RealizationGroup.chermakDelgadoRatio_eq (p := 2) (n := 3) Nat.prime_two (by decide)]
  norm_num

/-- The symmetric group $S_4$ (`Equiv.Perm (Fin 4)`) satisfies $f(S_4) = 1 / 24$. -/
theorem chermakDelgadoRatio_perm_fin_four :
    chermakDelgadoRatio (Equiv.Perm (Fin 4)) = 1 / 24 := by
  rw [chermakDelgadoRatio_def, Group.maxChermakDelgadoMeasure_perm_fin_four,
    Nat.card_perm, Nat.card_fin]
  norm_num

/-- The group $S_4$ witnesses that $f(G) = 1 / d$ can hold even when $d = 2^3 \cdot 3$ has prime
factors with multiplicity at least $2$ and prime factors with multiplicity $1$. -/
theorem perm_fin_four_mixed_exponents :
    chermakDelgadoRatio (Equiv.Perm (Fin 4)) = 1 / (24 : ℚ) ∧
      24 = 2 ^ 3 * 3 ∧ 2 ≤ (24 : ℕ).factorization 2 ∧ (24 : ℕ).factorization 3 = 1 := by
  have h24 : (24 : ℕ) = 2 ^ 3 * 3 ^ 1 := by decide
  refine ⟨chermakDelgadoRatio_perm_fin_four, by decide, ?_, ?_⟩
  · rw [h24, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
    omega
  · rw [h24, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]

end LargestValuesAndS4

section ExtraspecialPGroups

private lemma natCard_le_prime_mul_map_quotient {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hZ : Nat.card (Subgroup.center P) = p) (K : Subgroup P) :
    Nat.card K ≤ p * Nat.card ↥(K.map (QuotientGroup.mk' (Subgroup.center P))) := by
  let π := QuotientGroup.mk' (Subgroup.center P)
  let φ : K →* ↥(K.map π) := (π.comp K.subtype).codRestrict _ fun x ↦
    Subgroup.mem_map_of_mem π x.2
  have hsurj : Function.Surjective φ := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have hidx : φ.ker.index = Nat.card ↥(K.map π) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hker_le : Nat.card φ.ker ≤ p := by
    let f : φ.ker → Subgroup.center P := fun x ↦
      ⟨x.1.1, by
        have hx := x.2
        rw [MonoidHom.mem_ker, Subtype.ext_iff] at hx
        exact (QuotientGroup.eq_one_iff x.1.1).mp hx⟩
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun a : Subgroup.center P ↦ (a : P)) hxy))
    exact (Nat.card_le_card_of_injective f hinj).trans hZ.le
  calc Nat.card K = Nat.card φ.ker * φ.ker.index := φ.ker.card_mul_index.symm
    _ ≤ p * Nat.card ↥(K.map π) := by rw [hidx]; exact Nat.mul_le_mul_right _ hker_le

private lemma extraspecial_map_prod_le {p n : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [Finite P] {Z : Subgroup P} [Z.Normal]
    (hC_card : Nat.card (P ⧸ Z) = p ^ (2 * n))
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (hB_sep : B.SeparatingLeft)
    (e : (P ⧸ Z) ≃ V)
    (hB_one : ∀ w : P, B (e (QuotientGroup.mk' Z 1)) (e (QuotientGroup.mk' Z w)) = 0)
    (hB_mul : ∀ x y w : P,
      B (e (QuotientGroup.mk' Z (x * y))) (e (QuotientGroup.mk' Z w)) =
        B (e (QuotientGroup.mk' Z x)) (e (QuotientGroup.mk' Z w)) +
        B (e (QuotientGroup.mk' Z y)) (e (QuotientGroup.mk' Z w)))
    (hB_smul : ∀ (c : ZMod p) (x w : P),
      B (e (QuotientGroup.mk' Z (x ^ c.val))) (e (QuotientGroup.mk' Z w)) =
        c * B (e (QuotientGroup.mk' Z x)) (e (QuotientGroup.mk' Z w)))
    (hB_comm : ∀ x y : P,
      Commute x y → B (e (QuotientGroup.mk' Z x)) (e (QuotientGroup.mk' Z y)) = 0)
    (H : Subgroup P) :
    Nat.card ↥(H.map (QuotientGroup.mk' Z)) *
      Nat.card ↥((Subgroup.centralizer (H : Set P)).map (QuotientGroup.mk' Z)) ≤ p ^ (2 * n) := by
  have hp : p.Prime := Fact.out
  let π := QuotientGroup.mk' Z
  have hB_eq : ∀ u₁ u₂ : V, (∀ w : P, B u₁ (e (π w)) = B u₂ (e (π w))) → u₁ = u₂ := by
    intro u₁ u₂ h
    rw [← sub_eq_zero]
    apply hB_sep (u₁ - u₂)
    intro v
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective Z (e.symm v)
    have hv : v = e (π w) := by rw [← e.apply_symm_apply v]; exact congrArg e hw.symm
    rw [hv, map_sub, LinearMap.sub_apply, h w, sub_self]
  have hofMul_one : e (π 1) = 0 :=
    hB_eq _ _ fun w ↦ by rw [hB_one w, map_zero, LinearMap.zero_apply]
  have hofMul_mul : ∀ x y : P, e (π x) + e (π y) = e (π (x * y)) :=
    fun x y ↦ hB_eq _ _ fun w ↦ by rw [map_add, LinearMap.add_apply, hB_mul x y w]
  have hofMul_smul : ∀ (c : ZMod p) (x : P), c • e (π x) = e (π (x ^ c.val)) :=
    fun c x ↦ hB_eq _ _ fun w ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB_smul c x w]
  let toSubmod (K : Subgroup P) : Submodule (ZMod p) V :=
    { carrier := { v : V | ∃ k ∈ K, e (π k) = v }
      zero_mem' := ⟨1, K.one_mem, hofMul_one⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, K.mul_mem ha hb, (hofMul_mul a b).symm⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨a ^ c.val, K.pow_mem ha c.val, (hofMul_smul c a).symm⟩ }
  let U₁ := toSubmod H
  let U₂ := toSubmod (Subgroup.centralizer (H : Set P))
  have hcard_toSubmod : ∀ K : Subgroup P, Nat.card (toSubmod K) = Nat.card ↥(K.map π) := by
    intro K
    let eqv : ↥(K.map π) ≃ toSubmod K :=
      ⟨fun x ↦ ⟨e x.1, by
          obtain ⟨k, hk, hkx⟩ := Subgroup.mem_map.mp x.2
          exact ⟨k, hk, by simp [π, hkx]⟩⟩,
       fun y ↦ ⟨e.symm y.1, by
          obtain ⟨k, hk, hky⟩ := y.2
          rw [← hky, e.symm_apply_apply]
          exact Subgroup.mem_map_of_mem π hk⟩,
       fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _),
       fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _)⟩
    exact (Nat.card_congr eqv).symm
  have _ : Finite V := Finite.of_equiv (P ⧸ Z) e
  have hV_fin : Module.finrank (ZMod p) V = 2 * n := by
    have h1 : Nat.card V = p ^ Module.finrank (ZMod p) V := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have h2 : Nat.card V = p ^ (2 * n) := by
      rw [Nat.card_congr e.symm, hC_card]
    exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)
  let K₁ : Submodule (ZMod p) V :=
    { carrier := { v : V | ∀ u : U₁, B u.1 v = 0 }
      zero_mem' := fun u ↦ map_zero (B u.1)
      add_mem' := fun {a b} ha hb u ↦ by rw [map_add, ha u, hb u, add_zero]
      smul_mem' := fun c {a} ha u ↦ by rw [map_smul, ha u, smul_zero] }
  have hU₂_le : U₂ ≤ K₁ := by
    rintro v ⟨g, hgC, rfl⟩ ⟨u, h, hhH, rfl⟩
    exact hB_comm h g (Subgroup.mem_centralizer_iff.mp hgC h hhH)
  let ψ : U₁ →ₗ[ZMod p] ((V ⧸ K₁) →ₗ[ZMod p] ZMod p) :=
    { toFun := fun u ↦ K₁.liftQ (B u.1) fun v hv ↦ hv u
      map_add' := fun u₁ u₂ ↦ by
        ext v
        change B (u₁.1 + u₂.1) v = B u₁.1 v + B u₂.1 v
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c u ↦ by
        ext v
        change B (c • u.1) v = c • B u.1 v
        rw [map_smul, LinearMap.smul_apply] }
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ hu
    rw [← sub_eq_zero]
    apply Subtype.ext
    apply hB_sep (u₁ - u₂).1
    intro v
    have hq : ψ (u₁ - u₂) (Submodule.Quotient.mk v) = 0 := by
      rw [map_sub, hu, sub_self, LinearMap.zero_apply]
    simpa [ψ] using hq
  have hle1 : Module.finrank (ZMod p) U₁ ≤ Module.finrank (ZMod p) (V ⧸ K₁) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rwa [Module.finrank_linearMap_self (ZMod p) (ZMod p) (V ⧸ K₁)] at h1
  have hq_sum : Module.finrank (ZMod p) (V ⧸ K₁) + Module.finrank (ZMod p) K₁ = 2 * n := by
    rw [Submodule.finrank_quotient_add_finrank K₁, hV_fin]
  have hle2 : Module.finrank (ZMod p) U₂ ≤ Module.finrank (ZMod p) K₁ :=
    Submodule.finrank_mono hU₂_le
  have hrank_sum : Module.finrank (ZMod p) U₁ + Module.finrank (ZMod p) U₂ ≤ 2 * n := by omega
  have hU₁_fin : Nat.card U₁ = p ^ Module.finrank (ZMod p) U₁ := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hU₂_fin : Nat.card U₂ = p ^ Module.finrank (ZMod p) U₂ := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [← hcard_toSubmod H, ← hcard_toSubmod (Subgroup.centralizer (H : Set P)),
    show toSubmod H = U₁ from rfl, show toSubmod (Subgroup.centralizer (H : Set P)) = U₂ from rfl,
    hU₁_fin, hU₂_fin, ← pow_add]
  exact Nat.pow_le_pow_right hp.pos hrank_sum

/-- For an extraspecial $p$-group $P$ of order $p^{2n+1}$ ($p$ prime), the maximum Chermak–Delgado
measure of $P$ equals $p^{2n+2}$. -/
theorem maxChermakDelgadoMeasure_of_isExtraspecialPGroup {p n : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [Finite P] (hP : IsExtraspecialPGroup p P)
    (hcard : Nat.card P = p ^ (2 * n + 1)) :
    Group.maxChermakDelgadoMeasure P = p ^ (2 * n + 2) := by
  have hp : p.Prime := Fact.out
  have hZ : Nat.card (Subgroup.center P) = p := (isExtraspecialPGroup_iff.mp hP).2.2.2
  have hlower : p ^ (2 * n + 2) ≤ Group.maxChermakDelgadoMeasure P := by
    calc p ^ (2 * n + 2) = p ^ (2 * n + 1) * p := by rw [pow_succ]
      _ = Nat.card P * Nat.card (Subgroup.center P) := by rw [hcard, hZ]
      _ ≤ Group.maxChermakDelgadoMeasure P := Group.natCard_mul_center_le_maxChermakDelgadoMeasure P
  refine le_antisymm ?_ hlower
  obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max P
  rw [← hH, Subgroup.chermakDelgadoMeasure_def]
  let Z := Subgroup.center P
  let π := QuotientGroup.mk' Z
  have hC_card : Nat.card (P ⧸ Z) = p ^ (2 * n) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hcard, hZ, pow_succ] at hmul
    exact Nat.mul_right_cancel hp.pos hmul.symm
  have : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (hZ.symm ▸ hp.one_lt)
  obtain ⟨z₀, hz₀⟩ := exists_ne (1 : Z)
  have hz1 : (z₀ : P) ≠ 1 := fun h ↦ hz₀ (Subtype.ext h)
  have hz_pow_p : (z₀ : P) ^ p = 1 :=
    (isExtraspecialPGroup_iff.mp hP).1.pow_prime_eq_one_of_mem_center
      (isExtraspecialPGroup_iff.mp hP).2.1 (isExtraspecialPGroup_iff.mp hP).2.2.1 z₀.2
  have hcomm_le : commutator P ≤ Subgroup.center P := (isExtraspecialPGroup_iff.mp hP).2.2.1.le
  let _ := hP.commGroupQuotientCenter
  let _ := hP.moduleZModAdditiveQuotientCenter
  let B := hP.commutatorForm z₀.2 hz1
  have hB_one : ∀ w : P, B (Additive.ofMul (π 1)) (Additive.ofMul (π w)) = 0 := fun w ↦ by
    change B (Additive.ofMul ((1 : P) : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z)) = 0
    rw [hP.commutatorForm_eq_iff z₀.2 hz1 1 w 0, ZMod.val_zero, pow_zero,
      commutatorElement_one_left]
  have hB_mul : ∀ x y w : P, B (Additive.ofMul (π (x * y))) (Additive.ofMul (π w)) =
      B (Additive.ofMul (π x)) (Additive.ofMul (π w)) +
      B (Additive.ofMul (π y)) (Additive.ofMul (π w)) := fun x y w ↦ by
    change B (Additive.ofMul ((x * y : P) : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z)) =
      B (Additive.ofMul (x : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z)) +
      B (Additive.ofMul (y : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z))
    set c₁ := B (Additive.ofMul (x : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z))
    set c₂ := B (Additive.ofMul (y : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z))
    rw [hP.commutatorForm_eq_iff z₀.2 hz1 (x * y) w (c₁ + c₂),
      commutatorElement_mul_left_of_commutator_le_center hcomm_le,
      ← hP.pow_commutatorForm_val z₀.2 hz1 x w, ← hP.pow_commutatorForm_val z₀.2 hz1 y w,
      ← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (c₁.val + c₂.val) p
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hz_pow_p, one_pow, one_mul]
  have hB_smul : ∀ (c : ZMod p) (x w : P),
      B (Additive.ofMul (π (x ^ c.val))) (Additive.ofMul (π w)) =
        c * B (Additive.ofMul (π x)) (Additive.ofMul (π w)) := fun c x w ↦ by
    change B (Additive.ofMul ((x ^ c.val : P) : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z)) =
      c * B (Additive.ofMul (x : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z))
    set c₀ := B (Additive.ofMul (x : P ⧸ Z)) (Additive.ofMul (w : P ⧸ Z))
    rw [hP.commutatorForm_eq_iff z₀.2 hz1 (x ^ c.val) w (c * c₀),
      commutatorElement_pow_left_of_commutator_le_center hcomm_le,
      ← hP.pow_commutatorForm_val z₀.2 hz1 x w, ← pow_mul, mul_comm c₀.val c.val, ZMod.val_mul]
    have hdiv := Nat.div_add_mod (c.val * c₀.val) p
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hz_pow_p, one_pow, one_mul]
  have hB_comm : ∀ x y : P,
      Commute x y → B (Additive.ofMul (π x)) (Additive.ofMul (π y)) = 0 := fun x y hxy ↦ by
    change B (Additive.ofMul (x : P ⧸ Z)) (Additive.ofMul (y : P ⧸ Z)) = 0
    rw [hP.commutatorForm_eq_iff z₀.2 hz1 x y 0, ZMod.val_zero, pow_zero,
      commutatorElement_eq_one_iff_mul_comm]
    exact hxy
  have hmap_prod :
      Nat.card ↥(H.map π) * Nat.card ↥((Subgroup.centralizer (H : Set P)).map π) ≤ p ^ (2 * n) :=
    @extraspecial_map_prod_le p n _ P _ _ Z _ hC_card (Additive (P ⧸ Z))
      (@Additive.addCommGroup _ hP.commGroupQuotientCenter) hP.moduleZModAdditiveQuotientCenter B
      (hP.nondegenerate_commutatorForm z₀.2 hz1).1 Additive.ofMul hB_one hB_mul hB_smul hB_comm H
  calc Nat.card H * Nat.card ↥(Subgroup.centralizer (H : Set P))
      ≤ (p * Nat.card ↥(H.map π)) *
          (p * Nat.card ↥((Subgroup.centralizer (H : Set P)).map π)) :=
        Nat.mul_le_mul (natCard_le_prime_mul_map_quotient hZ H)
          (natCard_le_prime_mul_map_quotient hZ _)
    _ = p ^ 2 * (Nat.card ↥(H.map π) *
          Nat.card ↥((Subgroup.centralizer (H : Set P)).map π)) := by ring
    _ ≤ p ^ 2 * p ^ (2 * n) := Nat.mul_le_mul_left _ hmap_prod
    _ = p ^ (2 * n + 2) := by rw [← pow_add, add_comm 2 (2 * n)]

/-- For an extraspecial $p$-group $P$ of order $p^{2n+1}$ ($p$ prime), $f(P) = 1 / p^{2n}$. -/
theorem chermakDelgadoRatio_of_isExtraspecialPGroup {p n : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [Finite P] (hP : IsExtraspecialPGroup p P)
    (hcard : Nat.card P = p ^ (2 * n + 1)) :
    chermakDelgadoRatio P = 1 / (p : ℚ) ^ (2 * n) := by
  have hp : p.Prime := Fact.out
  rw [chermakDelgadoRatio_def, maxChermakDelgadoMeasure_of_isExtraspecialPGroup hP hcard, hcard]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_pow, Nat.cast_pow,
    div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero _ hpq)) (pow_ne_zero _ hpq),
    one_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- When $d = p_1^{2n_1} \cdots p_k^{2n_k}$ with $n_i \ge 1$ (so every prime factor of $d$ has
positive even exponent), $1 / d$ is realized by a direct product of extraspecial $p_i$-groups
of order $p_i^{2n_i+1}$. -/
theorem exists_prod_extraspecial_chermakDelgadoRatio_eq_inv {d : ℕ} (hd : 0 < d)
    (heven : ∀ p ∈ d.primeFactors, Even (d.factorization p)) :
    ∃ (ι : Type) (_ : Fintype ι) (G : ι → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
      (∀ i, ∃ (p n : ℕ) (_ : p.Prime),
        IsExtraspecialPGroup p (G i) ∧ Nat.card (G i) = p ^ (2 * n + 1) ∧ 1 ≤ n) ∧
      chermakDelgadoRatio (∀ i, G i) = 1 / (d : ℚ) := by
  let ι := d.primeFactors
  have hfact : ∀ p : ι, Fact p.1.Prime := fun p ↦ ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let G : ι → Type := fun p ↦
    have := hfact p
    Group.ExtraspecialPlus p.1 (d.factorization p.1 / 2 - 1)
  let instGrp : ∀ p : ι, Group (G p) := fun p ↦ have := hfact p; inferInstance
  let instFin : ∀ p : ι, Finite (G p) := fun p ↦ have := hfact p; inferInstance
  refine ⟨ι, inferInstance, G, instGrp, instFin, ?_, ?_⟩
  · intro p
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpos : 0 < d.factorization p.1 :=
      Nat.Prime.factorization_pos_of_dvd hp hd.ne' (Nat.dvd_of_mem_primeFactors p.2)
    obtain ⟨m, hm⟩ := heven p.1 p.2
    have hm1 : 1 ≤ m := by omega
    have hm_eq : d.factorization p.1 / 2 = m := by omega
    have _ : Fact p.1.Prime := hfact p
    refine ⟨p.1, m, hp, Group.ExtraspecialPlus.isExtraspecialPGroup _, ?_, hm1⟩
    rw [Group.ExtraspecialPlus.natCard, hm_eq]
    congr 1
    omega
  · rw [chermakDelgadoRatio_pi]
    have hterm : ∀ p : ι,
        chermakDelgadoRatio (G p) = 1 / (p.1 : ℚ) ^ (d.factorization p.1) := by
      intro p
      have _ : Fact p.1.Prime := hfact p
      have hpos : 0 < d.factorization p.1 :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2) hd.ne'
          (Nat.dvd_of_mem_primeFactors p.2)
      obtain ⟨m, hm⟩ := heven p.1 p.2
      have hm1 : 1 ≤ m := by omega
      have hcard : Nat.card (G p) = p.1 ^ (2 * m + 1) := by
        rw [Group.ExtraspecialPlus.natCard]
        congr 1
        omega
      rw [chermakDelgadoRatio_of_isExtraspecialPGroup
        (Group.ExtraspecialPlus.isExtraspecialPGroup _) hcard]
      congr 2
      omega
    simp_rw [hterm, one_div, Finset.prod_inv_distrib]
    have hprod_nat : (∏ p : ι, p.1 ^ d.factorization p.1) = d := by
      rw [Finset.prod_coe_sort d.primeFactors (fun p ↦ p ^ d.factorization p)]
      exact Nat.prod_factorization_pow_eq_self hd.ne'
    have hprod_q : (∏ p : ι, (p.1 : ℚ) ^ d.factorization p.1) = (d : ℚ) := by
      exact_mod_cast hprod_nat
    rw [hprod_q]

end ExtraspecialPGroups

end Papers.arxiv_2607_19588
