module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.NormicTorus
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Papers.arxiv_2607_00404.MatrixTwoSum

import PaperLib.Combinatorics.SimpleGraph.FactorCritical
import PaperLib.FieldTheory.Finite.PowerWaring
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Sums of Normalized Units in Finite Field Extensions (Connectedness, Degrees $\ge 4$, and Cubic)

This module formalizes the general Galois connectedness criterion, the character-sum bound for
extensions of degree at least $4$, and the complete cubic ($[L : F] = 3$) $2$-sum theorem for
normalized units $U_{L/F}$ and $U_{L/F}^{\pm}$ in finite field extensions $L / F$, from
`arxiv.tex` (Section 3.3, lines 825–1101) under standard Lean axioms.

## Main declarations

* `normOneSubgroup`, `pmNormOneSubgroup`, `normOneSet`, `pmNormOneSet`: the norm-one and
  symmetric norm-one unit subgroups $U_{L/F}$ and $U_{L/F}^\pm$ and their carrier sets inside $L$,
  together with `pmNormOneSet_eq_normOneSet_of_even_finrank` and `normOneSet_eq_range_pow_sub_one`.
* `exists_galois_div_notMem_subfield`, `normOneSet_not_subset_subfield`: for any nontrivial finite
  Galois extension $L / F$ and any proper subfield $K \subsetneq L$, $\sigma(x)/x \notin K$ for
  some $x \in L^\times$, so $U_{L/F} \not\subseteq K$.
* `addCayley_subgroup_connected_iff`, `addCayley_pmNormOneSet_connected`: the additive Cayley
  graph $\Gamma(L, U)$ of a subgroup $U \le L^\times$ is connected iff $U$ is contained in no
  proper subfield of $L$; in particular $\Gamma(L, U_{L/F}^\pm)$ is connected whenever
  $1 < [L : F]$.
* `exists_pow_sub_or_add_pow_eq_of_four_le`, `exists_add_eq_pmNormOneSet_of_four_le`,
  `hasTwoSumProperty_pmNormOneSet_of_four_le`, `not_exists_pow_add_pow_eq_zero_of_odd`: when
  $[L : F] \ge 4$, Weil's bound on two-power sums shows that $L$ has the $2$-sum property with
  respect to $U_{L/F}^\pm$, whereas $0$ is not a sum of two elements of $U_{L/F}$ whenever both
  $[L : F]$ and $|F|$ are odd.
* `exists_norm_and_norm_one_sub_of_finrank_three`, `exists_add_eq_normOneSet_of_finrank_three`,
  `exists_add_eq_pmNormOneSet_of_finrank_three`, `hasTwoSumProperty_pmNormOneSet_of_finrank_three`,
  `not_zero_mem_normOneSet_add_of_finrank_three_odd`:
  for a cubic extension $[L : F] = 3$ and any $A, B \in F^\times$, there exists $w \in L$ with
  $N_{L/F}(w) = A$ and $N_{L/F}(1 - w) = B$; hence every nonzero element of $L$ is a sum of two
  elements of $U_{L/F}$, $L$ has the $2$-sum property with respect to $U_{L/F}^\pm$, and $0$
  is not a sum of two elements of $U_{L/F}$ when $|F|$ is odd.

## Source correspondence

Corresponds to Section 3.3 of `arxiv.tex`:
* Question `\label{question:normalized-units}` and surrounding definitions:
  `normOneSubgroup`, `pmNormOneSubgroup`, `normOneSet`, `pmNormOneSet`,
  `pmNormOneSet_eq_normOneSet_of_even_finrank`, `normOneSet_eq_range_pow_sub_one`.
* Proposition `\label{prop:norm-1-elements}`:
  `exists_galois_div_notMem_subfield`, `normOneSet_not_subset_subfield`.
* Proposition `\label{prop:u-connected}` and first claim of `\label{thm:normalized-units-fields}`:
  `addCayley_subgroup_connected_iff`, `addCayley_pmNormOneSet_connected`.
* Lemma `\label{lem:[L:F]=4}` and Remark `\label{rem:0-sum-of-q-1}`:
  `exists_pow_sub_or_add_pow_eq_of_four_le`, `exists_add_eq_pmNormOneSet_of_four_le`,
  `hasTwoSumProperty_pmNormOneSet_of_four_le`, `not_exists_pow_add_pow_eq_zero_of_odd`.
* Cubic lemma, Theorem `\label{thm:cubic 2-sum}`, and final odd-characteristic remark:
  `exists_norm_and_norm_one_sub_of_finrank_three`, `exists_add_eq_normOneSet_of_finrank_three`,
  `exists_add_eq_pmNormOneSet_of_finrank_three`, `hasTwoSumProperty_pmNormOneSet_of_finrank_three`,
  `not_zero_mem_normOneSet_add_of_finrank_three_odd`.
-/

public section

namespace Papers.arxiv_2607_00404

/-! ### 1. Normalized Unit Subgroups and Sets -/

section NormalizedUnits

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

/-- The subgroup of units `u : Lˣ` with relative norm `1` down to `F`. -/
def normOneSubgroup : Subgroup Lˣ where
  carrier := {u : Lˣ | Algebra.norm F (u : L) = 1}
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hu hv ⊢
    rw [map_mul, hu, hv, mul_one]
  one_mem' := by simp
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hmul : Algebra.norm F (u : L) * Algebra.norm F ((u⁻¹ : Lˣ) : L) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rwa [hu, one_mul] at hmul

/-- The subgroup of units `u : Lˣ` such that `u` or `-u` has relative norm `1` down to `F`. -/
def pmNormOneSubgroup : Subgroup Lˣ where
  carrier := {u : Lˣ | Algebra.norm F (u : L) = 1 ∨ Algebra.norm F (-(u : L)) = 1}
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hu hv ⊢
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · left; rw [map_mul, hu, hv, mul_one]
    · right
      rw [show -((u : L) * (v : L)) = (u : L) * -(v : L) by ring, map_mul, hu, hv, mul_one]
    · right
      rw [show -((u : L) * (v : L)) = -(u : L) * (v : L) by ring, map_mul, hu, hv, mul_one]
    · left
      rw [show (u : L) * (v : L) = -(u : L) * -(v : L) by ring, map_mul, hu, hv, mul_one]
  one_mem' := by simp
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rcases hu with hu | hu
    · left
      have hmul : Algebra.norm F (u : L) * Algebra.norm F ((u⁻¹ : Lˣ) : L) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rwa [hu, one_mul] at hmul
    · right
      have hmul : Algebra.norm F (-(u : L)) * Algebra.norm F (-((u⁻¹ : Lˣ) : L)) = 1 := by
        rw [← map_mul, neg_mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rwa [hu, one_mul] at hmul

/-- The set of elements of `L` with relative norm `1` down to `F`. -/
def normOneSet : Set L :=
  {u : L | Algebra.norm F u = 1}

/-- The symmetric set of elements `u : L` such that `u` or `-u` has relative norm `1` over `F`. -/
def pmNormOneSet : Set L :=
  {u : L | Algebra.norm F u = 1 ∨ Algebra.norm F (-u) = 1}

variable {F L}

/-- Membership in `normOneSubgroup F L` holds iff `Algebra.norm F (u : L) = 1`. -/
@[simp, grind =]
theorem mem_normOneSubgroup_iff {u : Lˣ} :
    u ∈ normOneSubgroup F L ↔ Algebra.norm F (u : L) = 1 := by rfl

/-- Carrier characterization of `pmNormOneSubgroup F L`. -/
theorem pmNormOneSubgroup_def :
    (pmNormOneSubgroup F L : Set Lˣ) =
      {u : Lˣ | Algebra.norm F (u : L) = 1 ∨ Algebra.norm F (-(u : L)) = 1} := by rfl

/-- Membership in `pmNormOneSubgroup F L` holds iff `u` or `-u` has norm `1`. -/
@[simp, grind =]
theorem mem_pmNormOneSubgroup {u : Lˣ} :
    u ∈ pmNormOneSubgroup F L ↔
      Algebra.norm F (u : L) = 1 ∨ Algebra.norm F (-(u : L)) = 1 := by rfl

/-- Definitional characterization of `normOneSet F L`. -/
theorem normOneSet_def :
    normOneSet F L = {u : L | Algebra.norm F u = 1} := by rfl

/-- Membership in `normOneSet F L` holds iff `Algebra.norm F u = 1`. -/
@[simp, grind =]
theorem mem_normOneSet {u : L} :
    u ∈ normOneSet F L ↔ Algebra.norm F u = 1 := by rfl

/-- Definitional characterization of `pmNormOneSet F L`. -/
theorem pmNormOneSet_def :
    pmNormOneSet F L = {u : L | Algebra.norm F u = 1 ∨ Algebra.norm F (-u) = 1} := by rfl

/-- Membership in `pmNormOneSet F L` holds iff `u` or `-u` has norm `1`. -/
@[simp, grind =]
theorem mem_pmNormOneSet {u : L} :
    u ∈ pmNormOneSet F L ↔ Algebra.norm F u = 1 ∨ Algebra.norm F (-u) = 1 := by rfl

/-- `normOneSet F L` is contained in `pmNormOneSet F L`. -/
theorem normOneSet_subset_pmNormOneSet : normOneSet F L ⊆ pmNormOneSet F L :=
  fun _ hu ↦ Or.inl hu

/-- `1` belongs to `normOneSet F L`. -/
theorem one_mem_normOneSet : (1 : L) ∈ normOneSet F L := by
  simp

/-- `1` belongs to `pmNormOneSet F L`. -/
theorem one_mem_pmNormOneSet : (1 : L) ∈ pmNormOneSet F L := by
  simp

/-- `-1` belongs to `pmNormOneSet F L`. -/
theorem neg_one_mem_pmNormOneSet : (-1 : L) ∈ pmNormOneSet F L := by
  simp

/-- `pmNormOneSet F L` is symmetric under negation. -/
theorem neg_mem_pmNormOneSet {u : L} (hu : u ∈ pmNormOneSet F L) : -u ∈ pmNormOneSet F L := by
  simp only [mem_pmNormOneSet, neg_neg] at hu ⊢
  exact hu.symm

/-- Negation preserves membership in `pmNormOneSet F L`. -/
theorem neg_mem_pmNormOneSet_iff {u : L} :
    -u ∈ pmNormOneSet F L ↔ u ∈ pmNormOneSet F L :=
  ⟨fun h ↦ by simpa using neg_mem_pmNormOneSet h, neg_mem_pmNormOneSet⟩

/-- In a finite-degree extension, `0` is not in `normOneSet F L`. -/
theorem zero_notMem_normOneSet [Module.Finite F L] : (0 : L) ∉ normOneSet F L := by
  simp [Algebra.norm_zero]

/-- In a finite-degree extension, `0` is not in `pmNormOneSet F L`. -/
theorem zero_notMem_pmNormOneSet [Module.Finite F L] : (0 : L) ∉ pmNormOneSet F L := by
  simp [Algebra.norm_zero]

/-- When `L / F` has finite degree, the image of `normOneSubgroup F L` in `L` is
`normOneSet F L`. -/
theorem coe_normOneSubgroup [Module.Finite F L] :
    Units.val '' (normOneSubgroup F L : Set Lˣ) = normOneSet F L := by
  ext x
  simp only [Set.mem_image, mem_normOneSet]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, Algebra.norm_zero] at hx; exact zero_ne_one hx
  exact ⟨Units.mk0 x hx0, hx, rfl⟩

/-- When `L / F` has finite degree, the image of `pmNormOneSubgroup F L` in `L` is
`pmNormOneSet F L`. -/
theorem coe_pmNormOneSubgroup [Module.Finite F L] :
    Units.val '' (pmNormOneSubgroup F L : Set Lˣ) = pmNormOneSet F L := by
  ext x
  simp only [Set.mem_image, mem_pmNormOneSet]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Algebra.norm_zero] at hx
  exact ⟨Units.mk0 x hx0, hx, rfl⟩

private lemma norm_neg_one_eq_neg_one_pow :
    Algebra.norm F (-1 : L) = (-1 : F) ^ Module.finrank F L := by
  rw [show (-1 : L) = algebraMap F L (-1) by simp, Algebra.norm_algebraMap]

private lemma norm_neg_eq_of_even_finrank (heven : Even (Module.finrank F L)) (u : L) :
    Algebra.norm F (-u) = Algebra.norm F u := by
  rw [show -u = (-1 : L) * u by ring, map_mul, norm_neg_one_eq_neg_one_pow,
    Even.neg_one_pow heven, one_mul]

/-- When `[L : F]` is even, `Algebra.norm F (-1) = 1`, so `pmNormOneSubgroup F L` coincides
with `normOneSubgroup F L`. -/
theorem pmNormOneSubgroup_eq_normOneSubgroup_of_even_finrank
    (heven : Even (Module.finrank F L)) :
    pmNormOneSubgroup F L = normOneSubgroup F L := by
  ext u
  simp [norm_neg_eq_of_even_finrank heven]

/-- When `[L : F]` is even, `Algebra.norm F (-1) = 1`, so `pmNormOneSet F L` coincides with
`normOneSet F L`. -/
theorem pmNormOneSet_eq_normOneSet_of_even_finrank (heven : Even (Module.finrank F L)) :
    pmNormOneSet F L = normOneSet F L := by
  ext u
  simp [norm_neg_eq_of_even_finrank heven]

/-- In a finite field extension `L / F` with `q = Nat.card F`, `normOneSet F L` consists of all
`(q - 1)`-st powers of units in `Lˣ`. -/
theorem normOneSet_eq_range_pow_sub_one [Finite L] :
    normOneSet F L = {x : L | ∃ y : Lˣ, (y : L) ^ (Nat.card F - 1) = x} := by
  ext x
  exact FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one x

end NormalizedUnits

/-! ### 2. Norm-One Elements Outside Proper Subfields and Cayley Connectedness -/

section Connectedness

/-- For any field extension `L / F`, proper subfield `K` of `L`, and nontrivial `F`-algebra
automorphism `σ : L ≃ₐ[F] L`, there exists `x : Lˣ` such that `σ x / x ∉ K`. -/
theorem exists_galois_div_notMem_subfield {F L : Type*} [Field F] [Field L] [Algebra F L]
    (K : Subfield L) (hK : K ≠ ⊤)
    (σ : L ≃ₐ[F] L) (hσ : σ ≠ 1) :
    ∃ x : Lˣ, σ (x : L) / (x : L) ∉ K := by
  by_contra hAll
  have hmem : ∀ x : Lˣ, σ (x : L) / (x : L) ∈ K := fun x ↦ by
    by_contra hx
    exact hAll ⟨x, hx⟩
  have hcover : ∀ x : L, σ x = x ∨ x ∈ K := by
    intro x
    by_cases hx0 : x = 0
    · left; subst hx0; simp
    · by_cases hx1 : x + 1 = 0
      · left
        have hxneg : x = -1 := eq_neg_of_add_eq_zero_left hx1
        subst hxneg
        simp
      · set u : Lˣ := Units.mk0 x hx0
        set v : Lˣ := Units.mk0 (x + 1) hx1
        set a : L := σ (u : L) / (u : L)
        set b : L := σ (v : L) / (v : L)
        have haK : a ∈ K := hmem u
        have hbK : b ∈ K := hmem v
        have hσx : σ x = a * x := by
          dsimp only [a, u]
          rw [Units.val_mk0, div_mul_cancel₀ _ hx0]
        have hσx1 : σ (x + 1) = b * (x + 1) := by
          dsimp only [b, v]
          rw [Units.val_mk0, div_mul_cancel₀ _ hx1]
        have hdiff : x * (b - a) = 1 - b := by
          have h1 : σ (x + 1) - σ x = 1 := by rw [map_add, map_one, add_sub_cancel_left]
          rw [hσx1, hσx] at h1
          linear_combination h1
        by_cases hba : b - a = 0
        · left
          have hb1 : b = 1 :=
            (sub_eq_zero.mp (by rw [hba, mul_zero] at hdiff; exact hdiff.symm)).symm
          have ha1 : a = 1 := by linear_combination -hba + hb1
          rw [hσx, ha1, one_mul]
        · right
          have hx_eq : x = (1 - b) / (b - a) := eq_div_of_mul_eq hba hdiff
          rw [hx_eq]
          exact K.div_mem (K.sub_mem K.one_mem hbK) (K.sub_mem hbK haK)
  have hu_ex : ∃ u : L, σ u ≠ u := by
    by_contra hfix
    apply hσ
    ext u
    by_contra hu
    exact hfix ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hu_ex
  have hv_ex : ∃ v : L, v ∉ K := by
    by_contra htop
    apply hK
    ext v
    simp only [Subfield.mem_top, iff_true]
    by_contra hv
    exact htop ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hv_ex
  have huK : u ∈ K := (hcover u).resolve_left hu
  have hvσ : σ v = v := (hcover v).resolve_right hv
  rcases hcover (u + v) with huvσ | huvK
  · rw [map_add, hvσ] at huvσ
    exact hu (add_right_cancel huvσ)
  · exact hv (by simpa using K.sub_mem huvK huK)

/-- In a nontrivial finite Galois extension `L / F`, `normOneSet F L` is not contained in any
proper subfield of `L`. -/
theorem normOneSet_not_subset_subfield {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (hLF : 1 < Module.finrank F L)
    (K : Subfield L) (hK : K ≠ ⊤) :
    ¬ (normOneSet F L ⊆ (K : Set L)) := by
  have hcard : 1 < Nat.card (L ≃ₐ[F] L) := by
    rwa [IsGalois.card_aut_eq_finrank]
  have hnt : Nontrivial (L ≃ₐ[F] L) := Finite.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨σ, hσ⟩ := exists_ne (1 : L ≃ₐ[F] L)
  obtain ⟨x, hx⟩ := exists_galois_div_notMem_subfield K hK σ hσ
  intro hsub
  apply hx
  refine hsub ?_
  rw [mem_normOneSet, div_eq_mul_inv, map_mul, Algebra.norm_inv,
    Algebra.norm_eq_of_algEquiv σ (x : L)]
  exact mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr x.ne_zero)

private lemma mul_mem_addSubgroupClosure {L : Type*} [Field L] (U : Subgroup Lˣ) {a b : L}
    (ha : a ∈ AddSubgroup.closure (Units.val '' (U : Set Lˣ)))
    (hb : b ∈ AddSubgroup.closure (Units.val '' (U : Set Lˣ))) :
    a * b ∈ AddSubgroup.closure (Units.val '' (U : Set Lˣ)) := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ ha hb
  · rintro _ ⟨u, hu, rfl⟩ hb'
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hb'
    · rintro _ ⟨v, hv, rfl⟩
      exact AddSubgroup.subset_closure ⟨u * v, U.mul_mem hu hv, Units.val_mul u v⟩
    · rw [mul_zero]; exact AddSubgroup.zero_mem _
    · intro b₁ b₂ _ _ hb₁ hb₂
      rw [mul_add]; exact AddSubgroup.add_mem _ hb₁ hb₂
    · intro b₁ _ hb₁
      rw [mul_neg]; exact AddSubgroup.neg_mem _ hb₁
  · intro _; rw [zero_mul]; exact AddSubgroup.zero_mem _
  · intro a₁ a₂ _ _ ha₁ ha₂ hb'
    rw [add_mul]; exact AddSubgroup.add_mem _ (ha₁ hb') (ha₂ hb')
  · intro a₁ _ ha₁ hb'
    rw [neg_mul]; exact AddSubgroup.neg_mem _ (ha₁ hb')

private noncomputable def subgroupClosureSubfield {L : Type*} [Field L] [Finite L]
    (U : Subgroup Lˣ) : Subfield L where
  toAddSubgroup := AddSubgroup.closure (Units.val '' (U : Set Lˣ))
  one_mem' := AddSubgroup.subset_closure ⟨1, U.one_mem, Units.val_one⟩
  mul_mem' := mul_mem_addSubgroupClosure U
  inv_mem' {x} hx := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · set u : Lˣ := Units.mk0 x hx0
      have hord : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
      have hpow : x ^ orderOf u = 1 := by
        rw [← Units.val_mk0 hx0, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
      have hinv : x⁻¹ = x ^ (orderOf u - 1) := by
        apply mul_left_cancel₀ hx0
        rw [mul_inv_cancel₀ hx0, ← pow_succ', Nat.sub_add_cancel hord, hpow]
      rw [hinv]
      have hpow_mem : ∀ k : ℕ, x ^ k ∈ AddSubgroup.closure (Units.val '' (U : Set Lˣ)) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero]
          exact AddSubgroup.subset_closure ⟨1, U.one_mem, Units.val_one⟩
        | succ k ih =>
          rw [pow_succ]
          exact mul_mem_addSubgroupClosure U ih hx
      exact hpow_mem (orderOf u - 1)

/-- For a subgroup `U ≤ Lˣ` of a finite field `L`, the additive Cayley graph `addCayley U` is
connected if and only if `U` is not contained in any proper subfield of `L`. -/
theorem addCayley_subgroup_connected_iff {L : Type*} [Field L] [Finite L] (U : Subgroup Lˣ) :
    (SimpleGraph.addCayley (Units.val '' (U : Set Lˣ))).Connected ↔
      ∀ K : Subfield L, K ≠ ⊤ → ¬ (Units.val '' (U : Set Lˣ) ⊆ (K : Set L)) := by
  set S : Set L := Units.val '' (U : Set Lˣ)
  refine ⟨fun hconn K hK hsub ↦ ?_, fun hnot ↦ ?_⟩
  · apply hK
    ext a
    simp only [Subfield.mem_top, iff_true]
    obtain ⟨p⟩ := hconn 0 a
    suffices hwalk : ∀ {u v : L}, (SimpleGraph.addCayley S).Walk u v → u ∈ K → v ∈ K from
      hwalk p K.zero_mem
    intro u v p
    induction p with
    | nil => exact fun hu ↦ hu
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      have hadj := (SimpleGraph.addCayley_adj S x y).mp hxy
      rcases hadj.2 with h1 | h2
      · have hy : -x + y ∈ K := hsub h1
        simpa using K.add_mem hx hy
      · have hy : -y + x ∈ K := hsub h2
        simpa using K.sub_mem hx hy
  · let K₀ : Subfield L := subgroupClosureSubfield U
    have hK₀_top : K₀ = ⊤ := by
      by_contra hne
      apply hnot K₀ hne
      intro x hx
      exact AddSubgroup.subset_closure hx
    have hclosure : AddSubgroup.closure S = ⊤ := by
      ext x
      have hx : x ∈ (K₀ : Set L) := hK₀_top ▸ trivial
      simpa [K₀, S, subgroupClosureSubfield] using hx
    exact SimpleGraph.addCayley_connected_of_closure_eq_top hclosure

/-- For any nontrivial finite field extension `L / F`, the additive Cayley graph
`SimpleGraph.addCayley (pmNormOneSet F L)` is connected. -/
theorem addCayley_pmNormOneSet_connected {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : 1 < Module.finrank F L) :
    (SimpleGraph.addCayley (pmNormOneSet F L)).Connected := by
  rw [← coe_pmNormOneSubgroup, addCayley_subgroup_connected_iff]
  intro K hK hsub
  rw [coe_pmNormOneSubgroup] at hsub
  exact normOneSet_not_subset_subfield hLF K hK (normOneSet_subset_pmNormOneSet.trans hsub)

end Connectedness

/-! ### 3. Extensions of Degree At Least $4$ and Odd-Degree Zero Obstruction -/

section DegreeFourAndOdd

private lemma natCard_pow_eq_sub_one_le {L : Type*} [Field L] [Finite L] {e : ℕ} (he : 1 ≤ e)
    (hdvd : e ∣ Nat.card L - 1) {b : L} (hb : b ≠ 0) :
    Nat.card {u : L // u ^ e = b} ≤ e := by
  by_cases hex : ∃ u : L, u ^ e = b
  · exact (FiniteField.natCard_pow_fiber_of_exists he hdvd hb hex).le
  · rw [FiniteField.natCard_pow_fiber_of_not_exists hex]
    exact Nat.zero_le e

private lemma weil_error_add_two_mul_lt_card {q k : ℕ} (hq : 2 ≤ q) (hk : 4 ≤ k) :
    (((q - 1 : ℝ) - 1) * ((q - 1 : ℝ) - 2) * Real.sqrt (q ^ k : ℕ) + ((q - 1 : ℝ) - 1)) +
        2 * ((q : ℝ) - 1) <
      ((q ^ k : ℕ) : ℝ) := by
  set t : ℝ := Real.sqrt (q ^ k : ℕ)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (q ^ k : ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le hq with rfl | hq3
  · have h16 : (16 : ℕ) ≤ 2 ^ k := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h16r : (16 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h16
    push_cast
    norm_num
    linarith
  · have hq3_nat : 3 ≤ q := hq3
    have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3_nat
    have hq4_le_qk : q ^ 4 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
    have hq2_sq_le : ((q : ℝ) ^ 2) ^ 2 ≤ t ^ 2 := by
      rw [ht_sq]
      exact_mod_cast (show (q ^ 2) ^ 2 ≤ q ^ k by ring_nf; exact hq4_le_qk)
    have hq2_le_t : (q : ℝ) ^ 2 ≤ t := by nlinarith [sq_nonneg (q : ℝ)]
    have h9_le_q2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h3q_le_q2 : 3 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h5q_ge : (9 : ℝ) ≤ 5 * (q : ℝ) - 6 := by linarith
    have hdiff_factor : (9 : ℝ) ≤ t - ((q : ℝ) - 2) * ((q : ℝ) - 3) := by
      have hid : (q : ℝ) ^ 2 - ((q : ℝ) - 2) * ((q : ℝ) - 3) = 5 * (q : ℝ) - 6 := by ring
      linarith
    have hprod_ge : 27 * (q : ℝ) ≤ (t - ((q : ℝ) - 2) * ((q : ℝ) - 3)) * t := by
      have ht_ge_3q : 3 * (q : ℝ) ≤ t := by linarith
      nlinarith
    have h3q4_lt : 3 * (q : ℝ) - 4 < 27 * (q : ℝ) := by linarith
    have halg :
        t ^ 2 - ((((q - 1 : ℝ) - 1) * ((q - 1 : ℝ) - 2) * t + ((q - 1 : ℝ) - 1)) +
            2 * ((q : ℝ) - 1)) =
          (t - ((q : ℝ) - 2) * ((q : ℝ) - 3)) * t - (3 * (q : ℝ) - 4) := by
      ring
    linarith

/-- When `[L : F] ≥ 4`, every element `b : L` satisfies `x ^ (q - 1) - y ^ (q - 1) = b` or
`x ^ (q - 1) + y ^ (q - 1) = b` for some `x, y : Lˣ` (`q = Nat.card F`). -/
theorem exists_pow_sub_or_add_pow_eq_of_four_le {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 4 ≤ Module.finrank F L) (b : L) :
    ∃ x y : Lˣ,
      (x : L) ^ (Nat.card F - 1) - (y : L) ^ (Nat.card F - 1) = b ∨
        (x : L) ^ (Nat.card F - 1) + (y : L) ^ (Nat.card F - 1) = b := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype L := Fintype.ofFinite L
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1, 1, Or.inl (by simp)⟩
  · set q := Nat.card F
    set k := Module.finrank F L
    set e := q - 1
    have hq2 : 2 ≤ q := Finite.one_lt_card
    have he1 : 1 ≤ e := by omega
    have hcardL : Nat.card L = q ^ k := Module.natCard_eq_pow_finrank (K := F) (V := L)
    have hdvd : e ∣ Nat.card L - 1 := by
      rw [hcardL]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 k
    have hweil := FiniteField.abs_twoPowRepCount_sub_natCard_le he1 hdvd hb
    have hlow : (Nat.card L : ℝ) -
        (((e : ℝ) - 1) * ((e : ℝ) - 2) * Real.sqrt (Nat.card L) + ((e : ℝ) - 1)) ≤
        (FiniteField.twoPowRepCount L e b : ℝ) := by
      linarith [(abs_le.mp hweil).1]
    have herr := weil_error_add_two_mul_lt_card hq2 hLF
    have hq_cast : (e : ℝ) = (q : ℝ) - 1 := by
      dsimp only [e]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hgt_real : (2 * e : ℝ) < (FiniteField.twoPowRepCount L e b : ℝ) := by
      rw [← hcardL, ← hq_cast] at herr
      linarith
    have hgt : 2 * e < FiniteField.twoPowRepCount L e b := by
      exact_mod_cast hgt_real
    let S : Finset (L × L) := Finset.univ.filter fun p : L × L ↦ p.1 ^ e + p.2 ^ e = b
    let R : Finset L := Finset.univ.filter fun u : L ↦ u ^ e = b
    let Z₁ : Finset (L × L) := R.map ⟨fun u ↦ (u, 0), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    let Z₂ : Finset (L × L) := R.map ⟨fun u ↦ (0, u), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hR_le : R.card ≤ e := by
      have hR_eq : R.card = Nat.card {u : L // u ^ e = b} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hR_eq]
      exact natCard_pow_eq_sub_one_le he1 hdvd hb
    have hS_card : S.card = FiniteField.twoPowRepCount L e b := by
      rw [FiniteField.twoPowRepCount_eq_card_filter]
    have hZ_card : (Z₁ ∪ Z₂).card ≤ 2 * e := by
      calc (Z₁ ∪ Z₂).card
        _ ≤ Z₁.card + Z₂.card := Finset.card_union_le Z₁ Z₂
        _ = R.card + R.card := by simp [Z₁, Z₂]
        _ ≤ e + e := Nat.add_le_add hR_le hR_le
        _ = 2 * e := by omega
    have hne : (S \ (Z₁ ∪ Z₂)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle : S.card ≤ (Z₁ ∪ Z₂).card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨⟨u, v⟩, huv⟩ := hne
    simp only [Finset.mem_sdiff, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Z₁, Z₂, Finset.mem_map, R, not_or] at huv
    have huv_eq : u ^ e + v ^ e = b := huv.1
    have hu0 : u ≠ 0 := by
      intro h0
      apply huv.2.2
      refine ⟨v, ?_, Prod.ext h0.symm rfl⟩
      simpa [h0, zero_pow (by omega : e ≠ 0)] using huv_eq
    have hv0 : v ≠ 0 := by
      intro h0
      apply huv.2.1
      refine ⟨u, ?_, Prod.ext rfl h0.symm⟩
      simpa [h0, zero_pow (by omega : e ≠ 0)] using huv_eq
    exact ⟨Units.mk0 u hu0, Units.mk0 v hv0, Or.inr huv_eq⟩

/-- When `[L : F] ≥ 4`, every element `b : L` is a sum of two elements of `pmNormOneSet F L`. -/
theorem exists_add_eq_pmNormOneSet_of_four_le {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 4 ≤ Module.finrank F L) (b : L) :
    ∃ u v, u ∈ pmNormOneSet F L ∧ v ∈ pmNormOneSet F L ∧ u + v = b := by
  obtain ⟨x, y, hxy | hxy⟩ := exists_pow_sub_or_add_pow_eq_of_four_le hLF b
  · refine ⟨(x : L) ^ (Nat.card F - 1), -((y : L) ^ (Nat.card F - 1)), ?_, ?_, ?_⟩
    · refine normOneSet_subset_pmNormOneSet ?_
      rw [normOneSet_eq_range_pow_sub_one]
      exact ⟨x, rfl⟩
    · refine neg_mem_pmNormOneSet (normOneSet_subset_pmNormOneSet ?_)
      rw [normOneSet_eq_range_pow_sub_one]
      exact ⟨y, rfl⟩
    · simpa [sub_eq_add_neg] using hxy
  · refine ⟨(x : L) ^ (Nat.card F - 1), (y : L) ^ (Nat.card F - 1), ?_, ?_, hxy⟩
    · refine normOneSet_subset_pmNormOneSet ?_
      rw [normOneSet_eq_range_pow_sub_one]
      exact ⟨x, rfl⟩
    · refine normOneSet_subset_pmNormOneSet ?_
      rw [normOneSet_eq_range_pow_sub_one]
      exact ⟨y, rfl⟩

/-- When `[L : F] ≥ 4`, `L` has the `2`-sum property with respect to `pmNormOneSet F L`. -/
theorem hasTwoSumProperty_pmNormOneSet_of_four_le {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : 4 ≤ Module.finrank F L) :
    HasNSumProperty 2 (pmNormOneSet F L) := by
  intro b
  obtain ⟨u, v, hu, hv, huv⟩ := exists_add_eq_pmNormOneSet_of_four_le hLF b
  refine ⟨![u, v], fun i ↦ ?_, by simpa [Fin.sum_univ_two] using huv⟩
  fin_cases i
  · exact hu
  · exact hv

private lemma two_ne_zero_of_odd_natCard {F : Type*} [Field F]
    (hodd : Odd (Nat.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by decide)]
    refine ⟨by simpa using h2, fun m hm hm0 ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    simp
  have hdvd : 2 ∣ Nat.card F := hord ▸ addOrderOf_dvd_natCard (1 : F)
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma not_zero_mem_normOneSet_add_of_odd {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hodd_deg : Odd (Module.finrank F L)) (hodd_card : Odd (Nat.card F)) :
    ¬ ∃ u v, u ∈ normOneSet F L ∧ v ∈ normOneSet F L ∧ u + v = 0 := by
  rintro ⟨u, v, hu, hv, huv⟩
  rw [mem_normOneSet] at hu hv
  have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
  have hnorm_neg : Algebra.norm F (-u) = -1 := by
    rw [show -u = (-1 : L) * u by ring, map_mul, norm_neg_one_eq_neg_one_pow,
      Odd.neg_one_pow hodd_deg, hu, mul_one]
  have h1 : (1 : F) = -1 := by
    calc (1 : F) = Algebra.norm F v := hv.symm
      _ = Algebra.norm F (-u) := by rw [hv_eq]
      _ = -1 := hnorm_neg
  have h2 : (2 : F) = 0 := by linear_combination h1
  exact two_ne_zero_of_odd_natCard hodd_card h2

/-- If both `[L : F]` and `|F|` are odd, then `x ^ (|F| - 1) + y ^ (|F| - 1) = 0` has no
solution `(x, y) : Lˣ × Lˣ`. -/
theorem not_exists_pow_add_pow_eq_zero_of_odd {F L : Type*} [Field F] [Field L]
    [Finite L] [Algebra F L] (hodd_deg : Odd (Module.finrank F L))
    (hodd_card : Odd (Nat.card F)) :
    ¬ ∃ x y : Lˣ, (x : L) ^ (Nat.card F - 1) + (y : L) ^ (Nat.card F - 1) = 0 := by
  rintro ⟨x, y, hxy⟩
  apply not_zero_mem_normOneSet_add_of_odd hodd_deg hodd_card
  refine ⟨(x : L) ^ (Nat.card F - 1), (y : L) ^ (Nat.card F - 1), ?_, ?_, hxy⟩
  · rw [normOneSet_eq_range_pow_sub_one]; exact ⟨x, rfl⟩
  · rw [normOneSet_eq_range_pow_sub_one]; exact ⟨y, rfl⟩

end DegreeFourAndOdd

/-! ### 4. Cubic Extensions ($[L : F] = 3$) -/

section Cubic

open Polynomial
open scoped IntermediateField

private noncomputable def cubicNormPoly {F : Type*} [Field F] (A B : Fˣ) (t : F) : F[X] :=
  X ^ 3 - C t * X ^ 2 + C (t + (A : F) + (B : F) - 1) * X - C (A : F)

private lemma cubic_monic_and_natDegree {F : Type*} [Field F] (a b c : F) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by
  set r : F[X] := C a * X ^ 2 + C b * X + C c
  have h1 : (C a * X ^ 2).degree ≤ ((2 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow_le 2 a
  have h2 : (C b * X).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    simpa using degree_C_mul_X_pow_le 1 b
  have h3 : (C c).degree ≤ ((0 : ℕ) : WithBot ℕ) := degree_C_le
  have h12 : (C a * X ^ 2 + C b * X).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
    (degree_add_le _ _).trans (max_le h1 (h2.trans (WithBot.coe_le_coe.mpr (by decide))))
  have hr_deg : r.degree ≤ ((2 : ℕ) : WithBot ℕ) :=
    (degree_add_le _ _).trans (max_le h12 (h3.trans (WithBot.coe_le_coe.mpr (by decide))))
  have hr_lt : r.degree < ((3 : ℕ) : WithBot ℕ) :=
    hr_deg.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have hr_nat : r.natDegree < 3 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact natDegree_lt_iff_degree_lt hr0 |>.mpr hr_lt
  have hsplit : X ^ 3 + C a * X ^ 2 + C b * X + C c = X ^ 3 + r := by ring
  rw [hsplit]
  refine ⟨monic_X_pow_add hr_lt, ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hr_nat),
    natDegree_X_pow]

private lemma cubicNormPoly_monic {F : Type*} [Field F] (A B : Fˣ) (t : F) :
    (cubicNormPoly A B t).Monic := by
  have h := (cubic_monic_and_natDegree (-t) (t + (A : F) + (B : F) - 1) (-(A : F))).1
  simpa [cubicNormPoly, sub_eq_add_neg, C_neg] using h

private lemma cubicNormPoly_natDegree {F : Type*} [Field F] (A B : Fˣ) (t : F) :
    (cubicNormPoly A B t).natDegree = 3 := by
  have h := (cubic_monic_and_natDegree (-t) (t + (A : F) + (B : F) - 1) (-(A : F))).2
  simpa [cubicNormPoly, sub_eq_add_neg, C_neg] using h

private lemma cubicNormPoly_coeff_zero {F : Type*} [Field F] (A B : Fˣ) (t : F) :
    (cubicNormPoly A B t).coeff 0 = -(A : F) := by
  simp [cubicNormPoly, coeff_X]

private lemma cubicNormPoly_eval_zero {F : Type*} [Field F] (A B : Fˣ) (t : F) :
    (cubicNormPoly A B t).eval 0 ≠ 0 := by
  simp [cubicNormPoly, A.ne_zero]

private lemma cubicNormPoly_eval_one {F : Type*} [Field F] (A B : Fˣ) (t : F) :
    (cubicNormPoly A B t).eval 1 ≠ 0 := by
  have h : (cubicNormPoly A B t).eval 1 = (B : F) := by
    simp only [cubicNormPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  rw [h]
  exact B.ne_zero

private lemma cubicNormPoly_comp_one_sub {F : Type*} [Field F] (A B : Fˣ) (t : F) :
    -(cubicNormPoly A B t).comp (1 - X) =
      X ^ 3 + C (t - 3) * X ^ 2 + C ((A : F) + (B : F) - t + 2) * X + C (-(B : F)) := by
  rw [cubicNormPoly]
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [C_sub, C_add, C_neg, C_1, C_ofNat]
  ring

private lemma exists_irreducible_cubicNormPoly {F : Type*} [Field F] [Finite F] (A B : Fˣ) :
    ∃ t : F, Irreducible (cubicNormPoly A B t) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let t₀ : F → F := fun a ↦
    ((A : F) - a ^ 3 - ((A : F) + (B : F) - 1) * a) / (a - a ^ 2)
  let dom : Finset F := Finset.univ \ {0, 1}
  let bad : Finset F := dom.image t₀
  have h2_le : 2 ≤ Fintype.card F := by
    rw [← Nat.card_eq_fintype_card]
    exact Finite.one_lt_card
  have hpair : ({0, 1} : Finset F).card = 2 := by
    rw [Finset.card_pair zero_ne_one]
  have hdom_lt : dom.card < Fintype.card F := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hpair]
    omega
  have hbad_lt : bad.card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact (Finset.card_image_le).trans_lt hdom_lt
  have hdiff_ne : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨t, ht⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at ht
  refine ⟨t, irreducible_of_degree_le_three_of_not_isRoot ?_ fun a ha ↦ ?_⟩
  · rw [Finset.mem_Icc, cubicNormPoly_natDegree]
    decide
  · rw [IsRoot.def] at ha
    by_cases ha0 : a = 0
    · exact cubicNormPoly_eval_zero A B t (ha0 ▸ ha)
    · by_cases ha1 : a = 1
      · exact cubicNormPoly_eval_one A B t (ha1 ▸ ha)
      · have hadenom : a - a ^ 2 ≠ 0 := by
          rw [show a - a ^ 2 = a * (1 - a) by ring]
          exact mul_ne_zero ha0 (sub_ne_zero.mpr (Ne.symm ha1))
        have heval : (cubicNormPoly A B t).eval a =
            t * (a - a ^ 2) - ((A : F) - a ^ 3 - ((A : F) + (B : F) - 1) * a) := by
          simp only [cubicNormPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
          ring
        have ht_eq : t = t₀ a := by
          apply eq_div_of_mul_eq hadenom
          linear_combination heval.symm.trans ha
        apply ht.2
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [ha0, ha1]⟩, ht_eq.symm⟩

private lemma exists_root_cubicNormPoly {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [Algebra F L] (hLF : Module.finrank F L = 3) (A B : Fˣ) :
    ∃ t : F, ∃ w : L, Irreducible (cubicNormPoly A B t) ∧ aeval w (cubicNormPoly A B t) = 0 := by
  obtain ⟨t, ht⟩ := exists_irreducible_cubicNormPoly A B
  let _ : Fact (Irreducible (cubicNormPoly A B t)) := ⟨ht⟩
  have hfin_adj : Module.finrank F (AdjoinRoot (cubicNormPoly A B t)) = 3 := by
    rw [(AdjoinRoot.powerBasis ht.ne_zero).finrank, AdjoinRoot.powerBasis_dim ht.ne_zero,
      cubicNormPoly_natDegree]
  have hdvd : Module.finrank F (AdjoinRoot (cubicNormPoly A B t)) ∣ Module.finrank F L := by
    rw [hfin_adj, hLF]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  refine ⟨t, φ (AdjoinRoot.root (cubicNormPoly A B t)), ht, ?_⟩
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

private lemma adjoin_one_sub_eq {F L : Type*} [Field F] [Field L] [Algebra F L] (w : L) :
    F⟮1 - w⟯ = F⟮w⟯ := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact F⟮w⟯.sub_mem F⟮w⟯.one_mem (IntermediateField.mem_adjoin_simple_self F w)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have hw_mem : (1 : L) - (1 - w) ∈ F⟮1 - w⟯ :=
      F⟮1 - w⟯.sub_mem F⟮1 - w⟯.one_mem (IntermediateField.mem_adjoin_simple_self F (1 - w))
    rwa [sub_sub_cancel] at hw_mem

private lemma norm_eq_neg_one_pow_mul_coeff_zero {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] {x : L} (hfin : Module.finrank F⟮x⟯ L = 1) :
    Algebra.norm F x = (-1 : F) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0 := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hmin : minpoly F (IntermediateField.AdjoinSimple.gen F x) = minpoly F x :=
    (minpoly.algebraMap_eq (algebraMap F⟮x⟯ L).injective
      (IntermediateField.AdjoinSimple.gen F x)).symm
  rw [Algebra.norm_eq_norm_adjoin F x, hfin, pow_one,
    ← IntermediateField.adjoin.powerBasis_gen hx,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hx),
    IntermediateField.adjoin.powerBasis_dim hx, IntermediateField.adjoin.powerBasis_gen hx, hmin]

/-- In a cubic extension `L / F` of finite fields (`[L : F] = 3`), for any `A, B : Fˣ`, there
exists `w : L` satisfying `Algebra.norm F w = A` and `Algebra.norm F (1 - w) = B`. -/
theorem exists_norm_and_norm_one_sub_of_finrank_three {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 3) (A B : Fˣ) :
    ∃ w : L, Algebra.norm F w = (A : F) ∧ Algebra.norm F (1 - w) = (B : F) := by
  obtain ⟨t, w, ht, haeval_w⟩ := exists_root_cubicNormPoly hLF A B
  have hw_int : IsIntegral F w := Algebra.IsIntegral.isIntegral w
  have hmin_w : minpoly F w = cubicNormPoly A B t :=
    (minpoly.eq_of_irreducible_of_monic ht haeval_w (cubicNormPoly_monic A B t)).symm
  have hfin_Fw : Module.finrank F F⟮w⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hw_int, hmin_w, cubicNormPoly_natDegree]
  have hfin_wL : Module.finrank F⟮w⟯ L = 1 := by
    have hmul := Module.finrank_mul_finrank F F⟮w⟯ L
    rw [hfin_Fw, hLF] at hmul
    omega
  have hnorm_w : Algebra.norm F w = (A : F) := by
    rw [norm_eq_neg_one_pow_mul_coeff_zero hfin_wL, hmin_w, cubicNormPoly_natDegree,
      cubicNormPoly_coeff_zero]
    ring
  let g : F[X] := -(cubicNormPoly A B t).comp (1 - X)
  have hg_eq : g = X ^ 3 + C (t - 3) * X ^ 2 + C ((A : F) + (B : F) - t + 2) * X +
      C (-(B : F)) :=
    cubicNormPoly_comp_one_sub A B t
  have hg_monic : g.Monic := by
    rw [hg_eq]
    exact (cubic_monic_and_natDegree _ _ _).1
  have hg_deg : g.natDegree = 3 := by
    rw [hg_eq]
    exact (cubic_monic_and_natDegree _ _ _).2
  have hg_coeff0 : g.coeff 0 = -(B : F) := by
    rw [hg_eq]
    simp [coeff_X]
  have haeval_one_sub : aeval (1 - w) g = 0 := by
    dsimp only [g]
    rw [map_neg, aeval_comp, map_sub, map_one, aeval_X, sub_sub_cancel, haeval_w, neg_zero]
  have hadj_eq : F⟮1 - w⟯ = F⟮w⟯ := adjoin_one_sub_eq w
  have h1w_int : IsIntegral F (1 - w) := Algebra.IsIntegral.isIntegral (1 - w)
  have hmin_1w_deg : (minpoly F (1 - w)).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank h1w_int, hadj_eq, hfin_Fw]
  have hfin_1wL : Module.finrank F⟮1 - w⟯ L = 1 := by
    have hmul := Module.finrank_mul_finrank F F⟮1 - w⟯ L
    have hdeg : Module.finrank F F⟮1 - w⟯ = 3 := by rw [hadj_eq, hfin_Fw]
    rw [hdeg, hLF] at hmul
    omega
  have hmin_1w : minpoly F (1 - w) = g :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h1w_int) hg_monic
      (minpoly.dvd F (1 - w) haeval_one_sub) (by rw [hg_deg, hmin_1w_deg])).symm
  have hnorm_1w : Algebra.norm F (1 - w) = (B : F) := by
    rw [norm_eq_neg_one_pow_mul_coeff_zero hfin_1wL, hmin_1w, hg_deg, hg_coeff0]
    ring
  exact ⟨w, hnorm_w, hnorm_1w⟩

/-- In a cubic extension `L / F` of finite fields (`[L : F] = 3`), every nonzero element of `L` is
a sum of two elements of `normOneSet F L`. -/
theorem exists_add_eq_normOneSet_of_finrank_three {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : Module.finrank F L = 3) {b : L} (hb : b ≠ 0) :
    ∃ u v, u ∈ normOneSet F L ∧ v ∈ normOneSet F L ∧ u + v = b := by
  have hc : Algebra.norm F b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  let cU : Fˣ := Units.mk0 (Algebra.norm F b) hc
  obtain ⟨w, hw1, hw2⟩ := exists_norm_and_norm_one_sub_of_finrank_three hLF cU⁻¹ cU⁻¹
  refine ⟨b * w, b * (1 - w), ?_, ?_, by ring⟩
  · rw [mem_normOneSet, map_mul, hw1]
    simp [cU, hc]
  · rw [mem_normOneSet, map_mul, hw2]
    simp [cU, hc]

/-- In a cubic extension `L / F` of finite fields (`[L : F] = 3`), every element of `L` is a sum of
two elements of `pmNormOneSet F L`. -/
theorem exists_add_eq_pmNormOneSet_of_finrank_three {F L : Type*} [Field F] [Finite F] [Field L]
    [Finite L] [Algebra F L] (hLF : Module.finrank F L = 3) (b : L) :
    ∃ u v, u ∈ pmNormOneSet F L ∧ v ∈ pmNormOneSet F L ∧ u + v = b := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1, -1, one_mem_pmNormOneSet, neg_one_mem_pmNormOneSet, add_neg_cancel 1⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := exists_add_eq_normOneSet_of_finrank_three hLF hb
    exact ⟨u, v, normOneSet_subset_pmNormOneSet hu, normOneSet_subset_pmNormOneSet hv, huv⟩

/-- In a cubic extension `L / F` of finite fields (`[L : F] = 3`), `L` has the `2`-sum property
with respect to `pmNormOneSet F L`. -/
theorem hasTwoSumProperty_pmNormOneSet_of_finrank_three {F L : Type*} [Field F] [Finite F]
    [Field L] [Finite L] [Algebra F L] (hLF : Module.finrank F L = 3) :
    HasNSumProperty 2 (pmNormOneSet F L) := by
  intro b
  obtain ⟨u, v, hu, hv, huv⟩ := exists_add_eq_pmNormOneSet_of_finrank_three hLF b
  refine ⟨![u, v], fun i ↦ ?_, by simpa [Fin.sum_univ_two] using huv⟩
  fin_cases i
  · exact hu
  · exact hv

/-- In a cubic extension `L / F` where `|F|` is odd, `0` cannot be written as a sum of two
elements of `normOneSet F L`. -/
theorem not_zero_mem_normOneSet_add_of_finrank_three_odd {F L : Type*} [Field F]
    [Field L] [Algebra F L] (hLF : Module.finrank F L = 3)
    (hodd : Odd (Nat.card F)) :
    ¬ ∃ u v, u ∈ normOneSet F L ∧ v ∈ normOneSet F L ∧ u + v = 0 :=
  not_zero_mem_normOneSet_add_of_odd (hLF ▸ (by decide : Odd 3)) hodd

end Cubic

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete cubic extension witness over `ZMod 3`: `GaloisField 3 3 / ZMod 3` has connected
additive Cayley graph for `pmNormOneSet`. -/
theorem addCayley_pmNormOneSet_connected_galoisField_three_three :
    (SimpleGraph.addCayley (pmNormOneSet (ZMod 3) (GaloisField 3 3))).Connected :=
  addCayley_pmNormOneSet_connected
    (by rw [GaloisField.finrank 3 (by decide)]; decide)

/-- Concrete cubic extension witness over `ZMod 3`: every element of `GaloisField 3 3` is a sum
of two elements of `pmNormOneSet (ZMod 3) (GaloisField 3 3)`. -/
theorem exists_add_eq_pmNormOneSet_galoisField_three_three (b : GaloisField 3 3) :
    ∃ u v, u ∈ pmNormOneSet (ZMod 3) (GaloisField 3 3) ∧
      v ∈ pmNormOneSet (ZMod 3) (GaloisField 3 3) ∧ u + v = b :=
  exists_add_eq_pmNormOneSet_of_finrank_three (GaloisField.finrank 3 (by decide)) b

/-- Concrete odd-characteristic cubic obstruction witness: `0` is not a sum of two elements of
`normOneSet (ZMod 3) (GaloisField 3 3)`. -/
theorem not_zero_mem_normOneSet_add_galoisField_three_three :
    ¬ ∃ u v, u ∈ normOneSet (ZMod 3) (GaloisField 3 3) ∧
      v ∈ normOneSet (ZMod 3) (GaloisField 3 3) ∧ u + v = 0 :=
  not_zero_mem_normOneSet_add_of_finrank_three_odd (GaloisField.finrank 3 (by decide))
    (by rw [Nat.card_zmod]; decide)

/-- Concrete degree-`4` witness over `ZMod 2`: every element of `GaloisField 2 4` is a sum of two
elements of `pmNormOneSet (ZMod 2) (GaloisField 2 4)` (which equals `normOneSet`). -/
theorem exists_add_eq_pmNormOneSet_galoisField_two_four (b : GaloisField 2 4) :
    ∃ u v, u ∈ pmNormOneSet (ZMod 2) (GaloisField 2 4) ∧
      v ∈ pmNormOneSet (ZMod 2) (GaloisField 2 4) ∧ u + v = b :=
  exists_add_eq_pmNormOneSet_of_four_le (by rw [GaloisField.finrank 2 (by decide)]) b

end Witnesses

end Papers.arxiv_2607_00404

