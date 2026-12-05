module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jun Qing, "The 2-Domination Number and the
Upper Median Degree: A Proof of Graffiti.pc Conjecture 387", arXiv:2607.27246 (v1),
https://arxiv.org/abs/2607.27246. Original paper copyright (c) 2026 Jun Qing, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2607_27246/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Minimal Linear Dependence and Nodal Polynomials

This module develops the theory of minimally linearly dependent indexed families in modules and
establishes the nodal-polynomial cardinality bounds used to upper-bound the 2-domination number
of finite simple graphs.

Given a finite set `B`, pairwise distinct nodes `a : α → K` on `B`, and `t`-element subsets
`A₁, ..., Aᵣ ⊆ B` whose monic nodal polynomials `pᵢ(X) = ∏_{z ∈ Aᵢ} (X - a_z)` are minimally
linearly dependent over a field `K`, we prove:
1. `2 ≤ r ≤ t + 2`;
2. every element of `B \ ⋂ᵢ Aᵢ` belongs to at most `r - 2` of the sets `A₁, ..., Aᵣ`;
3. `|⋂ᵢ Aᵢ| ≤ t + 2 - r`.

## Main declarations

* `Papers.arxiv_2607_27246.IsMinimalLinearDep`: an indexed family `v : ι → M` is linearly
  dependent over `R` while every proper subfamily is linearly independent over `R`.
* `Papers.arxiv_2607_27246.isMinimalLinearDep_iff_minimal`,
  `Papers.arxiv_2607_27246.isMinimalLinearDep_iff_forall_ne`,
  `Papers.arxiv_2607_27246.isMinimalLinearDep_comp_equiv`,
  `Papers.arxiv_2607_27246.isMinimalLinearDep_comp_linearMap_iff`: structural characterizations and
  invariance properties of minimal linear dependence.
* `Papers.arxiv_2607_27246.exists_finset_subset_isMinimalLinearDep`: every finite linearly
  dependent subfamily contains an inclusion-minimal linearly dependent `Finset` subfamily.
* `Papers.arxiv_2607_27246.IsMinimalLinearDep.two_le_card`: a minimally linearly dependent
  finite family of nonzero vectors over a division ring has size at least `2`.
* `Papers.arxiv_2607_27246.IsMinimalLinearDep.exists_forall_ne_zero_sum_smul_eq_zero`: a
  minimally linearly dependent finite family over a ring admits a linear dependence in which every
  coefficient is nonzero.
* `Papers.arxiv_2607_27246.nodalPoly`: the monic nodal product polynomial `∏ z ∈ A, (X - C (a z))`.
* `Papers.arxiv_2607_27246.not_linearIndepOn_of_mem_degreeLE`: any family of at least `t + 2`
  polynomials in `Polynomial.degreeLE K t` over a division ring `K` is linearly dependent.
* `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds_field`,
  `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds`: cardinality and multiplicity bounds
  for minimally linearly dependent nodal polynomials over any field `K` and over `ℝ`.
* `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_finset_bounds`: `Finset`-indexed form
  producing the finite intersection `P ⊆ B` directly for combinatorial applications.
* `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds_three_example`: concrete witness on
  `B = {0, 1, 2}`, `t = 1`, `r = 3` attaining all three bounds simultaneously.

## Source correspondence

* Lemma 2 (`\label{lem:polynomial}`): `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds`
  (over `ℝ`) and `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_bounds_field` (over an
  arbitrary field `K`), with finite-subfamily extraction
  `Papers.arxiv_2607_27246.exists_finset_subset_isMinimalLinearDep`, dimension bound
  `Papers.arxiv_2607_27246.not_linearIndepOn_of_mem_degreeLE`, and `Finset`-indexed
  specialization `Papers.arxiv_2607_27246.nodalPoly_minimalLinearDep_finset_bounds`.
-/

public section

namespace Papers.arxiv_2607_27246

section MinimalLinearDep

/-- An indexed family `v : ι → M` is **minimally linearly dependent** over `R` if it is
linearly dependent over `R`, while every proper subfamily is linearly independent over `R`. -/
def IsMinimalLinearDep (R : Type*) {ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (v : ι → M) : Prop :=
  ¬ LinearIndependent R v ∧ ∀ S : Set ι, S ⊂ Set.univ → LinearIndepOn R v S

theorem isMinimalLinearDep_def (R : Type*) {ι M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (v : ι → M) :
    IsMinimalLinearDep R v =
      (¬ LinearIndependent R v ∧ ∀ S : Set ι, S ⊂ Set.univ → LinearIndepOn R v S) := by
  rfl

section Semiring

variable {R ι κ β M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

@[grind =]
theorem isMinimalLinearDep_iff {v : ι → M} :
    IsMinimalLinearDep R v ↔
      ¬ LinearIndependent R v ∧ ∀ S : Set ι, S ⊂ Set.univ → LinearIndepOn R v S := by
  rfl

/-- A minimally linearly dependent family is not linearly independent. -/
theorem IsMinimalLinearDep.not_linearIndependent {v : ι → M} (h : IsMinimalLinearDep R v) :
    ¬ LinearIndependent R v :=
  h.1

/-- Every proper subfamily of a minimally linearly dependent family is linearly independent. -/
theorem IsMinimalLinearDep.linearIndepOn_of_ssubset_univ {v : ι → M} (h : IsMinimalLinearDep R v)
    {S : Set ι} (hS : S ⊂ Set.univ) : LinearIndepOn R v S :=
  h.2 S hS

/-- Minimal linear dependence of `v` is equivalent to `Set.univ` being inclusion-minimal among
subsets `S : Set ι` on which `v` is not linearly independent. -/
theorem isMinimalLinearDep_iff_minimal {v : ι → M} :
    IsMinimalLinearDep R v ↔ Minimal (fun S : Set ι ↦ ¬ LinearIndepOn R v S) Set.univ := by
  rw [Set.minimal_iff_forall_ssubset, linearIndepOn_univ_iff, isMinimalLinearDep_iff]
  simp only [not_not]

/-- Minimal linear dependence of `v` is equivalent to linear dependence of `v` together with
linear independence of every single-index deletion `{i | i ≠ j}`. -/
theorem isMinimalLinearDep_iff_forall_ne {v : ι → M} :
    IsMinimalLinearDep R v ↔
      ¬ LinearIndependent R v ∧ ∀ j : ι, LinearIndepOn R v {i | i ≠ j} := by
  have hmono : ∀ ⦃s t : Set ι⦄, ¬ LinearIndepOn R v t → t ⊆ s → ¬ LinearIndepOn R v s :=
    fun _ _ ht hts hs ↦ ht (hs.mono hts)
  rw [isMinimalLinearDep_iff_minimal, Set.minimal_iff_forall_sdiff_singleton hmono,
    linearIndepOn_univ_iff]
  refine and_congr_right' ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := not_not.mp (h j (Set.mem_univ j))
    convert hj using 1
    ext i
    simp
  · rw [not_not]
    convert h j using 1
    ext i
    simp

/-- Minimal linear dependence is invariant under reindexing along an equivalence. -/
theorem isMinimalLinearDep_comp_equiv (e : κ ≃ ι) {v : ι → M} :
    IsMinimalLinearDep R (v ∘ e) ↔ IsMinimalLinearDep R v := by
  simp only [isMinimalLinearDep_iff_forall_ne, linearIndependent_equiv e]
  refine and_congr_right' ⟨fun h j ↦ ?_, fun h k ↦ ?_⟩
  · let e' : {x : κ | x ≠ e.symm j} ≃ {i : ι | i ≠ j} :=
      { toFun := fun x ↦ ⟨e x.1, fun heq ↦ x.2 (e.injective (by simpa using heq))⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun heq ↦ y.2 (by simpa using congrArg e heq)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    exact (linearIndependent_equiv e').mp (h (e.symm j))
  · let e' : {x : κ | x ≠ k} ≃ {i : ι | i ≠ e k} :=
      { toFun := fun x ↦ ⟨e x.1, fun heq ↦ x.2 (e.injective heq)⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun heq ↦ y.2 (by simpa using congrArg e heq)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    exact (linearIndependent_equiv e').mpr (h (e k))

private lemma linearIndependent_comp_linearMap_iff {f : M →ₗ[R] N} (hf : Function.Injective f)
    {v : ι → M} : LinearIndependent R (f ∘ v) ↔ LinearIndependent R v := by
  have hmap : ∀ c : ι →₀ R,
      Finsupp.linearCombination R (f ∘ v) c = f (Finsupp.linearCombination R v c) := by
    intro c
    simp [Finsupp.linearCombination_apply, map_finsuppSum]
  rw [linearIndependent_iff_injective_finsuppLinearCombination,
    linearIndependent_iff_injective_finsuppLinearCombination]
  refine ⟨fun h c₁ c₂ hc ↦ h (by rw [hmap, hmap, hc]),
    fun h c₁ c₂ hc ↦ h (hf (by rwa [← hmap, ← hmap]))⟩

/-- Post-composing a family with an injective `R`-linear map preserves and reflects minimal
linear dependence. -/
theorem isMinimalLinearDep_comp_linearMap_iff {f : M →ₗ[R] N} (hf : Function.Injective f)
    {v : ι → M} : IsMinimalLinearDep R (f ∘ v) ↔ IsMinimalLinearDep R v := by
  simp only [isMinimalLinearDep_iff]
  exact and_congr (not_congr (linearIndependent_comp_linearMap_iff hf))
    (forall_congr' fun S ↦ imp_congr_right fun _ ↦
      linearIndependent_comp_linearMap_iff hf (v := fun x : S ↦ v x.1))

/-- Every finite family `H : Finset β` on which `p` is not linearly independent contains a
`Finset` subset `C ⊆ H` whose restriction is minimally linearly dependent. -/
theorem exists_finset_subset_isMinimalLinearDep {H : Finset β} {p : β → M}
    (hH : ¬ LinearIndepOn R p (H : Set β)) :
    ∃ C ⊆ H, IsMinimalLinearDep R (fun x : C ↦ p x.1) := by
  classical
  obtain ⟨C, hCH, hCmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun C : Finset β ↦ ¬ LinearIndepOn R p (C : Set β)) H hH
  refine ⟨C, hCH, ?_⟩
  rw [isMinimalLinearDep_iff]
  refine ⟨hCmin.prop, fun S hS ↦ ?_⟩
  let C' : Finset β := (C.attach.filter fun x ↦ x ∈ S).map ⟨Subtype.val, Subtype.val_injective⟩
  have hC'sub : C' ⊂ C := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
    · rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩
      exact x.2
    · obtain ⟨y₀, _, hy₀⟩ := Set.exists_of_ssubset hS
      have hmem : y₀.1 ∈ C' := by
        rw [heq]
        exact y₀.2
      rcases Finset.mem_map.mp hmem with ⟨z, hz, hzy⟩
      have hzy' : z = y₀ := Subtype.ext hzy
      subst hzy'
      exact hy₀ (Finset.mem_filter.mp hz).2
  have hC'li : LinearIndepOn R p (C' : Set β) := not_not.mp (hCmin.not_prop_of_lt hC'sub)
  let e : S ≃ C' :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr
        ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_attach C x.1, x.2⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hC'sub.subset y.2⟩, by
        rcases Finset.mem_map.mp y.2 with ⟨z, hz, hzy⟩
        have hzy' : z = ⟨y.1, hC'sub.subset y.2⟩ := Subtype.ext hzy
        subst hzy'
        exact (Finset.mem_filter.mp hz).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (linearIndependent_equiv e).mpr hC'li

end Semiring

section Ring

variable {R ι M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every minimally linearly dependent finite family over a ring admits a linear dependence
relation in which every scalar coefficient is nonzero. -/
theorem IsMinimalLinearDep.exists_forall_ne_zero_sum_smul_eq_zero [Fintype ι] {v : ι → M}
    (hmin : IsMinimalLinearDep R v) :
    ∃ c : ι → R, (∀ i, c i ≠ 0) ∧ ∑ i, c i • v i = 0 := by
  classical
  obtain ⟨c, hsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hmin.not_linearIndependent
  refine ⟨c, fun j hj ↦ ?_, hsum⟩
  have hli : LinearIndepOn R v ((Finset.univ.erase j : Finset ι) : Set ι) := by
    convert (isMinimalLinearDep_iff_forall_ne.mp hmin).2 j using 1
    ext i
    simp
  have hsum_erase : ∑ i ∈ Finset.univ.erase j, c i • v i = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ c i • v i) (Finset.mem_univ j)
    rw [hj, zero_smul, zero_add, hsum] at hadd
    exact hadd
  have hall := linearIndepOn_finset_iff.mp hli c hsum_erase
  by_cases hij : i₀ = j
  · exact hi₀ (hij ▸ hj)
  · exact hi₀ (hall i₀ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩))

end Ring

section DivisionRing

variable {K ι M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

/-- A minimally linearly dependent finite family of nonzero vectors over a division ring has
cardinality at least `2`. -/
theorem IsMinimalLinearDep.two_le_card [Fintype ι] {v : ι → M}
    (hmin : IsMinimalLinearDep K v) (hv : ∀ i, v i ≠ 0) :
    2 ≤ Fintype.card ι := by
  by_contra hlt
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply hmin.not_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsingle : ∑ j, g j • v j = g i • v i :=
    Finset.sum_eq_single i (fun j _ hij ↦ absurd (Subsingleton.elim j i) hij)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hsingle] at hg
  by_contra hgi
  exact hv i (by simpa [inv_smul_smul₀ hgi] using congrArg ((g i)⁻¹ • ·) hg)

end DivisionRing

end MinimalLinearDep

section NodalPoly

open Polynomial

section CommRing

variable {α R : Type*} [CommRing R]

/-- The monic nodal polynomial $\prod_{z \in A} (X - a_z)$ associated to a finite subset `A`
and node assignment `a`. -/
noncomputable def nodalPoly (a : α → R) (A : Finset α) : R[X] :=
  ∏ z ∈ A, (Polynomial.X - Polynomial.C (a z))

theorem nodalPoly_def (a : α → R) (A : Finset α) :
    nodalPoly a A = ∏ z ∈ A, (X - C (a z)) := by
  rfl

@[simp]
theorem nodalPoly_empty (a : α → R) : nodalPoly a (∅ : Finset α) = 1 := by
  simp [nodalPoly]

/-- Every nodal polynomial `nodalPoly a A` is monic. -/
theorem nodalPoly_monic (a : α → R) (A : Finset α) : (nodalPoly a A).Monic :=
  monic_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C (a z)

/-- Over a nontrivial commutative ring, every nodal polynomial is nonzero. -/
theorem nodalPoly_ne_zero [Nontrivial R] (a : α → R) (A : Finset α) : nodalPoly a A ≠ 0 :=
  (nodalPoly_monic a A).ne_zero

@[simp, grind =]
theorem eval_nodalPoly (a : α → R) (A : Finset α) (x : R) :
    (nodalPoly a A).eval x = ∏ z ∈ A, (x - a z) := by
  simp [nodalPoly, eval_prod]

/-- Over a nontrivial commutative ring, `nodalPoly a A` has degree equal to `A.card`. -/
@[simp]
theorem natDegree_nodalPoly [Nontrivial R] (a : α → R) (A : Finset α) :
    (nodalPoly a A).natDegree = A.card := by
  rw [nodalPoly, natDegree_prod_of_monic A (fun z ↦ X - C (a z)) fun z _ ↦ monic_X_sub_C (a z)]
  simp

/-- The nodal polynomial `nodalPoly a A` lies in `Polynomial.degreeLE R A.card`. -/
theorem nodalPoly_mem_degreeLE (a : α → R) (A : Finset α) :
    nodalPoly a A ∈ degreeLE R A.card := by
  rw [mem_degreeLE, nodalPoly_def]
  calc (∏ z ∈ A, (X - C (a z))).degree
    _ ≤ ∑ z ∈ A, (X - C (a z)).degree := degree_prod_le A fun z ↦ X - C (a z)
    _ ≤ A.card • (1 : WithBot ℕ) :=
        Finset.sum_le_card_nsmul A _ 1 fun z _ ↦ degree_X_sub_C_le (a z)
    _ = A.card := nsmul_one A.card

/-- Factoring `nodalPoly a A` along a subset `P ⊆ A` splits off `nodalPoly a P`. -/
theorem nodalPoly_eq_mul_sdiff [DecidableEq α] (a : α → R) {P A : Finset α} (hPA : P ⊆ A) :
    nodalPoly a A = nodalPoly a P * nodalPoly a (A \ P) := by
  rw [nodalPoly, nodalPoly, nodalPoly, mul_comm, Finset.prod_sdiff hPA]

end CommRing

section IsDomain

variable {α R : Type*} [CommRing R] [IsDomain R]

/-- When `a` is injective on `S` and `A ⊆ S`, evaluating `nodalPoly a A` at `a z` for `z ∈ S`
vanishes if and only if `z ∈ A`. -/
theorem eval_nodalPoly_eq_zero_iff {a : α → R} {S : Set α} (ha : Set.InjOn a S) {A : Finset α}
    (hAS : (A : Set α) ⊆ S) {z : α} (hz : z ∈ S) :
    (nodalPoly a A).eval (a z) = 0 ↔ z ∈ A := by
  rw [eval_nodalPoly, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨u, hu, hsub⟩ ↦ ?_, fun hzA ↦ ⟨z, hzA, sub_self (a z)⟩⟩
  have heq : z = u := ha hz (hAS hu) (sub_eq_zero.mp hsub)
  exact heq ▸ hu

end IsDomain

end NodalPoly

section PolynomialBounds

open Polynomial

private lemma card_le_succ_of_linearIndependent_mem_degreeLE {ι K : Type*} [DivisionRing K]
    [Fintype ι] {t : ℕ} {q : ι → K[X]} (hq : ∀ i, q i ∈ degreeLE K t)
    (hli : LinearIndependent K q) : Fintype.card ι ≤ t + 1 := by
  let f : (Fin (t + 1) → K) →ₗ[K] K[X] :=
    (degreeLT K (t + 1)).subtype.comp (degreeLTEquiv K (t + 1)).symm.toLinearMap
  let q₀ : ι → Fin (t + 1) → K := fun i ↦
    degreeLTEquiv K (t + 1) ⟨q i, degreeLT_succ_eq_degreeLE (R := K) (n := t) ▸ hq i⟩
  have hcomp : f ∘ q₀ = q := by
    ext i : 1
    simp [f, q₀]
  have hli₀ : LinearIndependent K q₀ := LinearIndependent.of_comp f (hcomp ▸ hli)
  simpa using hli₀.fintype_card_le_finrank

private lemma r_le_add_two_of_isMinimalLinearDep_mem_degreeLE {K : Type*} [DivisionRing K]
    {t r : ℕ} {q : Fin r → K[X]} (hne : ∀ i, q i ≠ 0) (hq : ∀ i, q i ∈ degreeLE K t)
    (hmin : IsMinimalLinearDep K q) : 2 ≤ r ∧ r ≤ t + 2 := by
  have hr2 : 2 ≤ r := by
    simpa using hmin.two_le_card hne
  let j₀ : Fin r := ⟨0, by omega⟩
  have hset : ({i : Fin r | i ≠ j₀} : Set (Fin r)) =
      ((Finset.univ.erase j₀ : Finset (Fin r)) : Set (Fin r)) := by
    ext i
    simp
  have hli : LinearIndepOn K q ((Finset.univ.erase j₀ : Finset (Fin r)) : Set (Fin r)) := by
    rw [← hset]
    exact (isMinimalLinearDep_iff_forall_ne.mp hmin).2 j₀
  have hcard_le : Fintype.card (Finset.univ.erase j₀ : Finset (Fin r)) ≤ t + 1 :=
    card_le_succ_of_linearIndependent_mem_degreeLE (fun x ↦ hq x.1) hli
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin] at hcard_le
  omega

/-- Any finite family `H : Finset β` of at least `t + 2` polynomials in
`Polynomial.degreeLE K t` over a division ring `K` is linearly dependent. -/
theorem not_linearIndepOn_of_mem_degreeLE {β K : Type*} [DivisionRing K] {H : Finset β}
    {t : ℕ} {p : β → K[X]} (hcard : t + 2 ≤ H.card)
    (hdeg : ∀ x ∈ H, p x ∈ Polynomial.degreeLE K t) :
    ¬ LinearIndepOn K p (H : Set β) := by
  intro hli
  have hle : Fintype.card H ≤ t + 1 :=
    card_le_succ_of_linearIndependent_mem_degreeLE (fun x ↦ hdeg x.1 x.2) hli
  rw [Fintype.card_coe] at hle
  omega

/-- Let `B` be a finite set, `a : α → K` be injective on `B` over a field `K`, and
`A₁, ..., Aᵣ` be `t`-element subsets of `B` whose nodal polynomials `nodalPoly a (A i)` are
minimally linearly dependent over `K`. Writing `P = ⋂ᵢ Aᵢ`, one has `2 ≤ r ≤ t + 2`, every
element of `B \ P` lies in at most `r - 2` of the sets `Aᵢ`, and `|P| ≤ t + 2 - r`. -/
theorem nodalPoly_minimalLinearDep_bounds_field {α K : Type*} [Field K] {B : Finset α}
    {t r : ℕ} {a : α → K} (ha : Set.InjOn a (B : Set α)) {A : Fin r → Finset α}
    (hAB : ∀ i, A i ⊆ B) (hAt : ∀ i, (A i).card = t)
    (hmin : IsMinimalLinearDep K (fun i : Fin r ↦ nodalPoly a (A i))) :
    (2 ≤ r ∧ r ≤ t + 2) ∧
      (∀ z ∈ (B : Set α) \ ⋂ i, (A i : Set α), {i : Fin r | z ∈ A i}.ncard ≤ r - 2) ∧
      (⋂ i, (A i : Set α)).ncard ≤ t + 2 - r := by
  classical
  have hdeg : ∀ i : Fin r, nodalPoly a (A i) ∈ degreeLE K t := fun i ↦
    hAt i ▸ nodalPoly_mem_degreeLE a (A i)
  have hr_bounds : 2 ≤ r ∧ r ≤ t + 2 :=
    r_le_add_two_of_isMinimalLinearDep_mem_degreeLE
      (fun i ↦ nodalPoly_ne_zero a (A i)) hdeg hmin
  refine ⟨hr_bounds, ?_, ?_⟩
  · intro z hz
    rcases hz with ⟨hzB, hzP⟩
    rw [Set.mem_iInter, not_forall] at hzP
    rcases hzP with ⟨j₀, hj₀⟩
    let S : Set (Fin r) := {i : Fin r | z ∈ A i}
    have hsum_card : S.ncard + Sᶜ.ncard = r := by
      simpa using Set.ncard_add_ncard_compl S
    have hj₀_compl : j₀ ∈ Sᶜ := hj₀
    have hc_pos : 1 ≤ Sᶜ.ncard := (Set.ncard_pos (Set.toFinite Sᶜ)).mpr ⟨j₀, hj₀_compl⟩
    have hc_ne_one : Sᶜ.ncard ≠ 1 := by
      intro hc1
      rcases Set.ncard_eq_one.mp hc1 with ⟨j₁, hj₁⟩
      have hj₁_eq : j₀ = j₁ := Set.mem_singleton_iff.mp (hj₁ ▸ hj₀_compl)
      subst hj₁_eq
      obtain ⟨c, hc_ne, hc_sum⟩ := hmin.exists_forall_ne_zero_sum_smul_eq_zero
      have heval : (evalRingHom (a z)) (∑ i : Fin r, c i • nodalPoly a (A i)) = 0 := by
        rw [hc_sum, map_zero]
      rw [map_sum] at heval
      have hsingle : ∑ i : Fin r, (evalRingHom (a z)) (c i • nodalPoly a (A i)) =
          c j₀ * (nodalPoly a (A j₀)).eval (a z) := by
        rw [Finset.sum_eq_single j₀]
        · rw [← C_mul', coe_evalRingHom, eval_mul, eval_C]
        · intro i _ hij
          have hiS : i ∈ S := by
            by_contra hiSc
            exact hij (Set.mem_singleton_iff.mp (hj₁ ▸ hiSc))
          have hz_eval : (nodalPoly a (A i)).eval (a z) = 0 :=
            (eval_nodalPoly_eq_zero_iff ha (Finset.coe_subset.mpr (hAB i)) hzB).mpr hiS
          rw [← C_mul', coe_evalRingHom, eval_mul, eval_C, hz_eval, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      rw [hsingle, mul_eq_zero] at heval
      rcases heval with hcj₀ | hpj₀
      · exact hc_ne j₀ hcj₀
      · exact hj₀ ((eval_nodalPoly_eq_zero_iff ha (Finset.coe_subset.mpr (hAB j₀)) hzB).mp hpj₀)
    change S.ncard ≤ r - 2
    omega
  · let i₀ : Fin r := ⟨0, by omega⟩
    let P : Finset α := B.filter (fun z ↦ ∀ i : Fin r, z ∈ A i)
    have hP_coe : (P : Set α) = ⋂ i : Fin r, (A i : Set α) := by
      ext z
      simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_iInter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hAB i₀ (h i₀), h⟩⟩
    have hPA : ∀ i : Fin r, P ⊆ A i := fun i z hz ↦ (Finset.mem_filter.mp hz).2 i
    have hP_le_t : P.card ≤ t := hAt i₀ ▸ Finset.card_le_card (hPA i₀)
    let g : K[X] := nodalPoly a P
    have hg_inj : Function.Injective (LinearMap.mulLeft K g) :=
      mul_right_injective₀ (nodalPoly_ne_zero a P)
    have hcomp_eq : (LinearMap.mulLeft K g) ∘ (fun i : Fin r ↦ nodalPoly a (A i \ P)) =
        fun i : Fin r ↦ nodalPoly a (A i) := by
      ext i : 1
      exact (nodalPoly_eq_mul_sdiff a (hPA i)).symm
    have hmin_quot : IsMinimalLinearDep K (fun i : Fin r ↦ nodalPoly a (A i \ P)) :=
      (isMinimalLinearDep_comp_linearMap_iff hg_inj).mp (hcomp_eq ▸ hmin)
    have hdeg_quot : ∀ i : Fin r, nodalPoly a (A i \ P) ∈ degreeLE K (t - P.card) := by
      intro i
      have hcard_sdiff : (A i \ P).card = t - P.card := by
        rw [Finset.card_sdiff_of_subset (hPA i), hAt i]
      exact hcard_sdiff ▸ nodalPoly_mem_degreeLE a (A i \ P)
    have hr_quot : 2 ≤ r ∧ r ≤ (t - P.card) + 2 :=
      r_le_add_two_of_isMinimalLinearDep_mem_degreeLE
        (fun i ↦ nodalPoly_ne_zero a (A i \ P)) hdeg_quot hmin_quot
    have hncard_P : (⋂ i : Fin r, (A i : Set α)).ncard = P.card := by
      rw [← hP_coe, Set.ncard_coe_finset]
    omega

/-- Let `B` be a finite set, `a : α → ℝ` assign pairwise distinct real numbers to the elements
of `B`, and `A₁, ..., Aᵣ` be `t`-element subsets of `B` whose nodal polynomials
`pᵢ(X) = ∏_{z ∈ Aᵢ} (X - a_z)` are minimally linearly dependent over `ℝ`. Writing
`P = ⋂ᵢ Aᵢ`, one has `2 ≤ r ≤ t + 2`, every element of `B \ P` belongs to at most `r - 2` of
the sets `A₁, ..., Aᵣ`, and `|P| ≤ t + 2 - r`. -/
theorem nodalPoly_minimalLinearDep_bounds {α : Type*} {B : Finset α} {t r : ℕ}
    {a : α → ℝ} (ha : Set.InjOn a (B : Set α)) {A : Fin r → Finset α}
    (hAB : ∀ i, A i ⊆ B) (hAt : ∀ i, (A i).card = t)
    (hmin : IsMinimalLinearDep ℝ (fun i : Fin r ↦ nodalPoly a (A i))) :
    (2 ≤ r ∧ r ≤ t + 2) ∧
      (∀ z ∈ (B : Set α) \ ⋂ i, (A i : Set α), {i : Fin r | z ∈ A i}.ncard ≤ r - 2) ∧
      (⋂ i, (A i : Set α)).ncard ≤ t + 2 - r :=
  nodalPoly_minimalLinearDep_bounds_field ha hAB hAt hmin

/-- `Finset`-indexed form of `nodalPoly_minimalLinearDep_bounds`: for a finite index set
`C : Finset β` of minimally linearly dependent real nodal polynomials on `t`-element subsets of
`B`, there exists a `Finset` intersection `P ⊆ B` satisfying `2 ≤ C.card ≤ t + 2`, the
`C.card - 2` multiplicity bound outside `P`, and `P.card ≤ t + 2 - C.card`. -/
theorem nodalPoly_minimalLinearDep_finset_bounds {α β : Type*} {B : Finset α} {C : Finset β}
    {t : ℕ} {a : α → ℝ} (ha : Set.InjOn a (B : Set α)) {A : β → Finset α}
    (hAB : ∀ x ∈ C, A x ⊆ B) (hAt : ∀ x ∈ C, (A x).card = t)
    (hmin : IsMinimalLinearDep ℝ (fun x : C ↦ nodalPoly a (A x.1))) :
    ∃ P : Finset α,
      (P : Set α) = (⋂ x : C, (A x.1 : Set α)) ∧
      P ⊆ B ∧
      (2 ≤ C.card ∧ C.card ≤ t + 2) ∧
      (∀ z ∈ B, z ∉ P → {x ∈ (C : Set β) | z ∈ A x}.ncard ≤ C.card - 2) ∧
      P.card ≤ t + 2 - C.card := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin C.card ≃ C) := ⟨Fintype.equivOfCardEq (by simp)⟩
  have hmin_fin : IsMinimalLinearDep ℝ (fun i : Fin C.card ↦ nodalPoly a (A (e i).1)) :=
    (isMinimalLinearDep_comp_equiv (R := ℝ) (v := fun x : C ↦ nodalPoly a (A x.1)) e).mpr hmin
  obtain ⟨hr_bounds, hmult, hinter⟩ := nodalPoly_minimalLinearDep_bounds ha
    (fun i ↦ hAB (e i).1 (e i).2) (fun i ↦ hAt (e i).1 (e i).2) hmin_fin
  have hiInter_eq : (⋂ i : Fin C.card, (A (e i).1 : Set α)) = ⋂ x : C, (A x.1 : Set α) := by
    ext z
    simp only [Set.mem_iInter]
    exact ⟨fun h x ↦ by simpa using h (e.symm x), fun h i ↦ h (e i)⟩
  let i₀ : Fin C.card := ⟨0, by omega⟩
  let P : Finset α := B.filter (fun z ↦ ∀ x : C, z ∈ A x.1)
  have hP_coe : (P : Set α) = ⋂ x : C, (A x.1 : Set α) := by
    ext z
    simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_iInter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hAB (e i₀).1 (e i₀).2 (h (e i₀)), h⟩⟩
  refine ⟨P, hP_coe, Finset.filter_subset _ B, hr_bounds, ?_, ?_⟩
  · intro z hzB hzP
    have hz_diff : z ∈ (B : Set α) \ ⋂ i : Fin C.card, (A (e i).1 : Set α) := by
      refine ⟨Finset.mem_coe.mpr hzB, ?_⟩
      rw [hiInter_eq, ← hP_coe, Finset.mem_coe]
      exact hzP
    have hle := hmult z hz_diff
    have himg : ((fun i : Fin C.card ↦ (e i).1) '' {i : Fin C.card | z ∈ A (e i).1}) =
        {x ∈ (C : Set β) | z ∈ A x} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(e i).2, hi⟩
      · rintro ⟨hxC, hzx⟩
        exact ⟨e.symm ⟨x, hxC⟩, by simpa using hzx, by simp⟩
    have hinj : Function.Injective (fun i : Fin C.card ↦ (e i).1) :=
      Subtype.val_injective.comp e.injective
    rw [← himg, Set.ncard_image_of_injective _ hinj]
    exact hle
  · have hcard_P : P.card = (⋂ i : Fin C.card, (A (e i).1 : Set α)).ncard := by
      rw [hiInter_eq, ← hP_coe, Set.ncard_coe_finset]
    omega

/-- Concrete sharp witness for `nodalPoly_minimalLinearDep_bounds` on `B = {0, 1, 2}`, `t = 1`,
`r = 3`, `a = Nat.cast`, and `A = ![{0}, {1}, {2}]`, corresponding to the minimal dependence
`X - 2 (X - 1) + (X - 2) = 0` and attaining all three bounds simultaneously. -/
theorem nodalPoly_minimalLinearDep_bounds_three_example :
    let B : Finset ℕ := {0, 1, 2}
    let A : Fin 3 → Finset ℕ := ![{0}, {1}, {2}]
    IsMinimalLinearDep ℝ (fun i : Fin 3 ↦ nodalPoly (Nat.cast : ℕ → ℝ) (A i)) ∧
      ((2 ≤ 3 ∧ 3 ≤ 1 + 2) ∧
        (∀ z ∈ (B : Set ℕ) \ ⋂ i, (A i : Set ℕ), {i : Fin 3 | z ∈ A i}.ncard ≤ 3 - 2) ∧
        (⋂ i, (A i : Set ℕ)).ncard ≤ 1 + 2 - 3) := by
  let B : Finset ℕ := {0, 1, 2}
  let A : Fin 3 → Finset ℕ := ![{0}, {1}, {2}]
  have ha : Set.InjOn (Nat.cast : ℕ → ℝ) (B : Set ℕ) := Nat.cast_injective.injOn
  have hAB : ∀ i : Fin 3, A i ⊆ B := by
    intro i
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide
  have hAt : ∀ i : Fin 3, (A i).card = 1 := by
    intro i
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide
  have hp0 : nodalPoly (Nat.cast : ℕ → ℝ) (A 0) = X := by
    simp [A, nodalPoly]
  have hp1 : nodalPoly (Nat.cast : ℕ → ℝ) (A 1) = X - 1 := by
    simp [A, nodalPoly]
  have hp2 : nodalPoly (Nat.cast : ℕ → ℝ) (A 2) = X - 2 := by
    simp [A, nodalPoly]
  have hmin : IsMinimalLinearDep ℝ (fun i : Fin 3 ↦ nodalPoly (Nat.cast : ℕ → ℝ) (A i)) := by
    rw [isMinimalLinearDep_iff_forall_ne]
    refine ⟨?_, ?_⟩
    · rw [Fintype.not_linearIndependent_iff]
      let c : Fin 3 → ℝ := ![1, -2, 1]
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = -2 := rfl
      have hc2 : c 2 = 1 := rfl
      refine ⟨c, ?_, 0, by rw [hc0]; norm_num⟩
      rw [Fin.sum_univ_three, hc0, hc1, hc2, hp0, hp1, hp2, ← C_mul', ← C_mul', ← C_mul']
      simp only [map_one, map_neg, map_ofNat]
      ring
    · have hpair : ∀ u v : Fin 3, u ≠ v →
          LinearIndepOn ℝ (fun i : Fin 3 ↦ nodalPoly (Nat.cast : ℕ → ℝ) (A i))
            (({u, v} : Finset (Fin 3)) : Set (Fin 3)) := by
        intro u v huv
        rw [linearIndepOn_finset_iff]
        intro f hf i hi
        rw [Finset.sum_pair huv] at hf
        have heu : (evalRingHom (u : ℝ)) (f u • nodalPoly (Nat.cast : ℕ → ℝ) (A u) +
            f v • nodalPoly (Nat.cast : ℕ → ℝ) (A v)) = 0 := by
          rw [hf, map_zero]
        have hev : (evalRingHom (v : ℝ)) (f u • nodalPoly (Nat.cast : ℕ → ℝ) (A u) +
            f v • nodalPoly (Nat.cast : ℕ → ℝ) (A v)) = 0 := by
          rw [hf, map_zero]
        have hdiag : ∀ w : Fin 3,
            (nodalPoly (Nat.cast : ℕ → ℝ) (A w)).eval (w : ℝ) = 0 := by
          intro w
          match w with
          | 0 => simp [A]
          | 1 => simp [A]
          | 2 => simp [A]
        have hoff : ∀ x w : Fin 3,
            (nodalPoly (Nat.cast : ℕ → ℝ) (A w)).eval (x : ℝ) =
              ((x : ℕ) : ℝ) - ((w : ℕ) : ℝ) := by
          intro x w
          match w with
          | 0 => simp [A]
          | 1 => simp [A]
          | 2 => simp [A]
        rw [map_add, ← C_mul', ← C_mul', coe_evalRingHom, eval_mul, eval_C, eval_mul, eval_C,
          hdiag u, hoff u v, mul_zero, zero_add, mul_eq_zero] at heu
        rw [map_add, ← C_mul', ← C_mul', coe_evalRingHom, eval_mul, eval_C, eval_mul, eval_C,
          hoff v u, hdiag v, mul_zero, add_zero, mul_eq_zero] at hev
        have huv_ne : ((u : ℕ) : ℝ) - ((v : ℕ) : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne huv))
        have hvu_ne : ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne huv.symm))
        have hfv : f v = 0 := heu.resolve_right huv_ne
        have hfu : f u = 0 := hev.resolve_right hvu_ne
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hfu
        · exact Finset.mem_singleton.mp hi' ▸ hfv
      intro j
      have hset : ∀ a b c : Fin 3,
          ({i : Fin 3 | i ≠ a} = (({b, c} : Finset (Fin 3)) : Set (Fin 3))) ↔
            ∀ i : Fin 3, (i ≠ a ↔ i = b ∨ i = c) := by
        intro a b c
        simp [Set.ext_iff]
      match j with
      | 0 =>
        have h0 : ({i : Fin 3 | i ≠ 0} : Set (Fin 3)) =
            (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
          rw [hset]; decide
        rw [h0]; exact hpair 1 2 (by decide)
      | 1 =>
        have h1 : ({i : Fin 3 | i ≠ 1} : Set (Fin 3)) =
            (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
          rw [hset]; decide
        rw [h1]; exact hpair 0 2 (by decide)
      | 2 =>
        have h2 : ({i : Fin 3 | i ≠ 2} : Set (Fin 3)) =
            (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
          rw [hset]; decide
        rw [h2]; exact hpair 0 1 (by decide)
  exact ⟨hmin, nodalPoly_minimalLinearDep_bounds ha hAB hAt hmin⟩

end PolynomialBounds

end Papers.arxiv_2607_27246

end
