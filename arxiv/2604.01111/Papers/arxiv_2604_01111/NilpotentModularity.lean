module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Further results on modularity in evolution algebras", arXiv:2604.01111,
   https://arxiv.org/abs/2604.01111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01111.Defs
public import Papers.arxiv_2604_01111.FlagModularity
public import PaperLib.Algebra.EvolutionAlgebra.NaturalVector
public import PaperLib.FieldTheory.OrderedField.EuclideanField.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
import PaperLib.Algebra.EvolutionAlgebra.NilpotentComplete
import PaperLib.Algebra.EvolutionAlgebra.NilpotentPath
import PaperLib.Algebra.EvolutionAlgebra.Structure
import PaperLib.Algebra.EvolutionAlgebra.Support
import PaperLib.Algebra.NonAssoc.Series
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nilpotent Modularity and Equivalence with Completeness

Formalization of Section 3 (`\label{sec:3}`, lines 246–380) of *Further results on modularity in
evolution algebras* (`arXiv:2604.01111`):
- **Square-zero elements & rank** (Ladra–Páez-Guillán–Pérez-Rodríguez 2025):
  `mem_annihilator_of_mul_self_eq_zero_of_isModularLattice`,
  `linearIndependent_mul_self_of_isNilpotent_of_isModularLattice`,
  `finrank_squareSubmodule_eq_card_mul_self_ne_zero_of_isNilpotent_of_isModularLattice`.
- **Necessary condition & real counterexample**: `mem_submoduleSupport_annihilator_iff`,
  `not_exists_mul_self_mem_annihilator_of_isNilpotent_of_isModularLattice`, `remark34Matrix`,
  `Remark34Alg`, `isNilpotent_remark34Alg`, `remark34Alg_real_witness`, `remark34SubalgE3`,
  `remark34SubalgE1E3`, `remark34SubalgE2E3`, `remark34SubalgLinE3`,
  `remark34Alg_real_subalgebras_classification`, `isModularLattice_remark34Alg_real`.
- **Maximal index, path completeness & TFAE equivalence**:
  `superdiag_ne_zero_of_isNilpotent_of_isModularLattice_of_finrank_annihilator_le_one`,
  `isNilpotentOfIndex_of_isNilpotent_of_isModularLattice_of_finrank_annihilator_le_one`,
  `isComplete_ofMatrix_of_strictlyUpperTriangular_superdiag`,
  `exists_iso_zero_or_nilMax_of_isNilpotent_of_isModularLattice`, `nilpotent_modularity_tfae`,
  `isModularLattice_iff_isComplete_of_isNilpotent`, `nilpotent_modularity_tfae_complex`,
  `nilpotent_modularity_complex_pos_witness`, `not_isModularLattice_remark34Alg_complex`.

## Source correspondence

`modularity_evolution.tex` (`arXiv:2604.01111`, Section 3,
lines 246–380: `\label{prop:nec_mod}`, Remark 3.4, `\label{th:equiv_mod}`, Remark 3.6).
-/

namespace Papers.arxiv_2604_01111

open EvolutionAlgebra NonAssocAlgebra

public section

/-! ### 1. Square-zero elements and rank of `M_B(E)` -/

section SquareZeroAndRank

private lemma exists_strictlyUpperTriangular_basis
    {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
    (hE : IsEvolutionAlgebra K E) (hnil : IsNilpotent K E) {n : ℕ}
    (hdim : Module.finrank K E = n) :
    ∃ b : Module.Basis (Fin n) K E,
      IsNaturalBasis b ∧ ∀ i j : Fin n, structureMatrix b i j ≠ 0 → i < j := by
  obtain ⟨ι, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hE
  have : Finite ι := Module.Finite.finite_basis b₀; let _ : Fintype ι := Fintype.ofFinite ι
  let eq₀ : ι ≃ Fin n :=
    (Fintype.equivFin ι).trans (finCongr (by rw [← Module.finrank_eq_card_basis b₀, hdim]))
  let b₁ : Module.Basis (Fin n) K E := b₀.reindex eq₀
  have hb₁ : IsNaturalBasis b₁ := fun i j hij ↦ by
    simp only [b₁, Module.Basis.reindex_apply]; exact hb₀ _ _ fun h ↦ hij (eq₀.symm.injective h)
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b₁ hb₁).mp hnil
  let eq₁ : Fin n ≃ Fin n := e.trans (finCongr (Fintype.card_fin n))
  refine ⟨b₁.reindex eq₁, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Module.Basis.reindex_apply]; exact hb₁ _ _ fun h ↦ hij (eq₁.symm.injective h)
  · simp only [structureMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply] at hij
    exact Fin.lt_def.mpr (by simpa [eq₁] using Fin.lt_def.mp (he _ _ hij))

private lemma mul_eq_sum_univ_basis {ι K E : Type*} [Fintype ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    {b : Module.Basis ι K E} (hb : IsNaturalBasis b) (x y : E) :
    x * y = ∑ i : ι, (b.repr x i * b.repr y i) • (b i * b i) := by
  rw [hb.mul_eq_sum_repr]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ by
    rw [Finsupp.notMem_support_iff.mp hni, zero_mul, zero_smul]

private lemma span_singleton_mul_closed {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] {u : E} (hu : u * u = 0) :
    ∀ x y : E, x ∈ Submodule.span K {u} → y ∈ Submodule.span K {u} →
      x * y ∈ Submodule.span K {u} := fun x y hx hy ↦ by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_mul_assoc, mul_smul_comm, hu, smul_zero, smul_zero]; exact Submodule.zero_mem _

/-- In a finite-dimensional nilpotent evolution algebra `E` over a field `K` of characteristic
`≠ 2` whose subalgebra lattice is modular, every square-zero element (`u * u = 0`) lies in the
two-sided annihilator `annihilator K E` (Ladra–Páez-Guillán–Pérez-Rodríguez 2025). -/
theorem mem_annihilator_of_mul_self_eq_zero_of_isModularLattice
    {K E : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] [FiniteDimensional K E]
    (hE : IsEvolutionAlgebra K E) (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    {u : E} (hu : u * u = 0) : u ∈ annihilator K E := by
  classical
  obtain ⟨b, hb, hupper⟩ := exists_strictlyUpperTriangular_basis hE hnil rfl
  by_contra hu_nmem
  rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb,
    mem_span_image_iff_support_subset, Set.not_subset] at hu_nmem
  obtain ⟨r, hr_supp, hbr⟩ := hu_nmem
  have hur : b.repr u r ≠ 0 := mem_support_iff.mp (Finset.mem_coe.mp hr_supp)
  let v : E := u - (2 * b.repr u r) • b r
  have hv_sq : v * v = 0 := by
    rw [mul_eq_sum_univ_basis hb v v, ← hu, mul_eq_sum_univ_basis hb u u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hir : i = r
    · subst hir
      rw [show b.repr v i = -b.repr u i by
        simp only [v, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_eq_same, mul_one]; ring, neg_mul_neg]
    · rw [show b.repr v i = b.repr u i by
        simp only [v, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_eq_of_ne hir, mul_zero, sub_zero]]
  have huv : u * v = -(2 * b.repr u r ^ 2) • (b r * b r) := by
    rw [show u * v = u * u - (2 * b.repr u r) • (u * b r) by simp only [v, mul_sub, mul_smul_comm],
      hu, zero_sub, hb.mul_basis_eq_smul_mul_self u r, smul_smul, ← neg_smul]; congr 1; ring
  let U := Submodule.toNonUnitalSubalgebra (Submodule.span K {u}) (span_singleton_mul_closed hu)
  let V := Submodule.toNonUnitalSubalgebra (Submodule.span K {v}) (span_singleton_mul_closed hv_sq)
  have hqi := (isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable
    hnil.isLeftNilpotent.isSolvable).mp hmod U
  have huv_mem : u * v ∈ (U ⊔ V).toSubmodule := (U ⊔ V).mul_mem
    ((le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span (Set.mem_singleton u)))
    ((le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span (Set.mem_singleton v)))
  rw [(isQuasiIdeal_iff K E U).mp hqi V] at huv_mem
  have hbr_mem : b r * b r ∈ Submodule.span K {u} ⊔ Submodule.span K {v} := by
    have hsmul := (Submodule.span K {u} ⊔ Submodule.span K {v}).smul_mem
      (-(2 * b.repr u r ^ 2))⁻¹ huv_mem
    rwa [huv, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (NeZero.ne 2)
      (pow_ne_zero 2 hur))), one_smul] at hsmul
  obtain ⟨_, hx, _, hy, hxy⟩ := Submodule.mem_sup.mp hbr_mem
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hcomb : b r * b r = (α + β) • u - (2 * β * b.repr u r) • b r := by
    rw [← hxy]; dsimp only [v]; module
  have hdiag : structureMatrix b r r = 0 := by by_contra h0; exact lt_irrefl r (hupper r r h0)
  have hcoord_r := congrArg (fun x ↦ b.repr x r) hcomb
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
    Finsupp.single_eq_same, mul_one, ← structureMatrix_apply, hdiag] at hcoord_r
  set c₁ : K := α + β
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by
    have hβ0 : 2 * β * b.repr u r = 0 := by simpa [h0] using hcoord_r.symm
    rw [h0, zero_smul, hβ0, zero_smul, sub_zero] at hcomb; exact hbr hcomb
  have hu_eq : u = b.repr u r • b r + c₁⁻¹ • (b r * b r) := by
    rw [(sub_eq_zero.mp hcoord_r.symm).symm] at hcomb
    have hsmul := congrArg (c₁⁻¹ • ·) hcomb
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc₁_ne, one_smul, smul_smul, ← mul_assoc,
      inv_mul_cancel₀ hc₁_ne, one_mul] at hsmul; rw [hsmul]; abel
  have hsupp_ne : (support b (b r * b r)).Nonempty := support_nonempty_iff.mpr hbr
  let m : Fin (Module.finrank K E) := (support b (b r * b r)).min' hsupp_ne
  have hu_repr : ∀ i : Fin (Module.finrank K E), i ≠ r →
      b.repr u i = c₁⁻¹ * b.repr (b r * b r) i := fun i hir ↦ by
    rw [hu_eq]; simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      b.repr_self, Finsupp.single_eq_of_ne hir, mul_zero, zero_add]
  have huu_m : (∑ i : Fin (Module.finrank K E),
      (b.repr u i * b.repr u i) * structureMatrix b i m) = 0 := by
    have h0 : Finsupp.applyAddHom m (b.repr (u * u)) = 0 := by rw [hu, map_zero, map_zero]
    rw [mul_eq_sum_univ_basis hb u u, map_sum, map_sum] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
      structureMatrix_apply]
  rw [Finset.sum_eq_single r] at huu_m
  · exact mul_ne_zero (mul_ne_zero hur hur) (mem_support_iff.mp (Finset.min'_mem _ hsupp_ne)) huu_m
  · intro i _ hir
    by_cases him : b.repr (b r * b r) i = 0
    · rw [hu_repr i hir, him, mul_zero, zero_mul, zero_mul]
    · have him_zero : structureMatrix b i m = 0 := by
        by_contra hnz; exact not_lt_of_ge (Finset.min'_le _ i (mem_support_iff.mpr him))
          (hupper i m hnz)
      rw [him_zero, mul_zero]
  · intro hni; exact (hni (Finset.mem_univ r)).elim

/-- **Basis-square linear independence** (Ladra–Páez-Guillán–Pérez-Rodríguez 2025): over a
quadratically closed field `K` of characteristic `≠ 2`, in any finite-dimensional nilpotent modular
evolution algebra `E` with natural basis `b`, `{b i * b i | b i * b i ≠ 0}` is `K`-linearly
independent. -/
theorem linearIndependent_mul_self_of_isNilpotent_of_isModularLattice
    {ι K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) :
    LinearIndependent K (fun i : {i : ι // b i * b i ≠ 0} ↦ b i.1 * b i.1) := by
  rw [linearIndependent_iff']; intro s c hsum i₀ hi₀; by_contra hc₀
  have hsqrt : ∀ i : {i : ι // b i * b i ≠ 0}, ∃ e : K, e ^ 2 = c i := fun i ↦ by
    obtain ⟨e, he⟩ := IsQuadraticallyClosed.isSquare (c i); exact ⟨e, by rw [sq, he]⟩
  choose e he using hsqrt; let v : E := ∑ i ∈ s, e i • b i.1
  have hv_sq : v * v = 0 := by
    calc v * v = ∑ i ∈ s, e i • b i.1 * (∑ j ∈ s, e j • b j.1) := Finset.sum_mul _ _ _
      _ = ∑ i ∈ s, c i • (b i.1 * b i.1) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, Finset.sum_eq_single i]
          · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, he i]
          · intro j _ hji; rw [smul_mul_assoc, mul_smul_comm, smul_smul,
              hb i.1 j.1 (Subtype.coe_ne_coe.mpr hji.symm), smul_zero]
          · intro hni; exact (hni ‹_›).elim
      _ = 0 := hsum
  have hmul_zero : v * b i₀.1 = 0 := (mem_annihilator_iff.mp
    (mem_annihilator_of_mul_self_eq_zero_of_isModularLattice (IsEvolutionAlgebra.of_basis b hb)
      hnil hmod hv_sq) (b i₀.1)).1
  rw [Finset.sum_mul, Finset.sum_eq_single i₀] at hmul_zero
  · rw [smul_mul_assoc] at hmul_zero
    have he₀ : e i₀ ≠ 0 := fun h ↦ hc₀ (by simpa [h] using (he i₀).symm)
    exact i₀.2 (by simpa [inv_smul_smul₀ he₀] using congrArg ((e i₀)⁻¹ • ·) hmul_zero)
  · intro j _ hji; rw [smul_mul_assoc, hb j.1 i₀.1 (Subtype.coe_ne_coe.mpr hji), smul_zero]
  · intro hni; exact (hni hi₀).elim

/-- **Rank of the evolution operator** (Ladra–Páez-Guillán–Pérez-Rodríguez 2025): in a
finite-dimensional nilpotent modular evolution algebra over a quadratically closed field of
characteristic `≠ 2`, `dim(E²)` equals the number of basis vectors with `b i * b i ≠ 0`. -/
theorem finrank_squareSubmodule_eq_card_mul_self_ne_zero_of_isNilpotent_of_isModularLattice
    {ι K E : Type*} [Finite ι] [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hnil : IsNilpotent K E) (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) :
    Module.finrank K (squareSubmodule K E) = Nat.card {i : ι // b i * b i ≠ 0} := by
  classical
  have : FiniteDimensional K E := Module.Finite.of_basis b; let _ : Fintype ι := Fintype.ofFinite ι
  have hli := linearIndependent_mul_self_of_isNilpotent_of_isModularLattice hnil hmod b hb
  have hspan : squareSubmodule K E =
      Submodule.span K (Set.range fun i : {i : ι // b i * b i ≠ 0} ↦ b i.1 * b i.1) := by
    rw [squareSubmodule_eq_span_mul_self b hb]; refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ Submodule.subset_span ⟨i.1, hi⟩)
    rintro _ ⟨i, rfl⟩
    by_cases h0 : b i * b i = 0
    · dsimp only; rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h0⟩, rfl⟩
  rw [hspan, Module.finrank_eq_card_basis (Module.Basis.span hli), Nat.card_eq_fintype_card]

end SquareZeroAndRank

/-! ### 2. Necessary condition for modularity -/

section NecessaryModularity

private noncomputable def annihilatorIdeal (K E : Type*) [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] : NonAssocAlgebra.Ideal K E :=
  NonAssocAlgebra.Ideal.ofMulMem (annihilator K E)
    (fun a x hx ↦ by rw [(mem_annihilator_iff.mp hx a).2]; exact Submodule.zero_mem _)
    (fun x hx a ↦ by rw [(mem_annihilator_iff.mp hx a).1]; exact Submodule.zero_mem _)

/-- Relative to any natural basis `b` of a finite-dimensional evolution algebra, an index `i`
belongs to `submoduleSupport b (annihilator K E)` if and only if `b i * b i = 0`. -/
theorem mem_submoduleSupport_annihilator_iff
    {ι K E : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (i : ι) :
    i ∈ submoduleSupport b (annihilator K E) ↔ b i * b i = 0 := by
  rw [mem_submoduleSupport_iff,
    Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb]
  exact ⟨fun ⟨x, hx, hxi⟩ ↦
      (mem_span_image_iff_support_subset b {j : ι | b j * b j = 0} x).mp hx hxi,
    fun hbi ↦ ⟨b i, Submodule.subset_span ⟨i, hbi, rfl⟩,
      by rw [support_basis]; exact Finset.mem_singleton_self i⟩⟩

private lemma eq_of_mul_self_ne_zero_mem_annihilator
    {ι K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) {i j : ι}
    (hi : b i * b i ≠ 0) (hj : b j * b j ≠ 0)
    (hia : b i * b i ∈ annihilator K E) (hja : b j * b j ∈ annihilator K E) : i = j := by
  classical
  by_contra hne
  let u₀ : E := b i + b j; let v₀ : E := b i - b j; let w : E := b i * b i + b j * b j
  have hw_ann : w ∈ annihilator K E := Submodule.add_mem _ hia hja
  have hmul_span : ∀ z : E, z * z = w →
      ∀ x y : E, x ∈ Submodule.span K {z, w} → y ∈ Submodule.span K {z, w} →
        x * y ∈ Submodule.span K {z, w} := fun z hz x y hx hy ↦ by
    obtain ⟨a₁, c₁, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a₂, c₂, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hzw := mem_annihilator_iff.mp hw_ann
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hz,
      smul_mul_assoc, mul_smul_comm, (hzw _).2, smul_mul_assoc, mul_smul_comm, (hzw _).1,
      smul_mul_assoc, mul_smul_comm, (hzw _).1]
    simp only [smul_zero, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem z rfl))
  let U := Submodule.toNonUnitalSubalgebra (Submodule.span K {u₀, w}) (hmul_span u₀ (by
    simp only [u₀, w, add_mul, mul_add, hb i j hne, hb j i (Ne.symm hne), add_zero, zero_add]))
  let V := Submodule.toNonUnitalSubalgebra (Submodule.span K {v₀, w}) (hmul_span v₀ (by
    simp only [v₀, w, sub_mul, mul_sub, hb i j hne, hb j i (Ne.symm hne), sub_zero, zero_sub,
      sub_neg_eq_add]))
  have hqi := (isModularLattice_iff_forall_isQuasiIdeal_of_isSolvable
    hnil.isLeftNilpotent.isSolvable).mp hmod U
  have hbi_mem : b i ∈ U ⊔ V := by
    have hsmul := (U ⊔ V).smul_mem (2 : K)⁻¹ ((U ⊔ V).add_mem
      ((le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span (Set.mem_insert u₀ _)))
      ((le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span (Set.mem_insert v₀ _))))
    rwa [show u₀ + v₀ = (2 : K) • b i by simp only [u₀, v₀, two_smul]; abel,
      smul_smul, inv_mul_cancel₀ (NeZero.ne 2), one_smul] at hsmul
  have hbi2_mem : b i * b i ∈ (U ⊔ V).toSubmodule := (U ⊔ V).mul_mem hbi_mem hbi_mem
  rw [(isQuasiIdeal_iff K E U).mp hqi V] at hbi2_mem
  obtain ⟨_, hx, _, hy, hxy⟩ := Submodule.mem_sup.mp hbi2_mem
  obtain ⟨a₁, c₁, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨a₂, c₂, rfl⟩ := Submodule.mem_span_pair.mp hy
  have hfinι : Finite ι := Module.Finite.finite_basis b
  have h_ann : ∀ z ∈ annihilator K E, ∀ r : ι, b r * b r ≠ 0 → b.repr z r = 0 := fun z hz r hr ↦ by
    rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb,
      mem_span_image_iff_support_subset] at hz
    by_contra hr0; exact hr (hz (Finset.mem_coe.mpr (mem_support_iff.mpr hr0)))
  have hri := congrArg (fun z ↦ b.repr z i) hxy; have hrj := congrArg (fun z ↦ b.repr z j) hxy
  simp only [u₀, v₀, map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply, ↓reduceIte, hne,
    Ne.symm hne, h_ann w hw_ann i hi, h_ann w hw_ann j hj, h_ann _ hia i hi, h_ann _ hia j hj,
    mul_one, mul_zero, add_zero, sub_zero, zero_add, zero_sub, mul_neg] at hri hrj
  have ha10 : a₁ = 0 := (mul_eq_zero.mp (by
    calc (2 : K) * a₁ = (a₁ + a₂) + (a₁ + -a₂) := by ring
      _ = 0 := by rw [hri, hrj, add_zero])).resolve_left (NeZero.ne 2)
  have ha20 : a₂ = 0 := by rwa [ha10, zero_add] at hri
  have hdep : (c₁ + c₂ - 1) • (b i * b i) + (c₁ + c₂) • (b j * b j) = 0 := by
    rw [ha10, ha20, zero_smul, zero_smul, zero_add, zero_add] at hxy
    rw [← sub_eq_zero.mpr hxy]; simp only [w]; module
  have hli := linearIndependent_mul_self_of_isNilpotent_of_isModularLattice hnil hmod b hb
  let si : {r : ι // b r * b r ≠ 0} := ⟨i, hi⟩; let sj : {r : ι // b r * b r ≠ 0} := ⟨j, hj⟩
  have hsne : si ≠ sj := Subtype.coe_ne_coe.mp hne
  let g : {r : ι // b r * b r ≠ 0} → K := fun r ↦ if r = si then c₁ + c₂ - 1 else c₁ + c₂
  have hsum_zero : ∑ r ∈ ({si, sj} : Finset _), g r • (b r.1 * b r.1) = 0 := by
    rw [Finset.sum_pair hsne]; simpa [g, si, sj, hsne.symm] using hdep
  have hg_si := linearIndependent_iff'.mp hli {si, sj} g hsum_zero si (Finset.mem_insert_self _ _)
  have hg_sj := linearIndependent_iff'.mp hli {si, sj} g hsum_zero sj
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [g, ↓reduceIte, hsne.symm] at hg_si hg_sj
  rw [hg_sj, zero_sub, neg_eq_zero] at hg_si; exact one_ne_zero hg_si

/-- **Necessary condition for modularity in nilpotent evolution algebras**: over a quadratically
closed field `K` of characteristic `≠ 2`, a finite-dimensional nilpotent modular evolution algebra
with natural basis `b` admits no `u : E` with `2 ≤ (support b u).card`,
`Disjoint (support b u) (submoduleSupport b (annihilator K E))`, and `u * u ∈ annihilator K E`. -/
theorem not_exists_mul_self_mem_annihilator_of_isNilpotent_of_isModularLattice
    {ι K E : Type*} [Finite ι] [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E)) :
    ¬ ∃ u : E, 2 ≤ (support b u).card ∧
      Disjoint (support b u) (submoduleSupport b (annihilator K E)) ∧
      u * u ∈ annihilator K E := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; rintro ⟨u, hcard, hdisj, hu2⟩
  let annIdeal := annihilatorIdeal K E; let Λ : Set ι := {i : ι | b i * b i = 0}
  have hI : annIdeal.toSubmodule = Submodule.span K (b '' Λ) :=
    Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb
  let bQ := basicIdealQuotientBasis b Λ annIdeal hI
  have hbQ : IsNaturalBasis bQ := isNaturalBasis_basicIdealQuotientBasis b hb Λ annIdeal hI
  have : FiniteDimensional K (E ⧸ annIdeal) := Module.Finite.of_basis bQ
  have huQ_ann := mem_annihilator_of_mul_self_eq_zero_of_isModularLattice
    (IsEvolutionAlgebra.of_basis bQ hbQ) (hnil.map_surjective (R := K) annIdeal.mkQ_surjective)
    (isModularLattice_subalgebra_map_surjective annIdeal.mkQ_surjective hmod)
    (by rw [← map_mul annIdeal.mkQ, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff]; exact hu2)
  have hbi_ann : ∀ i ∈ support b u, b i * b i ≠ 0 ∧ b i * b i ∈ annihilator K E := fun i hi ↦ by
    have hbi_ne : b i * b i ≠ 0 := fun h0 ↦ (Finset.disjoint_left.mp hdisj hi)
      ((mem_submoduleSupport_annihilator_iff b hb i).mpr h0)
    let j₀ : {r : ι // r ∉ Λ} := ⟨i, hbi_ne⟩
    have hrepr_uQ : bQ.repr (annIdeal.mkQ u) j₀ = b.repr u i := by
      conv_lhs => rw [← sum_support_smul_basis b u, map_sum, map_sum]
      change Finsupp.applyAddHom j₀
          (∑ r ∈ support b u, bQ.repr (annIdeal.mkQ (b.repr u r • b r))) = b.repr u i
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, show annIdeal.mkQ (b i) = bQ j₀ from
          (basicIdealQuotientBasis_apply b Λ annIdeal hI j₀).symm]; simp
      · intro r _ hri; by_cases hrΛ : r ∈ Λ
        · have h0 : annIdeal.mkQ (b r) = 0 := NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr <| by
            rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, hI]
            exact Submodule.subset_span ⟨r, hrΛ, rfl⟩
          simp [map_smul, h0]
        · have hjne : (⟨r, hrΛ⟩ : {x : ι // x ∉ Λ}) ≠ j₀ := fun h ↦ hri (congrArg Subtype.val h)
          rw [map_smul, show annIdeal.mkQ (b r) = bQ ⟨r, hrΛ⟩ from
            (basicIdealQuotientBasis_apply b Λ annIdeal hI ⟨r, hrΛ⟩).symm]; simp [hjne]
      · intro hni; exact (hni hi).elim
    have hmul0 : annIdeal.mkQ u * bQ j₀ = 0 := (mem_annihilator_iff.mp huQ_ann (bQ j₀)).1
    rw [hbQ.mul_basis_eq_smul_mul_self (annIdeal.mkQ u) j₀, hrepr_uQ] at hmul0
    have hsq0 : bQ j₀ * bQ j₀ = 0 := (smul_eq_zero.mp hmul0).resolve_left (mem_support_iff.mp hi)
    rw [basicIdealQuotientBasis_apply, ← map_mul, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff] at hsq0
    exact ⟨hbi_ne, hsq0⟩
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (support b u).card)
  have h1 := hbi_ann i₁ hi₁; have h2 := hbi_ann i₂ hi₂
  have : FiniteDimensional K E := Module.Finite.of_basis b
  exact hne (eq_of_mul_self_ne_zero_mem_annihilator hnil hmod b hb h1.1 h2.1 h1.2 h2.2)

end NecessaryModularity

/-! ### 3. Real counterexample over a non-quadratically closed field -/

section Remark34

/-- Structure matrix of the 3D nilpotent evolution algebra `e₁² = e₂² = e₃`, `e₃² = 0`
(Ladra–Páez-Guillán–Pérez-Rodríguez 2025). -/
def remark34Matrix (K : Type*) [Zero K] [One K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0

theorem remark34Matrix_def (K : Type*) [Zero K] [One K] :
    remark34Matrix K = Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0 := by rfl

@[simp, grind =] theorem remark34Matrix_apply {K : Type*} [Zero K] [One K] (i j : Fin 3) :
    remark34Matrix K i j = if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0 := by rfl

/-- The 3-dimensional nilpotent evolution algebra `e₁² = e₂² = e₃`, `e₃² = 0`. -/
abbrev Remark34Alg (K : Type*) [Zero K] [One K] : Type _ := OfMatrix (remark34Matrix K)

private lemma remark34_ext {K : Type*} [Zero K] [One K] {x y : Remark34Alg K}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext j; fin_cases j <;> assumption

private lemma remark34Alg_mul_eq {K : Type*} [CommRing K] (u v : Remark34Alg K) :
    u * v = (u 0 * v 0 + u 1 * v 1) • stdBasis (remark34Matrix K) 2 := by
  apply remark34_ext <;>
    · rw [ofMatrix_mul_apply, ofMatrix_smul_apply, stdBasis_apply, Fin.sum_univ_three]
      simp [remark34Matrix_apply]

private lemma r34_eq_comb {K : Type*} [Field K] (x : Remark34Alg K) :
    x = x 0 • stdBasis (remark34Matrix K) 0 + x 1 • stdBasis (remark34Matrix K) 1 +
      x 2 • stdBasis (remark34Matrix K) 2 := by
  apply remark34_ext <;> simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]

/-- `Remark34Alg K` is nilpotent of index `3` over any field `K`. -/
theorem isNilpotent_remark34Alg (K : Type*) [Field K] : IsNilpotent K (Remark34Alg K) := by
  refine ⟨3, by omega, le_bot_iff.mp ?_⟩
  rw [lowerPower_eq_iSup K (Remark34Alg K) (by omega)]; refine iSup₂_le fun i hi ↦ ?_
  simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro x hx y hy
  have h2 : ∀ z ∈ lowerPower K (Remark34Alg K) 2, z 0 = 0 ∧ z 1 = 0 := fun z hz ↦ by
    rw [lowerPower_two, squareSubmodule_def, mulSubmodule_def] at hz
    induction hz using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨_, _, _, _, rfl⟩ := hz
      rw [remark34Alg_mul_eq]; simp [ofMatrix_smul_apply, stdBasis_apply]
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ ha hb =>
      exact ⟨by simp [ofMatrix_add_apply, ha.1, hb.1], by simp [ofMatrix_add_apply, ha.2, hb.2]⟩
    | smul _ _ _ ha =>
      exact ⟨by simp [ofMatrix_smul_apply, ha.1], by simp [ofMatrix_smul_apply, ha.2]⟩
  rw [Submodule.mem_bot, remark34Alg_mul_eq]
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · obtain ⟨hy0, hy1⟩ := h2 y hy; simp [hy0, hy1]
  · obtain ⟨hx0, hx1⟩ := h2 x hx; simp [hx0, hx1]

private lemma remark34_add_witness (K : Type*) [Field K] :
    let b := stdBasis (remark34Matrix K)
    let u : Remark34Alg K := b 0 + b 1
    2 ≤ (support b u).card ∧
      Disjoint (support b u) (submoduleSupport b (annihilator K (Remark34Alg K))) ∧
      u * u ∈ annihilator K (Remark34Alg K) := by
  intro b u
  have hu_repr : ∀ i : Fin 3, b.repr u i = if i = 0 ∨ i = 1 then 1 else 0 := fun i ↦ by
    simp only [u, map_add, Finsupp.add_apply, b.repr_self]; fin_cases i <;> simp
  have hsupp : support b u = {0, 1} := by
    ext i; rw [mem_support_iff, hu_repr]; fin_cases i <;> simp
  have hdisj : Disjoint (support b u) (submoduleSupport b (annihilator K (Remark34Alg K))) := by
    rw [hsupp, Finset.disjoint_left]; intro i hi hsub
    rw [mem_submoduleSupport_annihilator_iff b (isNaturalBasis_stdBasis _)] at hsub
    have h2 := congrFun hsub 2; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [b, remark34Matrix_apply, ofMatrix_zero_apply] at h2
  have hu2_ann : u * u ∈ annihilator K (Remark34Alg K) := by
    have hsq : u * u = (2 : K) • b 2 := by
      rw [remark34Alg_mul_eq]
      have h01 : u 0 = 1 ∧ u 1 = 1 := by simp [u, b, ofMatrix_add_apply, stdBasis_apply]
      rw [h01.1, h01.2]; congr 1; ring
    rw [mem_annihilator_iff]; intro y; rw [hsq, smul_mul_assoc, mul_smul_comm]
    refine ⟨?_, ?_⟩ <;> · rw [remark34Alg_mul_eq]; simp [b, stdBasis_apply]
  exact ⟨by rw [hsupp, Finset.card_pair (by decide)], hdisj, hu2_ann⟩

/-- Over `ℝ`, `e₁ + e₂` in `Remark34Alg ℝ` witnesses that the square-in-annihilator obstruction
to modularity can occur when the base field is not quadratically closed. -/
theorem remark34Alg_real_witness :
    let b := stdBasis (remark34Matrix ℝ)
    let u : Remark34Alg ℝ := b 0 + b 1
    2 ≤ (support b u).card ∧
      Disjoint (support b u) (submoduleSupport b (annihilator ℝ (Remark34Alg ℝ))) ∧
      u * u ∈ annihilator ℝ (Remark34Alg ℝ) :=
  remark34_add_witness ℝ

private lemma remark34_span_e2_closed {K : Type*} [Field K] {S : Submodule K (Remark34Alg K)}
    (he2 : stdBasis (remark34Matrix K) 2 ∈ S) :
    ∀ x y : Remark34Alg K, x ∈ S → y ∈ S → x * y ∈ S := fun x y _ _ ↦ by
  rw [remark34Alg_mul_eq]; exact S.smul_mem _ he2

/-- The 1-dimensional subalgebra `span {e₃}` of `Remark34Alg K`. -/
noncomputable def remark34SubalgE3 (K : Type*) [Field K] :
    NonUnitalSubalgebra K (Remark34Alg K) :=
  Submodule.toNonUnitalSubalgebra (Submodule.span K {stdBasis (remark34Matrix K) 2})
    (remark34_span_e2_closed (Submodule.subset_span (Set.mem_singleton _)))

/-- The 2-dimensional subalgebra `span {e₁, e₃}` of `Remark34Alg K`. -/
noncomputable def remark34SubalgE1E3 (K : Type*) [Field K] :
    NonUnitalSubalgebra K (Remark34Alg K) :=
  Submodule.toNonUnitalSubalgebra
    (Submodule.span K {stdBasis (remark34Matrix K) 0, stdBasis (remark34Matrix K) 2})
    (remark34_span_e2_closed (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The 2-dimensional subalgebra `span {e₂, e₃}` of `Remark34Alg K`. -/
noncomputable def remark34SubalgE2E3 (K : Type*) [Field K] :
    NonUnitalSubalgebra K (Remark34Alg K) :=
  Submodule.toNonUnitalSubalgebra
    (Submodule.span K {stdBasis (remark34Matrix K) 1, stdBasis (remark34Matrix K) 2})
    (remark34_span_e2_closed (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The 2-dimensional subalgebra `span {e₁ + α e₂, e₃}` of `Remark34Alg K`. -/
noncomputable def remark34SubalgLinE3 (K : Type*) [Field K] (α : K) :
    NonUnitalSubalgebra K (Remark34Alg K) :=
  Submodule.toNonUnitalSubalgebra
    (Submodule.span K
      {stdBasis (remark34Matrix K) 0 + α • stdBasis (remark34Matrix K) 1,
       stdBasis (remark34Matrix K) 2})
    (remark34_span_e2_closed (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma remark34_e2_mem_of_ne_bot {U : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)}
    (hUbot : U ≠ ⊥) : stdBasis (remark34Matrix ℝ) 2 ∈ U := by
  obtain ⟨v, hvU, hv0⟩ : ∃ v ∈ U, v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hUbot (le_bot_iff.mp fun x hx ↦ NonUnitalAlgebra.mem_bot.mpr (hall x hx))
  by_cases h01 : v 0 = 0 ∧ v 1 = 0
  · have hv2 : v 2 ≠ 0 := fun h2 ↦ hv0 (remark34_ext h01.1 h01.2 h2)
    have hv_eq : v = v 2 • stdBasis (remark34Matrix ℝ) 2 := by
      nth_rw 1 [r34_eq_comb v]; rw [h01.1, h01.2]; module
    exact (show (v 2)⁻¹ • v = stdBasis (remark34Matrix ℝ) 2 by
      nth_rw 2 [hv_eq]; rw [smul_smul, inv_mul_cancel₀ hv2, one_smul]) ▸ U.smul_mem _ hvU
  · have hpos : v 0 * v 0 + v 1 * v 1 ≠ 0 := fun h0 ↦ h01
      ⟨mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]),
       mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])⟩
    exact (show (v 0 * v 0 + v 1 * v 1)⁻¹ • (v * v) = stdBasis (remark34Matrix ℝ) 2 by
      rw [remark34Alg_mul_eq, smul_smul, inv_mul_cancel₀ hpos, one_smul]) ▸
        U.smul_mem _ (U.mul_mem hvU hvU)

private lemma remark34_span_top_of_mem {U : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)}
    (he0 : stdBasis (remark34Matrix ℝ) 0 ∈ U) (he1 : stdBasis (remark34Matrix ℝ) 1 ∈ U)
    (he2 : stdBasis (remark34Matrix ℝ) 2 ∈ U) : U = ⊤ := by
  rw [NonUnitalAlgebra.eq_top_iff]; intro x; rw [r34_eq_comb x]
  exact U.add_mem (U.add_mem (U.smul_mem (x 0) he0) (U.smul_mem (x 1) he1)) (U.smul_mem (x 2) he2)

private lemma remark34_eq_span_pair {U : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)}
    {v : Remark34Alg ℝ} (hv : v ∈ U) (he2 : stdBasis (remark34Matrix ℝ) 2 ∈ U)
    (hmem : ∀ x ∈ U, ∃ a c : ℝ, a • v + c • stdBasis (remark34Matrix ℝ) 2 = x) :
    U = Submodule.toNonUnitalSubalgebra (Submodule.span ℝ {v, stdBasis (remark34Matrix ℝ) 2})
      (remark34_span_e2_closed (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))) := by
  ext x; change x ∈ U ↔ x ∈ Submodule.span ℝ {v, stdBasis (remark34Matrix ℝ) 2}
  rw [Submodule.mem_span_pair]
  exact ⟨hmem x, fun ⟨a, c, hac⟩ ↦ hac ▸ U.add_mem (U.smul_mem a hv) (U.smul_mem c he2)⟩

/-- **Subalgebra classification of `Remark34Alg ℝ`** (Ladra–Páez-Guillán–Pérez-Rodríguez 2025):
the nonzero proper subalgebras of `Remark34Alg ℝ` are precisely `span {e₃}`, `span {e₁, e₃}`,
`span {e₂, e₃}`, and `span {e₁ + α e₂, e₃}` for `α ≠ 0`. -/
theorem remark34Alg_real_subalgebras_classification
    (U : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)) :
    (U ≠ ⊥ ∧ U ≠ ⊤) ↔
      U = remark34SubalgE3 ℝ ∨
      U = remark34SubalgE1E3 ℝ ∨
      U = remark34SubalgE2E3 ℝ ∨
      ∃ α : ℝ, α ≠ 0 ∧ U = remark34SubalgLinE3 ℝ α := by
  let e := stdBasis (remark34Matrix ℝ)
  have he2_ne_bot : ∀ {S : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)}, e 2 ∈ S → S ≠ ⊥ := by
    intro S he2 hbot
    have hmem : e 2 ∈ (⊥ : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)) := hbot ▸ he2
    rw [NonUnitalAlgebra.mem_bot] at hmem
    simpa [e, ofMatrix_zero_apply, stdBasis_apply] using congrFun hmem 2
  have hne_top : ∀ {S : NonUnitalSubalgebra ℝ (Remark34Alg ℝ)} {x : Remark34Alg ℝ},
      x ∉ S → S ≠ ⊤ := fun hx htop ↦ hx (htop ▸ NonUnitalAlgebra.mem_top)
  constructor
  · rintro ⟨hUbot, hUtop⟩
    have he2 : e 2 ∈ U := remark34_e2_mem_of_ne_bot hUbot
    by_cases hall0 : ∀ w ∈ U, w 0 = 0 ∧ w 1 = 0
    · left; ext x; change x ∈ U ↔ x ∈ Submodule.span ℝ {e 2}; rw [Submodule.mem_span_singleton]
      refine ⟨fun hxU ↦ ⟨x 2, ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ U.smul_mem c he2⟩
      obtain ⟨hx0, hx1⟩ := hall0 x hxU
      dsimp only [e]; nth_rw 2 [r34_eq_comb x]; rw [hx0, hx1]; module
    · push Not at hall0; obtain ⟨v, hvU, hv01⟩ := hall0
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 ↦ (hv01 hv0) h1
        have he1 : e 1 ∈ U := (show (v 1)⁻¹ • (v - v 2 • e 2) = e 1 by
          have hsub : v - v 2 • e 2 = v 1 • e 1 := by
            dsimp only [e]; nth_rw 1 [r34_eq_comb v]; rw [hv0]; module
          rw [hsub, smul_smul, inv_mul_cancel₀ hv1, one_smul]) ▸
            U.smul_mem (v 1)⁻¹ (U.sub_mem hvU (U.smul_mem (v 2) he2))
        have hw0 : ∀ w ∈ U, w 0 = 0 := fun w hwU ↦ by
          by_contra hw0_ne
          have he0 : e 0 ∈ U := (show (w 0)⁻¹ • (w - (w 1 • e 1 + w 2 • e 2)) = e 0 by
            have hsub : w - (w 1 • e 1 + w 2 • e 2) = w 0 • e 0 := by
              dsimp only [e]; nth_rw 1 [r34_eq_comb w]; module
            rw [hsub, smul_smul, inv_mul_cancel₀ hw0_ne, one_smul]) ▸
              U.smul_mem (w 0)⁻¹
                (U.sub_mem hwU (U.add_mem (U.smul_mem (w 1) he1) (U.smul_mem (w 2) he2)))
          exact hUtop (remark34_span_top_of_mem he0 he1 he2)
        right; right; left; exact remark34_eq_span_pair he1 he2 fun x hxU ↦ ⟨x 1, x 2, by
          have h := r34_eq_comb x; rw [hw0 x hxU, zero_smul, zero_add] at h; exact h.symm⟩
      · let α : ℝ := (v 0)⁻¹ * v 1
        have he0α : e 0 + α • e 1 ∈ U := (show (v 0)⁻¹ • (v - v 2 • e 2) = e 0 + α • e 1 by
          have hsub : v - v 2 • e 2 = v 0 • (e 0 + α • e 1) := by
            dsimp only [e, α]; nth_rw 1 [r34_eq_comb v]
            rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]; abel
          rw [hsub, smul_smul, inv_mul_cancel₀ hv0, one_smul]) ▸
            U.smul_mem (v 0)⁻¹ (U.sub_mem hvU (U.smul_mem (v 2) he2))
        have hw_rel : ∀ w ∈ U, w 1 = α * w 0 := fun w hwU ↦ by
          by_contra hne
          have he1 : e 1 ∈ U := (show (w 1 - α * w 0)⁻¹ •
              ((w - w 2 • e 2) - w 0 • (e 0 + α • e 1)) = e 1 by
            have hdiff : (w - w 2 • e 2) - w 0 • (e 0 + α • e 1) = (w 1 - α * w 0) • e 1 := by
              dsimp only [e]; nth_rw 1 [r34_eq_comb w]; module
            rw [hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]) ▸
              U.smul_mem (w 1 - α * w 0)⁻¹
                (U.sub_mem (U.sub_mem hwU (U.smul_mem (w 2) he2)) (U.smul_mem (w 0) he0α))
          have he0 : e 0 ∈ U :=
            (show (e 0 + α • e 1) - α • e 1 = e 0 by abel) ▸ U.sub_mem he0α (U.smul_mem α he1)
          exact hUtop (remark34_span_top_of_mem he0 he1 he2)
        by_cases hα : α = 0
        · right; left; have he0 : e 0 ∈ U := by simpa [hα] using he0α
          exact remark34_eq_span_pair he0 he2 fun x hxU ↦ ⟨x 0, x 2, by
            have h := r34_eq_comb x
            rw [hw_rel x hxU, hα, zero_mul, zero_smul, add_zero] at h; exact h.symm⟩
        · right; right; right; refine ⟨α, hα, remark34_eq_span_pair he0α he2 fun x hxU ↦
            ⟨x 0, x 2, by
              have h := r34_eq_comb x; rw [hw_rel x hxU] at h
              rw [smul_add, smul_smul, mul_comm (x 0) α]; exact h.symm⟩⟩
  · rintro (rfl | rfl | rfl | ⟨α, hα, rfl⟩)
    · exact ⟨he2_ne_bot (Submodule.subset_span (Set.mem_singleton _)), hne_top (x := e 0)
        fun hm ↦ by obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
                    simpa [e, ofMatrix_smul_apply, stdBasis_apply] using congrFun hc 0⟩
    · exact ⟨he2_ne_bot (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), hne_top (x := e 1)
        fun hm ↦ by obtain ⟨a, c, hc⟩ := Submodule.mem_span_pair.mp hm
                    simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using
                      congrFun hc 1⟩
    · exact ⟨he2_ne_bot (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), hne_top (x := e 0)
        fun hm ↦ by obtain ⟨a, c, hc⟩ := Submodule.mem_span_pair.mp hm
                    simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply] using
                      congrFun hc 0⟩
    · refine ⟨he2_ne_bot (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)),
        hne_top (x := e 1) fun hm ↦ ?_⟩
      obtain ⟨a, c, hc⟩ := Submodule.mem_span_pair.mp hm
      have h0 := congrFun hc 0; have h1 := congrFun hc 1
      simp only [e, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      subst h0; norm_num at h1

private lemma remark34_qi_span_pair {v : Remark34Alg ℝ} {hcl}
    (hdimE : Module.finrank ℝ (Remark34Alg ℝ) = 3) (hv2 : v 2 = 0) (hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    IsQuasiIdeal ℝ (Remark34Alg ℝ) (Submodule.toNonUnitalSubalgebra
      (Submodule.span ℝ {v, stdBasis (remark34Matrix ℝ) 2}) hcl) := by
  have : FiniteDimensional ℝ (Remark34Alg ℝ) := Module.Finite.of_basis (stdBasis _)
  let e2 := stdBasis (remark34Matrix ℝ) 2
  have hli : LinearIndependent ℝ ![v, e2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrFun hg 0; have h1 := congrFun hg 1; have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply,
      ofMatrix_smul_apply, ofMatrix_zero_apply, e2, stdBasis_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero, hv2, mul_one, zero_add] at h0 h1 h2
    have hg0 : g 0 = 0 := hv01.elim (fun h ↦ (mul_eq_zero.mp h0).resolve_right h)
      fun h ↦ (mul_eq_zero.mp h1).resolve_right h
    fin_cases i <;> assumption
  refine isQuasiIdeal_of_finrank_eq_pred <| by
    rw [hdimE]; refine congrArg (· + 1) ?_
    change Module.finrank ℝ (Submodule.span ℝ {v, e2} : Submodule ℝ (Remark34Alg ℝ)) = 2
    rw [← show Set.range (![v, e2] : Fin 2 → Remark34Alg ℝ) = {v, e2} by ext z; simp; tauto,
      finrank_span_eq_card hli, Fintype.card_fin]

/-- **Modularity of `Remark34Alg ℝ`**: `Remark34Alg ℝ` has a modular subalgebra lattice over `ℝ`
(every subalgebra is a quasi-ideal). -/
theorem isModularLattice_remark34Alg_real :
    IsModularLattice (NonUnitalSubalgebra ℝ (Remark34Alg ℝ)) := by
  have : FiniteDimensional ℝ (Remark34Alg ℝ) := Module.Finite.of_basis (stdBasis _)
  have hdimE : Module.finrank ℝ (Remark34Alg ℝ) = 3 := by rw [finrank_ofMatrix, Fintype.card_fin]
  refine isModularLattice_of_forall_isQuasiIdeal fun U ↦ ?_
  by_cases hUbot : U = ⊥
  · subst hUbot; exact isQuasiIdeal_of_isTwoSidedIdealSubmodule
      (by rw [NonUnitalAlgebra.toSubmodule_bot]; exact isTwoSidedIdealSubmodule_bot ℝ)
  by_cases hUtop : U = ⊤
  · subst hUtop; exact isQuasiIdeal_of_isTwoSidedIdealSubmodule
      (by rw [NonUnitalAlgebra.top_toSubmodule]; exact isTwoSidedIdealSubmodule_top ℝ)
  rcases (remark34Alg_real_subalgebras_classification U).mp ⟨hUbot, hUtop⟩ with
    rfl | rfl | rfl | ⟨α, _, rfl⟩
  · refine isQuasiIdeal_of_isTwoSidedIdealSubmodule ⟨fun a x _ ↦ ?_, fun x _ a ↦ ?_⟩ <;>
      · rw [remark34Alg_mul_eq]
        exact (remark34SubalgE3 ℝ).toSubmodule.smul_mem _
          (Submodule.subset_span (Set.mem_singleton _))
  · exact remark34_qi_span_pair hdimE (by simp [stdBasis_apply]) (Or.inl (by simp [stdBasis_apply]))
  · exact remark34_qi_span_pair hdimE (by simp [stdBasis_apply]) (Or.inr (by simp [stdBasis_apply]))
  · exact remark34_qi_span_pair hdimE
      (by simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply])
      (Or.inl (by simp [ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]))

end Remark34

/-! ### 4. Maximal nilpotency index and generalized path completeness -/

section NilpotentMaxAndCompleteness

/-- **Superdiagonal criterion** (Ladra–Páez-Guillán–Pérez-Rodríguez 2025): in a finite-dimensional
nilpotent modular evolution algebra `E` over a quadratically closed field `K` of characteristic
`≠ 2`, if `dim(ann(E)) ≤ 1`, then in any strictly upper-triangular natural basis `b : Fin k → E`,
all superdiagonal structure constants `structureMatrix b r (r + 1)` are nonzero. -/
theorem superdiag_ne_zero_of_isNilpotent_of_isModularLattice_of_finrank_annihilator_le_one
    {K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (hann : Module.finrank K (annihilator K E) ≤ 1)
    {k : ℕ} (b : Module.Basis (Fin k) K E) (hb : IsNaturalBasis b)
    (hupper : ∀ i j : Fin k, structureMatrix b i j ≠ 0 → i < j)
    {r : ℕ} (hr : r + 1 < k) :
    structureMatrix b ⟨r, by omega⟩ ⟨r + 1, hr⟩ ≠ 0 := by
  classical
  have hk_pos : 1 ≤ k := by omega
  have hmem_ann : ∀ t : Fin k, b t * b t = 0 → b t ∈ annihilator K E := fun t ht ↦ by
    rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb]
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  have hlast_sq : b ⟨k - 1, by omega⟩ * b ⟨k - 1, by omega⟩ = 0 := by
    apply b.repr.injective; ext j; rw [map_zero, Finsupp.zero_apply]
    by_contra hnz; have hlt := Fin.lt_def.mp (hupper ⟨k - 1, by omega⟩ j hnz); dsimp at hlt; omega
  have hlast_mem : b ⟨k - 1, by omega⟩ ∈ annihilator K E := hmem_ann _ hlast_sq
  have hsq_ne : ∀ t : Fin k, t.val < k - 1 → b t * b t ≠ 0 := fun t ht hsq0 ↦ by
    have hne : t ≠ ⟨k - 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    let f : Fin 2 → annihilator K E := ![⟨b t, hmem_ann t hsq0⟩, ⟨b ⟨k - 1, by omega⟩, hlast_mem⟩]
    have hli : LinearIndependent K f := LinearIndependent.of_comp (annihilator K E).subtype <| by
      rw [show ((annihilator K E).subtype ∘ f) =
          fun i : Fin 2 ↦ b (if i = 0 then t else ⟨k - 1, by omega⟩) from
        funext fun i ↦ by fin_cases i <;> rfl]
      exact b.linearIndependent.comp _ fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hne.symm]
    have hle := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hle; omega
  intro hzero; let m := (k - 1) - r
  let idx : Fin m → {i : Fin k // b i * b i ≠ 0} := fun q ↦
    ⟨⟨r + q.val, by omega⟩, hsq_ne ⟨r + q.val, by omega⟩ (by dsimp; omega)⟩
  have hidx_inj : Function.Injective idx := fun q₁ q₂ h ↦ by
    have := congrArg (fun x : {i : Fin k // b i * b i ≠ 0} ↦ x.1.val) h; dsimp [idx] at this
    exact Fin.ext (by omega)
  have hli_sub :=
    (linearIndependent_mul_self_of_isNilpotent_of_isModularLattice hnil hmod b hb).comp idx hidx_inj
  let fW : Fin (k - (r + 2)) → E := fun t ↦ b ⟨r + 2 + t.val, by omega⟩
  let W : Submodule K E := Submodule.span K (Set.range fW)
  have hv_mem : ∀ q : Fin m, b (idx q).1 * b (idx q).1 ∈ W := fun q ↦ by
    rw [mul_self_eq_sum_structureMatrix b (idx q).1]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj0 : structureMatrix b (idx q).1 j = 0
    · rw [hj0, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hlt : (idx q).1.val < j.val := Fin.lt_def.mp (hupper _ _ hj0); dsimp [idx] at hlt
      have hj_ge : r + 2 ≤ j.val := by
        by_cases hq0 : q.val = 0
        · have hj_ne : j.val ≠ r + 1 := fun hj1 ↦ hj0 <| by
            simpa only [show (idx q).1 = ⟨r, by omega⟩ from Fin.ext (by dsimp [idx]; omega),
              show j = ⟨r + 1, hr⟩ from Fin.ext hj1] using hzero
          omega
        · omega
      exact ⟨⟨j.val - (r + 2), by omega⟩, congrArg b (Fin.ext (by dsimp; omega))⟩
  have hliW : LinearIndependent K (fun q : Fin m ↦ (⟨b (idx q).1 * b (idx q).1, hv_mem q⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli_sub
  have hm_le_W := hliW.fintype_card_le_finrank; rw [Fintype.card_fin] at hm_le_W
  have hfW_li : LinearIndependent K fW :=
    b.linearIndependent.comp _ fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  have hW_eq : Module.finrank K W = k - (r + 2) := by
    rw [finrank_span_eq_card hfW_li, Fintype.card_fin]
  omega

/-- **Maximal nilpotency index under `dim(ann(E)) ≤ 1`** (Ladra–Páez-Guillán–Pérez-Rodríguez
2025): any finite-dimensional nilpotent modular evolution algebra `E` of dimension `k ≥ 1` over a
quadratically closed field `K` of characteristic `≠ 2` satisfying `dim(ann(E)) ≤ 1` has maximal
index of nilpotency `2 ^ (k - 1) + 1`. -/
theorem isNilpotentOfIndex_of_isNilpotent_of_isModularLattice_of_finrank_annihilator_le_one
    {K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E) (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E))
    (hann : Module.finrank K (annihilator K E) ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hdim : Module.finrank K E = k) :
    IsNilpotentOfIndex K E (2 ^ (k - 1) + 1) := by
  obtain ⟨b, hb, hupper⟩ := exists_strictlyUpperTriangular_basis hE hnil hdim
  have hsuper : ∀ (i : Fin k) (hi : i.val + 1 < k),
      structureMatrix b i ⟨i.val + 1, hi⟩ ≠ 0 := fun i hi ↦ by
    simpa using superdiag_ne_zero_of_isNilpotent_of_isModularLattice_of_finrank_annihilator_le_one
      hnil hmod hann b hb hupper hi
  have hidxM := isNilpotentOfIndex_of_strictlyUpperTriangular_superdiag hk (structureMatrix b)
    hupper hsuper
  let e := equivOfMatrix b hb
  refine ⟨hidxM.1, ?_, fun hbot ↦ hidxM.2.2 ?_⟩
  · rw [← Submodule.map_eq_bot_iff (e := NonAssocAlgebra.toLinearEquiv e), lowerPower_map e]
    exact hidxM.2.1
  · rw [← lowerPower_map e, hbot, Submodule.map_bot]

private lemma plenaryPow_strictlyUpperTriangular_spec {K : Type*} [Field K] {s : ℕ}
    (ω : Matrix (Fin s) (Fin s) K)
    (hupper : ∀ i j : Fin s, ω i j ≠ 0 → i < j)
    (hsuper : ∀ (i : Fin s) (hi : i.val + 1 < s), ω i ⟨i.val + 1, hi⟩ ≠ 0)
    (x : OfMatrix ω) {r : ℕ}
    (hmin : ∀ j : Fin s, j.val < r → x j = 0) (hr : r < s) (hrx : x ⟨r, hr⟩ ≠ 0) :
    ∀ m : ℕ, (hrm : r + m < s) →
      (∀ j : Fin s, j.val < r + m → plenaryPow x (m + 1) j = 0) ∧
      plenaryPow x (m + 1) ⟨r + m, hrm⟩ ≠ 0 := by
  have hω0 : ∀ i j : Fin s, j.val ≤ i.val → ω i j = 0 := fun i j hij ↦ by
    by_contra hnz; have := Fin.lt_def.mp (hupper i j hnz); omega
  intro m; induction m with
  | zero => intro _; simpa only [Nat.add_zero] using ⟨hmin, hrx⟩
  | succ m ih =>
    intro hrm; obtain ⟨ih_lt, ih_nz⟩ := ih (by omega)
    rw [plenaryPow_succ x (by omega)]; set z := plenaryPow x (m + 1)
    constructor
    · intro j hj; rw [ofMatrix_mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i.val < r + m
      · rw [ih_lt i hi, zero_mul, mul_zero]
      · rw [hω0 i j (by omega), zero_mul]
    · rw [ofMatrix_mul_apply, Finset.sum_eq_single ⟨r + m, by omega⟩]
      · exact mul_ne_zero (hsuper ⟨r + m, by omega⟩ hrm) (mul_ne_zero ih_nz ih_nz)
      · intro i _ hne; by_cases hi : i.val < r + m
        · rw [ih_lt i hi, zero_mul, mul_zero]
        · have hne_val : i.val ≠ r + m := fun h ↦ hne (Fin.ext h)
          rw [hω0 i ⟨r + (m + 1), hrm⟩ (by dsimp; omega), zero_mul]
      · intro hni; exact (hni (Finset.mem_univ _)).elim

/-- Over any field `K`, every strictly upper-triangular matrix evolution algebra `OfMatrix ω`
with nonzero superdiagonal entries is complete (Camacho–Khudoyberdiyev–Omirov 2019). -/
theorem isComplete_ofMatrix_of_strictlyUpperTriangular_superdiag {K : Type*} [Field K] {s : ℕ}
    (ω : Matrix (Fin s) (Fin s) K)
    (hupper : ∀ i j : Fin s, ω i j ≠ 0 → i < j)
    (hsuper : ∀ (i : Fin s) (hi : i.val + 1 < s), ω i ⟨i.val + 1, hi⟩ ≠ 0) :
    IsComplete K (OfMatrix ω) := by
  classical
  let A := OfMatrix ω; let b := stdBasis ω
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis ω
  refine ⟨isEvolutionAlgebra_ofMatrix ω, fun S ↦ ?_⟩
  by_cases hex : ∃ i : Fin s, ∃ x ∈ S, x i ≠ 0
  · let filt := Finset.univ.filter (fun i : Fin s ↦ ∃ x ∈ S, x i ≠ 0)
    obtain ⟨i₀, hi₀⟩ := hex
    have hfilt_ne : filt.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let r : Fin s := filt.min' hfilt_ne
    obtain ⟨x, hxS, hxr⟩ := (Finset.mem_filter.mp (filt.min'_mem hfilt_ne)).2
    have hmin : ∀ j : Fin s, j.val < r.val → ∀ y ∈ S, y j = 0 := fun j hj y hyS ↦ by
      by_contra hne
      exact Nat.not_lt_of_ge (Fin.le_def.mp (filt.min'_le j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨y, hyS, hne⟩⟩))) hj
    have hb_mem : ∀ d k : ℕ, s - k = d → (hk : k < s) → r.val ≤ k → b ⟨k, hk⟩ ∈ S := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro k hdk hk hrk
        have hpl_mem : ∀ m : ℕ, plenaryPow x (m + 1) ∈ S := fun m ↦ by
          induction m with
          | zero => simpa using hxS
          | succ m ihm => rw [plenaryPow_succ x (by omega)]; exact S.mul_mem ihm ihm
        let m := k - r.val; have hrm : r.val + m = k := by omega
        obtain ⟨hz_lt, hz_nz⟩ := plenaryPow_strictlyUpperTriangular_spec ω hupper hsuper x
          (fun j hj ↦ hmin j hj x hxS) r.isLt hxr m (by omega)
        set z := plenaryPow x (m + 1)
        let tail : A := ∑ k' ∈ Finset.Ico (k + 1) s,
          if hk' : k' < s then z ⟨k', hk'⟩ • b ⟨k', hk'⟩ else 0
        have htail_mem : tail ∈ S := S.sum_mem fun k' hk' ↦ by
          have hk'_gt := (Finset.mem_Ico.mp hk').1; have hk'_lt := (Finset.mem_Ico.mp hk').2
          simp only [hk'_lt, ↓reduceDIte]
          exact S.smul_mem _ (ih (s - k') (by omega) k' rfl hk'_lt (by omega))
        have htail_apply : ∀ j : Fin s, tail j = if k < j.val then z j else 0 := fun j ↦ by
          dsimp only [tail]; rw [ofMatrix_sum_apply]; split_ifs with hkj
          · rw [Finset.sum_eq_single j.val (fun k' hk' hk'j ↦ by
                have hk'_lt := (Finset.mem_Ico.mp hk').2
                simp [b, hk'_lt, ofMatrix_smul_apply, stdBasis_apply,
                  show j ≠ ⟨k', hk'_lt⟩ from fun h ↦ hk'j (Fin.mk.inj h.symm)])
              fun hni ↦ (hni (Finset.mem_Ico.mpr ⟨hkj, j.isLt⟩)).elim]
            simp [b, j.isLt, ofMatrix_smul_apply, stdBasis_apply]
          · refine Finset.sum_eq_zero fun k' hk' ↦ ?_
            have hk'_gt := (Finset.mem_Ico.mp hk').1; have hk'_lt := (Finset.mem_Ico.mp hk').2
            simp [b, hk'_lt, ofMatrix_smul_apply, stdBasis_apply,
              show j ≠ ⟨k', hk'_lt⟩ from fun h ↦ by have := Fin.mk.inj h; omega]
        have hdiff_eq : z - tail = z ⟨k, hk⟩ • b ⟨k, hk⟩ := funext fun j ↦ by
          rw [ofMatrix_sub_apply, htail_apply j, ofMatrix_smul_apply, stdBasis_apply]
          rcases Nat.lt_trichotomy j.val k with hlt | heq | hgt
          · simp [hz_lt j (by omega), show ¬ (k < j.val) by omega,
              show j ≠ ⟨k, hk⟩ from fun h ↦ by have := Fin.mk.inj h; omega]
          · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq; simp
          · simp [hgt, show j ≠ ⟨k, hk⟩ from fun h ↦ by have := Fin.mk.inj h; omega]
        have hzk_ne : z ⟨k, hk⟩ ≠ 0 := by
          have hidx_eq : (⟨r.val + m, by omega⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext hrm
          simpa only [← hidx_eq] using hz_nz
        have hinv := S.smul_mem (z ⟨k, hk⟩)⁻¹ (hdiff_eq ▸ S.sub_mem (hpl_mem m) htail_mem)
        rwa [smul_smul, inv_mul_cancel₀ hzk_ne, one_smul] at hinv
    let U : Set S := {v : S | ∃ k : Fin s, r.val ≤ k.val ∧ (v : A) = b k}
    let idxOf : U → Fin s := fun v ↦ Classical.choose v.2
    have hidxOf_spec : ∀ v : U, r.val ≤ (idxOf v).val ∧ (v.1 : A) = b (idxOf v) :=
      fun v ↦ Classical.choose_spec v.2
    have hidxOf_inj : Function.Injective idxOf := fun v₁ v₂ h ↦
      Subtype.ext (Subtype.ext ((hidxOf_spec v₁).2.trans (h ▸ (hidxOf_spec v₂).2.symm)))
    have hU_li : LinearIndependent K (fun v : U ↦ v.1) := by
      refine LinearIndependent.of_comp S.toSubmodule.subtype ?_
      rw [show (S.toSubmodule.subtype ∘ fun v : U ↦ v.1) = b ∘ idxOf from
        funext fun v ↦ (hidxOf_spec v).2]
      exact b.linearIndependent.comp idxOf hidxOf_inj
    have hU_span : ⊤ ≤ Submodule.span K (Set.range fun v : U ↦ v.1) := fun ⟨y, hyS⟩ _ ↦ by
      have hy_eq_S : (⟨y, hyS⟩ : S) = ∑ k : Fin s,
          if hk : r.val ≤ k.val then
            y k • (⟨b k, hb_mem (s - k.val) k.val rfl k.isLt hk⟩ : S)
          else 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum S.toSubmodule]
        funext j; rw [ofMatrix_sum_apply, Finset.sum_eq_single j]
        · split_ifs
          · simp [b, ofMatrix_smul_apply, stdBasis_apply]
          · simp only [ZeroMemClass.coe_zero, ofMatrix_zero_apply]
            exact hmin j (by omega) y hyS
        · intro k _ hkj; split_ifs
          · simp [b, ofMatrix_smul_apply, stdBasis_apply, hkj.symm]
          · rfl
        · intro hni; exact (hni (Finset.mem_univ j)).elim
      rw [hy_eq_S]; refine Submodule.sum_mem _ fun k _ ↦ ?_
      split_ifs with hk
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨⟨b k, hb_mem (s - k.val) k.val rfl k.isLt hk⟩, ⟨k, hk, rfl⟩⟩, rfl⟩)
      · exact Submodule.zero_mem _
    let bS : Module.Basis U K S := Module.Basis.mk hU_li hU_span
    have hbS : IsNaturalBasis bS := fun v₁ v₂ hv ↦ Subtype.ext <| by
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.coe_mk]
      rw [(hidxOf_spec v₁).2, (hidxOf_spec v₂).2]; exact hb _ _ fun h ↦ hv (hidxOf_inj h)
    let eqU : U ≃ Set.range bS := Equiv.ofInjective bS bS.injective
    let eqT : Fin s ≃ Set.range b := Equiv.ofInjective b b.injective
    refine ⟨Set.range bS, bS.reindex eqU, fun v₁ v₂ hv ↦ ?_, Set.range b, b.reindex eqT,
      fun v ↦ eqT (idxOf (eqU.symm v)), fun t₁ t₂ ht ↦ ?_,
      eqT.injective.comp (hidxOf_inj.comp eqU.symm.injective), fun v ↦ ?_⟩
    · simp only [Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff bS).mp hbS _ _ (eqU.symm.injective.ne hv)
    · simp only [Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff b).mp hb _ _ (eqT.symm.injective.ne ht)
    · simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, bS, Module.Basis.coe_mk]
      exact (hidxOf_spec (eqU.symm v)).2
  · push Not at hex
    obtain rfl : S = ⊥ := eq_bot_iff.mpr fun x hxS ↦
      NonUnitalAlgebra.mem_bot.mpr (funext fun j ↦ hex j x hxS)
    let bS : Module.Basis (∅ : Set (⊥ : NonUnitalSubalgebra K A)) K
        (⊥ : NonUnitalSubalgebra K A) := Module.Basis.mk (v := fun x ↦ x.1)
      (linearIndependent_iff.mpr fun _ _ ↦ Finsupp.ext fun x ↦ (Set.notMem_empty x.1 x.2).elim)
      (fun x _ ↦ (show x = 0 from
        Subtype.ext (NonUnitalAlgebra.mem_bot.mp x.2)).symm ▸ Submodule.zero_mem _)
    let eqT : Fin s ≃ Set.range b := Equiv.ofInjective b b.injective
    refine ⟨∅, bS, fun x _ _ ↦ (Set.notMem_empty x.1 x.2).elim, Set.range b, b.reindex eqT,
      fun x ↦ (Set.notMem_empty x.1 x.2).elim, fun t₁ t₂ ht ↦ ?_,
      fun x ↦ (Set.notMem_empty x.1 x.2).elim, fun x ↦ (Set.notMem_empty x.1 x.2).elim⟩
    simp only [Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff b).mp hb _ _ (eqT.symm.injective.ne ht)

end NilpotentMaxAndCompleteness

/-! ### 5. Nilpotent modularity equivalence -/

section NilpotentEquivalence

private noncomputable def shiftVecAux {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (m : ℕ) (α : ℕ → ℕ → K) (y : ℕ → annihilator K E) : ℕ → annihilator K E :=
  (measure (fun k : ℕ ↦ m - k)).wf.fix fun k ih ↦ match k with
    | 0 => 0
    | r + 1 => if hr : r + 1 < m then (α r (r + 1))⁻¹ •
        (y r - ∑ ⟨t, ht⟩ ∈ (Finset.Ico (r + 2) m).attach, α r t • ih t (Nat.sub_lt_sub_left hr
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.mem_Ico.mp ht).1))) else 0

private lemma shiftVecAux_spec {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (m : ℕ) (α : ℕ → ℕ → K) (y : ℕ → annihilator K E)
    (hα : ∀ r : ℕ, r + 1 < m → α r (r + 1) ≠ 0) {r : ℕ} (hr : r + 1 < m) :
    ∑ t ∈ Finset.Ico (r + 1) m, α r t • shiftVecAux m α y t = y r := by
  have hsplit : Finset.Ico (r + 1) m = insert (r + 1) (Finset.Ico (r + 2) m) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hunfold : shiftVecAux m α y (r + 1) =
      (α r (r + 1))⁻¹ • (y r - ∑ t ∈ Finset.Ico (r + 2) m, α r t • shiftVecAux m α y t) := by
    rw [shiftVecAux, WellFounded.fix_eq]; simp only [hr, ↓reduceDIte]; congr 2
    exact Finset.sum_attach (Finset.Ico (r + 2) m) (fun t ↦ α r t • shiftVecAux m α y t)
  rw [hunfold, smul_smul, mul_inv_cancel₀ (hα r hr), one_smul, sub_add_cancel]

private noncomputable def annihilatorBasisWithFirst {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] {w₀ : E} (hw₀_mem : w₀ ∈ annihilator K E) (hw₀_ne : w₀ ≠ 0) :
    Σ d : ℕ, {w : Module.Basis (Fin (1 + d)) K (annihilator K E) // (w 0 : E) = w₀} := by
  classical
  let A := annihilator K E; let v₀ : A := ⟨w₀, hw₀_mem⟩
  let L : Submodule K A := Submodule.span K {v₀}
  let Q := Classical.choose (Submodule.exists_isCompl L)
  have hcompl : IsCompl L Q := Classical.choose_spec (Submodule.exists_isCompl L)
  let eL := LinearEquiv.toSpanNonzeroSingleton K A v₀ (fun h ↦ hw₀_ne (congrArg Subtype.val h))
  let bL : Module.Basis (Fin 1) K L :=
    (Pi.basisFun K (Fin 1)).map ((LinearEquiv.funUnique (Fin 1) K K).trans eL)
  let d := Module.finrank K Q
  let w : Module.Basis (Fin (1 + d)) K A :=
    ((bL.prod (Module.finBasis K Q)).map (Submodule.prodEquivOfIsCompl L Q hcompl)).reindex
      finSumFinEquiv
  refine ⟨d, ⟨w, ?_⟩⟩
  have hsymm0 : (finSumFinEquiv (m := 1) (n := d)).symm ⟨0, by omega⟩ = Sum.inl 0 :=
    finSumFinEquiv.injective (by simp [Fin.ext_iff])
  have hcop := DFunLike.congr_fun (Submodule.coe_prodEquivOfIsCompl L Q hcompl)
    (LinearMap.inl K L Q (eL (LinearEquiv.funUnique (Fin 1) K K (Pi.basisFun K (Fin 1) 0))))
  simp only [w, (Fin.ext rfl : (0 : Fin (1 + d)) = ⟨0, by omega⟩), Module.Basis.reindex_apply,
    hsymm0, Module.Basis.map_apply, Module.Basis.prod_apply]
  refine Eq.trans (congrArg Subtype.val hcop) ?_
  rw [show (LinearEquiv.funUnique (Fin 1) K K) (Pi.basisFun K (Fin 1) 0) = (1 : K) by simp,
    LinearEquiv.toSpanNonzeroSingleton_apply]; simp [v₀]

private noncomputable def rankTailSubmodule {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (b : Module.Basis ι K A) (f : ι → ℕ) (r : ℕ) : Submodule K A :=
  Submodule.span K (b '' {i : ι | r ≤ f i})

private theorem mul_mem_rankTailSubmodule_of_mem_left {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (f : ι → ℕ)
    (hf : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i < f j) {r : ℕ} {x y : A}
    (hx : x ∈ rankTailSubmodule b f r) : x * y ∈ rankTailSubmodule b f (r + 1) := by
  rw [rankTailSubmodule, mem_span_image_iff_support_subset] at hx ⊢; intro j hj
  rw [Finset.mem_coe, mem_support_iff, hb.mul_eq_sum_repr, map_sum] at hj
  have hne : ∃ i ∈ (b.repr x).support, b.repr ((b.repr x i * b.repr y i) • (b i * b i)) j ≠ 0 :=
    by_contra fun hall ↦ hj <| by
      push Not at hall
      change Finsupp.applyAddHom j (∑ i ∈ (b.repr x).support,
        b.repr ((b.repr x i * b.repr y i) • (b i * b i))) = 0
      rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hall i hi
  obtain ⟨i, hi, hij⟩ := hne
  have hadj : structureMatrix b i j ≠ 0 := fun h0 ↦ by
    rw [structureMatrix_apply] at h0; simp [h0] at hij
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (hx (Finset.mem_coe.mpr
    (mem_support_iff.mpr (Finsupp.mem_support_iff.mp hi)))) (hf i j hadj))

private theorem lowerPower_le_rankTailSubmodule {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (f : ι → ℕ)
    (hf : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i < f j) :
    ∀ r k : ℕ, 2 ^ r < k → lowerPower K A k ≤ rankTailSubmodule b f (r + 1) := by
  intro r; induction r with
  | zero =>
    intro k hk
    refine le_trans (lowerPower_antitone K A (by omega) (show 2 ≤ k by simp at hk; omega)) ?_
    rw [lowerPower_two, squareSubmodule_def, mulSubmodule_le_iff]
    exact fun x _ y _ ↦ mul_mem_rankTailSubmodule_of_mem_left b hb f hf
      ((mem_span_image_iff_support_subset b _ x).mpr fun _ _ ↦ Nat.zero_le _)
  | succ r ih =>
    intro k hk; have hk2 : 2 ≤ k := by have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega
    rw [lowerPower_eq_iSup K A hk2]; refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro x hx y hy
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    by_cases hgt : 2 ^ r < i
    · exact mul_mem_rankTailSubmodule_of_mem_left b hb f hf (ih i hgt hx)
    · rw [hb.comm]; exact mul_mem_rankTailSubmodule_of_mem_left b hb f hf (ih (k - i) (by omega) hy)

private theorem lowerPower_eq_bot_of_rankMap {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (f : ι → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hflt : ∀ i : ι, f i < m) (hf : ∀ i j : ι, structureMatrix b i j ≠ 0 → f i < f j) :
    lowerPower K A (2 ^ (m - 1) + 1) = ⊥ := by
  refine le_bot_iff.mp (le_trans (lowerPower_le_rankTailSubmodule b hb f hf (m - 1)
    (2 ^ (m - 1) + 1) (by omega)) fun x hx ↦ (Submodule.mem_bot K).mpr ?_)
  rw [rankTailSubmodule, mem_span_image_iff_support_subset] at hx
  apply b.repr.injective; ext i; rw [map_zero, Finsupp.zero_apply]; by_contra hxi
  have hle : m - 1 + 1 ≤ f i := hx (Finset.mem_coe.mpr (mem_support_iff.mpr hxi))
  have := hflt i; omega

private lemma isComplete_of_isNilpotentOfIndex_max {K E' : Type*} [Field K]
    [NonUnitalNonAssocRing E'] [Module K E'] [IsScalarTower K E' E'] [SMulCommClass K E' E']
    [FiniteDimensional K E'] {s : ℕ} (hs : 1 ≤ s) (hE : IsEvolutionAlgebra K E')
    (hdim : Module.finrank K E' = s)
    (hnilIdx : IsNilpotentOfIndex K E' (2 ^ (s - 1) + 1)) : IsComplete K E' := by
  have hnil : IsNilpotent K E' := ⟨2 ^ (s - 1) + 1, Nat.le_add_left 1 _, hnilIdx.2.1⟩
  obtain ⟨b, hb, hupper⟩ := exists_strictlyUpperTriangular_basis hE hnil hdim
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hmat0 : structureMatrix b = 0 := by
      ext i j; rw [structureMatrix_apply, Matrix.zero_apply]
      by_contra hnz; have hlt := hupper i j hnz; omega
    exact (isComplete_congr ((equivOfMatrix b hb).trans (ofMatrixCastEquiv hmat0))).mpr
      isComplete_ofMatrix_zero
  · have hsuper : ∀ (i : Fin s) (hi : i.val + 1 < s),
        structureMatrix b i ⟨i.val + 1, hi⟩ ≠ 0 := fun i hi hzero ↦ by
      let f : Fin s → ℕ := fun j ↦ if j.val ≤ i.val then j.val else j.val - 1
      have hfmono : ∀ u v : Fin s, structureMatrix b u v ≠ 0 → f u < f v := fun u v huv ↦ by
        have huv_lt := Fin.lt_def.mp (hupper u v huv); dsimp only [f]; split_ifs with hu hv hv
        · exact huv_lt
        · by_contra; exact huv (by
            simpa only [show u = i from Fin.ext (by omega),
              show v = ⟨i.val + 1, hi⟩ from Fin.ext (by dsimp; omega)] using hzero)
        all_goals omega
      have hbot_small := lowerPower_eq_bot_of_rankMap b hb f (m := s - 1) (by omega)
        (fun j ↦ by dsimp only [f]; split_ifs <;> omega) hfmono
      have hpow_le : 2 ^ ((s - 1) - 1) + 1 ≤ 2 ^ (s - 1) := by
        have h1 : 1 ≤ 2 ^ ((s - 1) - 1) := Nat.one_le_two_pow
        have hpow : 2 ^ (s - 1) = 2 ^ ((s - 1) - 1) * 2 := by
          conv_lhs => rw [show s - 1 = (s - 1) - 1 + 1 by omega, pow_succ]
        omega
      exact hnilIdx.2.2 <| by
        rw [Nat.add_sub_cancel]
        exact le_bot_iff.mp (hbot_small ▸ lowerPower_antitone K E' (Nat.le_add_left 1 _) hpow_le)
    exact (isComplete_congr (equivOfMatrix b hb)).mpr
      (isComplete_ofMatrix_of_strictlyUpperTriangular_superdiag (structureMatrix b) hupper hsuper)

private lemma sum_filter_eq_sum_orderEmb {n : ℕ} (sI : Finset (Fin n))
    {M : Type*} [AddCommMonoid M] (g : Fin n → M) :
    (∑ j ∈ sI, g j) = ∑ t : Fin sI.card, g (sI.orderEmbOfFin rfl t) :=
  (Finset.sum_bij (fun (t : Fin sI.card) _ ↦ sI.orderEmbOfFin rfl t)
    (fun t _ ↦ Finset.orderEmbOfFin_mem sI rfl t)
    (fun _ _ _ _ h ↦ (sI.orderEmbOfFin rfl).injective h)
    (fun _ hj ↦ let ⟨t, ht⟩ := (Finset.range_orderEmbOfFin sI rfl).symm ▸ Finset.mem_coe.mpr hj
      ⟨t, Finset.mem_univ t, ht⟩)
    (fun _ _ ↦ rfl)).symm

private lemma finrank_annihilator_eq_card {ι K E : Type*} [Fintype ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    [DecidablePred fun i : ι ↦ b i * b i = 0] :
    Module.finrank K (annihilator K E) =
      (Finset.univ.filter (fun i : ι ↦ b i * b i = 0)).card := by
  let sZ := Finset.univ.filter (fun i : ι ↦ b i * b i = 0)
  rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb,
    show b '' {i : ι | b i * b i = 0} = Set.range (b ∘ Subtype.val : sZ → E) by ext x; simp [sZ],
    finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective),
    Fintype.card_coe]

/-- **Structure decomposition for modular nilpotent evolution algebras**: over a quadratically
closed field `K` of characteristic `≠ 2`, every `n`-dimensional modular nilpotent evolution algebra
`E` is isomorphic to `OfMatrix 0` or to `OfMatrix ω × OfMatrix 0` where `ω` is `k × k`
(`2 ≤ k ≤ n`) and `OfMatrix ω` has maximal index of nilpotency `2 ^ (k - 1) + 1`. -/
theorem exists_iso_zero_or_nilMax_of_isNilpotent_of_isModularLattice
    {K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E) (hnil : IsNilpotent K E)
    (hmod : IsModularLattice (NonUnitalSubalgebra K E)) {n : ℕ}
    (hdim : Module.finrank K E = n) :
    Nonempty (E ≃ₙₐ[K] OfMatrix (0 : Matrix (Fin n) (Fin n) K)) ∨
      ∃ (k : ℕ) (ω : Matrix (Fin k) (Fin k) K),
        2 ≤ k ∧ k ≤ n ∧ IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (k - 1) + 1) ∧
        Nonempty (E ≃ₙₐ[K] OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - k)) (Fin (n - k)) K)) := by
  classical
  obtain ⟨b, hb, hupper⟩ := exists_strictlyUpperTriangular_basis hE hnil hdim
  let sI := Finset.univ.filter (fun i : Fin n ↦ b i * b i ≠ 0); let m := sI.card
  by_cases hm0 : m = 0
  · refine Or.inl ⟨(equivOfMatrix b hb).trans (ofMatrixCastEquiv ?_)⟩
    ext i j; rw [structureMatrix_apply, Matrix.zero_apply]
    have hbi0 : b i * b i = 0 := by_contra fun hne ↦ by
      have hpos : 0 < m := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      omega
    rw [hbi0, map_zero, Finsupp.zero_apply]
  · refine Or.inr ?_
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_lt : m < n := by
      let last : Fin n :=
        ⟨n - 1, Nat.sub_lt (Fin.pos (Finset.card_pos.mp hm_pos).choose) zero_lt_one⟩
      have hlast0 : b last * b last = 0 := by
        apply b.repr.injective; ext j; rw [map_zero, Finsupp.zero_apply]
        by_contra hne0; have hlt := Fin.lt_def.mp (hupper last j hne0); dsimp [last] at hlt; omega
      have hcard_le := Finset.card_le_card
        (Finset.subset_erase.mpr ⟨Finset.subset_univ sI, show last ∉ sI by simp [sI, hlast0]⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
        Fintype.card_fin] at hcard_le
      change m ≤ n - 1 at hcard_le; omega
    let ord := sI.orderEmbOfFin rfl
    have hord_rng : ∀ {j : Fin n}, j ∈ sI → ∃ q : Fin m, ord q = j := fun {j} hj ↦ by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin sI rfl] at hj; exact hj
    have hw₀_ne : b (ord ⟨m - 1, by omega⟩) * b (ord ⟨m - 1, by omega⟩) ≠ 0 :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl ⟨m - 1, by omega⟩)).2
    have hw₀_mem : b (ord ⟨m - 1, by omega⟩) * b (ord ⟨m - 1, by omega⟩) ∈ annihilator K E := by
      rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb,
        mul_self_eq_sum_structureMatrix b (ord ⟨m - 1, by omega⟩)]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : structureMatrix b (ord ⟨m - 1, by omega⟩) j = 0
      · rw [hj, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
        have hlt := hupper _ _ hj; by_contra hne0
        obtain ⟨q, rfl⟩ := hord_rng (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩)
        have hq : m - 1 < q.val := Fin.lt_def.mp (ord.lt_iff_lt.mp hlt); omega
    obtain ⟨d, ⟨w, hw0⟩⟩ := annihilatorBasisWithFirst hw₀_mem hw₀_ne
    let s := m + 1
    have ⟨hs2, hsn⟩ : 2 ≤ s ∧ s ≤ n := by omega
    let sZ := Finset.univ.filter (fun j : Fin n ↦ b j * b j = 0)
    have hdisj : Disjoint sI sZ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hunion : sI ∪ sZ = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        sI, sZ]; exact ne_or_eq (b j * b j) 0
    have hd_ns : d = n - s := by
      have hfin_ann : Module.finrank K (annihilator K E) = 1 + d := by
        simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis w
      have hfin_sZ : Module.finrank K (annihilator K E) = sZ.card := by
        convert finrank_annihilator_eq_card b hb
      have hpart : sI.card + sZ.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    let α : ℕ → ℕ → K := fun r t ↦ if hr : r < m then
      if ht : t < m then structureMatrix b (ord ⟨r, hr⟩) (ord ⟨t, ht⟩) else 0 else 0
    have hα_zero : ∀ r t : ℕ, r < m → t < m → ¬ r < t → α r t = 0 := fun r t hr ht hlt ↦ by
      dsimp only [α]; rw [dite_eq_left hr, dite_eq_left ht]; by_contra hnz
      exact hlt (Fin.lt_def.mp (ord.lt_iff_lt.mp (hupper _ _ hnz)))
    have hy_mem_ann : ∀ r : ℕ, (hr : r < m) →
        (∑ j ∈ sZ, structureMatrix b (ord ⟨r, hr⟩) j • b j) ∈ annihilator K E := fun r hr ↦ by
      rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb]
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
    let y : ℕ → annihilator K E := fun r ↦
      if hr : r < m then ⟨∑ j ∈ sZ, structureMatrix b (ord ⟨r, hr⟩) j • b j, hy_mem_ann r hr⟩
      else 0
    have hmul_b_fin : ∀ r : ℕ, (hr : r < m) → b (ord ⟨r, hr⟩) * b (ord ⟨r, hr⟩) =
        (∑ t : Fin m, α r t.val • b (ord t)) + (y r : E) := fun r hr ↦ by
      rw [mul_self_eq_sum_structureMatrix b (ord ⟨r, hr⟩), ← hunion, Finset.sum_union hdisj]
      simp only [y, hr, ↓reduceDIte]; congr 1
      rw [sum_filter_eq_sum_orderEmb sI]
      exact Finset.sum_congr rfl fun t _ ↦ by
        dsimp only [ord, α]; rw [dite_eq_left hr, dite_eq_left t.isLt]
    have hα_super : ∀ r : ℕ, r + 1 < m → α r (r + 1) ≠ 0 := by
      let annIdeal := annihilatorIdeal K E; let Λ : Set (Fin n) := {i : Fin n | b i * b i = 0}
      have hI : annIdeal.toSubmodule = Submodule.span K (b '' Λ) :=
        Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb
      let bQ₀ := basicIdealQuotientBasis b Λ annIdeal hI
      have hbQ₀ : IsNaturalBasis bQ₀ := isNaturalBasis_basicIdealQuotientBasis b hb Λ annIdeal hI
      let eQ : Fin m ≃ {i : Fin n // i ∉ Λ} := Equiv.ofBijective
        (fun q ↦ ⟨ord q, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl q)).2⟩)
        ⟨fun _ _ h ↦ ord.injective (Subtype.mk.inj h), fun j ↦
          let ⟨q, hq⟩ := hord_rng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          ⟨q, Subtype.ext hq⟩⟩
      let bQ : Module.Basis (Fin m) K (E ⧸ annIdeal) := bQ₀.reindex eQ.symm
      have hbQ : IsNaturalBasis bQ := fun q₁ q₂ hne ↦ by
        simp only [bQ, Module.Basis.reindex_apply]; exact hbQ₀ _ _ (eQ.injective.ne hne)
      have hbQ_apply : ∀ q : Fin m, bQ q = annIdeal.mkQ (b (ord q)) := fun q ↦ by
        dsimp only [bQ]; rw [Module.Basis.reindex_apply, Equiv.symm_symm,
          basicIdealQuotientBasis_apply]; rfl
      have hstructQ : ∀ q₁ q₂ : Fin m,
          structureMatrix bQ q₁ q₂ = structureMatrix b (ord q₁) (ord q₂) := fun q₁ q₂ ↦ by
        have hsum_sZ : (∑ j ∈ sZ, annIdeal.mkQ (structureMatrix b (ord q₁) j • b j)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [map_smul, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr (by
              rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, hI]
              exact Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩), smul_zero]
        rw [structureMatrix_apply, hbQ_apply q₁, ← map_mul,
          mul_self_eq_sum_structureMatrix b (ord q₁), ← hunion, Finset.sum_union hdisj,
          map_add, map_sum, map_sum, hsum_sZ, add_zero, sum_filter_eq_sum_orderEmb sI, map_sum]
        change Finsupp.applyAddHom q₂ (∑ q : Fin m,
          bQ.repr (annIdeal.mkQ (structureMatrix b (ord q₁) (ord q) • b (ord q)))) = _
        rw [map_sum, Finset.sum_eq_single q₂]
        · rw [map_smul, ← hbQ_apply q₂]; simp
        · intro q _ hne; rw [map_smul, ← hbQ_apply q]; simp [hne]
        · intro hni; exact (hni (Finset.mem_univ q₂)).elim
      have : FiniteDimensional K (E ⧸ annIdeal) := Module.Finite.of_basis bQ
      have hannQ : Module.finrank K (annihilator K (E ⧸ annIdeal)) ≤ 1 := by
        rw [finrank_annihilator_eq_card bQ hbQ]; refine Finset.card_le_one.mpr fun q₁ h₁ q₂ h₂ ↦ ?_
        have hq₁ := (Finset.mem_filter.mp h₁).2; have hq₂ := (Finset.mem_filter.mp h₂).2
        rw [hbQ_apply q₁, ← map_mul, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff] at hq₁
        rw [hbQ_apply q₂, ← map_mul, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff] at hq₂
        exact ord.injective (eq_of_mul_self_ne_zero_mem_annihilator hnil hmod b hb
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl q₁)).2
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl q₂)).2 hq₁ hq₂)
      intro r hr; dsimp only [α]
      rw [dite_eq_left (by omega : r < m), dite_eq_left hr, ← hstructQ]
      exact superdiag_ne_zero_of_isNilpotent_of_isModularLattice_of_finrank_annihilator_le_one
        (hnil.map_surjective (R := K) annIdeal.mkQ_surjective)
        (isModularLattice_subalgebra_map_surjective annIdeal.mkQ_surjective hmod) hannQ bQ hbQ
        (fun q₁ q₂ hnz ↦ by rw [hstructQ] at hnz; exact ord.lt_iff_lt.mp (hupper _ _ hnz)) hr
    let z := shiftVecAux m α y
    let c : Fin s ⊕ Fin d → E := Sum.elim
      (fun r ↦ if hr : r.val < m then b (ord ⟨r.val, hr⟩) + (z r.val : E) else (w 0 : E))
      (fun j ↦ (w ⟨1 + j.val, by omega⟩ : E))
    have hc_span : ⊤ ≤ Submodule.span K (Set.range c) := by
      have hann_le : annihilator K E ≤ Submodule.span K (Set.range c) := fun x hx ↦ by
        have hx' := congrArg Subtype.val (w.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum (annihilator K E)] at hx'; simp only [SetLike.val_smul] at hx'
        rw [← hx']; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        rcases eq_or_ne i.val 0 with hi0 | hi0
        · exact Submodule.subset_span
            ⟨Sum.inl ⟨m, by omega⟩, by simp [c, show i = 0 from Fin.ext hi0]⟩
        · exact Submodule.subset_span ⟨Sum.inr ⟨i.val - 1, by omega⟩, by
            simp only [c, Sum.elim_inr]; congr 2; ext; simp; omega⟩
      intro x _; refine Submodule.span_le.mpr ?_ (b.span_eq.symm ▸ (Submodule.mem_top : x ∈ ⊤))
      rintro _ ⟨j, rfl⟩
      by_cases hj0 : b j * b j = 0
      · exact hann_le (by rw [Papers.arxiv_2604_01111.annihilator_eq_span_mul_self_eq_zero b hb]
                          exact Submodule.subset_span ⟨j, hj0, rfl⟩)
      · obtain ⟨q, rfl⟩ := hord_rng (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
        rw [show b (ord q) = c (Sum.inl ⟨q.val, by omega⟩) - (z q.val : E) by
          simp only [c, Sum.elim_inl, dite_eq_left q.isLt, Fin.eta]
          exact (add_sub_cancel_right _ _).symm]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (hann_le (z q.val).2)
    have hc_card : Fintype.card (Fin s ⊕ Fin d) = Module.finrank K E := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim]; omega
    let bNew := basisOfTopLeSpanOfCardEqFinrank c hc_span hc_card
    have hbNew_apply : ∀ idx : Fin s ⊕ Fin d, bNew idx = c idx :=
      congrFun (coe_basisOfTopLeSpanOfCardEqFinrank c hc_span hc_card)
    have h_ann_mul : ∀ {x : E}, x ∈ annihilator K E → ∀ y : E, x * y = 0 ∧ y * x = 0 :=
      fun hx y ↦ mem_annihilator_iff.mp hx y
    have hc_nat : IsNaturalBasis bNew := by
      intro idx₁ idx₂ hne; rw [hbNew_apply, hbNew_apply]
      rcases idx₁ with r₁ | j₁ <;> rcases idx₂ with r₂ | j₂
      · by_cases hr₁ : r₁.val < m <;> by_cases hr₂ : r₂.val < m
        · simp only [c, Sum.elim_inl, dite_eq_left hr₁, dite_eq_left hr₂]
          have hord_ne : ord ⟨r₁.val, hr₁⟩ ≠ ord ⟨r₂.val, hr₂⟩ :=
            fun h ↦ hne (congrArg Sum.inl (Fin.ext (Fin.mk.inj (ord.injective h))))
          rw [add_mul, mul_add, mul_add, hb _ _ hord_ne, (h_ann_mul (z r₂.val).2 _).2,
            (h_ann_mul (z r₁.val).2 _).1, (h_ann_mul (z r₁.val).2 _).1, add_zero, add_zero]
        · simp only [c, Sum.elim_inl, dite_eq_left hr₁, dite_eq_right hr₂]
          exact (h_ann_mul (w 0).2 _).2
        · simp only [c, Sum.elim_inl, dite_eq_right hr₁, dite_eq_left hr₂]
          exact (h_ann_mul (w 0).2 _).1
        · exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hne
      · exact (h_ann_mul (w ⟨1 + j₂.val, by omega⟩).2 _).2
      · exact (h_ann_mul (w ⟨1 + j₁.val, by omega⟩).2 _).1
      · exact (h_ann_mul (w ⟨1 + j₁.val, by omega⟩).2 _).1
    let ω : Matrix (Fin s) (Fin s) K := Matrix.of fun r t ↦ if hr : r.val < m then
      if ht : t.val < m then if r.val < t.val then α r.val t.val else 0
      else if r.val + 1 = m ∧ t.val = m then 1 else 0 else 0
    have hsum_ω : ∀ r₁ : Fin s, (hr₁ : r₁.val < m) →
        (∑ t : Fin s, ω r₁ t • c (Sum.inl t)) = c (Sum.inl r₁) * c (Sum.inl r₁) := fun r₁ hr₁ ↦ by
      have hsq_r₁ : c (Sum.inl r₁) * c (Sum.inl r₁) =
          b (ord ⟨r₁.val, hr₁⟩) * b (ord ⟨r₁.val, hr₁⟩) := by
        simp only [c, Sum.elim_inl, dite_eq_left hr₁]; have hz := h_ann_mul (z r₁.val).2
        rw [add_mul, mul_add, mul_add, (hz _).2, (hz _).1, (hz _).1, add_zero, add_zero, add_zero]
      have hω_cast : ∀ t : Fin m, ω r₁ t.castSucc = α r₁.val t.val := fun t ↦ by
        simp only [ω, Matrix.of_apply, dite_eq_left hr₁, Fin.val_castSucc, dite_eq_left t.isLt]
        split_ifs with hrt <;> [rfl; exact (hα_zero _ _ hr₁ t.isLt hrt).symm]
      change (∑ t : Fin (m + 1), ω r₁ t • c (Sum.inl t)) = _
      rw [hsq_r₁, Fin.sum_univ_castSucc, hmul_b_fin r₁.val hr₁, show
          (∑ t : Fin m, ω r₁ t.castSucc • c (Sum.inl t.castSucc)) =
            (∑ t : Fin m, α r₁.val t.val • b (ord t)) +
              ∑ t : Fin m, α r₁.val t.val • (z t.val : E) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by
          simp only [c, Sum.elim_inl, Fin.val_castSucc, dite_eq_left t.isLt, hω_cast t,
            Fin.eta, smul_add]]
      by_cases hr₁_last : r₁.val + 1 < m
      · have hlast0 : ω r₁ (Fin.last m) = 0 := by
          simp only [ω, Matrix.of_apply, dite_eq_left hr₁, Fin.val_last, lt_irrefl m, ↓reduceDIte,
            ite_eq_right_iff]; intro h; omega
        have hz_sum : (∑ t : Fin m, α r₁.val t.val • (z t.val : E)) = (y r₁.val : E) := by
          have hspec := congrArg Subtype.val (shiftVecAux_spec m α y hα_super hr₁_last)
          rw [Submodule.coe_sum (annihilator K E)] at hspec; simp only [SetLike.val_smul] at hspec
          have hfin_range : (∑ t : Fin m, α r₁.val t.val • (z t.val : E)) =
              ∑ t ∈ Finset.range m, α r₁.val t • (z t : E) := by
            rw [Finset.sum_fin_eq_sum_range]
            exact Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
          rw [← hspec, hfin_range]
          refine (Finset.sum_subset (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            fun t ht hnt ↦ ?_).symm
          have htm := Finset.mem_range.mp ht; rw [Finset.mem_Ico, not_and_or] at hnt
          rw [hα_zero _ _ hr₁ htm (by omega), zero_smul]
        rw [hlast0, zero_smul, add_zero, hz_sum]
      · have hr₁_eq : r₁.val = m - 1 := by omega
        have h0_all : ∀ t : Fin m, α r₁.val t.val = 0 := fun t ↦ hα_zero _ _ hr₁ t.isLt (by omega)
        have hlast1 : ω r₁ (Fin.last m) = 1 := by
          simp only [ω, Matrix.of_apply, dite_eq_left hr₁, Fin.val_last, lt_irrefl m, ↓reduceDIte]
          exact ite_eq_left ⟨by omega, trivial⟩
        have hy_last_eq : (y r₁.val : E) = (w 0 : E) := by
          rw [hw0, hr₁_eq]; have h1 := hmul_b_fin (m - 1) (by omega)
          simp only [y, show m - 1 < m by omega, ↓reduceDIte] at h1 ⊢
          rw [Finset.sum_eq_zero fun t _ ↦ by
            rw [show α (m - 1) t.val = 0 from by simpa [hr₁_eq] using h0_all t, zero_smul],
            zero_add] at h1; exact h1.symm
        simp only [h0_all, zero_smul, Finset.sum_const_zero, add_zero, hlast1, one_smul,
          show c (Sum.inl (Fin.last m)) = (w 0 : E) by simp [c], hy_last_eq]
    have hmul_inl : ∀ r₁ : Fin s,
        c (Sum.inl r₁) * c (Sum.inl r₁) = ∑ t : Fin s, ω r₁ t • bNew (Sum.inl t) := fun r₁ ↦ by
      by_cases hr₁ : r₁.val < m
      · simp_rw [hbNew_apply]; exact (hsum_ω r₁ hr₁).symm
      · simp only [c, Sum.elim_inl, dite_eq_right hr₁, (h_ann_mul (w 0).2 _).1]
        symm; exact Finset.sum_eq_zero fun t _ ↦ by simp [ω, hr₁]
    have hmul_inr : ∀ j : Fin d, c (Sum.inr j) * c (Sum.inr j) = 0 := fun j ↦ by
      simp only [c, Sum.elim_inr]; exact (h_ann_mul (w ⟨1 + j.val, by omega⟩).2 _).1
    have hblock : structureMatrix bNew = Matrix.fromBlocks ω 0 0 0 := by
      ext idx₁ idx₂; rw [structureMatrix_apply, hbNew_apply]
      rcases idx₁ with r₁ | j₁ <;> rcases idx₂ with r₂ | j₂
      · rw [Matrix.fromBlocks_apply₁₁, hmul_inl r₁, map_sum]
        change Finsupp.applyAddHom (Sum.inl r₂)
          (∑ t : Fin s, bNew.repr (ω r₁ t • bNew (Sum.inl t))) = _
        rw [map_sum, Finset.sum_eq_single r₂ (fun _ _ ht ↦ by simp [ht])
          fun hni ↦ (hni (Finset.mem_univ _)).elim]; simp
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hmul_inl r₁, map_sum]
        change Finsupp.applyAddHom (Sum.inr j₂)
          (∑ t : Fin s, bNew.repr (ω r₁ t • bNew (Sum.inl t))) = 0
        rw [map_sum]; exact Finset.sum_eq_zero fun t _ ↦ by simp
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hmul_inr j₁, map_zero, Finsupp.zero_apply]
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hmul_inr j₁, map_zero, Finsupp.zero_apply]
    have hω_upper : ∀ i j : Fin s, ω i j ≠ 0 → i < j := fun i j hij ↦ by
      simp only [ω, Matrix.of_apply] at hij
      split_ifs at hij <;> first | exact Fin.lt_def.mpr (by omega) | exact (hij rfl).elim
    have hω_super : ∀ (i : Fin s) (hi : i.val + 1 < s), ω i ⟨i.val + 1, hi⟩ ≠ 0 := fun i hi ↦ by
      have him : i.val < m := by omega
      simp only [ω, Matrix.of_apply, dite_eq_left him]
      by_cases hi1m : i.val + 1 < m
      · rw [dite_eq_left hi1m, ite_eq_left (Nat.lt_succ_self i.val)]; exact hα_super i.val hi1m
      · rw [dite_eq_right hi1m, ite_eq_left ⟨by omega, by omega⟩]; exact one_ne_zero
    have hnilIdx := isNilpotentOfIndex_of_strictlyUpperTriangular_superdiag
      (by omega : 1 ≤ s) ω hω_upper hω_super
    let eFin : Fin d ≃ Fin (n - s) := finCongr hd_ns
    have h0_eq : (0 : Matrix (Fin d) (Fin d) K).submatrix eFin.symm eFin.symm = 0 := by ext i j; rfl
    exact ⟨s, ω, hs2, hsn, hnilIdx, ⟨((equivOfMatrix bNew hc_nat).trans
      (ofMatrixCastEquiv hblock)).trans ((ofMatrixSumEquivProd ω _).trans
      (prodAlgEquiv (NonUnitalAlgEquiv.refl K (OfMatrix ω))
        ((ofMatrixReindexEquiv _ eFin).trans (ofMatrixCastEquiv h0_eq))))⟩⟩

/-- **Nilpotent modularity equivalence**: over any quadratically closed field `K` of characteristic
`≠ 2`, for a finite-dimensional nilpotent evolution algebra `E`, modularity of
`NonUnitalSubalgebra K E`, isomorphism with `OfMatrix 0` or `OfMatrix ω × OfMatrix 0` (`2 ≤ k`)
of maximal nilpotency index `2 ^ (k - 1) + 1`, and completeness (`IsComplete K E`) are TFAE. -/
theorem nilpotent_modularity_tfae
    {K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E) (hnil : IsNilpotent K E) :
    List.TFAE
      [IsModularLattice (NonUnitalSubalgebra K E),
       Nonempty (E ≃ₙₐ[K] OfMatrix (0 : Matrix (Fin (Module.finrank K E))
         (Fin (Module.finrank K E)) K)) ∨
         ∃ (k : ℕ) (ω : Matrix (Fin k) (Fin k) K),
           2 ≤ k ∧ k ≤ Module.finrank K E ∧
           IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (k - 1) + 1) ∧
           Nonempty (E ≃ₙₐ[K]
             OfMatrix ω × OfMatrix (0 : Matrix (Fin (Module.finrank K E - k))
               (Fin (Module.finrank K E - k)) K)),
       IsComplete K E] := by
  tfae_have 1 → 2 := fun hmod ↦
    exists_iso_zero_or_nilMax_of_isNilpotent_of_isModularLattice hE hnil hmod rfl
  tfae_have 2 → 3 := fun h ↦ by
    rcases h with h0 | ⟨k, ω, hk, _, hidx, h0⟩
    · exact (isComplete_congr (Classical.choice h0)).mpr isComplete_ofMatrix_zero
    · have : FiniteDimensional K (OfMatrix ω) := Module.Finite.of_basis (stdBasis ω)
      exact (isComplete_congr (Classical.choice h0)).mpr (isComplete_prod_zero
        (isComplete_of_isNilpotentOfIndex_max (by omega) (isEvolutionAlgebra_ofMatrix ω)
          (by rw [finrank_ofMatrix, Fintype.card_fin]) hidx))
  tfae_have 3 → 1 := isModularLattice_of_isComplete
  tfae_finish

/-- Equivalence of modularity and completeness for finite-dimensional nilpotent evolution algebras
over any quadratically closed field `K` of characteristic `≠ 2`. -/
theorem isModularLattice_iff_isComplete_of_isNilpotent
    {K E : Type*} [Field K] [IsQuadraticallyClosed K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E) (hnil : IsNilpotent K E) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔ IsComplete K E :=
  (nilpotent_modularity_tfae hE hnil).out 1 3

/-- **Complex nilpotent modularity equivalence**: over `ℂ`, a finite-dimensional nilpotent
evolution algebra `E` is modular iff it is isomorphic to `OfMatrix 0` or `OfMatrix ω × OfMatrix 0`
(`2 ≤ k`) with maximal nilpotency index, iff `E` is complete. -/
theorem nilpotent_modularity_tfae_complex
    {E : Type*} [NonUnitalNonAssocRing E] [Module ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [FiniteDimensional ℂ E]
    (hE : IsEvolutionAlgebra ℂ E) (hnil : IsNilpotent ℂ E) :
    List.TFAE
      [IsModularLattice (NonUnitalSubalgebra ℂ E),
       Nonempty (E ≃ₙₐ[ℂ] OfMatrix (0 : Matrix (Fin (Module.finrank ℂ E))
         (Fin (Module.finrank ℂ E)) ℂ)) ∨
         ∃ (k : ℕ) (ω : Matrix (Fin k) (Fin k) ℂ),
           2 ≤ k ∧ k ≤ Module.finrank ℂ E ∧
           IsNilpotentOfIndex ℂ (OfMatrix ω) (2 ^ (k - 1) + 1) ∧
           Nonempty (E ≃ₙₐ[ℂ]
             OfMatrix ω × OfMatrix (0 : Matrix (Fin (Module.finrank ℂ E - k))
               (Fin (Module.finrank ℂ E - k)) ℂ)),
       IsComplete ℂ E] :=
  nilpotent_modularity_tfae hE hnil

/-- Positive joint witness for `nilpotent_modularity_tfae_complex`: the `3`-dimensional nilpotent
evolution algebra `OfMatrix (nilpotentPathMatrix 2 ℂ) × OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ)`
is complete and modular. -/
theorem nilpotent_modularity_complex_pos_witness :
    let E := OfMatrix (nilpotentPathMatrix 2 ℂ) × OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ)
    IsEvolutionAlgebra ℂ E ∧ IsNilpotent ℂ E ∧
      IsModularLattice (NonUnitalSubalgebra ℂ E) ∧ IsComplete ℂ E := by
  intro E
  have : FiniteDimensional ℂ (OfMatrix (nilpotentPathMatrix 2 ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have hcomp : IsComplete ℂ E := isComplete_prod_zero (isComplete_nilpotentPath 2)
  exact ⟨hcomp.isEvolutionAlgebra,
    isNilpotent_prod ⟨2 ^ (2 - 1) + 1, by omega,
      (isNilpotentOfIndex_nilpotentPathMatrix (K := ℂ) (n := 2) (by omega)).2.1⟩
      isNilpotent_ofMatrix_zero,
    isModularLattice_of_isComplete hcomp, hcomp⟩

/-- Negative sharpness witness: over `ℂ`, `Remark34Alg ℂ` is a nilpotent evolution algebra that
fails modularity (in contrast to `Remark34Alg ℝ`). -/
theorem not_isModularLattice_remark34Alg_complex :
    ¬ IsModularLattice (NonUnitalSubalgebra ℂ (Remark34Alg ℂ)) := fun hmod ↦
  not_exists_mul_self_mem_annihilator_of_isNilpotent_of_isModularLattice
    (stdBasis (remark34Matrix ℂ)) (isNaturalBasis_stdBasis _) (isNilpotent_remark34Alg ℂ) hmod
    ⟨stdBasis (remark34Matrix ℂ) 0 + stdBasis (remark34Matrix ℂ) 1, remark34_add_witness ℂ⟩

end NilpotentEquivalence

end

end Papers.arxiv_2604_01111
