module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21181.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Good Coordinate Locus Strata and the Triangle Cone Example

This module formalizes the stratum-by-stratum characterization of the good coordinate locus
$U_\Gamma$, its consequences for polynomial and rational hulls of compact sets, and the
two-dimensional triangle cone example from Section 2 of Duong Thi Thuy Van
and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with exponents in compact
convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`).

## Main declarations

* `Papers.arxiv_2610_21181.coordSubspace`, `Papers.arxiv_2610_21181.supportIndices`,
  `Papers.arxiv_2610_21181.monomialFibre`: coordinate subspaces $\mathbb{R}^J$, support
  coordinate sets $\{j : z_j \ne 0\}$, and monomial fibres $F(z)$.
* `Papers.arxiv_2610_21181.monomialFibre_eq_singleton_of_mem_goodLocus`,
  `Papers.arxiv_2610_21181.goodLocus_strata_tfae`: equivalence between lying in $U_\Gamma$,
  spanning $\mathbb{R}^J$ with positive extensions into every outside coordinate, and boundedness
  of the monomial fibre $F(z)$.
* `Papers.arxiv_2610_21181.subset_goodLocus_of_isAlgConvex`,
  `Papers.arxiv_2610_21181.subset_goodLocus_of_isRationallyConvex`,
  `Papers.arxiv_2610_21181.exists_finset_goodExponents_cover`,
  `Papers.arxiv_2610_21181.nonempty_interior_of_isAlgConvex`,
  `Papers.arxiv_2610_21181.nonempty_interior_of_algRationalHull_eq`,
  `Papers.arxiv_2610_21181.notMem_zero_of_isAlgConvex_of_ne_positiveOrthant`,
  `Papers.arxiv_2610_21181.notMem_zero_of_algRationalHull_eq_of_ne_positiveOrthant`: compactness
  and non-degeneracy consequences for $\Gamma$-convex and $\Gamma$-rationally convex sets.
* `Papers.arxiv_2610_21181.triangleSet`, `Papers.arxiv_2610_21181.coneOfSet_triangleSet_eq`,
  `Papers.arxiv_2610_21181.mem_goodExponentsCone_triangleSet_iff`,
  `Papers.arxiv_2610_21181.goodLocusCone_triangleSet_eq`,
  `Papers.arxiv_2610_21181.isCompact_triangleBidiscSet`,
  `Papers.arxiv_2610_21181.isAlgConvex_triangleBidiscSet`,
  `Papers.arxiv_2610_21181.algHull_triangleSet_unitTorus_eq`,
  `Papers.arxiv_2610_21181.algHull_triangleSet_singleton_zero_fst_eq`,
  `Papers.arxiv_2610_21181.not_isBounded_algHull_unitTorus`: explicit analysis of the
  triangle cone $\Gamma_S = \{0 \le x_2 \le x_1\}$ in $\mathbb{R}_+^2$.

## Source correspondence

* Section 2:
  `coordSubspace`, `supportIndices`, `monomialFibre`, `goodLocus_strata_tfae`,
  `monomialFibre_eq_singleton_of_mem_goodLocus`, `subset_goodLocus_of_isAlgConvex`,
  `subset_goodLocus_of_isRationallyConvex`, `exists_finset_goodExponents_cover`,
  `nonempty_interior_of_isAlgConvex`, `nonempty_interior_of_algRationalHull_eq`,
  `notMem_zero_of_isAlgConvex_of_ne_positiveOrthant`,
  `notMem_zero_of_algRationalHull_eq_of_ne_positiveOrthant`,
  `triangleSet`, `coneOfSet_triangleSet_eq`, `mem_goodExponentsCone_triangleSet_iff`,
  `goodLocusCone_triangleSet_eq`, `isCompact_triangleBidiscSet`,
  `isAlgConvex_triangleBidiscSet`, `algHull_triangleSet_unitTorus_eq`,
  `algHull_triangleSet_singleton_zero_fst_eq`, `not_isBounded_algHull_unitTorus`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric MvPolynomial Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Coordinate Subspaces, Support Indices, and Monomial Fibres -/

section Strata

variable {n : ℕ}

@[simp]
theorem toRealVec_single_one (i : Fin n) :
    toRealVec (Finsupp.single i 1) = Pi.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Finsupp.single_eq_of_ne hji, Pi.single_eq_of_ne hji]

private lemma toRealVec_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n →₀ ℕ) :
    toRealVec (∑ i ∈ s, f i) = ∑ i ∈ s, toRealVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma smul_single_one (i : Fin n) (c : ℝ) :
    c • Pi.single i (1 : ℝ) = Pi.single i c := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

private lemma eval_monomial_one (z : Fin n → ℂ) (α : Fin n →₀ ℕ) :
    eval z (monomial α (1 : ℂ)) = ∏ i ∈ α.support, z i ^ α i := by
  rw [eval_monomial, one_mul]; rfl

private lemma sum_mem_cone {ι : Type*} (Γ : ConvexCone ℝ (Fin n → ℝ))
    (h0 : (0 : Fin n → ℝ) ∈ Γ) (s : Finset ι) (f : ι → Fin n → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Γ) : (∑ i ∈ s, f i) ∈ Γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Γ.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The coordinate subspace `ℝ^J = {x : Fin n → ℝ | ∀ i ∉ J, x i = 0}` indexed by
`J : Set (Fin n)`. -/
def coordSubspace (J : Set (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i ∉ J, x i = 0}

@[simp]
theorem mem_coordSubspace_iff {J : Set (Fin n)} {x : Fin n → ℝ} :
    x ∈ coordSubspace J ↔ ∀ i ∉ J, x i = 0 :=
  Iff.rfl

/-- `coordSubspace J` bundled as an `ℝ`-submodule of `Fin n → ℝ`. -/
def coordSubmodule (J : Set (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := coordSubspace J
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c {x} hx i hi := by simp [hx i hi]

/-- `coordSubmodule J` is spanned over `ℝ` by the standard basis vectors `e_j` (`j ∈ J`). -/
theorem coordSubmodule_eq_span_single (J : Set (Fin n)) :
    coordSubmodule J = Submodule.span ℝ (Set.range fun j : J ↦ Pi.single (j : Fin n) (1 : ℝ)) := by
  apply le_antisymm
  · intro x hx
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · rw [← smul_single_one]
      exact Submodule.smul_mem _ (x i) (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · simp [hx i hi]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩ i hi
    simp [Pi.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))]

/-- The set of nonzero coordinate indices `{j : Fin n | z j ≠ 0}` of a point `z : Fin n → ℂ`. -/
def supportIndices (z : Fin n → ℂ) : Set (Fin n) :=
  {j | z j ≠ 0}

@[simp]
theorem mem_supportIndices_iff {z : Fin n → ℂ} {j : Fin n} :
    j ∈ supportIndices z ↔ z j ≠ 0 :=
  Iff.rfl

/-- An exponent `β` is supported in `supportIndices z` iff `z^β ≠ 0`. -/
theorem toRealVec_mem_coordSubspace_supportIndices_iff {z : Fin n → ℂ} {β : Fin n →₀ ℕ} :
    toRealVec β ∈ coordSubspace (supportIndices z) ↔ eval z (monomial β (1 : ℂ)) ≠ 0 := by
  rw [eval_monomial_one, Finset.prod_ne_zero_iff]
  simp only [mem_coordSubspace_iff, mem_supportIndices_iff, toRealVec_apply, Nat.cast_eq_zero,
    Finsupp.mem_support_iff]
  refine ⟨fun h i hi ↦ pow_ne_zero (β i) fun hzi ↦ hi (h i fun hne ↦ hne hzi), fun h i hzi ↦ ?_⟩
  by_contra hβi
  have hz0 : z i = 0 := not_ne_iff.1 hzi
  exact h i hβi (by simp [hz0, hβi])

/-- Existence of a good exponent supported on `supportIndices z` characterizes `z ∈ U_Γ`. -/
theorem exists_goodExponentsCone_coordSubspace_iff_mem_goodLocusCone
    {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ} {z : Fin n → ℂ} :
    (∃ β ∈ goodExponentsCone Γ h0, toRealVec β ∈ coordSubspace (supportIndices z)) ↔
      z ∈ goodLocusCone Γ h0 := by
  simp only [toRealVec_mem_coordSubspace_supportIndices_iff]
  exact mem_goodLocus_iff.symm

/-- The monomial fibre `F(z) = {w ∈ ℂⁿ : ∀ α ∈ M_Γ, w^α = z^α}` of a point `z` under the
cone monoid `M_Γ`. -/
noncomputable def monomialFibre (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (z : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {w | ∀ α ∈ coneMonoid Γ h0, eval w (monomial α (1 : ℂ)) = eval z (monomial α (1 : ℂ))}

@[simp]
theorem mem_monomialFibre_iff {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {z w : Fin n → ℂ} :
    w ∈ monomialFibre Γ h0 z ↔
      ∀ α ∈ coneMonoid Γ h0, eval w (monomial α (1 : ℂ)) = eval z (monomial α (1 : ℂ)) :=
  Iff.rfl

/-- Every point `z` belongs to its own monomial fibre `F(z)`. -/
theorem self_mem_monomialFibre (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (z : Fin n → ℂ) : z ∈ monomialFibre Γ h0 z :=
  fun _ _ ↦ rfl

/-- Polynomials in `𝒫^Γ` are constant on each monomial fibre `F(z)`. -/
theorem eval_eq_of_mem_monomialFibre {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {z w : Fin n → ℂ} (hw : w ∈ monomialFibre Γ h0 z) {p : MvPolynomial (Fin n) ℂ}
    (hp : p ∈ polyCone Γ h0) :
    eval w p = eval z p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαΓ : α ∈ coneMonoid Γ h0 := (mem_polyCone_iff.1 hp) α hα
  have hmon : monomial α (p.coeff α) = C (p.coeff α) * monomial α (1 : ℂ) := by
    simp [C_mul_monomial]
  rw [hmon, map_mul, map_mul, eval_C, eval_C, hw α hαΓ]

/-- For `z ∈ K`, the monomial fibre `F(z)` is contained in the `𝒫^Γ`-rational hull `ℛ_Γ(K)`. -/
theorem monomialFibre_subset_algRationalHull {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {K : Set (Fin n → ℂ)} {z : Fin n → ℂ} (hz : z ∈ K) :
    monomialFibre Γ h0 z ⊆ algRationalHull (polyCone Γ h0) K :=
  fun _ hw _ hb ↦ ⟨z, hz, (eval_eq_of_mem_monomialFibre hw hb).symm⟩

/-- For `z ∈ K`, the monomial fibre `F(z)` is contained in the `𝒫^Γ`-polynomial hull `K̂^Γ`. -/
theorem monomialFibre_subset_algHull {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {K : Set (Fin n → ℂ)} {z : Fin n → ℂ} (hz : z ∈ K) :
    monomialFibre Γ h0 z ⊆ algHull (polyCone Γ h0) K :=
  (monomialFibre_subset_algRationalHull hz).trans (algRationalHull_subset_algHull _ _)

/-! ### Stratum-by-Stratum Characterization of the Good Locus -/

/-- If `z` lies in the good coordinate locus `U_Γ`, then its monomial fibre `F(z)` reduces to
the singleton `{z}`. -/
theorem monomialFibre_eq_singleton_of_mem_goodLocus {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {z : Fin n → ℂ} (hz : z ∈ goodLocusCone Γ h0) :
    monomialFibre Γ h0 z = {z} := by
  ext w
  rw [mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ self_mem_monomialFibre Γ h0 z⟩
  obtain ⟨β, hβ, hβz⟩ := mem_goodLocus_iff.1 hz
  simp only [mem_goodExponents_iff] at hβ
  have hβ_mem : β ∈ coneMonoid Γ h0 := (mem_polyCone_iff.1 hβ.1) β (by simp)
  have hβw_eq : eval w (monomial β (1 : ℂ)) = eval z (monomial β (1 : ℂ)) := hw β hβ_mem
  ext j
  have hβj_mem : β + Finsupp.single j 1 ∈ coneMonoid Γ h0 :=
    (mem_polyCone_iff.1 (hβ.2 j)) (β + Finsupp.single j 1) (by simp)
  have hstep : monomial (β + Finsupp.single j 1) (1 : ℂ) = monomial β (1 : ℂ) * X j := by
    rw [X, monomial_mul_monomial, mul_one]
  have hzwj : eval w (monomial (β + Finsupp.single j 1) (1 : ℂ)) =
      eval z (monomial (β + Finsupp.single j 1) (1 : ℂ)) := hw _ hβj_mem
  rw [hstep, map_mul, map_mul, eval_X, eval_X, hβw_eq] at hzwj
  exact mul_left_cancel₀ hβz hzwj

private lemma not_isBounded_of_not_span_coordSubspace {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {z : Fin n → ℂ}
    (hnotspan :
      Submodule.span ℝ
          (toRealVec ''
            {α ∈ coneMonoid Γ h0 | toRealVec α ∈ coordSubspace (supportIndices z)}) ≠
        Submodule.span ℝ
          (Set.range fun j : supportIndices z ↦ Pi.single (j : Fin n) (1 : ℝ))) :
    ¬ Bornology.IsBounded (monomialFibre Γ h0 z) := by
  classical
  let J := supportIndices z
  let W := Submodule.span ℝ
    (toRealVec '' {α ∈ coneMonoid Γ h0 | toRealVec α ∈ coordSubspace J})
  have hWle : W ≤ coordSubmodule J := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨α, ⟨_, hαJ⟩, rfl⟩
    exact hαJ
  have hnotle : ¬ coordSubmodule J ≤ W := fun hle ↦
    hnotspan (by rw [← coordSubmodule_eq_span_single]; exact le_antisymm hWle hle)
  obtain ⟨v₀, hv₀J, hv₀W⟩ := IsConcreteLE.not_le_iff_exists.1 hnotle
  have hqv₀ : W.mkQ v₀ ≠ 0 := fun h ↦ hv₀W ((Submodule.Quotient.mk_eq_zero W).1 h)
  let b := Module.Free.chooseBasis ℝ ((Fin n → ℝ) ⧸ W)
  have hrepr_ne : b.repr (W.mkQ v₀) ≠ 0 :=
    fun h ↦ hqv₀ (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 hrepr_ne
  rw [Finsupp.coe_zero, Pi.zero_apply] at hi₀
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ((Finsupp.lapply i₀).comp b.repr.toLinearMap).comp W.mkQ
  let v : Fin n → ℝ := fun i ↦ if i ∈ J then φ (Pi.single i 1) else 0
  have hvJ : v ∈ coordSubspace J := fun _ hi ↦ ite_eq_right fun h ↦ absurd h hi
  have hφ_expand : ∀ x : Fin n → ℝ, φ x = ∑ i : Fin n, x i * φ (Pi.single i 1) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_single_one, map_smul, smul_eq_mul]
  have hv_orth : ∀ x ∈ W, ∑ i : Fin n, x i * v i = 0 := by
    intro x hx
    have h1 : ∑ i : Fin n, x i * v i = ∑ i : Fin n, x i * φ (Pi.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ J <;> simp [v, hi, hWle hx i]
    rw [h1, ← hφ_expand]
    have hqx : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).2 hx
    simp [φ, hqx]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h2 : ∑ i : Fin n, v₀ i * φ (Pi.single i 1) = ∑ i : Fin n, v₀ i * v i :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ J <;> simp [v, hi, hv₀J i]
    rw [hv0] at h2
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h2
    exact hi₀ ((hφ_expand v₀).trans h2)
  have hcurve :
      ∀ t : ℝ, (fun j ↦ z j * Complex.exp ((t * v j : ℝ) : ℂ)) ∈ monomialFibre Γ h0 z := by
    intro t α hα
    rw [eval_monomial_one, eval_monomial_one]
    by_cases hαJ : toRealVec α ∈ coordSubspace J
    · have hsum0 : ∑ i ∈ α.support, (α i : ℝ) * v i = 0 := by
        have htot := hv_orth (toRealVec α) (Submodule.subset_span ⟨α, ⟨hα, hαJ⟩, rfl⟩)
        rw [← htot]
        refine Finset.sum_subset (Finset.subset_univ α.support) fun i _ hi ↦ ?_
        simp [Finsupp.notMem_support_iff.1 hi]
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib]
      have hexp1 : ∏ i ∈ α.support, Complex.exp ((t * v i : ℝ) : ℂ) ^ α i = 1 := by
        have hprod : ∏ i ∈ α.support, Complex.exp ((t * v i : ℝ) : ℂ) ^ α i =
            Complex.exp (∑ i ∈ α.support, (α i : ℂ) * ((t * v i : ℝ) : ℂ)) := by
          rw [Complex.exp_sum]
          exact Finset.prod_congr rfl fun i _ ↦ (Complex.exp_nat_mul _ _).symm
        have harg : ∑ i ∈ α.support, (α i : ℂ) * ((t * v i : ℝ) : ℂ) = 0 := by
          have hreal : ∑ i ∈ α.support, (α i : ℝ) * (t * v i) =
              t * ∑ i ∈ α.support, (α i : ℝ) * v i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum0, mul_zero] at hreal
          exact_mod_cast hreal
        rw [hprod, harg, Complex.exp_zero]
      rw [hexp1, mul_one]
    · simp only [mem_coordSubspace_iff, toRealVec_apply, Nat.cast_eq_zero, not_forall] at hαJ
      obtain ⟨i, hiJ, hαi⟩ := hαJ
      have hzi : z i = 0 := not_ne_iff.1 hiJ
      have hi_supp : i ∈ α.support := Finsupp.mem_support_iff.2 hαi
      rw [Finset.prod_eq_zero hi_supp (by simp [hzi, hαi]),
        Finset.prod_eq_zero hi_supp (by simp [hzi, hαi])]
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv_ne
  have hj₀J : j₀ ∈ J := by_contra fun hnotJ ↦ hj₀ (hvJ j₀ hnotJ)
  have hzj₀ : 0 < ‖z j₀‖ := norm_pos_iff.2 hj₀J
  let M : ℝ := (|R| + 1) / ‖z j₀‖ + 1
  have hMpos : 0 < M := by positivity
  let t : ℝ := Real.log M / v j₀
  have hmem := hR (hcurve t)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hcoord : ‖z j₀ * Complex.exp ((t * v j₀ : ℝ) : ℂ)‖ ≤
      ‖fun j ↦ z j * Complex.exp ((t * v j : ℝ) : ℂ)‖ :=
    norm_le_pi_norm (fun j ↦ z j * Complex.exp ((t * v j : ℝ) : ℂ)) j₀
  rw [norm_mul, Complex.norm_exp_ofReal, div_mul_cancel₀ _ hj₀, Real.exp_log hMpos] at hcoord
  have hM_gt : |R| + 1 < ‖z j₀‖ * M := by
    calc |R| + 1 = ‖z j₀‖ * ((|R| + 1) / ‖z j₀‖) := (mul_div_cancel₀ _ hzj₀.ne').symm
      _ < ‖z j₀‖ * M := mul_lt_mul_of_pos_left (lt_add_one _) hzj₀
  linarith [le_abs_self R]

private lemma not_isBounded_of_not_exists_pos_outside {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {z : Fin n → ℂ} {i : Fin n} (hiJ : i ∉ supportIndices z)
    (hnoext :
      ¬ ∃ α ∈ coneMonoid Γ h0,
        toRealVec α ∈ coordSubspace (insert i (supportIndices z)) ∧ 0 < α i) :
    ¬ Bornology.IsBounded (monomialFibre Γ h0 z) := by
  have hzi : z i = 0 := not_ne_iff.1 hiJ
  have hline : ∀ c : ℂ, z + Pi.single i c ∈ monomialFibre Γ h0 z := by
    intro c α hα
    rw [eval_monomial_one, eval_monomial_one]
    by_cases hαi : α i = 0
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Pi.single_eq_of_ne (fun h : j = i ↦ Finsupp.mem_support_iff.1 hj (h ▸ hαi))]
    · have hnot_ins : toRealVec α ∉ coordSubspace (insert i (supportIndices z)) :=
        fun hins ↦ hnoext ⟨α, hα, hins, Nat.pos_of_ne_zero hαi⟩
      simp only [mem_coordSubspace_iff, toRealVec_apply, Nat.cast_eq_zero, not_forall] at hnot_ins
      obtain ⟨k, hk_ins, hαk⟩ := hnot_ins
      have hki : k ≠ i := fun h ↦ hk_ins (Or.inl h)
      have hzk : z k = 0 := not_ne_iff.1 fun hk ↦ hk_ins (Or.inr hk)
      have hk_supp : k ∈ α.support := Finsupp.mem_support_iff.2 hαk
      rw [Finset.prod_eq_zero hk_supp (by simp [hzk, Pi.single_eq_of_ne hki, hαk]),
        Finset.prod_eq_zero hk_supp (by simp [hzk, hαk])]
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let c : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hmem := hR (hline c)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hcoord : ‖(z + Pi.single i c : Fin n → ℂ) i‖ ≤ ‖z + Pi.single i c‖ :=
    norm_le_pi_norm (z + Pi.single i c) i
  simp only [Pi.add_apply, hzi, zero_add, Pi.single_eq_same, c, Complex.norm_real,
    Real.norm_eq_abs] at hcoord
  rw [abs_of_pos (by positivity)] at hcoord
  linarith [le_abs_self R]

private lemma exists_finset_span_of_span_eq {J : Set (Fin n)} {S : Set (Fin n → ℝ)}
    (hspan : Submodule.span ℝ S = coordSubmodule J) :
    ∃ B : Finset (Fin n → ℝ), (B : Set (Fin n → ℝ)) ⊆ S ∧
      Submodule.span ℝ (B : Set (Fin n → ℝ)) = coordSubmodule J := by
  classical
  have hfg : (coordSubmodule J).FG := IsNoetherian.noetherian (coordSubmodule J)
  obtain ⟨S₀, hS₀fin, hS₀span⟩ := Submodule.fg_def.1 hfg
  have hmemS : ∀ x ∈ hS₀fin.toFinset, ∃ T : Finset (Fin n → ℝ),
      (T : Set (Fin n → ℝ)) ⊆ S ∧ x ∈ Submodule.span ℝ (T : Set (Fin n → ℝ)) := by
    intro x hx
    have hx_span : x ∈ Submodule.span ℝ S := by
      rw [hspan, ← hS₀span]; exact Submodule.subset_span (hS₀fin.mem_toFinset.1 hx)
    rw [Finsupp.mem_span_iff_linearCombination] at hx_span
    obtain ⟨c, rfl⟩ := hx_span
    refine ⟨c.support.image Subtype.val, ?_, ?_⟩
    · intro _ hy
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨y, _, rfl⟩
      exact y.2
    · rw [Finsupp.linearCombination_apply]
      exact sum_mem fun y hy ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
  choose T hTS hxT using hmemS
  refine ⟨hS₀fin.toFinset.attach.biUnion fun x ↦ T x.1 x.2, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hx) with ⟨y, _, hxTy⟩
    exact hTS y.1 y.2 (Finset.mem_coe.2 hxTy)
  · apply le_antisymm
    · rw [← hspan]
      refine Submodule.span_mono fun x hx ↦ ?_
      rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hx) with ⟨y, _, hxTy⟩
      exact hTS y.1 y.2 (Finset.mem_coe.2 hxTy)
    · rw [← hS₀span, Submodule.span_le]
      intro x hx
      have hx' : x ∈ hS₀fin.toFinset := hS₀fin.mem_toFinset.2 hx
      exact Submodule.span_mono
        (fun z hz ↦ Finset.mem_coe.2
          (Finset.mem_biUnion.2 ⟨⟨x, hx'⟩, Finset.mem_attach _ _, Finset.mem_coe.1 hz⟩))
        (hxT x hx')

private lemma exists_goodExponentsCone_of_span_and_extension {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) (z : Fin n → ℂ)
    (hspan :
      Submodule.span ℝ
          (toRealVec ''
            {α ∈ coneMonoid Γ hΓ.zero_mem | toRealVec α ∈ coordSubspace (supportIndices z)}) =
        Submodule.span ℝ
          (Set.range fun j : supportIndices z ↦ Pi.single (j : Fin n) (1 : ℝ)))
    (hext : ∀ i ∉ supportIndices z,
      ∃ α ∈ coneMonoid Γ hΓ.zero_mem,
        toRealVec α ∈ coordSubspace (insert i (supportIndices z)) ∧ 0 < α i) :
    ∃ β ∈ goodExponentsCone Γ hΓ.zero_mem, toRealVec β ∈ coordSubspace (supportIndices z) := by
  let J := supportIndices z
  have hspan_J : Submodule.span ℝ
      (toRealVec '' {α ∈ coneMonoid Γ hΓ.zero_mem | toRealVec α ∈ coordSubspace J}) =
      coordSubmodule J := by
    rw [hspan, coordSubmodule_eq_span_single]
  obtain ⟨B, hBS, hBspan⟩ := exists_finset_span_of_span_eq hspan_J
  have hB_ex : ∀ b ∈ B, ∃ α ∈ coneMonoid Γ hΓ.zero_mem,
      toRealVec α ∈ coordSubspace J ∧ toRealVec α = b := by
    intro b hb
    rcases hBS (Finset.mem_coe.2 hb) with ⟨α, ⟨hαΓ, hαJ⟩, rfl⟩
    exact ⟨α, hαΓ, hαJ, rfl⟩
  choose αB hαBΓ hαBJ hαBeq using hB_ex
  let γ₀ : Fin n →₀ ℕ := ∑ b ∈ B.attach, αB b.1 b.2
  let γ : Fin n → ℝ := toRealVec γ₀
  have hγΓ : γ ∈ Γ := sum_mem (S := coneMonoid Γ hΓ.zero_mem) fun b _ ↦ hαBΓ b.1 b.2
  have hγ_sum : γ = ∑ b ∈ B, b := by
    have h1 : γ = ∑ b ∈ B.attach, b.1 := by
      dsimp only [γ, γ₀]
      rw [toRealVec_sum]
      exact Finset.sum_congr rfl fun b _ ↦ hαBeq b.1 b.2
    rw [h1, Finset.sum_attach B (fun b ↦ b)]
  have hγJ : γ ∈ coordSubspace J := by
    rw [hγ_sum]; exact sum_mem (S := coordSubmodule J) fun b hb ↦ hαBeq b hb ▸ hαBJ b hb
  have hkey : ∀ u ∈ coordSubmodule J, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (k : ℝ) • γ + u ∈ Γ := by
    intro u hu
    rw [← hBspan, Finsupp.mem_span_iff_linearCombination] at hu
    obtain ⟨c, rfl⟩ := hu
    let fsup : {x : Fin n → ℝ // x ∈ B} → ℕ := fun b ↦ Nat.ceil |c ⟨b.1, Finset.mem_coe.2 b.2⟩|
    let M : ℕ := 1 + B.attach.sup fsup
    refine ⟨M, fun k hk ↦ ?_⟩
    have hcomb : (k : ℝ) • γ +
        Finsupp.linearCombination ℝ (fun x : (B : Set (Fin n → ℝ)) ↦ (x : Fin n → ℝ)) c =
        ∑ b ∈ B.attach, ((k : ℝ) + c ⟨b.1, Finset.mem_coe.2 b.2⟩) • b.1 := by
      rw [hγ_sum, ← Finset.sum_attach B (fun b ↦ b), Finset.smul_sum,
        Finsupp.linearCombination_apply]
      have hfin : c.sum (fun x r ↦ r • (x : Fin n → ℝ)) =
          ∑ b ∈ B.attach, c ⟨b.1, Finset.mem_coe.2 b.2⟩ • b.1 := by
        rw [Finsupp.sum_fintype c (fun x r ↦ r • (x : Fin n → ℝ)) (fun _ ↦ zero_smul ℝ _)]
        symm
        exact Finset.sum_bij
          (fun (b : {x // x ∈ B}) _ ↦ (⟨b.1, Finset.mem_coe.2 b.2⟩ : (B : Set _)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congr_arg Subtype.val h))
          (fun a _ ↦ ⟨⟨a.1, Finset.mem_coe.1 a.2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ (add_smul _ _ _).symm
    rw [hcomb]
    refine sum_mem_cone Γ hΓ.zero_mem B.attach _ fun b hb ↦ ?_
    have hle1 : |c ⟨b.1, Finset.mem_coe.2 b.2⟩| ≤ (B.attach.sup fsup : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (Finset.le_sup (f := fsup) hb))
    have hlt : |c ⟨b.1, Finset.mem_coe.2 b.2⟩| < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    have hk_ge : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
    have hneg := neg_abs_le (c ⟨b.1, Finset.mem_coe.2 b.2⟩)
    exact Γ.smul_mem (by linarith) (hαBeq b.1 b.2 ▸ hαBΓ b.1 b.2)
  have hstep_all :
      ∀ m : Fin n, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (k : ℝ) • γ + Pi.single m (1 : ℝ) ∈ Γ := by
    intro m
    by_cases hmJ : m ∈ J
    · exact hkey _ fun i hi ↦ by simp [Pi.single_eq_of_ne (fun h : i = m ↦ hi (h ▸ hmJ))]
    · obtain ⟨α, hαΓ, hαins, hαm⟩ := hext m hmJ
      have hαm_pos : (0 : ℝ) < (α m : ℝ) := Nat.cast_pos.2 hαm
      let w : Fin n → ℝ := ((α m : ℝ)⁻¹) • toRealVec α - Pi.single m (1 : ℝ)
      have hwJ : -w ∈ coordSubmodule J := by
        intro i hi
        by_cases him : i = m
        · subst him; simp [w, inv_mul_cancel₀ hαm_pos.ne']
        · have hαi : α i = 0 := Nat.cast_eq_zero.1 (hαins i fun h ↦ h.elim him hi)
          simp [w, hαi, Pi.single_eq_of_ne him]
      obtain ⟨N, hN⟩ := hkey (-w) hwJ
      refine ⟨N, fun k hk ↦ ?_⟩
      have heq : (k : ℝ) • γ + Pi.single m (1 : ℝ) =
          ((k : ℝ) • γ + (-w)) + ((α m : ℝ)⁻¹) • toRealVec α := by dsimp only [w]; abel
      rw [heq]
      exact Γ.add_mem (hN k hk) (Γ.smul_mem (inv_pos.2 hαm_pos) hαΓ)
  choose N hN using hstep_all
  let K₀ : ℕ := Finset.univ.sup N
  refine ⟨K₀ • γ₀, ?_, ?_⟩
  · rw [mem_goodExponentsCone_iff]
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [toRealVec_nsmul]
      rcases Nat.eq_zero_or_pos K₀ with hK0 | hKpos
      · simp [hK0, hΓ.zero_mem]
      · exact Γ.smul_mem (Nat.cast_pos.2 hKpos) hγΓ
    · rw [toRealVec_add, toRealVec_nsmul, toRealVec_single_one]
      exact hN m K₀ (Finset.le_sup (Finset.mem_univ m))
  · rw [toRealVec_nsmul]
    exact (coordSubmodule J).smul_mem (K₀ : ℝ) hγJ

/-- **Lemma 2.1**: For an exponent cone `Γ ⊆ ℝ₊ⁿ` and `z ∈ ℂⁿ` with
support `J = {j : z_j ≠ 0}`, the following are equivalent:
1. There exists `β ∈ G_Γ ∩ ℝ^J` (equivalently `z ∈ U_Γ`);
2. `M_J` spans `ℝ^J`, and for every `i ∉ J` there is `α ∈ M_Γ ∩ ℝ^{J ∪ {i}}` with `α_i > 0`;
3. The monomial fibre `F(z)` is bounded. -/
theorem goodLocus_strata_tfae {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    (z : Fin n → ℂ) :
    List.TFAE
      [ ∃ β ∈ goodExponentsCone Γ hΓ.zero_mem,
          toRealVec β ∈ coordSubspace (supportIndices z)
      , Submodule.span ℝ
            (toRealVec ''
              {α ∈ coneMonoid Γ hΓ.zero_mem | toRealVec α ∈ coordSubspace (supportIndices z)}) =
          Submodule.span ℝ
            (Set.range fun j : supportIndices z ↦ Pi.single (j : Fin n) (1 : ℝ)) ∧
          ∀ i ∉ supportIndices z,
            ∃ α ∈ coneMonoid Γ hΓ.zero_mem,
              toRealVec α ∈ coordSubspace (insert i (supportIndices z)) ∧ 0 < α i
      , Bornology.IsBounded (monomialFibre Γ hΓ.zero_mem z) ] := by
  tfae_have 1 → 3 := by
    intro h1
    rw [monomialFibre_eq_singleton_of_mem_goodLocus
      (exists_goodExponentsCone_coordSubspace_iff_mem_goodLocusCone.1 h1)]
    exact Bornology.isBounded_singleton
  tfae_have 3 → 2 := by
    intro hbdd
    refine ⟨by by_contra h; exact not_isBounded_of_not_span_coordSubspace h hbdd,
      fun i hiJ ↦ by by_contra h; exact not_isBounded_of_not_exists_pos_outside hiJ h hbdd⟩
  tfae_have 2 → 1 := fun ⟨hspan, hext⟩ ↦
    exists_goodExponentsCone_of_span_and_extension hΓ z hspan hext
  tfae_finish

/-- `z ∈ U_Γ` iff the monomial fibre `F(z)` is bounded. -/
theorem mem_goodLocusCone_iff_isBounded_monomialFibre {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {z : Fin n → ℂ} :
    z ∈ goodLocusCone Γ hΓ.zero_mem ↔ Bornology.IsBounded (monomialFibre Γ hΓ.zero_mem z) := by
  rw [← exists_goodExponentsCone_coordSubspace_iff_mem_goodLocusCone]
  exact (goodLocus_strata_tfae hΓ z).out 1 3

/-- `z ∈ U_Γ` iff `M_J` spans `ℝ^J` and extends positively into every outside coordinate. -/
theorem mem_goodLocusCone_iff_span_and_extension {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {z : Fin n → ℂ} :
    z ∈ goodLocusCone Γ hΓ.zero_mem ↔
      Submodule.span ℝ
          (toRealVec ''
            {α ∈ coneMonoid Γ hΓ.zero_mem | toRealVec α ∈ coordSubspace (supportIndices z)}) =
        Submodule.span ℝ
          (Set.range fun j : supportIndices z ↦ Pi.single (j : Fin n) (1 : ℝ)) ∧
        ∀ i ∉ supportIndices z,
          ∃ α ∈ coneMonoid Γ hΓ.zero_mem,
            toRealVec α ∈ coordSubspace (insert i (supportIndices z)) ∧ 0 < α i := by
  rw [← exists_goodExponentsCone_coordSubspace_iff_mem_goodLocusCone]
  exact (goodLocus_strata_tfae hΓ z).out 1 2

/-! ### Consequences for Compact Hulls and Non-Degenerate Cones -/

/-- **Corollary 2.2 (`\label{cor:goodcover}`, `ℬ`-convex case)**: Every compact `Γ`-convex set
`K ⊆ ℂⁿ` lies in the good coordinate locus `U_Γ`. -/
theorem subset_goodLocus_of_isAlgConvex {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    K ⊆ goodLocusCone Γ hΓ.zero_mem := by
  intro z hz
  rw [mem_goodLocusCone_iff_isBounded_monomialFibre hΓ]
  exact hK.isBounded.subset ((monomialFibre_subset_algHull hz).trans hconv.le)

/-- **Corollary 2.2 (`\label{cor:goodcover}`, rationally convex case)**: Every compact
`Γ`-rationally convex set `K ⊆ ℂⁿ` lies in the good coordinate locus `U_Γ`. -/
theorem subset_goodLocus_of_isRationallyConvex {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K) :
    K ⊆ goodLocusCone Γ hΓ.zero_mem := by
  intro z hz
  rw [mem_goodLocusCone_iff_isBounded_monomialFibre hΓ]
  exact hK.isBounded.subset ((monomialFibre_subset_algRationalHull hz).trans hrat.le)

/-- **Corollary 2.2 (`\label{cor:goodcover}`, finite good-chart cover)**: Any compact subset
`K ⊆ U_ℬ` is covered by finitely many good monomial charts `{z : z^β ≠ 0}` with `β ∈ G(ℬ)`. -/
theorem exists_finset_goodExponents_cover {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsub : K ⊆ goodLocus B) :
    ∃ F : Finset (Fin n →₀ ℕ),
      (∀ β ∈ F, β ∈ goodExponents B) ∧
      K ⊆ ⋃ β ∈ F, {z | eval z (monomial β (1 : ℂ)) ≠ 0} := by
  have hcov : K ⊆ ⋃ β : goodExponents B, {z : Fin n → ℂ | eval z (monomial β.1 (1 : ℂ)) ≠ 0} := by
    intro z hz
    obtain ⟨β, hβ, hβz⟩ := mem_goodLocus_iff.1 (hsub hz)
    exact mem_iUnion.2 ⟨⟨β, hβ⟩, hβz⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun β : goodExponents B ↦ {z : Fin n → ℂ | eval z (monomial β.1 (1 : ℂ)) ≠ 0})
    (fun _ ↦ isOpen_ne_fun (continuous_eval _) continuous_const) hcov
  classical
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · rintro _ hβ; rcases Finset.mem_image.1 hβ with ⟨⟨_, hβ'⟩, _, rfl⟩; exact hβ'
  · intro z hz
    rcases mem_iUnion₂.1 (ht hz) with ⟨β, hβt, hβz⟩
    exact mem_iUnion₂.2 ⟨β.1, Finset.mem_image_of_mem _ hβt, hβz⟩

/-- If `G_Γ` is nonempty, then `Γ` has nonempty interior in `ℝⁿ`. -/
theorem nonempty_interior_of_nonempty_goodExponentsCone {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} (hne : (goodExponentsCone Γ h0).Nonempty) :
    (interior (Γ : Set (Fin n → ℝ))).Nonempty := by
  obtain ⟨β, hβ⟩ := hne
  rw [mem_goodExponentsCone_iff] at hβ
  let x₀ : Fin n → ℝ := toRealVec β
  let U : Set (Fin n → ℝ) := {c | (∀ j : Fin n, 0 < c j) ∧ ∑ j : Fin n, c j < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {c : Fin n → ℝ | ∀ j : Fin n, 0 < c j} := by
      rw [show {c : Fin n → ℝ | ∀ j : Fin n, 0 < c j} = ⋂ j : Fin n, {c | 0 < c j} by ext; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
    have hsum_cont : Continuous (fun c : Fin n → ℝ ↦ ∑ j : Fin n, c j) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => exact continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    exact h1.inter (isOpen_lt hsum_cont continuous_const)
  have hU_ne : U.Nonempty := by
    refine ⟨fun _ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ by positivity, ?_⟩
    rw [Finset.sum_const (s := (Finset.univ : Finset (Fin n))) (b := 1 / ((n : ℝ) + 1)),
      Finset.card_fin, nsmul_eq_mul, one_div, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hshift_sub : (fun c ↦ x₀ + c) '' U ⊆ (Γ : Set (Fin n → ℝ)) := by
    rintro _ ⟨c, ⟨hc_pos, hc_sum⟩, rfl⟩
    dsimp only
    have hcomb : x₀ + c =
        (1 - ∑ j : Fin n, c j) • x₀ +
          ∑ j : Fin n, c j • toRealVec (β + Finsupp.single j 1) := by
      simp_rw [toRealVec_add, toRealVec_single_one, smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul, smul_single_one]
      have hsingle : ∑ j : Fin n, Pi.single j (c j) = c := Finset.univ_sum_single c
      rw [hsingle, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    rw [hcomb]
    exact Γ.add_mem (Γ.smul_mem (sub_pos.2 hc_sum) hβ.1)
      (sum_mem_cone Γ h0 Finset.univ _ fun j _ ↦ Γ.smul_mem (hc_pos j) (hβ.2 j))
  obtain ⟨y, hy⟩ := hU_ne.image (fun c ↦ x₀ + c)
  exact ⟨y, mem_interior.2
    ⟨(fun c ↦ x₀ + c) '' U, hshift_sub, (Homeomorph.addLeft x₀).isOpenMap U hU_open, hy⟩⟩

private lemma nonempty_interior_of_subset_goodLocus {Γ : ConvexCone ℝ (Fin n → ℝ)}
    {h0 : (0 : Fin n → ℝ) ∈ Γ} {K : Set (Fin n → ℂ)} (hne : K.Nonempty)
    (hsub : K ⊆ goodLocusCone Γ h0) :
    (interior (Γ : Set (Fin n → ℝ))).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨β, hβ, _⟩ := mem_goodLocus_iff.1 (hsub hz)
  exact nonempty_interior_of_nonempty_goodExponentsCone ⟨β, hβ⟩

private lemma notMem_zero_of_subset_goodLocus_of_ne_positiveOrthant
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ) {K : Set (Fin n → ℂ)}
    (hsub : K ⊆ goodLocusCone Γ hΓ.zero_mem)
    (hne : (Γ : Set (Fin n → ℝ)) ≠ positiveOrthant n) :
    (0 : Fin n → ℂ) ∉ K := by
  intro h0K
  have h0U := hsub h0K
  have hsupp0 : supportIndices (0 : Fin n → ℂ) = ∅ := by ext i; simp
  have hext := ((mem_goodLocusCone_iff_span_and_extension hΓ).1 h0U).2
  rw [hsupp0] at hext
  have hsingle : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ Γ := by
    intro i
    obtain ⟨α, hαΓ, hαins, hαi⟩ := hext i (notMem_empty i)
    have hα_eq : toRealVec α = (α i : ℝ) • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · have hαj : α j = 0 := Nat.cast_eq_zero.1 (hαins j (by simp [hji]))
        simp [hαj, Pi.single_eq_of_ne hji]
    have hpos : (0 : ℝ) < (α i : ℝ) := Nat.cast_pos.2 hαi
    have hsmul := Γ.smul_mem (inv_pos.2 hpos) hαΓ
    rwa [hα_eq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hsmul
  apply hne
  apply le_antisymm hΓ.subset_positiveOrthant
  intro x hx
  rw [← Finset.univ_sum_single x]
  refine sum_mem_cone Γ hΓ.zero_mem Finset.univ _ fun i _ ↦ ?_
  rw [← smul_single_one]
  rcases (hx i).eq_or_lt with hxi0 | hxipos
  · rw [← hxi0, zero_smul]; exact hΓ.zero_mem
  · exact Γ.smul_mem hxipos (hsingle i)

/-- **Corollary 2.2 (`\label{cor:goodcover}`, nonempty interior)**: If there exists a nonempty
compact `Γ`-convex set `K ⊆ ℂⁿ`, then `Γ` has nonempty interior. -/
theorem nonempty_interior_of_isAlgConvex {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K) :
    (interior (Γ : Set (Fin n → ℝ))).Nonempty :=
  nonempty_interior_of_subset_goodLocus hne (subset_goodLocus_of_isAlgConvex hΓ hK hconv)

/-- **Corollary 2.2 (`\label{cor:goodcover}`, nonempty interior, rational-hull case)**: If there
exists a nonempty compact set `K ⊆ ℂⁿ` with `ℛ_Γ(K) = K`, then `Γ` has nonempty interior. -/
theorem nonempty_interior_of_algRationalHull_eq {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K) :
    (interior (Γ : Set (Fin n → ℝ))).Nonempty :=
  nonempty_interior_of_subset_goodLocus hne (subset_goodLocus_of_isRationallyConvex hΓ hK hrat)

/-- **Corollary 2.2 (`\label{cor:goodcover}`, origin exclusion)**: If `K ⊆ ℂⁿ` is compact and
`Γ`-convex and `Γ ≠ ℝ₊ⁿ`, then `0 ∉ K`. -/
theorem notMem_zero_of_isAlgConvex_of_ne_positiveOrthant {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hconv : IsAlgConvex (polyCone Γ hΓ.zero_mem) K)
    (hne : (Γ : Set (Fin n → ℝ)) ≠ positiveOrthant n) :
    (0 : Fin n → ℂ) ∉ K :=
  notMem_zero_of_subset_goodLocus_of_ne_positiveOrthant hΓ
    (subset_goodLocus_of_isAlgConvex hΓ hK hconv) hne

/-- **Corollary 2.2 (`\label{cor:goodcover}`, origin exclusion, rational-hull case)**: If
`K ⊆ ℂⁿ` is compact with `ℛ_Γ(K) = K` and `Γ ≠ ℝ₊ⁿ`, then `0 ∉ K`. -/
theorem notMem_zero_of_algRationalHull_eq_of_ne_positiveOrthant {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K)
    (hne : (Γ : Set (Fin n → ℝ)) ≠ positiveOrthant n) :
    (0 : Fin n → ℂ) ∉ K :=
  notMem_zero_of_subset_goodLocus_of_ne_positiveOrthant hΓ
    (subset_goodLocus_of_isRationallyConvex hΓ hK hrat) hne

/-! ### Example 2.3: The Two-Dimensional Triangle Cone -/

section TriangleExample

/-- The triangle `S = conv{0, e₁, e₁ + e₂} ⊆ ℝ₊²`. -/
noncomputable def triangleSet : Set (Fin 2 → ℝ) :=
  convexHull ℝ {0, Pi.single 0 1, Pi.single 0 1 + Pi.single 1 1}

/-- The origin belongs to `triangleSet`. -/
theorem zero_mem_triangleSet : (0 : Fin 2 → ℝ) ∈ triangleSet :=
  subset_convexHull ℝ _ (by simp)

/-- `triangleSet` is convex over `ℝ`. -/
theorem convex_triangleSet : Convex ℝ triangleSet :=
  convex_convexHull ℝ _

/-- `triangleSet` lies in the positive orthant `ℝ₊²`. -/
theorem triangleSet_subset_positiveOrthant : triangleSet ⊆ positiveOrthant 2 := by
  refine convexHull_min ?_ fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  rintro x (rfl | rfl | rfl) i <;> fin_cases i <;> simp

/-- `coneOfSet triangleSet` is an exponent cone in `ℝ₊²`. -/
theorem isExponentCone_coneOfSet_triangleSet : IsExponentCone (coneOfSet triangleSet) :=
  isExponentCone_coneOfSet zero_mem_triangleSet triangleSet_subset_positiveOrthant

/-- Zero belongs to `coneOfSet triangleSet`. -/
theorem zero_mem_coneOfSet_triangleSet : (0 : Fin 2 → ℝ) ∈ coneOfSet triangleSet :=
  isExponentCone_coneOfSet_triangleSet.zero_mem

/-- The cone generated by `S = conv{0, e₁, e₁ + e₂}` is `Γ_S = {x ∈ ℝ² : 0 ≤ x₂ ≤ x₁}`. -/
theorem coneOfSet_triangleSet_eq :
    (coneOfSet triangleSet : Set (Fin 2 → ℝ)) = {x : Fin 2 → ℝ | 0 ≤ x 1 ∧ x 1 ≤ x 0} := by
  ext x
  rw [SetLike.mem_coe, mem_coneOfSet_of_convex convex_triangleSet zero_mem_triangleSet]
  constructor
  · rintro ⟨t, s, ht, hs, rfl⟩
    have hconv : Convex ℝ {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ y 0} := by
      intro u hu v hv a b ha hb _
      exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
        add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)⟩
    have hs_cone : s ∈ {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ y 0} := by
      refine convexHull_min ?_ hconv hs
      rintro y (rfl | rfl | rfl) <;> simp
    exact ⟨mul_nonneg ht hs_cone.1, mul_le_mul_of_nonneg_left hs_cone.2 ht⟩
  · rintro ⟨hx1, hx10⟩
    rcases (hx1.trans hx10).eq_or_lt with hx0 | hx0_pos
    · have hx1_zero : x 1 = 0 := le_antisymm (hx10.trans hx0.symm.le) hx1
      have hx_eq : x = 0 := by ext i; fin_cases i <;> simp [← hx0, hx1_zero]
      exact ⟨0, 0, le_rfl, zero_mem_triangleSet, by simp [hx_eq]⟩
    · let r : ℝ := x 1 / x 0
      let s : Fin 2 → ℝ := (1 - r) • Pi.single 0 1 + r • (Pi.single 0 1 + Pi.single 1 1)
      have hs : s ∈ triangleSet :=
        convex_triangleSet (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (sub_nonneg.2 ((div_le_one hx0_pos).2 hx10)) (div_nonneg hx1 hx0_pos.le)
          (sub_add_cancel 1 r)
      refine ⟨x 0, s, hx0_pos.le, hs, ?_⟩
      ext i; fin_cases i <;> simp [s, r, mul_div_cancel₀ _ hx0_pos.ne']

/-- The polynomial algebra `𝒫^{Γ_S}` equals `ℂ[z₁, z₁ z₂]`. -/
theorem polyCone_coneOfSet_triangleSet_eq :
    polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet =
      Algebra.adjoin ℂ {X (0 : Fin 2), X (0 : Fin 2) * X (1 : Fin 2)} := by
  apply le_antisymm
  · intro p hp
    rw [mem_polyCone_iff] at hp
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun α hα ↦ ?_
    have hα_cone : (0 : ℝ) ≤ α 1 ∧ (α 1 : ℝ) ≤ (α 0 : ℝ) := by
      have h := (Set.ext_iff.1 coneOfSet_triangleSet_eq (toRealVec α)).1 (hp α hα)
      simpa using h
    have hle : α 1 ≤ α 0 := Nat.cast_le.1 hα_cone.2
    have hα_decomp : α =
        (α 0 - α 1) • Finsupp.single 0 1 + (α 1) • (Finsupp.single 0 1 + Finsupp.single 1 1) := by
      ext i; fin_cases i <;> simp [Nat.sub_add_cancel hle]
    have hmon_eq : C (p.coeff α) *
        (X (0 : Fin 2) ^ (α 0 - α 1) * (X (0 : Fin 2) * X (1 : Fin 2)) ^ (α 1)) =
        monomial α (p.coeff α) := by
      rw [X, X, monomial_mul_monomial, monomial_pow, monomial_pow, monomial_mul_monomial,
        ← hα_decomp]
      simp [C_mul_monomial]
    rw [← hmon_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _))
  · rw [Algebra.adjoin_le_iff]
    rintro p (rfl | rfl)
    · rw [X]
      refine monomial_mem_polyCone ?_ 1
      rw [← SetLike.mem_coe, coneOfSet_triangleSet_eq]; simp
    · rw [X, X, monomial_mul_monomial, mul_one]
      refine monomial_mem_polyCone ?_ 1
      rw [← SetLike.mem_coe, coneOfSet_triangleSet_eq]; simp

/-- For the triangle cone `Γ_S`, an exponent `β = (a, b)` is good iff `b < a`. -/
theorem mem_goodExponentsCone_triangleSet_iff {β : Fin 2 →₀ ℕ} :
    β ∈ goodExponentsCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet ↔ β 1 < β 0 := by
  rw [mem_goodExponentsCone_iff]
  simp only [← SetLike.mem_coe, coneOfSet_triangleSet_eq, mem_ofPred_eq, toRealVec_add,
    toRealVec_apply, Pi.add_apply, Finsupp.single_apply]
  constructor
  · rintro ⟨_, h⟩
    have h1 : (β 1 : ℝ) + 1 ≤ (β 0 : ℝ) := by simpa using (h 1).2
    exact Nat.lt_of_add_one_le (by exact_mod_cast h1)
  · intro hlt
    have hle : (β 1 : ℝ) ≤ (β 0 : ℝ) := Nat.cast_le.2 hlt.le
    have hlt1 : (β 1 : ℝ) + 1 ≤ (β 0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    refine ⟨⟨Nat.cast_nonneg _, hle⟩, fun j ↦ ?_⟩
    fin_cases j
    · simp; linarith
    · simp only [Fin.isValue, Fin.mk_one, ↓reduceIte, Nat.cast_one, one_ne_zero,
        CharP.cast_eq_zero, add_zero]
      exact ⟨by positivity, hlt1⟩

/-- The good coordinate locus of the triangle cone is `U_{Γ_S} = {z ∈ ℂ² : z₁ ≠ 0}`. -/
theorem goodLocusCone_triangleSet_eq :
    goodLocusCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet =
      {z : Fin 2 → ℂ | z 0 ≠ 0} := by
  ext z
  have hmem : z ∈ goodLocusCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet ↔
      ∃ β ∈ goodExponentsCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet,
        eval z (monomial β (1 : ℂ)) ≠ 0 := mem_goodLocus_iff
  rw [hmem]
  constructor
  · rintro ⟨β, hβ, hβz⟩
    change β ∈ goodExponentsCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet at hβ
    rw [mem_goodExponentsCone_triangleSet_iff] at hβ
    have h0supp : (0 : Fin 2) ∈ β.support :=
      Finsupp.mem_support_iff.2 (Nat.zero_lt_of_lt hβ).ne'
    rw [eval_monomial_one, Finset.prod_ne_zero_iff] at hβz
    exact fun h0 ↦ hβz 0 h0supp (by rw [h0, zero_pow (Nat.zero_lt_of_lt hβ).ne'])
  · intro hz0
    change z 0 ≠ 0 at hz0
    refine ⟨Finsupp.single 0 1, mem_goodExponentsCone_triangleSet_iff.2 ?_, ?_⟩
    · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Nat.zero_lt_one]
    · rw [eval_monomial_one, Finset.prod_eq_single 0]
      · simpa using hz0
      · intro i hi hne
        exfalso
        exact Finsupp.mem_support_iff.1 hi (Finsupp.single_eq_of_ne hne)
      · intro hnot
        exfalso
        exact hnot (Finsupp.mem_support_iff.2
          (by simp only [Finsupp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true]))

/-- The compact `S`-convex set `K_{r,s} = {z ∈ ℂ² : |z₁ - 2| ≤ r, |z₁ z₂| ≤ s}` from
Example 2.3. -/
def triangleBidiscSet (r s : ℝ) : Set (Fin 2 → ℂ) :=
  {z | ‖z 0 - 2‖ ≤ r ∧ ‖z 0 * z 1‖ ≤ s}

/-- For `r < 2`, `K_{r,s}` is compact in `ℂ²`. -/
theorem isCompact_triangleBidiscSet {r s : ℝ} (hr2 : r < 2) :
    IsCompact (triangleBidiscSet r s) := by
  have hclosed : IsClosed (triangleBidiscSet r s) :=
    (isClosed_le ((continuous_apply 0).sub continuous_const).norm continuous_const).inter
      (isClosed_le ((continuous_apply 0).mul (continuous_apply 1)).norm continuous_const)
  have hpos : 0 < 2 - r := sub_pos.2 hr2
  have hbdd : Bornology.IsBounded (triangleBidiscSet r s) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ))
      (r := max (2 + r) (|s| / (2 - r)))).subset ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    have hz0_upper : ‖z 0‖ ≤ 2 + r := by
      have htri : ‖z 0‖ ≤ ‖z 0 - 2‖ + ‖(2 : ℂ)‖ := by simpa using norm_add_le (z 0 - 2) (2 : ℂ)
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith [hz.1]
    have hz0_lower : 2 - r ≤ ‖z 0‖ := by
      have htri : ‖(2 : ℂ)‖ ≤ ‖z 0 - 2‖ + ‖z 0‖ := by
        have h : (2 : ℂ) = -(z 0 - 2) + z 0 := by ring
        calc ‖(2 : ℂ)‖ = ‖-(z 0 - 2) + z 0‖ := by rw [← h]
          _ ≤ ‖-(z 0 - 2)‖ + ‖z 0‖ := norm_add_le _ _
          _ = ‖z 0 - 2‖ + ‖z 0‖ := by rw [norm_neg]
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith [hz.1]
    have hz1_upper : ‖z 1‖ ≤ |s| / (2 - r) := by
      have hprod : ‖z 0‖ * ‖z 1‖ ≤ |s| := by
        rw [← norm_mul]; exact hz.2.trans (le_abs_self s)
      exact ((le_div_iff₀' (lt_of_lt_of_le hpos hz0_lower)).2 hprod).trans
        (div_le_div_of_nonneg_left (abs_nonneg s) hpos hz0_lower)
    intro i; fin_cases i
    · exact hz0_upper.trans (le_max_left _ _)
    · exact hz1_upper.trans (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- For `0 < r < 2` and `0 < s`, `K_{r,s}` is `S`-convex (`𝒫^{Γ_S}`-convex). -/
theorem isAlgConvex_triangleBidiscSet {r s : ℝ} :
    IsAlgConvex (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet)
      (triangleBidiscSet r s) := by
  apply le_antisymm _ (subset_algHull _ _)
  intro z hz
  have hX0 : X (0 : Fin 2) - C (2 : ℂ) ∈
      polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
    refine Subalgebra.sub_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
    rw [polyCone_coneOfSet_triangleSet_eq]; exact Algebra.subset_adjoin (by simp)
  have hX01 : X (0 : Fin 2) * X (1 : Fin 2) ∈
      polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
    rw [polyCone_coneOfSet_triangleSet_eq]; exact Algebra.subset_adjoin (by simp)
  exact ⟨by simpa using hz (X 0 - C 2) hX0 r fun w hw ↦ by simpa using hw.1,
    by simpa using hz (X 0 * X 1) hX01 s fun w hw ↦ by simpa using hw.2⟩

/-- For `0 < r` and `0 < s`, `K_{r,s}` meets the hyperplane `{z₂ = 0}` at `(2, 0)`. -/
theorem triangleBidiscSet_inter_secondCoordZero_nonempty {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (triangleBidiscSet r s ∩ {z : Fin 2 → ℂ | z 1 = 0}).Nonempty :=
  ⟨![(2 : ℂ), 0], ⟨by simp [hr.le], by simp [hs.le]⟩, by simp⟩

private lemma differentiable_eval_fin2 (P : MvPolynomial (Fin 2) ℂ) :
    Differentiable ℂ (fun z : Fin 2 → ℂ ↦ eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const c
  | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
  | mul_X p i ih =>
    simp only [map_mul, eval_X]; exact ih.mul (differentiable_pi.1 differentiable_id i)

private lemma exists_poly_eval_eq_aeval_pair {b : MvPolynomial (Fin 2) ℂ}
    (hb : b ∈ polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) :
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ w : Fin 2 → ℂ, eval w b = eval ![w 0, w 0 * w 1] P := by
  rw [polyCone_coneOfSet_triangleSet_eq] at hb
  induction hb using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with rfl | rfl
    · exact ⟨X 0, fun w ↦ by simp⟩
    · exact ⟨X 1, fun w ↦ by simp⟩
  | algebraMap r => exact ⟨C r, fun w ↦ by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Px, hPx⟩ := ihx; obtain ⟨Py, hPy⟩ := ihy
    exact ⟨Px + Py, fun w ↦ by simp [hPx w, hPy w]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨Px, hPx⟩ := ihx; obtain ⟨Py, hPy⟩ := ihy
    exact ⟨Px * Py, fun w ↦ by simp [hPx w, hPy w]⟩

/-- For the triangle cone `Γ_S`, the `𝒫^{Γ_S}`-hull of the unit torus `𝕋²` equals
`{z ∈ ℂ² : |z₁| ≤ 1, |z₁ z₂| ≤ 1}`. -/
theorem algHull_triangleSet_unitTorus_eq :
    algHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet)
        {z : Fin 2 → ℂ | ‖z 0‖ = 1 ∧ ‖z 1‖ = 1} =
      {z : Fin 2 → ℂ | ‖z 0‖ ≤ 1 ∧ ‖z 0 * z 1‖ ≤ 1} := by
  ext z
  rw [mem_algHull_iff, mem_ofPred_eq]
  constructor
  · intro hz
    have hX0 : X (0 : Fin 2) ∈
        polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
      rw [polyCone_coneOfSet_triangleSet_eq]; exact Algebra.subset_adjoin (by simp)
    have hX01 : X (0 : Fin 2) * X (1 : Fin 2) ∈
        polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
      rw [polyCone_coneOfSet_triangleSet_eq]; exact Algebra.subset_adjoin (by simp)
    exact ⟨by simpa using hz (X 0) hX0 1 fun w hw ↦ by simpa using hw.1.le,
      by simpa using hz (X 0 * X 1) hX01 1 fun w hw ↦ by simp [hw.1, hw.2]⟩
  · rintro ⟨hz0, hz01⟩ b hb c hc
    obtain ⟨P, hP⟩ := exists_poly_eval_eq_aeval_pair hb
    have htorus : ∀ u₀ u₁ : ℂ, ‖u₀‖ = 1 → ‖u₁‖ = 1 → ‖eval ![u₀, u₁] P‖ ≤ c := by
      intro u₀ u₁ hu₀ hu₁
      let w : Fin 2 → ℂ := ![u₀, u₁ / u₀]
      have hw0 : ‖w 0‖ = 1 := by simpa [w] using hu₀
      have hw1 : ‖w 1‖ = 1 := by simp [w, hu₀, hu₁]
      have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have hwu : ![w 0, w 0 * w 1] = ![u₀, u₁] := by
        ext i; fin_cases i
        · rfl
        · change u₀ * (u₁ / u₀) = u₁; exact mul_div_cancel₀ _ hu₀_ne
      rw [← hwu, ← hP w]
      exact hc w ⟨hw0, hw1⟩
    have hstep1 : ∀ u₁ : ℂ, ‖u₁‖ = 1 → ‖eval ![z 0, u₁] P‖ ≤ c := by
      intro u₁ hu₁
      have hdiff : Differentiable ℂ (fun t : ℂ ↦ eval ![t, u₁] P) :=
        (differentiable_eval_fin2 P).comp (differentiable_pi.2 fun i ↦ by
          fin_cases i <;> [exact differentiable_id; exact differentiable_const u₁])
      have hfront : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖eval ![ζ, u₁] P‖ ≤ c := by
        intro ζ hζ
        rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ
        exact htorus ζ u₁ hζ hu₁
      have hz0_cl : z 0 ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
        exact hz0
      exact Complex.norm_le_of_forall_mem_frontier_norm_le
        (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hdiff.diffContOnCl hfront hz0_cl
    have hdiff2 : Differentiable ℂ (fun t : ℂ ↦ eval ![z 0, t] P) :=
      (differentiable_eval_fin2 P).comp (differentiable_pi.2 fun i ↦ by
        fin_cases i <;> [exact differentiable_const (z 0); exact differentiable_id])
    have hfront2 : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖eval ![z 0, ζ] P‖ ≤ c := by
      intro ζ hζ
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ
      exact hstep1 ζ hζ
    have hz01_cl : z 0 * z 1 ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact hz01
    rw [hP z]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hdiff2.diffContOnCl hfront2 hz01_cl

/-- For the triangle cone `Γ_S`, the `𝒫^{Γ_S}`-hull of the unit torus `𝕋²` contains the entire
coordinate line `{z₁ = 0}`. -/
theorem line_subset_algHull_unitTorus :
    {z : Fin 2 → ℂ | z 0 = 0} ⊆
      algHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet)
        {z : Fin 2 → ℂ | ‖z 0‖ = 1 ∧ ‖z 1‖ = 1} := by
  rw [algHull_triangleSet_unitTorus_eq]
  rintro z (hz0 : z 0 = 0)
  exact ⟨by simp [hz0], by simp [hz0]⟩

/-- The `𝒫^{Γ_S}`-hull of the compact unit torus `𝕋²` is unbounded. -/
theorem not_isBounded_algHull_unitTorus :
    ¬ Bornology.IsBounded
        (algHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet)
          {z : Fin 2 → ℂ | ‖z 0‖ = 1 ∧ ‖z 1‖ = 1}) := by
  intro hbdd
  obtain ⟨R, hR⟩ := (hbdd.subset line_subset_algHull_unitTorus).subset_closedBall 0
  let z : Fin 2 → ℂ := ![0, ((|R| + 1 : ℝ) : ℂ)]
  have hmem := hR (rfl : z 0 = 0)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hcoord : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
  simp only [z, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.norm_real,
    Real.norm_eq_abs] at hcoord
  rw [abs_of_pos (by positivity)] at hcoord
  linarith [le_abs_self R]

/-- For any point `z₀ = (0, z₂)` on `{z₁ = 0}`, the `𝒫^{Γ_S}`-hull of `{z₀}` equals the entire
coordinate line `{z₁ = 0}`. -/
theorem algHull_triangleSet_singleton_zero_fst_eq {z₀ : Fin 2 → ℂ} (hz₀ : z₀ 0 = 0) :
    algHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) {z₀} =
      {z : Fin 2 → ℂ | z 0 = 0} := by
  ext z
  rw [mem_algHull_iff, mem_ofPred_eq]
  constructor
  · intro hz
    have hX0 : X (0 : Fin 2) ∈
        polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
      rw [polyCone_coneOfSet_triangleSet_eq]; exact Algebra.subset_adjoin (by simp)
    simpa using hz (X 0) hX0 0 fun w (hw : w = z₀) ↦ by simp [hw, hz₀]
  · intro hz0 b hb c hc
    obtain ⟨P, hP⟩ := exists_poly_eval_eq_aeval_pair hb
    have heq : eval z b = eval z₀ b := by rw [hP z, hP z₀, hz0, hz₀, zero_mul, zero_mul]
    rw [heq]
    exact hc z₀ (mem_singleton z₀)

/-- For any point `z₀ = (0, z₂)` on `{z₁ = 0}`, the `𝒫^{Γ_S}`-hull of `{z₀}` contains the entire
coordinate line `{z₁ = 0}`. -/
theorem line_subset_algHull_singleton_zero_fst {z₀ : Fin 2 → ℂ} (hz₀ : z₀ 0 = 0) :
    {z : Fin 2 → ℂ | z 0 = 0} ⊆
      algHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) {z₀} :=
  (algHull_triangleSet_singleton_zero_fst_eq hz₀).superset

end TriangleExample

end Strata

end Papers.arxiv_2610_21181
