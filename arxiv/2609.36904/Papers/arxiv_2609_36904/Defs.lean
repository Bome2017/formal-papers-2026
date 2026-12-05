module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Kumar, Sumandeep Kaur,
   "Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots,
   \sqrt[m]{d_r}]$", arXiv:2609.36904, https://arxiv.org/abs/2609.36904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# $\mathbb{Z}_+$-Rings, $\mathbb{Z}_+$-Modules, and Matrix Representations

This module formalizes the foundational definitions and matrix criteria from Section 2 of
Surender Kumar and Sumandeep Kaur (`arXiv:2609.36904`): unital $\mathbb{Z}_+$-rings,
$\mathbb{Z}_+$-modules, $\mathbb{Z}_+$-submodules, irreducible $\mathbb{Z}_+$-modules,
$\mathbb{Z}_+$-module isomorphisms, and permutation-matrix conjugacy.

## Main declarations

* `Papers.arxiv_2609_36904.IsZPlusRingBasis`: predicate on a finite $\mathbb{Z}$-basis of a
  unital domain certifying a distinguished unit basis element and nonnegative integer structure
  constants.
* `Papers.arxiv_2609_36904.IsZPlusModuleBasis`: predicate on a finite $\mathbb{Z}$-basis of an
  $R$-module certifying nonnegative integer action coefficients for the basis of $R$.
* `Papers.arxiv_2609_36904.actionMatrix`, `Papers.arxiv_2609_36904.natActionMatrix`: action
  matrices of ring elements and basis elements in $\mathbb{Z}$ and $\mathbb{Z}_+ = \mathbb{N}$.
* `Papers.arxiv_2609_36904.IsZPlusSubmodule`,
  `Papers.arxiv_2609_36904.IsIrreducibleZPlusModule`: $\mathbb{Z}_+$-submodules spanned by
  subsets of the $\mathbb{Z}_+$-basis and irreducibility of nonzero $\mathbb{Z}_+$-modules.
* `Papers.arxiv_2609_36904.AreZPlusIso`,
  `Papers.arxiv_2609_36904.areZPlusIso_iff_permMatrix`: $\mathbb{Z}_+$-module isomorphism and
  its matrix-conjugacy characterization via permutation matrices.

## Source correspondence

* Section 2, Definition 2.1: `IsZPlusRingBasis`
* Section 2, Definition 2.2: `IsZPlusModuleBasis`, `IsZPlusSubmodule`,
  `IsIrreducibleZPlusModule`
* Section 2, Definition 2.3: `AreZPlusIso`
* Section 2, Remark 2.4: `areZPlusIso_iff_perm`, `areZPlusIso_iff_permMatrix`,
  `areZPlusIso_iff_conj`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section RingAndModuleDefs

/-- A finite $\mathbb{Z}$-basis `bR` of a unital domain `R` is a unital $\mathbb{Z}_+$-ring
basis if some basis vector equals `1` and all pairwise products of basis vectors have
nonnegative integer coordinates in `bR`. -/
def IsZPlusRingBasis {R ι : Type*} [Ring R] (bR : Module.Basis ι ℤ R) : Prop :=
  (∃ i₀ : ι, bR i₀ = 1) ∧ ∀ i j l : ι, 0 ≤ bR.repr (bR i * bR j) l

/-- Unfolding identity for `IsZPlusRingBasis`. -/
theorem isZPlusRingBasis_def {R ι : Type*} [Ring R] (bR : Module.Basis ι ℤ R) :
    IsZPlusRingBasis bR =
      ((∃ i₀ : ι, bR i₀ = 1) ∧ ∀ i j l : ι, 0 ≤ bR.repr (bR i * bR j) l) :=
  rfl

/-- Characterization of `IsZPlusRingBasis`. -/
@[simp, grind =]
theorem isZPlusRingBasis_iff {R ι : Type*} [Ring R] (bR : Module.Basis ι ℤ R) :
    IsZPlusRingBasis bR ↔
      (∃ i₀ : ι, bR i₀ = 1) ∧ ∀ i j l : ι, 0 ≤ bR.repr (bR i * bR j) l :=
  Iff.rfl

/-- Nonnegative integer structure constant `u_{ij}^l` of a $\mathbb{Z}$-basis `bR`. -/
noncomputable def ringStructConst {R ι : Type*} [Ring R] (bR : Module.Basis ι ℤ R)
    (i j l : ι) : ℕ :=
  (bR.repr (bR i * bR j) l).toNat

/-- Expansion of `bR i * bR j` in terms of `ringStructConst` under `IsZPlusRingBasis`. -/
theorem basis_mul_eq_sum_structConst {R ι : Type*} [Ring R] [Fintype ι]
    {bR : Module.Basis ι ℤ R} (hbR : IsZPlusRingBasis bR) (i j : ι) :
    bR i * bR j = ∑ l : ι, (ringStructConst bR i j l : ℤ) • bR l := by
  conv_lhs => rw [← bR.sum_repr (bR i * bR j)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ringStructConst, Int.toNat_of_nonneg (hbR.2 i j l)]

/-- A finite $\mathbb{Z}$-basis `bM` of an `R`-module `M` is a $\mathbb{Z}_+$-basis with
respect to `bR` if every `bR i • bM j` has nonnegative integer coordinates in `bM`. -/
def IsZPlusModuleBasis {R ι M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bR : Module.Basis ι ℤ R) (bM : Module.Basis κ ℤ M) : Prop :=
  ∀ (i : ι) (j l : κ), 0 ≤ bM.repr (bR i • bM j) l

/-- Unfolding identity for `IsZPlusModuleBasis`. -/
theorem isZPlusModuleBasis_def {R ι M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bR : Module.Basis ι ℤ R) (bM : Module.Basis κ ℤ M) :
    IsZPlusModuleBasis bR bM = ∀ (i : ι) (j l : κ), 0 ≤ bM.repr (bR i • bM j) l :=
  rfl

/-- Characterization of `IsZPlusModuleBasis`. -/
@[simp, grind =]
theorem isZPlusModuleBasis_iff {R ι M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bR : Module.Basis ι ℤ R) (bM : Module.Basis κ ℤ M) :
    IsZPlusModuleBasis bR bM ↔ ∀ (i : ι) (j l : κ), 0 ≤ bM.repr (bR i • bM j) l :=
  Iff.rfl

/-- Integer action matrix of `r : R` on `M` with respect to `bM`, whose `(l, j)` entry is the
`bM l`-coordinate of `r • bM j`. -/
noncomputable def actionMatrix {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) (r : R) : Matrix κ κ ℤ :=
  Matrix.of fun l j ↦ bM.repr (r • bM j) l

@[simp]
theorem actionMatrix_apply {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) (r : R) (l j : κ) :
    actionMatrix bM r l j = bM.repr (r • bM j) l :=
  rfl

/-- The action matrix defines a ring homomorphism `R →+* Matrix κ κ ℤ`. -/
noncomputable def actionMatrixHom {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Fintype κ] [DecidableEq κ] (bM : Module.Basis κ ℤ M) : R →+* Matrix κ κ ℤ where
  toFun := actionMatrix bM
  map_one' := by
    ext l j
    simp only [actionMatrix, Matrix.of_apply, one_smul, bM.repr_self_apply, Matrix.one_apply]
    aesop
  map_mul' r s := by
    ext l j
    simp only [actionMatrix, Matrix.mul_apply, Matrix.of_apply]
    have hs : s • bM j = ∑ k : κ, bM.repr (s • bM j) k • bM k := (bM.sum_repr _).symm
    have h1 : (r * s) • bM j = ∑ k : κ, r • (bM.repr (s • bM j) k • bM k) := by
      conv_lhs => rw [mul_smul, hs, Finset.smul_sum]
    have hcoord := congrArg (bM.coord l) h1
    rw [map_sum, bM.coord_apply] at hcoord
    rw [hcoord]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm, map_zsmul, smul_eq_mul, bM.coord_apply, mul_comm]
  map_zero' := by
    ext l j
    simp [actionMatrix]
  map_add' r s := by
    ext l j
    simp [actionMatrix, add_smul]

@[simp]
theorem actionMatrixHom_apply {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Fintype κ] [DecidableEq κ] (bM : Module.Basis κ ℤ M) (r : R) :
    actionMatrixHom bM r = actionMatrix bM r :=
  rfl

/-- Nonnegative integer action matrix of `r : R` on `M` with respect to `bM`. -/
noncomputable def natActionMatrix {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) (r : R) : Matrix κ κ ℕ :=
  Matrix.of fun l j ↦ (bM.repr (r • bM j) l).toNat

@[simp]
theorem natActionMatrix_apply {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) (r : R) (l j : κ) :
    natActionMatrix bM r l j = (bM.repr (r • bM j) l).toNat :=
  rfl

/-- When all action matrix entries of `r` are nonnegative, `natActionMatrix bM r` lifts back to
`actionMatrix bM r`. -/
theorem natActionMatrix_map_cast {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {bM : Module.Basis κ ℤ M} {r : R} (hr : ∀ l j : κ, 0 ≤ bM.repr (r • bM j) l) :
    (natActionMatrix bM r).map Int.ofNat = actionMatrix bM r := by
  ext l j
  simp [natActionMatrix, actionMatrix, Int.toNat_of_nonneg (hr l j)]

/-- Power compatibility for `natActionMatrix` when `r` acts with nonnegative coordinates. -/
theorem natActionMatrix_pow {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Fintype κ] [DecidableEq κ] {bM : Module.Basis κ ℤ M} {r : R}
    (hr : ∀ l j : κ, 0 ≤ bM.repr (r • bM j) l) (m : ℕ) :
    (natActionMatrix bM r ^ m).map Int.ofNat = actionMatrix bM (r ^ m) := by
  have hcast : ((natActionMatrix bM r).map Int.ofNat) ^ m =
      (natActionMatrix bM r ^ m).map Int.ofNat := by
    induction m with
    | zero =>
      ext l j
      simp [Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      ext l j
      simp [Matrix.mul_apply]
  rw [← hcast, natActionMatrix_map_cast hr, ← actionMatrixHom_apply, ← map_pow,
    actionMatrixHom_apply]

/-- When `r ^ m = (d : R)`, the nonnegative action matrix satisfies `A ^ m = d • 1`. -/
theorem natActionMatrix_pow_eq_smul_one {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Fintype κ] [DecidableEq κ] {bM : Module.Basis κ ℤ M} {r : R}
    (hr : ∀ l j, 0 ≤ bM.repr (r • bM j) l) {m d : ℕ} (hpow : r ^ m = (d : R)) :
    natActionMatrix bM r ^ m = d • (1 : Matrix κ κ ℕ) := by
  have hZ : (natActionMatrix bM r ^ m).map Int.ofNat =
      (d • (1 : Matrix κ κ ℕ)).map Int.ofNat := by
    rw [natActionMatrix_pow hr m, hpow]
    ext l j
    have hsmul : ((d : R) • bM j) = (d : ℤ) • bM j := by
      rw [Nat.cast_smul_eq_nsmul R d (bM j), natCast_zsmul]
    simp only [Matrix.map_apply, actionMatrix_apply, hsmul, map_zsmul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, bM.repr_self_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hlj : l = j
    · subst hlj
      simp
    · have hjl : j ≠ l := Ne.symm hlj
      simp [hlj, hjl]
  ext l j
  exact Int.ofNat.inj (congrFun (congrFun hZ l) j)

end RingAndModuleDefs

section SubmodulesAndIrreducibility

/-- A subset `S : Set κ` spans a $\mathbb{Z}_+$-submodule of `M` over `R` if its
$\mathbb{Z}$-span is closed under scalar multiplication by `R`. -/
def IsZPlusSubmodule (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) (S : Set κ) : Prop :=
  ∀ (r : R), ∀ x ∈ Submodule.span ℤ (bM '' S), r • x ∈ Submodule.span ℤ (bM '' S)

/-- Unfolding identity for `IsZPlusSubmodule`. -/
theorem isZPlusSubmodule_def (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) (S : Set κ) :
    IsZPlusSubmodule R bM S =
      ∀ (r : R), ∀ x ∈ Submodule.span ℤ (bM '' S), r • x ∈ Submodule.span ℤ (bM '' S) :=
  rfl

/-- Characterization of `IsZPlusSubmodule` in terms of `bM.repr` on a spanning basis `bR` of
`R`: `S` spans an `R`-submodule iff `bR i • bM j` has zero `l`-coordinate for all `j ∈ S` and
`l ∉ S`. -/
theorem isZPlusSubmodule_iff_repr_eq_zero {R ι M κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (bR : Module.Basis ι ℤ R) (bM : Module.Basis κ ℤ M) (S : Set κ) :
    IsZPlusSubmodule R bM S ↔
      ∀ (i : ι), ∀ j ∈ S, ∀ l ∉ S, bM.repr (bR i • bM j) l = 0 := by
  classical
  constructor
  · intro hS i j hj l hl
    have hmem : bR i • bM j ∈ Submodule.span ℤ (bM '' S) :=
      hS (bR i) (bM j) (Submodule.subset_span ⟨j, hj, rfl⟩)
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    rcases hmem with ⟨c, hc_supp, hc_eq⟩
    have hc_supp' : (c.support : Set κ) ⊆ S := hc_supp
    have hc_repr : bM.repr (bR i • bM j) = c := by
      have hcoe : bM.repr.symm c = Finsupp.linearCombination ℤ bM c :=
        DFunLike.congr_fun bM.coe_repr_symm c
      apply bM.repr.symm.injective
      rw [bM.repr.symm_apply_apply, hcoe]
      exact hc_eq.symm
    rw [hc_repr]
    exact Finsupp.notMem_support_iff.mp fun hk ↦ hl (hc_supp' hk)
  · intro hzero r x hx
    have hspanR : r ∈ Submodule.span ℤ (Set.range bR) := by
      rw [bR.span_eq]
      trivial
    induction hspanR using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨j, hj, rfl⟩
        have hrepr_eq : bR i • bM j =
            ∑ l ∈ (bM.repr (bR i • bM j)).support, bM.repr (bR i • bM j) l • bM l := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (bM.linearCombination_repr (bR i • bM j)).symm
        rw [hrepr_eq]
        refine Submodule.sum_mem _ fun l hl ↦ ?_
        have hlS : l ∈ S := by
          by_contra hl_not
          exact Finsupp.mem_support_iff.mp hl (hzero i j hj l hl_not)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlS, rfl⟩)
      | zero => simp
      | add z₁ z₂ _ _ hz₁ hz₂ =>
        rw [smul_add]
        exact Submodule.add_mem _ hz₁ hz₂
      | smul a z _ hz =>
        rw [smul_comm]
        exact Submodule.smul_mem _ a hz
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      rw [add_smul]
      exact Submodule.add_mem _ hy₁ hy₂
    | smul a y _ hy =>
      have h1 : (a • y) • x = a • (y • x) := smul_assoc a y x
      rw [h1]
      exact Submodule.smul_mem _ a hy

/-- The genuine `Submodule R M` associated to a subset `S : Set κ` satisfying
`IsZPlusSubmodule R bM S`. -/
noncomputable def zPlusSubmodule (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {bM : Module.Basis κ ℤ M} {S : Set κ} (hS : IsZPlusSubmodule R bM S) : Submodule R M where
  carrier := Submodule.span ℤ (bM '' S)
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  smul_mem' r _ hx := hS r _ hx

/-- A $\mathbb{Z}_+$-module `(M, bM)` over `R` is irreducible if it is nonzero (`Nontrivial M`)
and has no proper nontrivial $\mathbb{Z}_+$-submodules. -/
def IsIrreducibleZPlusModule (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) : Prop :=
  Nontrivial M ∧ ∀ S : Set κ, IsZPlusSubmodule R bM S → S = ∅ ∨ S = Set.univ

/-- Unfolding identity for `IsIrreducibleZPlusModule`. -/
theorem isIrreducibleZPlusModule_def (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (bM : Module.Basis κ ℤ M) :
    IsIrreducibleZPlusModule R bM =
      (Nontrivial M ∧ ∀ S : Set κ, IsZPlusSubmodule R bM S → S = ∅ ∨ S = Set.univ) :=
  rfl

/-- Characterization of `IsIrreducibleZPlusModule`. -/
@[simp, grind =]
theorem isIrreducibleZPlusModule_iff (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (bM : Module.Basis κ ℤ M) :
    IsIrreducibleZPlusModule R bM ↔
      Nontrivial M ∧ ∀ S : Set κ, IsZPlusSubmodule R bM S → S = ∅ ∨ S = Set.univ :=
  Iff.rfl

/-- An irreducible $\mathbb{Z}_+$-module has nonempty basis index set. -/
theorem nonempty_of_isIrreducible {R M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {bM : Module.Basis κ ℤ M} (hirr : IsIrreducibleZPlusModule R bM) : Nonempty κ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : Subsingleton (κ →₀ ℤ) := inferInstance
  have : Subsingleton M := bM.repr.toEquiv.subsingleton
  exact absurd hirr.1 (not_nontrivial_iff_subsingleton.mpr this)

/-- Equivalence of `zPlusSubmodule` being `⊥` or `⊤` with `S = ∅` or `S = Set.univ`. -/
theorem isIrreducibleZPlusModule_iff_submodule (R : Type*) {M κ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (bM : Module.Basis κ ℤ M) :
    IsIrreducibleZPlusModule R bM ↔
      Nontrivial M ∧
        ∀ (S : Set κ) (hS : IsZPlusSubmodule R bM S),
          zPlusSubmodule R hS = ⊥ ∨ zPlusSubmodule R hS = ⊤ := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · rcases h S hS with rfl | rfl
    · left
      ext x
      simp [zPlusSubmodule]
    · right
      ext x
      simp [zPlusSubmodule, bM.span_eq]
  · rcases h S hS with hbot | htop
    · left
      ext k
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hk
      have hmem : bM k ∈ zPlusSubmodule R hS := Submodule.subset_span ⟨k, hk, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact bM.ne_zero k hmem
    · right
      ext k
      simp only [Set.mem_univ, iff_true]
      have hmem : bM k ∈ (zPlusSubmodule R hS : Set M) := by
        rw [htop]
        trivial
      have hrepr : bM.repr (bM k) k = 1 := by simp
      change bM k ∈ Submodule.span ℤ (bM '' S) at hmem
      rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
      rcases hmem with ⟨c, hc_supp, hc_eq⟩
      have hc : c = bM.repr (bM k) := by
        have hcoe : bM.repr.symm c = Finsupp.linearCombination ℤ bM c :=
          DFunLike.congr_fun bM.coe_repr_symm c
        apply bM.repr.symm.injective
        rw [bM.repr.symm_apply_apply, hcoe]
        exact hc_eq
      have hk_supp : k ∈ c.support := by
        rw [hc, Finsupp.mem_support_iff, hrepr]
        exact one_ne_zero
      exact hc_supp hk_supp

end SubmodulesAndIrreducibility

section ZPlusIsomorphism

/-- Two $\mathbb{Z}_+$-modules `(M, bM)` and `(M', bM')` of `R` are isomorphic if there exists
an `R`-module homomorphism `φ : M →ₗ[R] M'` and a bijection `π : κ ≃ κ'` satisfying
`φ (bM j) = bM' (π j)`. -/
def AreZPlusIso (R : Type*) {M M' κ κ' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (bM : Module.Basis κ ℤ M) (bM' : Module.Basis κ' ℤ M') :
    Prop :=
  ∃ (φ : M →ₗ[R] M') (π : κ ≃ κ'), ∀ j : κ, φ (bM j) = bM' (π j)

/-- Unfolding identity for `AreZPlusIso`. -/
theorem areZPlusIso_def (R : Type*) {M M' κ κ' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (bM : Module.Basis κ ℤ M) (bM' : Module.Basis κ' ℤ M') :
    AreZPlusIso R bM bM' =
      ∃ (φ : M →ₗ[R] M') (π : κ ≃ κ'), ∀ j : κ, φ (bM j) = bM' (π j) :=
  rfl

/-- Reflexivity of `AreZPlusIso`. -/
theorem AreZPlusIso.refl (R : Type*) {M κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (bM : Module.Basis κ ℤ M) : AreZPlusIso R bM bM :=
  ⟨LinearMap.id, Equiv.refl κ, fun _ ↦ rfl⟩

/-- Symmetry of `AreZPlusIso`. -/
theorem AreZPlusIso.symm {R M M' κ κ' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {bM : Module.Basis κ ℤ M} {bM' : Module.Basis κ' ℤ M'}
    (h : AreZPlusIso R bM bM') : AreZPlusIso R bM' bM := by
  rcases h with ⟨φ, π, hφ⟩
  let φZ : M →ₗ[ℤ] M' := φ.restrictScalars ℤ
  let ψZ : M' →ₗ[ℤ] M := bM'.constr ℤ (fun k ↦ bM (π.symm k))
  have hcomp₁ : ψZ.comp φZ = LinearMap.id := by
    apply bM.ext
    intro j
    simp [ψZ, φZ, hφ j]
  have hcomp₂ : φZ.comp ψZ = LinearMap.id := by
    apply bM'.ext
    intro k
    simp [ψZ, φZ, hφ (π.symm k)]
  let e : M ≃ₗ[R] M' :=
    LinearEquiv.ofBijective φ
      ⟨fun x y hxy ↦ by
        have hx : ψZ (φ x) = x := LinearMap.congr_fun hcomp₁ x
        have hy : ψZ (φ y) = y := LinearMap.congr_fun hcomp₁ y
        rw [← hx, ← hy, hxy],
       fun y ↦ ⟨ψZ y, LinearMap.congr_fun hcomp₂ y⟩⟩
  refine ⟨e.symm.toLinearMap, π.symm, fun k ↦ ?_⟩
  apply e.injective
  have he : e (bM (π.symm k)) = bM' k := by
    change φ (bM (π.symm k)) = bM' k
    rw [hφ (π.symm k), π.apply_symm_apply]
  simp [he]

/-- Transitivity of `AreZPlusIso`. -/
theorem AreZPlusIso.trans {R M₁ M₂ M₃ κ₁ κ₂ κ₃ : Type*} [Ring R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    {b₁ : Module.Basis κ₁ ℤ M₁} {b₂ : Module.Basis κ₂ ℤ M₂} {b₃ : Module.Basis κ₃ ℤ M₃}
    (h₁₂ : AreZPlusIso R b₁ b₂) (h₂₃ : AreZPlusIso R b₂ b₃) : AreZPlusIso R b₁ b₃ := by
  rcases h₁₂ with ⟨φ, π₁, hφ⟩
  rcases h₂₃ with ⟨ψ, π₂, hψ⟩
  refine ⟨ψ.comp φ, π₁.trans π₂, fun j ↦ ?_⟩
  simp [hφ j, hψ (π₁ j)]

/-- Coordinate characterization of `AreZPlusIso` when `bR` spans `R` over `ℤ`: two
$\mathbb{Z}_+$-modules are isomorphic iff there is a bijection `π : κ ≃ κ'` equating their
action coefficients `a_{ij}^l = b_{i, π j}^{π l}` (Remark 2.4). -/
theorem areZPlusIso_iff_perm {R ι M M' κ κ' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (bR : Module.Basis ι ℤ R)
    (bM : Module.Basis κ ℤ M) (bM' : Module.Basis κ' ℤ M') :
    AreZPlusIso R bM bM' ↔
      ∃ π : κ ≃ κ', ∀ (i : ι) (j l : κ),
        bM.repr (bR i • bM j) l = bM'.repr (bR i • bM' (π j)) (π l) := by
  classical
  constructor
  · rintro ⟨φ, π, hφ⟩
    refine ⟨π, fun i j l ↦ ?_⟩
    have hmap : φ (bR i • bM j) = bR i • bM' (π j) := by
      rw [map_smul, hφ j]
    have hsum : bR i • bM j = ∑ k ∈ (bM.repr (bR i • bM j)).support,
        bM.repr (bR i • bM j) k • bM k := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        (bM.linearCombination_repr (bR i • bM j)).symm
    have hφ_sum : φ (bR i • bM j) =
        ∑ k ∈ (bM.repr (bR i • bM j)).support, bM.repr (bR i • bM j) k • bM' (π k) := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_zsmul, hφ k]
    have hcoord := congrArg (bM'.coord (π l)) (hmap.symm.trans hφ_sum)
    rw [map_sum, bM'.coord_apply] at hcoord
    simp_rw [map_zsmul, bM'.coord_apply, bM'.repr_self_apply] at hcoord
    by_cases hl : l ∈ (bM.repr (bR i • bM j)).support
    · rw [Finset.sum_eq_single l] at hcoord
      · simp only [↓reduceIte, zsmul_eq_mul, mul_one] at hcoord
        exact hcoord.symm
      · intro k _ hkl
        simp [π.injective.ne hkl]
      · exact fun h ↦ absurd hl h
    · rw [Finsupp.notMem_support_iff.mp hl]
      rw [Finset.sum_eq_zero] at hcoord
      · exact hcoord.symm
      · intro k hk
        have hkl : k ≠ l := fun h ↦ hl (h ▸ hk)
        simp [π.injective.ne hkl]
  · rintro ⟨π, hcoeff⟩
    let φZ : M →ₗ[ℤ] M' := bM.constr ℤ (fun j ↦ bM' (π j))
    have hφ_basis : ∀ j : κ, φZ (bM j) = bM' (π j) := fun j ↦ by simp [φZ]
    have hsmul_basis : ∀ (i : ι) (j : κ), φZ (bR i • bM j) = bR i • φZ (bM j) := by
      intro i j
      rw [hφ_basis j, ← bM.linearCombination_repr (bR i • bM j),
        ← bM'.linearCombination_repr (bR i • bM' (π j))]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, hφ_basis]
      refine Finset.sum_bij (fun k _ ↦ π k)
        (fun k hk ↦ ?_)
        (fun k₁ _ k₂ _ h ↦ π.injective h)
        (fun l' hl' ↦ ⟨π.symm l', ?_, π.apply_symm_apply l'⟩)
        (fun k _ ↦ by rw [hcoeff i j k])
      · rw [Finsupp.mem_support_iff] at hk ⊢
        rwa [← hcoeff i j k]
      · rw [Finsupp.mem_support_iff] at hl' ⊢
        rwa [hcoeff i j (π.symm l'), π.apply_symm_apply]
    have hsmul_gen : ∀ (r : R) (x : M), φZ (r • x) = r • φZ x := by
      intro r x
      have hr : r ∈ Submodule.span ℤ (Set.range bR) := by rw [bR.span_eq]; trivial
      induction hr using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        have hx : x ∈ Submodule.span ℤ (Set.range bM) := by rw [bM.span_eq]; trivial
        induction hx using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨j, rfl⟩
          exact hsmul_basis i j
        | zero => simp
        | add z₁ z₂ _ _ hz₁ hz₂ => simp [smul_add, hz₁, hz₂]
        | smul a z _ hz =>
          rw [smul_comm (bR i) a z, φZ.map_smul a (bR i • z), hz,
            ← smul_comm (bR i) a (φZ z), φZ.map_smul a z]
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ => simp [add_smul, hy₁, hy₂]
      | smul a y _ hy =>
        have h1 : (a • y) • x = a • (y • x) := smul_assoc a y x
        have h2 : (a • y) • φZ x = a • (y • φZ x) := smul_assoc a y (φZ x)
        rw [h1, map_zsmul, hy, h2]
    refine ⟨{ φZ with map_smul' := hsmul_gen }, π, hφ_basis⟩

private theorem permMatrix_apply {κ R : Type*} [DecidableEq κ] [Zero R] [One R]
    (σ : Equiv.Perm κ) (i j : κ) :
    Equiv.Perm.permMatrix R σ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Permutation-matrix conjugacy over `ℤ` for `AreZPlusIso` on a common finite index type `κ`
(Remark 2.4: `B_i = P * A_i * P⁻¹`). -/
theorem areZPlusIso_iff_conj {R ι M M' κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Fintype κ] [DecidableEq κ] (bR : Module.Basis ι ℤ R)
    (bM : Module.Basis κ ℤ M) (bM' : Module.Basis κ ℤ M') :
    AreZPlusIso R bM bM' ↔
      ∃ π : Equiv.Perm κ, ∀ i : ι,
        actionMatrix bM' (bR i) =
          (Equiv.Perm.permMatrix ℤ π⁻¹) * actionMatrix bM (bR i) *
            (Equiv.Perm.permMatrix ℤ π) := by
  rw [areZPlusIso_iff_perm bR bM bM']
  refine exists_congr fun π ↦ ?_
  constructor
  · intro h i
    ext l' j'
    have hconj : ((Equiv.Perm.permMatrix ℤ π⁻¹) * actionMatrix bM (bR i) *
          (Equiv.Perm.permMatrix ℤ π)) l' j' =
        actionMatrix bM (bR i) (π.symm l') (π.symm j') := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [Finset.sum_eq_single (π.symm l')]
      · rw [permMatrix_apply]
        simp only [Equiv.Perm.inv_def, ↓reduceIte, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm j')]
        · rw [permMatrix_apply]
          simp
        · intro b _ hbj
          rw [permMatrix_apply]
          have hne : π b ≠ j' := fun h ↦ hbj (π.symm_apply_eq.mpr h.symm).symm
          simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro a _ ha
        rw [permMatrix_apply]
        simp [Equiv.Perm.inv_def, ha.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hconj]
    have hc := h i (π.symm j') (π.symm l')
    simp only [Equiv.apply_symm_apply] at hc
    exact hc.symm
  · intro h i j l
    have hconj := congrFun (congrFun (h i) (π l)) (π j)
    have hrhs : ((Equiv.Perm.permMatrix ℤ π⁻¹) * actionMatrix bM (bR i) *
          (Equiv.Perm.permMatrix ℤ π)) (π l) (π j) =
        actionMatrix bM (bR i) l j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [Finset.sum_eq_single l]
      · rw [permMatrix_apply]
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [permMatrix_apply]
          simp
        · intro b _ hbj
          rw [permMatrix_apply]
          simp [π.injective.ne hbj]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro a _ ha
        rw [permMatrix_apply]
        simp [Equiv.Perm.inv_def, ha.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hrhs] at hconj
    exact hconj.symm

/-- Nonnegative integer permutation-matrix conjugacy (`B_i = P * A_i * Pᵀ`, where `Pᵀ = P⁻¹`)
for $\mathbb{Z}_+$-modules on `κ`. -/
theorem areZPlusIso_iff_permMatrix {R ι M M' κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Fintype κ] [DecidableEq κ] (bR : Module.Basis ι ℤ R)
    {bM : Module.Basis κ ℤ M} {bM' : Module.Basis κ ℤ M'}
    (hbM : IsZPlusModuleBasis bR bM) (hbM' : IsZPlusModuleBasis bR bM') :
    AreZPlusIso R bM bM' ↔
      ∃ π : Equiv.Perm κ, ∀ i : ι,
        natActionMatrix bM' (bR i) =
          (Equiv.Perm.permMatrix ℕ π⁻¹) * natActionMatrix bM (bR i) *
            (Equiv.Perm.permMatrix ℕ π) := by
  rw [areZPlusIso_iff_conj bR bM bM']
  refine exists_congr fun π ↦ forall_congr' fun i ↦ ?_
  have hcastM : (natActionMatrix bM (bR i)).map Int.ofNat = actionMatrix bM (bR i) :=
    natActionMatrix_map_cast fun l j ↦ hbM i j l
  have hcastM' : (natActionMatrix bM' (bR i)).map Int.ofNat = actionMatrix bM' (bR i) :=
    natActionMatrix_map_cast fun l j ↦ hbM' i j l
  have hperm : ∀ σ : Equiv.Perm κ,
      (Equiv.Perm.permMatrix ℕ σ).map Int.ofNat = Equiv.Perm.permMatrix ℤ σ := by
    intro σ
    ext a b
    rw [Matrix.map_apply, permMatrix_apply, permMatrix_apply]
    split_ifs <;> rfl
  constructor
  · intro h
    have hZ : (natActionMatrix bM' (bR i)).map Int.ofNat =
        ((Equiv.Perm.permMatrix ℕ π⁻¹) * natActionMatrix bM (bR i) *
          (Equiv.Perm.permMatrix ℕ π)).map Int.ofNat := by
      rw [hcastM', h, ← hcastM, ← hperm π⁻¹, ← hperm π]
      ext a b
      simp [Matrix.mul_apply]
    ext a b
    exact Int.ofNat.inj (congrFun (congrFun hZ a) b)
  · intro h
    rw [← hcastM', ← hcastM, h, ← hperm π⁻¹, ← hperm π]
    ext a b
    simp [Matrix.mul_apply]

end ZPlusIsomorphism

end Papers.arxiv_2609_36904
