module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Ayon Roy, Anupam Singh,
   "Lifting solutions of polynomial equations on matrices over field to complete local principal
   ideal rings", arXiv:2602.04576v1, https://arxiv.org/abs/2602.04576v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04576.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Cyclic Matrices, Null Ideals, and Centralizers over Local Rings

This module formalizes the theory of cyclic matrices, annihilating null ideals
$N_A^{\mathscr{R}}$, minimal polynomials, and centralizer subalgebras
$\mathscr{Z}_{\mathrm{M}_n(\mathscr{R})}(A) = \mathscr{R}[A]$ from
`sec-intro.tex` (Section 1.1) and
`sec-res.tex` (Section 2, Proposition `Null ideal` and
Corollary `char poly and null ideal`) of `arXiv:2602.04576`.

## Main declarations

- `nullIdeal`, `IsCyclicMatrix`, `krylovMatrix`: the annihilating polynomial ideal
  $N_A^{\mathscr{R}}$, cyclic matrices over local rings, and Krylov matrices.
- `isCyclicMatrix_iff_exists_isUnit_krylov`, `isCyclicMatrix_iff_exists_span_range_eq_top`:
  characterizations of cyclic matrices over local rings via invertibility of the Krylov matrix
  and via a cyclic generator of $\mathscr{R}^n$.
- `nullIdeal_eq_span_charpoly_of_isCyclic`, `centralizer_eq_adjoin_of_isCyclic`: for cyclic $A$
  over a local ring, $N_A^{\mathscr{R}} = \langle \chi(A) \rangle$ and
  $\mathscr{Z}_{\mathrm{M}_n(\mathscr{R})}(A) = \mathscr{R}[A]$.
- `proposition_nullIdeal`: Proposition `Null ideal` of `arXiv:2602.04576`, showing
  $N_{A_{i+1}}^{\mathscr{O}_{i+1}} = \langle F_{i+1}(t) \rangle$ for all $i \in \mathbb{N}$.
- `corollary_charpoly_and_nullIdeal`: Corollary `char poly and null ideal` of `arXiv:2602.04576`,
  showing $\chi(A_{j+1})$ generates $N_{A_{j+1}}^{\mathscr{O}_{j+1}}$ and is the unique monic
  annihilating polynomial of $A_{j+1}$ of minimal degree over $\mathscr{O}_{j+1}$.
- `isUnit_matrix_iff_isUnit_residueMatrix`: characterization $A \in \mathrm{GL}_n(\mathscr{R})
  \iff \overline{A} \in \mathrm{GL}_n(k)$.

## Source correspondence

- `sec-intro.tex` (Section 1.1, lines 87–90): $N_A^{\mathscr{R}}$,
  $\mathscr{Z}_{\mathrm{M}_n(\mathscr{R})}(A)$, and cyclic matrices.
- `sec-res.tex` (Section 2, lines 55–116, 209–227, 356–357):
  Proposition `Null ideal`, Corollary `char poly and null ideal`, centralizer isomorphism, and
  $\mathrm{GL}_n$ reduction criterion.
-/

@[expose] public section

namespace Papers.arxiv_2602_04576

open Polynomial IsLocalRing

section CyclicMatrices

/-- The null ideal $N_A^{\mathscr{R}} = \{F(t) \in \mathscr{R}[t] : F(A) = 0\}$ of a matrix
$A \in \mathrm{M}_n(\mathscr{R})$. -/
noncomputable def nullIdeal {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Ideal (Polynomial R) :=
  RingHom.ker (Polynomial.aeval A)

@[simp]
theorem mem_nullIdeal_iff {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {F : Polynomial R} : F ∈ nullIdeal A ↔ Polynomial.aeval A F = 0 :=
  RingHom.mem_ker

/-- A matrix $A \in \mathrm{M}_n(\mathscr{R})$ over a local ring $\mathscr{R}$ is *cyclic* if its
residue matrix $\overline{A} \in \mathrm{M}_n(k)$ admits a cyclic vector $v \in k^n$, i.e.
$v, \overline{A}v, \dots, \overline{A}^{n-1}v$ span $k^n$. -/
def IsCyclicMatrix {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ v : Fin n → ResidueField R,
    Submodule.span (ResidueField R)
      (Set.range fun j : Fin n ↦ (((residue R).mapMatrix A) ^ j.1).mulVec v) = ⊤

/-- The Krylov matrix $[v \mid Av \mid \dots \mid A^{n-1}v] \in \mathrm{M}_n(\mathscr{R})$
associated to $A \in \mathrm{M}_n(\mathscr{R})$ and $v \in \mathscr{R}^n$. -/
def krylovMatrix {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (A ^ j.1).mulVec v i

theorem krylovMatrix_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    krylovMatrix A v = Matrix.of fun i j ↦ (A ^ j.1).mulVec v i :=
  rfl

theorem krylovMatrix_mulVec_single {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin n) :
    (krylovMatrix A v).mulVec (Pi.single j 1) = (A ^ j.1).mulVec v := by
  ext i
  simp [krylovMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem krylovMatrix_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v c : Fin n → R) :
    (krylovMatrix A v).mulVec c = ∑ j : Fin n, c j • (A ^ j.1).mulVec v := by
  ext i
  simp [krylovMatrix, Matrix.mulVec, dotProduct, mul_comm]

theorem isUnit_of_isUnit_surj_local {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [Nontrivial S] (φ : R →+* S) (hφ : Function.Surjective φ) {a : R}
    (ha : IsUnit (φ a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨b, hb⟩ := hφ (u⁻¹ : Sˣ)
  have hker : 1 - a * b ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, ← hu, hb, Units.mul_inv, sub_self]
  have hle : RingHom.ker φ ≤ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
  have hnotmem : a * b ∉ maximalIdeal R := by
    intro hmem
    have h1 : (1 : R) ∈ maximalIdeal R := by
      have : (1 - a * b) + a * b ∈ maximalIdeal R := Ideal.add_mem _ (hle hker) hmem
      simp at this
    have hne : (maximalIdeal R : Ideal R) ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    exact hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  exact isUnit_of_mul_isUnit_left (IsLocalRing.notMem_maximalIdeal.mp hnotmem)

/-- For a local ring $\mathscr{R}$ with residue field $k$, a matrix
$A \in \mathrm{M}_n(\mathscr{R})$ lies in $\mathrm{GL}_n(\mathscr{R})$ if and only if
$\overline{A} \in \mathrm{GL}_n(k)$. -/
theorem isUnit_matrix_iff_isUnit_residueMatrix {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsUnit A ↔ IsUnit ((residue R).mapMatrix A) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact ⟨fun h ↦ h.map (residue R),
    fun h ↦ isUnit_of_isUnit_surj_local (residue R) Ideal.Quotient.mk_surjective h⟩

private theorem mulVec_bijective_of_isUnit {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M) : Function.Bijective M.mulVec := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨M⁻¹.mulVec y, ?_⟩⟩
  · calc x = (1 : Matrix (Fin n) (Fin n) R).mulVec x := by simp
      _ = (M⁻¹ * M).mulVec x := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹.mulVec (M.mulVec x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
      _ = M⁻¹.mulVec (M.mulVec y) := by rw [hxy]
      _ = (M⁻¹ * M).mulVec y := Matrix.mulVec_mulVec y M⁻¹ M
      _ = y := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec y M M⁻¹, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

theorem isCyclicMatrix_iff_exists_isUnit_krylov {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsCyclicMatrix A ↔ ∃ v : Fin n → R, IsUnit (krylovMatrix A v) := by
  constructor
  · rintro ⟨v0, hv0⟩
    choose v hv using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (v0 i)
    refine ⟨v, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det]
    let K := krylovMatrix ((residue R).mapMatrix A) v0
    have hsurj : Function.Surjective K.mulVecLin := by
      rw [← LinearMap.range_eq_top, ← top_le_iff, ← hv0, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      simpa [K] using krylovMatrix_mulVec_single ((residue R).mapMatrix A) v0 j
    have hbij : Function.Bijective K.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let e := LinearEquiv.ofBijective K.mulVecLin hbij
    let N : Matrix (Fin n) (Fin n) (ResidueField R) :=
      Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
    have hKN : K * N = 1 := by
      ext i j
      have hcol : (K * N).mulVec (Pi.single j 1) = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec (Pi.single j 1) K N]
        have hN : N.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) := by
          ext r
          simp [N, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hN]
        exact e.apply_symm_apply (Pi.single j 1)
      have hi := congr_fun hcol i
      simpa [Matrix.one_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    have hdet : IsUnit K.det :=
      isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hKN, Matrix.det_one]⟩
    have hmap : residue R (krylovMatrix A v).det = K.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      have hentry : ∀ x : Fin n, ((A.map (residue R)) ^ j.1) i x =
          residue R ((A ^ j.1) i x) := fun x ↦ by
        have h : (A.map (residue R)) ^ j.1 = (A ^ j.1).map (residue R) :=
          (map_pow (residue R).mapMatrix A j.1).symm
        rw [h, Matrix.map_apply]
      simp only [K, krylovMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, hentry]
      exact Finset.sum_congr rfl fun x _ ↦ congr_arg _ (hv x)
    rw [← hmap] at hdet
    exact isUnit_of_isUnit_surj_local (residue R) Ideal.Quotient.mk_surjective hdet
  · rintro ⟨v, hv⟩
    refine ⟨fun i ↦ residue R (v i), ?_⟩
    have hunit_bar :
        IsUnit (krylovMatrix ((residue R).mapMatrix A) (fun i ↦ residue R (v i))) := by
      have heq : krylovMatrix ((residue R).mapMatrix A) (fun i ↦ residue R (v i)) =
          (residue R).mapMatrix (krylovMatrix A v) := by
        ext i j
        have hentry : ∀ x : Fin n, ((A.map (residue R)) ^ j.1) i x =
            residue R ((A ^ j.1) i x) := fun x ↦ by
          have h : (A.map (residue R)) ^ j.1 = (A ^ j.1).map (residue R) :=
            (map_pow (residue R).mapMatrix A j.1).symm
          rw [h, Matrix.map_apply]
        simp [krylovMatrix, RingHom.mapMatrix_apply, hentry, Matrix.mulVec, dotProduct]
      rw [heq]
      exact hv.map ((residue R).mapMatrix.toMonoidHom)
    rw [eq_top_iff]
    intro w _
    obtain ⟨c, hc⟩ := (mulVec_bijective_of_isUnit hunit_bar).2 w
    rw [← hc, krylovMatrix_mulVec]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A matrix $A \in \mathrm{M}_n(\mathscr{R})$ over a local ring $\mathscr{R}$ is cyclic if and
only if $\mathscr{R}^n$ is a cyclic $\mathscr{R}[t]$-module via the action of $A$, i.e., there
exists $v \in \mathscr{R}^n$ such that $v, Av, \dots, A^{n-1}v$ span $\mathscr{R}^n$. -/
theorem isCyclicMatrix_iff_exists_span_range_eq_top {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsCyclicMatrix A ↔
      ∃ v : Fin n → R,
        Submodule.span R (Set.range fun j : Fin n ↦ (A ^ j.1).mulVec v) = ⊤ := by
  rw [isCyclicMatrix_iff_exists_isUnit_krylov]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, ?_⟩⟩
  · rw [eq_top_iff]
    intro w _
    obtain ⟨c, hc⟩ := (mulVec_bijective_of_isUnit hv).2 w
    rw [← hc, krylovMatrix_mulVec]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Matrix.isUnit_iff_isUnit_det]
    let K := krylovMatrix A v
    have hsurj : Function.Surjective K.mulVecLin := by
      rw [← LinearMap.range_eq_top, ← top_le_iff, ← hv, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      simpa [K] using krylovMatrix_mulVec_single A v j
    choose c hc using fun j : Fin n ↦ hsurj (Pi.single j 1)
    let N : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ c j i
    have hKN : K * N = 1 := by
      ext i j
      have hcol : (K * N).mulVec (Pi.single j 1) = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec (Pi.single j 1) K N]
        have hN : N.mulVec (Pi.single j 1) = c j := by
          ext r
          simp [N, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hN]
        exact hc j
      have hi := congr_fun hcol i
      simpa [Matrix.one_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hKN, Matrix.det_one]⟩

/-- For a cyclic matrix $A \in \mathrm{M}_n(\mathscr{R})$ over a local ring $\mathscr{R}$, the
powers $1, A, \dots, A^{n-1}$ are $\mathscr{R}$-linearly independent. -/
theorem linearIndependent_pow_of_isCyclic {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsCyclicMatrix A) :
    LinearIndependent R (fun j : Fin n ↦ A ^ j.1) := by
  obtain ⟨v, hv⟩ := (isCyclicMatrix_iff_exists_isUnit_krylov A).mp hA
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (krylovMatrix A v).mulVec c = 0 := by
    rw [krylovMatrix_mulVec]
    have h1 : (∑ j : Fin n, c j • A ^ j.1).mulVec v = 0 := by rw [hc, Matrix.zero_mulVec]
    simpa [Matrix.sum_mulVec, Matrix.smul_mulVec] using h1
  have hinj := (mulVec_bijective_of_isUnit hv).1
  exact fun j ↦ congr_fun (hinj (hmul.trans (Matrix.mulVec_zero _).symm)) j

private theorem aeval_eq_fin_sum {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (Q : Polynomial R) (hlt : Q.natDegree < n) :
    Polynomial.aeval A Q = ∑ j : Fin n, Q.coeff j.1 • A ^ j.1 := by
  rw [Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]

/-- For any cyclic matrix $A \in \mathrm{M}_n(\mathscr{R})$ over a local ring $\mathscr{R}$, the
null ideal $N_A^{\mathscr{R}}$ is generated by the characteristic polynomial $\chi(A)(t)$. -/
theorem nullIdeal_eq_span_charpoly_of_isCyclic {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsCyclicMatrix A) :
    nullIdeal A = Ideal.span {A.charpoly} := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext F
    have h0 : Polynomial.aeval A F = 0 := Subsingleton.elim _ _
    simp [h0]
  · apply le_antisymm
    · intro F hF
      rw [mem_nullIdeal_iff] at hF
      rw [Ideal.mem_span_singleton]
      have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
      have hdeg : A.charpoly.natDegree = n := by simp
      have hne1 : A.charpoly ≠ 1 := by
        intro h1
        rw [h1, Polynomial.natDegree_one] at hdeg
        exact hn0 hdeg.symm
      have hrem : Polynomial.aeval A (F %ₘ A.charpoly) = 0 := by
        have hdiv := Polynomial.modByMonic_add_div F A.charpoly
        have heval := congr_arg (Polynomial.aeval A) hdiv
        rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, hF] at heval
        exact heval
      have hzero : F %ₘ A.charpoly = 0 := by
        by_contra hne
        have hlt : (F %ₘ A.charpoly).natDegree < n := by
          have hlt' := Polynomial.natDegree_modByMonic_lt F hmonic hne1
          omega
        have hsum : ∑ j : Fin n, (F %ₘ A.charpoly).coeff j.1 • A ^ j.1 = 0 := by
          rw [← aeval_eq_fin_sum A _ hlt, hrem]
        have hlin := linearIndependent_pow_of_isCyclic hA
        rw [Fintype.linearIndependent_iff] at hlin
        have hcoeff := hlin (fun j : Fin n ↦ (F %ₘ A.charpoly).coeff j.1) hsum
        exact absurd (hcoeff ⟨(F %ₘ A.charpoly).natDegree, hlt⟩)
          (Polynomial.leadingCoeff_ne_zero.mpr hne)
      refine ⟨F /ₘ A.charpoly, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div F A.charpoly
      rw [hzero, zero_add] at hdiv
      exact hdiv.symm
    · rw [Ideal.span_singleton_le_iff_mem, mem_nullIdeal_iff]
      exact Matrix.aeval_self_charpoly A

private theorem commute_aeval_pow {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : Polynomial R) (k : ℕ) :
    Polynomial.aeval A P * A ^ k = A ^ k * Polynomial.aeval A P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, add_mul, mul_add, hp, hq]
  | monomial d a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm, ← pow_add, Nat.add_comm]

/-- Over a local ring $\mathscr{R}$, every matrix commuting with a cyclic matrix $A$ lies in
$\mathscr{R}[A]$, i.e. $\mathscr{Z}_{\mathrm{M}_n(\mathscr{R})}(A) = \mathscr{R}[A]$. -/
theorem centralizer_eq_adjoin_of_isCyclic {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsCyclicMatrix A) :
    Subalgebra.centralizer R ({A} : Set (Matrix (Fin n) (Fin n) R)) =
      Algebra.adjoin R ({A} : Set (Matrix (Fin n) (Fin n) R)) := by
  apply le_antisymm
  · intro B hB
    rw [Subalgebra.mem_centralizer_iff] at hB
    have hcomm : A * B = B * A := hB A (Set.mem_singleton A)
    obtain ⟨v, hv⟩ := (isCyclicMatrix_iff_exists_isUnit_krylov A).mp hA
    obtain ⟨c, hc⟩ := (mulVec_bijective_of_isUnit hv).2 (B.mulVec v)
    let P : Polynomial R := ∑ j : Fin n, Polynomial.monomial j.1 (c j)
    have hB_eq : B = Polynomial.aeval A P := by
      have hpow_comm : ∀ k : ℕ, A ^ k * B = B * A ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc A ^ (k + 1) * B = A * (A ^ k * B) := by rw [pow_succ', mul_assoc]
            _ = A * (B * A ^ k) := by rw [ih]
            _ = (A * B) * A ^ k := by rw [← mul_assoc]
            _ = (B * A) * A ^ k := by rw [hcomm]
            _ = B * A ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
      have hPv : (Polynomial.aeval A P).mulVec v = B.mulVec v := by
        simp only [P, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, Matrix.sum_mulVec, Matrix.smul_mulVec]
        simpa [krylovMatrix_mulVec] using hc
      have hcols : ∀ j : Fin n,
          (B * krylovMatrix A v).col j = (Polynomial.aeval A P * krylovMatrix A v).col j := by
        intro j
        ext i
        have h1 : (B * krylovMatrix A v).col j = B.mulVec ((krylovMatrix A v).col j) := by
          ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have h2 : (Polynomial.aeval A P * krylovMatrix A v).col j =
            (Polynomial.aeval A P).mulVec ((krylovMatrix A v).col j) := by
          ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hcol_j : (krylovMatrix A v).col j = (A ^ j.1).mulVec v := by
          ext r; simp [krylovMatrix]
        rw [h1, h2, hcol_j]
        calc B.mulVec ((A ^ j.1).mulVec v) i
            = (B * A ^ j.1).mulVec v i := congr_fun (Matrix.mulVec_mulVec v B (A ^ j.1)) i
          _ = (A ^ j.1 * B).mulVec v i := by rw [hpow_comm j.1]
          _ = (A ^ j.1).mulVec (B.mulVec v) i :=
                congr_fun (Matrix.mulVec_mulVec v (A ^ j.1) B).symm i
          _ = (A ^ j.1).mulVec ((Polynomial.aeval A P).mulVec v) i := by rw [hPv]
          _ = (A ^ j.1 * Polynomial.aeval A P).mulVec v i :=
                congr_fun (Matrix.mulVec_mulVec v (A ^ j.1) (Polynomial.aeval A P)) i
          _ = (Polynomial.aeval A P * A ^ j.1).mulVec v i := by rw [← commute_aeval_pow A P j.1]
          _ = (Polynomial.aeval A P).mulVec ((A ^ j.1).mulVec v) i :=
                congr_fun (Matrix.mulVec_mulVec v (Polynomial.aeval A P) (A ^ j.1)).symm i
      have hmat : B * krylovMatrix A v = Polynomial.aeval A P * krylovMatrix A v := by
        ext i j; exact congr_fun (hcols j) i
      exact hv.mul_right_cancel hmat
    rw [hB_eq]
    exact Polynomial.aeval_mem_adjoin_singleton R A
  · intro B hB
    rw [Subalgebra.mem_centralizer_iff]
    intro X hX
    rw [Set.mem_singleton_iff] at hX
    subst hX
    rw [Algebra.adjoin_singleton_eq_range_aeval R X] at hB
    obtain ⟨P, rfl⟩ := hB
    simpa using (commute_aeval_pow X P 1).symm

/-- Any matrix in the centralizer of a cyclic matrix $A$ is equal to `Polynomial.aeval A P` for
some polynomial $P \in \mathscr{R}[t]$. -/
theorem exists_aeval_eq_of_mem_centralizer_of_isCyclic {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : IsCyclicMatrix A) (hcomm : A * B = B * A) :
    ∃ P : Polynomial R, Polynomial.aeval A P = B := by
  have hB : B ∈ Algebra.adjoin R ({A} : Set (Matrix (Fin n) (Fin n) R)) := by
    rw [← centralizer_eq_adjoin_of_isCyclic hA, Subalgebra.mem_centralizer_iff]
    intro X hX
    rw [Set.mem_singleton_iff] at hX
    subst hX
    exact hcomm
  rw [Algebra.adjoin_singleton_eq_range_aeval R A] at hB
  exact hB

/-- Over a field $k$, a cyclic matrix $A \in \mathrm{M}_n(k)$ has minimal polynomial equal to its
characteristic polynomial. -/
theorem minpoly_eq_charpoly_of_isCyclic {k : Type*} [Field k] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) k} (hA : IsCyclicMatrix A) :
    minpoly k A = A.charpoly := by
  have hdvd1 : minpoly k A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hdvd2 : A.charpoly ∣ minpoly k A := by
    rw [← Ideal.mem_span_singleton, ← nullIdeal_eq_span_charpoly_of_isCyclic hA, mem_nullIdeal_iff]
    exact minpoly.aeval k A
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral A))
    (Matrix.charpoly_monic A) (associated_of_dvd_dvd hdvd1 hdvd2)

/-- For any surjective ring homomorphism $\varphi : R \to+* S$ between local rings, a matrix
$A \in \mathrm{M}_n(R)$ is cyclic if and only if $\varphi(A) \in \mathrm{M}_n(S)$ is cyclic. -/
theorem isCyclicMatrix_map_iff {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) (hφ : Function.Surjective φ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsCyclicMatrix (φ.mapMatrix A) ↔ IsCyclicMatrix A := by
  rw [isCyclicMatrix_iff_exists_isUnit_krylov, isCyclicMatrix_iff_exists_isUnit_krylov]
  constructor
  · rintro ⟨v', hv'⟩
    choose v hv using fun i : Fin n ↦ hφ (v' i)
    refine ⟨v, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det] at hv' ⊢
    have hmap : φ (krylovMatrix A v).det = (krylovMatrix (φ.mapMatrix A) v').det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      have hentry : ∀ x : Fin n, ((A.map φ) ^ j.1) i x = φ ((A ^ j.1) i x) := fun x ↦ by
        have h : (A.map φ) ^ j.1 = (A ^ j.1).map φ := (map_pow φ.mapMatrix A j.1).symm
        rw [h, Matrix.map_apply]
      simp [krylovMatrix, RingHom.mapMatrix_apply, hentry, Matrix.mulVec, dotProduct, hv]
    rw [← hmap] at hv'
    exact isUnit_of_isUnit_surj_local φ hφ hv'
  · rintro ⟨v, hv⟩
    refine ⟨fun i ↦ φ (v i), ?_⟩
    have heq : krylovMatrix (φ.mapMatrix A) (fun i ↦ φ (v i)) =
        φ.mapMatrix (krylovMatrix A v) := by
      ext i j
      have hentry : ∀ x : Fin n, ((A.map φ) ^ j.1) i x = φ ((A ^ j.1) i x) := fun x ↦ by
        have h : (A.map φ) ^ j.1 = (A ^ j.1).map φ := (map_pow φ.mapMatrix A j.1).symm
        rw [h, Matrix.map_apply]
      simp [krylovMatrix, RingHom.mapMatrix_apply, hentry, Matrix.mulVec, dotProduct]
    rw [heq]
    exact hv.map φ.mapMatrix.toMonoidHom

theorem isCyclicMatrix_levelMatrix_iff (O : Type*) [CommRing O] [IsLocalRing O]
    (n l : ℕ) (A : Matrix (Fin n) (Fin n) O) :
    IsCyclicMatrix (levelMatrix O n (l + 1) A) ↔ IsCyclicMatrix A :=
  isCyclicMatrix_map_iff (levelProj O (l + 1)) (levelProj_surjective O (l + 1)) A

theorem isCyclicMatrix_residueMatrix_iff (O : Type*) [CommRing O] [IsLocalRing O]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) O) :
    IsCyclicMatrix (residueMatrix O n A) ↔ IsCyclicMatrix A :=
  isCyclicMatrix_map_iff (residue O) Ideal.Quotient.mk_surjective A

end CyclicMatrices

section NullIdealProp

private theorem exists_unit_pow_of_notMem_maximalIdeal_pow {O : Type*} [CommRing O]
    [IsLocalRing O] [IsPrincipalIdealRing O] (π : O) (hπ : maximalIdeal O = Ideal.span {π}) :
    ∀ (k : ℕ) {x : O}, x ∉ (maximalIdeal O) ^ k →
      ∃ j < k, ∃ u : Oˣ, x = (u : O) * π ^ j
  | 0, x, hx => by simp at hx
  | k + 1, x, hx => by
    by_cases hxk : x ∈ (maximalIdeal O) ^ k
    · have hspan : (maximalIdeal O) ^ k = Ideal.span {π ^ k} := by
        rw [hπ, Ideal.span_singleton_pow]
      rw [hspan, Ideal.mem_span_singleton] at hxk
      obtain ⟨y, rfl⟩ := hxk
      have hy : y ∉ maximalIdeal O := by
        intro hym
        apply hx
        have hspan' : (maximalIdeal O) ^ (k + 1) = Ideal.span {π ^ (k + 1)} := by
          rw [hπ, Ideal.span_singleton_pow]
        rw [hπ, Ideal.mem_span_singleton] at hym
        obtain ⟨z, rfl⟩ := hym
        rw [hspan', Ideal.mem_span_singleton]
        exact ⟨z, by ring⟩
      obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hy
      exact ⟨k, Nat.lt_succ_self k, u, by ring⟩
    · obtain ⟨j, hj, u, rfl⟩ := exists_unit_pow_of_notMem_maximalIdeal_pow π hπ k hxk
      exact ⟨j, Nat.lt_succ_of_lt hj, u, rfl⟩

private theorem mem_maximalIdeal_pow_or_pow_eq_zero {O : Type*} [CommRing O]
    [IsLocalRing O] [IsPrincipalIdealRing O] (π : O) (hπ : maximalIdeal O = Ideal.span {π})
    (m : ℕ) {x : O} (hpx : π * x ∈ (maximalIdeal O) ^ (m + 2)) :
    x ∈ (maximalIdeal O) ^ (m + 1) ∨ (maximalIdeal O) ^ (m + 1) = ⊥ := by
  by_cases hx : x ∈ (maximalIdeal O) ^ (m + 1)
  · exact Or.inl hx
  · right
    obtain ⟨j, hj, u, rfl⟩ := exists_unit_pow_of_notMem_maximalIdeal_pow π hπ (m + 1) hx
    have hspan : (maximalIdeal O) ^ (m + 2) = Ideal.span {π ^ (m + 2)} := by
      rw [hπ, Ideal.span_singleton_pow]
    rw [hspan, Ideal.mem_span_singleton] at hpx
    obtain ⟨z, hz⟩ := hpx
    rw [mul_comm (π ^ (m + 2)) z] at hz
    have h1 : (1 - ((u⁻¹ : Oˣ) : O) * z * π ^ (m + 1 - j)) * π ^ (j + 1) = 0 := by
      have hpow : π ^ (m + 2) = π ^ (j + 1) * π ^ (m + 1 - j) := by
        rw [← pow_add]
        congr 1
        omega
      calc (1 - ((u⁻¹ : Oˣ) : O) * z * π ^ (m + 1 - j)) * π ^ (j + 1)
          = π ^ (j + 1) - ((u⁻¹ : Oˣ) : O) * (z * π ^ (m + 2)) := by rw [hpow]; ring
        _ = π ^ (j + 1) - ((u⁻¹ : Oˣ) : O) * (π * ((u : O) * π ^ j)) := by rw [← hz]
        _ = π ^ (j + 1) - (((u⁻¹ : Oˣ) : O) * (u : O)) * π ^ (j + 1) := by ring
        _ = 0 := by rw [Units.inv_mul]; ring
    have hunit : IsUnit (1 - ((u⁻¹ : Oˣ) : O) * z * π ^ (m + 1 - j)) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hmem1 : (1 : O) ∈ maximalIdeal O := by
        have hterm : ((u⁻¹ : Oˣ) : O) * z * π ^ (m + 1 - j) ∈ maximalIdeal O := by
          have hp : π ∈ maximalIdeal O := by rw [hπ]; exact Ideal.subset_span rfl
          have hpowp : π ^ (m + 1 - j) ∈ maximalIdeal O :=
            @Ideal.pow_mem_of_mem O _ (maximalIdeal O) π hp (m + 1 - j) (by omega)
          exact Ideal.mul_mem_left _ _ hpowp
        simpa using Ideal.add_mem _ hmem hterm
      exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hmem1 isUnit_one)
    have hpj : π ^ (j + 1) = 0 := hunit.mul_right_eq_zero.mp h1
    have hpm : π ^ (m + 1) = 0 := by
      have hpow : π ^ (m + 1) = π ^ (j + 1) * π ^ (m - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, hpj, zero_mul]
    rw [hπ, Ideal.span_singleton_pow, hpm, Ideal.span_singleton_eq_bot]

/-- General form of Proposition `Null ideal`: for any local principal ideal ring $\widehat{\O}$,
matrix $A \in \mathrm{M}_n(\widehat{\O})$, and monic $F \in N_A^{\widehat{\O}}$ with
$\deg(\overline{F}) = \deg(\minpoly_k(\overline{A}))$, the null ideal
$N_{A_{i+1}}^{\mathscr{O}_{i+1}}$ is generated by $F_{i+1}(t)$ for every $i \in \mathbb{N}$. -/
theorem nullIdeal_levelMatrix_eq_span_of_deg_eq_minpoly (O : Type*) [CommRing O]
    [IsLocalRing O] [IsPrincipalIdealRing O] {n : ℕ} (A : Matrix (Fin n) (Fin n) O)
    (F : Polynomial O) (hF_monic : F.Monic) (hF_mem : F ∈ nullIdeal A)
    (hF_deg : (residuePoly O F).natDegree =
      (minpoly (ResidueField O) (residueMatrix O n A)).natDegree) :
    ∀ i : ℕ, nullIdeal (levelMatrix O n (i + 1) A) = Ideal.span {levelPoly O (i + 1) F} := by
  have hF_bar_monic : (residuePoly O F).Monic := hF_monic.map (residue O)
  have hF_bar_aeval : Polynomial.aeval (residueMatrix O n A) (residuePoly O F) = 0 := by
    rw [← residuePoly_eval, mem_nullIdeal_iff.mp hF_mem, map_zero]
  have hF_bar_eq_minpoly : residuePoly O F = minpoly (ResidueField O) (residueMatrix O n A) := by
    have hdvd : minpoly (ResidueField O) (residueMatrix O n A) ∣ residuePoly O F :=
      minpoly.dvd _ _ hF_bar_aeval
    obtain ⟨Q, hQ⟩ := hdvd
    have hmin_monic : (minpoly (ResidueField O) (residueMatrix O n A)).Monic :=
      minpoly.monic (Matrix.isIntegral _)
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hF_bar_monic.ne_zero hQ
    have hdeg_add : (minpoly (ResidueField O) (residueMatrix O n A) * Q).natDegree =
        (minpoly (ResidueField O) (residueMatrix O n A)).natDegree + Q.natDegree := by
      rw [Polynomial.natDegree_mul' (by
        rw [hmin_monic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ0)]
    rw [← hQ, hF_deg] at hdeg_add
    have hQ_deg0 : Q.natDegree = 0 := by omega
    have hQ_lead : Q.leadingCoeff = 1 := by
      have hmul_lead : (minpoly (ResidueField O) (residueMatrix O n A) * Q).leadingCoeff =
          (minpoly (ResidueField O) (residueMatrix O n A)).leadingCoeff * Q.leadingCoeff :=
        Polynomial.leadingCoeff_mul _ _
      rw [← hQ, hF_bar_monic.leadingCoeff, hmin_monic.leadingCoeff, one_mul] at hmul_lead
      exact hmul_lead.symm
    have hQ1 : Q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0]
      have hc0 : Q.coeff 0 = 1 := by
        rw [← Polynomial.coeff_natDegree, hQ_deg0] at hQ_lead
        exact hQ_lead
      rw [hc0, map_one]
    rw [hQ, hQ1, mul_one]
  obtain ⟨π, hπ⟩ := Submodule.IsPrincipal.principal (maximalIdeal O)
  intro i
  induction i with
  | zero =>
    apply le_antisymm
    · intro G hG
      rw [mem_nullIdeal_iff] at hG
      rw [Ideal.mem_span_singleton]
      let e := residueRingEquiv O
      have hG_bar :
          Polynomial.aeval (residueMatrix O n A) (Polynomial.mapRingHom e.toRingHom G) = 0 := by
        have h1 : ∀ P : Polynomial (levelRing O 1),
            e.toRingHom.mapMatrix (Polynomial.aeval (levelMatrix O n 1 A) P) =
              Polynomial.aeval (e.toRingHom.mapMatrix (levelMatrix O n 1 A))
                (Polynomial.mapRingHom e.toRingHom P) := by
          intro P
          induction P using Polynomial.induction_on' with
          | add p q hp hq => simp only [map_add, hp, hq]
          | monomial k a =>
            simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial,
              Polynomial.aeval_monomial, map_mul, map_pow]
            congr 1
            ext u v
            simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite (⇑e)]
        have h1G := h1 G
        have hA1 : e.toRingHom.mapMatrix (levelMatrix O n 1 A) = residueMatrix O n A := by
          ext u v
          exact residueRingEquiv_levelProj O (A u v)
        rw [hA1, hG, map_zero] at h1G
        exact h1G.symm
      have hdvd : minpoly (ResidueField O) (residueMatrix O n A) ∣
          Polynomial.mapRingHom e.toRingHom G := minpoly.dvd _ _ hG_bar
      rw [← hF_bar_eq_minpoly] at hdvd
      have hF1 : Polynomial.mapRingHom e.toRingHom (levelPoly O 1 F) = residuePoly O F := by
        ext d
        rw [levelPoly_def, residuePoly_def, Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom,
          Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map,
          Polynomial.coeff_map]
        exact residueRingEquiv_levelProj O (F.coeff d)
      rw [← hF1] at hdvd
      obtain ⟨Q, hQ⟩ := hdvd
      refine ⟨Polynomial.mapRingHom e.symm.toRingHom Q, ?_⟩
      apply Polynomial.map_injective e.toRingHom e.injective
      have hmap : ∀ P : Polynomial (levelRing O 1),
          Polynomial.map e.toRingHom P = Polynomial.mapRingHom e.toRingHom P := fun _ ↦ rfl
      rw [hmap, Polynomial.map_mul, hQ]
      congr 1
      ext d
      simp
    · rw [Ideal.span_singleton_le_iff_mem, mem_nullIdeal_iff, ← levelPoly_eval,
        mem_nullIdeal_iff.mp hF_mem, map_zero]
  | succ m ih =>
    apply le_antisymm
    · intro G hG
      rw [mem_nullIdeal_iff] at hG
      rw [Ideal.mem_span_singleton]
      let A2 := levelMatrix O n (m + 2) A
      let F2 := levelPoly O (m + 2) F
      have hF2_monic : F2.Monic := hF_monic.map (levelProj O (m + 2))
      have hF2_deg : F2.natDegree = (residuePoly O F).natDegree := by
        dsimp only [F2]
        rw [levelPoly_def, Polynomial.coe_mapRingHom, hF_monic.natDegree_map,
          residuePoly_def, Polynomial.coe_mapRingHom, hF_monic.natDegree_map]
      let R := G %ₘ F2
      have hR_aeval : Polynomial.aeval A2 R = 0 := by
        have hdiv := Polynomial.modByMonic_add_div G F2
        have heval := congr_arg (Polynomial.aeval A2) hdiv
        have hF2_aeval : Polynomial.aeval A2 F2 = 0 := by
          rw [← levelPoly_eval, mem_nullIdeal_iff.mp hF_mem, map_zero]
        rw [map_add, map_mul, hF2_aeval, zero_mul, add_zero, hG] at heval
        exact heval
      have hR_zero : R = 0 := by
        by_contra hR_ne
        have hR_deg : R.natDegree < (residuePoly O F).natDegree := by
          rw [← hF2_deg]
          rcases eq_or_ne F2 1 with h1 | hne1
          · have hR0 : R = 0 := by
              dsimp only [R]
              rw [h1, Polynomial.modByMonic_one]
            exact absurd hR0 hR_ne
          · exact Polynomial.natDegree_modByMonic_lt G hF2_monic hne1
        by_cases hall_max : ∀ d : ℕ, R.coeff d ∈ maximalIdeal (levelRing O (m + 2))
        · by_cases hbot : (maximalIdeal O) ^ (m + 1) = ⊥
          · have hinj : Function.Injective (levelMap O (m + 1)) := by
              rw [RingHom.injective_iff_ker_eq_bot, ker_levelMap, hbot, Ideal.map_bot]
            have hR1_zero : stepPoly O (m + 1) R = 0 := by
              have hmem : stepPoly O (m + 1) R ∈ nullIdeal (levelMatrix O n (m + 1) A) := by
                rw [mem_nullIdeal_iff, ← stepMatrix_levelMatrix O n (m + 1) A,
                  ← stepPoly_eval, hR_aeval, map_zero]
              rw [ih, Ideal.mem_span_singleton] at hmem
              obtain ⟨Q, hQ⟩ := hmem
              by_cases hQ0 : Q = 0
              · rw [hQ0, mul_zero] at hQ; exact hQ
              · have hF1_monic : (levelPoly O (m + 1) F).Monic :=
                  hF_monic.map (levelProj O (m + 1))
                have hdeg_le : (levelPoly O (m + 1) F).natDegree ≤
                    (stepPoly O (m + 1) R).natDegree := by
                  rw [hQ, Polynomial.natDegree_mul' (by
                    rw [hF1_monic.leadingCoeff, one_mul]
                    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0)]
                  exact Nat.le_add_right _ _
                have hdeg_step : (stepPoly O (m + 1) R).natDegree ≤ R.natDegree :=
                  Polynomial.natDegree_map_le
                have hF1_deg : (levelPoly O (m + 1) F).natDegree = (residuePoly O F).natDegree := by
                  rw [levelPoly_def, Polynomial.coe_mapRingHom, hF_monic.natDegree_map,
                    residuePoly_def, Polynomial.coe_mapRingHom, hF_monic.natDegree_map]
                omega
            apply hR_ne
            ext d
            apply hinj
            have hd := congr_arg (fun P : Polynomial _ ↦ P.coeff d) hR1_zero
            simpa [stepPoly_def, Polynomial.coeff_map] using hd
          · let π2 := levelProj O (m + 2) π
            have hker : RingHom.ker (levelToResidue O (m + 1)) =
                maximalIdeal (levelRing O (m + 2)) :=
              IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
                (levelToResidue_surjective O (m + 1)))
            have hmax2 : maximalIdeal (levelRing O (m + 2)) = Ideal.span {π2} := by
              apply le_antisymm
              · intro x hx
                obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
                have hr : r ∈ maximalIdeal O := by
                  have hx' : levelToResidue O (m + 1) (levelProj O (m + 2) r) = 0 := by
                    rw [← RingHom.mem_ker, hker]
                    exact hx
                  rw [levelToResidue_levelProj] at hx'
                  change Ideal.Quotient.mk (maximalIdeal O) r = 0 at hx'
                  rwa [Ideal.Quotient.eq_zero_iff_mem] at hx'
                rw [hπ, Ideal.mem_span_singleton] at hr
                obtain ⟨y, rfl⟩ := hr
                rw [Ideal.mem_span_singleton]
                exact ⟨levelProj O (m + 2) y, rfl⟩
              · rw [Ideal.span_singleton_le_iff_mem, ← hker, RingHom.mem_ker]
                dsimp only [π2]
                rw [levelToResidue_levelProj]
                change Ideal.Quotient.mk (maximalIdeal O) π = 0
                rw [Ideal.Quotient.eq_zero_iff_mem, hπ]
                exact Ideal.subset_span rfl
            have hcoeff_div : ∀ d : ℕ, ∃ s : levelRing O (m + 2), R.coeff d = π2 * s := by
              intro d
              have hm := hall_max d
              rw [hmax2, Ideal.mem_span_singleton] at hm
              exact hm
            choose s hs using hcoeff_div
            let S : Polynomial (levelRing O (m + 2)) :=
              ∑ d ∈ R.support, Polynomial.monomial d (s d)
            have hS_coeff : ∀ d : ℕ, S.coeff d = if d ∈ R.support then s d else 0 := by
              intro d
              dsimp only [S]
              induction R.support using Finset.induction with
              | empty => simp
              | @insert a t ha ih =>
                rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
                by_cases hda : a = d
                · subst hda; simp [ha]
                · have hne : d ≠ a := Ne.symm hda
                  simp [Finset.mem_insert, hne]
            have hRS : Polynomial.C π2 * S = R := by
              ext d
              rw [Polynomial.coeff_C_mul, hS_coeff d, mul_ite, mul_zero]
              by_cases hd : d ∈ R.support
              · simp [hd, hs d]
              · simp [hd, Polynomial.notMem_support_iff.mp hd]
            have hSA2 : π2 • Polynomial.aeval A2 S = 0 := by
              have heval := congr_arg (Polynomial.aeval A2) hRS
              rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
                one_mul, hR_aeval] at heval
              exact heval
            have hS1_mem : stepPoly O (m + 1) S ∈ nullIdeal (levelMatrix O n (m + 1) A) := by
              rw [mem_nullIdeal_iff, ← stepMatrix_levelMatrix O n (m + 1) A, ← stepPoly_eval]
              ext u v
              rw [stepMatrix_apply, Matrix.zero_apply, ← RingHom.mem_ker, ker_levelMap]
              obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Polynomial.aeval A2 S u v)
              rw [← hr]
              have hpr : π * r ∈ (maximalIdeal O) ^ (m + 2) := by
                have huv := congr_fun (congr_fun hSA2 u) v
                dsimp only [π2] at huv
                simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
                  levelProj_apply, ← hr, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at huv
                exact huv
              rcases mem_maximalIdeal_pow_or_pow_eq_zero π hπ m hpr with hmem | hbot'
              · exact Ideal.mem_map_of_mem _ hmem
              · exact absurd hbot' hbot
            rw [ih, Ideal.mem_span_singleton] at hS1_mem
            obtain ⟨Q, hQ⟩ := hS1_mem
            have hS1_ne : stepPoly O (m + 1) S ≠ 0 := by
              intro hzero
              have hlead := congr_arg (fun P : Polynomial _ ↦ P.coeff R.natDegree) hzero
              simp only [stepPoly_def, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
                Polynomial.coeff_zero, ← RingHom.mem_ker, ker_levelMap] at hlead
              have hs_coeff : S.coeff R.natDegree = s R.natDegree := by
                have hmem_supp : R.natDegree ∈ R.support :=
                  Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
                simp [hS_coeff, hmem_supp]
              rw [hs_coeff] at hlead
              obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (s R.natDegree)
              rw [← hr] at hlead
              obtain ⟨t, ht_mem, ht_eq⟩ := (Ideal.mem_map_iff_of_surjective _
                (levelProj_surjective O (m + 2))).mp hlead
              have hR_lead_zero : R.coeff R.natDegree = 0 := by
                rw [hs R.natDegree, ← hr, ← ht_eq]
                dsimp only [π2]
                rw [← map_mul, levelProj_apply, Ideal.Quotient.eq_zero_iff_mem]
                have hpow : (maximalIdeal O) ^ (m + 2) =
                    maximalIdeal O * (maximalIdeal O) ^ (m + 1) := by
                  rw [pow_succ']
                rw [hpow]
                have hp : π ∈ maximalIdeal O := by rw [hπ]; exact Ideal.subset_span rfl
                exact Ideal.mul_mem_mul hp ht_mem
              exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne hR_lead_zero
            have hS_deg : S.natDegree ≤ R.natDegree := by
              refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
              exact le_trans (Polynomial.natDegree_monomial_le (a := s d) (m := d))
                (Polynomial.le_natDegree_of_mem_supp d hd)
            have hQ0 : Q ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hQ
              exact hS1_ne hQ
            have hF1_monic : (levelPoly O (m + 1) F).Monic :=
              hF_monic.map (levelProj O (m + 1))
            have hdeg_le : (levelPoly O (m + 1) F).natDegree ≤
                (stepPoly O (m + 1) S).natDegree := by
              rw [hQ, Polynomial.natDegree_mul' (by
                rw [hF1_monic.leadingCoeff, one_mul]
                exact Polynomial.leadingCoeff_ne_zero.mpr hQ0)]
              exact Nat.le_add_right _ _
            have hdeg_step : (stepPoly O (m + 1) S).natDegree ≤ S.natDegree :=
              Polynomial.natDegree_map_le
            have hF1_deg : (levelPoly O (m + 1) F).natDegree = (residuePoly O F).natDegree := by
              rw [levelPoly_def, Polynomial.coe_mapRingHom, hF_monic.natDegree_map,
                residuePoly_def, Polynomial.coe_mapRingHom, hF_monic.natDegree_map]
            omega
        · push Not at hall_max
          obtain ⟨d₀, hd₀⟩ := hall_max
          have hR_bar_ne : residueLevelPoly O (m + 1) R ≠ 0 := by
            intro h0
            have hd := congr_arg (fun P : Polynomial _ ↦ P.coeff d₀) h0
            simp only [residueLevelPoly_def, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
              Polynomial.coeff_zero, ← RingHom.mem_ker, ker_levelToResidue] at hd
            have hle : (maximalIdeal O).map (levelProj O (m + 2)) ≤
                maximalIdeal (levelRing O (m + 2)) := by
              rw [← ker_levelToResidue]
              exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
            exact hd₀ (hle hd)
          have hR_bar_aeval :
              Polynomial.aeval (residueMatrix O n A) (residueLevelPoly O (m + 1) R) = 0 := by
            have h1 : ∀ P : Polynomial (levelRing O (m + 2)),
                (levelToResidue O (m + 1)).mapMatrix (Polynomial.aeval A2 P) =
                  Polynomial.aeval ((levelToResidue O (m + 1)).mapMatrix A2)
                    (residueLevelPoly O (m + 1) P) := by
              intro P
              induction P using Polynomial.induction_on' with
              | add p q hp hq => simp only [map_add, hp, hq]
              | monomial k a =>
                simp only [residueLevelPoly_def, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
                  Polynomial.aeval_monomial, map_mul, map_pow]
                congr 1
                ext u v
                simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
                  apply_ite (levelToResidue O (m + 1))]
            have h1R := h1 R
            have hA2 : (levelToResidue O (m + 1)).mapMatrix A2 = residueMatrix O n A := by
              ext u v
              exact levelToResidue_levelProj O (m + 1) (A u v)
            rw [hA2, hR_aeval, map_zero] at h1R
            exact h1R.symm
          have hdvd : minpoly (ResidueField O) (residueMatrix O n A) ∣
              residueLevelPoly O (m + 1) R := minpoly.dvd _ _ hR_bar_aeval
          have hdeg_le : (minpoly (ResidueField O) (residueMatrix O n A)).natDegree ≤
              (residueLevelPoly O (m + 1) R).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hR_bar_ne
          have hdeg_map : (residueLevelPoly O (m + 1) R).natDegree ≤ R.natDegree :=
            Polynomial.natDegree_map_le
          omega
      refine ⟨G /ₘ F2, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div G F2
      dsimp only [R] at hR_zero
      rw [hR_zero, zero_add] at hdiv
      exact hdiv.symm
    · rw [Ideal.span_singleton_le_iff_mem, mem_nullIdeal_iff, ← levelPoly_eval,
        mem_nullIdeal_iff.mp hF_mem, map_zero]

/-- **Proposition `Null ideal` (`arXiv:2602.04576`, Section 2)**: Let $\widehat{\mathscr{O}}$ be a
local principal ideal ring with maximal ideal $\mathfrak{m}$ and residue field $k$, and let
$A \in \mathrm{M}_n(\widehat{\mathscr{O}})$. If $F(t) \in N_A^{\widehat{\mathscr{O}}}$ is monic
with $\deg(\overline{F}(t)) = \deg(\mathrm{Min}_{k,\overline{A}}(t))$, then for every
$i \in \mathbb{N}$, $N_{A_{i+1}}^{\mathscr{O}_{i+1}} = \langle F_{i+1}(t) \rangle$. -/
theorem proposition_nullIdeal (O : Type*) [CommRing O] [IsLocalRing O] [IsPrincipalIdealRing O]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) O) (F : Polynomial O) (hF_monic : F.Monic)
    (hF_mem : F ∈ nullIdeal A) (hF_deg : (residuePoly O F).natDegree =
      (minpoly (ResidueField O) (residueMatrix O n A)).natDegree) :
    ∀ i : ℕ, nullIdeal (levelMatrix O n (i + 1) A) = Ideal.span {levelPoly O (i + 1) F} :=
  nullIdeal_levelMatrix_eq_span_of_deg_eq_minpoly O A F hF_monic hF_mem hF_deg

/-- **Corollary `char poly and null ideal` (`arXiv:2602.04576`, Section 2)**: If
$A \in \mathrm{M}_n(\widehat{\mathscr{O}})$ is cyclic, then Proposition `Null ideal` holds with
$F(t) = \chi(A)(t)$, and for every $j \in \mathbb{N}$, $\chi(A_{j+1})(t)$ generates
$N_{A_{j+1}}^{\mathscr{O}_{j+1}}$ and is the unique monic annihilating polynomial of $A_{j+1}$ of
minimal degree over $\mathscr{O}_{j+1}$. -/
theorem corollary_charpoly_and_nullIdeal (O : Type*) [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] {n : ℕ} (A : Matrix (Fin n) (Fin n) O)
    (hA_cyc : IsCyclicMatrix A) :
    (∀ i : ℕ, nullIdeal (levelMatrix O n (i + 1) A) =
      Ideal.span {levelPoly O (i + 1) A.charpoly}) ∧
    (∀ j : ℕ, ∀ H : Polynomial (levelRing O (j + 1)), H.Monic →
      H ∈ nullIdeal (levelMatrix O n (j + 1) A) →
      H.natDegree ≤ (levelMatrix O n (j + 1) A).charpoly.natDegree →
      H = (levelMatrix O n (j + 1) A).charpoly) := by
  have hbar_cyc : IsCyclicMatrix (residueMatrix O n A) :=
    (isCyclicMatrix_residueMatrix_iff O n A).mpr hA_cyc
  have hchar_bar : residuePoly O A.charpoly = (residueMatrix O n A).charpoly :=
    (A.charpoly_map (residue O)).symm
  have hdeg : (residuePoly O A.charpoly).natDegree =
      (minpoly (ResidueField O) (residueMatrix O n A)).natDegree := by
    rw [hchar_bar, minpoly_eq_charpoly_of_isCyclic hbar_cyc]
  have hnull := proposition_nullIdeal O A A.charpoly (Matrix.charpoly_monic A)
    (mem_nullIdeal_iff.mpr (Matrix.aeval_self_charpoly A)) hdeg
  refine ⟨hnull, fun j H hH_monic hH_mem hH_deg ↦ ?_⟩
  have hchar_level : levelPoly O (j + 1) A.charpoly = (levelMatrix O n (j + 1) A).charpoly :=
    (A.charpoly_map (levelProj O (j + 1))).symm
  have hj := hnull j
  rw [hchar_level] at hj
  rw [hj, Ideal.mem_span_singleton] at hH_mem
  obtain ⟨P, rfl⟩ := hH_mem
  have hχ_monic : (levelMatrix O n (j + 1) A).charpoly.Monic := Matrix.charpoly_monic _
  have : Nontrivial (levelRing O (j + 1)) := instNontrivialLevelRingSucc O j
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hH_monic
    have h10 : (1 : levelRing O (j + 1)) = 0 := by
      simpa using hH_monic.leadingCoeff
    exact one_ne_zero h10
  have hdeg_add : ((levelMatrix O n (j + 1) A).charpoly * P).natDegree =
      (levelMatrix O n (j + 1) A).charpoly.natDegree + P.natDegree := by
    rw [Polynomial.natDegree_mul' (by
      rw [hχ_monic.leadingCoeff, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0)]
  have hP_deg0 : P.natDegree = 0 := by omega
  have hP_eq_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
  have hP_lead : P.leadingCoeff = 1 := by
    have hmul_lead : ((levelMatrix O n (j + 1) A).charpoly * P).leadingCoeff =
        (levelMatrix O n (j + 1) A).charpoly.leadingCoeff * P.leadingCoeff :=
      Polynomial.leadingCoeff_mul' (by
        rw [hχ_monic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hP0)
    rw [hH_monic.leadingCoeff, hχ_monic.leadingCoeff, one_mul] at hmul_lead
    exact hmul_lead.symm
  have hP1 : P = 1 := by
    rw [hP_eq_C]
    have hc0 : P.coeff 0 = 1 := by
      rw [← Polynomial.coeff_natDegree, hP_deg0] at hP_lead
      exact hP_lead
    rw [hc0, map_one]
  rw [hP1, mul_one]

end NullIdealProp

end Papers.arxiv_2602_04576
