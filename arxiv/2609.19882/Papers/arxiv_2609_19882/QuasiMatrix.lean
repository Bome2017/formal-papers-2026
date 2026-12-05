module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_19882.DyadicColFinite
public import Papers.arxiv_2609_19882.FineMatrix
public import Papers.arxiv_2609_19882.QuasiTFine

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Quasinilpotent Matrices and Generalized Quasi $t$-Fine Matrix Rings

Completion of Section 3 of Mai Hoang Bien, Peter Vassilev Danchev, and Mojtaba Ramezan-Nassab,
*Generalized $t$-Fine and Quasi $t$-Fine Rings* (`arXiv:2609.19882`), proved in Lean with standard
axioms:
1. Full connection of the recursive dyadic column-finite subring $S \le \mathrm{M}_{\mathrm{cf}}(F)$
   over a locally finite field $F$ to `IsQuasiTFineRing S`, `IsGeneralizedQuasiTFineRing S`, and
   strict inclusion $\mathrm{J}(S) \subsetneqq \mathcal{Q}(S)$.
2. Maximal-ideal characterization of quasinilpotent matrices over a commutative ring $R$:
   $A \in \mathcal{Q}(\mathbb{M}_n(R))$ iff $\overline{A} \in \mathbb{M}_n(R/\mathfrak{m})$
   is nilpotent for every maximal ideal $\mathfrak{m}$ of $R$.
3. Quasinilpotency of block upper-triangular matrices over commutative rings.
4. Matrix-ring preservation for generalized quasi $t$-fine commutative $F$-algebras over fields
   $F$ with $|F| \ge 3$ and $\mathrm{char}(F) > 0$.

## Main declarations

* Dyadic column-finite quasi $t$-fine ring: `isQuasiTFineRing_dyadicBlockSubring`,
  `isGeneralizedQuasiTFineRing_dyadicBlockSubring`, and
  `exists_mem_quasinilpotentSet_notMem_jacobson_dyadicBlockSubring`.
* Quasinilpotent matrices over commutative rings:
  `mem_quasinilpotentSet_matrix_iff_forall_isMaximal`, `fromBlocks_mem_quasinilpotentSet`, and
  `fromBlocks_reindex_mem_quasinilpotentSet`.
* Generalized quasi $t$-fine matrix rings: `isQuasiTFineElement_fromBlocks`,
  `isGeneralizedQuasiTFineRing_matrix_of_commAlgebra`, and
  `forall_isGeneralizedQuasiTFineRing_matrix_iff`.

## Source correspondence

In `Generalized_t-Fine_Rings__final.tex`: Section 3, covering the strict inclusion
$\mathrm{J}(S) \subsetneqq \mathcal{Q}(S)$ and
Example 3.4(3) (`\label{ex 33}`, lines 880 and 938–967), Lemma 3.5 (`\label{lem:max}`, lines
971–1016), Lemma 3.6 (`\label{quasi matrix}`, lines 1020–1046), and Proposition 3.8
(`\label{matrix3}`, lines 1058–1063).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19882

open scoped Polynomial

/-! ### 1. Dyadic column-finite subring as a quasi $t$-fine ring -/

section DyadicQuasiTFine

/-- Over any locally finite field $F$, the recursive dyadic column-finite matrix subring
`dyadicBlockSubring F` is a quasi $t$-fine ring. -/
theorem isQuasiTFineRing_dyadicBlockSubring (F : Type*) [Field F] [IsLocallyFiniteField F] :
    IsQuasiTFineRing (dyadicBlockSubring F) := by
  have : IsFineRing (dyadicBlockSubring F) := isFineRing_dyadicBlockSubring F
  refine isQuasiTFineRing_iff.mpr ⟨inferInstance, fun A hA ↦ ?_⟩
  obtain ⟨u, hu, Q, hQ, huQ⟩ := exists_torsionUnit_add_commute_isUnit_dyadicBlockSubring F hA
  exact isQuasiTFineElement_iff.mpr ⟨u, hu, Q, mem_quasinilpotentSet_iff.mpr hQ, huQ⟩

/-- Over any locally finite field $F$, `dyadicBlockSubring F` is a generalized quasi $t$-fine ring
with $\mathrm{J}(S) = 0$. -/
theorem isGeneralizedQuasiTFineRing_dyadicBlockSubring (F : Type*) [Field F]
    [IsLocallyFiniteField F] : IsGeneralizedQuasiTFineRing (dyadicBlockSubring F) := by
  have : IsQuasiTFineRing (dyadicBlockSubring F) := isQuasiTFineRing_dyadicBlockSubring F
  infer_instance

/-- Over any field $F$, $\mathrm{J}(\mathrm{dyadicBlockSubring}\;F) \subsetneqq
\mathcal{Q}(\mathrm{dyadicBlockSubring}\;F)$. -/
theorem exists_mem_quasinilpotentSet_notMem_jacobson_dyadicBlockSubring (F : Type*) [Field F] :
    ∃ Q : dyadicBlockSubring F,
      Q ∈ quasinilpotentSet (dyadicBlockSubring F) ∧ Q ∉ Ring.jacobson (dyadicBlockSubring F) := by
  obtain ⟨Q, hQ_ne, hQ_nil⟩ := exists_ne_zero_nilpotent_dyadicBlockSubring F
  refine ⟨Q, nilpotent_mem_quasinilpotentSet hQ_nil, fun hQJ ↦ hQ_ne ?_⟩
  rwa [jacobson_dyadicBlockSubring_eq_bot F, Ideal.mem_bot] at hQJ

end DyadicQuasiTFine

/-! ### 2. Quasinilpotent matrices over commutative rings -/

section QuasinilpotentMatrices

private lemma exists_X_pow_mul_eval_zero_ne_zero {F : Type*} [Field F] :
    ∀ (d : ℕ) (p : F[X]), p ≠ 0 → p.natDegree ≤ d →
      ∃ (k : ℕ) (f : F[X]), p = Polynomial.X ^ k * f ∧ f.eval 0 ≠ 0
  | 0, p, hp0, hdeg =>
    ⟨0, p, by simp, fun hev ↦ hp0 <| by
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
      simpa using hev⟩
  | d + 1, p, hp0, hdeg => by
    by_cases h0 : p.eval 0 = 0
    · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      rw [map_zero, sub_zero] at hq
      subst hq
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hp0
      have hq_deg : q.natDegree ≤ d := by
        have hmul_deg := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := F)) hq0
        rw [Polynomial.natDegree_X] at hmul_deg
        omega
      obtain ⟨k, f, hqf, hf0⟩ := exists_X_pow_mul_eval_zero_ne_zero d q hq0 hq_deg
      refine ⟨k + 1, f, ?_, hf0⟩
      rw [hqf, pow_succ', mul_assoc]
    · exact ⟨0, p, by simp, h0⟩

private lemma exists_bezout_X_of_eval_zero_ne_zero {F : Type*} [Field F] (f : F[X])
    (hf0 : f.eval 0 ≠ 0) : ∃ g h : F[X], f * g + Polynomial.X * h = 1 := by
  let c : F := f.coeff 0
  have hc0 : c ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hf0
    exact hf0
  refine ⟨Polynomial.C c⁻¹, -Polynomial.divX f * Polynomial.C c⁻¹, ?_⟩
  have hsplit : Polynomial.X * Polynomial.divX f + Polynomial.C c = f :=
    Polynomial.X_mul_divX_add f
  calc f * Polynomial.C c⁻¹ + Polynomial.X * (-Polynomial.divX f * Polynomial.C c⁻¹)
      = (f - Polynomial.X * Polynomial.divX f) * Polynomial.C c⁻¹ := by ring
    _ = Polynomial.C c * Polynomial.C c⁻¹ := by rw [sub_eq_of_eq_add' hsplit.symm]
    _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]

private lemma ringHom_mapMatrix_aeval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    φ.mapMatrix (Polynomial.aeval A p) =
      Polynomial.aeval (φ.mapMatrix A) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow]
    congr 1
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite φ]

private lemma commute_aeval_self {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a : A) (p : R[X]) : Commute (Polynomial.aeval a p) a := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add]; exact ihp.add_left ihq
  | monomial k r =>
    rw [Polynomial.aeval_monomial]
    exact Commute.mul_left (Algebra.commutes r a) (Commute.self_pow a k).symm

/-- Over a commutative ring $R$, a matrix $A \in \mathbb{M}_n(R)$ is quasinilpotent if and only
if its reduction $\overline{A} \in \mathbb{M}_n(R / \mathfrak{m})$ is nilpotent for every maximal
ideal $\mathfrak{m}$ of $R$. -/
theorem mem_quasinilpotentSet_matrix_iff_forall_isMaximal {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A ∈ quasinilpotentSet (Matrix (Fin n) (Fin n) R) ↔
      ∀ m : Ideal R, m.IsMaximal → IsNilpotent (A.map (Ideal.Quotient.mk m)) := by
  refine ⟨fun hA m hm ↦ ?_, fun hnil ↦ ?_⟩
  · by_contra hnot_nil
    let _ : Field (R ⧸ m) := @Ideal.Quotient.field R _ m hm
    let F := R ⧸ m
    let π : R →+* F := Ideal.Quotient.mk m
    let Abar : Matrix (Fin n) (Fin n) F := A.map π
    have halg : IsIntegral F Abar := Algebra.IsIntegral.isIntegral Abar
    let p : F[X] := minpoly F Abar
    have hp0 : p ≠ 0 := minpoly.ne_zero halg
    obtain ⟨k, f, hpf, hf0⟩ :=
      exists_X_pow_mul_eval_zero_ne_zero (F := F) p.natDegree p hp0 le_rfl
    obtain ⟨g, h, hbez⟩ := exists_bezout_X_of_eval_zero_ne_zero f hf0
    obtain ⟨h₁, hh₁⟩ := Polynomial.map_surjective π Ideal.Quotient.mk_surjective h
    let X₀ : Matrix (Fin n) (Fin n) R := Polynomial.aeval A h₁
    have hunitR : IsUnit (1 - X₀ * A) :=
      mem_quasinilpotentSet_iff.mp hA X₀ (commute_aeval_self A h₁)
    have hunitF : IsUnit (1 - Polynomial.aeval Abar h * Abar) := by
      have hmap := hunitR.map π.mapMatrix
      have haev : π.mapMatrix X₀ = Polynomial.aeval Abar h := by
        simpa [X₀, Abar, hh₁] using ringHom_mapMatrix_aeval π A h₁
      simpa [map_sub, map_one, map_mul, haev, Abar] using hmap
    have hev_bez : Polynomial.aeval Abar f * Polynomial.aeval Abar g +
        Abar * Polynomial.aeval Abar h = 1 := by
      have h1 := congrArg (Polynomial.aeval Abar) hbez
      simpa [map_add, map_mul, map_one, Polynomial.aeval_X] using h1
    have h1_sub_eq : 1 - Polynomial.aeval Abar h * Abar =
        Polynomial.aeval Abar f * Polynomial.aeval Abar g := by
      rw [(commute_aeval_self Abar h).eq]
      exact sub_eq_of_eq_add hev_bez.symm
    have hAk0 : Abar ^ k = 0 := by
      have hpA : Polynomial.aeval Abar p = 0 := minpoly.aeval F Abar
      rw [hpf, map_mul, map_pow, Polynomial.aeval_X] at hpA
      have hmul0 : Abar ^ k * (1 - Polynomial.aeval Abar h * Abar) = 0 := by
        rw [h1_sub_eq, ← mul_assoc, hpA, zero_mul]
      obtain ⟨u, hu⟩ := hunitF
      rw [← hu] at hmul0
      have hcancel := congrArg
        (fun M : Matrix (Fin n) (Fin n) F ↦ M * ((u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : _)) hmul0
      simpa [mul_assoc] using hcancel
    exact hnot_nil ⟨k, hAk0⟩
  · refine mem_quasinilpotentSet_iff.mpr fun X hcomm ↦ ?_
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hnot_unit
    have hne_top : Ideal.span {(1 - X * A).det} ≠ ⊤ :=
      fun htop ↦ hnot_unit (Ideal.span_singleton_eq_top.mp htop)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(1 - X * A).det}) hne_top
    let _ : m.IsMaximal := hm
    let π : R →+* R ⧸ m := Ideal.Quotient.mk m
    have hdet0 : π (1 - X * A).det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl))
    have hAbar_nil : IsNilpotent (π.mapMatrix A) := hnil m hm
    have hcomm_bar : Commute (π.mapMatrix X) (π.mapMatrix A) := hcomm.map π.mapMatrix
    have hunit_bar : IsUnit (1 - π.mapMatrix X * π.mapMatrix A) := by
      simpa [sub_eq_add_neg] using (hcomm_bar.isNilpotent_mul_left hAbar_nil).neg.isUnit_one_add
    have hdet_unit : IsUnit (π.mapMatrix (1 - X * A)).det := by
      simpa [map_sub, map_one, map_mul] using (Matrix.isUnit_iff_isUnit_det _).mp hunit_bar
    have hdet_eq : (π.mapMatrix (1 - X * A)).det = π (1 - X * A).det := by
      simpa using (RingHom.map_det π (1 - X * A)).symm
    rw [hdet_eq, hdet0] at hdet_unit
    exact not_isUnit_zero hdet_unit

/-- Over a commutative ring $R$, a block upper-triangular matrix
$\begin{pmatrix} B & C \\ 0 & D \end{pmatrix}$ with $B \in \mathcal{Q}(\mathbb{M}_r(R))$ and
$D \in \mathcal{Q}(\mathbb{M}_s(R))$ is quasinilpotent in $\mathbb{M}_{r+s}(R)$. -/
theorem fromBlocks_mem_quasinilpotentSet {R : Type*} [CommRing R] {r s : ℕ}
    {B : Matrix (Fin r) (Fin r) R} (C : Matrix (Fin r) (Fin s) R)
    {D : Matrix (Fin s) (Fin s) R}
    (hB : B ∈ quasinilpotentSet (Matrix (Fin r) (Fin r) R))
    (hD : D ∈ quasinilpotentSet (Matrix (Fin s) (Fin s) R)) :
    Matrix.fromBlocks B C 0 D ∈ quasinilpotentSet (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R) := by
  let e : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R ≃+* Matrix (Fin (r + s)) (Fin (r + s)) R :=
    Matrix.reindexRingEquiv R finSumFinEquiv
  refine (RingEquiv.mem_quasinilpotentSet_iff e).mp ?_
  refine (mem_quasinilpotentSet_matrix_iff_forall_isMaximal _).mpr fun m hm ↦ ?_
  have hB_nil : IsNilpotent (B.map (Ideal.Quotient.mk m)) :=
    (mem_quasinilpotentSet_matrix_iff_forall_isMaximal B).mp hB m hm
  have hD_nil : IsNilpotent (D.map (Ideal.Quotient.mk m)) :=
    (mem_quasinilpotentSet_matrix_iff_forall_isMaximal D).mp hD m hm
  have hblock_nil : IsNilpotent
      (Matrix.fromBlocks (B.map (Ideal.Quotient.mk m)) (C.map (Ideal.Quotient.mk m)) 0
        (D.map (Ideal.Quotient.mk m))) :=
    isNilpotent_fromBlocks_upper (C.map (Ideal.Quotient.mk m)) hB_nil hD_nil
  let e' : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) (R ⧸ m) ≃+*
      Matrix (Fin (r + s)) (Fin (r + s)) (R ⧸ m) :=
    Matrix.reindexRingEquiv (R ⧸ m) finSumFinEquiv
  have hmap_eq : (e (Matrix.fromBlocks B C 0 D)).map (Ideal.Quotient.mk m) =
      e' (Matrix.fromBlocks (B.map (Ideal.Quotient.mk m)) (C.map (Ideal.Quotient.mk m)) 0
        (D.map (Ideal.Quotient.mk m))) := by
    ext i j
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [e, e', Matrix.fromBlocks, hi, hj]
  rw [hmap_eq]
  exact hblock_nil.map e'.toRingHom

/-- Reindexed form of `fromBlocks_mem_quasinilpotentSet` on `Matrix (Fin n) (Fin n) R` when
$r + s = n$. -/
theorem fromBlocks_reindex_mem_quasinilpotentSet {R : Type*} [CommRing R] {r s n : ℕ}
    (hrs : r + s = n) {B : Matrix (Fin r) (Fin r) R} (C : Matrix (Fin r) (Fin s) R)
    {D : Matrix (Fin s) (Fin s) R}
    (hB : B ∈ quasinilpotentSet (Matrix (Fin r) (Fin r) R))
    (hD : D ∈ quasinilpotentSet (Matrix (Fin s) (Fin s) R)) :
    Matrix.reindexRingEquiv R (finSumFinEquiv.trans (finCongr hrs))
      (Matrix.fromBlocks B C 0 D) ∈ quasinilpotentSet (Matrix (Fin n) (Fin n) R) :=
  (RingEquiv.mem_quasinilpotentSet_iff
    (Matrix.reindexRingEquiv R (finSumFinEquiv.trans (finCongr hrs)))).mpr
    (fromBlocks_mem_quasinilpotentSet C hB hD)

end QuasinilpotentMatrices

/-! ### 3. Generalized quasi $t$-fine matrix rings over commutative $F$-algebras -/

section GeneralizedQuasiTFineMatrixAlgebra

/-- Over a commutative ring $R$ of positive characteristic, if the diagonal blocks $B, E$ of a
$2 \times 2$ block matrix are quasi-$t$-fine elements, then
$\begin{pmatrix} B & C \\ D & E \end{pmatrix}$ is a quasi-$t$-fine element for any off-diagonal
blocks $C, D$. -/
theorem isQuasiTFineElement_fromBlocks {R : Type*} [CommRing R] {m k : ℕ}
    (hchar : 0 < ringChar R)
    {B : Matrix (Fin m) (Fin m) R} {E : Matrix (Fin k) (Fin k) R}
    (C : Matrix (Fin m) (Fin k) R) (D : Matrix (Fin k) (Fin m) R)
    (hB : IsQuasiTFineElement B) (hE : IsQuasiTFineElement E) :
    IsQuasiTFineElement (Matrix.fromBlocks B C D E) := by
  obtain ⟨UB, hUB, QB, hQB, hB_eq⟩ := isQuasiTFineElement_iff.mp hB
  obtain ⟨UE, hUE, QE, hQE, hE_eq⟩ := isQuasiTFineElement_iff.mp hE
  obtain ⟨U, hU_fin, hU_val⟩ := isOfFinOrder_fromBlocks_lower hchar UB UE D hUB hUE
  refine isQuasiTFineElement_iff.mpr
    ⟨U, hU_fin, Matrix.fromBlocks QB C 0 QE, fromBlocks_mem_quasinilpotentSet C hQB hQE, ?_⟩
  rw [hU_val, Matrix.fromBlocks_add, hB_eq, hE_eq, zero_add, add_zero]

private def matrixFinOneRingEquivQ (R : Type*) [Ring R] : Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun A := A 0 0
  invFun r := Matrix.of fun _ _ ↦ r
  left_inv A := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  right_inv _ := rfl
  map_mul' A B := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

private lemma nontrivial_matrix_of_posQ {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    Nontrivial (Matrix (Fin n) (Fin n) R) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) (by simpa using congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩)⟩⟩

private def conjMatrixRingEquivQ {R : Type*} [Ring R] {n : ℕ}
    (W : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin n) (Fin n) R where
  toFun A := (W : Matrix (Fin n) (Fin n) R) * A * ((W⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : _)
  invFun A := ((W⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : _) * A * (W : Matrix (Fin n) (Fin n) R)
  left_inv A := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]
  map_mul' A B := by simp [mul_assoc]
  map_add' A B := by simp [mul_add, add_mul]

private lemma conj_transvectionUnit_eqQ {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquivQ (transvectionUnit i j hij α) A =
      A + Matrix.single i j α * A + A * Matrix.single i j (-α) +
        Matrix.single i j (α * A j i * (-α)) := by
  change (1 + Matrix.single i j α) * A * (1 + Matrix.single i j (-α)) = _
  rw [add_mul, one_mul, mul_add, mul_one, add_mul, Matrix.single_mul_mul_single]; abel

private lemma conj_transvectionUnit_apply_leftQ {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquivQ (transvectionUnit i j hij α) A i i = A i i + α * A j i := by
  rw [conj_transvectionUnit_eqQ]; simp [hij, hij.symm]

private lemma conj_transvectionUnit_apply_rightQ {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (α : R) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquivQ (transvectionUnit i j hij α) A j j = A j j - A j i * α := by
  rw [conj_transvectionUnit_eqQ]; simp [hij, hij.symm, sub_eq_add_neg]

private lemma conj_transvectionUnit_one_apply_sameQ {R : Type*} [Ring R] {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) (A : Matrix (Fin n) (Fin n) R) :
    conjMatrixRingEquivQ (transvectionUnit i j hij (1 : R)) A i j =
      A j j - A i i + A i j - A j i := by
  rw [conj_transvectionUnit_eqQ]
  simp only [Matrix.add_apply, Matrix.single_mul_apply_same, one_mul,
    Matrix.mul_single_apply_same, mul_neg, mul_one, Matrix.single_apply_same]
  abel

private lemma isQuasiTFineElement_of_diag_split {R : Type*} [CommRing R] (hchar : 0 < ringChar R)
    {n : ℕ} (S : Set R)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∈ S) → IsQuasiTFineElement B)
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (hij : i < j)
    (hi : A i i ∈ S) (hj : A j j ∈ S) : IsQuasiTFineElement A := by
  let m : ℕ := i.1 + 1
  let k : ℕ := n - m
  have hm_lt : m < n := by have := j.2; have : i.1 < j.1 := hij; omega
  have hmk : m + k = n := by omega
  let eqv : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  let e : Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R :=
    Matrix.reindexRingEquiv R eqv.symm
  have hB : ∃ t : Fin m, (e A).toBlocks₁₁ t t ∈ S := by
    refine ⟨⟨i.1, Nat.lt_succ_self i.1⟩, ?_⟩
    have he : eqv (Sum.inl ⟨i.1, Nat.lt_succ_self i.1⟩) = i := Fin.ext (by simp [eqv])
    simpa [e, Matrix.toBlocks₁₁, he] using hi
  have hE : ∃ t : Fin k, (e A).toBlocks₂₂ t t ∈ S := by
    refine ⟨⟨j.1 - m, by have := j.2; omega⟩, ?_⟩
    have he : eqv (Sum.inr ⟨j.1 - m, by have := j.2; omega⟩) = j := by
      have : i.1 < j.1 := hij; exact Fin.ext (by simp [eqv, m]; omega)
    simpa [e, Matrix.toBlocks₂₂, he] using hj
  refine (RingEquiv.isQuasiTFineElement_iff e).mp ?_
  rw [← Matrix.fromBlocks_toBlocks (e A)]
  exact isQuasiTFineElement_fromBlocks hchar (e A).toBlocks₁₂ (e A).toBlocks₂₁
    (ih m (Nat.succ_pos i.1) hm_lt _ hB) (ih k (by omega) (by omega) _ hE)

private lemma isQuasiTFineElement_of_subcase_2_1 {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (hchar : 0 < ringChar R) {x₀ : F} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {n : ℕ} (hn2 : 2 ≤ n)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∉ Ring.jacobson R) → IsQuasiTFineElement B)
    {A : Matrix (Fin n) (Fin n) R}
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ Ring.jacobson R)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ ∉ Ring.jacobson R) : IsQuasiTFineElement A := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
  have hsub : IsUnit ((1 : R) - algebraMap F R x₀) := by
    simpa using (IsUnit.mk0 (1 - x₀) (sub_ne_zero.mpr hx₀1.symm)).map (algebraMap F R)
  obtain ⟨c, hc_unit, hc_notJ⟩ :
      ∃ c : R, IsUnit c ∧ A i0 i0 + c * A i1 i0 ∉ Ring.jacobson R := by
    rcases notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub hsub (A i0 i0) h10 with h1 | h2
    · exact ⟨1, isUnit_one, h1⟩
    · exact ⟨algebraMap F R x₀, (IsUnit.mk0 x₀ hx₀0).map (algebraMap F R), h2⟩
  let φ := conjMatrixRingEquivQ (transvectionUnit i0 i1 hi01.ne c)
  have hφ0 : φ A i0 i0 ∉ Ring.jacobson R := by
    simpa [φ, conj_transvectionUnit_apply_leftQ] using hc_notJ
  have hφ1 : φ A i1 i1 ∉ Ring.jacobson R := by
    rw [show φ A i1 i1 = A i1 i1 - A i1 i0 * c from
      conj_transvectionUnit_apply_rightQ i0 i1 hi01.ne c A]
    intro hmem; obtain ⟨u, rfl⟩ := hc_unit
    have hmulJ : A i1 i0 * (u : R) ∈ Ring.jacobson R := by
      simpa [i1] using (Ring.jacobson R).sub_mem h11 hmem
    have h10J := (Ring.jacobson R).mul_mem_right ((u⁻¹ : Rˣ) : R) hmulJ
    rw [mul_assoc, Units.mul_inv, mul_one] at h10J; exact h10 h10J
  exact (RingEquiv.isQuasiTFineElement_iff φ).mp
    (isQuasiTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih hi01 hφ0 hφ1)

private lemma isQuasiTFineElement_of_subcase_2_2 {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (hchar : 0 < ringChar R) {x₀ : F} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) {n : ℕ} (hn2 : 2 ≤ n)
    (ih : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
      (∃ t : Fin m, B t t ∉ Ring.jacobson R) → IsQuasiTFineElement B)
    {A : Matrix (Fin n) (Fin n) R}
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ Ring.jacobson R)
    (h01 : A ⟨0, by omega⟩ ⟨1, by omega⟩ ∉ Ring.jacobson R) : IsQuasiTFineElement A := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
  have hsub : IsUnit ((-1 : R) - -(algebraMap F R x₀)) := by
    have heq : (-1 : R) - -(algebraMap F R x₀) = algebraMap F R (x₀ - 1) := by simp; abel
    exact heq ▸ (IsUnit.mk0 (x₀ - 1) (sub_ne_zero.mpr hx₀1)).map (algebraMap F R)
  obtain ⟨y, hy0, hc_notJ⟩ :
      ∃ y : F, y ≠ 0 ∧ A i0 i0 - A i0 i1 * algebraMap F R y ∉ Ring.jacobson R := by
    rcases notMem_jacobson_add_mul_or_add_mul_of_isUnit_sub hsub (A i0 i0) h01 with h1 | h2
    · exact ⟨1, one_ne_zero, by simpa [sub_eq_add_neg] using h1⟩
    · refine ⟨x₀, hx₀0, ?_⟩
      rw [← Algebra.commutes x₀ (A i0 i1)]; simpa [sub_eq_add_neg, neg_mul] using h2
  let c : R := algebraMap F R y
  let φ := conjMatrixRingEquivQ (transvectionUnit i1 i0 hi01.ne' c)
  have hφ0 : φ A i0 i0 ∉ Ring.jacobson R := by
    simpa [φ, c, conj_transvectionUnit_apply_rightQ] using hc_notJ
  have hφ1 : φ A i1 i1 ∉ Ring.jacobson R := by
    rw [show φ A i1 i1 = A i1 i1 + c * A i0 i1 from
      conj_transvectionUnit_apply_leftQ i1 i0 hi01.ne' c A]
    intro hmem; obtain ⟨u, hu⟩ : IsUnit c := (IsUnit.mk0 y hy0).map (algebraMap F R)
    have hmulJ : c * A i0 i1 ∈ Ring.jacobson R := by
      simpa [i1] using (Ring.jacobson R).sub_mem hmem h11
    have h01J := (Ring.jacobson R).mul_mem_left ((u⁻¹ : Rˣ) : R) (hu ▸ hmulJ)
    rw [← mul_assoc, Units.inv_mul, one_mul] at h01J; exact h01 h01J
  exact (RingEquiv.isQuasiTFineElement_iff φ).mp
    (isQuasiTFineElement_of_diag_split hchar {r | r ∉ Ring.jacobson R} ih hi01 hφ0 hφ1)

/-- Let $F$ be a field with $|F| \ge 3$ and $\mathrm{char}(F) > 0$, and let $R$ be a generalized
quasi $t$-fine commutative $F$-algebra. Then for every positive integer $n$, the matrix ring
$\mathbb{M}_n(R)$ is also generalized quasi $t$-fine. -/
theorem isGeneralizedQuasiTFineRing_matrix_of_commAlgebra {F R : Type*} [Field F] [CommRing R]
    [Algebra F R] [IsGeneralizedQuasiTFineRing R] (hF : 3 ≤ ENat.card F)
    (hcharF : 0 < ringChar F) {n : ℕ} (hn : 0 < n) :
    IsGeneralizedQuasiTFineRing (Matrix (Fin n) (Fin n) R) := by
  have : Nontrivial R := inferInstance
  have hcharR : 0 < ringChar R := by
    have hcast : ((ringChar F : ℕ) : R) = 0 := by
      rw [← map_natCast (algebraMap F R), ringChar.Nat.cast_ringChar, map_zero]
    exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hcharF.ne' ((ringChar.spec R _).mp hcast))
  obtain ⟨x₀, hx₀0, hx₀1⟩ := ENat.exists_ne_ne_of_three_le hF (0 : F) (1 : F)
  induction n using Nat.strong_induction_on with
  | ind n ih_ring =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1
      exact (RingEquiv.isGeneralizedQuasiTFineRing_iff (matrixFinOneRingEquivQ R)).mpr inferInstance
    · refine isGeneralizedQuasiTFineRing_iff.mpr ⟨nontrivial_matrix_of_posQ hn, fun A hAJ ↦ ?_⟩
      have ih_elem : ∀ m : ℕ, 0 < m → m < n → ∀ B : Matrix (Fin m) (Fin m) R,
          (∃ t : Fin m, B t t ∉ Ring.jacobson R) → IsQuasiTFineElement B :=
        fun m hm_pos hm_lt B hB ↦ by
          obtain ⟨t, ht⟩ := hB
          exact ((isGeneralizedQuasiTFineRing_iff.mp (ih_ring m hm_lt hm_pos)).2 B) fun hBJ ↦
            ht (mem_jacobson_matrix_iff.mp hBJ t t)
      by_cases h_all : ∀ i : Fin n, A i i ∈ Ring.jacobson R
      · obtain ⟨i, j, hij_notJ⟩ : ∃ i j : Fin n, A i j ∉ Ring.jacobson R := by
          by_contra! hmem; exact hAJ (mem_jacobson_matrix_iff.mpr hmem)
        have hij : i ≠ j := fun h ↦ hij_notJ (h ▸ h_all i)
        let φ := conjMatrixRingEquivQ (transvectionUnit j i hij.symm (1 : R))
        have hφj : φ A j j ∉ Ring.jacobson R := by
          rw [show φ A j j = A j j + 1 * A i j from
            conj_transvectionUnit_apply_leftQ j i hij.symm (1 : R) A, one_mul]
          exact fun hmem ↦ hij_notJ (by simpa using (Ring.jacobson R).sub_mem hmem (h_all j))
        have hφi : φ A i i ∉ Ring.jacobson R := by
          rw [show φ A i i = A i i - A i j * 1 from
            conj_transvectionUnit_apply_rightQ j i hij.symm (1 : R) A, mul_one]
          exact fun hmem ↦ hij_notJ (by simpa using (Ring.jacobson R).sub_mem (h_all i) hmem)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (RingEquiv.isQuasiTFineElement_iff φ).mp
            (isQuasiTFineElement_of_diag_split hcharR {r | r ∉ Ring.jacobson R} ih_elem hlt hφi hφj)
        · exact (RingEquiv.isQuasiTFineElement_iff φ).mp
            (isQuasiTFineElement_of_diag_split hcharR {r | r ∉ Ring.jacobson R} ih_elem hgt hφj hφi)
      · push Not at h_all; obtain ⟨i₀, hi₀⟩ := h_all
        by_cases h_two : ∃ j : Fin n, j ≠ i₀ ∧ A j j ∉ Ring.jacobson R
        · obtain ⟨j, hji₀, hj⟩ := h_two
          rcases lt_or_gt_of_ne hji₀ with hlt | hgt
          · exact isQuasiTFineElement_of_diag_split hcharR {r | r ∉ Ring.jacobson R} ih_elem
              hlt hj hi₀
          · exact isQuasiTFineElement_of_diag_split hcharR {r | r ∉ Ring.jacobson R} ih_elem
              hgt hi₀ hj
        · push Not at h_two
          let i0 : Fin n := ⟨0, by omega⟩
          let i1 : Fin n := ⟨1, by omega⟩
          have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
          let σ := Equiv.swap i0 i₀
          let B : Matrix (Fin n) (Fin n) R := Matrix.reindexRingEquiv R σ A
          suffices hB_fine : IsQuasiTFineElement B from
            (RingEquiv.isQuasiTFineElement_iff (Matrix.reindexRingEquiv R σ)).mp hB_fine
          have hB00 : B i0 i0 ∉ Ring.jacobson R := by simpa [B, σ] using hi₀
          have hBkk : ∀ k : Fin n, k ≠ i0 → B k k ∈ Ring.jacobson R := fun k hk ↦ by
            have hσk : σ.symm k ≠ i₀ := fun h ↦ hk (by simpa [σ] using congrArg σ h)
            simpa [B] using h_two (σ.symm k) hσk
          have hB11 : B i1 i1 ∈ Ring.jacobson R := hBkk i1 hi01.ne'
          by_cases hB10 : B i1 i0 ∉ Ring.jacobson R
          · exact isQuasiTFineElement_of_subcase_2_1 hcharR hx₀0 hx₀1 hn2 ih_elem hB11 hB10
          · push Not at hB10
            by_cases hB01 : B i0 i1 ∉ Ring.jacobson R
            · exact isQuasiTFineElement_of_subcase_2_2 hcharR hx₀0 hx₀1 hn2 ih_elem hB11 hB01
            · push Not at hB01
              let ψ := conjMatrixRingEquivQ (transvectionUnit i1 i0 hi01.ne' (1 : R))
              have hψ11 : ψ B i1 i1 ∈ Ring.jacobson R := by
                rw [show ψ B i1 i1 = B i1 i1 + 1 * B i0 i1 from
                  conj_transvectionUnit_apply_leftQ i1 i0 hi01.ne' (1 : R) B, one_mul]
                exact (Ring.jacobson R).add_mem hB11 hB01
              have hψ10 : ψ B i1 i0 ∉ Ring.jacobson R := by
                rw [show ψ B i1 i0 = B i0 i0 - B i1 i1 + B i1 i0 - B i0 i1 from
                  conj_transvectionUnit_one_apply_sameQ i1 i0 hi01.ne' B]
                intro hmem
                have hrest : B i1 i1 - B i1 i0 + B i0 i1 ∈ Ring.jacobson R :=
                  (Ring.jacobson R).add_mem ((Ring.jacobson R).sub_mem hB11 hB10) hB01
                exact hB00 (by simpa using (Ring.jacobson R).add_mem hmem hrest)
              exact (RingEquiv.isQuasiTFineElement_iff ψ).mp
                (isQuasiTFineElement_of_subcase_2_1 hcharR hx₀0 hx₀1 hn2 ih_elem hψ11 hψ10)

/-- Let $F$ be a field with $|F| \ge 3$ and $\mathrm{char}(F) > 0$, and let $R$ be a commutative
$F$-algebra. Then $\mathbb{M}_n(R)$ is generalized quasi $t$-fine for every positive integer $n$
if and only if $R$ is generalized quasi $t$-fine. -/
theorem forall_isGeneralizedQuasiTFineRing_matrix_iff {F R : Type*} [Field F] [CommRing R]
    [Algebra F R] (hF : 3 ≤ ENat.card F) (hcharF : 0 < ringChar F) :
    (∀ n : ℕ, 0 < n → IsGeneralizedQuasiTFineRing (Matrix (Fin n) (Fin n) R)) ↔
      IsGeneralizedQuasiTFineRing R := by
  refine ⟨fun h ↦ ?_, fun hR n hn ↦
    isGeneralizedQuasiTFineRing_matrix_of_commAlgebra hF hcharF hn⟩
  have : IsGeneralizedQuasiTFineRing (Matrix (Fin 1) (Fin 1) R) := h 1 Nat.one_pos
  exact (RingEquiv.isGeneralizedQuasiTFineRing_iff (matrixFinOneRingEquivQ R)).mp inferInstance

end GeneralizedQuasiTFineMatrixAlgebra

end Papers.arxiv_2609_19882
