module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Artin's Classification of Nondegenerate Symmetric Bilinear Forms over Finite Fields

Formalization of the finite-field bilinear form classification lemmas (Lemmas 8.10 and 9.3,
citing Artin's *Geometric Algebra*) from Sections 8 and 9 of Abdukhalikov and Verma,
*Quasi-twisted codes and their connection with additive constacyclic codes over finite fields*
(`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

Over a finite field $\mathbb{F}_q$ of odd characteristic, for any non-square $\epsilon \in
\mathbb{F}_q$, every nondegenerate symmetric bilinear form $B$ on a finite-dimensional
$\mathbb{F}_q$-vector space $V$ admits either an orthonormal basis (`IsOrthonormalBasis B w`,
when $\det B$ is a square) or an almost-orthonormal basis (`IsAlmostOrthonormalBasis B w ε`,
when $\det B$ is a non-square).

## Main declarations

* `IsOrthonormalBasis`, `IsAlmostOrthonormalBasis`, `isAlmostOrthonormalBasis_one_iff`,
  `isOrthonormalBasis_iff_toMatrix_eq_one`, `IsOrthonormalBasis.det_toMatrix`,
  `IsAlmostOrthonormalBasis.det_toMatrix`.
* `exists_almostOrthonormalBasis_one_or_nonsquare`,
  `exists_basis_fin_two_orthonormal_or_diag_nonsquare`.

## Source correspondence

* Section 8: Lemma 8.10 (citing Artin 1957).
* Section 9: Lemma 9.3 (citing Artin 1957).
-/

public section

namespace Papers.arxiv_2603_06309
open Module

section Semiring
variable {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- A basis `w : Module.Basis (Fin n) F V` is orthonormal for `B : LinearMap.BilinForm F V` if
`B (w i) (w j) = 1` for `i = j` and `0` for `i ≠ j`. -/
def IsOrthonormalBasis {n : ℕ} (B : LinearMap.BilinForm F V) (w : Module.Basis (Fin n) F V) :
    Prop :=
  ∀ i j : Fin n, B (w i) (w j) = if i = j then 1 else 0

/-- Definitional expansion of `IsOrthonormalBasis`. -/
theorem isOrthonormalBasis_def {n : ℕ} (B : LinearMap.BilinForm F V)
    (w : Module.Basis (Fin n) F V) :
    IsOrthonormalBasis B w = (∀ i j : Fin n, B (w i) (w j) = if i = j then 1 else 0) := by
  rfl

/-- Simp characterization of `IsOrthonormalBasis`. -/
@[simp, grind =]
theorem isOrthonormalBasis_iff {n : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin n) F V} :
    IsOrthonormalBasis B w ↔ ∀ i j : Fin n, B (w i) (w j) = if i = j then 1 else 0 := by
  exact Iff.rfl

/-- A basis `w : Module.Basis (Fin l) F V` is an almost-orthonormal basis with last diagonal entry
`ε` for `B : LinearMap.BilinForm F V` if `w` is pairwise `B`-orthogonal, the first `l - 1` vectors
satisfy `B (w i) (w i) = 1`, and (when `0 < l`) `B (w ⟨l - 1, _⟩) (w ⟨l - 1, _⟩) = ε`. -/
def IsAlmostOrthonormalBasis {l : ℕ} (B : LinearMap.BilinForm F V) (w : Module.Basis (Fin l) F V)
    (ε : F) : Prop :=
  (∀ i j : Fin l, i ≠ j → B (w i) (w j) = 0) ∧
    (∀ i : Fin l, i.1 + 1 < l → B (w i) (w i) = 1) ∧
    (∀ h : 0 < l,
      B (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) = ε)

/-- Definitional expansion of `IsAlmostOrthonormalBasis`. -/
theorem isAlmostOrthonormalBasis_def {l : ℕ} (B : LinearMap.BilinForm F V)
    (w : Module.Basis (Fin l) F V) (ε : F) :
    IsAlmostOrthonormalBasis B w ε = ((∀ i j : Fin l, i ≠ j → B (w i) (w j) = 0) ∧
      (∀ i : Fin l, i.1 + 1 < l → B (w i) (w i) = 1) ∧ (∀ h : 0 < l,
        B (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) = ε)) := by
  rfl

/-- Simp characterization of `IsAlmostOrthonormalBasis`. -/
@[simp, grind =]
theorem isAlmostOrthonormalBasis_iff {l : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin l) F V} {ε : F} :
    IsAlmostOrthonormalBasis B w ε ↔ (∀ i j : Fin l, i ≠ j → B (w i) (w j) = 0) ∧
      (∀ i : Fin l, i.1 + 1 < l → B (w i) (w i) = 1) ∧ (∀ h : 0 < l,
        B (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) (w ⟨l - 1, Nat.sub_lt h zero_lt_one⟩) = ε) := by
  exact Iff.rfl

/-- An almost-orthonormal basis with last entry `1` is precisely an orthonormal basis. -/
theorem isAlmostOrthonormalBasis_one_iff {l : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin l) F V} : IsAlmostOrthonormalBasis B w 1 ↔ IsOrthonormalBasis B w := by
  rw [isAlmostOrthonormalBasis_iff, isOrthonormalBasis_iff]
  refine ⟨fun ⟨horth, hinit, hlast⟩ i j ↦ ?_, fun hw ↦
    ⟨fun i j hij ↦ by rw [hw i j, ite_eq_right hij],
      fun i _ ↦ by rw [hw i i, ite_eq_left rfl], fun h ↦ by rw [hw, ite_eq_left rfl]⟩⟩
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases hi : i.1 + 1 < l
    · exact hinit i hi
    · have hl : 0 < l := Nat.zero_lt_of_lt i.2; have hi_lt : i.1 < l := i.2
      rw [show i = ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ from Fin.ext (by dsimp; omega)]
      exact hlast hl
  · rw [ite_eq_right hij]; exact horth i j hij

/-- Any orthonormal basis is pairwise orthogonal for `B`. -/
theorem IsOrthonormalBasis.iIsOrtho {n : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin n) F V} (hw : IsOrthonormalBasis B w) : B.iIsOrtho w :=
  LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
    rw [isOrthonormalBasis_iff.mp hw i j, ite_eq_right hij]

/-- Any almost-orthonormal basis is pairwise orthogonal for `B`. -/
theorem IsAlmostOrthonormalBasis.iIsOrtho {l : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin l) F V} {ε : F} (hw : IsAlmostOrthonormalBasis B w ε) : B.iIsOrtho w :=
  LinearMap.BilinForm.iIsOrtho_def.mpr (isAlmostOrthonormalBasis_iff.mp hw).1

/-- Reindexing an orthonormal basis along `finCongr` preserves `IsOrthonormalBasis`. -/
theorem IsOrthonormalBasis.reindex_finCongr {n m : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin n) F V} (hw : IsOrthonormalBasis B w) (h : n = m) :
    IsOrthonormalBasis B (w.reindex (finCongr h)) := by
  subst h; simpa using hw

/-- Reindexing an almost-orthonormal basis along `finCongr` preserves `IsAlmostOrthonormalBasis`. -/
theorem IsAlmostOrthonormalBasis.reindex_finCongr {n m : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin n) F V} {ε : F} (hw : IsAlmostOrthonormalBasis B w ε) (h : n = m) :
    IsAlmostOrthonormalBasis B (w.reindex (finCongr h)) ε := by
  subst h; simpa using hw

end Semiring

section Ring
variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- `IsOrthonormalBasis B w` holds if and only if the Gram matrix `B.toMatrix w` is `1`. -/
theorem isOrthonormalBasis_iff_toMatrix_eq_one {n : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin n) F V} : IsOrthonormalBasis B w ↔ B.toMatrix w = 1 :=
  ⟨fun hw ↦ Matrix.ext fun i j ↦ by
    rw [LinearMap.BilinForm.toMatrix_apply, isOrthonormalBasis_iff.mp hw i j, Matrix.one_apply],
   fun hM i j ↦ by
    simpa [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply] using congrArg (fun M ↦ M i j) hM⟩

/-- In an orthonormal basis `w`, the Gram determinant `(B.toMatrix w).det` equals `1`. -/
theorem IsOrthonormalBasis.det_toMatrix {n : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin n) F V} (hw : IsOrthonormalBasis B w) : (B.toMatrix w).det = 1 := by
  rw [isOrthonormalBasis_iff_toMatrix_eq_one.mp hw, Matrix.det_one]

/-- In an almost-orthonormal basis `w` of positive length `0 < l` with last diagonal value `ε`,
the Gram determinant `(B.toMatrix w).det` equals `ε`. -/
theorem IsAlmostOrthonormalBasis.det_toMatrix {l : ℕ} {B : LinearMap.BilinForm F V}
    {w : Module.Basis (Fin l) F V} {ε : F} (hw : IsAlmostOrthonormalBasis B w ε) (hl : 0 < l) :
    (B.toMatrix w).det = ε := by
  rw [LinearMap.BilinForm.iIsOrtho.det_toMatrix hw.iIsOrtho]
  let last : Fin l := ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
  rw [Finset.prod_eq_single last]
  · exact (isAlmostOrthonormalBasis_iff.mp hw).2.2 hl
  · intro i _ hne; have hi_lt : i.1 < l := i.2
    have hne' : i.1 ≠ l - 1 := fun h ↦ hne (Fin.ext h)
    exact (isAlmostOrthonormalBasis_iff.mp hw).2.1 i (by omega)
  · intro hmem; exact absurd (Finset.mem_univ last) hmem

end Ring

private lemma isSquare_div_of_not_isSquare {F : Type*} [Field F] [Finite F] {a b : F}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a / b) := by
  let _ := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by rintro rfl; exact ha .zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hb .zero
  have hchar : ringChar F ≠ 2 := fun h ↦ ha (FiniteField.isSquare_of_char_two h a)
  have hpa : a ^ (Fintype.card F / 2) = -1 := by
    simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one ha
  have hpb : b ^ (Fintype.card F / 2) = -1 := by
    simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hb
  exact (FiniteField.isSquare_iff hchar (div_ne_zero ha0 hb0)).mpr
    (by rw [div_pow, hpa, hpb, div_self (neg_ne_zero.mpr one_ne_zero)])

private lemma not_isSquare_mul_of_isSquare_of_not_isSquare {F : Type*} [Field F] {a b : F}
    (ha : IsSquare a) (ha0 : a ≠ 0) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  obtain ⟨u, rfl⟩ := ha; rintro ⟨s, hs⟩; refine hb ⟨s / u, ?_⟩
  rw [div_mul_div_comm, ← hs, mul_div_cancel_left₀ b ha0]

private lemma exists_orthonormal_or_almostOrthonormalBasis_aux
    {F : Type*} [Field F] [Finite F] [Invertible (2 : F)] {ε : F} (hε : ¬ IsSquare ε) (d : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = d → ∀ (B : LinearMap.BilinForm F V), B.IsSymm → B.Nondegenerate →
      ∃ w : Module.Basis (Fin d) F V,
        IsOrthonormalBasis B w ∨ IsAlmostOrthonormalBasis B w ε := by
  let _ := Fintype.ofFinite F
  induction d with
  | zero =>
    intro V _ _ _ hd B _ _
    exact ⟨Module.finBasisOfFinrankEq F V hd, Or.inl (isOrthonormalBasis_iff.mpr fun i ↦ i.elim0)⟩
  | succ n ih =>
    rcases n with _ | m
    · intro V _ _ _ hd B _ hnd
      let v : Module.Basis (Fin 1) F V := Module.finBasisOfFinrankEq F V hd
      have hv_ortho : B.iIsOrtho v := LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦
        absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij
      have hc0 : B (v 0) (v 0) ≠ 0 := hv_ortho.not_isOrtho_basis_self_of_nondegenerate hnd 0
      by_cases hc : IsSquare (B (v 0) (v 0))
      · obtain ⟨s, hs⟩ := hc
        have hs0 : s ≠ 0 := fun h ↦ hc0 (by rw [hs, h, mul_zero])
        let w := v.unitsSMul fun _ ↦ Units.mk0 s⁻¹ (inv_ne_zero hs0)
        refine ⟨w, Or.inl (isOrthonormalBasis_iff.mpr fun i j ↦ ?_)⟩
        rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left rfl]
        simp only [w, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hs]; field_simp
      · obtain ⟨s, hs⟩ := isSquare_div_of_not_isSquare hε hc
        have hε0 : ε ≠ 0 := by rintro rfl; exact hε .zero
        have hs0 : s ≠ 0 := fun h ↦ div_ne_zero hε0 hc0 (by rw [hs, h, mul_zero])
        let w := v.unitsSMul fun _ ↦ Units.mk0 s hs0
        refine ⟨w, Or.inr (isAlmostOrthonormalBasis_iff.mpr
          ⟨fun i j hij ↦ absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij,
            fun i hi ↦ by have := i.2; omega, fun _ ↦ ?_⟩)⟩
        change B (w 0) (w 0) = ε
        simp only [w, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
        calc s * (s * B (v 0) (v 0)) = (s * s) * B (v 0) (v 0) := by ring
          _ = (ε / B (v 0) (v 0)) * B (v 0) (v 0) := by rw [← hs]
          _ = ε := div_mul_cancel₀ ε hc0
    · intro V _ _ _ hd B hB hnd
      obtain ⟨v₀, hv₀⟩ :=
        LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
      let v : Module.Basis (Fin (m + 2)) F V := v₀.reindex (finCongr hd)
      have hv : B.iIsOrtho v := fun i j hij ↦ by
        simpa only [Function.onFun, v, Basis.reindex_apply] using
          hv₀ ((finCongr hd).symm.injective.ne hij)
      have ha : B (v 0) (v 0) ≠ 0 := hv.not_isOrtho_basis_self_of_nondegenerate hnd 0
      have hb : B (v 1) (v 1) ≠ 0 := hv.not_isOrtho_basis_self_of_nondegenerate hnd 1
      have hv01 : B (v 0) (v 1) = 0 := LinearMap.BilinForm.iIsOrtho_def.mp hv 0 1 Fin.zero_ne_one
      have hv10 : B (v 1) (v 0) = 0 :=
        LinearMap.BilinForm.iIsOrtho_def.mp hv 1 0 Fin.zero_ne_one.symm
      obtain ⟨x, y, hxy⟩ := FiniteField.exists_mul_sq_add_mul_sq_eq
        (Units.mk0 (B (v 0) (v 0)) ha) (Units.mk0 (B (v 1) (v 1)) hb) 1
      simp only [Units.val_mk0] at hxy
      let u : V := x • v 0 + y • v 1
      have hu : B u u = 1 := by
        simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hv01, hv10]; linear_combination hxy
      have hu_ne : B u u ≠ 0 := hu ▸ one_ne_zero
      let W : Submodule F V := B.orthogonal (F ∙ u)
      have hW_nd : (B.restrict W).Nondegenerate :=
        B.nondegenerate_restrict_orthogonal_of_isCompl hB.isRefl hnd
          (B.isCompl_span_singleton_orthogonal hu_ne)
      have hW_dim : Module.finrank F W = m + 1 := by
        have h1 := B.finrank_orthogonal_span_singleton_add_one hu_ne; dsimp only [W]; omega
      obtain ⟨t, ht⟩ := ih W hW_dim (B.restrict W) (hB.restrict W) hW_nd
      have ht_ortho : (B.restrict W).iIsOrtho t :=
        ht.elim IsOrthonormalBasis.iIsOrtho IsAlmostOrthonormalBasis.iIsOrtho
      obtain ⟨w, hw_ortho, hw0, hw_succ⟩ :=
        hB.isRefl.exists_orthogonal_basis_of_orthogonal_span_singleton
          (mem_nonZeroDivisors_of_ne_zero hu_ne) (fun _ ↦ hu_ne.isUnit.dvd) ht_ortho
      refine ⟨w, ?_⟩
      rcases ht with ht_one | ht_eps
      · left; rw [isOrthonormalBasis_iff]; intro i j
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl]; refine Fin.cases (by rw [hw0, hu]) (fun k ↦ ?_) i
          have hk := (isOrthonormalBasis_iff.mp ht_one) k k; rw [ite_eq_left rfl] at hk
          simpa [hw_succ k, LinearMap.BilinForm.restrict_apply] using hk
        · rw [ite_eq_right hij]; exact LinearMap.BilinForm.iIsOrtho_def.mp hw_ortho i j hij
      · right; rw [isAlmostOrthonormalBasis_iff]
        refine ⟨LinearMap.BilinForm.iIsOrtho_def.mp hw_ortho, ?_, fun _ ↦ ?_⟩
        · intro i; refine Fin.cases (fun _ ↦ by rw [hw0, hu]) (fun k hi ↦ ?_) i
          have hk : k.1 + 1 < m + 1 := by rw [Fin.val_succ] at hi; omega
          simpa [hw_succ k, LinearMap.BilinForm.restrict_apply] using
            (isAlmostOrthonormalBasis_iff.mp ht_eps).2.1 k hk
        · have hlast_eq : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) =
              (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).succ := by ext; simp
          rw [hlast_eq, hw_succ]
          exact (isAlmostOrthonormalBasis_iff.mp ht_eps).2.2 (Nat.succ_pos m)

/-- **Artin's classification of nondegenerate symmetric bilinear forms over finite fields of odd
characteristic**. -/
theorem exists_almostOrthonormalBasis_one_or_nonsquare
    {F V : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {ε : F} (hε : ¬ IsSquare ε) :
    ∃ w : Module.Basis (Fin (Module.finrank F V)) F V,
      (IsOrthonormalBasis B w ∧ IsSquare (B.toMatrix (Module.finBasis F V)).det) ∨
        (IsAlmostOrthonormalBasis B w ε ∧ ¬ IsSquare (B.toMatrix (Module.finBasis F V)).det) := by
  obtain ⟨w, hw⟩ :=
    exists_orthonormal_or_almostOrthonormalBasis_aux hε (Module.finrank F V) V rfl B hB hnd
  refine ⟨w, ?_⟩; let b₀ := Module.finBasis F V
  have hM : B.toMatrix b₀ = (w.toMatrix b₀).transpose * B.toMatrix w * w.toMatrix b₀ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    conv_lhs => rw [← w.sum_repr (b₀ i), ← w.sum_repr (b₀ j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ← Basis.toMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      LinearMap.BilinForm.toMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hdet_rel : (B.toMatrix b₀).det = (w.toMatrix b₀).det ^ 2 * (B.toMatrix w).det := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rcases hw with hw_one | hw_eps
  · left; refine ⟨hw_one, ?_⟩; rw [hdet_rel, hw_one.det_toMatrix, mul_one]; exact IsSquare.sq _
  · by_cases hl : 0 < Module.finrank F V
    · right; refine ⟨hw_eps, ?_⟩; rw [hdet_rel, hw_eps.det_toMatrix hl]
      have hu0 : (w.toMatrix b₀).det ≠ 0 := (w.isUnit_det b₀).ne_zero
      exact not_isSquare_mul_of_isSquare_of_not_isSquare (IsSquare.sq _) (pow_ne_zero 2 hu0) hε
    · have hl0 : Module.finrank F V = 0 := Nat.eq_zero_of_not_pos hl
      have hw_one : IsOrthonormalBasis B w :=
        isOrthonormalBasis_iff.mpr fun i ↦ Fin.elim0 (Fin.cast hl0 i)
      left; refine ⟨hw_one, ?_⟩; rw [hdet_rel, hw_one.det_toMatrix, mul_one]; exact IsSquare.sq _

/-- **Two-dimensional Artin classification**. -/
theorem exists_basis_fin_two_orthonormal_or_diag_nonsquare
    {F V : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hd : Module.finrank F V = 2)
    (B : LinearMap.BilinForm F V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {ε : F} (hε : ¬ IsSquare ε) :
    ∃ w : Module.Basis (Fin 2) F V,
      B (w 0) (w 1) = 0 ∧ B (w 1) (w 0) = 0 ∧ B (w 0) (w 0) = 1 ∧
        ((B (w 1) (w 1) = 1 ∧ IsSquare (B.toMatrix (Module.finBasis F V)).det) ∨
          (B (w 1) (w 1) = ε ∧ ¬ IsSquare (B.toMatrix (Module.finBasis F V)).det)) := by
  obtain ⟨w₀, hw₀⟩ := exists_almostOrthonormalBasis_one_or_nonsquare B hB hnd hε
  let w : Module.Basis (Fin 2) F V := w₀.reindex (finCongr hd)
  refine ⟨w, ?_⟩
  rcases hw₀ with ⟨hw_one, hsq⟩ | ⟨hw_eps, hnsq⟩
  · have hw' : IsOrthonormalBasis B w := hw_one.reindex_finCongr hd
    rw [isOrthonormalBasis_iff] at hw'
    exact ⟨by simpa using hw' 0 1, by simpa using hw' 1 0, by simpa using hw' 0 0,
      Or.inl ⟨by simpa using hw' 1 1, hsq⟩⟩
  · have hw' : IsAlmostOrthonormalBasis B w ε := hw_eps.reindex_finCongr hd
    rw [isAlmostOrthonormalBasis_iff] at hw'
    exact ⟨hw'.1 0 1 (by decide), hw'.1 1 0 (by decide), hw'.2.1 0 (by decide),
      Or.inr ⟨hw'.2.2 two_pos, hnsq⟩⟩

end Papers.arxiv_2603_06309
