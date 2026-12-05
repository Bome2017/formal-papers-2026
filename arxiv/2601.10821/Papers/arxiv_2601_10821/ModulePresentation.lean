module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.SignedMeasures
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Module Isomorphism Classes, Random Matrices, and Minimal Presentation Invariant

This module formalizes the isomorphism-class carrier `FinModIsoClass` for finitely generated
modules over a commutative ring, i.i.d. and Haar random matrix distributions together with
column-span and cokernel invariance under right `GL`/`SL` and elementary column operations, and
minimal presentations with the invariant $d(A)$ over commutative local rings.

## Main declarations

* `FinModIsoClass`, `FinModIsoClass.of`, `FinModIsoClass.of_eq_of_iff`,
  `FinModIsoClass.exists_rep`, `FinModIsoClass.instCountable`.
* `iidMatrixPMF`, `haarMatrixPMF`, `matrixColSpan`, `matrixCoker`, `matrixCokerClass`,
  `det_mul_sl`, and right `GL`/`SL`/column-combination invariance lemmas.
* `minGenCount`, `minRelCount`, `minPresDiff`, `nat_sub_minGenCount_ker_eq_minPresDiff`,
  `minPresDiff_fin_pi`.

## Source correspondence

Corresponds to `Main_File.tex` (§1.1, lines 93–166; §2.1,
lines 371–380).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

universe u v w

namespace Papers.arxiv_2601_10821

/-! ### 1. Canonical isomorphism-class carrier for finitely generated modules -/


section FinModIsoClass

/-- Equivalence relation on pairs `(n, K)` with `K : Submodule R (Fin n → R)` given by
$R$-linear isomorphism of quotients `(Fin n → R) ⧸ K`. -/
def finModSetoid (R : Type u) [CommRing R] :
    Setoid (Σ n : ℕ, Submodule R (Fin n → R)) where
  r x y := Nonempty (((Fin x.1 → R) ⧸ x.2) ≃ₗ[R] ((Fin y.1 → R) ⧸ y.2))
  iseqv :=
    { refl := fun _ ↦ ⟨LinearEquiv.refl R _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Canonical carrier of isomorphism classes of finitely generated $R$-modules, independent of
the module universe via quotients of finite free $R$-modules $\mathrm{Fin}\,n \to R$. -/
def FinModIsoClass (R : Type u) [CommRing R] : Type u :=
  Quotient (finModSetoid R)

namespace FinModIsoClass

/-- Definitional unfolding of `FinModIsoClass`. -/
lemma def_eq (R : Type u) [CommRing R] :
    FinModIsoClass R = Quotient (finModSetoid R) :=
  rfl

/-- Constructor sending a pair `⟨n, K⟩` to its isomorphism class in `FinModIsoClass R`. -/
def mk {R : Type u} [CommRing R] (n : ℕ) (K : Submodule R (Fin n → R)) : FinModIsoClass R :=
  Quotient.mk (finModSetoid R) ⟨n, K⟩

/-- Two pairs `(n₁, K₁)` and `(n₂, K₂)` define the same class in `FinModIsoClass R`
if and only if their quotients `(Fin n₁ → R) ⧸ K₁` and `(Fin n₂ → R) ⧸ K₂` are $R$-linearly
isomorphic. -/
@[simp, grind =]
theorem mk_eq_mk_iff {R : Type u} [CommRing R] {n₁ n₂ : ℕ}
    {K₁ : Submodule R (Fin n₁ → R)} {K₂ : Submodule R (Fin n₂ → R)} :
    mk n₁ K₁ = mk n₂ K₂ ↔ Nonempty (((Fin n₁ → R) ⧸ K₁) ≃ₗ[R] ((Fin n₂ → R) ⧸ K₂)) :=
  Quotient.eq (r := finModSetoid R)

/-- The canonical isomorphism class of a finitely generated $R$-module `A : Type v` in
`FinModIsoClass R`, independent of the universe `v`. -/
noncomputable def of (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    [Module.Finite R A] : FinModIsoClass R :=
  let h := Module.Finite.exists_fin_quot_equiv R A
  mk h.choose h.choose_spec.choose

/-- Definitional unfolding of `FinModIsoClass.of`. -/
lemma of_def (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    [Module.Finite R A] :
    of R A =
      mk (Module.Finite.exists_fin_quot_equiv R A).choose
        (Module.Finite.exists_fin_quot_equiv R A).choose_spec.choose :=
  rfl

private lemma nonempty_quot_equiv_of (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] [Module.Finite R A] :
    Nonempty (((Fin (Module.Finite.exists_fin_quot_equiv R A).choose → R) ⧸
      (Module.Finite.exists_fin_quot_equiv R A).choose_spec.choose) ≃ₗ[R] A) :=
  (Module.Finite.exists_fin_quot_equiv R A).choose_spec.choose_spec

/-- Two finitely generated $R$-modules (possibly in different universes) have the same class in
`FinModIsoClass R` if and only if they are $R$-linearly isomorphic. -/
@[simp, grind =]
theorem of_eq_of_iff {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] :
    of R A = of R B ↔ Nonempty (A ≃ₗ[R] B) := by
  rw [of_def, of_def, mk_eq_mk_iff]
  obtain ⟨eA⟩ := nonempty_quot_equiv_of R A
  obtain ⟨eB⟩ := nonempty_quot_equiv_of R B
  exact ⟨fun ⟨e⟩ ↦ ⟨eA.symm.trans (e.trans eB)⟩, fun ⟨φ⟩ ↦ ⟨eA.trans (φ.trans eB.symm)⟩⟩

/-- For any `(n, K)`, the class `mk n K` equals `of R ((Fin n → R) ⧸ K)`. -/
@[simp]
theorem of_quotient {R : Type u} [CommRing R] (n : ℕ) (K : Submodule R (Fin n → R)) :
    of R ((Fin n → R) ⧸ K) = mk n K := by
  rw [of_def, mk_eq_mk_iff]
  exact nonempty_quot_equiv_of R ((Fin n → R) ⧸ K)

/-- Every element of `FinModIsoClass R` is represented by some quotient `(Fin n → R) ⧸ K`. -/
theorem exists_rep {R : Type u} [CommRing R] (c : FinModIsoClass R) :
    ∃ (n : ℕ) (K : Submodule R (Fin n → R)), c = of R ((Fin n → R) ⧸ K) := by
  induction c using Quotient.inductionOn with
  | h x => exact ⟨x.1, x.2, (of_quotient x.1 x.2).symm⟩

/-- Over a finite commutative ring `R`, `FinModIsoClass R` is countable. -/
instance instCountable (R : Type u) [CommRing R] [Finite R] : Countable (FinModIsoClass R) := by
  have hfin : ∀ n : ℕ, Finite (Submodule R (Fin n → R)) := fun _ ↦ inferInstance
  have hcnt : Countable (Σ n : ℕ, Submodule R (Fin n → R)) := inferInstance
  let f : (Σ n : ℕ, Submodule R (Fin n → R)) → FinModIsoClass R := Quotient.mk (finModSetoid R)
  exact Function.Surjective.countable (f := f) Quotient.mk_surjective

end FinModIsoClass

end FinModIsoClass


/-! ### 2. Random matrix PMFs, column span, cokernel, and GL/SL invariance -/


section MatrixPMF

/-- Probability mass function on `Matrix (Fin n) (Fin m) R` with i.i.d. entries distributed
according to `μ : PMF R`. -/
noncomputable def iidMatrixPMF {R : Type u} (n m : ℕ) (μ : PMF R) :
    PMF (Matrix (Fin n) (Fin m) R) :=
  (iidVecPMF n (iidVecPMF m μ)).map Matrix.of

/-- Unfolding formula for `iidMatrixPMF`. -/
lemma iidMatrixPMF_def {R : Type u} (n m : ℕ) (μ : PMF R) :
    iidMatrixPMF n m μ = (iidVecPMF n (iidVecPMF m μ)).map Matrix.of :=
  rfl

/-- Pointwise evaluation of `iidMatrixPMF` as the product of entry masses. -/
@[simp, grind =]
lemma iidMatrixPMF_apply {R : Type u} (n m : ℕ) (μ : PMF R) (M : Matrix (Fin n) (Fin m) R) :
    iidMatrixPMF n m μ M = ∏ i : Fin n, ∏ j : Fin m, μ (M i j) := by
  classical
  rw [iidMatrixPMF_def, PMF.map_apply, tsum_eq_single M.row]
  · have hrow : Matrix.of M.row = M := rfl
    simp [iidVecPMF_apply, hrow]
  · intro f hf
    have hne : M ≠ Matrix.of f := fun h ↦ hf (by subst h; rfl)
    simp [hne]

/-- Real-valued probability distribution of `iidMatrixPMF` on
`Matrix (Fin n) (Fin m) R`. -/
@[grind =]
theorem toProbDist_iidMatrixPMF {R : Type u} (n m : ℕ) (μ : PMF R)
    (M : Matrix (Fin n) (Fin m) R) :
    (iidMatrixPMF n m μ).toProbDist M = ∏ i : Fin n, ∏ j : Fin m, μ.toProbDist (M i j) := by
  rw [PMF.toProbDist_apply, iidMatrixPMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_prod]
  rfl

/-- Haar (uniform) probability mass function on `Matrix (Fin n) (Fin m) R` for a nonempty finite
type `R`, with i.i.d. uniform entries on `R`. -/
noncomputable def haarMatrixPMF (R : Type u) [Nonempty R] [Finite R] (n m : ℕ) :
    PMF (Matrix (Fin n) (Fin m) R) :=
  iidMatrixPMF n m (uniformOfFinite R)

/-- Unfolding formula for `haarMatrixPMF`. -/
lemma haarMatrixPMF_def (R : Type u) [Nonempty R] [Finite R] (n m : ℕ) :
    haarMatrixPMF R n m = iidMatrixPMF n m (uniformOfFinite R) :=
  rfl

/-- Every matrix has uniform `ℝ≥0∞`-mass `(Nat.card R : ℝ≥0∞)⁻¹ ^ (n * m)` under
`haarMatrixPMF`. -/
@[simp, grind =]
theorem haarMatrixPMF_apply (R : Type u) [Nonempty R] [Finite R] (n m : ℕ)
    (M : Matrix (Fin n) (Fin m) R) :
    haarMatrixPMF R n m M = (Nat.card R : ℝ≥0∞)⁻¹ ^ (n * m) := by
  rw [haarMatrixPMF_def, iidMatrixPMF_apply]
  simp only [uniformOfFinite_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- Every matrix has real probability `(Nat.card R : ℝ)⁻¹ ^ (n * m)` under
`haarMatrixPMF`. -/
@[grind =]
theorem toProbDist_haarMatrixPMF (R : Type u) [Nonempty R] [Finite R] (n m : ℕ)
    (M : Matrix (Fin n) (Fin m) R) :
    (haarMatrixPMF R n m).toProbDist M = (Nat.card R : ℝ)⁻¹ ^ (n * m) := by
  rw [PMF.toProbDist_apply, haarMatrixPMF_apply, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Pushing `haarMatrixPMF R n m` forward along any map `f` gives the normalized
cardinality of the fiber `f ⁻¹' {y}` in `ℝ`. -/
theorem toProbDist_map_haarMatrixPMF {R : Type u} [Nonempty R] [Finite R] {α : Type v}
    (n m : ℕ) (f : Matrix (Fin n) (Fin m) R → α) (y : α) :
    ((haarMatrixPMF R n m).map f).toProbDist y =
      (Nat.card {M : Matrix (Fin n) (Fin m) R // f M = y} : ℝ) / (Nat.card R : ℝ) ^ (n * m) := by
  classical
  let _ := Fintype.ofFinite R
  rw [PMF.toProbDist_apply, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun M _ ↦ by
      split_ifs
      · exact (haarMatrixPMF R n m).apply_ne_top M
      · simp)]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ← PMF.toProbDist_apply,
    toProbDist_haarMatrixPMF]
  have hsum :
      (∑ M : Matrix (Fin n) (Fin m) R,
          if y = f M then (Nat.card R : ℝ)⁻¹ ^ (n * m) else 0) =
        ∑ _M ∈ (Finset.univ : Finset (Matrix (Fin n) (Fin m) R)).filter (fun M ↦ f M = y),
          (Nat.card R : ℝ)⁻¹ ^ (n * m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    simp [eq_comm]
  have hcard :
      ((Finset.univ : Finset (Matrix (Fin n) (Fin m) R)).filter fun M ↦ f M = y).card =
        Nat.card {M : Matrix (Fin n) (Fin m) R // f M = y} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, inv_pow, div_eq_mul_inv, mul_comm]

end MatrixPMF



section CokerAndInvariance

/-- The $R$-submodule of `Fin n → R` spanned by the columns of an $n \times m$ matrix `M`. -/
def matrixColSpan {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    Submodule R (Fin n → R) :=
  LinearMap.range M.mulVecLin

/-- Unfolding formula for `matrixColSpan`. -/
lemma matrixColSpan_def {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    matrixColSpan M = LinearMap.range M.mulVecLin :=
  rfl

/-- Membership characterization for `matrixColSpan`. -/
@[simp, grind =]
theorem mem_matrixColSpan_iff {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) :
    v ∈ matrixColSpan M ↔ ∃ x : Fin m → R, M *ᵥ x = v :=
  Iff.rfl

/-- The column span equals the span of the columns of `M`. -/
theorem matrixColSpan_eq_span_col {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) :
    matrixColSpan M = Submodule.span R (Set.range M.col) :=
  Matrix.range_mulVecLin M

/-- The cokernel of an $n \times m$ matrix `M` over `R`, defined as
`(Fin n → R) ⧸ matrixColSpan M`. -/
abbrev matrixCoker {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    Type u :=
  (Fin n → R) ⧸ matrixColSpan M

/-- The isomorphism class of the cokernel of `M` in `FinModIsoClass R`. -/
noncomputable def matrixCokerClass {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) : FinModIsoClass R :=
  FinModIsoClass.of R (matrixCoker M)

/-- Unfolding formula for `matrixCokerClass`. -/
lemma matrixCokerClass_def {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    matrixCokerClass M = FinModIsoClass.of R (matrixCoker M) :=
  rfl

/-- `matrixCokerClass M` equals `FinModIsoClass.of R A` if and only if
`matrixCoker M` is $R$-linearly isomorphic to `A`. -/
@[simp, grind =]
theorem matrixCokerClass_eq_of_iff {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) {A : Type v} [AddCommGroup A] [Module R A]
    [Module.Finite R A] :
    matrixCokerClass M = FinModIsoClass.of R A ↔ Nonempty (matrixCoker M ≃ₗ[R] A) :=
  FinModIsoClass.of_eq_of_iff

/-- Right multiplication by an invertible matrix `g : GL (Fin m) R` preserves
`matrixColSpan`. -/
@[simp]
theorem matrixColSpan_mul_gl {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (g : Matrix.GeneralLinearGroup (Fin m) R) :
    matrixColSpan (M * (g : Matrix (Fin m) (Fin m) R)) = matrixColSpan M := by
  ext v
  simp only [mem_matrixColSpan_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(g : Matrix (Fin m) (Fin m) R) *ᵥ x, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) *ᵥ x, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one]

/-- Right multiplication by a special linear matrix `s : SL(m, R)` preserves
`matrixColSpan`. -/
@[simp]
theorem matrixColSpan_mul_sl {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (s : Matrix.SpecialLinearGroup (Fin m) R) :
    matrixColSpan (M * (s : Matrix (Fin m) (Fin m) R)) = matrixColSpan M :=
  matrixColSpan_mul_gl M (Matrix.SpecialLinearGroup.toGL s)

/-- Right multiplication by `g : GL (Fin m) R` preserves `matrixCokerClass`. -/
@[simp]
theorem matrixCokerClass_mul_gl {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (g : Matrix.GeneralLinearGroup (Fin m) R) :
    matrixCokerClass (M * (g : Matrix (Fin m) (Fin m) R)) = matrixCokerClass M := by
  rw [matrixCokerClass_def, matrixCokerClass_def, FinModIsoClass.of_quotient,
    FinModIsoClass.of_quotient, matrixColSpan_mul_gl]

/-- Right multiplication by `s : SL(m, R)` preserves `matrixCokerClass`. -/
@[simp]
theorem matrixCokerClass_mul_sl {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (s : Matrix.SpecialLinearGroup (Fin m) R) :
    matrixCokerClass (M * (s : Matrix (Fin m) (Fin m) R)) = matrixCokerClass M :=
  matrixCokerClass_mul_gl M (Matrix.SpecialLinearGroup.toGL s)

/-- Right multiplication by `s : SL(n, R)` preserves the determinant. -/
theorem det_mul_sl {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (s : Matrix.SpecialLinearGroup (Fin n) R) :
    (M * (s : Matrix (Fin n) (Fin n) R)).det = M.det := by
  rw [Matrix.det_mul, s.prop, mul_one]

/-- Add an $R$-linear combination of columns `k ≠ j` to column `j` of `M`. -/
def addColLinComb {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (j : Fin m) (c : {k : Fin m // k ≠ j} → R) : Matrix (Fin n) (Fin m) R :=
  M.updateCol j (fun i ↦ M i j + ∑ k : {k : Fin m // k ≠ j}, c k * M i k.1)

/-- Unfolding formula for `Matrix.addColLinComb`. -/
lemma addColLinComb_def {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (j : Fin m) (c : {k : Fin m // k ≠ j} → R) :
    addColLinComb M j c =
      M.updateCol j (fun i ↦ M i j + ∑ k : {k : Fin m // k ≠ j}, c k * M i k.1) :=
  rfl

private def colShearSL {R : Type u} [CommRing R] {m : ℕ} (j : Fin m)
    (c : {k : Fin m // k ≠ j} → R) : Matrix.SpecialLinearGroup (Fin m) R :=
  let v : Fin m → R := fun k ↦ if hk : k = j then 1 else c ⟨k, hk⟩
  ⟨(1 : Matrix (Fin m) (Fin m) R).updateCol j v, by
    have hsum : (1 : Matrix (Fin m) (Fin m) R).updateCol j v =
        (1 : Matrix (Fin m) (Fin m) R).updateCol j
          (fun k ↦ ∑ i : Fin m, v i • (1 : Matrix (Fin m) (Fin m) R) k i) := by
      ext a b
      by_cases hb : b = j
      · subst hb
        simp [Matrix.one_apply, smul_eq_mul]
      · simp [Matrix.updateCol_ne hb]
    rw [hsum, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]
    simp [v]⟩

private lemma mul_colShearSL {R : Type u} [CommRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (j : Fin m) (c : {k : Fin m // k ≠ j} → R) :
    M * (colShearSL j c : Matrix (Fin m) (Fin m) R) = addColLinComb M j c := by
  ext i b
  rw [Matrix.mul_apply, addColLinComb_def]
  by_cases hb : b = j
  · subst hb
    rw [Matrix.updateCol_self]
    have hsplit :
        (∑ x : Fin m, M i x * (colShearSL b c : Matrix (Fin m) (Fin m) R) x b) =
          M i b + ∑ x ∈ Finset.univ.erase b, M i x *
            (if hx : x = b then 1 else c ⟨x, hx⟩) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      simp [colShearSL, Matrix.updateCol_self]
    rw [hsplit]
    congr 1
    rw [Finset.sum_subtype (Finset.univ.erase b) (p := fun k ↦ k ≠ b) (by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2, mul_comm]
  · rw [Matrix.updateCol_ne hb]
    have hterm : ∀ x : Fin m,
        M i x * (colShearSL j c : Matrix (Fin m) (Fin m) R) x b =
          if x = b then M i b else 0 := fun x ↦ by
      simp only [colShearSL, Matrix.updateCol_ne hb, Matrix.one_apply]
      split_ifs with hx
      · subst hx; simp
      · simp
    simp_rw [hterm]
    simp

/-- Adding an $R$-linear combination of other columns to column `j` preserves
`matrixColSpan`. -/
@[simp]
theorem matrixColSpan_addColLinComb {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (j : Fin m) (c : {k : Fin m // k ≠ j} → R) :
    matrixColSpan (addColLinComb M j c) = matrixColSpan M := by
  rw [← mul_colShearSL, matrixColSpan_mul_sl]

/-- Adding an $R$-linear combination of other columns to column `j` preserves
`matrixCokerClass`. -/
@[simp]
theorem matrixCokerClass_addColLinComb {R : Type u} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (j : Fin m) (c : {k : Fin m // k ≠ j} → R) :
    matrixCokerClass (addColLinComb M j c) = matrixCokerClass M := by
  rw [← mul_colShearSL, matrixCokerClass_mul_sl]

/-- Adding an $R$-linear combination of other columns to column `j` preserves the determinant. -/
@[simp]
theorem det_addColLinComb {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (c : {k : Fin n // k ≠ j} → R) :
    (addColLinComb M j c).det = M.det := by
  rw [← mul_colShearSL, det_mul_sl]

end CokerAndInvariance


/-! ### 3. Minimal presentation invariant `d(A)` over commutative local rings -/


section MinimalPresentation

/-- Minimal number of generators of an $R$-module `A` over a local ring `(R, 𝔪, k)`, defined as
the $k$-dimension `Module.finrank k (A ⧸ 𝔪 • ⊤)`. -/
noncomputable def minGenCount (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] : ℕ :=
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
    (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A)))

/-- Definitional unfolding of `minGenCount`. -/
lemma minGenCount_def (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] :
    let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
    minGenCount R A =
      Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
        (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))) :=
  rfl

private noncomputable def residueQuotEquivOfLinearEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) :
    (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))) ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R]
      (B ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R B))) :=
  (Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- `minGenCount` is invariant under $R$-linear equivalences. -/
theorem minGenCount_congr {R : Type u} [CommRing R] [IsLocalRing R] {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) :
    minGenCount R A = minGenCount R B := by
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  exact (residueQuotEquivOfLinearEquiv e).finrank_eq

private lemma ideal_smul_prod_eq {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    I • (⊤ : Submodule R (M × N)) =
      (I • (⊤ : Submodule R M)).prod (I • (⊤ : Submodule R N)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.smul_le]
    rintro r hr ⟨m, n⟩ _
    exact ⟨Submodule.smul_mem_smul hr Submodule.mem_top,
      Submodule.smul_mem_smul hr Submodule.mem_top⟩
  · rintro ⟨m, n⟩ ⟨hm, hn⟩
    have hm' : (m, (0 : N)) ∈ I • (⊤ : Submodule R (M × N)) := by
      have hmap : (m, (0 : N)) ∈ (I • (⊤ : Submodule R M)).map (LinearMap.inl R M N) :=
        ⟨m, hm, rfl⟩
      rw [Submodule.map_smul''] at hmap
      exact Submodule.smul_mono le_rfl le_top hmap
    have hn' : ((0 : M), n) ∈ I • (⊤ : Submodule R (M × N)) := by
      have hmap : ((0 : M), n) ∈ (I • (⊤ : Submodule R N)).map (LinearMap.inr R M N) :=
        ⟨n, hn, rfl⟩
      rw [Submodule.map_smul''] at hmap
      exact Submodule.smul_mono le_rfl le_top hmap
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using Submodule.add_mem _ hm' hn'

private lemma minGenCount_prod {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] :
    minGenCount R (A × B) = minGenCount R A + minGenCount R B := by
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  rw [minGenCount_def, minGenCount_def, minGenCount_def]
  have e :
      ((A × B) ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (A × B)))) ≃ₗ[
        R ⧸ IsLocalRing.maximalIdeal R]
        (A ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))) ×
          (B ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R B))) :=
    ((Submodule.quotEquivOfEq _ _ (ideal_smul_prod_eq (IsLocalRing.maximalIdeal R))).trans
      (Submodule.quotientProdEquiv _ _)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  rw [e.finrank_eq, Module.finrank_prod]

lemma smul_single_mem_ideal_smul_top {R : Type u} [CommRing R] {I : Ideal R} {n : ℕ}
    (v : Fin n → R) (hv : ∀ i : Fin n, v i ∈ I) :
    v ∈ I • (⊤ : Submodule R (Fin n → R)) := by
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hsingle : (fun j ↦ if i = j then v i else 0) = v i • (Pi.single i (1 : R)) := by
    ext j
    by_cases hj : i = j <;> simp [hj, eq_comm]
  have hmem : v i • Pi.single i (1 : R) ∈ I • (⊤ : Submodule R (Fin n → R)) :=
    Submodule.smul_mem_smul (hv i) Submodule.mem_top
  convert hmem using 1
  ext j
  by_cases hj : i = j <;> simp [hj, eq_comm]

private noncomputable def finPiQuotEquiv {R : Type u} [CommRing R] [IsLocalRing R] (k : ℕ) :
    ((Fin k → R) ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin k → R)))) ≃ₗ[
      R ⧸ IsLocalRing.maximalIdeal R]
      (Fin k → (R ⧸ IsLocalRing.maximalIdeal R)) :=
  let φ : (Fin k → R) →ₗ[R] (Fin k → (R ⧸ IsLocalRing.maximalIdeal R)) :=
    LinearMap.pi fun i ↦ (Algebra.linearMap R (R ⧸ IsLocalRing.maximalIdeal R)) ∘ₗ
      LinearMap.proj i
  have hsurj : Function.Surjective φ := fun v ↦ by
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (v i)
    refine ⟨r, funext fun i ↦ ?_⟩
    simpa [φ] using hr i
  have hker : LinearMap.ker φ = IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin k → R)) := by
    ext x
    simp only [LinearMap.mem_ker, φ, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Algebra.linearMap_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro hx
      exact smul_single_mem_ideal_smul_top x fun i ↦
        Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Ideal.Quotient.algebraMap_eq] using hx i)
    · intro hx i
      change (algebraMap R (R ⧸ IsLocalRing.maximalIdeal R)) (x i) = 0
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr m _
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Ideal.Quotient.algebraMap_eq]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
      · intro a b ha hb
        simp only [Pi.add_apply, map_add]
        rw [ha, hb, add_zero]
  ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

/-- The minimal generator count of the free $R$-module `Fin k → R` over a local ring `R` is `k`. -/
@[simp]
theorem minGenCount_fin_pi (R : Type u) [CommRing R] [IsLocalRing R] (k : ℕ) :
    minGenCount R (Fin k → R) = k := by
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  rw [minGenCount_def, (finPiQuotEquiv k).finrank_eq, Module.finrank_fin_fun]

private lemma schanuel_minGenCount_eq {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {n₁ n₂ : ℕ}
    (p₁ : (Fin n₁ → R) →ₗ[R] A) (hp₁ : Function.Surjective p₁)
    (p₂ : (Fin n₂ → R) →ₗ[R] A) (hp₂ : Function.Surjective p₂)
    [Module.Finite R (LinearMap.ker p₁)] [Module.Finite R (LinearMap.ker p₂)] :
    (n₁ : ℤ) - (minGenCount R (LinearMap.ker p₁) : ℤ) =
      (n₂ : ℤ) - (minGenCount R (LinearMap.ker p₂) : ℤ) := by
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (a := p₁) (b := p₂) (by rw [LinearMap.range_eq_top.mpr hp₁, LinearMap.range_eq_top.mpr hp₂])
  let K₁ := LinearMap.ker (p₁ ∘ₗ LinearMap.fst R (Fin n₁ → R) (Fin n₂ → R))
  let K₂ := LinearMap.ker (p₂ ∘ₗ LinearMap.snd R (Fin n₁ → R) (Fin n₂ → R))
  have heK : K₁ ≃ₗ[R] K₂ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
        simp only [K₂, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply]
        have hx' : p₁ x.1 = 0 := hx
        have hcomp := LinearMap.congr_fun he x
        simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearEquiv.coe_coe] at hcomp
        rw [← hcomp, hx']⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        simp only [K₁, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply]
        have hy' : p₂ y.2 = 0 := hy
        have hcomp := LinearMap.congr_fun he (e.symm y)
        simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hcomp
        rw [hcomp, hy']⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.left_inv x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.right_inv y)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (e.map_smul r x.1) }
  let e₁ : K₁ ≃ₗ[R] LinearMap.ker p₁ × (Fin n₂ → R) :=
    { toFun := fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ (⟨x₁, hx⟩, x₂)
      invFun := fun ⟨⟨x₁, hx₁⟩, x₂⟩ ↦ ⟨(x₁, x₂), hx₁⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₂ : K₂ ≃ₗ[R] (Fin n₁ → R) × LinearMap.ker p₂ :=
    { toFun := fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ (x₁, ⟨x₂, hx⟩)
      invFun := fun ⟨x₁, ⟨x₂, hx₂⟩⟩ ↦ ⟨(x₁, x₂), hx₂⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin : minGenCount R (LinearMap.ker p₁) + n₂ = n₁ + minGenCount R (LinearMap.ker p₂) := by
    calc minGenCount R (LinearMap.ker p₁) + n₂
        = minGenCount R (LinearMap.ker p₁ × (Fin n₂ → R)) := by
            rw [minGenCount_prod, minGenCount_fin_pi]
      _ = minGenCount R K₁ := minGenCount_congr e₁.symm
      _ = minGenCount R K₂ := minGenCount_congr heK
      _ = minGenCount R ((Fin n₁ → R) × LinearMap.ker p₂) := minGenCount_congr e₂
      _ = n₁ + minGenCount R (LinearMap.ker p₂) := by rw [minGenCount_prod, minGenCount_fin_pi]
  omega

/-- Existence of a minimal surjection `(Fin (minGenCount R A) → R) →ₗ[R] A` over a local ring.
-/
theorem exists_minimal_surjection (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [AddCommGroup A] [Module R A] [Module.Finite R A] :
    ∃ p : (Fin (minGenCount R A) → R) →ₗ[R] A,
      Function.Surjective p ∧
        LinearMap.ker p ≤
          IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin (minGenCount R A) → R)) := by
  classical
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let k := R ⧸ IsLocalRing.maximalIdeal R
  let m := IsLocalRing.maximalIdeal R
  let V := A ⧸ (m • (⊤ : Submodule R A))
  let b : Module.Basis (Fin (minGenCount R A)) k V := Module.finBasis k V
  let π : A →ₗ[R] V := (m • (⊤ : Submodule R A)).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  choose v hv using fun j : Fin (minGenCount R A) ↦ hπ (b j)
  let p : (Fin (minGenCount R A) → R) →ₗ[R] A := Fintype.linearCombination R v
  refine ⟨p, ?_, fun x hx ↦ ?_⟩
  · refine LinearMap.surjective_of_surjective_comp_mkQ p m
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
    intro w
    let c := b.repr w
    refine ⟨fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (c i), ?_⟩
    rw [LinearMap.comp_apply]
    change π (p fun i ↦ Function.surjInv Ideal.Quotient.mk_surjective (c i)) = w
    simp only [p, Fintype.linearCombination_apply, map_sum, map_smul]
    have hterm (i : Fin (minGenCount R A)) :
        Function.surjInv Ideal.Quotient.mk_surjective (c i) • π (v i) = c i • b i := by
      have hmk : Ideal.Quotient.mk m (Function.surjInv Ideal.Quotient.mk_surjective (c i)) = c i :=
        Function.surjInv_eq Ideal.Quotient.mk_surjective (c i)
      rw [hv i]
      calc Function.surjInv Ideal.Quotient.mk_surjective (c i) • b i
          = (algebraMap R k (Function.surjInv Ideal.Quotient.mk_surjective (c i))) • b i :=
              (algebraMap_smul k _ _).symm
        _ = Ideal.Quotient.mk m (Function.surjInv Ideal.Quotient.mk_surjective (c i)) • b i := rfl
        _ = c i • b i := by rw [hmk]
    simp_rw [hterm]
    exact b.sum_repr w
  · have hx0 : ∑ i : Fin (minGenCount R A), Ideal.Quotient.mk m (x i) • b i = 0 := by
      have hpx : π (p x) = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
      simp only [p, Fintype.linearCombination_apply, map_sum, map_smul] at hpx
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hpx
      rw [hv i]
      exact (algebraMap_smul k (x i) (b i)).symm
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hx0
    exact smul_single_mem_ideal_smul_top x fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hcoeff i)

/-- Chosen minimal presentation `p : (Fin (minGenCount R A) → R) →ₗ[R] A` over a local ring `R`.
-/
noncomputable def minPresentation (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [AddCommGroup A] [Module R A] [Module.Finite R A] :
    (Fin (minGenCount R A) → R) →ₗ[R] A :=
  (exists_minimal_surjection R A).choose

private lemma minPresentation_surjective (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [AddCommGroup A] [Module R A] [Module.Finite R A] :
    Function.Surjective (minPresentation R A) :=
  (exists_minimal_surjection R A).choose_spec.1

private lemma ker_minPresentation_le_maximalIdeal_smul (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [AddCommGroup A] [Module R A] [Module.Finite R A] :
    LinearMap.ker (minPresentation R A) ≤
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin (minGenCount R A) → R)) :=
  (exists_minimal_surjection R A).choose_spec.2

/-- Minimal number of relations in a minimal presentation of a finitely generated $R$-module `A`
over a local ring `R`. -/
noncomputable def minRelCount (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] : ℕ :=
  minGenCount R (LinearMap.ker (minPresentation R A))

/-- Unfolding formula for `minRelCount`. -/
lemma minRelCount_def (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] :
    minRelCount R A = minGenCount R (LinearMap.ker (minPresentation R A)) :=
  rfl

/-- Difference `minGenCount R A - minRelCount R A` between the number of generators and the number
of relations in a minimal presentation of `A` ($d(A)$). -/
noncomputable def minPresDiff (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] : ℤ :=
  (minGenCount R A : ℤ) - (minRelCount R A : ℤ)

/-- Unfolding formula for `minPresDiff`. -/
lemma minPresDiff_def (R : Type u) (A : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] :
    minPresDiff R A = (minGenCount R A : ℤ) - (minRelCount R A : ℤ) :=
  rfl

/-- For every surjection `p : (Fin n → R) →ₗ[R] A` whose kernel is finitely generated (automatic
over a Noetherian or finite ring), `n - minGenCount R (LinearMap.ker p)` equals `minPresDiff R A`.
-/
theorem nat_sub_minGenCount_ker_eq_minPresDiff {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [AddCommGroup A] [Module R A] [Module.Finite R A] {n : ℕ}
    (p : (Fin n → R) →ₗ[R] A) (hp : Function.Surjective p)
    [Module.Finite R (LinearMap.ker p)] [Module.Finite R (LinearMap.ker (minPresentation R A))] :
    (n : ℤ) - (minGenCount R (LinearMap.ker p) : ℤ) = minPresDiff R A := by
  rw [minPresDiff_def, minRelCount_def]
  exact schanuel_minGenCount_eq p hp (minPresentation R A) (minPresentation_surjective R A)

private lemma minimal_surjection_ker_equiv {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] (e : A ≃ₗ[R] B) :
    Nonempty (LinearMap.ker (minPresentation R A) ≃ₗ[R] LinearMap.ker (minPresentation R B)) := by
  have hr : minGenCount R A = minGenCount R B := minGenCount_congr e
  let rA := minGenCount R A
  let rB := minGenCount R B
  let pA := minPresentation R A
  let pB := minPresentation R B
  have hpA := minPresentation_surjective R A
  have hpB := minPresentation_surjective R B
  obtain ⟨Φ, hΦ⟩ := Module.projective_lifting_property pB (e.toLinearMap ∘ₗ pA) hpB
  have hΦ_surj : Function.Surjective Φ := by
    refine LinearMap.surjective_of_surjective_comp_mkQ Φ (IsLocalRing.maximalIdeal R)
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
    intro w
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨x, hx⟩ := (e.surjective.comp hpA) (pB y)
    refine ⟨x, ?_⟩
    have hdiff : Φ x - y ∈ LinearMap.ker pB := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hΦ, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      exact sub_eq_zero.mpr hx
    have hdiff_m := ker_minPresentation_le_maximalIdeal_smul R B hdiff
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hdiff_m
  let eqvR : (Fin rA → R) ≃ₗ[R] (Fin rB → R) :=
    LinearEquiv.piCongrLeft' R (fun _ ↦ R) (finCongr hr)
  have hΦ_bij : Function.Bijective Φ := by
    let ψ : (Fin rB → R) →ₗ[R] (Fin rB → R) := Φ ∘ₗ eqvR.symm.toLinearMap
    have hψ_surj : Function.Surjective ψ := hΦ_surj.comp eqvR.symm.surjective
    have hψ_bij : Function.Bijective ψ :=
      ⟨OrzechProperty.injective_of_surjective_endomorphism ψ hψ_surj, hψ_surj⟩
    have hcomp : Φ = ψ ∘ₗ eqvR.toLinearMap := by
      ext x i
      simp [ψ]
    rw [hcomp]
    exact hψ_bij.comp eqvR.bijective
  let Φe : (Fin rA → R) ≃ₗ[R] (Fin rB → R) := LinearEquiv.ofBijective Φ hΦ_bij
  refine ⟨
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Φe x, by
        rw [LinearMap.mem_ker, show Φe x = Φ x from rfl, ← LinearMap.comp_apply, hΦ,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker.mp hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Φe.symm y, by
        rw [LinearMap.mem_ker]
        apply e.injective
        rw [map_zero]
        have h1 : e (pA (Φe.symm y)) = (e.toLinearMap ∘ₗ pA) (Φe.symm y) := rfl
        rw [h1, ← hΦ, LinearMap.comp_apply]
        change pB (Φe (Φe.symm y)) = 0
        rw [Φe.apply_symm_apply, LinearMap.mem_ker.mp hy]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Φe.left_inv x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Φe.right_inv y)
      map_add' := fun x y ↦ Subtype.ext (Φe.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (Φe.map_smul r x.1) }⟩

/-- `minRelCount` is invariant under $R$-linear equivalences. -/
theorem minRelCount_congr {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] (e : A ≃ₗ[R] B) :
    minRelCount R A = minRelCount R B := by
  obtain ⟨k⟩ := minimal_surjection_ker_equiv e
  exact minGenCount_congr k

/-- `minPresDiff` is invariant under $R$-linear equivalences. -/
theorem minPresDiff_congr {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] (e : A ≃ₗ[R] B) :
    minPresDiff R A = minPresDiff R B := by
  rw [minPresDiff_def, minPresDiff_def, minGenCount_congr e, minRelCount_congr e]

/-- For a finite free module `Fin k → R` over a commutative local ring `R`, `minRelCount` is `0`.
-/
@[simp]
theorem minRelCount_fin_pi (R : Type u) [CommRing R] [IsLocalRing R] (k : ℕ) :
    minRelCount R (Fin k → R) = 0 := by
  let p := minPresentation R (Fin k → R)
  have hp := minPresentation_surjective R (Fin k → R)
  let eqv : (Fin (minGenCount R (Fin k → R)) → R) ≃ₗ[R] (Fin k → R) :=
    LinearEquiv.piCongrLeft' R (fun _ ↦ R) (finCongr (minGenCount_fin_pi R k))
  let q : (Fin k → R) →ₗ[R] (Fin k → R) := p ∘ₗ eqv.symm.toLinearMap
  have hq_surj : Function.Surjective q := hp.comp eqv.symm.surjective
  have hq_inj : Function.Injective q :=
    OrzechProperty.injective_of_surjective_endomorphism q hq_surj
  have hp_inj : Function.Injective p := by
    have : p = q ∘ₗ eqv.toLinearMap := by ext x; simp [q]
    rw [this]
    exact hq_inj.comp eqv.injective
  have hker : LinearMap.ker p = ⊥ := LinearMap.ker_eq_bot.mpr hp_inj
  have : Subsingleton (LinearMap.ker p) := by rw [hker]; infer_instance
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  rw [minRelCount_def, minGenCount_def]
  exact Module.finrank_zero_of_subsingleton

/-- For any $k \in \mathbb{N}$ and any commutative local ring `R`, `minPresDiff R (Fin k → R) = k`.
-/
@[simp]
theorem minPresDiff_fin_pi (R : Type u) [CommRing R] [IsLocalRing R] (k : ℕ) :
    minPresDiff R (Fin k → R) = (k : ℤ) := by
  rw [minPresDiff_def, minGenCount_fin_pi, minRelCount_fin_pi]
  simp

end MinimalPresentation

end Papers.arxiv_2601_10821
