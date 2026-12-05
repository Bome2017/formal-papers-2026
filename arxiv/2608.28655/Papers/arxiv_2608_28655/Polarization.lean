module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Coelho, "Type of homomorphisms of
   complex tori", arXiv:2608.28655, https://arxiv.org/abs/2608.28655. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearForm.FrobeniusNormalForm
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import Papers.arxiv_2608_28655.KernelStructure

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# Type of a Polarization and Its Associated Isogeny

Formalization of polarizations on complex tori, their Frobenius normal form, classical type and
exponent, and the relation to the homomorphism invariants of the associated isogeny
$\lambda_H : T \to \widehat{T}$ in Subsection 3.3 ("Type of a polarization") of Juliana Coelho's
preprint *"Type of homomorphisms of complex tori"* (`arXiv:2608.28655`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_28655.Polarization`, `Papers.arxiv_2608_28655.Polarization.intImForm`,
  `Papers.arxiv_2608_28655.Polarization.intImForm_isAlt`,
  `Papers.arxiv_2608_28655.Polarization.intImForm_nondegenerate`: polarizations $H$ on a complex
  torus $T = V / L$ and the nondegenerate alternating integral bilinear form $E = \mathrm{Im}\,H$
  on $L$.
* `Papers.arxiv_2608_28655.Polarization.exists_frobenius_basis`,
  `Papers.arxiv_2608_28655.polarizationInvariantFactor`,
  `Papers.arxiv_2608_28655.polarizationType`,
  `Papers.arxiv_2608_28655.polarizationExponent`: Frobenius normal form $\mathbb{Z}$-basis of
  $L$, unique invariant factors $(d_1, \ldots, d_g)$, classical type, and exponent $e(H) = d_g$.
* `Papers.arxiv_2608_28655.frobeniusFinEquiv`,
  `Papers.arxiv_2608_28655.matrixType_reindex_frobeniusBlock`,
  `Papers.arxiv_2608_28655.polarizationInvariantFactor_eq_invariantFactor_toMatrix`,
  `Papers.arxiv_2608_28655.polarizationInvariantFactor_eq_ediv_detDivisor`: matrix type
  $(d_1, d_1, \ldots, d_g, d_g)$ of the Frobenius normal-form matrix and basis-independent
  formulas $d_k = d_{2k}([E]) = \delta_{2k}([E]) / \delta_{2k-1}([E])$.
* `Papers.arxiv_2608_28655.Polarization.associatedLinearMap`,
  `Papers.arxiv_2608_28655.Polarization.associatedIsogeny`,
  `Papers.arxiv_2608_28655.rationalRep_toMatrix_associatedIsogeny_eq_intImForm`,
  `Papers.arxiv_2608_28655.isIsogeny_associatedIsogeny`: the associated isogeny
  $\lambda_H : T \to \widehat{T}$ and equality of $[\rho_r(\lambda_H)]$ with $[E]$ in dual
  $\mathbb{Z}$-bases.
* `Papers.arxiv_2608_28655.polarizationInvariantFactor_eq_homInvariantFactor_associatedIsogeny`,
  `Papers.arxiv_2608_28655.polarizationExponent_eq_homInvariantFactor_associatedIsogeny`,
  `Papers.arxiv_2608_28655.homDegree_associatedIsogeny`,
  `Papers.arxiv_2608_28655.homExponent_associatedIsogeny`: recovery of $(d_1, \ldots, d_g)$ and
  $e(H)$ from the type of $\lambda_H$, together with $\deg(\lambda_H) = (d_1 \cdots d_g)^2$ and
  $e(\lambda_H) = e(H)$.
* `Papers.arxiv_2608_28655.surfaceGaussianLattice`,
  `Papers.arxiv_2608_28655.surfacePolarization26`: concrete non-principal polarization of type
  $(2, 6)$ on the two-dimensional Gaussian complex torus $(\mathbb{C} / \mathbb{Z}[i])^2$ with
  associated isogeny of type $(2, 2, 6, 6)$, degree $144$, and exponent $6$.

## Source correspondence

* Section 1 & Subsection 3.3 (definition of a polarization $H$ and its alternating integral
  imaginary part $E$): `Polarization`, `Polarization.intImForm`, `Polarization.intImForm_isAlt`,
  `Polarization.intImForm_nondegenerate`.
* Subsection 3.3 (Frobenius normal form, classical type $(d_1, \ldots, d_g)$, exponent
  $e(H) := d_g$, matrix type $(d_1, d_1, \ldots, d_g, d_g)$, and formulas
  $d_k = d_{2k}([E]) = \delta_{2k}([E]) / \delta_{2k-1}([E])$):
  `Polarization.exists_frobenius_basis`, `polarizationInvariantFactor`, `polarizationType`,
  `polarizationExponent`, `matrixType_reindex_frobeniusBlock`,
  `polarizationInvariantFactor_eq_invariantFactor_toMatrix`,
  `polarizationInvariantFactor_eq_ediv_detDivisor`.
* Subsection 3.3 (associated isogeny $\lambda_H : T \to \widehat{T}$,
  $\deg(\lambda_H) = (d_1 \cdots d_g)^2$, and $e(\lambda_H) = e(H) = d_g$):
  `Polarization.associatedLinearMap`, `Polarization.associatedIsogeny`,
  `isIsogeny_associatedIsogeny`, `homDegree_associatedIsogeny`, `homExponent_associatedIsogeny`.
* Proposition 11:
  `rationalRep_toMatrix_associatedIsogeny_eq_intImForm`,
  `polarizationInvariantFactor_eq_homInvariantFactor_associatedIsogeny`,
  `homInvariantFactor_associatedIsogeny_odd`,
  `polarizationExponent_eq_homInvariantFactor_associatedIsogeny`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_28655

open Function Matrix Module Submodule
open scoped ComplexOrder Matrix

section PolarizationAndImForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A **polarization** on a complex torus $T = V / L$, consisting of a positive-definite Hermitian
form $H : V \times V \to \mathbb{C}$ (conjugate-linear in the first variable and $\mathbb{C}$-linear
in the second variable) whose imaginary part takes integral values on $L \times L$. -/
@[ext]
structure Polarization (L : Submodule ℤ V) where
  /-- The underlying sesquilinear form $H : V \times V \to \mathbb{C}$, conjugate-linear in the
  first argument and $\mathbb{C}$-linear in the second argument. -/
  form : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  /-- Strict positive definiteness of $H$ as a Hermitian form on $V$. -/
  isPosDef : form.IsPosDef
  /-- Integrality of $\mathrm{Im}\,H(x, y)$ on pairs of lattice vectors $x, y \in L$. -/
  im_integral : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, (form x y).im = m

namespace Polarization

variable {L : Submodule ℤ V}

/-- Every polarization is Hermitian symmetric (`star (H x y) = H y x`). -/
theorem isSymm (H : Polarization L) : H.form.IsSymm :=
  H.isPosDef.isSymm

/-- Every polarization is positive semidefinite. -/
theorem isPosSemidef (H : Polarization L) : H.form.IsPosSemidef :=
  H.isPosDef.isPosSemidef

/-- The integer-valued bilinear form $E : L \times L \to \mathbb{Z}$ given by restricting the
imaginary part $\mathrm{Im}\,H$ of a polarization $H$ to the lattice $L$. -/
noncomputable def intImForm (H : Polarization L) : LinearMap.BilinForm ℤ L :=
  LinearMap.mk₂ ℤ
    (fun x y ↦ (H.im_integral x.1 x.2 y.1 y.2).choose)
    (fun x₁ x₂ y ↦ Int.cast_injective (α := ℝ) <| by
      have h12 := (H.im_integral (x₁ + x₂).1 (x₁ + x₂).2 y.1 y.2).choose_spec.symm
      have h1 := (H.im_integral x₁.1 x₁.2 y.1 y.2).choose_spec.symm
      have h2 := (H.im_integral x₂.1 x₂.2 y.1 y.2).choose_spec.symm
      rw [Int.cast_add, h12, h1, h2]
      simp)
    (fun c x y ↦ Int.cast_injective (α := ℝ) <| by
      have hc := (H.im_integral (c • x).1 (c • x).2 y.1 y.2).choose_spec.symm
      have hx := (H.im_integral x.1 x.2 y.1 y.2).choose_spec.symm
      rw [smul_eq_mul, Int.cast_mul, hc, hx]
      have hsmul : ((c • x : L) : V) = (c : ℂ) • x.1 := by
        rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
      rw [hsmul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
        star_intCast, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero])
    (fun x y₁ y₂ ↦ Int.cast_injective (α := ℝ) <| by
      have h12 := (H.im_integral x.1 x.2 (y₁ + y₂).1 (y₁ + y₂).2).choose_spec.symm
      have h1 := (H.im_integral x.1 x.2 y₁.1 y₁.2).choose_spec.symm
      have h2 := (H.im_integral x.1 x.2 y₂.1 y₂.2).choose_spec.symm
      rw [Int.cast_add, h12, h1, h2]
      simp)
    (fun c x y ↦ Int.cast_injective (α := ℝ) <| by
      have hc := (H.im_integral x.1 x.2 (c • y).1 (c • y).2).choose_spec.symm
      have hy := (H.im_integral x.1 x.2 y.1 y.2).choose_spec.symm
      rw [smul_eq_mul, Int.cast_mul, hc, hy]
      have hsmul : ((c • y : L) : V) = (c : ℂ) • y.1 := by
        rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
      rw [hsmul, map_smul, smul_eq_mul, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero])

/-- Casting $E(x, y)$ to $\mathbb{R}$ recovers $\mathrm{Im}\,H(x, y)$ for all $x, y \in L$. -/
@[simp, grind =]
theorem coe_intImForm_apply (H : Polarization L) (x y : L) :
    ((H.intImForm x y : ℤ) : ℝ) = (H.form x.1 y.1).im :=
  (H.im_integral x.1 x.2 y.1 y.2).choose_spec.symm

/-- The integral imaginary form $E = \mathrm{Im}\,H|_L$ of a polarization is alternating. -/
theorem intImForm_isAlt (H : Polarization L) : H.intImForm.IsAlt := fun x ↦
  Int.cast_injective (α := ℝ) <| by
    rw [coe_intImForm_apply, Int.cast_zero]
    exact H.isPosSemidef.im_apply_self_eq_zero x.1

/-- Skew-symmetry of the integral imaginary form $E$: $E(y, x) = -E(x, y)$ for all $x, y \in L$. -/
theorem intImForm_skew (H : Polarization L) (x y : L) :
    H.intImForm y x = -H.intImForm x y :=
  (H.intImForm_isAlt.neg_eq x y).symm

/-- When $L$ spans $V$ over $\mathbb{R}$, the integral imaginary form $E = \mathrm{Im}\,H|_L$ of a
polarization $H$ is nondegenerate on $L$. -/
theorem intImForm_nondegenerate [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] (H : Polarization L) : H.intImForm.Nondegenerate := by
  have hsep : H.intImForm.SeparatingLeft := fun x hx ↦ by
    let φ : V →ₗ[ℝ] ℝ :=
      { toFun w := (H.form x.1 w).im
        map_add' w₁ w₂ := by simp
        map_smul' r w := by
          change (H.form x.1 (r • w)).im = r * (H.form x.1 w).im
          rw [← algebraMap_smul ℂ r w, map_smul, Complex.coe_algebraMap, smul_eq_mul,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] }
    have hker_le : (L : Set V) ⊆ LinearMap.ker φ := fun y hy ↦ by
      change (H.form x.1 y).im = 0
      rw [← H.coe_intImForm_apply x ⟨y, hy⟩, hx ⟨y, hy⟩, Int.cast_zero]
    have hker_top : LinearMap.ker φ = ⊤ := by
      rw [← top_le_iff, ← IsZLattice.span_top (K := ℝ) (L := L), Submodule.span_le]
      exact hker_le
    have hI : φ (Complex.I • x.1) = 0 := LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
    have hre : (H.form x.1 x.1).re = 0 := by
      simpa [φ, map_smul, smul_eq_mul, Complex.mul_im] using hI
    by_contra hx0
    have hx_val : x.1 ≠ 0 := Submodule.coe_eq_zero.not.mpr hx0
    have hpos : 0 < (H.form x.1 x.1).re := H.isPosDef.re_apply_self_pos hx_val
    linarith
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by rw [H.intImForm_skew, hy x, neg_zero]⟩

end Polarization

end PolarizationAndImForm

section FrobeniusMatrixInvariants

/-- Interleaving equivalence `(Fin g ⊕ Fin g) ≃ Fin (2 * g)` sending `inl i` to `2 * i` and
`inr i` to `2 * i + 1`. -/
def frobeniusFinEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin (2 * g) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
  invFun k := if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · have hm : (2 * i.1) % 2 = 0 := by omega
      simp only [Sum.elim_inl, hm, ↓reduceIte]
      congr 1; ext; change (2 * i.1) / 2 = i.1; omega
    · have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inr, hm, ↓reduceIte]
      congr 1; ext; change (2 * i.1 + 1) / 2 = i.1; omega
  right_inv k := by
    by_cases hm : k.1 % 2 = 0
    · simp only [hm, ↓reduceIte, Sum.elim_inl]
      ext; change 2 * (k.1 / 2) = k.1; omega
    · simp only [hm, ↓reduceIte, Sum.elim_inr]
      ext; change 2 * (k.1 / 2) + 1 = k.1; omega

@[simp]
theorem frobeniusFinEquiv_inl_val {g : ℕ} (i : Fin g) :
    ((frobeniusFinEquiv g (Sum.inl i) : Fin (2 * g)) : ℕ) = 2 * i.1 := by rfl

@[simp]
theorem frobeniusFinEquiv_inr_val {g : ℕ} (i : Fin g) :
    ((frobeniusFinEquiv g (Sum.inr i) : Fin (2 * g)) : ℕ) = 2 * i.1 + 1 := by rfl

private theorem frobeniusFinEquiv_symm_elim {g : ℕ} (d : Fin g → ℤ) (k : Fin (2 * g)) :
    Sum.elim d d ((frobeniusFinEquiv g).symm k) = d ⟨k.1 / 2, by omega⟩ := by
  change Sum.elim d d (if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, _⟩ else Sum.inr ⟨k.1 / 2, _⟩) = _
  split_ifs <;> rfl

private theorem smithBlock_eq_diagonal {n : ℕ} (c : Fin n → ℤ) :
    smithBlock (n := n) (m := n) c = Matrix.diagonal c := by
  ext i j
  change Matrix.rectDiagonal n n c i j = Matrix.diagonal c i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ rfl i.isLt, Matrix.diagonal_apply_eq]
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rw [Matrix.rectDiagonal_apply_ne _ _ _ hval, Matrix.diagonal_apply_ne _ hij]

private theorem areEquivalent_reindex_frobeniusBlock {g : ℕ} (d : Fin g → ℤ) :
    AreEquivalent
      (Matrix.reindex (frobeniusFinEquiv g) (frobeniusFinEquiv g)
        (LinearMap.BilinForm.frobeniusBlock d))
      (smithBlock (n := 2 * g) (m := 2 * g) fun k : Fin (2 * g) ↦ d ⟨k.1 / 2, by omega⟩) := by
  let Jgl : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℤ :=
    ⟨Matrix.J (Fin g) ℤ, -Matrix.J (Fin g) ℤ,
      by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg],
      by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg]⟩
  have hJ : (Jgl : Matrix _ _ ℤ) * LinearMap.BilinForm.frobeniusBlock d =
      Matrix.diagonal (Sum.elim d d) := by
    change Matrix.J (Fin g) ℤ * _ = _
    rw [Matrix.J, LinearMap.BilinForm.frobeniusBlock_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, neg_neg,
      Matrix.mul_zero]
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
  let e := frobeniusFinEquiv g
  let U : GL (Fin (2 * g)) ℤ := e.reindexGL ℤ Jgl
  rw [areEquivalent_iff]
  refine ⟨U, 1, ?_⟩
  rw [Units.val_one, Matrix.mul_one, smithBlock_eq_diagonal]
  have hU : (U : Matrix _ _ ℤ) = Matrix.reindex e e (Jgl : Matrix _ _ ℤ) :=
    Equiv.coe_reindexGL e ℤ Jgl
  rw [hU]
  have hmul : Matrix.reindex e e (Jgl : Matrix _ _ ℤ) *
      Matrix.reindex e e (LinearMap.BilinForm.frobeniusBlock d) =
      Matrix.reindex e e ((Jgl : Matrix _ _ ℤ) * LinearMap.BilinForm.frobeniusBlock d) := by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [hmul, hJ, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext k
  exact (frobeniusFinEquiv_symm_elim d k).symm

private theorem rank_and_invariantFactor_of_areEquivalent_double {g : ℕ}
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) {d : Fin g → ℤ}
    (hd_pos : ∀ i : Fin g, 0 < d i)
    (hd_dvd : ∀ i j : Fin g, i ≤ j → d i ∣ d j)
    (heqv : AreEquivalent A
      (smithBlock (n := 2 * g) (m := 2 * g) fun k : Fin (2 * g) ↦ d ⟨k.1 / 2, by omega⟩)) :
    matrixRank A = 2 * g ∧
      ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * g),
        invariantFactor A m = d ⟨(m - 1) / 2, by omega⟩ := by
  let c : Fin (2 * g) → ℤ := fun k ↦ d ⟨k.1 / 2, by omega⟩
  have hc_pos : ∀ k : Fin (2 * g), 0 < c k := fun k ↦ hd_pos _
  have hc_dvd : ∀ k₁ k₂ : Fin (2 * g), k₁ ≤ k₂ → c k₁ ∣ c k₂ := fun k₁ k₂ hk ↦
    hd_dvd _ _ (by rw [Fin.le_def] at hk ⊢; exact Nat.div_le_div_right hk)
  let hsnf := smithNormalForm_exists_unique A
  have hspec := hsnf.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hr_eq, -⟩ := hspec.2.2.2.2 (2 * g) le_rfl le_rfl c hc_pos hc_dvd heqv
  have hrank : matrixRank A = 2 * g := by
    rw [matrixRank_def]
    exact hspec.1.symm.trans hr_eq
  have hdiv : ∀ k : ℕ, detDivisor A k =
      detDivisor (smithBlock (n := 2 * g) (m := 2 * g) c) k :=
    ((areEquivalent_iff_detDivisor_eq_and_type_eq A _).out 1 2).mp heqv
  refine ⟨hrank, fun m hm1 hm2 ↦ ?_⟩
  have hm_div : detDivisor (smithBlock (n := 2 * g) (m := 2 * g) c) m =
      ∏ i : Fin m, c ⟨i, lt_of_lt_of_le i.isLt hm2⟩ :=
    Matrix.detDivisor_rectDiagonal_of_le le_rfl le_rfl hc_pos hc_dvd hm2
  have hm1_div : detDivisor (smithBlock (n := 2 * g) (m := 2 * g) c) (m - 1) =
      ∏ i : Fin (m - 1), c ⟨i, lt_of_lt_of_le i.isLt (by omega)⟩ :=
    Matrix.detDivisor_rectDiagonal_of_le le_rfl le_rfl hc_pos hc_dvd (by omega)
  rw [invariantFactor_eq_ediv A hm1 (hrank.symm ▸ hm2), hdiv m, hdiv (m - 1), hm_div, hm1_div]
  have hm_eq : m - 1 + 1 = m := by omega
  let e : Fin m ≃ Fin (m - 1 + 1) := finCongr hm_eq.symm
  have hprod : (∏ i : Fin m, c ⟨i, lt_of_lt_of_le i.isLt hm2⟩) =
      (∏ i : Fin (m - 1), c ⟨i, lt_of_lt_of_le i.isLt (by omega)⟩) *
        c ⟨m - 1, by omega⟩ := by
    rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
    congr 1
  have hpos : (∏ i : Fin (m - 1), c ⟨i, lt_of_lt_of_le i.isLt (by omega)⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hc_pos _).ne'
  rw [hprod, Int.mul_ediv_cancel_left _ hpos]

/-- The matrix rank of `frobeniusBlock d` (for positive $d_1 \mid \cdots \mid d_g$) equals $2g$. -/
theorem matrixRank_reindex_frobeniusBlock {g : ℕ} {d : Fin g → ℤ}
    (hd_pos : ∀ i : Fin g, 0 < d i) (hd_dvd : ∀ i j : Fin g, i ≤ j → d i ∣ d j) :
    matrixRank (Matrix.reindex (frobeniusFinEquiv g) (frobeniusFinEquiv g)
      (LinearMap.BilinForm.frobeniusBlock d)) = 2 * g :=
  (rank_and_invariantFactor_of_areEquivalent_double _ hd_pos hd_dvd
    (areEquivalent_reindex_frobeniusBlock d)).1

/-- The $m$-th invariant factor ($1 \le m \le 2g$) of `frobeniusBlock d` is
$d_{\lfloor (m - 1) / 2 \rfloor + 1}$. -/
theorem invariantFactor_reindex_frobeniusBlock {g : ℕ} {d : Fin g → ℤ}
    (hd_pos : ∀ i : Fin g, 0 < d i) (hd_dvd : ∀ i j : Fin g, i ≤ j → d i ∣ d j)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * g) :
    invariantFactor (Matrix.reindex (frobeniusFinEquiv g) (frobeniusFinEquiv g)
      (LinearMap.BilinForm.frobeniusBlock d)) m = d ⟨(m - 1) / 2, by omega⟩ :=
  (rank_and_invariantFactor_of_areEquivalent_double _ hd_pos hd_dvd
    (areEquivalent_reindex_frobeniusBlock d)).2 m hm1 hm2

/-- The matrix type of `frobeniusBlock d` (for positive $d_1 \mid \cdots \mid d_g$) is
$(d_1, d_1, d_2, d_2, \ldots, d_g, d_g)$. -/
theorem matrixType_reindex_frobeniusBlock {g : ℕ} {d : Fin g → ℤ}
    (hd_pos : ∀ i : Fin g, 0 < d i) (hd_dvd : ∀ i j : Fin g, i ≤ j → d i ∣ d j) :
    matrixType (Matrix.reindex (frobeniusFinEquiv g) (frobeniusFinEquiv g)
      (LinearMap.BilinForm.frobeniusBlock d)) =
      List.ofFn fun m : Fin (2 * g) ↦ d ⟨m.1 / 2, by omega⟩ := by
  have hr := matrixRank_reindex_frobeniusBlock hd_pos hd_dvd
  refine List.ext_getElem (by rw [matrixType_length, hr, List.length_ofFn]) fun m hm₁ hm₂ ↦ ?_
  rw [matrixType_getElem, List.getElem_ofFn]
  have hm_le : m + 1 ≤ 2 * g := by simp only [matrixType_length, hr] at hm₁; omega
  rw [invariantFactor_reindex_frobeniusBlock hd_pos hd_dvd (by omega) hm_le]
  exact congrArg d (Fin.ext (by change (m + 1 - 1) / 2 = m / 2; omega))

end FrobeniusMatrixInvariants

section PolarizationTypeAndDivisors

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Frobenius normal form of a polarization**: there exist a $\mathbb{Z}$-basis of $L$ indexed
by `Fin g ⊕ Fin g` ($g = \dim_{\mathbb{C}} V$) and unique positive integers
$d_1 \mid d_2 \mid \cdots \mid d_g$ in which the integral imaginary form $E = \mathrm{Im}\,H|_L$
has matrix `frobeniusBlock d`. -/
theorem Polarization.exists_frobenius_basis (H : Polarization L) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V)) ℤ L)
      (d : Fin (Module.finrank ℂ V) → ℤ),
      (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      LinearMap.BilinForm.toMatrix b H.intImForm = LinearMap.BilinForm.frobeniusBlock d ∧
      ∀ (b' : Module.Basis (Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V)) ℤ L)
        (d' : Fin (Module.finrank ℂ V) → ℤ),
        (∀ i, 0 < d' i) → (∀ i j, i ≤ j → d' i ∣ d' j) →
        LinearMap.BilinForm.toMatrix b' H.intImForm = LinearMap.BilinForm.frobeniusBlock d' →
        d' = d := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  obtain ⟨g', hg', b, d, hd_pos, hd_dvd, hmat⟩ :=
    H.intImForm_isAlt.exists_frobenius_normal_form H.intImForm_nondegenerate
  have hg_eq : g' = Module.finrank ℂ V := by
    have hrank := finrank_int_lattice_eq_two_mul_finrank_complex L
    omega
  subst hg_eq
  refine ⟨b, d, hd_pos, hd_dvd, hmat, fun b' d' hd'_pos hd'_dvd hmat' ↦ ?_⟩
  exact LinearMap.BilinForm.IsAlt.frobenius_normal_form_unique hmat' hmat
    hd'_pos hd_pos hd'_dvd hd_dvd

/-- The $k$-th **invariant factor** $d_k$ of a polarization $H$ on a complex torus $T = V / L$ of
dimension $g = \dim_{\mathbb{C}} V$ ($1 \le k \le g$, and $0$ for $k = 0$ or $k > g$). -/
noncomputable def polarizationInvariantFactor (H : Polarization L) (k : ℕ) : ℤ :=
  if hk : 1 ≤ k ∧ k ≤ Module.finrank ℂ V then
    H.exists_frobenius_basis.choose_spec.choose ⟨k - 1, by omega⟩
  else 0

theorem polarizationInvariantFactor_def (H : Polarization L) (k : ℕ) :
    polarizationInvariantFactor H k =
      if hk : 1 ≤ k ∧ k ≤ Module.finrank ℂ V then
        H.exists_frobenius_basis.choose_spec.choose ⟨k - 1, by omega⟩
      else 0 := by rfl

@[simp]
theorem polarizationInvariantFactor_zero (H : Polarization L) :
    polarizationInvariantFactor H 0 = 0 := by
  simp [polarizationInvariantFactor_def]

theorem polarizationInvariantFactor_eq_zero_of_finrank_lt (H : Polarization L) {k : ℕ}
    (hk : Module.finrank ℂ V < k) : polarizationInvariantFactor H k = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ Module.finrank ℂ V) := by omega
  simp [polarizationInvariantFactor_def, hnot]

/-- If a $\mathbb{Z}$-basis `b` puts $E = \mathrm{Im}\,H|_L$ into `frobeniusBlock d` with positive
$d_1 \mid \cdots \mid d_g$, then `polarizationInvariantFactor H k = d ⟨k - 1, _⟩` for
$1 \le k \le g$. -/
theorem polarizationInvariantFactor_eq_of_toMatrix_eq_frobeniusBlock (H : Polarization L)
    {b : Module.Basis (Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V)) ℤ L}
    {d : Fin (Module.finrank ℂ V) → ℤ}
    (hd_pos : ∀ i, 0 < d i) (hd_dvd : ∀ i j, i ≤ j → d i ∣ d j)
    (hmat : LinearMap.BilinForm.toMatrix b H.intImForm = LinearMap.BilinForm.frobeniusBlock d)
    {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H k = d ⟨k - 1, by omega⟩ := by
  have heq := H.exists_frobenius_basis.choose_spec.choose_spec.2.2.2 b d hd_pos hd_dvd hmat
  have hk : 1 ≤ k ∧ k ≤ Module.finrank ℂ V := ⟨hk1, hkg⟩
  simp [polarizationInvariantFactor_def, hk, heq]

/-- Positivity of the polarization invariant factors $d_k$ for $1 \le k \le \dim_{\mathbb{C}} V$. -/
theorem polarizationInvariantFactor_pos (H : Polarization L) {k : ℕ} (hk1 : 1 ≤ k)
    (hkg : k ≤ Module.finrank ℂ V) : 0 < polarizationInvariantFactor H k := by
  have hk : 1 ≤ k ∧ k ≤ Module.finrank ℂ V := ⟨hk1, hkg⟩
  simp only [polarizationInvariantFactor_def, hk]
  exact H.exists_frobenius_basis.choose_spec.choose_spec.1 _

/-- Divisibility $d_i \mid d_j$ of polarization invariant factors for
$1 \le i \le j \le \dim_{\mathbb{C}} V$. -/
theorem polarizationInvariantFactor_dvd_of_le (H : Polarization L) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hjg : j ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H i ∣ polarizationInvariantFactor H j := by
  have hi : 1 ≤ i ∧ i ≤ Module.finrank ℂ V := ⟨hi1, hij.trans hjg⟩
  have hj : 1 ≤ j ∧ j ≤ Module.finrank ℂ V := ⟨hi1.trans hij, hjg⟩
  simp only [polarizationInvariantFactor_def, hi, hj]
  exact H.exists_frobenius_basis.choose_spec.choose_spec.2.1 _ _ (by rw [Fin.le_def]; dsimp; omega)

/-- Consecutive divisibility $d_k \mid d_{k+1}$ for $1 \le k$ and
$k + 1 \le \dim_{\mathbb{C}} V$. -/
theorem polarizationInvariantFactor_dvd_succ (H : Polarization L) {k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k + 1 ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H k ∣ polarizationInvariantFactor H (k + 1) :=
  polarizationInvariantFactor_dvd_of_le H hk1 (Nat.le_succ k) hkg

/-- The **type** $(d_1, \ldots, d_g)$ of a polarization $H$ on a complex torus $T = V / L$ of
dimension $g = \dim_{\mathbb{C}} V$. -/
noncomputable def polarizationType (H : Polarization L) : List ℤ :=
  List.ofFn fun i : Fin (Module.finrank ℂ V) ↦ polarizationInvariantFactor H (i.1 + 1)

theorem polarizationType_def (H : Polarization L) :
    polarizationType H =
      List.ofFn fun i : Fin (Module.finrank ℂ V) ↦ polarizationInvariantFactor H (i.1 + 1) := by
  rfl

@[simp]
theorem polarizationType_length (H : Polarization L) :
    (polarizationType H).length = Module.finrank ℂ V := by
  simp [polarizationType_def]

@[simp]
theorem polarizationType_getElem (H : Polarization L) (k : ℕ)
    (hk : k < (polarizationType H).length) :
    (polarizationType H)[k] = polarizationInvariantFactor H (k + 1) := by
  simp [polarizationType_def]

/-- If a $\mathbb{Z}$-basis `b` puts $E = \mathrm{Im}\,H|_L$ into `frobeniusBlock d` with positive
$d_1 \mid \cdots \mid d_g$, then `polarizationType H = List.ofFn d`. -/
theorem polarizationType_eq_of_toMatrix_eq_frobeniusBlock (H : Polarization L)
    {b : Module.Basis (Fin (Module.finrank ℂ V) ⊕ Fin (Module.finrank ℂ V)) ℤ L}
    {d : Fin (Module.finrank ℂ V) → ℤ}
    (hd_pos : ∀ i, 0 < d i) (hd_dvd : ∀ i j, i ≤ j → d i ∣ d j)
    (hmat : LinearMap.BilinForm.toMatrix b H.intImForm = LinearMap.BilinForm.frobeniusBlock d) :
    polarizationType H = List.ofFn d := by
  rw [polarizationType_def]
  congr 1
  funext i
  exact polarizationInvariantFactor_eq_of_toMatrix_eq_frobeniusBlock H hd_pos hd_dvd hmat
    (by omega) (by omega)

/-- The **exponent** $e(H) := d_g$ of a polarization $H$ on a complex torus $T = V / L$ of
dimension $g = \dim_{\mathbb{C}} V$. -/
noncomputable def polarizationExponent (H : Polarization L) : ℤ :=
  polarizationInvariantFactor H (Module.finrank ℂ V)

theorem polarizationExponent_def (H : Polarization L) :
    polarizationExponent H = polarizationInvariantFactor H (Module.finrank ℂ V) := by rfl

/-- On a positive-dimensional complex torus (`[Nontrivial V]`), the exponent $e(H) = d_g$ of any
polarization $H$ is strictly positive. -/
theorem polarizationExponent_pos [Nontrivial V] (H : Polarization L) :
    0 < polarizationExponent H := by
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hg : 1 ≤ Module.finrank ℂ V := Module.finrank_pos
  rw [polarizationExponent_def]
  exact polarizationInvariantFactor_pos H hg le_rfl

/-- Every invariant factor $d_k$ ($1 \le k \le \dim_{\mathbb{C}} V$) divides the polarization
exponent $e(H) = d_g$. -/
theorem polarizationInvariantFactor_dvd_polarizationExponent (H : Polarization L) {k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H k ∣ polarizationExponent H := by
  rw [polarizationExponent_def]
  exact polarizationInvariantFactor_dvd_of_le H hk1 hkg le_rfl

private theorem areEquivalent_toMatrix_intImForm_smithBlock (H : Polarization L)
    (lam : Module.Basis (Fin (2 * Module.finrank ℂ V)) ℤ L) :
    AreEquivalent (LinearMap.BilinForm.toMatrix lam H.intImForm)
      (smithBlock (n := 2 * Module.finrank ℂ V) (m := 2 * Module.finrank ℂ V)
        fun m : Fin (2 * Module.finrank ℂ V) ↦
          H.exists_frobenius_basis.choose_spec.choose ⟨m.1 / 2, by omega⟩) := by
  let b₀ := H.exists_frobenius_basis.choose
  let d := H.exists_frobenius_basis.choose_spec.choose
  have hmat : LinearMap.BilinForm.toMatrix b₀ H.intImForm = LinearMap.BilinForm.frobeniusBlock d :=
    H.exists_frobenius_basis.choose_spec.choose_spec.2.2.1
  let e := frobeniusFinEquiv (Module.finrank ℂ V)
  let b₁ : Module.Basis (Fin (2 * Module.finrank ℂ V)) ℤ L := b₀.reindex e
  have hb₁ : LinearMap.BilinForm.toMatrix b₁ H.intImForm =
      Matrix.reindex e e (LinearMap.BilinForm.frobeniusBlock d) := by
    rw [← hmat]
    ext i j
    simp [b₁, LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply]
  have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₁ lam H.intImForm
  let P : GL (Fin (2 * Module.finrank ℂ V)) ℤ :=
    ⟨b₁.toMatrix lam, lam.toMatrix b₁, b₁.toMatrix_mul_toMatrix_flip lam,
      lam.toMatrix_mul_toMatrix_flip b₁⟩
  let Pt : GL (Fin (2 * Module.finrank ℂ V)) ℤ :=
    ⟨(b₁.toMatrix lam)ᵀ, (lam.toMatrix b₁)ᵀ,
      by rw [← Matrix.transpose_mul, lam.toMatrix_mul_toMatrix_flip b₁, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, b₁.toMatrix_mul_toMatrix_flip lam, Matrix.transpose_one]⟩
  have heqv₁ : AreEquivalent (LinearMap.BilinForm.toMatrix b₁ H.intImForm)
      (LinearMap.BilinForm.toMatrix lam H.intImForm) :=
    areEquivalent_iff.mpr ⟨Pt, P, hchange.symm⟩
  rw [hb₁] at heqv₁
  exact heqv₁.symm.trans (areEquivalent_reindex_frobeniusBlock d)

/-- In any $\mathbb{Z}$-basis of $L$, the matrix $[E]$ of $E = \mathrm{Im}\,H|_L$ has rank
$2 \dim_{\mathbb{C}} V$. -/
theorem matrixRank_toMatrix_intImForm {n : ℕ} (H : Polarization L)
    (lam : Module.Basis (Fin n) ℤ L) :
    matrixRank (LinearMap.BilinForm.toMatrix lam H.intImForm) = 2 * Module.finrank ℂ V := by
  obtain rfl := fin_basis_int_lattice_eq lam
  exact (rank_and_invariantFactor_of_areEquivalent_double _
    H.exists_frobenius_basis.choose_spec.choose_spec.1
    H.exists_frobenius_basis.choose_spec.choose_spec.2.1
    (areEquivalent_toMatrix_intImForm_smithBlock H lam)).1

/-- In any $\mathbb{Z}$-basis of $L$, the matrix $[E]$ of $E = \mathrm{Im}\,H|_L$ has type
$(d_1, d_1, d_2, d_2, \ldots, d_g, d_g)$. -/
theorem matrixType_toMatrix_intImForm {n : ℕ} (H : Polarization L)
    (lam : Module.Basis (Fin n) ℤ L) :
    matrixType (LinearMap.BilinForm.toMatrix lam H.intImForm) =
      List.ofFn fun m : Fin (2 * Module.finrank ℂ V) ↦
        polarizationInvariantFactor H (m.1 / 2 + 1) := by
  obtain rfl := fin_basis_int_lattice_eq lam
  have hboth := rank_and_invariantFactor_of_areEquivalent_double _
    H.exists_frobenius_basis.choose_spec.choose_spec.1
    H.exists_frobenius_basis.choose_spec.choose_spec.2.1
    (areEquivalent_toMatrix_intImForm_smithBlock H lam)
  refine List.ext_getElem (by rw [matrixType_length, hboth.1, List.length_ofFn]) fun m hm₁ hm₂ ↦ ?_
  rw [matrixType_getElem, List.getElem_ofFn]
  have hm_le : m + 1 ≤ 2 * Module.finrank ℂ V := by
    simp only [matrixType_length, hboth.1] at hm₁; omega
  rw [hboth.2 (m + 1) (by omega) hm_le]
  have hk : 1 ≤ m / 2 + 1 ∧ m / 2 + 1 ≤ Module.finrank ℂ V := ⟨by omega, by omega⟩
  simp only [polarizationInvariantFactor_def, hk]
  exact congrArg H.exists_frobenius_basis.choose_spec.choose
    (Fin.ext (by change (m + 1 - 1) / 2 = m / 2 + 1 - 1; omega))

/-- Basis-independent matrix formula $d_k = d_{2k}([E])$ for $1 \le k \le \dim_{\mathbb{C}} V$ and
any $\mathbb{Z}$-basis `lam` of $L$. -/
theorem polarizationInvariantFactor_eq_invariantFactor_toMatrix {n : ℕ} (H : Polarization L)
    (lam : Module.Basis (Fin n) ℤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H k =
      invariantFactor (LinearMap.BilinForm.toMatrix lam H.intImForm) (2 * k) := by
  obtain rfl := fin_basis_int_lattice_eq lam
  have hinv := (rank_and_invariantFactor_of_areEquivalent_double _
    H.exists_frobenius_basis.choose_spec.choose_spec.1
    H.exists_frobenius_basis.choose_spec.choose_spec.2.1
    (areEquivalent_toMatrix_intImForm_smithBlock H lam)).2 (2 * k) (by omega) (by omega)
  have hk : 1 ≤ k ∧ k ≤ Module.finrank ℂ V := ⟨hk1, hkg⟩
  rw [hinv]
  simp only [polarizationInvariantFactor_def, hk]
  exact congrArg H.exists_frobenius_basis.choose_spec.choose
    (Fin.ext (by change k - 1 = (2 * k - 1) / 2; omega))

/-- Odd-index invariant factors of $[E]$ also equal $d_k$:
$d_{2k-1}([E]) = d_k$ for $1 \le k \le \dim_{\mathbb{C}} V$ and any $\mathbb{Z}$-basis `lam` of
$L$. -/
theorem invariantFactor_toMatrix_intImForm_odd {n : ℕ} (H : Polarization L)
    (lam : Module.Basis (Fin n) ℤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    invariantFactor (LinearMap.BilinForm.toMatrix lam H.intImForm) (2 * k - 1) =
      polarizationInvariantFactor H k := by
  obtain rfl := fin_basis_int_lattice_eq lam
  have hinv := (rank_and_invariantFactor_of_areEquivalent_double _
    H.exists_frobenius_basis.choose_spec.choose_spec.1
    H.exists_frobenius_basis.choose_spec.choose_spec.2.1
    (areEquivalent_toMatrix_intImForm_smithBlock H lam)).2 (2 * k - 1) (by omega) (by omega)
  have hk : 1 ≤ k ∧ k ≤ Module.finrank ℂ V := ⟨hk1, hkg⟩
  rw [hinv]
  simp only [polarizationInvariantFactor_def, hk]
  exact congrArg H.exists_frobenius_basis.choose_spec.choose
    (Fin.ext (by change (2 * k - 1 - 1) / 2 = k - 1; omega))

/-- Determinantal-divisor quotient formula
$d_k = \delta_{2k}([E]) / \delta_{2k-1}([E])$ for $1 \le k \le \dim_{\mathbb{C}} V$ and any
$\mathbb{Z}$-basis `lam` of $L$. -/
theorem polarizationInvariantFactor_eq_ediv_detDivisor {n : ℕ} (H : Polarization L)
    (lam : Module.Basis (Fin n) ℤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H k =
      detDivisor (LinearMap.BilinForm.toMatrix lam H.intImForm) (2 * k) /
        detDivisor (LinearMap.BilinForm.toMatrix lam H.intImForm) (2 * k - 1) := by
  rw [polarizationInvariantFactor_eq_invariantFactor_toMatrix H lam hk1 hkg,
    invariantFactor_eq_ediv _ (by omega)
      (by rw [matrixRank_toMatrix_intImForm H lam]; omega)]

end PolarizationTypeAndDivisors

section AssociatedIsogeny

/-- The complex dimension of the dual complex torus space $\Omega(V)$ equals
$\dim_{\mathbb{C}} V$. -/
theorem finrank_complex_dualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] :
    Module.finrank ℂ (Complex.DualTorusSpace V) = Module.finrank ℂ V := by
  have h1 := finrank_real_eq_two_mul_finrank_complex (Complex.DualTorusSpace V)
  have h2 := finrank_real_eq_two_mul_finrank_complex V
  have h3 : Module.finrank ℝ (Complex.DualTorusSpace V) = Module.finrank ℝ V := by
    rw [(Complex.dualTorusSpaceRealEquiv V).finrank_eq,
      ← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V).finrank_eq,
      Subspace.dual_finrank_eq]
  omega

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V}

/-- The $\mathbb{C}$-linear map $V \to \Omega(V)$ associated to a polarization $H$, sending
$v \in V$ to the continuous conjugate-linear functional $w \mapsto H(w, v)$. -/
noncomputable def Polarization.associatedLinearMap (H : Polarization L) :
    V →ₗ[ℂ] Complex.DualTorusSpace V where
  toFun v := Complex.DualTorusSpace.ofContinuousLinearMap
    { toLinearMap := H.form.flip v
      cont := by
        let ψ : V →ₗ[ℝ] ℂ :=
          { toFun w := H.form w v
            map_add' w₁ w₂ := by simp
            map_smul' r w := by
              change H.form (r • w) v = r • H.form w v
              rw [← algebraMap_smul ℂ r w, map_smulₛₗ, LinearMap.smul_apply,
                Complex.coe_algebraMap, Complex.conj_ofReal, smul_eq_mul, Complex.real_smul] }
        exact ψ.continuous_of_finiteDimensional }
  map_add' v₁ v₂ := by
    ext w
    exact map_add (H.form w) v₁ v₂
  map_smul' c v := by
    ext w
    exact (H.form w).map_smul c v

@[simp, grind =]
theorem Polarization.associatedLinearMap_apply (H : Polarization L) (v w : V) :
    H.associatedLinearMap v w = H.form w v := by rfl

/-- Injectivity of the $\mathbb{C}$-linear map $v \mapsto H(\cdot, v)$ associated to a
polarization $H$. -/
theorem Polarization.associatedLinearMap_injective (H : Polarization L) :
    Injective H.associatedLinearMap := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hvv : H.form v v = 0 := by
    simpa using DFunLike.congr_fun (LinearMap.mem_ker.mp hv) v
  exact H.isPosDef.apply_self_eq_zero_iff.mp hvv

/-- Bijectivity of the $\mathbb{C}$-linear map $V \to \Omega(V)$ associated to a polarization
$H$. -/
theorem Polarization.associatedLinearMap_bijective (H : Polarization L) :
    Bijective H.associatedLinearMap := by
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hinj := H.associatedLinearMap_injective
  have hsurj : Surjective H.associatedLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_complex_dualTorusSpace V).symm).mp hinj
  exact ⟨hinj, hsurj⟩

/-- The $\mathbb{C}$-linear map associated to a polarization $H$ sends the lattice $L$ into the
dual lattice $L^\vee \le \Omega(V)$. -/
theorem Polarization.map_associatedLinearMap_le_dualLattice (H : Polarization L) :
    L.map (H.associatedLinearMap.restrictScalars ℤ) ≤ Complex.dualLattice L := by
  rintro ℓ ⟨y, hy, rfl⟩
  rw [Complex.mem_dualLattice_iff]
  intro x hx
  exact H.im_integral x hx y hy

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- The **associated isogeny** $\lambda_H : V / L \to \Omega(V) / L^\vee$ from a polarized complex
torus $T = V / L$ to its dual complex torus $\widehat{T} = \Omega(V) / L^\vee$. -/
noncomputable def Polarization.associatedIsogeny (H : Polarization L) :
    Complex.ComplexTorusHom L (Complex.dualLattice L) :=
  Complex.ComplexTorusHom.ofLinearMap L (Complex.dualLattice L) H.associatedLinearMap
    H.map_associatedLinearMap_le_dualLattice

theorem Polarization.associatedIsogeny_def (H : Polarization L) :
    H.associatedIsogeny =
      Complex.ComplexTorusHom.ofLinearMap L (Complex.dualLattice L) H.associatedLinearMap
        H.map_associatedLinearMap_le_dualLattice := by rfl

@[simp]
theorem Polarization.analyticRep_associatedIsogeny (H : Polarization L) :
    H.associatedIsogeny.analyticRep = H.associatedLinearMap := by
  rw [Polarization.associatedIsogeny_def, Complex.ComplexTorusHom.analyticRep_ofLinearMap]

@[grind =]
theorem Polarization.associatedIsogeny_apply_mk (H : Polarization L) (v : V) :
    H.associatedIsogeny (Quotient.mk (AddAction.orbitRel L V) v) =
      Quotient.mk (AddAction.orbitRel (Complex.dualLattice L) (Complex.DualTorusSpace V))
        (H.associatedLinearMap v) := by
  rw [Polarization.associatedIsogeny_def, Complex.ComplexTorusHom.ofLinearMap_apply_mk]

/-- In any finite $\mathbb{Z}$-basis $\lambda$ of $L$ and its dual $\mathbb{Z}$-basis
$\lambda^\vee$ of $L^\vee$, the rational representation matrix $[\rho_r(\lambda_H)]$ coincides with
the matrix $[E]$ of the imaginary part $E = \mathrm{Im}\,H|_L$. -/
theorem rationalRep_toMatrix_associatedIsogeny_eq_intImForm {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Polarization L) (lam : Module.Basis ι ℤ L) :
    LinearMap.toMatrix lam (Complex.dualBasis lam) H.associatedIsogeny.rationalRep =
      LinearMap.BilinForm.toMatrix lam H.intImForm := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
  apply Int.cast_injective (α := ℝ)
  let y : Complex.dualLattice L := H.associatedIsogeny.rationalRep (lam j)
  have hy_coe : (y : Complex.DualTorusSpace V) = H.associatedLinearMap (lam j : V) := by
    rw [← H.analyticRep_associatedIsogeny]
    exact H.associatedIsogeny.coe_rationalRep_apply (lam j)
  have hy_im : ((y : Complex.DualTorusSpace V) (lam i : V)).im =
      ((H.intImForm (lam i) (lam j) : ℤ) : ℝ) := by
    rw [hy_coe, H.associatedLinearMap_apply, H.coe_intImForm_apply]
  have hy_sum : y = ∑ k : ι, ((Complex.dualBasis lam).repr y k) • Complex.dualBasis lam k :=
    ((Complex.dualBasis lam).sum_repr y).symm
  have hcoe_sum : (y : Complex.DualTorusSpace V) =
      ∑ k : ι, (((Complex.dualBasis lam).repr y k : ℤ) : ℝ) •
        (Complex.dualBasis lam k : Complex.DualTorusSpace V) := by
    conv_lhs => rw [hy_sum]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
  rw [hcoe_sum] at hy_im
  have hlhs : ((∑ k : ι, (((Complex.dualBasis lam).repr y k : ℤ) : ℝ) •
      (Complex.dualBasis lam k : Complex.DualTorusSpace V)) (lam i : V)).im =
      (((Complex.dualBasis lam).repr y i : ℤ) : ℝ) := by
    rw [FunLike.coe_sum, Finset.sum_apply, Complex.im_sum,
      Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    · rw [smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.dualBasis_apply_im]
      simp
    · rw [smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.dualBasis_apply_im]
      simp [hki]
  exact hlhs.symm.trans hy_im

/-- The homomorphism $\lambda_H : T \to \widehat{T}$ induced by a polarization $H$ is an isogeny
(surjective with finite kernel). -/
theorem isIsogeny_associatedIsogeny (H : Polarization L) : IsIsogeny H.associatedIsogeny := by
  rw [isIsogeny_iff]
  refine ⟨fun q ↦ ?_, ?_⟩
  · induction q using Quotient.inductionOn with | h ℓ =>
    obtain ⟨v, rfl⟩ := H.associatedLinearMap_bijective.surjective ℓ
    exact ⟨Quotient.mk _ v, H.associatedIsogeny_apply_mk v⟩
  · rw [finite_ker_iff_kerAnalyticSubspace_eq_bot, kerAnalyticSubspace_def,
      H.analyticRep_associatedIsogeny, LinearMap.ker_eq_bot]
    exact H.associatedLinearMap_injective

/-- The homomorphism rank of $\lambda_H$ equals $2 \dim_{\mathbb{C}} V$. -/
theorem homRank_associatedIsogeny (H : Polarization L) :
    homRank H.associatedIsogeny = 2 * Module.finrank ℂ V :=
  (finite_ker_iff_homRank_eq_two_mul_finrank H.associatedIsogeny).mp
    (isIsogeny_associatedIsogeny H).2

/-- If $H$ is a polarization of type $(d_1, \ldots, d_g)$ on a complex torus $T$ of dimension $g$,
then $d_k = d_{2k}(\lambda_H)$ for $1 \le k \le g$. -/
theorem polarizationInvariantFactor_eq_homInvariantFactor_associatedIsogeny (H : Polarization L)
    {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    polarizationInvariantFactor H k = homInvariantFactor H.associatedIsogeny (2 * k) := by
  let lam := canonicalLatticeBasis L
  rw [homInvariantFactor_eq_invariantFactor_toMatrix H.associatedIsogeny lam
      (Complex.dualBasis lam) (2 * k),
    rationalRep_toMatrix_associatedIsogeny_eq_intImForm H lam]
  exact polarizationInvariantFactor_eq_invariantFactor_toMatrix H lam hk1 hkg

/-- Odd-index invariant factors of the associated isogeny $\lambda_H$ also equal $d_k$:
$d_{2k-1}(\lambda_H) = d_k$ for $1 \le k \le \dim_{\mathbb{C}} V$. -/
theorem homInvariantFactor_associatedIsogeny_odd (H : Polarization L)
    {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ Module.finrank ℂ V) :
    homInvariantFactor H.associatedIsogeny (2 * k - 1) = polarizationInvariantFactor H k := by
  let lam := canonicalLatticeBasis L
  rw [homInvariantFactor_eq_invariantFactor_toMatrix H.associatedIsogeny lam
      (Complex.dualBasis lam) (2 * k - 1),
    rationalRep_toMatrix_associatedIsogeny_eq_intImForm H lam]
  exact invariantFactor_toMatrix_intImForm_odd H lam hk1 hkg

/-- The homomorphism type of $\lambda_H$ is $(d_1, d_1, d_2, d_2, \ldots, d_g, d_g)$. -/
theorem homType_associatedIsogeny_eq_ofFn (H : Polarization L) :
    homType H.associatedIsogeny =
      List.ofFn fun m : Fin (2 * Module.finrank ℂ V) ↦
        polarizationInvariantFactor H (m.1 / 2 + 1) := by
  let lam := canonicalLatticeBasis L
  rw [homType_eq_matrixType_toMatrix H.associatedIsogeny lam (Complex.dualBasis lam),
    rationalRep_toMatrix_associatedIsogeny_eq_intImForm H lam]
  exact matrixType_toMatrix_intImForm H lam

/-- The exponent $e(H)$ of a polarization $H$ on a complex torus $T$ of dimension $g$ equals
$d_{2g}(\lambda_H)$. -/
theorem polarizationExponent_eq_homInvariantFactor_associatedIsogeny (H : Polarization L) :
    polarizationExponent H =
      homInvariantFactor H.associatedIsogeny (2 * Module.finrank ℂ V) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with h0 | hpos
  · simp [polarizationExponent_def, h0]
  · rw [polarizationExponent_def]
    exact polarizationInvariantFactor_eq_homInvariantFactor_associatedIsogeny H hpos le_rfl

/-- Classical degree formula $\deg(\lambda_H) = (d_1 \cdots d_g)^2$ for the isogeny associated to
a polarization $H$ of type $(d_1, \ldots, d_g)$. -/
theorem homDegree_associatedIsogeny (H : Polarization L) :
    (homDegree H.associatedIsogeny : ℤ) =
      (∏ i : Fin (Module.finrank ℂ V), polarizationInvariantFactor H (i.1 + 1)) ^ 2 := by
  let f := H.associatedIsogeny
  have hf_fin : Finite f.toAddMonoidHom.ker := (isIsogeny_associatedIsogeny H).2
  let eKer := kerAddEquivOfFinite f hf_fin
  have : ∀ m : Fin (homRank f), NeZero (homInvariantFactor f (m.1 + 1)).natAbs :=
    fun m ↦ ⟨(homInvariantFactor_natAbs_pos f m).ne'⟩
  have hcard : homDegree f =
      ∏ m : Fin (homRank f), (homInvariantFactor f (m.1 + 1)).natAbs := by
    rw [homDegree_def, Nat.card_congr eKer.toEquiv, Nat.card_pi]
    simp
  have hcast : (homDegree f : ℤ) =
      ∏ m : Fin (homRank f), homInvariantFactor f (m.1 + 1) := by
    rw [hcard, Nat.cast_prod]
    exact Finset.prod_congr rfl fun m _ ↦ homInvariantFactor_natCast_natAbs f m
  rw [hcast]
  let eRank : Fin (2 * Module.finrank ℂ V) ≃ Fin (homRank f) :=
    finCongr (homRank_associatedIsogeny H).symm
  rw [← Equiv.prod_comp eRank, ← Equiv.prod_comp (frobeniusFinEquiv (Module.finrank ℂ V)),
    Fintype.prod_sum_type]
  have hleft : (∏ i : Fin (Module.finrank ℂ V),
      homInvariantFactor f ((eRank (frobeniusFinEquiv (Module.finrank ℂ V) (Sum.inl i))).1 + 1)) =
      ∏ i : Fin (Module.finrank ℂ V), polarizationInvariantFactor H (i.1 + 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hidx : (eRank (frobeniusFinEquiv (Module.finrank ℂ V) (Sum.inl i))).1 + 1 =
        2 * (i.1 + 1) - 1 := by
      change 2 * i.1 + 1 = 2 * (i.1 + 1) - 1; omega
    rw [hidx]
    exact homInvariantFactor_associatedIsogeny_odd H (by omega) (by omega)
  have hright : (∏ i : Fin (Module.finrank ℂ V),
      homInvariantFactor f ((eRank (frobeniusFinEquiv (Module.finrank ℂ V) (Sum.inr i))).1 + 1)) =
      ∏ i : Fin (Module.finrank ℂ V), polarizationInvariantFactor H (i.1 + 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hidx : (eRank (frobeniusFinEquiv (Module.finrank ℂ V) (Sum.inr i))).1 + 1 =
        2 * (i.1 + 1) := by
      change (2 * i.1 + 1) + 1 = 2 * (i.1 + 1); omega
    rw [hidx]
    exact (polarizationInvariantFactor_eq_homInvariantFactor_associatedIsogeny H
      (by omega) (by omega)).symm
  rw [hleft, hright, sq]

/-- Classical exponent identity $e(\lambda_H) = e(H) = d_g$ on any positive-dimensional polarized
complex torus (`[Nontrivial V]`). -/
theorem homExponent_associatedIsogeny [Nontrivial V] (H : Polarization L) :
    (homExponent H.associatedIsogeny : ℤ) = polarizationExponent H := by
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hg : 1 ≤ Module.finrank ℂ V := Module.finrank_pos
  let f := H.associatedIsogeny
  have hf_fin : Finite f.toAddMonoidHom.ker := (isIsogeny_associatedIsogeny H).2
  let eKer := kerAddEquivOfFinite f hf_fin
  let n : Fin (homRank f) → ℕ := fun m ↦ (homInvariantFactor f (m.1 + 1)).natAbs
  have hexp_eq : AddMonoid.exponent f.toAddMonoidHom.ker =
      AddMonoid.exponent ((m : Fin (homRank f)) → ZMod (n m)) :=
    Nat.dvd_antisymm
      (AddMonoid.exponent_dvd_of_addMonoidHom eKer.toAddMonoidHom eKer.injective)
      (AddMonoid.exponent_dvd_of_addMonoidHom eKer.symm.toAddMonoidHom eKer.symm.injective)
  have hexp_pi : AddMonoid.exponent ((m : Fin (homRank f)) → ZMod (n m)) =
      Finset.univ.lcm n := by
    rw [AddMonoid.exponent_pi]
    simp [ZMod.exponent]
  have hr : homRank f = 2 * Module.finrank ℂ V := homRank_associatedIsogeny H
  let mTop : Fin (homRank f) := ⟨homRank f - 1, by omega⟩
  have hlcm : Finset.univ.lcm n = n mTop := by
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun m _ ↦ ?_) (Finset.dvd_lcm (Finset.mem_univ mTop))
    exact Int.natAbs_dvd_natAbs.mpr <|
      homInvariantFactor_dvd_of_le f (by omega) (by dsimp [mTop]; omega) (by dsimp [mTop]; omega)
  rw [homExponent_def, hexp_eq, hexp_pi, hlcm]
  dsimp [n]
  rw [homInvariantFactor_natCast_natAbs f mTop]
  have htop : mTop.1 + 1 = 2 * Module.finrank ℂ V := by dsimp [mTop]; omega
  rw [htop]
  exact (polarizationExponent_eq_homInvariantFactor_associatedIsogeny H).symm

end AssociatedIsogeny

section SurfaceWitness

private def sigmaFinTwoEquivSum : (Σ _ : Fin 2, Fin 2) ≃ Fin 2 ⊕ Fin 2 where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i ↦ ⟨i, 0⟩) (fun i ↦ ⟨i, 1⟩)
  left_inv := fun ⟨i, j⟩ ↦ by fin_cases j <;> simp
  right_inv x := by rcases x with i | i <;> simp

/-- Real basis $(e_0, e_1, i e_0, i e_1)$ of $\mathbb{C}^2 = (\mathrm{Fin}\,2 \to \mathbb{C})$. -/
noncomputable def surfaceRealBasis : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (Fin 2 → ℂ) :=
  (Pi.basis fun _ : Fin 2 ↦ Complex.basisOneI).reindex sigmaFinTwoEquivSum

@[simp]
theorem surfaceRealBasis_inl (i j : Fin 2) :
    surfaceRealBasis (Sum.inl i) j = if j = i then 1 else 0 := by
  simp [surfaceRealBasis, sigmaFinTwoEquivSum, Pi.basis_apply, Pi.single_apply,
    Complex.coe_basisOneI]

@[simp]
theorem surfaceRealBasis_inr (i j : Fin 2) :
    surfaceRealBasis (Sum.inr i) j = if j = i then Complex.I else 0 := by
  simp [surfaceRealBasis, sigmaFinTwoEquivSum, Pi.basis_apply, Pi.single_apply,
    Complex.coe_basisOneI]

/-- The standard Gaussian product lattice $(\mathbb{Z} + \mathbb{Z} i)^2$ inside
$\mathrm{Fin}\,2 \to \mathbb{C}$, constructed as the $\mathbb{Z}$-span of `surfaceRealBasis`. -/
noncomputable abbrev surfaceGaussianLattice : Submodule ℤ (Fin 2 → ℂ) :=
  Submodule.span ℤ (Set.range surfaceRealBasis)

/-- A vector $v \in (\mathrm{Fin}\,2 \to \mathbb{C})$ lies in `surfaceGaussianLattice` if and only
if both coordinates $v_0, v_1$ lie in the Gaussian integer lattice $\mathbb{Z} + \mathbb{Z} i$. -/
theorem mem_surfaceGaussianLattice_iff (v : Fin 2 → ℂ) :
    v ∈ surfaceGaussianLattice ↔ v 0 ∈ Complex.gaussianSpan ∧ v 1 ∈ Complex.gaussianSpan := by
  rw [surfaceRealBasis.mem_span_iff_repr_mem ℤ, Complex.basisOneI.mem_span_iff_repr_mem ℤ,
    Complex.basisOneI.mem_span_iff_repr_mem ℤ]
  have hrepr : ∀ (i : Fin 2) (j : Fin 2),
      Complex.basisOneI.repr (v i) j =
        surfaceRealBasis.repr v (sigmaFinTwoEquivSum ⟨i, j⟩) := fun i j ↦ by
    simp [surfaceRealBasis, Pi.basis_repr]
  refine ⟨fun hv ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨h0, h1⟩ a ↦ ?_⟩
  · rw [hrepr 0 j]; exact hv _
  · rw [hrepr 1 j]; exact hv _
  · obtain ⟨⟨i, j⟩, rfl⟩ := sigmaFinTwoEquivSum.surjective a
    rw [← hrepr i j]
    fin_cases i
    · exact h0 j
    · exact h1 j

/-- Frobenius $\mathbb{Z}$-basis $(e_0, e_1, i e_0, i e_1)$ of `surfaceGaussianLattice`. -/
noncomputable def surfaceFrobeniusBasis :
    Module.Basis (Fin 2 ⊕ Fin 2) ℤ surfaceGaussianLattice :=
  surfaceRealBasis.restrictScalars ℤ

/-- Positive-definite Hermitian form $H(w, z) = 2 \overline{w_0} z_0 + 6 \overline{w_1} z_1$ on
$\mathrm{Fin}\,2 \to \mathbb{C}$. -/
def surfaceHermitianForm26 : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun w z ↦ 2 * star (w 0) * z 0 + 6 * star (w 1) * z 1)
    (fun u v z ↦ by simp only [Pi.add_apply, star_add]; ring)
    (fun c w z ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
    (fun w u v ↦ by simp only [Pi.add_apply]; ring)
    (fun c w z ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

@[simp, grind =]
theorem surfaceHermitianForm26_apply (w z : Fin 2 → ℂ) :
    surfaceHermitianForm26 w z = 2 * star (w 0) * z 0 + 6 * star (w 1) * z 1 := by rfl

/-- Strict positive definiteness of `surfaceHermitianForm26` on $\mathrm{Fin}\,2 \to \mathbb{C}$. -/
theorem isPosDef_surfaceHermitianForm26 : surfaceHermitianForm26.IsPosDef := by
  refine ⟨⟨fun w z ↦ ?_⟩, fun w hw ↦ ?_⟩
  · simp only [surfaceHermitianForm26_apply, starRingEnd_apply, star_add, star_mul, star_star,
      star_ofNat]
    ring
  · rw [surfaceHermitianForm26_apply]
    have hnn0 : 0 ≤ 2 * (star (w 0) * w 0) :=
      mul_nonneg (by norm_num) (star_mul_self_nonneg (w 0))
    have hnn1 : 0 ≤ 6 * (star (w 1) * w 1) :=
      mul_nonneg (by norm_num) (star_mul_self_nonneg (w 1))
    have heq : 2 * star (w 0) * w 0 + 6 * star (w 1) * w 1 =
        2 * (star (w 0) * w 0) + 6 * (star (w 1) * w 1) := by ring
    rw [heq]
    refine lt_of_le_of_ne (add_nonneg hnn0 hnn1) fun hzero ↦ hw ?_
    obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg hnn0 hnn1).mp hzero.symm
    ext i
    fin_cases i
    · exact star_mul_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    · exact star_mul_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))

/-- Non-principal polarization of type $(2, 6)$ on the two-dimensional Gaussian complex torus
$(\mathrm{Fin}\,2 \to \mathbb{C}) / \mathrm{surfaceGaussianLattice}$. -/
noncomputable def surfacePolarization26 : Polarization surfaceGaussianLattice where
  form := surfaceHermitianForm26
  isPosDef := isPosDef_surfaceHermitianForm26
  im_integral x hx y hy := by
    rw [surfaceRealBasis.mem_span_iff_repr_mem ℤ] at hx hy
    choose cx hcx using hx
    choose cy hcy using hy
    have hx_eq : x = ∑ a : Fin 2 ⊕ Fin 2, (cx a : ℝ) • surfaceRealBasis a := by
      conv_lhs => rw [← surfaceRealBasis.sum_repr x]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hcx a, eq_intCast]
    have hy_eq : y = ∑ b : Fin 2 ⊕ Fin 2, (cy b : ℝ) • surfaceRealBasis b := by
      conv_lhs => rw [← surfaceRealBasis.sum_repr y]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hcy b, eq_intCast]
    refine ⟨2 * (cx (Sum.inl 0) * cy (Sum.inr 0) - cx (Sum.inr 0) * cy (Sum.inl 0)) +
      6 * (cx (Sum.inl 1) * cy (Sum.inr 1) - cx (Sum.inr 1) * cy (Sum.inl 1)), ?_⟩
    rw [hx_eq, hy_eq, surfaceHermitianForm26_apply]
    simp [Finset.sum_apply, Fintype.sum_sum_type, Complex.mul_im]
    ring

/-- The ambient vector space $\mathrm{Fin}\,2 \to \mathbb{C}$ has complex dimension $2$. -/
theorem finrank_complex_finTwo : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by
  simp

/-- In `surfaceFrobeniusBasis`, the integral imaginary form of `surfacePolarization26` equals
`frobeniusBlock ![2, 6]`. -/
theorem intImForm_toMatrix_surfacePolarization26 :
    LinearMap.BilinForm.toMatrix surfaceFrobeniusBasis surfacePolarization26.intImForm =
      LinearMap.BilinForm.frobeniusBlock ![2, 6] := by
  ext x y
  rw [LinearMap.BilinForm.toMatrix_apply]
  apply Int.cast_injective (α := ℝ)
  rw [Polarization.coe_intImForm_apply]
  have hcoe : ∀ u : Fin 2 ⊕ Fin 2, (surfaceFrobeniusBasis u : Fin 2 → ℂ) = surfaceRealBasis u :=
    fun u ↦ by simp [surfaceFrobeniusBasis]
  rw [hcoe, hcoe]
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [surfacePolarization26, Complex.mul_im]

private theorem dvd_pair_26 (a b : Fin 2) (hab : a ≤ b) :
    (![2, 6] : Fin 2 → ℤ) a ∣ (![2, 6] : Fin 2 → ℤ) b := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- The classical type of `surfacePolarization26` is $[2, 6]$. -/
theorem polarizationType_surfacePolarization26 :
    polarizationType surfacePolarization26 = [2, 6] := by
  let b : Module.Basis
      (Fin (Module.finrank ℂ (Fin 2 → ℂ)) ⊕ Fin (Module.finrank ℂ (Fin 2 → ℂ)))
      ℤ surfaceGaussianLattice :=
    surfaceFrobeniusBasis.reindex
      (Equiv.sumCongr (finCongr finrank_complex_finTwo.symm)
        (finCongr finrank_complex_finTwo.symm))
  let d : Fin (Module.finrank ℂ (Fin 2 → ℂ)) → ℤ :=
    (![2, 6] : Fin 2 → ℤ) ∘ finCongr finrank_complex_finTwo
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by
    have hi : (finCongr finrank_complex_finTwo i : Fin 2) = 0 ∨
        (finCongr finrank_complex_finTwo i : Fin 2) = 1 := by omega
    rcases hi with h0 | h1
    · simp [d, h0]
    · simp [d, h1]
  have hd_dvd : ∀ i j, i ≤ j → d i ∣ d j := fun i j hij ↦
    dvd_pair_26 (finCongr finrank_complex_finTwo i) (finCongr finrank_complex_finTwo j) hij
  have hmat : LinearMap.BilinForm.toMatrix b surfacePolarization26.intImForm =
      LinearMap.BilinForm.frobeniusBlock d := by
    ext x y
    rw [LinearMap.BilinForm.toMatrix_apply]
    rcases x with i | i <;> rcases y with j | j
    · simp only [b, Module.Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, finCongr_symm, LinearMap.BilinForm.frobeniusBlock_inl_inl]
      have h := congrFun (congrFun intImForm_toMatrix_surfacePolarization26
        (Sum.inl (finCongr finrank_complex_finTwo i)))
        (Sum.inl (finCongr finrank_complex_finTwo j))
      simpa [LinearMap.BilinForm.toMatrix_apply] using h
    · simp only [b, Module.Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, finCongr_symm, LinearMap.BilinForm.frobeniusBlock_inl_inr]
      have h := congrFun (congrFun intImForm_toMatrix_surfacePolarization26
        (Sum.inl (finCongr finrank_complex_finTwo i)))
        (Sum.inr (finCongr finrank_complex_finTwo j))
      simpa [LinearMap.BilinForm.toMatrix_apply, d,
        (finCongr finrank_complex_finTwo).injective.eq_iff] using h
    · simp only [b, Module.Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, finCongr_symm, LinearMap.BilinForm.frobeniusBlock_inr_inl]
      have h := congrFun (congrFun intImForm_toMatrix_surfacePolarization26
        (Sum.inr (finCongr finrank_complex_finTwo i)))
        (Sum.inl (finCongr finrank_complex_finTwo j))
      simpa [LinearMap.BilinForm.toMatrix_apply, d,
        (finCongr finrank_complex_finTwo).injective.eq_iff] using h
    · simp only [b, Module.Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inr, finCongr_symm, LinearMap.BilinForm.frobeniusBlock_inr_inr]
      have h := congrFun (congrFun intImForm_toMatrix_surfacePolarization26
        (Sum.inr (finCongr finrank_complex_finTwo i)))
        (Sum.inr (finCongr finrank_complex_finTwo j))
      simpa [LinearMap.BilinForm.toMatrix_apply] using h
  rw [polarizationType_eq_of_toMatrix_eq_frobeniusBlock surfacePolarization26 hd_pos hd_dvd hmat]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_ofFn]
  simp only [List.length_ofFn, finrank_complex_finTwo] at hk₁
  interval_cases k <;> rfl

/-- The exponent of `surfacePolarization26` is $6$. -/
theorem polarizationExponent_surfacePolarization26 :
    polarizationExponent surfacePolarization26 = 6 := by
  have hlen : 1 < (polarizationType surfacePolarization26).length := by
    simp [polarizationType_surfacePolarization26]
  have hget := polarizationType_getElem surfacePolarization26 1 hlen
  rw [polarizationExponent_def, finrank_complex_finTwo]
  simpa [polarizationType_surfacePolarization26] using hget.symm

private theorem polarizationInvariantFactor_surface26_one :
    polarizationInvariantFactor surfacePolarization26 1 = 2 := by
  have hget := polarizationType_getElem surfacePolarization26 0
    (by simp [polarizationType_surfacePolarization26])
  simpa [polarizationType_surfacePolarization26] using hget.symm

private theorem polarizationInvariantFactor_surface26_two :
    polarizationInvariantFactor surfacePolarization26 2 = 6 := by
  have hexp := polarizationExponent_surfacePolarization26
  rwa [polarizationExponent_def, finrank_complex_finTwo] at hexp

/-- The associated isogeny of `surfacePolarization26` has homomorphism type $[2, 2, 6, 6]$. -/
theorem homType_associatedIsogeny_surfacePolarization26 :
    homType surfacePolarization26.associatedIsogeny = [2, 2, 6, 6] := by
  rw [homType_associatedIsogeny_eq_ofFn]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_ofFn]
  simp only [List.length_ofFn, finrank_complex_finTwo] at hk₁
  interval_cases k <;>
    simp [polarizationInvariantFactor_surface26_one, polarizationInvariantFactor_surface26_two]

/-- The associated isogeny of `surfacePolarization26` has degree $(2 \cdot 6)^2 = 144$. -/
theorem homDegree_associatedIsogeny_surfacePolarization26 :
    homDegree surfacePolarization26.associatedIsogeny = 144 := by
  have hdeg := homDegree_associatedIsogeny surfacePolarization26
  let e : Fin 2 ≃ Fin (Module.finrank ℂ (Fin 2 → ℂ)) := finCongr finrank_complex_finTwo.symm
  rw [← Equiv.prod_comp e, Fin.prod_univ_two] at hdeg
  have he0 : (e 0).1 + 1 = 1 := rfl
  have he1 : (e 1).1 + 1 = 2 := rfl
  rw [he0, he1, polarizationInvariantFactor_surface26_one,
    polarizationInvariantFactor_surface26_two] at hdeg
  omega

/-- The associated isogeny of `surfacePolarization26` has exponent $6$. -/
theorem homExponent_associatedIsogeny_surfacePolarization26 :
    homExponent surfacePolarization26.associatedIsogeny = 6 := by
  have hexp := homExponent_associatedIsogeny surfacePolarization26
  rw [polarizationExponent_surfacePolarization26] at hexp
  omega

end SurfaceWitness

end Papers.arxiv_2608_28655
