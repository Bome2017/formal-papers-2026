module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Papers.arxiv_2602_11031.NormalForm

/-!
# Short Exact Sequence and $\mathrm{GL}_2$ Linearity of $\mathrm{BS}(1, n)$

This module formalizes the short exact sequence and $\mathrm{GL}_2$-linearity properties from
Section 2 (including Lemma 2.1) of Mallika Roy, *"Endo-Twisted Conjugacy and Outer Fixed Points
in Solvable Baumslag--Solitar Groups"* (`arXiv:2602.11031`,
`main.tex`), working directly on `BaumslagSolitar 1 n` and the
normal-form calculus from `Papers.arxiv_2602_11031.NormalForm`:

- the short exact sequence $1 \to \langle\!\langle a \rangle\!\rangle \to \mathrm{BS}(1, n)
  \xrightarrow{\pi} \mathbb{Z} \to 1$, the identification `normalClosureAMulEquiv`
  ($\langle\!\langle a \rangle\!\rangle \simeq \mathbb{Z}[1/n]$ for $n \neq 0$), and uniqueness of
  $\langle\!\langle a \rangle\!\rangle$ among normal subgroups with quotient $\mathbb{Z}$ for
  $n \neq 1$,
- the linear representation `gl2AwayHom` into $\mathrm{GL}_2(\mathbb{Z}[1/n])$ and `gl2RatHom`
  into $\mathrm{GL}_2(\mathbb{Q})$, both faithful for $n \neq 0, \pm 1$.

## Main declarations

- `Papers.arxiv_2602_11031.exponentHom_one_surjective`,
  `Papers.arxiv_2602_11031.ker_exponentHom_eq_normalClosure_a`,
  `Papers.arxiv_2602_11031.normalClosureAMulEquiv`,
  `Papers.arxiv_2602_11031.normalClosureAMulEquiv_apply`,
  `Papers.arxiv_2602_11031.coe_normalClosureAMulEquiv_symm_ofAdd`,
  `Papers.arxiv_2602_11031.eq_normalClosure_a_of_quotient_mulEquiv_int`.
- `Papers.arxiv_2602_11031.gl2AwayHom`,
  `Papers.arxiv_2602_11031.gl2AwayHom_a_val`,
  `Papers.arxiv_2602_11031.gl2AwayHom_t_val`,
  `Papers.arxiv_2602_11031.gl2AwayHom_bsPowA_val`,
  `Papers.arxiv_2602_11031.gl2AwayHom_bsNormalForm_val`,
  `Papers.arxiv_2602_11031.gl2RatHom`,
  `Papers.arxiv_2602_11031.gl2RatHom_def`,
  `Papers.arxiv_2602_11031.gl2RatHom_apply`,
  `Papers.arxiv_2602_11031.gl2RatHom_a_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_t_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_bsPowA_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_bsNormalForm_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_injective`,
  `Papers.arxiv_2602_11031.gl2AwayHom_injective`.

## Source correspondence

All labels below refer to `main.tex`:
- Section 2 and `\eqref{eq: ses}`:
  `Papers.arxiv_2602_11031.exponentHom_one_surjective`,
  `Papers.arxiv_2602_11031.ker_exponentHom_eq_normalClosure_a`,
  `Papers.arxiv_2602_11031.normalClosureAMulEquiv`,
  `Papers.arxiv_2602_11031.normalClosureAMulEquiv_apply`,
  `Papers.arxiv_2602_11031.coe_normalClosureAMulEquiv_symm_ofAdd`,
  `Papers.arxiv_2602_11031.eq_normalClosure_a_of_quotient_mulEquiv_int`.
- Lemma 2.1, `\eqref{eq: BS into GL2}`:
  `Papers.arxiv_2602_11031.gl2AwayHom`,
  `Papers.arxiv_2602_11031.gl2AwayHom_a_val`,
  `Papers.arxiv_2602_11031.gl2AwayHom_t_val`,
  `Papers.arxiv_2602_11031.gl2AwayHom_bsPowA_val`,
  `Papers.arxiv_2602_11031.gl2AwayHom_bsNormalForm_val`,
  `Papers.arxiv_2602_11031.gl2RatHom`,
  `Papers.arxiv_2602_11031.gl2RatHom_def`,
  `Papers.arxiv_2602_11031.gl2RatHom_apply`,
  `Papers.arxiv_2602_11031.gl2RatHom_a_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_t_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_bsPowA_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_bsNormalForm_val`,
  `Papers.arxiv_2602_11031.gl2RatHom_injective`,
  `Papers.arxiv_2602_11031.gl2AwayHom_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

/-! ### Short Exact Sequence and Uniqueness of $\langle\!\langle a \rangle\!\rangle$ -/

section ShortExactSequence

/-- The $t$-exponent homomorphism `exponentHom 1 n : BaumslagSolitar 1 n →* Multiplicative ℤ` is
surjective. -/
theorem exponentHom_one_surjective (n : ℤ) : Function.Surjective (exponentHom 1 n) := by
  intro q
  refine ⟨(t 1 n) ^ (Multiplicative.toAdd q), ?_⟩
  rw [map_zpow, exponentHom_t]
  exact Multiplicative.toAdd.injective (by simp)

/-- The kernel of `exponentHom 1 n` equals the normal closure `Subgroup.normalClosure {a 1 n}`. -/
theorem ker_exponentHom_eq_normalClosure_a (n : ℤ) :
    (exponentHom 1 n).ker = Subgroup.normalClosure {a 1 n} := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (by simp))
  let N := Subgroup.normalClosure ({a 1 n} : Set (BaumslagSolitar 1 n))
  let q : BaumslagSolitar 1 n →* BaumslagSolitar 1 n ⧸ N := QuotientGroup.mk' N
  let ψ : Multiplicative ℤ →* BaumslagSolitar 1 n ⧸ N :=
    q.comp ((zpowersHom (BaumslagSolitar 1 n) (t 1 n)))
  have hcomp : ψ.comp (exponentHom 1 n) = q := by
    refine hom_ext ?_ ?_
    · simp only [MonoidHom.comp_apply, exponentHom_a, map_one]
      symm
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.subset_normalClosure rfl
    · simp [ψ]
  intro x hx
  have hqx : q x = 1 := by
    rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  change x ∈ N
  rwa [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]

/-- Canonical isomorphism identifying `Subgroup.normalClosure {a 1 n}` with
`Multiplicative (Localization.Away n)` for `n ≠ 0`. -/
@[expose] noncomputable def normalClosureAMulEquiv
    {n : ℤ} (hn0 : n ≠ 0) :
    ↥(Subgroup.normalClosure ({a 1 n} : Set (BaumslagSolitar 1 n))) ≃*
      Multiplicative (Localization.Away n) where
  toFun x := (oneRightMulEquiv hn0 x.1).left
  invFun u := ⟨bsPowA hn0 (Multiplicative.toAdd u), by
    rw [← ker_exponentHom_eq_normalClosure_a n, MonoidHom.mem_ker, exponentHom_bsPowA]⟩
  left_inv x := by
    apply Subtype.ext
    apply (oneRightMulEquiv hn0).injective
    have hxker : x.1 ∈ (exponentHom 1 n).ker := by
      rw [ker_exponentHom_eq_normalClosure_a n]; exact x.2
    have hright : (oneRightMulEquiv hn0 x.1).right = 1 := by
      rw [MonoidHom.mem_ker, exponentHom_one_eq_rightHom_comp hn0] at hxker
      exact hxker
    rw [oneRightMulEquiv_bsPowA, ofAdd_toAdd]
    exact SemidirectProduct.ext rfl hright.symm
  right_inv u := by
    simp
  map_mul' x y := by
    have hxker : x.1 ∈ (exponentHom 1 n).ker := by
      rw [ker_exponentHom_eq_normalClosure_a n]; exact x.2
    have hright : (oneRightMulEquiv hn0 x.1).right = 1 := by
      rw [MonoidHom.mem_ker, exponentHom_one_eq_rightHom_comp hn0] at hxker
      exact hxker
    simp [map_mul, hright]

/-- Unfolding evaluation of `Papers.arxiv_2602_11031.normalClosureAMulEquiv`. -/
@[simp, grind =] theorem normalClosureAMulEquiv_apply {n : ℤ} (hn0 : n ≠ 0)
    (x : Subgroup.normalClosure ({a 1 n} : Set (BaumslagSolitar 1 n))) :
    normalClosureAMulEquiv hn0 x = (oneRightMulEquiv hn0 x.1).left := rfl

/-- Underlying group element of `(normalClosureAMulEquiv hn0).symm (Multiplicative.ofAdd α)`. -/
@[simp, grind =] theorem coe_normalClosureAMulEquiv_symm_ofAdd {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) :
    ((normalClosureAMulEquiv hn0).symm (Multiplicative.ofAdd α) : BaumslagSolitar 1 n) =
      bsPowA hn0 α := rfl

/-- For `n ≠ 1`, `Subgroup.normalClosure {a 1 n}` is the unique normal subgroup of
`BaumslagSolitar 1 n` whose quotient is isomorphic to `Multiplicative ℤ`. -/
theorem eq_normalClosure_a_of_quotient_mulEquiv_int {n : ℤ} (hn1 : n ≠ 1)
    (N : Subgroup (BaumslagSolitar 1 n)) [N.Normal]
    (h : Nonempty (BaumslagSolitar 1 n ⧸ N ≃* Multiplicative ℤ)) :
    N = Subgroup.normalClosure {a 1 n} := by
  obtain ⟨e⟩ := h
  let q : BaumslagSolitar 1 n →* Multiplicative ℤ := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hker : q.ker = N := by
    ext x
    simp [q]
  have hq_surj : Function.Surjective q := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hconj := congrArg q (conj_t_a_zpow 1 n)
  simp only [map_mul, map_inv, map_zpow, zpow_one, mul_inv_cancel_comm] at hconj
  have hqa_add : Multiplicative.toAdd (q (a 1 n)) = 0 := by
    have hadd := congrArg Multiplicative.toAdd hconj.symm
    simp only [toAdd_zpow, zsmul_eq_mul, Int.cast_id] at hadd
    have hmul : (n - 1) * Multiplicative.toAdd (q (a 1 n)) = 0 := by
      rw [sub_mul, one_mul, hadd, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hn1)
  have hqa : q (a 1 n) = 1 := Multiplicative.toAdd.injective hqa_add
  have hcomp : q = (zpowersHom (Multiplicative ℤ) (q (t 1 n))).comp (exponentHom 1 n) := by
    refine hom_ext ?_ ?_
    · simp [hqa]
    · simp
  obtain ⟨y, hy⟩ := hq_surj (Multiplicative.ofAdd 1)
  have hqt_ne : Multiplicative.toAdd (q (t 1 n)) ≠ 0 := by
    intro h0
    have hq1 : q (t 1 n) = 1 := Multiplicative.toAdd.injective h0
    have hy' := hy
    rw [hcomp, MonoidHom.comp_apply, zpowersHom_apply, hq1, one_zpow] at hy'
    exact absurd (congrArg Multiplicative.toAdd hy') (by simp)
  rw [← hker, ← ker_exponentHom_eq_normalClosure_a n]
  ext x
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hx
    rw [hcomp, MonoidHom.comp_apply, zpowersHom_apply] at hx
    have hmul := congrArg Multiplicative.toAdd hx
    simp only [toAdd_zpow, zsmul_eq_mul, toAdd_one] at hmul
    exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hmul).resolve_right hqt_ne)
  · intro hx
    rw [hcomp, MonoidHom.comp_apply, hx, map_one]

end ShortExactSequence

/-! ### Linearity of $\mathrm{BS}(1, n)$ in $\mathrm{GL}_2(\mathbb{Z}[1/n])$ and
$\mathrm{GL}_2(\mathbb{Q})$ -/

section Linearity

private def upperTriGL {R : Type*} [CommRing R] (d : Rˣ) (b : R) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![(d : R), b], ![0, 1]]
  inv := Matrix.of ![![((d⁻¹ : Rˣ) : R), -((d⁻¹ : Rˣ) : R) * b], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperTriGL_val {R : Type*} [CommRing R] (d : Rˣ) (b : R) :
    (upperTriGL d b : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(d : R), b], ![0, 1]] := rfl

private lemma upperTriGL_mul {R : Type*} [CommRing R] (d₁ d₂ : Rˣ) (b₁ b₂ : R) :
    upperTriGL d₁ b₁ * upperTriGL d₂ b₂ = upperTriGL (d₁ * d₂) ((d₁ : R) * b₂ + b₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriGL_val, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma upperTriGL_inv {R : Type*} [CommRing R] (d : Rˣ) (b : R) :
    (upperTriGL d b)⁻¹ = upperTriGL d⁻¹ (-((d⁻¹ : Rˣ) : R) * b) :=
  inv_eq_of_mul_eq_one_right (by
    rw [upperTriGL_mul, mul_inv_cancel]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriGL_val])

private lemma upperTriGL_one_zpow {R : Type*} [CommRing R] (b : R) (k : ℤ) :
    (upperTriGL (1 : Rˣ) b) ^ k = upperTriGL 1 ((k : R) * b) := by
  induction k using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriGL_val]
  | succ m ih =>
    rw [zpow_add, zpow_one, ih, upperTriGL_mul, one_mul, Units.val_one, one_mul]
    congr 1
    push_cast
    ring
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, upperTriGL_inv, inv_one, Units.val_one,
      upperTriGL_mul, mul_one, Units.val_one, one_mul]
    congr 1
    push_cast
    ring

private lemma upperTriGL_diag_zpow {R : Type*} [CommRing R] (d : Rˣ) (k : ℤ) :
    (upperTriGL d 0) ^ k = upperTriGL (d ^ k) 0 := by
  induction k using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriGL_val]
  | succ m ih =>
    rw [zpow_add, zpow_one, ih, upperTriGL_mul, mul_zero, add_zero, zpow_add, zpow_one]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, upperTriGL_inv, mul_zero, upperTriGL_mul,
      mul_zero, add_zero, zpow_add, zpow_neg_one]

private lemma gl2AwayRel (n : ℤ) :
    upperTriGL (localizationScaleUnit n) 0 * (upperTriGL 1 1) ^ (1 : ℤ) *
        (upperTriGL (localizationScaleUnit n) 0)⁻¹ =
      (upperTriGL 1 1) ^ n := by
  rw [zpow_one, upperTriGL_inv, upperTriGL_mul, upperTriGL_mul, upperTriGL_one_zpow]
  simp

/-- Linear representation of `BaumslagSolitar 1 n` into
`Matrix.GeneralLinearGroup (Fin 2) (Localization.Away n)` sending `a ↦ [[1, 1], [0, 1]]` and
`t ↦ [[n, 0], [0, 1]]`. -/
noncomputable def gl2AwayHom (n : ℤ) :
    BaumslagSolitar 1 n →* Matrix.GeneralLinearGroup (Fin 2) (Localization.Away n) :=
  lift (upperTriGL 1 1) (upperTriGL (localizationScaleUnit n) 0) (gl2AwayRel n)

private lemma gl2AwayHom_eq_lift (n : ℤ) :
    gl2AwayHom n =
      lift (upperTriGL 1 1) (upperTriGL (localizationScaleUnit n) 0) (gl2AwayRel n) := rfl

private lemma gl2AwayHom_a_eq (n : ℤ) :
    gl2AwayHom n (a 1 n) = upperTriGL 1 1 := by
  rw [gl2AwayHom_eq_lift, lift_a]

private lemma gl2AwayHom_t_eq (n : ℤ) :
    gl2AwayHom n (t 1 n) = upperTriGL (localizationScaleUnit n) 0 := by
  rw [gl2AwayHom_eq_lift, lift_t]

/-- Matrix value of `gl2AwayHom n (a 1 n)`. -/
@[simp, grind =] theorem gl2AwayHom_a_val (n : ℤ) :
    (gl2AwayHom n (a 1 n) : Matrix (Fin 2) (Fin 2) (Localization.Away n)) =
      Matrix.of ![![1, 1], ![0, 1]] := by
  rw [gl2AwayHom_a_eq, upperTriGL_val, Units.val_one]

/-- Matrix value of `gl2AwayHom n (t 1 n)`. -/
@[simp, grind =] theorem gl2AwayHom_t_val (n : ℤ) :
    (gl2AwayHom n (t 1 n) : Matrix (Fin 2) (Fin 2) (Localization.Away n)) =
      Matrix.of ![![(n : Localization.Away n), 0], ![0, 1]] := by
  rw [gl2AwayHom_t_eq, upperTriGL_val, val_localizationScaleUnit]

private lemma gl2AwayHom_bsPowA_eq {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) :
    gl2AwayHom n (bsPowA hn0 α) = upperTriGL 1 α := by
  obtain ⟨k, p, rfl⟩ := exists_int_nat_eq_mul_scaleUnit_neg α
  rw [bsPowA_mul_scaleUnit_zpow_neg, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
    gl2AwayHom_t_eq, gl2AwayHom_a_eq, upperTriGL_diag_zpow, upperTriGL_one_zpow,
    upperTriGL_diag_zpow, mul_one, upperTriGL_mul, upperTriGL_mul]
  simp only [mul_zero, zero_add, add_zero]
  congr 1
  · rw [mul_one, ← zpow_add, neg_add_cancel, zpow_zero]
  · rw [eq_intCast (algebraMap ℤ (Localization.Away n)) k, mul_comm]

/-- Matrix value of `gl2AwayHom n (bsPowA hn0 α)`. -/
@[simp, grind =] theorem gl2AwayHom_bsPowA_val {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) :
    (gl2AwayHom n (bsPowA hn0 α) : Matrix (Fin 2) (Fin 2) (Localization.Away n)) =
      Matrix.of ![![1, α], ![0, 1]] := by
  rw [gl2AwayHom_bsPowA_eq, upperTriGL_val, Units.val_one]

/-- Matrix value of `gl2AwayHom n (bsNormalForm hn0 α c)`. -/
@[simp, grind =] theorem gl2AwayHom_bsNormalForm_val {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) (c : ℤ) :
    (gl2AwayHom n (bsNormalForm hn0 α c) : Matrix (Fin 2) (Fin 2) (Localization.Away n)) =
      Matrix.of ![![(((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) :
        Localization.Away n)), α], ![0, 1]] := by
  rw [bsNormalForm_def, map_mul, map_zpow, gl2AwayHom_bsPowA_eq, gl2AwayHom_t_eq,
    upperTriGL_diag_zpow, upperTriGL_mul, one_mul, Units.val_one, mul_zero, zero_add,
    upperTriGL_val]

/-- Rational linear representation of `BaumslagSolitar 1 n` (`n ≠ 0`) into
`Matrix.GeneralLinearGroup (Fin 2) ℚ`, factoring through `gl2AwayHom n`. -/
@[expose] noncomputable def gl2RatHom {n : ℤ} (hn0 : n ≠ 0) :
    BaumslagSolitar 1 n →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  (Matrix.GeneralLinearGroup.map (localizationToRat hn0)).comp (gl2AwayHom n)

/-- Unfolding equation for `Papers.arxiv_2602_11031.gl2RatHom`. -/
theorem gl2RatHom_def {n : ℤ} (hn0 : n ≠ 0) :
    gl2RatHom hn0 =
      (Matrix.GeneralLinearGroup.map (localizationToRat hn0)).comp (gl2AwayHom n) := rfl

/-- Evaluation of `Papers.arxiv_2602_11031.gl2RatHom` via
`Matrix.GeneralLinearGroup.map`. -/
theorem gl2RatHom_apply {n : ℤ} (hn0 : n ≠ 0) (g : BaumslagSolitar 1 n) :
    gl2RatHom hn0 g = Matrix.GeneralLinearGroup.map (localizationToRat hn0) (gl2AwayHom n g) :=
  rfl

private lemma gl2RatHom_val_eq_map {n : ℤ} (hn0 : n ≠ 0) (g : BaumslagSolitar 1 n) :
    (gl2RatHom hn0 g : Matrix (Fin 2) (Fin 2) ℚ) =
      (gl2AwayHom n g : Matrix (Fin 2) (Fin 2) (Localization.Away n)).map
        (localizationToRat hn0) := rfl

/-- Matrix value of `gl2RatHom hn0 (a 1 n)`. -/
@[simp, grind =] theorem gl2RatHom_a_val {n : ℤ} (hn0 : n ≠ 0) :
    (gl2RatHom hn0 (a 1 n) : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![![1, 1], ![0, 1]] := by
  rw [gl2RatHom_val_eq_map, gl2AwayHom_a_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix value of `gl2RatHom hn0 (t 1 n)`. -/
@[simp, grind =] theorem gl2RatHom_t_val {n : ℤ} (hn0 : n ≠ 0) :
    (gl2RatHom hn0 (t 1 n) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of ![![(n : ℚ), 0], ![0, 1]] := by
  rw [gl2RatHom_val_eq_map, gl2AwayHom_t_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix value of `gl2RatHom hn0 (bsPowA hn0 α)`. -/
@[simp, grind =] theorem gl2RatHom_bsPowA_val {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) :
    (gl2RatHom hn0 (bsPowA hn0 α) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of ![![1, localizationToRat hn0 α], ![0, 1]] := by
  rw [gl2RatHom_val_eq_map, gl2AwayHom_bsPowA_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix value of `gl2RatHom hn0 (bsNormalForm hn0 α c)`. -/
@[simp, grind =] theorem gl2RatHom_bsNormalForm_val {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) (c : ℤ) :
    (gl2RatHom hn0 (bsNormalForm hn0 α c) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of ![![(n : ℚ) ^ c, localizationToRat hn0 α], ![0, 1]] := by
  rw [gl2RatHom_val_eq_map, gl2AwayHom_bsNormalForm_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `n ∉ {0, 1, -1}`, `gl2RatHom hn0` is injective. -/
theorem gl2RatHom_injective {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    Function.Injective (gl2RatHom hn0) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨⟨α, c⟩, hnf, -⟩ := existsUnique_bsNormalForm hn0 g
  subst hnf
  have hval := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦
      (M : Matrix (Fin 2) (Fin 2) ℚ)) hg
  rw [gl2RatHom_bsNormalForm_val, Matrix.GeneralLinearGroup.coe_one] at hval
  have h01 := congrFun (congrFun hval 0) 1
  have h00 := congrFun (congrFun hval 0) 0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_eq] at h01 h00
  have hα : α = 0 := localizationToRat_injective hn0 (by simpa using h01)
  have hc : c = 0 := by
    by_contra hc0
    exact zpow_rat_ne_one_of_ne hn0 hn1 hnm1 hc0 h00
  rw [hα, hc, bsNormalForm_one]

/-- For `n ∉ {0, 1, -1}`, `gl2AwayHom n` is injective. -/
theorem gl2AwayHom_injective {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    Function.Injective (gl2AwayHom n) :=
  Function.Injective.of_comp (f := Matrix.GeneralLinearGroup.map (localizationToRat hn0))
    (gl2RatHom_injective hn0 hn1 hnm1)

end Linearity

end Papers.arxiv_2602_11031

end
