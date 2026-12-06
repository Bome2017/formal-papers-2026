module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kantor, "MUBs from bent
   functions", arXiv:2605.17594, https://arxiv.org/abs/2605.17594. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RankMetric
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2605_17594.CharTwo

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# $\mathbb{Z}_4$-Valued Quadratic Bent Functions and Symmetric Spread Sets over $\mathbb{Z}_2$

Formalization of the $\mathbb{Z}_4$ quadratic bent lemma and Section 3 Proposition in
Section 3 (*Characteristic $2$*) of William M. Kantor's preprint *"MUBs from bent functions"*
(`arXiv:2605.17594v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_17594.liftZMod4`, `Papers.arxiv_2605_17594.liftVecZMod4`,
  `Papers.arxiv_2605_17594.liftMatZMod4`, `Papers.arxiv_2605_17594.modTwoRingHom`,
  `Papers.arxiv_2605_17594.modTwoMat`: canonical $\{0, 1\}$-lifts from $\mathbb{Z}_2$ to
  $\mathbb{Z}_4$ on scalars, vectors, and matrices, together with reduction modulo $2$.
- `Papers.arxiv_2605_17594.quadBentZ4`, `Papers.arxiv_2605_17594.quadBentZ4_add`,
  `Papers.arxiv_2605_17594.isCharTwoBent_quadBentZ4`: $\mathbb{Z}_4$ quadratic forms
  $B_M(v) = \hat{v} M \hat{v}^T$, polarization identity
  $B_M(u + v) = B_M(u) + B_M(v) + 2 \hat{u} M \hat{v}^T$, and the quadratic bent lemma for
  symmetric matrices $M \in M_n(\mathbb{Z}_4)$ nonsingular modulo $2$.
- `Papers.arxiv_2605_17594.IsSymmSpreadSetZMod2`,
  `Papers.arxiv_2605_17594.mubentOfSpreadSetZMod2`,
  `Papers.arxiv_2605_17594.isCharTwoMubentSet_mubentOfSpreadSetZMod2`,
  `Papers.arxiv_2605_17594.isCharTwoMubentSet_mubentOfSpreadSetZMod2_translate`,
  `Papers.arxiv_2605_17594.exists_mubentSet_of_isSymmSpreadSetZMod2`: normalized ($0 \in \Sigma$)
  and general translated mubent sets and complete MUB sets from symmetric spread sets over
  $\mathbb{Z}_2$.
- `Papers.arxiv_2605_17594.charTwoCounterexampleSpreadSet`,
  `Papers.arxiv_2605_17594.not_isCharTwoMubentSet_unshifted_counterexample`,
  `Papers.arxiv_2605_17594.charTwoCounterexampleSpreadSet_shifted_mubent`: explicit $2 \times 2$
  counterexample to the literal unshifted formula when $0 \notin \Sigma$, paired with its shifted
  mubent repair.

## Source correspondence

- `MUBs_from_bent_functions,.tex`, Section 3 (`Characteristic 2`):
  - Lift and quadratic bent lemma (lines 666–701): `liftZMod4`, `liftVecZMod4`, `liftMatZMod4`,
    `modTwoRingHom`, `modTwoMat`, `quadBentZ4`, `quadBentZ4_add`, `isCharTwoBent_quadBentZ4`.
  - Section 3 Proposition (lines 703–723): `IsSymmSpreadSetZMod2`,
    `mubentOfSpreadSetZMod2`, `isCharTwoMubentSet_mubentOfSpreadSetZMod2`,
    `isCharTwoMubentSet_mubentOfSpreadSetZMod2_translate`,
    `exists_mubentSet_of_isSymmSpreadSetZMod2`, `not_isCharTwoMubentSet_unshifted_counterexample`.

## Formalization Notes

- Section 3 Proposition (`arXiv:2605.17594v1`, Section 3, lines 703–723): the proposition
  states that every spread set $\Sigma$ of symmetric $n \times n$ matrices over $\mathbb{Z}_2$
  produces the mubent set $\{B_{\hat{R}}, 0 \mid R \in \Sigma \setminus \{0\}\}$, whereas the proof
  begins on line 713 by translating $\Sigma$ by an element $B_\bullet \in \Sigma$ so that
  $0 \in \Sigma$. Without this $0 \in \Sigma$ normalization, an unshifted symmetric spread set need
  not contain $0$ and can contain nonzero singular symmetric matrices: for $n = 2$,
  `charTwoCounterexampleSpreadSet` avoids $0$, makes `mubentOfSpreadSetZMod2` have cardinality
  $5 \ne 4$, and contains the non-bent quadratic function `quadBentZ4 (liftMatZMod4 ceMat0)`
  (`not_isCharTwoMubentSet_unshifted_counterexample`). Both the normalized statement (`0 ∈ U`) and
  the general translated statement for arbitrary symmetric spread sets are proved below.
- Positive dimension (`hn : 1 ≤ n`, so $N = 2^n \ge 2$) is assumed explicitly in
  `isCharTwoMubentSet_mubentOfSpreadSetZMod2`,
  `isCharTwoMubentSet_mubentOfSpreadSetZMod2_translate`, and
  `exists_mubentSet_of_isSymmSpreadSetZMod2` (implicitly assumed in the preprint so that
  distinct MUBs do not collapse in $\mathbb{C}^1$).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_17594

section ZMod4QuadraticBent

/-- The canonical lift $\widehat{\cdot} : \mathbb{Z}_2 \to \mathbb{Z}_4$ sending $0 \mapsto 0$
and $1 \mapsto 1$. -/
@[nolint defsWithUnderscore]
def liftZMod4 (x : ZMod 2) : ZMod 4 :=
  (x.val : ZMod 4)

/-- Definitional expansion of `liftZMod4`. -/
lemma liftZMod4_def (x : ZMod 2) : liftZMod4 x = (x.val : ZMod 4) := by rfl

/-- Evaluation of `liftZMod4` at $0$. -/
@[simp, grind =]
lemma liftZMod4_zero : liftZMod4 0 = 0 := by rfl

/-- Evaluation of `liftZMod4` at $1$. -/
@[simp, grind =]
lemma liftZMod4_one : liftZMod4 1 = 1 := by rfl

/-- Coordinatewise lift $\hat{v} \in \mathbb{Z}_4^n$ of a vector $v \in \mathbb{Z}_2^n$. -/
@[nolint defsWithUnderscore]
def liftVecZMod4 {n : ℕ} (v : Fin n → ZMod 2) : Fin n → ZMod 4 :=
  fun i ↦ liftZMod4 (v i)

/-- Definitional expansion of `liftVecZMod4`. -/
lemma liftVecZMod4_def {n : ℕ} (v : Fin n → ZMod 2) :
    liftVecZMod4 v = fun i ↦ liftZMod4 (v i) := by rfl

/-- Coordinate evaluation of `liftVecZMod4`. -/
@[simp, grind =]
lemma liftVecZMod4_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    liftVecZMod4 v i = liftZMod4 (v i) := by rfl

/-- Entrywise lift $\hat{R} \in M_n(\mathbb{Z}_4)$ of a matrix $R \in M_n(\mathbb{Z}_2)$. -/
@[nolint defsWithUnderscore]
def liftMatZMod4 {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 4) :=
  R.map liftZMod4

/-- Definitional expansion of `liftMatZMod4`. -/
lemma liftMatZMod4_def {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    liftMatZMod4 R = R.map liftZMod4 := by rfl

/-- Entrywise evaluation of `liftMatZMod4`. -/
@[simp, grind =]
lemma liftMatZMod4_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    liftMatZMod4 R i j = liftZMod4 (R i j) := by rfl

/-- Lifting the zero matrix gives the zero matrix over $\mathbb{Z}_4$. -/
@[simp]
lemma liftMatZMod4_zero (n : ℕ) :
    liftMatZMod4 (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 0 := by
  ext i j; simp

/-- Entrywise lift preserves matrix symmetry. -/
lemma isSymm_liftMatZMod4 {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)} (hR : R.IsSymm) :
    (liftMatZMod4 R).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, liftMatZMod4_apply]
  exact congrArg liftZMod4 (congr_fun (congr_fun hR.eq i) j)

/-- Reduction modulo $2$ as a ring homomorphism $\mathbb{Z}_4 \to+* \mathbb{Z}_2$. -/
@[nolint defsWithUnderscore]
def modTwoRingHom : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

/-- Definitional expansion of `modTwoRingHom`. -/
lemma modTwoRingHom_def : modTwoRingHom = ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) := by rfl

/-- Reduction modulo $2$ on matrices over $\mathbb{Z}_4$. -/
@[nolint defsWithUnderscore]
def modTwoMat {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  M.map modTwoRingHom

/-- Definitional expansion of `modTwoMat`. -/
lemma modTwoMat_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) :
    modTwoMat M = M.map modTwoRingHom := by rfl

/-- Entrywise evaluation of `modTwoMat`. -/
@[simp, grind =]
lemma modTwoMat_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) (i j : Fin n) :
    modTwoMat M i j = modTwoRingHom (M i j) := by rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod4_cases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma modTwoRingHom_liftZMod4 (x : ZMod 2) : modTwoRingHom (liftZMod4 x) = x := by
  rcases zmod2_cases x with rfl | rfl
  · rw [liftZMod4_zero, map_zero]
  · rw [liftZMod4_one, map_one]

private lemma liftZMod4_add (a b : ZMod 2) :
    liftZMod4 (a + b) = liftZMod4 a + liftZMod4 b + 2 * liftZMod4 a * liftZMod4 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rfl

private lemma two_mul_eq_two_mul_liftZMod4_modTwoRingHom (z : ZMod 4) :
    2 * z = 2 * liftZMod4 (modTwoRingHom z) := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl
  · rw [map_zero, liftZMod4_zero]
  · rw [map_one, liftZMod4_one]
  · rw [show (2 : ZMod 4) = 1 + 1 from rfl, map_add, map_one,
      show (1 + 1 : ZMod 2) = 0 from rfl, liftZMod4_zero]; rfl
  · rw [show (3 : ZMod 4) = 1 + 1 + 1 from rfl, map_add, map_add, map_one,
      show (1 + 1 + 1 : ZMod 2) = 1 from rfl, liftZMod4_one]; rfl

private lemma two_mul_liftZMod4_add_one (x : ZMod 2) :
    2 * liftZMod4 (x + 1) = 2 * liftZMod4 x + 2 := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

private lemma add_two_eq_two_iff (z : ZMod 4) : z + 2 = 2 ↔ z = 0 := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> decide

private lemma add_two_eq_three_iff (z : ZMod 4) : z + 2 = 3 ↔ z = 1 := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> decide

/-- Reducing the lift $\hat{R}$ modulo $2$ recovers $R$. -/
@[simp]
lemma modTwoMat_liftMatZMod4 {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    modTwoMat (liftMatZMod4 R) = R := by
  ext i j
  simp [modTwoRingHom_liftZMod4]

/-- `modTwoMat` preserves matrix subtraction. -/
lemma modTwoMat_sub {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 4)) :
    modTwoMat (M₁ - M₂) = modTwoMat M₁ - modTwoMat M₂ := by
  ext i j; simp

/-- `modTwoMat` preserves matrix negation. -/
lemma modTwoMat_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) :
    modTwoMat (-M) = -modTwoMat M := by
  ext i j; simp

/-- The quadratic function $B_M(v) = \hat{v} M \hat{v}^T \in \mathbb{Z}_4$ associated with a
matrix $M \in M_n(\mathbb{Z}_4)$. -/
@[nolint defsWithUnderscore]
def quadBentZ4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) (v : Fin n → ZMod 2) : ZMod 4 :=
  dotProduct (liftVecZMod4 v) (M.mulVec (liftVecZMod4 v))

/-- Definitional expansion of `quadBentZ4`. -/
lemma quadBentZ4_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) (v : Fin n → ZMod 2) :
    quadBentZ4 M v = dotProduct (liftVecZMod4 v) (M.mulVec (liftVecZMod4 v)) := by rfl

/-- Evaluation lemma for `quadBentZ4`. -/
@[simp, grind =]
lemma quadBentZ4_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) (v : Fin n → ZMod 2) :
    quadBentZ4 M v = dotProduct (liftVecZMod4 v) (M.mulVec (liftVecZMod4 v)) := by rfl

/-- The quadratic function of the zero matrix is the zero function. -/
@[simp]
lemma quadBentZ4_zero (n : ℕ) : quadBentZ4 (0 : Matrix (Fin n) (Fin n) (ZMod 4)) = 0 := by
  ext v; simp

/-- Subtraction of matrices over $\mathbb{Z}_4$ yields pointwise subtraction of their quadratic
functions. -/
lemma quadBentZ4_sub {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 4)) :
    quadBentZ4 M₁ - quadBentZ4 M₂ = quadBentZ4 (M₁ - M₂) := by
  ext v
  simp [quadBentZ4_apply, Matrix.sub_mulVec, dotProduct_sub]

/-- Negating a matrix over $\mathbb{Z}_4$ negates its quadratic function. -/
lemma quadBentZ4_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 4)) :
    -quadBentZ4 M = quadBentZ4 (-M) := by
  ext v
  simp [quadBentZ4_apply, Matrix.neg_mulVec]

/-- Polarization identity for $B_M$: when $M$ is symmetric over $\mathbb{Z}_4$,
$B_M(u + v) = B_M(u) + B_M(v) + 2 \hat{u} M \hat{v}^T$. -/
lemma quadBentZ4_add {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 4)} (hM : M.IsSymm)
    (u v : Fin n → ZMod 2) :
    quadBentZ4 M (u + v) =
      quadBentZ4 M u + quadBentZ4 M v +
        2 * dotProduct (liftVecZMod4 u) (M.mulVec (liftVecZMod4 v)) := by
  let w : Fin n → ZMod 4 := fun i ↦ liftZMod4 (u i) * liftZMod4 (v i)
  have hvec : liftVecZMod4 (u + v) = liftVecZMod4 u + liftVecZMod4 v + (2 : ZMod 4) • w := by
    ext i
    simp only [liftVecZMod4_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, liftZMod4_add]
    ring
  have hsymm_pair : ∀ x y : Fin n → ZMod 4,
      dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := fun x y ↦ by
    calc dotProduct x (M.mulVec y)
        = dotProduct x (Mᵀ.mulVec y) := by rw [hM.eq]
      _ = dotProduct y (M.mulVec x) := Matrix.dotProduct_transpose_mulVec M x y
  have h4 : (4 : ZMod 4) = 0 := rfl
  simp only [quadBentZ4_apply, hvec, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hsymm_pair (liftVecZMod4 v) (liftVecZMod4 u),
    hsymm_pair w (liftVecZMod4 u), hsymm_pair w (liftVecZMod4 v)]
  linear_combination (dotProduct (liftVecZMod4 u) (M.mulVec w) +
    dotProduct (liftVecZMod4 v) (M.mulVec w) + dotProduct w (M.mulVec w)) * h4

/-- **Quadratic bent lemma**: any symmetric $n \times n$ matrix $M$ over $\mathbb{Z}_4$ whose
modulo-$2$ reduction is nonsingular yields a bent function $B_M : \mathbb{Z}_2^n \to \mathbb{Z}_4$.
-/
theorem isCharTwoBent_quadBentZ4 {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 4)}
    (hMsymm : M.IsSymm) (hdet : (modTwoMat M).det ≠ 0) :
    IsCharTwoBent n (quadBentZ4 M) := by
  rw [isCharTwoBent_iff]
  intro u hu
  let M' : Matrix (Fin n) (Fin n) (ZMod 2) := modTwoMat M
  have hM'unit : IsUnit M'.det := isUnit_iff_ne_zero.mpr hdet
  have hM'surj : Function.Surjective M'.mulVec := by
    have hinj : Function.Injective M'.mulVecLin :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M').mpr hM'unit)
    exact LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  have hui₀ : u i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
  obtain ⟨v₀, hv₀⟩ := hM'surj (Pi.single i₀ (1 : ZMod 2))
  have hdot_v₀ : dotProduct u (M'.mulVec v₀) = 1 := by
    rw [hv₀, dotProduct_single, mul_one, hui₀]
  have hmod_pair : ∀ x y : Fin n → ZMod 2,
      modTwoRingHom (dotProduct (liftVecZMod4 x) (M.mulVec (liftVecZMod4 y))) =
        dotProduct x (M'.mulVec y) := fun x y ↦ by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, liftVecZMod4_apply,
      modTwoRingHom_liftZMod4, M', modTwoMat_apply]
  have hdiff : ∀ v : Fin n → ZMod 2,
      quadBentZ4 M (v + u) - quadBentZ4 M v =
        quadBentZ4 M u + 2 * liftZMod4 (dotProduct u (M'.mulVec v)) := fun v ↦ by
    rw [add_comm v u, quadBentZ4_add hMsymm u v]
    have hsub : quadBentZ4 M u + quadBentZ4 M v +
        2 * dotProduct (liftVecZMod4 u) (M.mulVec (liftVecZMod4 v)) - quadBentZ4 M v =
        quadBentZ4 M u + 2 * dotProduct (liftVecZMod4 u) (M.mulVec (liftVecZMod4 v)) := by ring
    rw [hsub, two_mul_eq_two_mul_liftZMod4_modTwoRingHom, hmod_pair]
  have hshift : ∀ v : Fin n → ZMod 2,
      quadBentZ4 M ((v + v₀) + u) - quadBentZ4 M (v + v₀) =
        (quadBentZ4 M (v + u) - quadBentZ4 M v) + 2 := fun v ↦ by
    rw [hdiff (v + v₀), hdiff v, Matrix.mulVec_add, dotProduct_add, hdot_v₀,
      two_mul_liftZMod4_add_one]
    ring
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight v₀
  constructor
  · rw [bentDiffCount_def, bentDiffCount_def]
    refine Finset.card_equiv e fun v ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_addRight, hshift v,
      add_two_eq_two_iff]
  · rw [bentDiffCount_def, bentDiffCount_def]
    refine Finset.card_equiv e fun v ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_addRight, hshift v,
      add_two_eq_three_iff]

end ZMod4QuadraticBent

section SpreadSets

/-- A *symmetric spread set* of $n \times n$ matrices over $\mathbb{Z}_2$ is a set $U$ of
$2^n$ symmetric matrices such that every difference of two distinct matrices in $U$ has full
rank $n$ (equivalently, nonzero determinant). -/
@[nolint defsWithUnderscore]
def IsSymmSpreadSetZMod2 (n : ℕ) (U : Set (Matrix (Fin n) (Fin n) (ZMod 2))) : Prop :=
  (∀ R ∈ U, R.IsSymm) ∧ U.ncard = 2 ^ n ∧ RankMetric.IsConstantRankDistDiffSet n U

/-- Definitional equality for `IsSymmSpreadSetZMod2`. -/
lemma isSymmSpreadSetZMod2_def (n : ℕ) (U : Set (Matrix (Fin n) (Fin n) (ZMod 2))) :
    IsSymmSpreadSetZMod2 n U =
      ((∀ R ∈ U, R.IsSymm) ∧ U.ncard = 2 ^ n ∧ RankMetric.IsConstantRankDistDiffSet n U) := by
  rfl

/-- Unfolding characterization of `IsSymmSpreadSetZMod2`. -/
@[simp, grind =]
lemma isSymmSpreadSetZMod2_iff (n : ℕ) (U : Set (Matrix (Fin n) (Fin n) (ZMod 2))) :
    IsSymmSpreadSetZMod2 n U ↔
      (∀ R ∈ U, R.IsSymm) ∧ U.ncard = 2 ^ n ∧ RankMetric.IsConstantRankDistDiffSet n U := by
  rfl

private lemma rank_eq_self_iff_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M.rank = n ↔ M.det ≠ 0 := by
  constructor
  · intro hr
    have hr' : M.rank = Fintype.card (Fin n) := by simpa using hr
    have hsurj : Function.Surjective M.mulVecLin :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr'
    have hinj : Function.Injective M.mulVec :=
      LinearMap.injective_iff_surjective.mpr hsurj
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  · intro hdet
    simpa using Matrix.rank_of_det_ne_zero hdet

/-- Determinant characterization of `IsSymmSpreadSetZMod2`. -/
lemma isSymmSpreadSetZMod2_iff_det_ne_zero (n : ℕ)
    (U : Set (Matrix (Fin n) (Fin n) (ZMod 2))) :
    IsSymmSpreadSetZMod2 n U ↔
      (∀ R ∈ U, R.IsSymm) ∧ U.ncard = 2 ^ n ∧
        ∀ R ∈ U, ∀ S ∈ U, R ≠ S → (R - S).det ≠ 0 := by
  simp only [isSymmSpreadSetZMod2_iff, RankMetric.isConstantRankDistDiffSet_iff,
    rank_eq_self_iff_det_ne_zero]

/-- Translating a symmetric spread set by a symmetric matrix yields a symmetric spread set. -/
lemma IsSymmSpreadSetZMod2.sub_const {n : ℕ} {U : Set (Matrix (Fin n) (Fin n) (ZMod 2))}
    (hU : IsSymmSpreadSetZMod2 n U) {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)} (hB₀ : B₀.IsSymm) :
    IsSymmSpreadSetZMod2 n ((fun R ↦ R - B₀) '' U) := by
  rw [isSymmSpreadSetZMod2_iff_det_ne_zero] at hU ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact (hU.1 R hR).sub hB₀
  · rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ sub_left_injective h)]
    exact hU.2.1
  · rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ hne
    have hRS : R ≠ S := fun h ↦ hne (congrArg (fun M ↦ M - B₀) h)
    have hsub : (R - B₀) - (S - B₀) = R - S := by abel
    rw [hsub]
    exact hU.2.2 R hR S hS hRS

/-- The literal set $\{ B_{\hat{R}}, 0 \mid R \in U \setminus \{0\} \}$ attached to a set
$U$ of $n \times n$ matrices over $\mathbb{Z}_2$. -/
@[nolint defsWithUnderscore]
def mubentOfSpreadSetZMod2 (n : ℕ) (U : Set (Matrix (Fin n) (Fin n) (ZMod 2))) :
    Set ((Fin n → ZMod 2) → ZMod 4) :=
  insert 0 ((fun R ↦ quadBentZ4 (liftMatZMod4 R)) '' (U \ {0}))

/-- Definitional expansion of `mubentOfSpreadSetZMod2`. -/
lemma mubentOfSpreadSetZMod2_def (n : ℕ) (U : Set (Matrix (Fin n) (Fin n) (ZMod 2))) :
    mubentOfSpreadSetZMod2 n U =
      insert 0 ((fun R ↦ quadBentZ4 (liftMatZMod4 R)) '' (U \ {0})) := by
  rfl

/-- **Normalized symmetric spread-set mubent construction**: if $n \ge 1$ and $U$ is a
symmetric spread set over $\mathbb{Z}_2$ normalized so that $0 \in U$, then
`mubentOfSpreadSetZMod2 n U` is a mubent set of quadratic functions and produces a complete set
of MUBs in `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem isCharTwoMubentSet_mubentOfSpreadSetZMod2 {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Matrix (Fin n) (Fin n) (ZMod 2))} (hU : IsSymmSpreadSetZMod2 n U)
    (h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) ∈ U) :
    IsCharTwoMubentSet n (mubentOfSpreadSetZMod2 n U) ∧
      QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod 2))
        (charTwoMUBCollection n (mubentOfSpreadSetZMod2 n U)) := by
  rw [isSymmSpreadSetZMod2_iff_det_ne_zero] at hU
  have hUfin : U.Finite := Set.finite_of_ncard_ne_zero (by rw [hU.2.1]; positivity)
  have hbentR : ∀ R ∈ U \ {(0 : Matrix (Fin n) (Fin n) (ZMod 2))},
      IsCharTwoBent n (quadBentZ4 (liftMatZMod4 R)) := fun R ⟨hR, hR0⟩ ↦ by
    have hdet : (modTwoMat (liftMatZMod4 R)).det ≠ 0 := by
      rw [modTwoMat_liftMatZMod4]
      simpa using hU.2.2 R hR 0 h0 hR0
    exact isCharTwoBent_quadBentZ4 (isSymm_liftMatZMod4 (hU.1 R hR)) hdet
  have hdiffRS : ∀ R ∈ U \ {(0 : Matrix (Fin n) (Fin n) (ZMod 2))},
      ∀ S ∈ U \ {(0 : Matrix (Fin n) (Fin n) (ZMod 2))}, R ≠ S →
        IsCharTwoBent n (quadBentZ4 (liftMatZMod4 R) - quadBentZ4 (liftMatZMod4 S)) :=
    fun R ⟨hR, _⟩ S ⟨hS, _⟩ hRS ↦ by
      rw [quadBentZ4_sub]
      have hsymm : (liftMatZMod4 R - liftMatZMod4 S).IsSymm :=
        (isSymm_liftMatZMod4 (hU.1 R hR)).sub (isSymm_liftMatZMod4 (hU.1 S hS))
      have hdet : (modTwoMat (liftMatZMod4 R - liftMatZMod4 S)).det ≠ 0 := by
        rw [modTwoMat_sub, modTwoMat_liftMatZMod4, modTwoMat_liftMatZMod4]
        exact hU.2.2 R hR S hS hRS
      exact isCharTwoBent_quadBentZ4 hsymm hdet
  have h0_notMem :
      (0 : (Fin n → ZMod 2) → ZMod 4) ∉
        (fun R ↦ quadBentZ4 (liftMatZMod4 R)) '' (U \ {0}) := by
    rintro ⟨R, hR, hEq⟩
    exact (hbentR R hR).ne_zero hn hEq
  have hinjOn : Set.InjOn (fun R ↦ quadBentZ4 (liftMatZMod4 R)) (U \ {0}) := by
    intro R hR S hS hEq
    by_contra hRS
    have hzero : quadBentZ4 (liftMatZMod4 R) - quadBentZ4 (liftMatZMod4 S) = 0 :=
      sub_eq_zero.mpr hEq
    exact (hdiffRS R hR S hS hRS).ne_zero hn hzero
  have hmub : IsCharTwoMubentSet n (mubentOfSpreadSetZMod2 n U) := by
    rw [isCharTwoMubentSet_iff]
    refine ⟨?_, ?_⟩
    · have hdiff_fin : (U \ {(0 : Matrix (Fin n) (Fin n) (ZMod 2))}).Finite := hUfin.sdiff
      have hdiff_card : (U \ {(0 : Matrix (Fin n) (Fin n) (ZMod 2))}).ncard = 2 ^ n - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem h0, hU.2.1]
      have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [mubentOfSpreadSetZMod2_def,
        Set.ncard_insert_of_notMem h0_notMem (hdiff_fin.image _),
        hinjOn.ncard_image, hdiff_card, Nat.sub_add_cancel hpow_pos,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · rintro B₁ (rfl | ⟨R, hR, rfl⟩) B₂ (rfl | ⟨S, hS, rfl⟩) hne
      · exact (hne rfl).elim
      · rw [zero_sub]
        exact (hbentR S hS).neg
      · rw [sub_zero]
        exact hbentR R hR
      · have hRS : R ≠ S := fun h ↦ hne (congrArg (fun M ↦ quadBentZ4 (liftMatZMod4 M)) h)
        exact hdiffRS R hR S hS hRS
  exact ⟨hmub, char_2_bent hn hmub⟩

/-- Translating any symmetric spread set $U$ by any $B_\bullet \in U$ yields a mubent set
`mubentOfSpreadSetZMod2 n ((fun R ↦ R - B_\bullet) '' U)` and a complete MUB set. -/
theorem isCharTwoMubentSet_mubentOfSpreadSetZMod2_translate {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Matrix (Fin n) (Fin n) (ZMod 2))} (hU : IsSymmSpreadSetZMod2 n U)
    {B₀ : Matrix (Fin n) (Fin n) (ZMod 2)} (hB₀ : B₀ ∈ U) :
    IsCharTwoMubentSet n (mubentOfSpreadSetZMod2 n ((fun R ↦ R - B₀) '' U)) ∧
      QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod 2))
        (charTwoMUBCollection n (mubentOfSpreadSetZMod2 n ((fun R ↦ R - B₀) '' U))) :=
  isCharTwoMubentSet_mubentOfSpreadSetZMod2 hn (hU.sub_const (hU.1 B₀ hB₀)) ⟨B₀, hB₀, sub_self B₀⟩

/-- **General symmetric spread-set mubent construction**: every symmetric spread set $U$
over $\mathbb{Z}_2$ (for $n \ge 1$, without requiring $0 \in U$) yields, after shifting by
some $B_\bullet \in U$, a mubent set of quadratic functions and a complete set of MUBs in
`EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem exists_mubentSet_of_isSymmSpreadSetZMod2 {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Matrix (Fin n) (Fin n) (ZMod 2))} (hU : IsSymmSpreadSetZMod2 n U) :
    ∃ B₀ ∈ U,
      let U' := (fun R ↦ R - B₀) '' U
      IsCharTwoMubentSet n (mubentOfSpreadSetZMod2 n U') ∧
        (∀ B ∈ mubentOfSpreadSetZMod2 n U',
          B = 0 ∨ ∃ R ∈ U' \ {0}, B = quadBentZ4 (liftMatZMod4 R)) ∧
        QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod 2))
          (charTwoMUBCollection n (mubentOfSpreadSetZMod2 n U')) := by
  have hne : U.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hU.2.1]; positivity)
  obtain ⟨B₀, hB₀⟩ := hne
  obtain ⟨hmub, hcomplete⟩ := isCharTwoMubentSet_mubentOfSpreadSetZMod2_translate hn hU hB₀
  refine ⟨B₀, hB₀, hmub, ?_, hcomplete⟩
  rintro B (rfl | ⟨R, hR, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨R, hR, rfl⟩

/-- First matrix $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ of the unshifted $2 \times 2$
counterexample spread set. -/
@[nolint defsWithUnderscore]
def ceMat0 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1

/-- Definitional expansion of `ceMat0`. -/
lemma ceMat0_def :
    ceMat0 =
      Matrix.of (fun
        | 0, 0 => 1
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => 1 : Fin 2 → Fin 2 → ZMod 2) := by
  rfl

/-- Second matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of the unshifted $2 \times 2$
counterexample spread set. -/
@[nolint defsWithUnderscore]
def ceMat1 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional expansion of `ceMat1`. -/
lemma ceMat1_def :
    ceMat1 =
      Matrix.of (fun
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => 0 : Fin 2 → Fin 2 → ZMod 2) := by
  rfl

/-- Third matrix $\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ of the unshifted $2 \times 2$
counterexample spread set. -/
@[nolint defsWithUnderscore]
def ceMat2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1

/-- Definitional expansion of `ceMat2`. -/
lemma ceMat2_def :
    ceMat2 =
      Matrix.of (fun
        | 0, 0 => 0
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 1 : Fin 2 → Fin 2 → ZMod 2) := by
  rfl

/-- Fourth matrix $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ of the unshifted $2 \times 2$
counterexample spread set. -/
@[nolint defsWithUnderscore]
def ceMat3 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 0

/-- Definitional expansion of `ceMat3`. -/
lemma ceMat3_def :
    ceMat3 =
      Matrix.of (fun
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 0 : Fin 2 → Fin 2 → ZMod 2) := by
  rfl

/-- Explicit $4$-element symmetric spread set in $M_2(\mathbb{Z}_2)$ that does not contain $0$. -/
@[nolint defsWithUnderscore]
def charTwoCounterexampleSpreadSet : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  {ceMat0, ceMat1, ceMat2, ceMat3}

/-- Definitional expansion of `charTwoCounterexampleSpreadSet`. -/
lemma charTwoCounterexampleSpreadSet_def :
    charTwoCounterexampleSpreadSet = {ceMat0, ceMat1, ceMat2, ceMat3} := by
  rfl

private lemma ceMat0_ne_ceMat1 : ceMat0 ≠ ceMat1 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 0; simp [ceMat0, ceMat1] at h0
private lemma ceMat0_ne_ceMat2 : ceMat0 ≠ ceMat2 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 0; simp [ceMat0, ceMat2] at h0
private lemma ceMat0_ne_ceMat3 : ceMat0 ≠ ceMat3 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 1) 1; simp [ceMat0, ceMat3] at h0
private lemma ceMat1_ne_ceMat2 : ceMat1 ≠ ceMat2 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 1; simp [ceMat1, ceMat2] at h0
private lemma ceMat1_ne_ceMat3 : ceMat1 ≠ ceMat3 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 0; simp [ceMat1, ceMat3] at h0
private lemma ceMat2_ne_ceMat3 : ceMat2 ≠ ceMat3 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 0; simp [ceMat2, ceMat3] at h0
private lemma ceMat0_ne_zero : ceMat0 ≠ 0 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 0; simp [ceMat0] at h0
private lemma ceMat1_ne_zero : ceMat1 ≠ 0 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 1; simp [ceMat1] at h0
private lemma ceMat2_ne_zero : ceMat2 ≠ 0 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 1) 1; simp [ceMat2] at h0
private lemma ceMat3_ne_zero : ceMat3 ≠ 0 := fun h ↦ by
  have h0 := congr_fun (congr_fun h 0) 0; simp [ceMat3] at h0

/-- `charTwoCounterexampleSpreadSet` is a symmetric spread set in $M_2(\mathbb{Z}_2)$. -/
theorem isSymmSpreadSetZMod2_charTwoCounterexampleSpreadSet :
    IsSymmSpreadSetZMod2 2 charTwoCounterexampleSpreadSet := by
  rw [isSymmSpreadSetZMod2_iff_det_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro R (rfl | rfl | rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  · have hnot0 : ceMat0 ∉ ({ceMat1, ceMat2, ceMat3} : Set _) := by
      simp [ceMat0_ne_ceMat1, ceMat0_ne_ceMat2, ceMat0_ne_ceMat3]
    have hnot1 : ceMat1 ∉ ({ceMat2, ceMat3} : Set _) := by
      simp [ceMat1_ne_ceMat2, ceMat1_ne_ceMat3]
    have hnot2 : ceMat2 ∉ ({ceMat3} : Set _) := by simp [ceMat2_ne_ceMat3]
    rw [charTwoCounterexampleSpreadSet, Set.ncard_insert_of_notMem hnot0 (by simp),
      Set.ncard_insert_of_notMem hnot1 (by simp),
      Set.ncard_insert_of_notMem hnot2 (Set.finite_singleton _), Set.ncard_singleton]
    norm_num
  · rintro R hR S hS hne
    rcases hR with rfl | rfl | rfl | rfl <;> rcases hS with rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | simp [Matrix.det_fin_two, ceMat0, ceMat1, ceMat2, ceMat3]

/-- The zero matrix does not belong to `charTwoCounterexampleSpreadSet`. -/
theorem zero_notMem_charTwoCounterexampleSpreadSet :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∉ charTwoCounterexampleSpreadSet := by
  simp [charTwoCounterexampleSpreadSet, ceMat0_ne_zero.symm, ceMat1_ne_zero.symm,
    ceMat2_ne_zero.symm, ceMat3_ne_zero.symm]

private lemma quadBentZ4_lift_fin2 (R : Matrix (Fin 2) (Fin 2) (ZMod 2)) (x y : ZMod 2) :
    quadBentZ4 (liftMatZMod4 R) ![x, y] =
      liftZMod4 x * (liftZMod4 (R 0 0) * liftZMod4 x + liftZMod4 (R 0 1) * liftZMod4 y) +
      liftZMod4 y * (liftZMod4 (R 1 0) * liftZMod4 x + liftZMod4 (R 1 1) * liftZMod4 y) := by
  simp [quadBentZ4_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- **Counterexample to unshifted spread-set mubentness**: `charTwoCounterexampleSpreadSet` is a
symmetric spread set in $M_2(\mathbb{Z}_2)$ avoiding $0$, yet its literal unshifted image
`mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet` fails both the cardinality condition
(having size $5 \ne 4$) and the bentness condition (containing the non-bent quadratic function
`quadBentZ4 (liftMatZMod4 ceMat0)`). -/
theorem not_isCharTwoMubentSet_unshifted_counterexample :
    IsSymmSpreadSetZMod2 2 charTwoCounterexampleSpreadSet ∧
      (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∉ charTwoCounterexampleSpreadSet ∧
      (mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet).ncard = 5 ∧
      ¬ IsCharTwoBent 2 (quadBentZ4 (liftMatZMod4 ceMat0)) ∧
      quadBentZ4 (liftMatZMod4 ceMat0) ∈ mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet ∧
      ¬ IsCharTwoMubentSet 2 (mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet) := by
  let f0 := quadBentZ4 (liftMatZMod4 ceMat0)
  let f1 := quadBentZ4 (liftMatZMod4 ceMat1)
  let f2 := quadBentZ4 (liftMatZMod4 ceMat2)
  let f3 := quadBentZ4 (liftMatZMod4 ceMat3)
  have hf0_nz : f0 ≠ 0 := fun h ↦ by
    have hv := congr_fun h ![1, 0]
    simp only [f0, quadBentZ4_lift_fin2, ceMat0, Matrix.of_apply, liftZMod4_zero, liftZMod4_one,
      Pi.zero_apply] at hv; cases hv
  have hf1_nz : f1 ≠ 0 := fun h ↦ by
    have hv := congr_fun h ![1, 1]
    simp only [f1, quadBentZ4_lift_fin2, ceMat1, Matrix.of_apply, liftZMod4_zero, liftZMod4_one,
      Pi.zero_apply] at hv; cases hv
  have hf2_nz : f2 ≠ 0 := fun h ↦ by
    have hv := congr_fun h ![0, 1]
    simp only [f2, quadBentZ4_lift_fin2, ceMat2, Matrix.of_apply, liftZMod4_zero, liftZMod4_one,
      Pi.zero_apply] at hv; cases hv
  have hf3_nz : f3 ≠ 0 := fun h ↦ by
    have hv := congr_fun h ![1, 0]
    simp only [f3, quadBentZ4_lift_fin2, ceMat3, Matrix.of_apply, liftZMod4_zero, liftZMod4_one,
      Pi.zero_apply] at hv; cases hv
  have hf01 : f0 ≠ f1 := fun h ↦ by
    have hv := congr_fun h ![1, 0]
    simp only [f0, f1, quadBentZ4_lift_fin2, ceMat0, ceMat1, Matrix.of_apply, liftZMod4_zero,
      liftZMod4_one] at hv; cases hv
  have hf02 : f0 ≠ f2 := fun h ↦ by
    have hv := congr_fun h ![1, 0]
    simp only [f0, f2, quadBentZ4_lift_fin2, ceMat0, ceMat2, Matrix.of_apply, liftZMod4_zero,
      liftZMod4_one] at hv; cases hv
  have hf03 : f0 ≠ f3 := fun h ↦ by
    have hv := congr_fun h ![0, 1]
    simp only [f0, f3, quadBentZ4_lift_fin2, ceMat0, ceMat3, Matrix.of_apply, liftZMod4_zero,
      liftZMod4_one] at hv; cases hv
  have hf12 : f1 ≠ f2 := fun h ↦ by
    have hv := congr_fun h ![0, 1]
    simp only [f1, f2, quadBentZ4_lift_fin2, ceMat1, ceMat2, Matrix.of_apply, liftZMod4_zero,
      liftZMod4_one] at hv; cases hv
  have hf13 : f1 ≠ f3 := fun h ↦ by
    have hv := congr_fun h ![1, 0]
    simp only [f1, f3, quadBentZ4_lift_fin2, ceMat1, ceMat3, Matrix.of_apply, liftZMod4_zero,
      liftZMod4_one] at hv; cases hv
  have hf23 : f2 ≠ f3 := fun h ↦ by
    have hv := congr_fun h ![1, 0]
    simp only [f2, f3, quadBentZ4_lift_fin2, ceMat2, ceMat3, Matrix.of_apply, liftZMod4_zero,
      liftZMod4_one] at hv; cases hv
  have hmub_eq : mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet =
      {0, f0, f1, f2, f3} := by
    ext g
    simp only [mubentOfSpreadSetZMod2_def, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff,
      Set.mem_singleton_iff, charTwoCounterexampleSpreadSet]
    constructor
    · rintro (rfl | ⟨R, ⟨hR | rfl | rfl | rfl, _⟩, rfl⟩)
      · exact Or.inl rfl
      · rw [hR]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨ceMat0, ⟨Or.inl rfl, ceMat0_ne_zero⟩, rfl⟩
      · exact Or.inr ⟨ceMat1, ⟨Or.inr (Or.inl rfl), ceMat1_ne_zero⟩, rfl⟩
      · exact Or.inr ⟨ceMat2, ⟨Or.inr (Or.inr (Or.inl rfl)), ceMat2_ne_zero⟩, rfl⟩
      · exact Or.inr ⟨ceMat3, ⟨Or.inr (Or.inr (Or.inr rfl)), ceMat3_ne_zero⟩, rfl⟩
  have hncard : (mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet).ncard = 5 := by
    rw [hmub_eq,
      Set.ncard_insert_of_notMem (by simp [hf0_nz.symm, hf1_nz.symm, hf2_nz.symm, hf3_nz.symm])
        (by simp),
      Set.ncard_insert_of_notMem (by simp [hf01, hf02, hf03]) (by simp),
      Set.ncard_insert_of_notMem (by simp [hf12, hf13]) (by simp),
      Set.ncard_insert_of_notMem (by simp [hf23]) (Set.finite_singleton _),
      Set.ncard_singleton]
  have hnotbent : ¬ IsCharTwoBent 2 f0 := by
    intro hbent
    let u : Fin 2 → ZMod 2 := ![1, 1]
    have hu : u ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [u] at h0
    have ha0 : (![0, 0] + u : Fin 2 → ZMod 2) = ![1, 1] := by ext i; fin_cases i <;> rfl
    have ha1 : (![0, 1] + u : Fin 2 → ZMod 2) = ![1, 0] := by ext i; fin_cases i <;> rfl
    have ha2 : (![1, 0] + u : Fin 2 → ZMod 2) = ![0, 1] := by ext i; fin_cases i <;> rfl
    have ha3 : (![1, 1] + u : Fin 2 → ZMod 2) = ![0, 0] := by ext i; fin_cases i <;> rfl
    have hdiff0 : ∀ v : Fin 2 → ZMod 2, f0 (v + u) - f0 v = 0 := by
      intro v
      have hvec : v = ![0, 0] ∨ v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
        rcases zmod2_cases (v 0) with h0 | h0 <;> rcases zmod2_cases (v 1) with h1 | h1
        · exact Or.inl (funext fun i ↦ by fin_cases i <;> assumption)
        · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> assumption))
        · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> assumption)))
        · exact Or.inr (Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> assumption)))
      rcases hvec with rfl | rfl | rfl | rfl
      · rw [ha0]; simp only [f0, quadBentZ4_lift_fin2, ceMat0, Matrix.of_apply,
          liftZMod4_zero, liftZMod4_one]; rfl
      · rw [ha1]; simp only [f0, quadBentZ4_lift_fin2, ceMat0, Matrix.of_apply,
          liftZMod4_zero, liftZMod4_one]; rfl
      · rw [ha2]; simp only [f0, quadBentZ4_lift_fin2, ceMat0, Matrix.of_apply,
          liftZMod4_zero, liftZMod4_one]; rfl
      · rw [ha3]; simp only [f0, quadBentZ4_lift_fin2, ceMat0, Matrix.of_apply,
          liftZMod4_zero, liftZMod4_one]; rfl
    have hc0 : bentDiffCount 2 f0 u 0 = 4 := by
      rw [bentDiffCount_def, Finset.filter_true_of_mem (fun v _ ↦ hdiff0 v)]; decide
    have hc2 : bentDiffCount 2 f0 u 2 = 0 := by
      rw [bentDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; rw [hdiff0 v]; decide
    have h02 := ((isCharTwoBent_iff _ _).mp hbent u hu).1
    rw [hc0, hc2] at h02; omega
  have hf0_mem : f0 ∈ mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet := by
    rw [hmub_eq]; exact Or.inr (Or.inl rfl)
  have hnotmub :
      ¬ IsCharTwoMubentSet 2 (mubentOfSpreadSetZMod2 2 charTwoCounterexampleSpreadSet) := by
    intro hmub
    have hcard := ((isCharTwoMubentSet_iff _ _).mp hmub).1
    rw [hncard] at hcard
    have h4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
    omega
  exact ⟨isSymmSpreadSetZMod2_charTwoCounterexampleSpreadSet,
    zero_notMem_charTwoCounterexampleSpreadSet, hncard, hnotbent, hf0_mem, hnotmub⟩

/-- Translating `charTwoCounterexampleSpreadSet` by `ceMat3` repairs it into a normalized
symmetric spread set producing a valid mubent set and complete MUB set in $\mathbb{C}^4$. -/
theorem charTwoCounterexampleSpreadSet_shifted_mubent :
    let U' := (fun R ↦ R - ceMat3) '' charTwoCounterexampleSpreadSet
    IsCharTwoMubentSet 2 (mubentOfSpreadSetZMod2 2 U') ∧
      QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin 2 → ZMod 2))
        (charTwoMUBCollection 2 (mubentOfSpreadSetZMod2 2 U')) :=
  isCharTwoMubentSet_mubentOfSpreadSetZMod2_translate (by norm_num)
    isSymmSpreadSetZMod2_charTwoCounterexampleSpreadSet
    (by simp [charTwoCounterexampleSpreadSet])

end SpreadSets

end Papers.arxiv_2605_17594
