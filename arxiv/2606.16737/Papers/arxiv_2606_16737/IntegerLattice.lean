module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Valorani, "The Algebra of Units: From
   Buckingham's Pi-grec Theorem to Latent-Variable Learning", arXiv:2606.16737 (v1),
   https://arxiv.org/abs/2606.16737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Papers.arxiv_2606_16737.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Integer Lattice Search and Named $\Pi$-Group Identification

This module formalizes the integer-lattice methodology for recovering named dimensionless
$\Pi$ groups from the $\Pi$-group subspace $\ker(\alpha^T)$:

1. **Failure of orthogonal rotations**: right-multiplying an orthonormal basis $V$ by an
   orthogonal matrix $R \in O(r)$ preserves pairwise column orthogonality, so no orthogonal
   rotation can align columns of $V$ with non-orthogonal named $\Pi$-group exponent vectors.
2. **Integer lattice and discrete projector gap**: non-lattice integer vectors
   $a \in \mathbb{Z}^k \setminus \ker(\alpha^T)$ satisfy a uniform positive projection residual
   lower bound $\|a - P a\|_2 \ge 1 / \|\alpha\|_2$, yielding exact membership testing over
   bounded integer boxes $\{-m_{\max}, \ldots, m_{\max}\}^k$ whenever
   $\varepsilon \|\alpha\|_2 \sqrt{k}\, m_{\max} < 1$.
3. **Canonical primitive reduction and sorting keys**: entry-wise $\gcd$ reduction and
   first-nonzero sign normalisation yield a unique canonical primitive representative on each
   rational line, together with the $(\ell_0, \ell_2)$ sorting keys.
4. **Repeating-variable filter and Buckingham basis theorem**: given $n$ repeating variables
   $\mathcal{R}$ whose dimensional submatrix has nonzero determinant, the adjugate-constructed
   Buckingham vectors are the unique canonical primitive lattice vectors satisfying the
   repeating-variable filter, form an $\mathbb{R}$-basis of $\ker(\alpha^T)$, and form a
   $\mathbb{Z}$-basis of the full integer lattice $\mathcal{L} = \ker(\alpha^T) \cap \mathbb{Z}^k$
   whenever the repeating-variable submatrix is unimodular ($|\det| = 1$).

## Source correspondence

Formalizes Section 5 (`sec:lattice`) and the integer lattice search algorithm (`alg:lattice`) of
`arXiv:2606.16737v1` (`paper_archiv.tex`), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2606_16737

open scoped RealInnerProductSpace Matrix

section OrthogonalRotationFailure

variable {k r : ℕ}

/-- Right-multiplying a matrix with orthonormal columns by an orthogonal matrix preserves column
orthonormality. -/
theorem isOrthonormalCols_mul_orthogonalGroup {V : Matrix (Fin k) (Fin r) ℝ}
    (hV : V.IsOrthonormalCols) {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    (V * R).IsOrthonormalCols :=
  hV.mul (Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hR))

/-- Distinct columns of an orthogonally rotated orthonormal basis remain mutually orthogonal. -/
theorem dotProduct_col_mul_orthogonalGroup {V : Matrix (Fin k) (Fin r) ℝ}
    (hV : V.IsOrthonormalCols) {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin r) ℝ) {p q : Fin r} (hpq : p ≠ q) :
    dotProduct (fun i ↦ (V * R) i p) (fun i ↦ (V * R) i q) = 0 := by
  have horth : (V * R)ᵀ * (V * R) = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_mul_orthogonalGroup hV hR)
  have hentry := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M p q) horth
  rw [Matrix.mul_apply] at hentry
  simpa [Matrix.transpose_apply, Matrix.one_apply, hpq, dotProduct] using hentry

/-- No orthogonal rotation of an orthonormal basis `V` can simultaneously align two distinct
columns with nonzero scalar multiples of two non-orthogonal vectors `a` and `b`. -/
theorem no_orthogonal_rotation_aligns_nonorthogonal {V : Matrix (Fin k) (Fin r) ℝ}
    (hV : V.IsOrthonormalCols) {a b : Fin k → ℝ} (hnonorth : dotProduct a b ≠ 0)
    {p q : Fin r} (hpq : p ≠ q) :
    ¬ ∃ R : Matrix (Fin r) (Fin r) ℝ, R ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        (fun i ↦ (V * R) i p) = c₁ • a ∧ (fun i ↦ (V * R) i q) = c₂ • b := by
  rintro ⟨R, hR, c₁, c₂, hc₁, hc₂, hcol₁, hcol₂⟩
  have hzero := dotProduct_col_mul_orthogonalGroup hV hR hpq
  rw [hcol₁, hcol₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hzero
  exact mul_ne_zero hc₁ (mul_ne_zero hc₂ hnonorth) hzero

end OrthogonalRotationFailure

section IntegerLatticeAndProjectorGap

variable {k n : ℕ}

/-- Embed an integer exponent vector `a : Fin k → ℤ` into `EuclideanSpace ℝ (Fin k)`. -/
def intVecToEuclidean (a : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ (a j : ℝ))

theorem intVecToEuclidean_def (a : Fin k → ℤ) :
    intVecToEuclidean a = WithLp.toLp 2 (fun j ↦ (a j : ℝ)) := by rfl

@[simp]
theorem intVecToEuclidean_apply (a : Fin k → ℤ) (j : Fin k) :
    intVecToEuclidean a j = (a j : ℝ) := by rfl

@[simp]
theorem intVecToEuclidean_zero : intVecToEuclidean (0 : Fin k → ℤ) = 0 := by
  ext j
  simp

@[simp]
theorem intVecToEuclidean_add (a b : Fin k → ℤ) :
    intVecToEuclidean (a + b) = intVecToEuclidean a + intVecToEuclidean b := by
  ext j
  simp

@[simp]
theorem intVecToEuclidean_neg (a : Fin k → ℤ) :
    intVecToEuclidean (-a) = -intVecToEuclidean a := by
  ext j
  simp

@[simp]
theorem intVecToEuclidean_sub (a b : Fin k → ℤ) :
    intVecToEuclidean (a - b) = intVecToEuclidean a - intVecToEuclidean b := by
  ext j
  simp

/-- The integer-to-Euclidean embedding is compatible with integer scalar multiplication. -/
theorem intVecToEuclidean_smul (c : ℤ) (a : Fin k → ℤ) :
    intVecToEuclidean (c • a) = (c : ℝ) • intVecToEuclidean a := by
  ext j
  simp

/-- The integer-to-Euclidean embedding preserves finite sums. -/
theorem intVecToEuclidean_sum {ι : Type*} (s : Finset ι) (f : ι → Fin k → ℤ) :
    intVecToEuclidean (∑ i ∈ s, f i) = ∑ i ∈ s, intVecToEuclidean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The embedding `intVecToEuclidean` is injective. -/
theorem intVecToEuclidean_injective : Function.Injective (intVecToEuclidean (k := k)) := by
  intro a b hab
  ext j
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) hab
  simp only [intVecToEuclidean_apply, Int.cast_inj] at hj
  exact hj

@[simp]
theorem intVecToEuclidean_eq_zero_iff (a : Fin k → ℤ) :
    intVecToEuclidean a = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact intVecToEuclidean_injective (by simpa using h)
  · rintro rfl
    exact intVecToEuclidean_zero

/-- Applying `(intToRealMatrix α)ᵀ.toEuclideanLin` to an embedded integer vector matches
embedding `αᵀ *ᵥ a`. -/
theorem toEuclideanLin_intToRealMatrix_transpose (α : Matrix (Fin k) (Fin n) ℤ) (a : Fin k → ℤ) :
    (intToRealMatrix α)ᵀ.toEuclideanLin (intVecToEuclidean a) = intVecToEuclidean (αᵀ *ᵥ a) := by
  ext i
  simp only [toEuclideanLin_apply_coord, Matrix.transpose_apply, intToRealMatrix_apply,
    intVecToEuclidean_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

/-- The integer lattice $\mathcal{L} = \ker(\alpha^T) \cap \mathbb{Z}^k$ of dimensionless
integer exponent vectors. -/
def integerLattice (α : Matrix (Fin k) (Fin n) ℤ) : Submodule ℤ (Fin k → ℤ) :=
  LinearMap.ker αᵀ.mulVecLin

theorem integerLattice_def (α : Matrix (Fin k) (Fin n) ℤ) :
    integerLattice α = LinearMap.ker αᵀ.mulVecLin := by rfl

@[simp]
theorem mem_integerLattice_iff (α : Matrix (Fin k) (Fin n) ℤ) (a : Fin k → ℤ) :
    a ∈ integerLattice α ↔ αᵀ *ᵥ a = 0 := by
  rw [integerLattice_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- An integer vector belongs to `integerLattice α` iff its real embedding lies in
`piSubspace (intToRealMatrix α)`. -/
theorem mem_integerLattice_iff_mem_piSubspace (α : Matrix (Fin k) (Fin n) ℤ) (a : Fin k → ℤ) :
    a ∈ integerLattice α ↔ intVecToEuclidean a ∈ piSubspace (intToRealMatrix α) := by
  rw [mem_integerLattice_iff, mem_piSubspace_iff, toEuclideanLin_intToRealMatrix_transpose,
    intVecToEuclidean_eq_zero_iff]

/-- The orthogonal projection residual onto `piSubspace α` vanishes iff the vector lies in
`piSubspace α`. -/
theorem norm_sub_starProjection_eq_zero_iff (α : Matrix (Fin k) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖x - (piSubspace α).starProjection x‖ = 0 ↔ x ∈ piSubspace α := by
  rw [norm_eq_zero, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Discrete projector spectral gap: every integer vector outside `integerLattice α` has
orthogonal projection residual at least `1 / spectralNorm (intToRealMatrix α)`. -/
theorem integerLattice_projector_gap (α : Matrix (Fin k) (Fin n) ℤ)
    (hα : intToRealMatrix α ≠ 0) {a : Fin k → ℤ} (ha : a ∉ integerLattice α) :
    1 / Matrix.spectralNorm (intToRealMatrix α) ≤
      ‖intVecToEuclidean a -
        (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ := by
  have hmul_ne : αᵀ *ᵥ a ≠ 0 := by
    rwa [mem_integerLattice_iff] at ha
  have hex : ∃ i : Fin n, (αᵀ *ᵥ a) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmul_ne (funext hall)
  rcases hex with ⟨i, hi⟩
  have hge_one_int : (1 : ℤ) ≤ |(αᵀ *ᵥ a) i| := Int.one_le_abs hi
  have hge_one_coord : (1 : ℝ) ≤ ‖intVecToEuclidean (αᵀ *ᵥ a) i‖ := by
    rw [intVecToEuclidean_apply, Real.norm_eq_abs]
    exact_mod_cast hge_one_int
  have hge_one_norm : (1 : ℝ) ≤ ‖intVecToEuclidean (αᵀ *ᵥ a)‖ :=
    hge_one_coord.trans (PiLp.norm_apply_le _ i)
  have hproj_ker : (intToRealMatrix α)ᵀ.toEuclideanLin
      ((piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)) = 0 :=
    (mem_piSubspace_iff (intToRealMatrix α) _).mp (Submodule.starProjection_apply_mem _ _)
  have hlin_sub : (intToRealMatrix α)ᵀ.toEuclideanLin
      (intVecToEuclidean a -
        (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)) =
      intVecToEuclidean (αᵀ *ᵥ a) := by
    rw [map_sub, hproj_ker, sub_zero, toEuclideanLin_intToRealMatrix_transpose]
  have hbound : (1 : ℝ) ≤ Matrix.spectralNorm (intToRealMatrix α) *
      ‖intVecToEuclidean a -
        (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ := by
    calc (1 : ℝ)
      _ ≤ ‖intVecToEuclidean (αᵀ *ᵥ a)‖ := hge_one_norm
      _ = ‖(intToRealMatrix α)ᵀ.toEuclideanLin
            (intVecToEuclidean a -
              (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a))‖ := by
          rw [hlin_sub]
      _ ≤ Matrix.spectralNorm (intToRealMatrix α)ᵀ *
            ‖intVecToEuclidean a -
              (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ _
      _ = Matrix.spectralNorm (intToRealMatrix α) *
            ‖intVecToEuclidean a -
              (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ := by
          rw [Matrix.spectralNorm_transpose]
  have hsn_pos : 0 < Matrix.spectralNorm (intToRealMatrix α) :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff _).not.mpr hα))
  rwa [div_le_iff₀' hsn_pos]

/-- Exactness of the relative projection residual test for a single nonzero integer vector `a`
whenever `ε * spectralNorm (intToRealMatrix α) * ‖intVecToEuclidean a‖ < 1`. -/
theorem mem_integerLattice_iff_proj_residual_lt_of_norm (α : Matrix (Fin k) (Fin n) ℤ)
    (hα : intToRealMatrix α ≠ 0) {a : Fin k → ℤ} (ha_ne : a ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε_bound : ε * Matrix.spectralNorm (intToRealMatrix α) * ‖intVecToEuclidean a‖ < 1) :
    ‖intVecToEuclidean a -
      (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ <
        ε * ‖intVecToEuclidean a‖ ↔ a ∈ integerLattice α := by
  have hsn_pos : 0 < Matrix.spectralNorm (intToRealMatrix α) :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff _).not.mpr hα))
  have hnorm_pos : 0 < ‖intVecToEuclidean a‖ :=
    norm_pos_iff.mpr ((intVecToEuclidean_eq_zero_iff a).not.mpr ha_ne)
  constructor
  · intro hlt
    by_contra hnot
    have hgap := integerLattice_projector_gap α hα hnot
    have h1 : 1 / Matrix.spectralNorm (intToRealMatrix α) < ε * ‖intVecToEuclidean a‖ :=
      lt_of_le_of_lt hgap hlt
    have h2 : (1 : ℝ) < Matrix.spectralNorm (intToRealMatrix α) * (ε * ‖intVecToEuclidean a‖) :=
      (div_lt_iff₀' hsn_pos).mp h1
    linarith
  · intro hmem
    have hzero : ‖intVecToEuclidean a -
        (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ = 0 :=
      (norm_sub_starProjection_eq_zero_iff (intToRealMatrix α) (intVecToEuclidean a)).mpr
        ((mem_integerLattice_iff_mem_piSubspace α a).mp hmem)
    rw [hzero]
    exact mul_pos hε hnorm_pos

/-- Euclidean norm bound for integer vectors lying in the cube `[-mMax, mMax]^k`. -/
theorem norm_intVecToEuclidean_le_of_box {mMax : ℕ} {a : Fin k → ℤ}
    (ha_box : ∀ j : Fin k, |a j| ≤ (mMax : ℤ)) :
    ‖intVecToEuclidean a‖ ≤ Real.sqrt k * (mMax : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin k, ‖intVecToEuclidean a j‖ ^ 2 ≤ (k : ℝ) * (mMax : ℝ) ^ 2 := by
    calc ∑ j : Fin k, ‖intVecToEuclidean a j‖ ^ 2
      _ ≤ ∑ _j : Fin k, (mMax : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [intVecToEuclidean_apply, Real.norm_eq_abs]
          have hj : |(a j : ℝ)| ≤ (mMax : ℝ) := by exact_mod_cast ha_box j
          nlinarith [abs_nonneg (a j : ℝ)]
      _ = (k : ℝ) * (mMax : ℝ) ^ 2 := by
          simp
  calc Real.sqrt (∑ j : Fin k, ‖intVecToEuclidean a j‖ ^ 2)
    _ ≤ Real.sqrt ((k : ℝ) * (mMax : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (k : ℝ) * Real.sqrt ((mMax : ℝ) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg k) _
    _ = Real.sqrt (k : ℝ) * (mMax : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg mMax)]

/-- Exactness of the relative projection residual test across the bounded integer search cube
`{-mMax, ..., mMax}^k \ {0}` whenever
`ε * (spectralNorm (intToRealMatrix α) * √k * mMax) < 1`. -/
theorem mem_integerLattice_iff_proj_residual_lt (α : Matrix (Fin k) (Fin n) ℤ)
    (hα : intToRealMatrix α ≠ 0) (mMax : ℕ) {a : Fin k → ℤ} (ha_ne : a ≠ 0)
    (ha_box : ∀ j : Fin k, |a j| ≤ (mMax : ℤ)) {ε : ℝ} (hε : 0 < ε)
    (hε_bound : ε * (Matrix.spectralNorm (intToRealMatrix α) * Real.sqrt k * (mMax : ℝ)) < 1) :
    ‖intVecToEuclidean a -
      (piSubspace (intToRealMatrix α)).starProjection (intVecToEuclidean a)‖ <
        ε * ‖intVecToEuclidean a‖ ↔ a ∈ integerLattice α := by
  have hsn_nonneg : 0 ≤ Matrix.spectralNorm (intToRealMatrix α) := Matrix.spectralNorm_nonneg _
  have hnorm_le := norm_intVecToEuclidean_le_of_box ha_box
  have hprod_le : ε * Matrix.spectralNorm (intToRealMatrix α) * ‖intVecToEuclidean a‖ ≤
      ε * (Matrix.spectralNorm (intToRealMatrix α) * Real.sqrt k * (mMax : ℝ)) := by
    have hmul : Matrix.spectralNorm (intToRealMatrix α) * ‖intVecToEuclidean a‖ ≤
        Matrix.spectralNorm (intToRealMatrix α) * (Real.sqrt k * (mMax : ℝ)) :=
      mul_le_mul_of_nonneg_left hnorm_le hsn_nonneg
    have := mul_le_mul_of_nonneg_left hmul hε.le
    linarith
  exact mem_integerLattice_iff_proj_residual_lt_of_norm α hα ha_ne hε
    (lt_of_le_of_lt hprod_le hε_bound)

end IntegerLatticeAndProjectorGap

section CanonicalPrimitiveReduction

variable {k n : ℕ}

/-- The nonnegative greatest common divisor of all entries of an integer vector `a`. -/
def vectorGcd (a : Fin k → ℤ) : ℕ :=
  Finset.univ.gcd (fun j ↦ (a j).natAbs)

theorem vectorGcd_def (a : Fin k → ℤ) :
    vectorGcd a = Finset.univ.gcd (fun j ↦ (a j).natAbs) := by rfl

@[simp]
theorem vectorGcd_zero : vectorGcd (0 : Fin k → ℤ) = 0 := by
  rw [vectorGcd_def]
  exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl

/-- The entry-wise `gcd` vanishes iff the vector is identically zero. -/
theorem vectorGcd_eq_zero_iff (a : Fin k → ℤ) : vectorGcd a = 0 ↔ a = 0 := by
  rw [vectorGcd_def, Finset.gcd_eq_zero_iff]
  constructor
  · intro h
    ext j
    exact Int.natAbs_eq_zero.mp (h j (Finset.mem_univ j))
  · rintro rfl j _
    rfl

/-- Every nonzero integer vector has strictly positive `vectorGcd`. -/
theorem vectorGcd_pos_of_ne_zero {a : Fin k → ℤ} (ha : a ≠ 0) : 0 < vectorGcd a :=
  Nat.pos_of_ne_zero ((vectorGcd_eq_zero_iff a).not.mpr ha)

/-- `vectorGcd a` divides every coordinate of `a`. -/
theorem vectorGcd_dvd (a : Fin k → ℤ) (j : Fin k) : (vectorGcd a : ℤ) ∣ a j := by
  have hd : vectorGcd a ∣ (a j).natAbs := by
    rw [vectorGcd_def]
    exact Finset.gcd_dvd (Finset.mem_univ j)
  exact Int.ofNat_dvd_left.mpr hd

/-- Scaling an integer vector by `c : ℤ` multiplies its `vectorGcd` by `c.natAbs`. -/
theorem vectorGcd_smul (c : ℤ) (a : Fin k → ℤ) :
    vectorGcd (c • a) = c.natAbs * vectorGcd a := by
  rw [vectorGcd_def, vectorGcd_def]
  have hfun : (fun j : Fin k ↦ ((c • a) j).natAbs) = fun j ↦ c.natAbs * (a j).natAbs := by
    ext j
    exact Int.natAbs_mul c (a j)
  rw [hfun, Finset.gcd_mul_left]
  simp

/-- Predicate asserting that an integer vector is nonzero with entry-wise `gcd` equal to `1`. -/
def IsPrimitive (a : Fin k → ℤ) : Prop :=
  a ≠ 0 ∧ vectorGcd a = 1

theorem isPrimitive_def (a : Fin k → ℤ) :
    IsPrimitive a ↔ a ≠ 0 ∧ vectorGcd a = 1 := by rfl

@[simp]
theorem isPrimitive_iff (a : Fin k → ℤ) :
    IsPrimitive a ↔ a ≠ 0 ∧ vectorGcd a = 1 := by rfl

instance instDecidableIsPrimitive (a : Fin k → ℤ) : Decidable (IsPrimitive a) :=
  decidable_of_iff (a ≠ 0 ∧ vectorGcd a = 1) (isPrimitive_iff a).symm

/-- Predicate asserting that the first nonzero entry of `a` (in index order) is strictly
positive. -/
def FirstNonzeroPos (a : Fin k → ℤ) : Prop :=
  ∃ j : Fin k, 0 < a j ∧ ∀ i : Fin k, i < j → a i = 0

theorem firstNonzeroPos_def (a : Fin k → ℤ) :
    FirstNonzeroPos a ↔ ∃ j : Fin k, 0 < a j ∧ ∀ i : Fin k, i < j → a i = 0 := by rfl

@[simp]
theorem firstNonzeroPos_iff (a : Fin k → ℤ) :
    FirstNonzeroPos a ↔ ∃ j : Fin k, 0 < a j ∧ ∀ i : Fin k, i < j → a i = 0 := by rfl

instance instDecidableFirstNonzeroPos (a : Fin k → ℤ) : Decidable (FirstNonzeroPos a) :=
  decidable_of_iff (∃ j : Fin k, 0 < a j ∧ ∀ i : Fin k, i < j → a i = 0)
    (firstNonzeroPos_iff a).symm

/-- Predicate asserting that `a` is both primitive and has strictly positive first nonzero
entry. -/
def IsCanonicalPrimitive (a : Fin k → ℤ) : Prop :=
  IsPrimitive a ∧ FirstNonzeroPos a

theorem isCanonicalPrimitive_def (a : Fin k → ℤ) :
    IsCanonicalPrimitive a ↔ IsPrimitive a ∧ FirstNonzeroPos a := by rfl

@[simp]
theorem isCanonicalPrimitive_iff (a : Fin k → ℤ) :
    IsCanonicalPrimitive a ↔ IsPrimitive a ∧ FirstNonzeroPos a := by rfl

instance instDecidableIsCanonicalPrimitive (a : Fin k → ℤ) :
    Decidable (IsCanonicalPrimitive a) :=
  decidable_of_iff (IsPrimitive a ∧ FirstNonzeroPos a) (isCanonicalPrimitive_iff a).symm

/-- Sign of the first nonzero entry of `a`: `1` if the first nonzero entry is positive (or if
`a = 0`), and `-1` if the first nonzero entry is negative. -/
def firstNonzeroSign (a : Fin k → ℤ) : ℤ :=
  if h : (Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0)).Nonempty then
    if 0 < a ((Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0)).min' h) then 1 else -1
  else 1

theorem firstNonzeroSign_def (a : Fin k → ℤ) :
    firstNonzeroSign a =
      if h : (Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0)).Nonempty then
        if 0 < a ((Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0)).min' h) then 1 else -1
      else 1 := by rfl

/-- `firstNonzeroSign a` is always either `1` or `-1`. -/
theorem firstNonzeroSign_eq_one_or_neg_one (a : Fin k → ℤ) :
    firstNonzeroSign a = 1 ∨ firstNonzeroSign a = -1 := by
  rw [firstNonzeroSign_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp]
theorem firstNonzeroSign_mul_self (a : Fin k → ℤ) :
    firstNonzeroSign a * firstNonzeroSign a = 1 := by
  rcases firstNonzeroSign_eq_one_or_neg_one a with h | h <;> simp [h]

@[simp]
theorem firstNonzeroSign_natAbs (a : Fin k → ℤ) : (firstNonzeroSign a).natAbs = 1 := by
  rcases firstNonzeroSign_eq_one_or_neg_one a with h | h <;> simp [h]

@[simp]
theorem firstNonzeroSign_ne_zero (a : Fin k → ℤ) : firstNonzeroSign a ≠ 0 := by
  rcases firstNonzeroSign_eq_one_or_neg_one a with h | h <;> simp [h]

/-- If the first nonzero entry of `a` is positive, then `firstNonzeroSign a = 1`. -/
theorem firstNonzeroSign_of_firstNonzeroPos {a : Fin k → ℤ} (hpos : FirstNonzeroPos a) :
    firstNonzeroSign a = 1 := by
  rcases (firstNonzeroPos_iff a).mp hpos with ⟨j, hj_pos, hj_lt⟩
  have hmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos.ne'⟩
  have hne : (Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)).Nonempty := ⟨j, hmem⟩
  have hmin : (Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)).min' hne = j := by
    apply le_antisymm
    · exact Finset.min'_le _ _ hmem
    · have hmin_mem := Finset.min'_mem _ hne
      have hmin_ne : a ((Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)).min' hne) ≠ 0 :=
        (Finset.mem_filter.mp hmin_mem).2
      by_contra hlt
      exact hmin_ne (hj_lt _ (lt_of_not_ge hlt))
  rw [firstNonzeroSign_def]
  simp only [hne, ↓reduceDIte, hmin, hj_pos, ↓reduceIte]

/-- Canonical primitive reduction: divide every entry of `a` by `vectorGcd a` and multiply by
`firstNonzeroSign a`. -/
def canonicalReduce (a : Fin k → ℤ) : Fin k → ℤ :=
  fun j ↦ firstNonzeroSign a * (a j / (vectorGcd a : ℤ))

theorem canonicalReduce_def (a : Fin k → ℤ) :
    canonicalReduce a = fun j ↦ firstNonzeroSign a * (a j / (vectorGcd a : ℤ)) := by rfl

@[simp]
theorem canonicalReduce_apply (a : Fin k → ℤ) (j : Fin k) :
    canonicalReduce a j = firstNonzeroSign a * (a j / (vectorGcd a : ℤ)) := by rfl

@[simp]
theorem canonicalReduce_zero : canonicalReduce (0 : Fin k → ℤ) = 0 := by
  ext j
  simp

/-- Recover `a` as an integer multiple of its canonical primitive reduction
`canonicalReduce a`. -/
theorem canonicalReduce_eq_smul (a : Fin k → ℤ) :
    a = (firstNonzeroSign a * (vectorGcd a : ℤ)) • canonicalReduce a := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, canonicalReduce_apply]
  have hmul : (vectorGcd a : ℤ) * (a j / (vectorGcd a : ℤ)) = a j :=
    Int.mul_ediv_cancel' (vectorGcd_dvd a j)
  calc a j
    _ = (firstNonzeroSign a * firstNonzeroSign a) *
          ((vectorGcd a : ℤ) * (a j / (vectorGcd a : ℤ))) := by
        rw [firstNonzeroSign_mul_self, one_mul, hmul]
    _ = firstNonzeroSign a * (vectorGcd a : ℤ) *
          (firstNonzeroSign a * (a j / (vectorGcd a : ℤ))) := by ring

/-- The canonical reduction of any nonzero integer vector is canonical primitive. -/
theorem isCanonicalPrimitive_canonicalReduce {a : Fin k → ℤ} (ha : a ≠ 0) :
    IsCanonicalPrimitive (canonicalReduce a) := by
  have hg_pos : 0 < vectorGcd a := vectorGcd_pos_of_ne_zero ha
  have hsmul := canonicalReduce_eq_smul a
  have hb_ne : canonicalReduce a ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hsmul
    exact ha hsmul
  have hgcd_one : vectorGcd (canonicalReduce a) = 1 := by
    have hgcd := congrArg vectorGcd hsmul
    rw [vectorGcd_smul, Int.natAbs_mul, firstNonzeroSign_natAbs, one_mul, Int.natAbs_natCast]
      at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [mul_one] using hgcd.symm)
  have hne_supp : (Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply ha
    ext j
    by_contra hj
    have hmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty j hmem
  let j₀ := (Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0)).min' hne_supp
  have hj₀_ne : a j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne_supp)).2
  have hsign_pos : 0 < firstNonzeroSign a * a j₀ := by
    rw [firstNonzeroSign_def]
    simp only [hne_supp, ↓reduceDIte]
    change 0 < (if 0 < a j₀ then (1 : ℤ) else -1) * a j₀
    split_ifs with hpos
    · simpa using hpos
    · have hneg : a j₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hj₀_ne
      omega
  have hb_pos : 0 < canonicalReduce a j₀ := by
    have heq : firstNonzeroSign a * a j₀ = (vectorGcd a : ℤ) * canonicalReduce a j₀ := by
      have hj := congrArg (fun v : Fin k → ℤ ↦ firstNonzeroSign a * v j₀) hsmul
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      calc firstNonzeroSign a * a j₀
        _ = (firstNonzeroSign a * firstNonzeroSign a) * (vectorGcd a : ℤ) *
              canonicalReduce a j₀ := by linarith
        _ = (vectorGcd a : ℤ) * canonicalReduce a j₀ := by
            rw [firstNonzeroSign_mul_self, one_mul]
    rw [heq] at hsign_pos
    exact pos_of_mul_pos_right hsign_pos (Int.natCast_nonneg _)
  have hb_lt : ∀ i : Fin k, i < j₀ → canonicalReduce a i = 0 := by
    intro i hi
    have hai : a i = 0 := by
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k ↦ a j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_le_of_gt hi (Finset.min'_le _ _ hmem)
    simp [hai]
  exact ⟨⟨hb_ne, hgcd_one⟩, ⟨j₀, hb_pos, hb_lt⟩⟩

/-- Canonical primitive reduction preserves membership in `integerLattice α`. -/
theorem canonicalReduce_mem_integerLattice {α : Matrix (Fin k) (Fin n) ℤ} {a : Fin k → ℤ}
    (ha : a ∈ integerLattice α) :
    canonicalReduce a ∈ integerLattice α := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · rw [mem_integerLattice_iff] at ha ⊢
    have hsmul := canonicalReduce_eq_smul a
    have hc_ne : firstNonzeroSign a * (vectorGcd a : ℤ) ≠ 0 :=
      mul_ne_zero (firstNonzeroSign_ne_zero a)
        (Int.natCast_ne_zero.mpr (vectorGcd_pos_of_ne_zero ha0).ne')
    have hmul : (firstNonzeroSign a * (vectorGcd a : ℤ)) • (αᵀ *ᵥ canonicalReduce a) = 0 := by
      rw [← Matrix.mulVec_smul, ← hsmul, ha]
    ext i
    have hi := congrArg (fun v : Fin n → ℤ ↦ v i) hmul
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc_ne

/-- Canonical primitive reduction does not increase the magnitude of any coordinate. -/
theorem abs_canonicalReduce_le (a : Fin k → ℤ) (j : Fin k) :
    |canonicalReduce a j| ≤ |a j| := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hsmul := congrArg (fun v : Fin k → ℤ ↦ |v j|) (canonicalReduce_eq_smul a)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul] at hsmul
    have hsign_abs : |firstNonzeroSign a| = 1 := by
      rcases firstNonzeroSign_eq_one_or_neg_one a with h | h <;> simp [h]
    have hg_one : (1 : ℤ) ≤ (vectorGcd a : ℤ) := by
      exact_mod_cast vectorGcd_pos_of_ne_zero ha0
    have hg_abs : |(vectorGcd a : ℤ)| = (vectorGcd a : ℤ) :=
      abs_of_nonneg (Int.natCast_nonneg _)
    rw [hsign_abs, one_mul, hg_abs] at hsmul
    rw [hsmul]
    nlinarith [abs_nonneg (canonicalReduce a j)]

/-- Two canonical primitive integer vectors that are linearly dependent over `ℤ` are equal. -/
theorem eq_of_isCanonicalPrimitive_of_int_dependent {a b : Fin k → ℤ}
    (ha : IsCanonicalPrimitive a) (hb : IsCanonicalPrimitive b)
    {c₁ c₂ : ℤ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hdep : c₁ • a = c₂ • b) :
    a = b := by
  have hgcd := congrArg vectorGcd hdep
  rw [vectorGcd_smul, vectorGcd_smul, ha.1.2, hb.1.2, mul_one, mul_one] at hgcd
  have hzero_iff : ∀ j : Fin k, a j = 0 ↔ b j = 0 := by
    intro j
    have hj := congrArg (fun v : Fin k → ℤ ↦ v j) hdep
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    constructor
    · intro haj
      rw [haj, mul_zero] at hj
      exact (mul_eq_zero.mp hj.symm).resolve_left hc₂
    · intro hbj
      rw [hbj, mul_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left hc₁
  rcases ha.2 with ⟨ja, hja_pos, hja_lt⟩
  rcases hb.2 with ⟨jb, hjb_pos, hjb_lt⟩
  have hjab : ja = jb := by
    rcases lt_trichotomy ja jb with hlt | heq | hgt
    · exact absurd ((hzero_iff ja).mpr (hjb_lt ja hlt)) hja_pos.ne'
    · exact heq
    · exact absurd ((hzero_iff jb).mp (hja_lt jb hgt)) hjb_pos.ne'
  subst hjab
  have hc_eq : c₁ = c₂ := by
    rcases Int.natAbs_eq_natAbs_iff.mp hgcd with h | h
    · exact h
    · exfalso
      have hj := congrArg (fun v : Fin k → ℤ ↦ v ja) hdep
      simp only [Pi.smul_apply, smul_eq_mul, h] at hj
      have hsum : c₂ * (a ja + b ja) = 0 := by linarith
      have hzero : a ja + b ja = 0 := (mul_eq_zero.mp hsum).resolve_left hc₂
      linarith
  subst hc_eq
  ext j
  have hj := congrArg (fun v : Fin k → ℤ ↦ v j) hdep
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  exact mul_left_cancel₀ hc₁ hj

/-- Two canonical primitive integer vectors whose real embeddings are linearly dependent over `ℝ`
are equal. -/
theorem eq_of_isCanonicalPrimitive_of_real_dependent {a b : Fin k → ℤ}
    (ha : IsCanonicalPrimitive a) (hb : IsCanonicalPrimitive b)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0)
    (hdep : r₁ • intVecToEuclidean a = r₂ • intVecToEuclidean b) :
    a = b := by
  rcases ha.2 with ⟨j₀, hj₀_pos, _⟩
  have ha0 : a j₀ ≠ 0 := hj₀_pos.ne'
  have hj₀ := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x j₀) hdep
  simp only [PiLp.smul_apply, smul_eq_mul, intVecToEuclidean_apply] at hj₀
  have hb0 : b j₀ ≠ 0 := by
    intro hb0
    rw [hb0, Int.cast_zero, mul_zero] at hj₀
    exact mul_ne_zero hr₁ (Int.cast_ne_zero.mpr ha0) hj₀
  have hint_dep : (b j₀) • a = (a j₀) • b := by
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) hdep
    simp only [PiLp.smul_apply, smul_eq_mul, intVecToEuclidean_apply] at hj
    have hreal : r₁ * ((b j₀ : ℝ) * (a j : ℝ)) = r₁ * ((a j₀ : ℝ) * (b j : ℝ)) := by
      calc r₁ * ((b j₀ : ℝ) * (a j : ℝ))
        _ = (b j₀ : ℝ) * (r₁ * (a j : ℝ)) := by ring
        _ = (b j₀ : ℝ) * (r₂ * (b j : ℝ)) := by rw [hj]
        _ = (r₂ * (b j₀ : ℝ)) * (b j : ℝ) := by ring
        _ = (r₁ * (a j₀ : ℝ)) * (b j : ℝ) := by rw [← hj₀]
        _ = r₁ * ((a j₀ : ℝ) * (b j : ℝ)) := by ring
    have hcancel := mul_left_cancel₀ hr₁ hreal
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hcancel
  exact eq_of_isCanonicalPrimitive_of_int_dependent ha hb hb0 ha0 hint_dep

/-- Canonical primitive reduction fixes every vector that is already canonical primitive. -/
theorem canonicalReduce_of_isCanonicalPrimitive {a : Fin k → ℤ} (ha : IsCanonicalPrimitive a) :
    canonicalReduce a = a := by
  ext j
  rw [canonicalReduce_apply, firstNonzeroSign_of_firstNonzeroPos ha.2, ha.1.2]
  simp

/-- The $\ell_0$ sparsity count of an integer vector: number of nonzero entries. -/
def l0Norm (a : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter (fun j ↦ a j ≠ 0)).card

theorem l0Norm_def (a : Fin k → ℤ) :
    l0Norm a = (Finset.univ.filter (fun j ↦ a j ≠ 0)).card := by rfl

/-- The squared Euclidean norm $\sum_j a_j^2$ of an integer vector as a natural number. -/
def l2NormSq (a : Fin k → ℤ) : ℕ :=
  ∑ j : Fin k, (a j).natAbs ^ 2

theorem l2NormSq_def (a : Fin k → ℤ) :
    l2NormSq a = ∑ j : Fin k, (a j).natAbs ^ 2 := by rfl

/-- The Euclidean norm of `intVecToEuclidean a` equals $\sqrt{\mathrm{l2NormSq}(a)}$. -/
theorem norm_intVecToEuclidean_eq_sqrt_l2NormSq (a : Fin k → ℤ) :
    ‖intVecToEuclidean a‖ = Real.sqrt (l2NormSq a : ℝ) := by
  rw [EuclideanSpace.norm_eq, l2NormSq_def, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intVecToEuclidean_apply, Real.norm_eq_abs, sq_abs, Nat.cast_pow,
    ← Int.cast_natCast (a j).natAbs, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]

end CanonicalPrimitiveReduction

section RepeatingVariableFilterAndBuckinghamBasis

variable {k n : ℕ}

/-- Repeating-variable filter condition (a): `a` involves at least one repeating variable
in `R`. -/
def passesRepeatingCondA (R : Finset (Fin k)) (a : Fin k → ℤ) : Prop :=
  ∃ j ∈ R, a j ≠ 0

theorem passesRepeatingCondA_def (R : Finset (Fin k)) (a : Fin k → ℤ) :
    passesRepeatingCondA R a ↔ ∃ j ∈ R, a j ≠ 0 := by rfl

@[simp]
theorem passesRepeatingCondA_iff (R : Finset (Fin k)) (a : Fin k → ℤ) :
    passesRepeatingCondA R a ↔ ∃ j ∈ R, a j ≠ 0 := by rfl

instance instDecidablePassesRepeatingCondA (R : Finset (Fin k)) (a : Fin k → ℤ) :
    Decidable (passesRepeatingCondA R a) :=
  decidable_of_iff (∃ j ∈ R, a j ≠ 0) (passesRepeatingCondA_iff R a).symm

/-- Repeating-variable filter condition (b): `a` involves exactly one non-repeating variable
outside `R`. -/
def passesRepeatingCondB (R : Finset (Fin k)) (a : Fin k → ℤ) : Prop :=
  (Finset.univ.filter (fun j ↦ j ∉ R ∧ a j ≠ 0)).card = 1

theorem passesRepeatingCondB_def (R : Finset (Fin k)) (a : Fin k → ℤ) :
    passesRepeatingCondB R a ↔
      (Finset.univ.filter (fun j ↦ j ∉ R ∧ a j ≠ 0)).card = 1 := by rfl

@[simp]
theorem passesRepeatingCondB_iff (R : Finset (Fin k)) (a : Fin k → ℤ) :
    passesRepeatingCondB R a ↔
      (Finset.univ.filter (fun j ↦ j ∉ R ∧ a j ≠ 0)).card = 1 := by rfl

instance instDecidablePassesRepeatingCondB (R : Finset (Fin k)) (a : Fin k → ℤ) :
    Decidable (passesRepeatingCondB R a) :=
  decidable_of_iff ((Finset.univ.filter (fun j ↦ j ∉ R ∧ a j ≠ 0)).card = 1)
    (passesRepeatingCondB_iff R a).symm

/-- Combined repeating-variable filter for named $\Pi$-group identification. -/
def passesRepeatingFilter (R : Finset (Fin k)) (a : Fin k → ℤ) : Prop :=
  passesRepeatingCondA R a ∧ passesRepeatingCondB R a

theorem passesRepeatingFilter_def (R : Finset (Fin k)) (a : Fin k → ℤ) :
    passesRepeatingFilter R a ↔ passesRepeatingCondA R a ∧ passesRepeatingCondB R a := by rfl

@[simp]
theorem passesRepeatingFilter_iff (R : Finset (Fin k)) (a : Fin k → ℤ) :
    passesRepeatingFilter R a ↔ passesRepeatingCondA R a ∧ passesRepeatingCondB R a := by rfl

instance instDecidablePassesRepeatingFilter (R : Finset (Fin k)) (a : Fin k → ℤ) :
    Decidable (passesRepeatingFilter R a) :=
  decidable_of_iff (passesRepeatingCondA R a ∧ passesRepeatingCondB R a)
    (passesRepeatingFilter_iff R a).symm

/-- Unreduced Cramer/adjugate Buckingham integer vector associated with a repeating-variable
embedding `rIdx : Fin n ↪ Fin k` and a non-repeating index `i`. -/
def buckinghamRaw (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k) (i : Fin k) :
    Fin k → ℤ :=
  fun j ↦
    if j = i then
      (α.submatrix rIdx id).det
    else
      ∑ t : Fin n, if rIdx t = j then -(((α.submatrix rIdx id)ᵀ.adjugate *ᵥ α i) t) else 0

theorem buckinghamRaw_def (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k) (i : Fin k) :
    buckinghamRaw α rIdx i = fun j ↦
      if j = i then
        (α.submatrix rIdx id).det
      else
        ∑ t : Fin n, if rIdx t = j then -(((α.submatrix rIdx id)ᵀ.adjugate *ᵥ α i) t) else 0 :=
  by rfl

@[simp]
theorem buckinghamRaw_apply (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    (i j : Fin k) :
    buckinghamRaw α rIdx i j =
      if j = i then
        (α.submatrix rIdx id).det
      else
        ∑ t : Fin n, if rIdx t = j then -(((α.submatrix rIdx id)ᵀ.adjugate *ᵥ α i) t) else 0 :=
  by rfl

/-- At the non-repeating index `i` itself, `buckinghamRaw` equals the repeating-submatrix
determinant. -/
theorem buckinghamRaw_apply_self (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    (i : Fin k) :
    buckinghamRaw α rIdx i i = (α.submatrix rIdx id).det := by
  simp

/-- At each repeating index `rIdx t` (when `i ∉ Finset.univ.map rIdx`), `buckinghamRaw` equals
`-((α_Rᵀ).adjugate *ᵥ α i) t`. -/
theorem buckinghamRaw_apply_rIdx (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) (t : Fin n) :
    buckinghamRaw α rIdx i (rIdx t) = -(((α.submatrix rIdx id)ᵀ.adjugate *ᵥ α i) t) := by
  have hne : rIdx t ≠ i := fun h ↦ hi (h ▸ Finset.mem_map_of_mem rIdx (Finset.mem_univ t))
  simp only [buckinghamRaw_apply, hne, ↓reduceIte, rIdx.injective.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ]

/-- At any non-repeating index `j ≠ i`, `buckinghamRaw` vanishes. -/
theorem buckinghamRaw_apply_of_not_mem_of_ne (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) {i j : Fin k} (hj : j ∉ Finset.univ.map rIdx) (hji : j ≠ i) :
    buckinghamRaw α rIdx i j = 0 := by
  simp only [buckinghamRaw_apply, hji, ↓reduceIte]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hne : rIdx t ≠ j := fun h ↦ hj (h ▸ Finset.mem_map_of_mem rIdx (Finset.mem_univ t))
  simp [hne]

/-- Canonical primitive Buckingham vector associated with repeating variables `rIdx` and
non-repeating index `i`. -/
def buckinghamVector (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k) (i : Fin k) :
    Fin k → ℤ :=
  canonicalReduce (buckinghamRaw α rIdx i)

theorem buckinghamVector_def (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k) (i : Fin k) :
    buckinghamVector α rIdx i = canonicalReduce (buckinghamRaw α rIdx i) := by rfl

@[simp]
theorem buckinghamVector_apply (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    (i j : Fin k) :
    buckinghamVector α rIdx i j = canonicalReduce (buckinghamRaw α rIdx i) j := by rfl

/-- The unreduced Buckingham vector belongs to `integerLattice α` for every non-repeating
index `i`. -/
theorem buckinghamRaw_mem_integerLattice (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) :
    buckinghamRaw α rIdx i ∈ integerLattice α := by
  rw [mem_integerLattice_iff]
  ext s
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  rw [← Finset.sum_add_sum_compl (Finset.univ.map rIdx)]
  have hsum_R : ∑ j ∈ Finset.univ.map rIdx, α j s * buckinghamRaw α rIdx i j =
      -((α.submatrix rIdx id).det * α i s) := by
    rw [Finset.sum_map]
    have hrewrite :
        ∑ t : Fin n, α (rIdx t) s * buckinghamRaw α rIdx i (rIdx t) =
          -(((α.submatrix rIdx id)ᵀ * (α.submatrix rIdx id)ᵀ.adjugate) *ᵥ α i) s := by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [buckinghamRaw_apply_rIdx α rIdx hi t, mul_neg]
      rfl
    rw [hrewrite, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum_compl : ∑ j ∈ (Finset.univ.map rIdx)ᶜ, α j s * buckinghamRaw α rIdx i j =
      α i s * (α.submatrix rIdx id).det := by
    rw [Finset.sum_eq_single i]
    · rw [buckinghamRaw_apply_self]
    · intro j hj hji
      rw [buckinghamRaw_apply_of_not_mem_of_ne α rIdx (Finset.mem_compl.mp hj) hji, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_compl.mpr hi) hnot
  rw [hsum_R, hsum_compl]
  ring

/-- The canonical Buckingham vector belongs to `integerLattice α` for every non-repeating
index `i`. -/
theorem buckinghamVector_mem_integerLattice (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) :
    buckinghamVector α rIdx i ∈ integerLattice α := by
  rw [buckinghamVector_def]
  exact canonicalReduce_mem_integerLattice (buckinghamRaw_mem_integerLattice α rIdx hi)

/-- When the repeating-variable submatrix has nonzero determinant, each Buckingham vector is
canonical primitive. -/
theorem buckinghamVector_isCanonicalPrimitive (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) (hdet : (α.submatrix rIdx id).det ≠ 0) (i : Fin k) :
    IsCanonicalPrimitive (buckinghamVector α rIdx i) := by
  rw [buckinghamVector_def]
  apply isCanonicalPrimitive_canonicalReduce
  intro h0
  have hself := congrArg (fun v : Fin k → ℤ ↦ v i) h0
  rw [buckinghamRaw_apply_self, Pi.zero_apply] at hself
  exact hdet hself

/-- Each Buckingham vector has a nonzero entry at its own non-repeating index `i`. -/
theorem buckinghamVector_apply_self_ne_zero (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) (hdet : (α.submatrix rIdx id).det ≠ 0) (i : Fin k) :
    buckinghamVector α rIdx i i ≠ 0 := by
  intro h0
  have hsmul := congrArg (fun v : Fin k → ℤ ↦ v i)
    (canonicalReduce_eq_smul (buckinghamRaw α rIdx i))
  simp only [Pi.smul_apply, smul_eq_mul, buckinghamRaw_apply_self, ← buckinghamVector_apply,
    h0, mul_zero] at hsmul
  exact hdet hsmul

/-- Each Buckingham vector vanishes at every other non-repeating index `j ≠ i`. -/
theorem buckinghamVector_apply_of_not_mem_of_ne (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) {i j : Fin k} (hj : j ∉ Finset.univ.map rIdx) (hji : j ≠ i) :
    buckinghamVector α rIdx i j = 0 := by
  rw [buckinghamVector_apply, canonicalReduce_apply,
    buckinghamRaw_apply_of_not_mem_of_ne α rIdx hj hji, Int.zero_ediv, mul_zero]

/-- Each Buckingham vector satisfies repeating-variable filter condition (b), with unique
non-repeating variable `i`. -/
theorem buckinghamVector_passesCondB (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    (hdet : (α.submatrix rIdx id).det ≠ 0) {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) :
    passesRepeatingCondB (Finset.univ.map rIdx) (buckinghamVector α rIdx i) := by
  rw [passesRepeatingCondB_iff]
  have hfilt : Finset.univ.filter
      (fun j ↦ j ∉ Finset.univ.map rIdx ∧ buckinghamVector α rIdx i j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hne⟩
      by_contra hji
      exact hne (buckinghamVector_apply_of_not_mem_of_ne α rIdx hj hji)
    · rintro rfl
      exact ⟨hi, buckinghamVector_apply_self_ne_zero α rIdx hdet j⟩
  rw [hfilt, Finset.card_singleton]

private theorem eq_zero_of_mem_integerLattice_of_nonRepeating_zero
    {α : Matrix (Fin k) (Fin n) ℤ} {rIdx : Fin n ↪ Fin k}
    (hdet : (α.submatrix rIdx id).det ≠ 0) {a : Fin k → ℤ} (ha : a ∈ integerLattice α)
    (hnonrep : ∀ j, j ∉ Finset.univ.map rIdx → a j = 0) :
    a = 0 := by
  have hmul_R : (α.submatrix rIdx id)ᵀ *ᵥ (fun t ↦ a (rIdx t)) = 0 := by
    ext s
    have hs := congrArg (fun v : Fin n → ℤ ↦ v s) ((mem_integerLattice_iff α a).mp ha)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hs ⊢
    rw [← Finset.sum_add_sum_compl (Finset.univ.map rIdx)] at hs
    have hcompl : ∑ j ∈ (Finset.univ.map rIdx)ᶜ, α j s * a j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hnonrep j (Finset.mem_compl.mp hj), mul_zero]
    rw [hcompl, add_zero, Finset.sum_map] at hs
    simpa [Matrix.submatrix_apply] using hs
  have hdet_mul : (α.submatrix rIdx id).det • (fun t ↦ a (rIdx t)) = 0 := by
    have h := congrArg (fun v ↦ (α.submatrix rIdx id)ᵀ.adjugate *ᵥ v) hmul_R
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  ext j
  by_cases hj : j ∈ Finset.univ.map rIdx
  · rcases Finset.mem_map.mp hj with ⟨t, _, rfl⟩
    have ht := congrArg (fun v : Fin n → ℤ ↦ v t) hdet_mul
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_left hdet
  · exact hnonrep j hj

private theorem det_smul_eq_coord_smul_buckinghamRaw
    {α : Matrix (Fin k) (Fin n) ℤ} {rIdx : Fin n ↪ Fin k}
    {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) {a : Fin k → ℤ} (ha : a ∈ integerLattice α)
    (hsupp : ∀ j, j ∉ Finset.univ.map rIdx → a j ≠ 0 → j = i) :
    (α.submatrix rIdx id).det • a = (a i) • buckinghamRaw α rIdx i := by
  have hmul_R : (α.submatrix rIdx id)ᵀ *ᵥ (fun t ↦ a (rIdx t)) = -(a i • α i) := by
    ext s
    have hs := congrArg (fun v : Fin n → ℤ ↦ v s) ((mem_integerLattice_iff α a).mp ha)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [← Finset.sum_add_sum_compl (Finset.univ.map rIdx)] at hs
    have hcompl : ∑ j ∈ (Finset.univ.map rIdx)ᶜ, α j s * a j = α i s * a i := by
      rw [Finset.sum_eq_single i]
      · intro j hj hji
        have haj : a j = 0 := by
          by_contra hne
          exact hji (hsupp j (Finset.mem_compl.mp hj) hne)
        rw [haj, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_compl.mpr hi) hnot
    rw [hcompl, Finset.sum_map] at hs
    simp only [Matrix.submatrix_apply, id_eq]
    linarith
  have hadj := congrArg (fun v ↦ (α.submatrix rIdx id)ᵀ.adjugate *ᵥ v) hmul_R
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul] at hadj
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    rw [buckinghamRaw_apply_self, mul_comm]
  · by_cases hj : j ∈ Finset.univ.map rIdx
    · rcases Finset.mem_map.mp hj with ⟨t, _, rfl⟩
      have ht := congrArg (fun v : Fin n → ℤ ↦ v t) hadj
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at ht
      rw [buckinghamRaw_apply_rIdx α rIdx hi t, ht, mul_neg]
    · have haj : a j = 0 := by
        by_contra hne
        exact hji (hsupp j hj hne)
      rw [haj, mul_zero, buckinghamRaw_apply_of_not_mem_of_ne α rIdx hj hji, mul_zero]

/-- For each non-repeating index `i`, `buckinghamVector α rIdx i` is the unique canonical
primitive element of `integerLattice α` whose sole non-repeating variable is `i`. -/
theorem existsUnique_canonicalPrimitive_condB_at (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) (hdet : (α.submatrix rIdx id).det ≠ 0)
    {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) :
    ∃! a : Fin k → ℤ,
      a ∈ integerLattice α ∧ IsCanonicalPrimitive a ∧ a i ≠ 0 ∧
        ∀ j, j ∉ Finset.univ.map rIdx → a j ≠ 0 → j = i := by
  refine ⟨buckinghamVector α rIdx i,
    ⟨buckinghamVector_mem_integerLattice α rIdx hi,
      buckinghamVector_isCanonicalPrimitive α rIdx hdet i,
      buckinghamVector_apply_self_ne_zero α rIdx hdet i,
      fun j hj hne ↦ by
        by_contra hji
        exact hne (buckinghamVector_apply_of_not_mem_of_ne α rIdx hj hji)⟩,
    ?_⟩
  rintro a ⟨ha_lat, ha_prim, hai_ne, hsupp⟩
  have hraw := det_smul_eq_coord_smul_buckinghamRaw hi ha_lat hsupp
  have hsmul := canonicalReduce_eq_smul (buckinghamRaw α rIdx i)
  have hraw_ne : buckinghamRaw α rIdx i ≠ 0 := by
    intro h0
    have hself := congrArg (fun v : Fin k → ℤ ↦ v i) h0
    rw [buckinghamRaw_apply_self, Pi.zero_apply] at hself
    exact hdet hself
  let c : ℤ := firstNonzeroSign (buckinghamRaw α rIdx i) *
    (vectorGcd (buckinghamRaw α rIdx i) : ℤ)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (firstNonzeroSign_ne_zero _)
      (Int.natCast_ne_zero.mpr (vectorGcd_pos_of_ne_zero hraw_ne).ne')
  have hdep : (α.submatrix rIdx id).det • a = (a i * c) • buckinghamVector α rIdx i := by
    rw [hraw, buckinghamVector_def, mul_smul]
    exact congrArg (a i • ·) hsmul
  exact eq_of_isCanonicalPrimitive_of_int_dependent ha_prim
    (buckinghamVector_isCanonicalPrimitive α rIdx hdet i) hdet (mul_ne_zero hai_ne hc_ne) hdep

/-- A Buckingham vector involves at least one repeating variable iff the corresponding row `α i`
of the dimensional matrix is nonzero (i.e., the variable `i` is dimensional). -/
theorem buckinghamVector_passesCondA_iff (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    (hdet : (α.submatrix rIdx id).det ≠ 0) {i : Fin k} (hi : i ∉ Finset.univ.map rIdx) :
    passesRepeatingCondA (Finset.univ.map rIdx) (buckinghamVector α rIdx i) ↔ α i ≠ 0 := by
  have hraw_ne : buckinghamRaw α rIdx i ≠ 0 := by
    intro h0
    have hself := congrArg (fun v : Fin k → ℤ ↦ v i) h0
    rw [buckinghamRaw_apply_self, Pi.zero_apply] at hself
    exact hdet hself
  let c : ℤ := firstNonzeroSign (buckinghamRaw α rIdx i) *
    (vectorGcd (buckinghamRaw α rIdx i) : ℤ)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (firstNonzeroSign_ne_zero _)
      (Int.natCast_ne_zero.mpr (vectorGcd_pos_of_ne_zero hraw_ne).ne')
  have hcoord_iff : ∀ j : Fin k,
      buckinghamVector α rIdx i j ≠ 0 ↔ buckinghamRaw α rIdx i j ≠ 0 := by
    intro j
    have hj := congrArg (fun v : Fin k → ℤ ↦ v j)
      (canonicalReduce_eq_smul (buckinghamRaw α rIdx i))
    simp only [Pi.smul_apply, smul_eq_mul, ← buckinghamVector_apply] at hj
    constructor
    · intro hne
      rw [hj]
      exact mul_ne_zero hc_ne hne
    · intro hne h0
      rw [h0, mul_zero] at hj
      exact hne hj
  rw [passesRepeatingCondA_iff]
  constructor
  · rintro ⟨j, hj, hne⟩ hα0
    rcases Finset.mem_map.mp hj with ⟨t, _, rfl⟩
    have hraw_t := (hcoord_iff (rIdx t)).mp hne
    rw [buckinghamRaw_apply_rIdx α rIdx hi t, hα0, Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
      at hraw_t
    exact hraw_t rfl
  · intro hαi
    by_contra hall
    push Not at hall
    have hadj_zero : (α.submatrix rIdx id)ᵀ.adjugate *ᵥ α i = 0 := by
      ext t
      have ht := hall (rIdx t) (Finset.mem_map_of_mem rIdx (Finset.mem_univ t))
      have hraw_t : buckinghamRaw α rIdx i (rIdx t) = 0 :=
        not_not.mp ((hcoord_iff (rIdx t)).not.mp (not_not.mpr ht))
      rw [buckinghamRaw_apply_rIdx α rIdx hi t, neg_eq_zero] at hraw_t
      exact hraw_t
    have hmul := congrArg (fun v ↦ (α.submatrix rIdx id)ᵀ *ᵥ v) hadj_zero
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    apply hαi
    ext s
    have hs := congrArg (fun v : Fin n → ℤ ↦ v s) hmul
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    exact (mul_eq_zero.mp hs).resolve_left hdet

/-- Exact characterization of the repeating-variable filter: when every non-repeating variable is
dimensional (`α i ≠ 0`), a canonical primitive lattice vector passes the repeating-variable
filter iff it is one of the `k - n` Buckingham basis vectors. -/
theorem passesRepeatingFilter_iff_exists_buckinghamVector (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) (hdet : (α.submatrix rIdx id).det ≠ 0)
    (hnonZero : ∀ i, i ∉ Finset.univ.map rIdx → α i ≠ 0)
    {a : Fin k → ℤ} (ha_lat : a ∈ integerLattice α) (ha_prim : IsCanonicalPrimitive a) :
    passesRepeatingFilter (Finset.univ.map rIdx) a ↔
      ∃ i : Fin k, i ∉ Finset.univ.map rIdx ∧ a = buckinghamVector α rIdx i := by
  constructor
  · rintro ⟨_, hB⟩
    rw [passesRepeatingCondB_iff, Finset.card_eq_one] at hB
    rcases hB with ⟨i, hi_eq⟩
    have hi_mem : i ∈ Finset.univ.filter (fun j ↦ j ∉ Finset.univ.map rIdx ∧ a j ≠ 0) := by
      rw [hi_eq]
      exact Finset.mem_singleton_self i
    rcases (Finset.mem_filter.mp hi_mem).2 with ⟨hi_notR, hai_ne⟩
    have hsupp : ∀ j, j ∉ Finset.univ.map rIdx → a j ≠ 0 → j = i := by
      intro j hj hne
      have hj_mem : j ∈ Finset.univ.filter (fun l ↦ l ∉ Finset.univ.map rIdx ∧ a l ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hne⟩
      rw [hi_eq] at hj_mem
      exact Finset.mem_singleton.mp hj_mem
    obtain ⟨u, _, hu_uniq⟩ := existsUnique_canonicalPrimitive_condB_at α rIdx hdet hi_notR
    have ha_eq := hu_uniq a ⟨ha_lat, ha_prim, hai_ne, hsupp⟩
    have hb_eq := hu_uniq (buckinghamVector α rIdx i)
      ⟨buckinghamVector_mem_integerLattice α rIdx hi_notR,
        buckinghamVector_isCanonicalPrimitive α rIdx hdet i,
        buckinghamVector_apply_self_ne_zero α rIdx hdet i,
        fun j hj hne ↦ by
          by_contra hji
          exact hne (buckinghamVector_apply_of_not_mem_of_ne α rIdx hj hji)⟩
    exact ⟨i, hi_notR, ha_eq.trans hb_eq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(buckinghamVector_passesCondA_iff α rIdx hdet hi).mpr (hnonZero i hi),
      buckinghamVector_passesCondB α rIdx hdet hi⟩

private theorem euclidean_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The real embeddings of the Buckingham vectors for `i ∉ Finset.univ.map rIdx` are linearly
independent over `ℝ` and span `piSubspace (intToRealMatrix α)`. -/
theorem buckinghamVectors_span_piSubspace (α : Matrix (Fin k) (Fin n) ℤ) (rIdx : Fin n ↪ Fin k)
    (hdet : (α.submatrix rIdx id).det ≠ 0) :
    LinearIndependent ℝ
        (fun i : {i : Fin k // i ∉ Finset.univ.map rIdx} ↦
          intVecToEuclidean (buckinghamVector α rIdx i.1)) ∧
      Submodule.span ℝ
        (Set.range fun i : {i : Fin k // i ∉ Finset.univ.map rIdx} ↦
          intVecToEuclidean (buckinghamVector α rIdx i.1)) =
        piSubspace (intToRealMatrix α) := by
  let v : {i : Fin k // i ∉ Finset.univ.map rIdx} → EuclideanSpace ℝ (Fin k) :=
    fun i ↦ intVecToEuclidean (buckinghamVector α rIdx i.1)
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x i₀.1) hc
    rw [euclidean_sum_apply, PiLp.zero_apply] at hcoord
    simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single i₀] at hcoord
    · have hself : (buckinghamVector α rIdx i₀.1 i₀.1 : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (buckinghamVector_apply_self_ne_zero α rIdx hdet i₀.1)
      rw [intVecToEuclidean_apply] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right hself
    · intro i _ hi_ne
      have hne : i₀.1 ≠ i.1 := fun h ↦ hi_ne (Subtype.ext h.symm)
      rw [intVecToEuclidean_apply,
        buckinghamVector_apply_of_not_mem_of_ne α rIdx i₀.2 hne, Int.cast_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (mem_integerLattice_iff_mem_piSubspace α _).mp
        (buckinghamVector_mem_integerLattice α rIdx i.2)
    · intro x hx
      let c : {i : Fin k // i ∉ Finset.univ.map rIdx} → ℝ :=
        fun i ↦ x i.1 / (buckinghamVector α rIdx i.1 i.1 : ℝ)
      let y : EuclideanSpace ℝ (Fin k) := x - ∑ i, c i • v i
      have hspan_mem : ∑ i, c i • v i ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hy_pi : y ∈ piSubspace (intToRealMatrix α) := by
        refine Submodule.sub_mem _ hx (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
        exact (mem_integerLattice_iff_mem_piSubspace α _).mp
          (buckinghamVector_mem_integerLattice α rIdx i.2)
      have hy_nonrep : ∀ j, j ∉ Finset.univ.map rIdx → y j = 0 := by
        intro j hj
        let j₀ : {i : Fin k // i ∉ Finset.univ.map rIdx} := ⟨j, hj⟩
        have hsum_j : (∑ i, c i • v i) j = x j := by
          rw [euclidean_sum_apply]
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j₀]
          · have hself : (buckinghamVector α rIdx j j : ℝ) ≠ 0 :=
              Int.cast_ne_zero.mpr (buckinghamVector_apply_self_ne_zero α rIdx hdet j)
            dsimp only [c, v, j₀]
            rw [intVecToEuclidean_apply, div_mul_cancel₀ _ hself]
          · intro i _ hi_ne
            have hne : j ≠ i.1 := fun h ↦ hi_ne (Subtype.ext h.symm)
            dsimp only [v]
            rw [intVecToEuclidean_apply,
              buckinghamVector_apply_of_not_mem_of_ne α rIdx hj hne, Int.cast_zero, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ j₀) hnot
        simp [y, hsum_j]
      have hy_zero : y = 0 := by
        have hmul_R : ((intToRealMatrix α).submatrix rIdx id)ᵀ *ᵥ (fun t ↦ y (rIdx t)) = 0 := by
          ext s
          have hs := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z s)
            ((mem_piSubspace_iff (intToRealMatrix α) y).mp hy_pi)
          simp only [toEuclideanLin_apply_coord, Matrix.transpose_apply, PiLp.zero_apply,
            Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hs ⊢
          rw [← Finset.sum_add_sum_compl (Finset.univ.map rIdx)] at hs
          have hcompl : ∑ j ∈ (Finset.univ.map rIdx)ᶜ, intToRealMatrix α j s * y j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by rw [hy_nonrep j (Finset.mem_compl.mp hj), mul_zero]
          rw [hcompl, add_zero, Finset.sum_map] at hs
          exact hs
        have hdetR : ((intToRealMatrix α).submatrix rIdx id).det ≠ 0 := by
          have hsub : (intToRealMatrix α).submatrix rIdx id =
              (Int.castRingHom ℝ).mapMatrix (α.submatrix rIdx id) := by
            ext t s
            simp [intToRealMatrix_apply]
          rw [hsub, ← RingHom.map_det]
          exact Int.cast_ne_zero.mpr hdet
        have hdet_mul := congrArg
          (fun w ↦ ((intToRealMatrix α).submatrix rIdx id)ᵀ.adjugate *ᵥ w) hmul_R
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
          Matrix.one_mulVec, Matrix.mulVec_zero] at hdet_mul
        ext j
        by_cases hj : j ∈ Finset.univ.map rIdx
        · rcases Finset.mem_map.mp hj with ⟨t, _, rfl⟩
          have ht := congrArg (fun w : Fin n → ℝ ↦ w t) hdet_mul
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
          exact (mul_eq_zero.mp ht).resolve_left hdetR
        · exact hy_nonrep j hj
      have hx_eq : x = ∑ i, c i • v i := sub_eq_zero.mp hy_zero
      rw [hx_eq]
      exact hspan_mem

/-- Unimodular Buckingham $\mathbb{Z}$-basis theorem: when the repeating-variable submatrix has
unit determinant (`|det| = 1`), every vector in `integerLattice α` has a unique integer linear
combination in terms of the Buckingham vectors. -/
theorem buckinghamVectors_zBasis_of_isUnit_det (α : Matrix (Fin k) (Fin n) ℤ)
    (rIdx : Fin n ↪ Fin k) (hunit : IsUnit (α.submatrix rIdx id).det)
    {a : Fin k → ℤ} (ha : a ∈ integerLattice α) :
    ∃! c : {i : Fin k // i ∉ Finset.univ.map rIdx} → ℤ,
      a = ∑ i : {i : Fin k // i ∉ Finset.univ.map rIdx},
        c i • buckinghamVector α rIdx i.1 := by
  have hdet_ne : (α.submatrix rIdx id).det ≠ 0 := hunit.ne_zero
  have hdet_natAbs : (α.submatrix rIdx id).det.natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp hunit
  have hb_self_sq : ∀ i : {i : Fin k // i ∉ Finset.univ.map rIdx},
      buckinghamVector α rIdx i.1 i.1 * buckinghamVector α rIdx i.1 i.1 = 1 := by
    intro i
    have hgcd_dvd : vectorGcd (buckinghamRaw α rIdx i.1) ∣
        (buckinghamRaw α rIdx i.1 i.1).natAbs := by
      rw [vectorGcd_def]
      exact Finset.gcd_dvd (Finset.mem_univ i.1)
    rw [buckinghamRaw_apply_self, hdet_natAbs, Nat.dvd_one] at hgcd_dvd
    have hself : buckinghamVector α rIdx i.1 i.1 =
        firstNonzeroSign (buckinghamRaw α rIdx i.1) * (α.submatrix rIdx id).det := by
      rw [buckinghamVector_apply, canonicalReduce_apply, buckinghamRaw_apply_self, hgcd_dvd]
      simp
    rw [hself]
    have hdet_sq : (α.submatrix rIdx id).det * (α.submatrix rIdx id).det = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
    calc firstNonzeroSign (buckinghamRaw α rIdx i.1) * (α.submatrix rIdx id).det *
          (firstNonzeroSign (buckinghamRaw α rIdx i.1) * (α.submatrix rIdx id).det)
      _ = (firstNonzeroSign (buckinghamRaw α rIdx i.1) *
            firstNonzeroSign (buckinghamRaw α rIdx i.1)) *
          ((α.submatrix rIdx id).det * (α.submatrix rIdx id).det) := by ring
      _ = 1 := by rw [firstNonzeroSign_mul_self, hdet_sq, one_mul]
  let c : {i : Fin k // i ∉ Finset.univ.map rIdx} → ℤ :=
    fun i ↦ buckinghamVector α rIdx i.1 i.1 * a i.1
  refine ⟨c, ?_, ?_⟩
  · have hdiff_mem : a - ∑ i : {i : Fin k // i ∉ Finset.univ.map rIdx},
        c i • buckinghamVector α rIdx i.1 ∈ integerLattice α :=
      Submodule.sub_mem _ ha (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (buckinghamVector_mem_integerLattice α rIdx i.2))
    have hdiff_zero : a - ∑ i : {i : Fin k // i ∉ Finset.univ.map rIdx},
        c i • buckinghamVector α rIdx i.1 = 0 := by
      apply eq_zero_of_mem_integerLattice_of_nonRepeating_zero hdet_ne hdiff_mem
      intro j hj
      let j₀ : {i : Fin k // i ∉ Finset.univ.map rIdx} := ⟨j, hj⟩
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j₀]
      · dsimp only [c, j₀]
        calc a j - buckinghamVector α rIdx j j * a j * buckinghamVector α rIdx j j
          _ = a j - (buckinghamVector α rIdx j j * buckinghamVector α rIdx j j) * a j := by ring
          _ = a j - 1 * a j := by rw [hb_self_sq j₀]
          _ = 0 := by ring
      · intro i _ hi_ne
        have hne : j ≠ i.1 := fun h ↦ hi_ne (Subtype.ext h.symm)
        rw [buckinghamVector_apply_of_not_mem_of_ne α rIdx hj hne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    exact sub_eq_zero.mp hdiff_zero
  · intro c' hc'
    ext i₀
    have hcoord := congrArg (fun v : Fin k → ℤ ↦ v i₀.1) hc'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single i₀] at hcoord
    · dsimp only [c]
      calc c' i₀
        _ = (buckinghamVector α rIdx i₀.1 i₀.1 * buckinghamVector α rIdx i₀.1 i₀.1) * c' i₀ := by
            rw [hb_self_sq i₀, one_mul]
        _ = buckinghamVector α rIdx i₀.1 i₀.1 * (c' i₀ * buckinghamVector α rIdx i₀.1 i₀.1) := by
            ring
        _ = buckinghamVector α rIdx i₀.1 i₀.1 * a i₀.1 := by rw [← hcoord]
    · intro i _ hi_ne
      have hne : i₀.1 ≠ i.1 := fun h ↦ hi_ne (Subtype.ext h.symm)
      rw [buckinghamVector_apply_of_not_mem_of_ne α rIdx i₀.2 hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot

end RepeatingVariableFilterAndBuckinghamBasis

end Papers.arxiv_2606_16737

end
