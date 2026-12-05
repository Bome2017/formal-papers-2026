module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary
public import Papers.arxiv_2609_06348.BoundaryCalculus

/-!
# Shilov Defining Submersion, Column Splitting, and Source Levi Form

Real submanifold geometry and matrix-valued Levi form of the Shilov boundary `S_{r, s}` at
`(I_r, 0)` underlying Section 2 of Yun Gao, *A High-Rank Gap Theorem for Type-I Bounded Symmetric
Domains* (`arXiv:2609.06348`):

1. **Shilov defining function and real differential**: real `C^∞` smoothness of
   `ρ(Z) = 1 - Z * Zᴴ` and its Fréchet derivative `dρ_Z(V) = -(V * Zᴴ + Z * Vᴴ)`.
2. **Column-block splitting and complex tangent space**: continuous `ℂ`-linear isomorphism
   `splitColsEquiv` decomposing `Matrix (Fin r) (Fin s) ℂ` into `Fin r × Fin r` and
   `Fin r × Fin (s - r)` blocks at `Matrix.shilovBasepoint`, characterization of
   `T_{Z₀}^{1,0} S_{r, s}` by `P = 0`, and explicit Levi form `sourceLeviForm X Y = X * Yᴴ`.
3. **Submersion submanifold charts**: real Hermitian codomain `hermitianSubmodule` of real
   dimension `r ^ 2`, surjectivity of `fderiv ℝ (shilovDefiningHermitian r s) Z₀` along
   `Matrix.shilovBoundary r s`, local straightening submanifold charts, and real tangent dimension
   `2 * r * s - r ^ 2`.

## Main declarations

* `Papers.arxiv_2609_06348.shilovDefiningFn`,
  `Papers.arxiv_2609_06348.contDiff_shilovDefiningFn`,
  `Papers.arxiv_2609_06348.hasFDerivAt_shilovDefiningFn`,
  `Papers.arxiv_2609_06348.fderiv_shilovDefiningFn_apply`.
* `Papers.arxiv_2609_06348.splitColsEquiv`,
  `Papers.arxiv_2609_06348.splitColsEquiv_shilovBasepoint`,
  `Papers.arxiv_2609_06348.fderiv_shilovDefiningFn_shilovBasepoint_splitCols`,
  `Papers.arxiv_2609_06348.mem_complexTangent_shilovBasepoint_iff`,
  `Papers.arxiv_2609_06348.sourceLeviForm`,
  `Papers.arxiv_2609_06348.neg_comb_mul_conjTranspose_eq_sourceLeviForm`.
* `Papers.arxiv_2609_06348.hermitianSubmodule`,
  `Papers.arxiv_2609_06348.finrank_hermitianSubmodule`,
  `Papers.arxiv_2609_06348.shilovDefiningHermitian`,
  `Papers.arxiv_2609_06348.surjective_fderiv_shilovDefiningHermitian`,
  `Papers.arxiv_2609_06348.exists_shilovBoundary_submanifold_chart`,
  `Papers.arxiv_2609_06348.finrank_ker_fderiv_shilovDefiningHermitian`,
  `Papers.arxiv_2609_06348.mem_ker_fderiv_shilovDefiningHermitian_iff_exists_curve`.

## Source correspondence

* Section 2, Shilov defining function `ρ`, complex tangent space `T_{Z₀}^{1,0} S_{r, s}`,
  Levi form, and application of `\begin{realift}` to `S_{r, s}`:
  `shilovDefiningFn`, `splitColsEquiv`, `sourceLeviForm`,
  `neg_comb_mul_conjTranspose_eq_sourceLeviForm`, `hermitianSubmodule`,
  `shilovDefiningHermitian`, `surjective_fderiv_shilovDefiningHermitian`,
  `exists_shilovBoundary_submanifold_chart`, `finrank_ker_fderiv_shilovDefiningHermitian`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_06348

section ShilovDefiningAndLevi

private lemma conjTranspose_real_smul {m n : Type*} (c : ℝ) (M : Matrix m n ℂ) :
    (c • M)ᴴ = c • Mᴴ := by
  change (((c : ℂ) • M)ᴴ) = (c : ℂ) • Mᴴ
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

/-- Matrix defining map `ρ(Z) = 1 - Z * Zᴴ` for the Shilov boundary `Matrix.shilovBoundary r s`. -/
def shilovDefiningFn (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  1 - Z * Zᴴ

/-- Definitional unfolding of `shilovDefiningFn`. -/
theorem shilovDefiningFn_def (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    shilovDefiningFn r s Z = 1 - Z * Zᴴ := by
  rfl

@[simp, grind =]
theorem shilovDefiningFn_eq_zero_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    shilovDefiningFn r s Z = 0 ↔ Z ∈ shilovBoundary r s := by
  rw [shilovDefiningFn_def, sub_eq_zero, eq_comm, mem_shilovBoundary_iff]

@[simp]
theorem preimage_shilovDefiningFn_zero (r s : ℕ) :
    shilovDefiningFn r s ⁻¹' {0} = shilovBoundary r s := by
  ext Z
  simp

/-- `shilovDefiningFn r s Z` is Hermitian for every `Z`. -/
theorem isHermitian_shilovDefiningFn (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    (shilovDefiningFn r s Z).IsHermitian := by
  rw [shilovDefiningFn_def]
  exact isHermitian_one.sub (isHermitian_mul_conjTranspose_self Z)

private lemma isBoundedBilinearMap_mul_conjTranspose (r s : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ ↦ p.1 * p.2ᴴ) where
  add_left U₁ U₂ V := Matrix.add_mul U₁ U₂ Vᴴ
  smul_left c U V := Matrix.smul_mul c U Vᴴ
  add_right U V₁ V₂ := by rw [conjTranspose_add, Matrix.mul_add]
  smul_right c U V := by rw [conjTranspose_real_smul, Matrix.mul_smul]
  bound := ⟨1, zero_lt_one, fun U V ↦ by
    rw [one_mul, ← frobenius_norm_conjTranspose V]
    exact frobenius_norm_mul U Vᴴ⟩

/-- `shilovDefiningFn r s` is real `C^∞` smooth on `Matrix (Fin r) (Fin s) ℂ`. -/
theorem contDiff_shilovDefiningFn (r s : ℕ) :
    ContDiff ℝ ⊤ (shilovDefiningFn r s) := by
  have hfn : shilovDefiningFn r s = fun Z ↦ 1 - Z * Zᴴ := funext (shilovDefiningFn_def r s)
  rw [hfn]
  have hmul : ContDiff ℝ ⊤ (fun Z : Matrix (Fin r) (Fin s) ℂ ↦ Z * Zᴴ) :=
    (isBoundedBilinearMap_mul_conjTranspose r s).contDiff.comp (contDiff_id.prodMk contDiff_id)
  exact contDiff_const.sub hmul

/-- Explicit real Fréchet derivative of `shilovDefiningFn r s` at `Z`. -/
theorem hasFDerivAt_shilovDefiningFn (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    HasFDerivAt (shilovDefiningFn r s)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun V ↦ -(V * Zᴴ + Z * Vᴴ)
           map_add' := fun V₁ V₂ ↦ by
             simp only [Matrix.add_mul, conjTranspose_add, Matrix.mul_add]
             abel
           map_smul' := fun c V ↦ by
             simp [Matrix.smul_mul, Matrix.mul_smul, smul_add] } :
          Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ)) Z := by
  have hfn : shilovDefiningFn r s = fun W ↦ 1 - W * Wᴴ := funext (shilovDefiningFn_def r s)
  rw [hfn]
  let diag : Matrix (Fin r) (Fin s) ℂ →
      Matrix (Fin r) (Fin s) ℂ × Matrix (Fin r) (Fin s) ℂ := fun W ↦ (W, W)
  have hb := (isBoundedBilinearMap_mul_conjTranspose r s).hasFDerivAt (diag Z)
  have hdiag : HasFDerivAt diag
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) Z :=
    (hasFDerivAt_id Z).prodMk (hasFDerivAt_id Z)
  have hmul := hb.comp Z hdiag
  refine ((hasFDerivAt_const (1 : Matrix (Fin r) (Fin r) ℂ) Z).sub hmul).congr_fderiv
    (ContinuousLinearMap.ext fun V ↦ ?_)
  change 0 - (Z * Vᴴ + V * Zᴴ) = -(V * Zᴴ + Z * Vᴴ)
  rw [zero_sub, add_comm]

@[simp]
theorem fderiv_shilovDefiningFn_apply (r s : ℕ) (Z V : Matrix (Fin r) (Fin s) ℂ) :
    fderiv ℝ (shilovDefiningFn r s) Z V = -(V * Zᴴ + Z * Vᴴ) := by
  rw [(hasFDerivAt_shilovDefiningFn r s Z).fderiv]
  rfl

private def colSplitIndexEquiv {r s : ℕ} (hrs : r ≤ s) : Fin r ⊕ Fin (s - r) ≃ Fin s :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrs))

private lemma colSplitIndexEquiv_inl_val {r s : ℕ} (hrs : r ≤ s) (j : Fin r) :
    (colSplitIndexEquiv hrs (Sum.inl j) : ℕ) = j := by
  simp [colSplitIndexEquiv]

private lemma colSplitIndexEquiv_inr_val {r s : ℕ} (hrs : r ≤ s) (k : Fin (s - r)) :
    (colSplitIndexEquiv hrs (Sum.inr k) : ℕ) = r + k := by
  simp [colSplitIndexEquiv]

private def splitColsLinearEquiv {r s : ℕ} (hrs : r ≤ s) :
    Matrix (Fin r) (Fin s) ℂ ≃ₗ[ℂ]
      Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin (s - r)) ℂ where
  toFun Z :=
    (Matrix.of fun i j ↦ Z i (colSplitIndexEquiv hrs (Sum.inl j)),
     Matrix.of fun i k ↦ Z i (colSplitIndexEquiv hrs (Sum.inr k)))
  invFun P :=
    Matrix.of fun i j ↦ Sum.elim (P.1 i) (P.2 i) ((colSplitIndexEquiv hrs).symm j)
  left_inv Z := by
    ext i j
    simp only [Matrix.of_apply]
    rcases h : (colSplitIndexEquiv hrs).symm j with a | b
    · have hj : colSplitIndexEquiv hrs (Sum.inl a) = j :=
        (colSplitIndexEquiv hrs).eq_symm_apply.mp h.symm
      simp [hj]
    · have hj : colSplitIndexEquiv hrs (Sum.inr b) = j :=
        (colSplitIndexEquiv hrs).eq_symm_apply.mp h.symm
      simp [hj]
  right_inv P := by ext i j <;> simp
  map_add' Z₁ Z₂ := by ext i j <;> rfl
  map_smul' c Z := by ext i j <;> rfl

/-- Continuous `ℂ`-linear column-block equivalence `Z ↦ (A, B)` splitting `Matrix (Fin r) (Fin s) ℂ`
for `r ≤ s` into its first `r` columns `Matrix (Fin r) (Fin r) ℂ` and remaining `s - r` columns
`Matrix (Fin r) (Fin (s - r)) ℂ`. -/
noncomputable def splitColsEquiv {r s : ℕ} (hrs : r ≤ s) :
    Matrix (Fin r) (Fin s) ℂ ≃L[ℂ]
      Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin (s - r)) ℂ :=
  (splitColsLinearEquiv hrs).toContinuousLinearEquiv

@[simp]
theorem splitColsEquiv_fst_apply {r s : ℕ} (hrs : r ≤ s)
    (Z : Matrix (Fin r) (Fin s) ℂ) (i j : Fin r) :
    (splitColsEquiv hrs Z).1 i j = Z i (Fin.castLE hrs j) := by
  have hidx : colSplitIndexEquiv hrs (Sum.inl j) = Fin.castLE hrs j :=
    Fin.ext (colSplitIndexEquiv_inl_val hrs j)
  change Z i (colSplitIndexEquiv hrs (Sum.inl j)) = Z i (Fin.castLE hrs j)
  rw [hidx]

@[simp]
theorem splitColsEquiv_snd_apply {r s : ℕ} (hrs : r ≤ s)
    (Z : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) (k : Fin (s - r)) :
    (splitColsEquiv hrs Z).2 i k =
      Z i (Fin.cast (Nat.add_sub_of_le hrs) (Fin.natAdd r k)) := by
  rfl

@[simp]
theorem splitColsEquiv_symm_mul_conjTranspose {r s : ℕ} (hrs : r ≤ s)
    (A C : Matrix (Fin r) (Fin r) ℂ) (B D : Matrix (Fin r) (Fin (s - r)) ℂ) :
    (splitColsEquiv hrs).symm (A, B) * ((splitColsEquiv hrs).symm (C, D))ᴴ =
      A * Cᴴ + B * Dᴴ := by
  ext i l
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply]
  rw [← (colSplitIndexEquiv hrs).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Sum.elim (A i) (B i)
        ((colSplitIndexEquiv hrs).symm (colSplitIndexEquiv hrs (Sum.inl j))) *
      star (Sum.elim (C l) (D l)
        ((colSplitIndexEquiv hrs).symm (colSplitIndexEquiv hrs (Sum.inl j)))) = _
    simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Sum.elim (A i) (B i)
        ((colSplitIndexEquiv hrs).symm (colSplitIndexEquiv hrs (Sum.inr k))) *
      star (Sum.elim (C l) (D l)
        ((colSplitIndexEquiv hrs).symm (colSplitIndexEquiv hrs (Sum.inr k)))) = _
    simp

@[simp]
theorem splitColsEquiv_shilovBasepoint {r s : ℕ} (hrs : r ≤ s) :
    splitColsEquiv hrs (shilovBasepoint r s hrs) = (1, 0) := by
  apply Prod.ext
  · change (splitColsEquiv hrs (shilovBasepoint r s hrs)).1 = 1
    ext i j
    rw [splitColsEquiv_fst_apply, shilovBasepoint_apply, Fin.val_castLE, Matrix.one_apply]
    simp [Fin.ext_iff]
  · change (splitColsEquiv hrs (shilovBasepoint r s hrs)).2 = 0
    ext i k
    rw [splitColsEquiv_snd_apply, shilovBasepoint_apply, Matrix.zero_apply]
    have hne : (i : ℕ) ≠ r + (k : ℕ) := (i.isLt.trans_le (Nat.le_add_right r k)).ne
    simp [hne]

@[simp]
theorem splitColsEquiv_symm_one_zero {r s : ℕ} (hrs : r ≤ s) :
    (splitColsEquiv hrs).symm (1, 0) = shilovBasepoint r s hrs :=
  (splitColsEquiv hrs).symm_apply_eq.mpr (splitColsEquiv_shilovBasepoint hrs).symm

/-- In split column coordinates `Z = (A, B)`, the defining map evaluates to
`1 - A * Aᴴ - B * Bᴴ`. -/
theorem shilovDefiningFn_splitColsEquiv_symm {r s : ℕ} (hrs : r ≤ s)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (s - r)) ℂ) :
    shilovDefiningFn r s ((splitColsEquiv hrs).symm (A, B)) = 1 - A * Aᴴ - B * Bᴴ := by
  rw [shilovDefiningFn_def, splitColsEquiv_symm_mul_conjTranspose, sub_sub]

/-- Real curve expansion `ρ(I_r + t P, t Q) = -t (P + Pᴴ) - t² (P Pᴴ + Q Qᴴ)` at
`Matrix.shilovBasepoint`. -/
theorem shilovDefiningFn_shilovBasepoint_add_real_smul {r s : ℕ} (hrs : r ≤ s)
    (P : Matrix (Fin r) (Fin r) ℂ) (Q : Matrix (Fin r) (Fin (s - r)) ℂ) (t : ℝ) :
    shilovDefiningFn r s ((splitColsEquiv hrs).symm (1 + t • P, t • Q)) =
      -(t • (P + Pᴴ)) - (t ^ 2) • (P * Pᴴ + Q * Qᴴ) := by
  rw [shilovDefiningFn_splitColsEquiv_symm]
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_real_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, smul_add]
  abel

/-- At `Z₀ = shilovBasepoint r s hrs`, the real differential of `shilovDefiningFn` in split
column coordinates `(P, Q)` equals `-(P + Pᴴ)`. -/
theorem fderiv_shilovDefiningFn_shilovBasepoint_splitCols {r s : ℕ} (hrs : r ≤ s)
    (P : Matrix (Fin r) (Fin r) ℂ) (Q : Matrix (Fin r) (Fin (s - r)) ℂ) :
    fderiv ℝ (shilovDefiningFn r s) (shilovBasepoint r s hrs)
        ((splitColsEquiv hrs).symm (P, Q)) = -(P + Pᴴ) := by
  rw [fderiv_shilovDefiningFn_apply, ← splitColsEquiv_symm_one_zero hrs,
    splitColsEquiv_symm_mul_conjTranspose, splitColsEquiv_symm_mul_conjTranspose]
  simp

/-- Complex tangent space characterization at `Z₀ = shilovBasepoint r s hrs`: a vector
`V = (splitColsEquiv hrs).symm (P, Q)` satisfies both `dρ_{Z₀}(V) = 0` and `dρ_{Z₀}(i • V) = 0`
if and only if `P = 0`. -/
theorem mem_complexTangent_shilovBasepoint_iff {r s : ℕ} (hrs : r ≤ s)
    (P : Matrix (Fin r) (Fin r) ℂ) (Q : Matrix (Fin r) (Fin (s - r)) ℂ) :
    (fderiv ℝ (shilovDefiningFn r s) (shilovBasepoint r s hrs)
        ((splitColsEquiv hrs).symm (P, Q)) = 0 ∧
      fderiv ℝ (shilovDefiningFn r s) (shilovBasepoint r s hrs)
        (Complex.I • (splitColsEquiv hrs).symm (P, Q)) = 0) ↔ P = 0 := by
  have hI : Complex.I • (splitColsEquiv hrs).symm (P, Q) =
      (splitColsEquiv hrs).symm (Complex.I • P, Complex.I • Q) :=
    (map_smul (splitColsEquiv hrs).symm Complex.I (P, Q)).symm
  rw [hI, fderiv_shilovDefiningFn_shilovBasepoint_splitCols,
    fderiv_shilovDefiningFn_shilovBasepoint_splitCols, neg_eq_zero, neg_eq_zero]
  constructor
  · rintro ⟨hadd, hsub⟩
    have hPH : Pᴴ = -P := eq_neg_of_add_eq_zero_right hadd
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, hPH, smul_neg,
      neg_neg, ← two_smul ℂ (Complex.I • P), smul_smul] at hsub
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (smul_eq_zero.mp hsub).resolve_left h2I
  · rintro rfl
    simp

/-- Matrix-valued Levi form `ℒ_{Z₀}(X, Ȳ) = X * Yᴴ` of `S_{r, s}` at `Z₀ = (I_r, 0)` on complex
tangent vectors `X, Y : Matrix (Fin r) (Fin m) ℂ`. -/
def sourceLeviForm {r m : ℕ} (X Y : Matrix (Fin r) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  X * Yᴴ

/-- Definitional unfolding of `sourceLeviForm`. -/
theorem sourceLeviForm_def {r m : ℕ} (X Y : Matrix (Fin r) (Fin m) ℂ) :
    sourceLeviForm X Y = X * Yᴴ := by
  rfl

@[simp]
theorem sourceLeviForm_conjTranspose {r m : ℕ} (X Y : Matrix (Fin r) (Fin m) ℂ) :
    (sourceLeviForm X Y)ᴴ = sourceLeviForm Y X := by
  simp [sourceLeviForm_def]

/-- `sourceLeviForm X X` is Hermitian. -/
theorem isHermitian_sourceLeviForm_self {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℂ) :
    (sourceLeviForm X X).IsHermitian :=
  sourceLeviForm_conjTranspose X X

/-- `sourceLeviForm X X` is positive semidefinite. -/
theorem posSemidef_sourceLeviForm_self {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℂ) :
    (sourceLeviForm X X).PosSemidef := by
  rw [sourceLeviForm_def]
  exact posSemidef_self_mul_conjTranspose X

/-- Additivity of `sourceLeviForm` in its first argument. -/
theorem sourceLeviForm_add_left {r m : ℕ} (X₁ X₂ Y : Matrix (Fin r) (Fin m) ℂ) :
    sourceLeviForm (X₁ + X₂) Y = sourceLeviForm X₁ Y + sourceLeviForm X₂ Y := by
  simp [sourceLeviForm_def, Matrix.add_mul]

/-- Complex linearity of `sourceLeviForm` in its first argument. -/
theorem sourceLeviForm_smul_left {r m : ℕ} (c : ℂ) (X Y : Matrix (Fin r) (Fin m) ℂ) :
    sourceLeviForm (c • X) Y = c • sourceLeviForm X Y := by
  simp [sourceLeviForm_def, Matrix.smul_mul]

/-- Additivity of `sourceLeviForm` in its second argument. -/
theorem sourceLeviForm_add_right {r m : ℕ} (X Y₁ Y₂ : Matrix (Fin r) (Fin m) ℂ) :
    sourceLeviForm X (Y₁ + Y₂) = sourceLeviForm X Y₁ + sourceLeviForm X Y₂ := by
  simp [sourceLeviForm_def, Matrix.mul_add]

/-- Conjugate-linearity of `sourceLeviForm` in its second argument. -/
theorem sourceLeviForm_smul_right {r m : ℕ} (c : ℂ) (X Y : Matrix (Fin r) (Fin m) ℂ) :
    sourceLeviForm X (c • Y) = conj c • sourceLeviForm X Y := by
  rw [sourceLeviForm_def, sourceLeviForm_def, conjTranspose_smul, Complex.star_def, Matrix.mul_smul]

/-- Sesquilinear polarization expansion of `-((τ • X + σ • Y) * (τ • X + σ • Y)ᴴ)` exhibiting
`-sourceLeviForm X Y` as the `(τ * conj σ)`-coefficient of `ρ` along complex tangent directions. -/
theorem neg_comb_mul_conjTranspose_eq_sourceLeviForm {r m : ℕ} (τ σ : ℂ)
    (X Y : Matrix (Fin r) (Fin m) ℂ) :
    -((τ • X + σ • Y) * (τ • X + σ • Y)ᴴ) =
      -(‖τ‖ ^ 2 • (X * Xᴴ) + (τ * conj σ) • sourceLeviForm X Y +
        (σ * conj τ) • (sourceLeviForm X Y)ᴴ + ‖σ‖ ^ 2 • (Y * Yᴴ)) := by
  have hnorm (z : ℂ) (M : Matrix (Fin r) (Fin r) ℂ) :
      (conj z * z) • M = ‖z‖ ^ 2 • M := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, Complex.star_def,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hnorm, sourceLeviForm_def,
    conjTranspose_mul, conjTranspose_conjTranspose, mul_comm (conj τ) σ, mul_comm (conj σ) τ]
  abel_nf

/-- Evaluation of `shilovDefiningFn` along complex tangent perturbations `(I_r, τ X + σ Y)`
at `Matrix.shilovBasepoint` in terms of `sourceLeviForm`. -/
theorem shilovDefiningFn_shilovBasepoint_complexTangent_comb {r s : ℕ} (hrs : r ≤ s)
    (τ σ : ℂ) (X Y : Matrix (Fin r) (Fin (s - r)) ℂ) :
    shilovDefiningFn r s ((splitColsEquiv hrs).symm (1, τ • X + σ • Y)) =
      -(‖τ‖ ^ 2 • (X * Xᴴ) + (τ * conj σ) • sourceLeviForm X Y +
        (σ * conj τ) • (sourceLeviForm X Y)ᴴ + ‖σ‖ ^ 2 • (Y * Yᴴ)) := by
  rw [shilovDefiningFn_splitColsEquiv_symm]
  simp only [conjTranspose_one, Matrix.mul_one, sub_self, zero_sub]
  exact neg_comb_mul_conjTranspose_eq_sourceLeviForm τ σ X Y

/-- Real vector space `Herm_r = {H : Matrix (Fin r) (Fin r) ℂ | H.IsHermitian}` of `r × r` complex
Hermitian matrices. -/
def hermitianSubmodule (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℂ) where
  carrier := {H | H.IsHermitian}
  zero_mem' := isHermitian_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c H hH := by
    change ((c • H)ᴴ) = c • H
    rw [conjTranspose_real_smul, hH.eq]

/-- Definitional unfolding of `hermitianSubmodule` on underlying sets. -/
theorem hermitianSubmodule_def (r : ℕ) :
    (hermitianSubmodule r : Set (Matrix (Fin r) (Fin r) ℂ)) = {H | H.IsHermitian} := by
  rfl

@[simp, grind =]
theorem mem_hermitianSubmodule_iff {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} :
    H ∈ hermitianSubmodule r ↔ H.IsHermitian := by
  rfl

private lemma mem_hermitianSubmodule_half_add_conjTranspose {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) :
    (1 / 2 : ℝ) • (M + Mᴴ) ∈ hermitianSubmodule r := by
  refine (hermitianSubmodule r).smul_mem (1 / 2 : ℝ) (mem_hermitianSubmodule_iff.mpr ?_)
  change (M + Mᴴ)ᴴ = M + Mᴴ
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

private lemma mem_hermitianSubmodule_half_neg_I_sub_conjTranspose {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) :
    (1 / 2 : ℝ) • ((-Complex.I) • (M - Mᴴ)) ∈ hermitianSubmodule r := by
  refine (hermitianSubmodule r).smul_mem (1 / 2 : ℝ) (mem_hermitianSubmodule_iff.mpr ?_)
  change ((-Complex.I) • (M - Mᴴ))ᴴ = (-Complex.I) • (M - Mᴴ)
  rw [conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    conjTranspose_sub, conjTranspose_conjTranspose]
  ext i j
  simp
  ring

private noncomputable def hermitianProdEquiv (r : ℕ) :
    (hermitianSubmodule r × hermitianSubmodule r) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun P := (P.1 : Matrix (Fin r) (Fin r) ℂ) + Complex.I • (P.2 : Matrix (Fin r) (Fin r) ℂ)
  invFun M :=
    (⟨(1 / 2 : ℝ) • (M + Mᴴ), mem_hermitianSubmodule_half_add_conjTranspose M⟩,
     ⟨(1 / 2 : ℝ) • ((-Complex.I) • (M - Mᴴ)),
       mem_hermitianSubmodule_half_neg_I_sub_conjTranspose M⟩)
  left_inv := fun ⟨⟨H₁, hH₁⟩, ⟨H₂, hH₂⟩⟩ ↦ by
    have h₁ : H₁.IsHermitian := mem_hermitianSubmodule_iff.mp hH₁
    have h₂ : H₂.IsHermitian := mem_hermitianSubmodule_iff.mp hH₂
    have hconj : (H₁ + Complex.I • H₂)ᴴ = H₁ - Complex.I • H₂ := by
      rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I, h₁.eq, h₂.eq,
        neg_smul, sub_eq_add_neg]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (1 / 2 : ℝ) • ((H₁ + Complex.I • H₂) + (H₁ + Complex.I • H₂)ᴴ) = H₁
      rw [hconj]
      ext i j
      apply Complex.ext <;> simp <;> ring
    · change (1 / 2 : ℝ) • ((-Complex.I) • ((H₁ + Complex.I • H₂) - (H₁ + Complex.I • H₂)ᴴ)) = H₂
      rw [hconj]
      ext i j
      apply Complex.ext <;> simp <;> ring
  right_inv M := by
    ext i j
    apply Complex.ext <;> simp <;> ring
  map_add' P Q := by
    ext i j
    simp [smul_add]
    ring
  map_smul' c P := by
    ext i j
    simp [Complex.real_smul]
    ring

private lemma finrank_real_matrix (r s : ℕ) :
    Module.finrank ℝ (Matrix (Fin r) (Fin s) ℂ) = 2 * r * s := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin r) (Fin s) ℂ), Complex.finrank_real_complex,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
    mul_assoc]

/-- The real vector space `hermitianSubmodule r` of `r × r` Hermitian matrices has real
dimension `r ^ 2`. -/
@[simp]
theorem finrank_hermitianSubmodule (r : ℕ) :
    Module.finrank ℝ (hermitianSubmodule r) = r ^ 2 := by
  have heq := LinearEquiv.finrank_eq (hermitianProdEquiv r)
  rw [Module.finrank_prod, finrank_real_matrix, mul_assoc, ← sq] at heq
  omega

private noncomputable def hermitianPartCLM (r : ℕ) :
    Matrix (Fin r) (Fin r) ℂ →L[ℝ] hermitianSubmodule r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun M ↦ ⟨(1 / 2 : ℝ) • (M + Mᴴ), mem_hermitianSubmodule_half_add_conjTranspose M⟩
       map_add' := fun M₁ M₂ ↦ by
         apply Subtype.ext
         change (1 / 2 : ℝ) • ((M₁ + M₂) + (M₁ + M₂)ᴴ) =
           (1 / 2 : ℝ) • (M₁ + M₁ᴴ) + (1 / 2 : ℝ) • (M₂ + M₂ᴴ)
         rw [conjTranspose_add, ← smul_add]
         congr 1
         abel
       map_smul' := fun c M ↦ by
         apply Subtype.ext
         change (1 / 2 : ℝ) • (c • M + (c • M)ᴴ) = c • ((1 / 2 : ℝ) • (M + Mᴴ))
         rw [conjTranspose_real_smul, ← smul_add, smul_smul, smul_smul, mul_comm] } :
      Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] hermitianSubmodule r)

private lemma hermitianPartCLM_of_isHermitian {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) :
    hermitianPartCLM r H = ⟨H, mem_hermitianSubmodule_iff.mpr hH⟩ := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (H + Hᴴ) = H
  rw [hH.eq, ← two_smul ℝ H, smul_smul]
  norm_num

/-- Hermitian-valued Shilov defining map `ρ : Matrix (Fin r) (Fin s) ℂ → hermitianSubmodule r`. -/
def shilovDefiningHermitian (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) : hermitianSubmodule r :=
  ⟨shilovDefiningFn r s Z, mem_hermitianSubmodule_iff.mpr (isHermitian_shilovDefiningFn r s Z)⟩

/-- Definitional unfolding of `shilovDefiningHermitian`. -/
theorem shilovDefiningHermitian_def (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    shilovDefiningHermitian r s Z =
      ⟨shilovDefiningFn r s Z,
        mem_hermitianSubmodule_iff.mpr (isHermitian_shilovDefiningFn r s Z)⟩ := by
  rfl

@[simp, grind =]
theorem coe_shilovDefiningHermitian (r s : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    (shilovDefiningHermitian r s Z : Matrix (Fin r) (Fin r) ℂ) = shilovDefiningFn r s Z := by
  rfl

@[simp, grind =]
theorem shilovDefiningHermitian_eq_zero_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    shilovDefiningHermitian r s Z = 0 ↔ Z ∈ shilovBoundary r s := by
  rw [← Subtype.coe_inj, coe_shilovDefiningHermitian, Submodule.coe_zero,
    shilovDefiningFn_eq_zero_iff]

@[simp]
theorem preimage_shilovDefiningHermitian_zero (r s : ℕ) :
    shilovDefiningHermitian r s ⁻¹' {0} = shilovBoundary r s := by
  ext Z
  simp

private lemma shilovDefiningHermitian_eq_comp (r s : ℕ) :
    shilovDefiningHermitian r s = hermitianPartCLM r ∘ shilovDefiningFn r s := by
  ext Z i j
  have hZ := hermitianPartCLM_of_isHermitian (isHermitian_shilovDefiningFn r s Z)
  exact (congrArg (fun M : hermitianSubmodule r ↦ (M : Matrix (Fin r) (Fin r) ℂ) i j) hZ).symm

/-- `shilovDefiningHermitian r s` is real `C^∞` smooth on `Matrix (Fin r) (Fin s) ℂ`. -/
theorem contDiff_shilovDefiningHermitian (r s : ℕ) :
    ContDiff ℝ ⊤ (shilovDefiningHermitian r s) := by
  rw [shilovDefiningHermitian_eq_comp]
  exact (hermitianPartCLM r).contDiff.comp (contDiff_shilovDefiningFn r s)

@[simp]
theorem coe_fderiv_shilovDefiningHermitian_apply (r s : ℕ) (Z V : Matrix (Fin r) (Fin s) ℂ) :
    (fderiv ℝ (shilovDefiningHermitian r s) Z V : Matrix (Fin r) (Fin r) ℂ) =
      -(V * Zᴴ + Z * Vᴴ) := by
  have hd := (hermitianPartCLM r).hasFDerivAt.comp Z (hasFDerivAt_shilovDefiningFn r s Z)
  rw [← shilovDefiningHermitian_eq_comp] at hd
  have hH : (-(V * Zᴴ + Z * Vᴴ)).IsHermitian := by
    change (-(V * Zᴴ + Z * Vᴴ))ᴴ = -(V * Zᴴ + Z * Vᴴ)
    rw [conjTranspose_neg, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  have hf := congrArg Subtype.val (DFunLike.congr_fun hd.fderiv V)
  refine hf.trans ?_
  change (hermitianPartCLM r (-(V * Zᴴ + Z * Vᴴ)) : Matrix (Fin r) (Fin r) ℂ) = _
  rw [hermitianPartCLM_of_isHermitian hH]

/-- At `Z₀ = shilovBasepoint r s hrs`, evaluating `fderiv ℝ (shilovDefiningHermitian r s) Z₀` on
`((-(1 / 2 : ℝ)) • (H : Matrix (Fin r) (Fin r) ℂ), 0)` yields `H`. -/
theorem fderiv_shilovDefiningHermitian_shilovBasepoint_preimage {r s : ℕ} (hrs : r ≤ s)
    (H : hermitianSubmodule r) :
    fderiv ℝ (shilovDefiningHermitian r s) (shilovBasepoint r s hrs)
        ((splitColsEquiv hrs).symm (-(1 / 2 : ℝ) • (H : Matrix (Fin r) (Fin r) ℂ), 0)) = H := by
  have hH : (H : Matrix (Fin r) (Fin r) ℂ).IsHermitian := mem_hermitianSubmodule_iff.mp H.2
  apply Subtype.ext
  rw [coe_fderiv_shilovDefiningHermitian_apply, ← fderiv_shilovDefiningFn_apply,
    fderiv_shilovDefiningFn_shilovBasepoint_splitCols, conjTranspose_real_smul, hH.eq,
    ← two_smul ℝ (-(1 / 2 : ℝ) • (H : Matrix (Fin r) (Fin r) ℂ)), smul_smul]
  norm_num

/-- For every boundary point `Z₀ ∈ shilovBoundary r s`, the real differential
`fderiv ℝ (shilovDefiningHermitian r s) Z₀` is surjective onto `hermitianSubmodule r`. -/
theorem surjective_fderiv_shilovDefiningHermitian {r s : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    Surjective (fderiv ℝ (shilovDefiningHermitian r s) Z₀) := by
  intro H
  have hH : (H : Matrix (Fin r) (Fin r) ℂ).IsHermitian := mem_hermitianSubmodule_iff.mp H.2
  have hZ₀_eq : Z₀ * Z₀ᴴ = 1 := mem_shilovBoundary_iff.mp hZ₀
  refine ⟨-((1 / 2 : ℝ) • ((H : Matrix (Fin r) (Fin r) ℂ) * Z₀)), ?_⟩
  apply Subtype.ext
  rw [coe_fderiv_shilovDefiningHermitian_apply]
  have h1 : -((1 / 2 : ℝ) • ((H : Matrix (Fin r) (Fin r) ℂ) * Z₀)) * Z₀ᴴ =
      -(1 / 2 : ℝ) • (H : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, hZ₀_eq, Matrix.mul_one, neg_smul]
  have h2 : Z₀ * (-((1 / 2 : ℝ) • ((H : Matrix (Fin r) (Fin r) ℂ) * Z₀)))ᴴ =
      -(1 / 2 : ℝ) • (H : Matrix (Fin r) (Fin r) ℂ) := by
    rw [conjTranspose_neg, conjTranspose_real_smul, conjTranspose_mul, hH.eq, Matrix.mul_neg,
      Matrix.mul_smul, ← Matrix.mul_assoc, hZ₀_eq, Matrix.one_mul, neg_smul]
  rw [h1, h2, ← two_smul ℝ (-(1 / 2 : ℝ) • (H : Matrix (Fin r) (Fin r) ℂ)), smul_smul]
  norm_num

@[simp, grind =]
theorem fderiv_shilovDefiningHermitian_eq_zero_iff {r s : ℕ}
    {Z₀ V : Matrix (Fin r) (Fin s) ℂ} :
    fderiv ℝ (shilovDefiningHermitian r s) Z₀ V = 0 ↔ V * Z₀ᴴ + Z₀ * Vᴴ = 0 := by
  rw [← Subtype.coe_inj, coe_fderiv_shilovDefiningHermitian_apply, Submodule.coe_zero, neg_eq_zero]

/-- Characterization of the real tangent space `ker (fderiv ℝ (shilovDefiningHermitian r s) Z₀)` by
the linear equation `V * Z₀ᴴ + Z₀ * Vᴴ = 0`. -/
@[grind =]
theorem mem_ker_fderiv_shilovDefiningHermitian_iff {r s : ℕ}
    {Z₀ V : Matrix (Fin r) (Fin s) ℂ} :
    V ∈ LinearMap.ker
      (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
        Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r) ↔
      V * Z₀ᴴ + Z₀ * Vᴴ = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_shilovDefiningHermitian_eq_zero_iff]

/-- Underlying set of the real tangent space `ker (dρ_{Z₀})` at `Z₀ : Matrix (Fin r) (Fin s) ℂ`. -/
theorem ker_fderiv_shilovDefiningHermitian_coe_eq (r s : ℕ) (Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    (LinearMap.ker
      (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
        Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r) :
      Set (Matrix (Fin r) (Fin s) ℂ)) = {V | V * Z₀ᴴ + Z₀ * Vᴴ = 0} := by
  ext V
  exact mem_ker_fderiv_shilovDefiningHermitian_iff

/-- Rank-nullity codimension identity for `Matrix.shilovBoundary r s` at any
`Z₀ ∈ shilovBoundary r s`: the real tangent dimension plus `r ^ 2` equals `2 * r * s`. -/
theorem finrank_ker_fderiv_shilovDefiningHermitian_add {r s : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    Module.finrank ℝ
        (LinearMap.ker
          (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
            Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r)) +
      r ^ 2 = 2 * r * s := by
  have h := submersion_ker_finrank_add (surjective_fderiv_shilovDefiningHermitian hZ₀)
  rwa [finrank_hermitianSubmodule, finrank_real_matrix] at h

/-- For every `Z₀ ∈ shilovBoundary r s`, the real tangent space
`LinearMap.ker (fderiv ℝ (shilovDefiningHermitian r s) Z₀)` has real dimension `2 * r * s - r ^ 2`
(real codimension `r ^ 2`). -/
theorem finrank_ker_fderiv_shilovDefiningHermitian {r s : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    Module.finrank ℝ
      (LinearMap.ker
        (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
          Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r)) = 2 * r * s - r ^ 2 := by
  have hadd := finrank_ker_fderiv_shilovDefiningHermitian_add hZ₀
  omega

/-- **Smooth real submanifold chart for `Matrix.shilovBoundary r s`.** Around every boundary point
`Z₀ ∈ shilovBoundary r s`, there exists a local `C^∞` diffeomorphism `Ψ` onto a product neighborhood
`U₀ ×ˢ V₀` in `ker (dρ_{Z₀}) × hermitianSubmodule r` sending `Z₀` to `(0, 0)` that straightens
`shilovDefiningHermitian r s` to projection onto `hermitianSubmodule r` and identifies
`shilovBoundary r s ∩ O₀` with the slice `{Z ∈ O₀ | (Ψ Z).2 = 0}`. -/
theorem exists_shilovBoundary_submanifold_chart {r s : ℕ}
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    ∃ (O₀ : Set (Matrix (Fin r) (Fin s) ℂ))
      (U₀ : Set (LinearMap.ker
        (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
          Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r)))
      (V₀ : Set (hermitianSubmodule r))
      (Ψ : OpenPartialHomeomorph (Matrix (Fin r) (Fin s) ℂ)
        (LinearMap.ker
          (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
            Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r) × hermitianSubmodule r)),
      IsOpen O₀ ∧ Z₀ ∈ O₀ ∧
      IsOpen U₀ ∧ 0 ∈ U₀ ∧
      IsOpen V₀ ∧ 0 ∈ V₀ ∧
      Ψ.source = O₀ ∧ Ψ.target = U₀ ×ˢ V₀ ∧
      ContDiffOn ℝ ⊤ Ψ O₀ ∧ ContDiffOn ℝ ⊤ Ψ.symm (U₀ ×ˢ V₀) ∧
      Ψ Z₀ = (0, 0) ∧
      (∀ u ∈ U₀, ∀ v ∈ V₀, shilovDefiningHermitian r s (Ψ.symm (u, v)) = v) ∧
      shilovBoundary r s ∩ O₀ = {Z ∈ O₀ | (Ψ Z).2 = 0} := by
  obtain ⟨O₀, U₀, V₀, Ψ, hO₀, hZ₀O₀, -, hU₀, h0U₀, hV₀, h0V₀,
    hsrc, htgt, hcd, hcd_symm, hΨZ₀, hstr⟩ :=
    exists_submersion_chart isOpen_univ (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
      (contDiff_shilovDefiningHermitian r s).contDiffOn (mem_univ Z₀)
      (surjective_fderiv_shilovDefiningHermitian hZ₀)
  have hZ₀_zero : shilovDefiningHermitian r s Z₀ = 0 :=
    shilovDefiningHermitian_eq_zero_iff.mpr hZ₀
  have hstr0 : ∀ u ∈ U₀, ∀ v ∈ V₀, shilovDefiningHermitian r s (Ψ.symm (u, v)) = v := by
    intro u hu v hv
    rw [hstr u hu v hv, hZ₀_zero, zero_add]
  refine ⟨O₀, U₀, V₀, Ψ, hO₀, hZ₀O₀, hU₀, h0U₀, hV₀, h0V₀,
    hsrc, htgt, hcd, hcd_symm, hΨZ₀, hstr0, ?_⟩
  ext Z
  change (Z ∈ shilovBoundary r s ∧ Z ∈ O₀) ↔ (Z ∈ O₀ ∧ (Ψ Z).2 = 0)
  constructor
  · rintro ⟨hZS, hZO⟩
    refine ⟨hZO, ?_⟩
    have hmem_tgt : Ψ Z ∈ U₀ ×ˢ V₀ := htgt ▸ Ψ.map_source (hsrc.symm ▸ hZO)
    have hleft : Ψ.symm (Ψ Z) = Z := Ψ.left_inv (hsrc.symm ▸ hZO)
    have hv := hstr0 (Ψ Z).1 hmem_tgt.1 (Ψ Z).2 hmem_tgt.2
    rw [Prod.mk.eta, hleft] at hv
    exact hv.symm.trans (shilovDefiningHermitian_eq_zero_iff.mpr hZS)
  · rintro ⟨hZO, hv0⟩
    refine ⟨?_, hZO⟩
    have hmem_tgt : Ψ Z ∈ U₀ ×ˢ V₀ := htgt ▸ Ψ.map_source (hsrc.symm ▸ hZO)
    have hleft : Ψ.symm (Ψ Z) = Z := Ψ.left_inv (hsrc.symm ▸ hZO)
    have hv := hstr0 (Ψ Z).1 hmem_tgt.1 (Ψ Z).2 hmem_tgt.2
    rw [Prod.mk.eta, hleft] at hv
    exact shilovDefiningHermitian_eq_zero_iff.mp (hv.trans hv0)

/-- **Level-curve characterization of tangent vectors to `Matrix.shilovBoundary r s`.** At any
`Z₀ ∈ shilovBoundary r s`, a matrix `V` satisfies `V * Z₀ᴴ + Z₀ * Vᴴ = 0` (equivalently, belongs to
`ker (fderiv ℝ (shilovDefiningHermitian r s) Z₀)`) if and only if `V` is the velocity at `0` of a
local `C^∞` curve `γ : ℝ → Matrix (Fin r) (Fin s) ℂ` through `Z₀` lying in `shilovBoundary r s` near
`0`. -/
theorem mem_ker_fderiv_shilovDefiningHermitian_iff_exists_curve {r s : ℕ}
    {Z₀ V : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    V ∈ LinearMap.ker
        (fderiv ℝ (shilovDefiningHermitian r s) Z₀ :
          Matrix (Fin r) (Fin s) ℂ →ₗ[ℝ] hermitianSubmodule r) ↔
      ∃ γ : ℝ → Matrix (Fin r) (Fin s) ℂ, ContDiffAt ℝ ⊤ γ 0 ∧ γ 0 = Z₀ ∧
        (∀ᶠ t in 𝓝 0, γ t ∈ shilovBoundary r s) ∧ deriv γ 0 = V := by
  have hiff := mem_ker_fderiv_iff_exists_level_curve isOpen_univ
    (le_top : (1 : WithTop ℕ∞) ≤ ⊤) (contDiff_shilovDefiningHermitian r s).contDiffOn
    (mem_univ Z₀) (surjective_fderiv_shilovDefiningHermitian hZ₀) (v := V)
  have hZ₀_zero : shilovDefiningHermitian r s Z₀ = 0 :=
    shilovDefiningHermitian_eq_zero_iff.mpr hZ₀
  rw [hZ₀_zero, preimage_shilovDefiningHermitian_zero, inter_univ] at hiff
  exact hiff

end ShilovDefiningAndLevi

end Papers.arxiv_2609_06348
