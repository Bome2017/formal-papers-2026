module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Hannes Gernandt, Maria C.
   Honecker, Karl Worthmann, "Data informativity for feedback rectification of switched linear
   systems", arXiv:2607.19578, https://arxiv.org/abs/2607.19578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19578.Defs
import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Common Quadratic Lyapunov Functions and Exponential Stability

Formalization of Proposition `prop:lyapunov` (Section 2.1) and its complete proof via diagonal
scaling from Schmitz, Gernandt, Honecker, and Worthmann, *Data informativity for feedback
rectification of switched linear systems* (`arXiv:2607.19578v2`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_19578.posDef_map_re_inv_conjTranspose_mul_inv`,
  `dotProduct_map_re_inv_conjTranspose_mul_inv`,
  `dotProduct_map_re_inv_conjTranspose_mul_inv_eq_norm_sq`,
  `ofReal_quadLyapFun_map_re_inv_conjTranspose_mul_inv`: for invertible `M ∈ ℂ^{n × n}`,
  `Re(M⁻¹ᴴ M⁻¹)` is real positive definite and its quadratic form equals `‖M⁻¹ x‖₂²`.
- `Papers.arxiv_2607_19578.map_ofReal_map_re_inv_conjTranspose_mul_inv_eq_of_col_involution`:
  if `V ∈ ℂ^{n × n}` is invertible with conjugate-paired columns, then `V⁻¹ᴴ V⁻¹` is purely real.
- `Papers.arxiv_2607_19578.norm_diag_lt_one_of_spectralRadius_lt_one_of_isUpperTriangular`:
  diagonal entries of an upper-triangular conjugate of `A` have modulus `< 1` when `ρ(A) < 1`.
- `Papers.arxiv_2607_19578.diagScale`, `frobeniusNorm`: diagonal scaling `D_ε` and
  Frobenius norm contraction estimates.
- `Papers.arxiv_2607_19578.IsCQLF.isExponentiallyStable`,
  `IsExponentiallyStable.isAsymptoticallyStable`: a CQLF implies uniform exponential stability and
  asymptotic stability under arbitrary switching.
- `Papers.arxiv_2607_19578.exists_cqlf_of_simultaneous_upperTriangular`,
  `isExponentiallyStable_of_simultaneous_upperTriangular`,
  `isAsymptoticallyStable_of_simultaneous_upperTriangular`,
  `isCQLF_of_simultaneous_diagonal`, `isCQLF_of_simultaneous_diagonal_eq`: Proposition
  `prop:lyapunov` and its diagonal-case corollary.
-/

public section

namespace Papers.arxiv_2607_19578

open Filter Matrix

section MatrixHelpers

lemma isUnit_map_ofReal_iff {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} :
    IsUnit (A.map Complex.ofReal) ↔ IsUnit A := by
  have hmap : A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := by ext i j; simp
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hmap,
    ← Complex.ofRealHom.map_det]
  simp [isUnit_iff_ne_zero]

lemma inv_map_ofReal {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : IsUnit A) : (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  apply Matrix.inv_eq_right_inv
  have hmul : A.map Complex.ofReal * A⁻¹.map Complex.ofReal = (A * A⁻¹).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul, Matrix.mul_nonsing_inv A hAdet]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

lemma spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one {I : Type*} [Fintype I]
    {T : Matrix I I ℂ} :
    spectralRadius ℂ T < 1 ↔
      ∀ (μ : ℂ) (v : I → ℂ), v ≠ 0 → T *ᵥ v = μ • v → ‖μ‖ < 1 := by
  classical
  have hfin : (spectrum ℂ T).Finite := by
    have hsub : spectrum ℂ T ⊆ {μ : ℂ | μ ∈ T.charpoly.roots} := fun μ hμ ↦
      (Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
    exact T.charpoly.roots.toFinset.finite_toSet.subset fun μ hμ ↦ by
      simpa using hsub hμ
  have hqfin : (quasispectrum ℂ T).Finite :=
    (hfin.insert 0).subset fun k hk ↦ by
      rcases mem_quasispectrum_iff.mp hk with rfl | h
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ h
  rw [spectralRadius]
  have hiSup : (⨆ k ∈ quasispectrum ℂ T, (‖k‖₊ : ENNReal)) < 1 ↔
      ∀ μ ∈ spectrum ℂ T, (‖μ‖₊ : ENNReal) < 1 := by
    constructor
    · intro hlt μ hμ
      have hmq : μ ∈ quasispectrum ℂ T := mem_quasispectrum_iff.mpr (Or.inr hμ)
      exact lt_of_le_of_lt
        (le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ T) ↦ (‖k‖₊ : ENNReal)) μ hmq) hlt
    · intro hall
      rcases (quasispectrum ℂ T).eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · let s : Finset ℂ := hqfin.toFinset
        have hsne : s.Nonempty := by
          obtain ⟨μ, hμ⟩ := hne
          exact ⟨μ, hqfin.mem_toFinset.mpr hμ⟩
        obtain ⟨μ₀, hμ₀s, hmax⟩ := s.exists_max_image (fun μ ↦ (‖μ‖₊ : ENNReal)) hsne
        have hμ₀ : μ₀ ∈ quasispectrum ℂ T := hqfin.mem_toFinset.mp hμ₀s
        have hle : (⨆ k ∈ quasispectrum ℂ T, (‖k‖₊ : ENNReal)) ≤ (‖μ₀‖₊ : ENNReal) :=
          iSup₂_le fun μ hμ ↦ hmax μ (hqfin.mem_toFinset.mpr hμ)
        have hlt0 : (‖μ₀‖₊ : ENNReal) < 1 := by
          rcases mem_quasispectrum_iff.mp hμ₀ with rfl | hspec
          · simp
          · exact hall μ₀ hspec
        exact lt_of_le_of_lt hle hlt0
  rw [hiSup]
  constructor
  · intro hall μ v hv hTv
    have hmem : μ ∈ spectrum ℂ T := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hTv⟩
    simpa [ENNReal.coe_lt_one_iff, ← coe_nnNorm] using hall μ hmem
  · intro hall μ hμ
    obtain ⟨v, hv, hTv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hlt := hall μ v hv hTv
    simpa [ENNReal.coe_lt_one_iff, ← coe_nnNorm] using hlt

end MatrixHelpers

section HermitianRealPart

variable {n : ℕ}

private lemma map_ofReal_mulVec_comp (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Complex.ofReal ∘ (A *ᵥ x) = (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) := by
  ext i
  simp [Function.comp_apply, Matrix.mulVec, dotProduct]

private lemma star_comp_ofReal (x : Fin n → ℝ) :
    star (Complex.ofReal ∘ x) = Complex.ofReal ∘ x := by
  ext i
  simp [Function.comp_apply]

private lemma dotProduct_map_re_mulVec (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    dotProduct x ((H.map Complex.re) *ᵥ x) =
      Complex.re ((Complex.ofReal ∘ x) ⬝ᵥ (H *ᵥ (Complex.ofReal ∘ x))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Function.comp_apply, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]

private lemma complex_quad_conjTranspose_mul (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    star y ⬝ᵥ ((Mᴴ * M) *ᵥ y) =
      ((∑ i : Fin n, ‖(M *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

private lemma ofReal_comp_quad_conjTranspose_mul (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    (Complex.ofReal ∘ x) ⬝ᵥ ((Mᴴ * M) *ᵥ (Complex.ofReal ∘ x)) =
      ((∑ i : Fin n, ‖(M *ᵥ (Complex.ofReal ∘ x)) i‖ ^ 2 : ℝ) : ℂ) := by
  simpa [star_comp_ofReal] using complex_quad_conjTranspose_mul M (Complex.ofReal ∘ x)

/-- For any complex `n × n` matrix `M` and real vector `x`, the real quadratic form associated
with `Re(M⁻¹ᴴ M⁻¹)` equals the squared Euclidean norm `‖M⁻¹ x‖₂²`. -/
theorem dotProduct_map_re_inv_conjTranspose_mul_inv (M : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℝ) :
    dotProduct x (((M⁻¹ᴴ * M⁻¹).map Complex.re) *ᵥ x) =
      ∑ i : Fin n, ‖(M⁻¹ *ᵥ (Complex.ofReal ∘ x)) i‖ ^ 2 := by
  rw [dotProduct_map_re_mulVec, ofReal_comp_quad_conjTranspose_mul, Complex.ofReal_re]

/-- Equivalent form of `dotProduct_map_re_inv_conjTranspose_mul_inv` in terms of
`WithLp.toLp 2`. -/
theorem dotProduct_map_re_inv_conjTranspose_mul_inv_eq_norm_sq (M : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℝ) :
    dotProduct x (((M⁻¹ᴴ * M⁻¹).map Complex.re) *ᵥ x) =
      ‖WithLp.toLp 2 (M⁻¹ *ᵥ (Complex.ofReal ∘ x))‖ ^ 2 := by
  rw [dotProduct_map_re_inv_conjTranspose_mul_inv, PiLp.norm_sq_eq_of_L2]

/-- For any complex `n × n` matrix `M` and real vector `x`, the real quadratic Lyapunov function
`V(x) = (1/2) xᵀ Re(M⁻¹ᴴ M⁻¹) x` agrees with `(1/2) xᵀ M⁻¹ᴴ M⁻¹ x` inside `ℂ`. -/
theorem ofReal_quadLyapFun_map_re_inv_conjTranspose_mul_inv (M : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℝ) :
    ((quadLyapFun ((M⁻¹ᴴ * M⁻¹).map Complex.re) x : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.ofReal ∘ x) ⬝ᵥ ((M⁻¹ᴴ * M⁻¹) *ᵥ (Complex.ofReal ∘ x)) := by
  rw [quadLyapFun_def, dotProduct_map_re_inv_conjTranspose_mul_inv,
    ofReal_comp_quad_conjTranspose_mul]
  push_cast
  rfl

/-- For any invertible complex matrix `M`, the real part `Re(M⁻¹ᴴ M⁻¹)` is positive definite. -/
theorem posDef_map_re_inv_conjTranspose_mul_inv {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    ((M⁻¹ᴴ * M⁻¹).map Complex.re).PosDef := by
  have hsymm : ((M⁻¹ᴴ * M⁻¹).map Complex.re).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    have hH : (M⁻¹ᴴ * M⁻¹) j i = star ((M⁻¹ᴴ * M⁻¹) i j) := by
      have hHerm : (M⁻¹ᴴ * M⁻¹).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M⁻¹
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hHerm.eq j) i).symm
    rw [hH, RCLike.star_def, Complex.conj_re]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
  change 0 < dotProduct x (((M⁻¹ᴴ * M⁻¹).map Complex.re) *ᵥ x)
  rw [dotProduct_map_re_inv_conjTranspose_mul_inv]
  have hMx : M⁻¹ *ᵥ (Complex.ofReal ∘ x) ≠ 0 := by
    intro hzero
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM)
    have hxc : Complex.ofReal ∘ x = 0 := by
      calc
        Complex.ofReal ∘ x = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ (Complex.ofReal ∘ x) := by
          simp
        _ = (M * M⁻¹) *ᵥ (Complex.ofReal ∘ x) := by rw [hmul]
        _ = M *ᵥ (M⁻¹ *ᵥ (Complex.ofReal ∘ x)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    apply hx
    ext i
    exact Complex.ofReal_eq_zero.mp (congr_fun hxc i)
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (M⁻¹ *ᵥ (Complex.ofReal ∘ x)) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hMx (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- If an invertible complex matrix `V` has columns paired under complex conjugation by an
involution `π`, then `V⁻¹ᴴ V⁻¹` is already a purely real matrix. -/
theorem map_ofReal_map_re_inv_conjTranspose_mul_inv_eq_of_col_involution
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnit V)
    (hconj : ∃ π : Fin n → Fin n, (∀ i, π (π i) = i) ∧ (∀ i, V.col (π i) = star (V.col i))) :
    (((V⁻¹ᴴ * V⁻¹).map Complex.re).map Complex.ofReal) = V⁻¹ᴴ * V⁻¹ := by
  obtain ⟨π, hπ, hcol⟩ := hconj
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if π i = j then 1 else 0
  have hJJ : J * J = 1 := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp [hπ]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have hJH : Jᴴ = J := by
    ext i j
    simp only [J, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : π j = i ↔ π i = j := by
      constructor
      · intro h; rw [← h, hπ]
      · intro h; rw [← h, hπ]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  have hVJ : V * J = V.map (starRingEnd ℂ) := by
    ext r c
    have hrc : V r (π c) = star (V r c) := by
      simpa [Matrix.col_apply] using congr_fun (hcol c) r
    have hsum : (V * J) r c = V r (π c) := by
      simp only [J, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (π c)]
      · simp [hπ]
      · intro k _ hk
        have hne : π k ≠ c := by
          intro heq
          apply hk
          rw [← heq, hπ]
        simp [hne]
      · simp
    rw [hsum, hrc, Matrix.map_apply, RCLike.star_def]
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdetV
  have hinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdetV
  have hVstar_inv : V⁻¹.map (starRingEnd ℂ) * V.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hinvV, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv_star : V⁻¹.map (starRingEnd ℂ) = J * V⁻¹ := by
    calc
      V⁻¹.map (starRingEnd ℂ) = V⁻¹.map (starRingEnd ℂ) * (V * (J * J) * V⁻¹) := by
        rw [hJJ, Matrix.mul_one, hVinv, Matrix.mul_one]
      _ = (V⁻¹.map (starRingEnd ℂ) * (V * J)) * (J * V⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = (V⁻¹.map (starRingEnd ℂ) * V.map (starRingEnd ℂ)) * (J * V⁻¹) := by
        rw [hVJ]
      _ = J * V⁻¹ := by rw [hVstar_inv, Matrix.one_mul]
  have hconj_eq : (V⁻¹ᴴ * V⁻¹).map (starRingEnd ℂ) = V⁻¹ᴴ * V⁻¹ := by
    have hHstar : (V⁻¹ᴴ).map (starRingEnd ℂ) = (V⁻¹.map (starRingEnd ℂ))ᴴ := by
      ext i j
      simp [Matrix.map_apply, Matrix.conjTranspose_apply]
    rw [Matrix.map_mul, hHstar, hinv_star, Matrix.conjTranspose_mul, hJH]
    calc
      V⁻¹ᴴ * J * (J * V⁻¹) = V⁻¹ᴴ * (J * J) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V⁻¹ᴴ * V⁻¹ := by rw [hJJ, Matrix.mul_one]
  ext i j
  have hij : star ((V⁻¹ᴴ * V⁻¹) i j) = (V⁻¹ᴴ * V⁻¹) i j := by
    simpa [Matrix.map_apply, RCLike.star_def] using congr_fun (congr_fun hconj_eq i) j
  simp only [Matrix.map_apply]
  exact Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hij)

end HermitianRealPart

section UpperTriangularSpectrum

variable {n : ℕ}

/-- Every diagonal entry of an upper-triangular conjugate `T⁻¹ A T` is an eigenvalue of `A`. -/
theorem exists_eigenvector_of_isUpperTriangular_conj {A : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T)
    (hU : (T⁻¹ * A.map Complex.ofReal * T).IsUpperTriangular) (i : Fin n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (A.map Complex.ofReal) *ᵥ v = ((T⁻¹ * A.map Complex.ofReal * T) i i) • v := by
  set B : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  set U : Matrix (Fin n) (Fin n) ℂ := T⁻¹ * B * T
  set μ : ℂ := U i i
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdetT
  have hconj : T⁻¹ * (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - B) * T = μ • 1 - U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hTinvT]
  have htri : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - U).BlockTriangular id := by
    intro r c hcr
    have hne : r ≠ c := ne_of_gt hcr
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, hU hcr]
  have hdetU : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - U).det = 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [μ]
  have hdetB : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - B).det = 0 := by
    have h1 : T⁻¹.det * (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - B).det * T.det = 0 := by
      simpa [Matrix.det_mul] using (congr_arg Matrix.det hconj).trans hdetU
    have h2 : (T⁻¹.det * T.det) * (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - B).det = 0 := by
      linear_combination h1
    have h3 : T⁻¹.det * T.det = 1 := by rw [← Matrix.det_mul, hTinvT, Matrix.det_one]
    rw [h3, one_mul] at h2
    exact h2
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetB
  refine ⟨v, hv, ?_⟩
  have hsub : μ • v - B *ᵥ v = 0 := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv0
  exact (sub_eq_zero.mp hsub).symm

/-- If `ρ(A) < 1` and `T⁻¹ A T` is upper triangular, then every diagonal entry of `T⁻¹ A T` has
modulus strictly less than `1`. -/
theorem norm_diag_lt_one_of_spectralRadius_lt_one_of_isUpperTriangular
    {A : Matrix (Fin n) (Fin n) ℝ} (hρ : spectralRadius ℂ (A.map Complex.ofReal) < 1)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T)
    (hU : (T⁻¹ * A.map Complex.ofReal * T).IsUpperTriangular) (i : Fin n) :
    ‖(T⁻¹ * A.map Complex.ofReal * T) i i‖ < 1 := by
  obtain ⟨v, hv, hBv⟩ := exists_eigenvector_of_isUpperTriangular_conj hT hU i
  exact (spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mp hρ) _ v hv hBv

end UpperTriangularSpectrum

section DiagonalScaling

variable {n : ℕ}

/-- Diagonal scaling matrix `D_ε = diag(ε^0, ε^1, ..., ε^{n-1})` over `ℂ`. -/
def diagScale (ε : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k : Fin n ↦ ((ε : ℂ) ^ (k : ℕ))

theorem diagScale_def (ε : ℝ) :
    (diagScale ε : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal fun k : Fin n ↦ ((ε : ℂ) ^ (k : ℕ)) := by
  rw [diagScale]

@[simp]
lemma diagScale_apply (ε : ℝ) (i j : Fin n) :
    (diagScale ε : Matrix (Fin n) (Fin n) ℂ) i j =
      if i = j then ((ε : ℂ) ^ (i : ℕ)) else 0 := by
  simp [diagScale, Matrix.diagonal]

/-- For `ε ≠ 0`, `D_ε` is invertible. -/
theorem isUnit_diagScale {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (diagScale ε : Matrix (Fin n) (Fin n) ℂ) := by
  rw [diagScale_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε)

/-- Explicit formula for the inverse of `D_ε` when `ε ≠ 0`. -/
theorem inv_diagScale {ε : ℝ} (hε : ε ≠ 0) :
    (diagScale ε : Matrix (Fin n) (Fin n) ℂ)⁻¹ =
      Matrix.diagonal fun k : Fin n ↦ (((ε : ℂ) ^ (k : ℕ))⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagScale_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hne : (ε : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε)
    simp [hne]
  · simp [hij]

/-- Frobenius norm `‖M‖_F = (∑_{i, j} ‖M_{ij}‖^2)^{1/2}` of a complex `n × n` matrix. -/
noncomputable def frobeniusNorm (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2)

theorem frobeniusNorm_def (M : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusNorm M = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) := by
  rw [frobeniusNorm]

theorem frobeniusNorm_nonneg (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq (M : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusNorm M ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Euclidean operator norm bound by the Frobenius norm: `‖M y‖₂ ≤ ‖M‖_F ‖y‖₂`
(Cauchy–Schwarz). -/
theorem norm_toLp_mulVec_le_frobeniusNorm_mul (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    ‖WithLp.toLp 2 (M *ᵥ y)‖ ≤ frobeniusNorm M * ‖WithLp.toLp 2 y‖ := by
  have hsq : ‖WithLp.toLp 2 (M *ᵥ y)‖ ^ 2 ≤ (frobeniusNorm M * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : ‖(M *ᵥ y) i‖ ≤ ∑ j : Fin n, ‖M i j‖ * ‖y j‖ := by
      simpa [Matrix.mulVec, dotProduct, norm_mul] using
        norm_sum_le (Finset.univ : Finset (Fin n)) (fun j ↦ M i j * y j)
    have hcs : (∑ j : Fin n, ‖M i j‖ * ‖y j‖) ^ 2 ≤
        (∑ j : Fin n, ‖M i j‖ ^ 2) * (∑ j : Fin n, ‖y j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖y j‖)
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
  have hrhs : 0 ≤ frobeniusNorm M * ‖WithLp.toLp 2 y‖ :=
    mul_nonneg (frobeniusNorm_nonneg M) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ y))]

/-- Conjugation of a strictly upper-triangular matrix `N` by `D_ε` scales entry `(i, j)` by
`ε^{j - i}` for `i < j` and leaves all other entries zero. -/
theorem diagScale_inv_mul_strictUpper_mul_diagScale_apply
    {N : Matrix (Fin n) (Fin n) ℂ} (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    {ε : ℝ} (hε : ε ≠ 0) (i j : Fin n) :
    ((diagScale (n := n) ε)⁻¹ * N * diagScale (n := n) ε) i j =
      if i < j then ((ε : ℂ) ^ ((j : ℕ) - (i : ℕ))) * N i j else 0 := by
  rw [inv_diagScale hε, diagScale_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs with hij
  · have hle : (i : ℕ) ≤ (j : ℕ) := le_of_lt hij
    have hne : (ε : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε)
    have hpow : ((ε : ℂ) ^ (i : ℕ))⁻¹ * ((ε : ℂ) ^ (j : ℕ)) = (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
      have hadd : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := Nat.add_sub_cancel' hle
      calc
        ((ε : ℂ) ^ (i : ℕ))⁻¹ * ((ε : ℂ) ^ (j : ℕ)) =
            ((ε : ℂ) ^ (i : ℕ))⁻¹ * ((ε : ℂ) ^ ((i : ℕ) + ((j : ℕ) - (i : ℕ)))) := by rw [hadd]
        _ = (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
          rw [pow_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    calc
      ((ε : ℂ) ^ (i : ℕ))⁻¹ * N i j * (ε : ℂ) ^ (j : ℕ) =
          (((ε : ℂ) ^ (i : ℕ))⁻¹ * (ε : ℂ) ^ (j : ℕ)) * N i j := by ring
      _ = (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) * N i j := by rw [hpow]
  · rw [hN i j (not_lt.mp hij), mul_zero, zero_mul]

/-- For `ε ∈ (0, 1]` and strictly upper-triangular `N`, `‖D_ε⁻¹ N D_ε‖_F ≤ ε ‖N‖_F`. -/
theorem frobeniusNorm_diagScale_inv_mul_strictUpper_le
    {N : Matrix (Fin n) (Fin n) ℂ} (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    frobeniusNorm ((diagScale (n := n) ε)⁻¹ * N * diagScale (n := n) ε) ≤
      ε * frobeniusNorm N := by
  have hsq : frobeniusNorm ((diagScale (n := n) ε)⁻¹ * N * diagScale (n := n) ε) ^ 2 ≤
      (ε * frobeniusNorm N) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [diagScale_inv_mul_strictUpper_mul_diagScale_apply hN (ne_of_gt hε0) i j]
    split_ifs with hij
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε0)]
      have hge1 : 1 ≤ (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hij
      have hpow_le : ε ^ ((j : ℕ) - (i : ℕ)) ≤ ε := by
        simpa using pow_le_pow_of_le_one (le_of_lt hε0) hε1 hge1
      have hmul_le : ε ^ ((j : ℕ) - (i : ℕ)) * ‖N i j‖ ≤ ε * ‖N i j‖ :=
        mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      have hnn : 0 ≤ ε ^ ((j : ℕ) - (i : ℕ)) * ‖N i j‖ :=
        mul_nonneg (pow_nonneg (le_of_lt hε0) _) (norm_nonneg _)
      simpa [mul_pow] using pow_le_pow_left₀ hnn hmul_le 2
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrhs : 0 ≤ ε * frobeniusNorm N := mul_nonneg (le_of_lt hε0) (frobeniusNorm_nonneg N)
  nlinarith [frobeniusNorm_nonneg ((diagScale (n := n) ε)⁻¹ * N * diagScale (n := n) ε)]

private lemma diagScale_inv_mul_diagonal_mul_diagScale (d : Fin n → ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    (diagScale (n := n) ε)⁻¹ * Matrix.diagonal d * diagScale (n := n) ε = Matrix.diagonal d := by
  rw [inv_diagScale hε, diagScale_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hne : (ε : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε)
  calc
    ((ε : ℂ) ^ (i : ℕ))⁻¹ * d i * (ε : ℂ) ^ (i : ℕ) =
        (((ε : ℂ) ^ (i : ℕ))⁻¹ * (ε : ℂ) ^ (i : ℕ)) * d i := by ring
    _ = d i := by rw [inv_mul_cancel₀ hne, one_mul]

private lemma norm_toLp_diagonal_mulVec_le {d : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i : Fin n, ‖d i‖ ≤ r) (y : Fin n → ℂ) :
    ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ y)‖ ≤ r * ‖WithLp.toLp 2 y‖ := by
  have hsq : ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ y)‖ ^ 2 ≤ (r * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  have hrhs : 0 ≤ r * ‖WithLp.toLp 2 y‖ := mul_nonneg hr (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.diagonal d *ᵥ y))]

/-- If an invertible similarity `S` contracts every mode `S⁻¹ A_q S` uniformly in the complex
Euclidean norm with factor `α ∈ [0, 1)`, then `Re(S⁻¹ᴴ S⁻¹)` is a CQLF for `{A_q}`. -/
theorem isCQLF_of_contraction_conj {Q : Type*} {A : Q → Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontract : ∀ (q : Q) (y : Fin n → ℂ),
      ‖WithLp.toLp 2 ((S⁻¹ * (A q).map Complex.ofReal * S) *ᵥ y)‖ ≤ α * ‖WithLp.toLp 2 y‖) :
    IsCQLF A ((S⁻¹ᴴ * S⁻¹).map Complex.re) := by
  set P : Matrix (Fin n) (Fin n) ℝ := (S⁻¹ᴴ * S⁻¹).map Complex.re
  have hP : P.PosDef := posDef_map_re_inv_conjTranspose_mul_inv hS
  rw [isCQLF_iff_forall_mode]
  refine ⟨hP, ?_⟩
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdetS
  have hstep : ∀ (q : Q) (x : Fin n → ℝ),
      quadLyapFun P (A q *ᵥ x) ≤ α ^ 2 * quadLyapFun P x := by
    intro q x
    set y : Fin n → ℂ := S⁻¹ *ᵥ (Complex.ofReal ∘ x)
    have hAy : S⁻¹ *ᵥ (Complex.ofReal ∘ (A q *ᵥ x)) =
        (S⁻¹ * (A q).map Complex.ofReal * S) *ᵥ y := by
      rw [map_ofReal_mulVec_comp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc, hSSinv, Matrix.mul_one]
    rw [quadLyapFun_def, quadLyapFun_def, dotProduct_map_re_inv_conjTranspose_mul_inv_eq_norm_sq,
      dotProduct_map_re_inv_conjTranspose_mul_inv_eq_norm_sq, hAy]
    have hnorm := hcontract q y
    have hsq : ‖WithLp.toLp 2 ((S⁻¹ * (A q).map Complex.ofReal * S) *ᵥ y)‖ ^ 2 ≤
        (α * ‖WithLp.toLp 2 y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [mul_pow α ‖WithLp.toLp 2 y‖ 2]
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun q x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, Matrix.mulVec_zero, quadLyapFun_zero, euclidNormSq_zero]
    norm_num
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hSymm : P.IsSymm := hP.isHermitian.isSymm
    have hmin_pos : 0 < hSymm.minEigenvalue := hP.isSymm_minEigenvalue_pos
    have h1sub : 0 < 1 - α ^ 2 := by nlinarith
    refine ⟨(1 - α ^ 2) * (hSymm.minEigenvalue / 2), by positivity, fun q x ↦ ?_⟩
    have hlb : hSymm.minEigenvalue * euclidNormSq x ≤ dotProduct x (P *ᵥ x) := by
      rw [euclidNormSq_eq_dotProduct]
      exact hSymm.minEigenvalue_mul_dotProduct_le x
    have hVlb : (hSymm.minEigenvalue / 2) * euclidNormSq x ≤ quadLyapFun P x := by
      rw [quadLyapFun_def]
      linarith
    have hdec := hstep q x
    nlinarith

end DiagonalScaling

section Stability

variable {Q : Type*} {n : ℕ}

/-- Existence of a common quadratic Lyapunov function implies uniform exponential stability under
arbitrary switching (Proposition `prop:lyapunov`). -/
theorem IsCQLF.isExponentiallyStable {A : Q → Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsCQLF A P) : IsExponentiallyStable A := by
  rw [isCQLF_iff_forall_mode] at hP
  obtain ⟨hPdef, α, hα, hdec⟩ := hP
  rw [isExponentiallyStable_def]
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1 / 2, zero_le_one, by norm_num, by norm_num, fun σ x₀ k ↦ ?_⟩
    have h0 : switchedTraj A σ x₀ k = 0 := Subsingleton.elim _ 0
    have hnorm0 : ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ = 0 := by
      rw [h0]
      simp
    rw [hnorm0]
    positivity
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hSymm : P.IsSymm := hPdef.isHermitian.isSymm
    set lmin : ℝ := hSymm.minEigenvalue
    set lmax : ℝ := hSymm.maxEigenvalue
    have hlmin : 0 < lmin := hPdef.isSymm_minEigenvalue_pos
    have hlmax : 0 < lmax := hPdef.maxEigenvalue_pos
    have hV_lo : ∀ x : Fin n → ℝ, (lmin / 2) * euclidNormSq x ≤ quadLyapFun P x := by
      intro x
      rw [quadLyapFun_def, euclidNormSq_eq_dotProduct]
      linarith [hSymm.minEigenvalue_mul_dotProduct_le x]
    have hV_hi : ∀ x : Fin n → ℝ, quadLyapFun P x ≤ (lmax / 2) * euclidNormSq x := by
      intro x
      rw [quadLyapFun_def, euclidNormSq_eq_dotProduct]
      linarith [hSymm.dotProduct_mulVec_le_maxEigenvalue_mul x]
    have hV_nonneg : ∀ x : Fin n → ℝ, 0 ≤ quadLyapFun P x := fun x ↦
      le_trans (mul_nonneg (by positivity) (euclidNormSq_nonneg x)) (hV_lo x)
    set ρ : ℝ := max 0 (1 - 2 * α / lmax)
    have hρ0 : 0 ≤ ρ := le_max_left _ _
    have hρ1 : ρ < 1 := by
      refine max_lt zero_lt_one ?_
      have : 0 < 2 * α / lmax := by positivity
      linarith
    have hV_step : ∀ (q : Q) (x : Fin n → ℝ),
        quadLyapFun P (A q *ᵥ x) ≤ ρ * quadLyapFun P x := by
      intro q x
      have h1 : quadLyapFun P (A q *ᵥ x) ≤ quadLyapFun P x - α * euclidNormSq x := by
        linarith [hdec q x]
      have h2 : (2 / lmax) * quadLyapFun P x ≤ euclidNormSq x := by
        have hx := hV_hi x
        have hinv : 0 < 2 / lmax := by positivity
        calc
          (2 / lmax) * quadLyapFun P x ≤ (2 / lmax) * ((lmax / 2) * euclidNormSq x) :=
            mul_le_mul_of_nonneg_left hx (le_of_lt hinv)
          _ = euclidNormSq x := by field_simp
      have h3 : quadLyapFun P (A q *ᵥ x) ≤ (1 - 2 * α / lmax) * quadLyapFun P x := by
        have hαmul : α * ((2 / lmax) * quadLyapFun P x) ≤ α * euclidNormSq x :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hα)
        have heq : quadLyapFun P x - α * ((2 / lmax) * quadLyapFun P x) =
            (1 - 2 * α / lmax) * quadLyapFun P x := by ring
        linarith
      exact le_trans h3 (mul_le_mul_of_nonneg_right (le_max_right _ _) (hV_nonneg x))
    have hV_iter : ∀ (σ : ℕ → Q) (x₀ : Fin n → ℝ) (k : ℕ),
        quadLyapFun P (switchedTraj A σ x₀ k) ≤ ρ ^ k * quadLyapFun P x₀ := by
      intro σ x₀ k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [switchedTraj_succ, pow_succ']
        calc
          quadLyapFun P (A (σ k) *ᵥ switchedTraj A σ x₀ k) ≤
              ρ * quadLyapFun P (switchedTraj A σ x₀ k) := hV_step (σ k) _
          _ ≤ ρ * (ρ ^ k * quadLyapFun P x₀) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ * ρ ^ k * quadLyapFun P x₀ := by ring
    set γ : ℝ := max (Real.sqrt ρ) (1 / 2)
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hγ_lt : γ < 1 := by
      refine max_lt ?_ (by norm_num)
      calc
        Real.sqrt ρ < Real.sqrt 1 := Real.sqrt_lt_sqrt hρ0 hρ1
        _ = 1 := Real.sqrt_one
    refine ⟨Real.sqrt (lmax / lmin), γ,
      Real.sqrt_nonneg (lmax / lmin), hγ_pos, hγ_lt, fun σ x₀ k ↦ ?_⟩
    have hbound : (lmin / 2) * ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ^ 2 ≤
          ρ ^ k * ((lmax / 2) * ‖WithLp.toLp 2 x₀‖ ^ 2) := by
      rw [← euclidNormSq_eq_norm_sq_toLp, ← euclidNormSq_eq_norm_sq_toLp]
      calc
        (lmin / 2) * euclidNormSq (switchedTraj A σ x₀ k) ≤
            quadLyapFun P (switchedTraj A σ x₀ k) := hV_lo _
        _ ≤ ρ ^ k * quadLyapFun P x₀ := hV_iter σ x₀ k
        _ ≤ ρ ^ k * ((lmax / 2) * euclidNormSq x₀) :=
          mul_le_mul_of_nonneg_left (hV_hi x₀) (pow_nonneg hρ0 k)
    have hsq : ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ^ 2 ≤
        (Real.sqrt (lmax / lmin) * Real.sqrt ρ ^ k * ‖WithLp.toLp 2 x₀‖) ^ 2 := by
      have hCsq : Real.sqrt (lmax / lmin) ^ 2 = lmax / lmin :=
        Real.sq_sqrt (le_of_lt (div_pos hlmax hlmin))
      have hγsq : (Real.sqrt ρ ^ k) ^ 2 = ρ ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hρ0]
      rw [mul_pow, mul_pow, hCsq, hγsq]
      have hdiv : ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ^ 2 ≤
          (lmax / lmin) * ρ ^ k * ‖WithLp.toLp 2 x₀‖ ^ 2 := by
        have hlmin2 : 0 < lmin / 2 := by positivity
        rw [← mul_le_mul_iff_right₀ hlmin2]
        have hcalc : (lmax / lmin) * ρ ^ k * ‖WithLp.toLp 2 x₀‖ ^ 2 * (lmin / 2) =
            ρ ^ k * ((lmax / 2) * ‖WithLp.toLp 2 x₀‖ ^ 2) := by
          field_simp
        linarith
      exact hdiv
    have hrhs_sqrt : 0 ≤ Real.sqrt (lmax / lmin) * Real.sqrt ρ ^ k * ‖WithLp.toLp 2 x₀‖ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) k))
        (norm_nonneg _)
    have hle_sqrt : ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ ≤
        Real.sqrt (lmax / lmin) * Real.sqrt ρ ^ k * ‖WithLp.toLp 2 x₀‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (switchedTraj A σ x₀ k))]
    have hpow_le : Real.sqrt ρ ^ k ≤ γ ^ k :=
      pow_le_pow_left₀ (Real.sqrt_nonneg ρ) (le_max_left _ _) k
    exact le_trans hle_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)) (norm_nonneg _))

/-- Uniform exponential stability implies asymptotic stability under arbitrary switching. -/
theorem IsExponentiallyStable.isAsymptoticallyStable {A : Q → Matrix (Fin n) (Fin n) ℝ}
    (h : IsExponentiallyStable A) : IsAsymptoticallyStable A := by
  rw [isExponentiallyStable_def] at h
  obtain ⟨C, γ, _, hγ0, hγ1, hbound⟩ := h
  rw [isAsymptoticallyStable_def]
  intro σ x₀
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun k : ℕ ↦ C * γ ^ k * ‖WithLp.toLp 2 x₀‖) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ γ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1
    simpa using (hpow.const_mul C).mul_const ‖WithLp.toLp 2 x₀‖
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hupper
  have hpi : ‖switchedTraj A σ x₀ k‖ ≤ ‖WithLp.toLp 2 (switchedTraj A σ x₀ k)‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 (switchedTraj A σ x₀ k)) i
  exact le_trans hpi (hbound σ x₀ k)

end Stability

section PropLyapunov

variable {Q : Type*} {n : ℕ}

private lemma exists_uniform_norm_lt_one {Q : Type*} [Finite Q] {n : ℕ}
    (f : Q → Fin n → ℂ) (hf : ∀ q i, ‖f q i‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (q : Q) (i : Fin n), ‖f q i‖ ≤ r := by
  have : Fintype Q := Fintype.ofFinite Q
  by_cases hne : (Finset.univ : Finset (Q × Fin n)).Nonempty
  · refine ⟨(Finset.univ : Finset (Q × Fin n)).sup' hne (fun p ↦ ‖f p.1 p.2‖), ?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hne
      exact le_trans (norm_nonneg _)
        (Finset.le_sup' (f := fun p : Q × Fin n ↦ ‖f p.1 p.2‖) hp)
    · exact (Finset.sup'_lt_iff hne).mpr fun p _ ↦ hf p.1 p.2
    · intro q i
      exact Finset.le_sup' (f := fun p : Q × Fin n ↦ ‖f p.1 p.2‖) (Finset.mem_univ (q, i))
  · refine ⟨0, le_refl 0, zero_lt_one, fun q i ↦ ?_⟩
    exact absurd ⟨(q, i), Finset.mem_univ _⟩ hne

/-- **Proposition `prop:lyapunov` (upper-triangular case)**: if `ρ(A_q) < 1` for all `q ∈ Q` and
there is an invertible complex matrix `T` such that `T⁻¹ A_q T` is upper triangular for all
`q ∈ Q`, then the homogeneous switched system admits a common quadratic Lyapunov function. -/
theorem exists_cqlf_of_simultaneous_upperTriangular [Finite Q]
    {A : Q → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ∀ q, spectralRadius ℂ ((A q).map Complex.ofReal) < 1)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T)
    (hU : ∀ q, (T⁻¹ * (A q).map Complex.ofReal * T).IsUpperTriangular) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsCQLF A P := by
  have : Fintype Q := Fintype.ofFinite Q
  set U : Q → Matrix (Fin n) (Fin n) ℂ := fun q ↦ T⁻¹ * (A q).map Complex.ofReal * T
  set Lam : Q → Matrix (Fin n) (Fin n) ℂ := fun q ↦ Matrix.diagonal fun i ↦ U q i i
  set N : Q → Matrix (Fin n) (Fin n) ℂ := fun q ↦ U q - Lam q
  have hN_strict : ∀ q (i j : Fin n), j ≤ i → N q i j = 0 := by
    intro q i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [N, Lam]
    · have hne : i ≠ j := ne_of_gt hlt
      simp only [N, Lam, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne, sub_zero]
      exact hU q hlt
  have hdiag_lt : ∀ (q : Q) (i : Fin n), ‖U q i i‖ < 1 := fun q i ↦
    norm_diag_lt_one_of_spectralRadius_lt_one_of_isUpperTriangular (hρ q) hT (hU q) i
  obtain ⟨r, hr0, hr1, hr_bound⟩ := exists_uniform_norm_lt_one (fun q i ↦ U q i i) hdiag_lt
  obtain ⟨c, hc0, hc_bound⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ q : Q, frobeniusNorm (N q) ≤ c := by
    by_cases hne : (Finset.univ : Finset Q).Nonempty
    · refine ⟨(Finset.univ : Finset Q).sup' hne (fun q ↦ frobeniusNorm (N q)), ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hne
        exact le_trans (frobeniusNorm_nonneg (N q))
          (Finset.le_sup' (f := fun q : Q ↦ frobeniusNorm (N q)) hq)
      · intro q
        exact Finset.le_sup' (f := fun q : Q ↦ frobeniusNorm (N q)) (Finset.mem_univ q)
    · refine ⟨0, le_refl 0, fun q ↦ ?_⟩
      exact absurd ⟨q, Finset.mem_univ _⟩ hne
  set ε : ℝ := min 1 ((1 - r) / (2 * (c + 1)))
  have hε0 : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_ne : ε ≠ 0 := ne_of_gt hε0
  set α : ℝ := r + ε * c
  have hα0 : 0 ≤ α := add_nonneg hr0 (mul_nonneg (le_of_lt hε0) hc0)
  have hα1 : α < 1 := by
    have hε_le : ε ≤ (1 - r) / (2 * (c + 1)) := min_le_right _ _
    have hmul : ε * c ≤ (1 - r) / 2 := by
      have h1 : ε * c ≤ ((1 - r) / (2 * (c + 1))) * c := mul_le_mul_of_nonneg_right hε_le hc0
      have h2 : ((1 - r) / (2 * (c + 1))) * c ≤ ((1 - r) / (2 * (c + 1))) * (c + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : ((1 - r) / (2 * (c + 1))) * (c + 1) = (1 - r) / 2 := by
        have hc1 : c + 1 ≠ 0 := by linarith
        field_simp
      linarith
    linarith
  set S : Matrix (Fin n) (Fin n) ℂ := T * diagScale ε
  have hD : IsUnit (diagScale ε : Matrix (Fin n) (Fin n) ℂ) := isUnit_diagScale hε_ne
  have hS : IsUnit S := hT.mul hD
  have hSinv : S⁻¹ = (diagScale ε)⁻¹ * T⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    have hdetD : IsUnit (diagScale ε : Matrix (Fin n) (Fin n) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hD
    calc
      (T * diagScale ε) * ((diagScale ε)⁻¹ * T⁻¹) =
          T * (diagScale ε * (diagScale ε)⁻¹) * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * 1 * T⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdetD]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetT]
  refine ⟨(S⁻¹ᴴ * S⁻¹).map Complex.re, isCQLF_of_contraction_conj hS hα0 hα1 fun q y ↦ ?_⟩
  have hconj : S⁻¹ * (A q).map Complex.ofReal * S =
      Lam q + (diagScale ε)⁻¹ * N q * diagScale ε := by
    calc
      S⁻¹ * (A q).map Complex.ofReal * S =
          (diagScale ε)⁻¹ * U q * diagScale ε := by
        simp only [S, U, hSinv, Matrix.mul_assoc]
      _ = (diagScale ε)⁻¹ * (Lam q + N q) * diagScale ε := by
        simp [N]
      _ = (diagScale ε)⁻¹ * Lam q * diagScale ε + (diagScale ε)⁻¹ * N q * diagScale ε := by
        rw [Matrix.mul_add, Matrix.add_mul]
      _ = Lam q + (diagScale ε)⁻¹ * N q * diagScale ε := by
        rw [diagScale_inv_mul_diagonal_mul_diagScale _ hε_ne]
  rw [hconj, Matrix.add_mulVec, WithLp.toLp_add]
  have hLam_norm : ‖WithLp.toLp 2 (Lam q *ᵥ y)‖ ≤ r * ‖WithLp.toLp 2 y‖ :=
    norm_toLp_diagonal_mulVec_le hr0 (hr_bound q) y
  have hN_norm : ‖WithLp.toLp 2 (((diagScale ε)⁻¹ * N q * diagScale ε) *ᵥ y)‖ ≤
      ε * c * ‖WithLp.toLp 2 y‖ := by
    calc
      ‖WithLp.toLp 2 (((diagScale ε)⁻¹ * N q * diagScale ε) *ᵥ y)‖ ≤
          frobeniusNorm ((diagScale ε)⁻¹ * N q * diagScale ε) * ‖WithLp.toLp 2 y‖ :=
        norm_toLp_mulVec_le_frobeniusNorm_mul _ y
      _ ≤ (ε * frobeniusNorm (N q)) * ‖WithLp.toLp 2 y‖ :=
        mul_le_mul_of_nonneg_right
          (frobeniusNorm_diagScale_inv_mul_strictUpper_le (hN_strict q) hε0 hε1) (norm_nonneg _)
      _ ≤ (ε * c) * ‖WithLp.toLp 2 y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc_bound q) (le_of_lt hε0)) (norm_nonneg _)
  calc
    ‖WithLp.toLp 2 (Lam q *ᵥ y) + WithLp.toLp 2 (((diagScale ε)⁻¹ * N q * diagScale ε) *ᵥ y)‖ ≤
        ‖WithLp.toLp 2 (Lam q *ᵥ y)‖ +
          ‖WithLp.toLp 2 (((diagScale ε)⁻¹ * N q * diagScale ε) *ᵥ y)‖ :=
      norm_add_le _ _
    _ ≤ r * ‖WithLp.toLp 2 y‖ + ε * c * ‖WithLp.toLp 2 y‖ := add_le_add hLam_norm hN_norm
    _ = α * ‖WithLp.toLp 2 y‖ := by ring

/-- **Proposition `prop:lyapunov` (exponential stability)**: simultaneous upper-triangularizability
with `ρ(A_q) < 1` for all `q ∈ Q` implies uniform exponential stability under arbitrary
switching. -/
theorem isExponentiallyStable_of_simultaneous_upperTriangular [Finite Q]
    {A : Q → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ∀ q, spectralRadius ℂ ((A q).map Complex.ofReal) < 1)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T)
    (hU : ∀ q, (T⁻¹ * (A q).map Complex.ofReal * T).IsUpperTriangular) :
    IsExponentiallyStable A := by
  obtain ⟨P, hP⟩ := exists_cqlf_of_simultaneous_upperTriangular hρ hT hU
  exact hP.isExponentiallyStable

/-- **Proposition `prop:lyapunov` (asymptotic stability)**: simultaneous upper-triangularizability
with `ρ(A_q) < 1` for all `q ∈ Q` implies asymptotic stability under arbitrary switching. -/
theorem isAsymptoticallyStable_of_simultaneous_upperTriangular [Finite Q]
    {A : Q → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ∀ q, spectralRadius ℂ ((A q).map Complex.ofReal) < 1)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T)
    (hU : ∀ q, (T⁻¹ * (A q).map Complex.ofReal * T).IsUpperTriangular) :
    IsAsymptoticallyStable A :=
  (isExponentiallyStable_of_simultaneous_upperTriangular hρ hT hU).isAsymptoticallyStable

/-- **Convenience corollary for explicit simultaneous diagonalization**: if
`T⁻¹ A_q T = diag(λ_q)` with `‖λ_q(i)‖ < 1` for all `q` and `i`, then `Re(T⁻¹ᴴ T⁻¹)` is a CQLF
whose quadratic form agrees with `(1/2) xᵀ T⁻¹ᴴ T⁻¹ x` on `ℝ^n`. -/
theorem isCQLF_of_simultaneous_diagonal_eq [Finite Q]
    {A : Q → Matrix (Fin n) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℂ}
    {lam : Q → Fin n → ℂ} (hT : IsUnit T)
    (hdiag : ∀ q, T⁻¹ * (A q).map Complex.ofReal * T = Matrix.diagonal (lam q))
    (hlam : ∀ q i, ‖lam q i‖ < 1) :
    IsCQLF A ((T⁻¹ᴴ * T⁻¹).map Complex.re) ∧
      ∀ x : Fin n → ℝ,
        ((quadLyapFun ((T⁻¹ᴴ * T⁻¹).map Complex.re) x : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (Complex.ofReal ∘ x) ⬝ᵥ ((T⁻¹ᴴ * T⁻¹) *ᵥ (Complex.ofReal ∘ x)) := by
  obtain ⟨r, hr0, hr1, hr_bound⟩ := exists_uniform_norm_lt_one lam hlam
  refine ⟨isCQLF_of_contraction_conj hT hr0 hr1 fun q y ↦ ?_,
    ofReal_quadLyapFun_map_re_inv_conjTranspose_mul_inv T⟩
  rw [hdiag q]
  exact norm_toLp_diagonal_mulVec_le hr0 (hr_bound q) y

/-- **Proposition `prop:lyapunov` (diagonal case)**: if `ρ(A_q) < 1` and `T⁻¹ A_q T` is diagonal
for all `q ∈ Q`, then `V(x) = (1/2) xᵀ Re(T⁻¹ᴴ T⁻¹) x = (1/2) xᵀ T⁻¹ᴴ T⁻¹ x` is a CQLF for the
homogeneous switched system. -/
theorem isCQLF_of_simultaneous_diagonal [Finite Q]
    {A : Q → Matrix (Fin n) (Fin n) ℝ}
    (hρ : ∀ q, spectralRadius ℂ ((A q).map Complex.ofReal) < 1)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T)
    (hD : ∀ q, (T⁻¹ * (A q).map Complex.ofReal * T).IsDiag) :
    IsCQLF A ((T⁻¹ᴴ * T⁻¹).map Complex.re) ∧
      ∀ x : Fin n → ℝ,
        ((quadLyapFun ((T⁻¹ᴴ * T⁻¹).map Complex.re) x : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (Complex.ofReal ∘ x) ⬝ᵥ ((T⁻¹ᴴ * T⁻¹) *ᵥ (Complex.ofReal ∘ x)) := by
  refine isCQLF_of_simultaneous_diagonal_eq hT
    (lam := fun q i ↦ (T⁻¹ * (A q).map Complex.ofReal * T) i i) ?_ ?_
  · intro q
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, hD q hij]
  · intro q i
    exact norm_diag_lt_one_of_spectralRadius_lt_one_of_isUpperTriangular (hρ q) hT
      (fun _ _ hij ↦ hD q (ne_of_gt hij)) i

end PropLyapunov

end Papers.arxiv_2607_19578
