module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "What R₀ Deletes:
Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number",
arXiv:2607.03979 (v1), https://arxiv.org/abs/2607.03979. Original paper copyright (c) 2026
Fabio Sanchez, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Epidemic Eigenstructure, Non-Normality, and Source–Burden Misalignment

Foundational definitions and structural theorems for structured next-generation transmission
operators, formalizing Sections 1, 2, 3, and 7 of Fabio Sanchez, *What $R_0$ Deletes:
Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number*
(`arXiv:2607.03979v1`).

## Main declarations

* Basic reproduction number (`basicReproductionNumber`): spectral radius $R_0 = \rho(K)$ of a real
  next-generation matrix $K$, with positivity, transpose invariance, nonnegative scaling, entrywise
  monotonicity, and diagonal evaluation (`basicReproductionNumber_diagonal`).
* Conceptual transmission decomposition (`nextGenMatrix`, `susceptibilityNextGen`): operators
  $K = Q C D$ and $K = Q C$, Gram identities (`nextGenMatrix_mul_transpose`,
  `transpose_mul_nextGenMatrix`), diagonal symmetrization, real characteristic spectrum, and exact
  normality characterizations (`isStarNormal_nextGenMatrix_iff_isSymm`,
  `isStarNormal_nextGenMatrix_iff_exists_pos_smul`,
  `isStarNormal_susceptibilityNextGen_iff_forall_eq`,
  `isStarNormal_susceptibilityNextGen_iff_scalar`), plus the proportional-profile counterexample
  (`proportionalProfileContact`, `proportionalProfileVec`).
* Burden and source eigenvectors, condition number, and misalignment angle (`vecNorm`, `burdenVec`,
  `sourceVec`, `eigConditionNumber`, `sourceBurdenAngle`, `operatorConditionNumber`,
  `operatorAngle`), together with explicit `Fin 2` irreducible next-generation operators sharing
  $R_0$ while separating $\kappa = 1$ ($\theta = 0$) from $\kappa > 1$ ($\theta > 0$)
  (`exists_equal_basicReproductionNumber_lt_conditionNumber`).
* Two-sided monotonicity and non-multiplicativity of $R_0$
  (`le_basicReproductionNumber_nextGenMatrix`, `basicReproductionNumber_nextGenMatrix_le`,
  `basicReproductionNumber_nextGenMatrix_bounds`, `basicReproductionNumber_nonMult_nextGen_ne_mul`,
  `basicReproductionNumber_nonMult_susceptibility_ne_mul`).

## Source correspondence

* Section 1, Eq. (1): `basicReproductionNumber` and spectral-radius bridge lemmas.
* Section 2 (`\label{sec:nonnormal}`), Eqs. (2)–(3): `nextGenMatrix`, `susceptibilityNextGen`,
  `nextGenMatrix_mul_transpose`, `transpose_mul_nextGenMatrix`,
  `isStarNormal_nextGenMatrix_iff_exists_pos_smul`,
  `isStarNormal_susceptibilityNextGen_iff_scalar`.
* Section 3 (`\label{sec:equity}`), Eq. (4) and Table 1 (`\label{tab:defs}`): `vecNorm`,
  `burdenVec`, `sourceVec`, `eigConditionNumber`, `sourceBurdenAngle`, `operatorConditionNumber`,
  `operatorAngle`, `exists_equal_basicReproductionNumber_lt_conditionNumber`.
* Section 7, Eq. (9): `le_basicReproductionNumber_nextGenMatrix`,
  `basicReproductionNumber_nextGenMatrix_le`, `basicReproductionNumber_nextGenMatrix_bounds`,
  `basicReproductionNumber_nonMult_nextGen_ne_mul`,
  `basicReproductionNumber_nonMult_susceptibility_ne_mul`.

## Formalization notes

* Section 2 (`\label{sec:nonnormal}`): for symmetric irreducible $C$ and positive diagonal profiles
  $q, d > 0$, $K = Q C D$ is normal iff $q = c \cdot d$ for some $c > 0$
  (`isStarNormal_nextGenMatrix_iff_exists_pos_smul`, matching the Section 4 remark on $D \propto Q$)
  rather than requiring $Q$ and $D$ individually to be scalar multiples of the identity
  (`isStarNormal_nextGenMatrix_proportionalProfile`,
  `not_exists_diagonal_proportionalProfileVec_eq_smul_one`). Scalar profiles hold when $D = I$
  (`isStarNormal_susceptibilityNextGen_iff_scalar`).
-/

public section

open Polynomial
open scoped Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_03979.EpidemicEigenstructure

/-! ### 1. Basic reproduction number $R_0 = \rho(K)$ -/

section BasicReproductionNumber
variable {n : Type*} [Fintype n]

/-- The basic reproduction number $R_0 = \rho(K)$ of a real next-generation matrix `K`. -/
noncomputable def basicReproductionNumber (K : Matrix n n ℝ) : ℝ := Matrix.perronRoot K
/-- Definitional unfolding of `basicReproductionNumber` as `Matrix.perronRoot`. -/
theorem basicReproductionNumber_def (K : Matrix n n ℝ) :
    basicReproductionNumber K = Matrix.perronRoot K := by rfl
/-- The basic reproduction number of any real square matrix is nonnegative. -/
@[simp, grind .] theorem basicReproductionNumber_nonneg (K : Matrix n n ℝ) :
    0 ≤ basicReproductionNumber K := Matrix.perronRoot_nonneg K
/-- On a nonempty finite type, `0 < basicReproductionNumber K` for irreducible `K`. -/
theorem basicReproductionNumber_pos_of_isIrreducible [Nonempty n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) : 0 < basicReproductionNumber K :=
  Matrix.perronRoot_pos_of_isIrreducible hK
/-- Complex spectral radius identity for `basicReproductionNumber K`. -/
theorem spectralRadius_eq_ofReal_basicReproductionNumber (K : Matrix n n ℝ) :
    spectralRadius ℂ (K.map Complex.ofReal) = ENNReal.ofReal (basicReproductionNumber K) := by
  rw [basicReproductionNumber_def, Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
/-- Positive right eigenvector characterization of `basicReproductionNumber K`. -/
theorem basicReproductionNumber_eq_of_isIrreducible_mulVec [Nonempty n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) {r : ℝ} (hr : 0 ≤ r) {u : n → ℝ} (hu : ∀ i, 0 < u i)
    (hKu : K *ᵥ u = r • u) : basicReproductionNumber K = r := by
  rw [basicReproductionNumber_def]; exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hK hr hu hKu
/-- Transpose invariance of `basicReproductionNumber`. -/
@[simp, grind =] theorem basicReproductionNumber_transpose (K : Matrix n n ℝ) :
    basicReproductionNumber Kᵀ = basicReproductionNumber K := by
  rw [basicReproductionNumber_def, basicReproductionNumber_def, Matrix.perronRoot_transpose]
private lemma spectralRadius_zero_matrix : spectralRadius ℂ (0 : Matrix n n ℂ) = 0 := by
  classical
  rw [spectralRadius_eq_of_unital]; refine le_antisymm (iSup₂_le fun z hz ↦ ?_) bot_le
  by_cases hz0 : z = 0
  · subst hz0; simp
  · exfalso; apply hz; rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, sub_zero]
    exact ⟨Units.map (algebraMap ℂ (Matrix n n ℂ)).toMonoidHom (Units.mk0 z hz0), by
      simp [Algebra.algebraMap_eq_smul_one]⟩
/-- Scaling `K` by `c ≥ 0` scales `basicReproductionNumber` by `c`. -/
theorem basicReproductionNumber_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : Matrix n n ℝ) :
    basicReproductionNumber (c • K) = c * basicReproductionNumber K := by
  classical
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : ((0 : ℝ) • K).map Complex.ofReal = (0 : Matrix n n ℂ) := by ext; simp
    rw [basicReproductionNumber_def, Matrix.perronRoot_def, h0, spectralRadius_zero_matrix,
      ENNReal.toReal_zero, zero_mul]
  · let u : ℂˣ := Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    have hmap : (c • K).map Complex.ofReal = u • K.map Complex.ofReal := by
      ext i j; simp [u, Units.smul_def]
    have hnorm (w : ℂ) : (‖u • w‖₊ : ℝ≥0∞) = ENNReal.ofReal c * (‖w‖₊ : ℝ≥0∞) := by
      rw [Units.smul_def, smul_eq_mul, nnNorm_mul, ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, show (u : ℂ) = (c : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
    have hsrad : spectralRadius ℂ (u • K.map Complex.ofReal) =
        ENNReal.ofReal c * spectralRadius ℂ (K.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum.unit_smul_eq_smul,
        ENNReal.mul_iSup]
      refine le_antisymm (iSup₂_le ?_) (iSup_le fun w ↦ ?_)
      · rintro _ ⟨w, hw, rfl⟩; refine le_iSup_of_le w ?_; rw [ENNReal.mul_iSup]
        exact le_iSup_of_le hw (hnorm w).le
      · rw [ENNReal.mul_iSup]
        exact iSup_le fun hw ↦ le_iSup₂_of_le (u • w) ⟨w, hw, rfl⟩ (hnorm w).ge
    rw [basicReproductionNumber_def, basicReproductionNumber_def, Matrix.perronRoot_def,
      Matrix.perronRoot_def, hmap, hsrad, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
/-- Entrywise monotonicity of `basicReproductionNumber` on entrywise nonnegative matrices. -/
theorem basicReproductionNumber_mono_of_nonneg {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : basicReproductionNumber A ≤ basicReproductionNumber B := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · have _ : Subsingleton (Matrix n n ℂ) := inferInstance
    rw [basicReproductionNumber_def, basicReproductionNumber_def, Matrix.perronRoot_def,
      Matrix.perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]; simp
  · have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
    obtain ⟨r, hr, hspecA, v, hv, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : basicReproductionNumber A = r := by
      rw [basicReproductionNumber_def, Matrix.perronRoot_def, hspecA, ENNReal.toReal_ofReal hr]
    have hle_mulVec : r • v ≤ B *ᵥ v := fun i ↦ by
      rw [← hAv]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv j)
    have hspec_le := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB hv hv0 hle_mulVec
    rw [spectralRadius_eq_ofReal_basicReproductionNumber] at hspec_le
    exact hr_eq ▸ (ENNReal.ofReal_le_ofReal_iff (basicReproductionNumber_nonneg B)).mp hspec_le
/-- For entrywise nonnegative `q` on a nonempty finite type, `basicReproductionNumber (diagonal q)`
equals `sup' univ q`. -/
theorem basicReproductionNumber_diagonal [Nonempty n] [DecidableEq n] {q : n → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    basicReproductionNumber (Matrix.diagonal q) = Finset.univ.sup' Finset.univ_nonempty q := by
  set M := Finset.univ.sup' Finset.univ_nonempty q with hM_def
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have hM : 0 ≤ M := by rw [hM_def, hi₀]; exact hq i₀
  have hdiag_nn : ∀ i j, 0 ≤ Matrix.diagonal q i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, hq]
  let v : n → ℝ := Pi.single i₀ 1
  have hv0 : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h i₀)
  have hDv : Matrix.diagonal q *ᵥ v = M • v := by
    ext i; rw [Matrix.mulVec_diagonal]
    by_cases hij : i = i₀
    · subst hij; simp [v, hM_def, hi₀]
    · simp [v, hij]
  have hDw : Matrix.diagonal q *ᵥ (fun _ : n ↦ (1 : ℝ)) ≤ M • (fun _ : n ↦ (1 : ℝ)) := fun i ↦ by
    rw [Matrix.mulVec_diagonal, mul_one, Pi.smul_apply, smul_eq_mul, mul_one]
    exact Finset.le_sup' q (Finset.mem_univ i)
  have hsrad : spectralRadius ℂ ((Matrix.diagonal q).map Complex.ofReal) = ENNReal.ofReal M :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hv0 hDv
      fun μ z hz hAz ↦ Matrix.norm_le_of_mulVec_le_smul hdiag_nn (fun _ ↦ one_pos) hDw hz hAz
  rw [basicReproductionNumber_def, Matrix.perronRoot_def, hsrad, ENNReal.toReal_ofReal hM]

end BasicReproductionNumber

/-! ### 2. Next-generation decomposition $K = Q C D$, Gram products, and normality -/

section NextGenOperators
private lemma isIrreducible_of_pos_iff {n : Type*} {A B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) (hA : A.IsIrreducible) : B.IsIrreducible := by
  refine ⟨hB, fun i j ↦ ?_⟩; let _ : Quiver n := A.toQuiver
  have hmap : ∀ {x y : n} (p : Quiver.Path x y),
      ∃ q : @Quiver.Path n B.toQuiver x y, @Quiver.Path.length n B.toQuiver x y q = p.length := by
    intro x y p; induction p with
    | nil => exact ⟨@Quiver.Path.nil n B.toQuiver x, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons n B.toQuiver x b c q' (PLift.up ((hpos b c).mp e.down)),
        by simpa only [Quiver.Path.length_cons] using congrArg Nat.succ hq'⟩
  obtain ⟨p, hp⟩ := hA.connected i j; obtain ⟨q, hq⟩ := hmap p; exact ⟨q, hq.symm ▸ hp⟩
private lemma isIrreducible_of_forall_pos {n : Type*} {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  ⟨fun i j ↦ (hA i j).le, fun i j ↦
    ⟨@Quiver.Path.cons n A.toQuiver i i j (@Quiver.Path.nil n A.toQuiver i) (PLift.up (hA i j)),
      Nat.one_pos⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Factored next-generation matrix $K = Q C D = \mathrm{diag}(q)\, C\, \mathrm{diag}(d)$. -/
def nextGenMatrix (q : n → ℝ) (C : Matrix n n ℝ) (d : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal q * C * Matrix.diagonal d
/-- Definitional unfolding of `nextGenMatrix`. -/
theorem nextGenMatrix_def (q : n → ℝ) (C : Matrix n n ℝ) (d : n → ℝ) :
    nextGenMatrix q C d = Matrix.diagonal q * C * Matrix.diagonal d := by rfl
/-- Entrywise formula `(nextGenMatrix q C d)_{i j} = q_i C_{i j} d_j`. -/
@[simp, grind =] theorem nextGenMatrix_apply (q : n → ℝ) (C : Matrix n n ℝ) (d : n → ℝ) (i j : n) :
    nextGenMatrix q C d i j = q i * C i j * d j := by
  rw [nextGenMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
/-- Susceptibility-weighted next-generation matrix $K = Q C = \mathrm{diag}(q)\, C$. -/
def susceptibilityNextGen (q : n → ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ := Matrix.diagonal q * C
/-- Definitional unfolding of `susceptibilityNextGen`. -/
theorem susceptibilityNextGen_def (q : n → ℝ) (C : Matrix n n ℝ) :
    susceptibilityNextGen q C = Matrix.diagonal q * C := by rfl
/-- Entrywise formula `(susceptibilityNextGen q C)_{i j} = q_i C_{i j}`. -/
@[simp, grind =] theorem susceptibilityNextGen_apply (q : n → ℝ) (C : Matrix n n ℝ) (i j : n) :
    susceptibilityNextGen q C i j = q i * C i j := by
  rw [susceptibilityNextGen_def, Matrix.diagonal_mul]
/-- With unit duration `d = 1`, `nextGenMatrix q C 1 = susceptibilityNextGen q C`. -/
@[simp, grind =] theorem nextGenMatrix_one_right (q : n → ℝ) (C : Matrix n n ℝ) :
    nextGenMatrix q C 1 = susceptibilityNextGen q C := by
  simp [nextGenMatrix_def, susceptibilityNextGen_def]
/-- Entrywise nonnegativity of `nextGenMatrix q C d` for nonnegative `q`, `C`, and `d`. -/
theorem nextGenMatrix_nonneg {q : n → ℝ} (hq : ∀ i, 0 ≤ q i) {C : Matrix n n ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (i j : n) :
    0 ≤ nextGenMatrix q C d i j := by
  rw [nextGenMatrix_apply]; exact mul_nonneg (mul_nonneg (hq i) (hC i j)) (hd j)
/-- Entrywise nonnegativity of `susceptibilityNextGen q C` for nonnegative `q` and `C`. -/
theorem susceptibilityNextGen_nonneg {q : n → ℝ} (hq : ∀ i, 0 ≤ q i) {C : Matrix n n ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (i j : n) : 0 ≤ susceptibilityNextGen q C i j := by
  rw [susceptibilityNextGen_apply]; exact mul_nonneg (hq i) (hC i j)
/-- Irreducibility of `nextGenMatrix q C d` for `q, d > 0` and irreducible `C`. -/
theorem isIrreducible_nextGenMatrix {q : n → ℝ} (hq : ∀ i, 0 < q i) {d : n → ℝ}
    (hd : ∀ i, 0 < d i) {C : Matrix n n ℝ} (hC : C.IsIrreducible) :
    (nextGenMatrix q C d).IsIrreducible := by
  refine isIrreducible_of_pos_iff
    (nextGenMatrix_nonneg (fun i ↦ (hq i).le) hC.nonneg (fun i ↦ (hd i).le)) (fun i j ↦ ?_) hC
  rw [nextGenMatrix_apply]
  exact ⟨fun h ↦ mul_pos (mul_pos (hq i) h) (hd j),
    fun h ↦ pos_of_mul_pos_right (pos_of_mul_pos_left h (hd j).le) (hq i).le⟩
/-- Irreducibility of `susceptibilityNextGen q C` for `q > 0` and irreducible `C`. -/
theorem isIrreducible_susceptibilityNextGen {q : n → ℝ} (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ}
    (hC : C.IsIrreducible) : (susceptibilityNextGen q C).IsIrreducible := by
  rw [← nextGenMatrix_one_right]
  exact isIrreducible_nextGenMatrix hq (d := 1) (fun _ ↦ one_pos) hC
/-- Right Gram identity $K K^{\top} = Q C D^2 C Q$ for symmetric `C`. -/
theorem nextGenMatrix_mul_transpose (q : n → ℝ) {C : Matrix n n ℝ} (hC : C.IsSymm) (d : n → ℝ) :
    nextGenMatrix q C d * (nextGenMatrix q C d)ᵀ =
      Matrix.diagonal q * C * Matrix.diagonal d ^ 2 * C * Matrix.diagonal q := by
  rw [nextGenMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, hC.eq, sq]; simp only [Matrix.mul_assoc]
/-- Left Gram identity $K^{\top} K = D C Q^2 C D$ for symmetric `C`. -/
theorem transpose_mul_nextGenMatrix (q : n → ℝ) {C : Matrix n n ℝ} (hC : C.IsSymm) (d : n → ℝ) :
    (nextGenMatrix q C d)ᵀ * nextGenMatrix q C d =
      Matrix.diagonal d * C * Matrix.diagonal q ^ 2 * C * Matrix.diagonal d := by
  rw [nextGenMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, hC.eq, sq]; simp only [Matrix.mul_assoc]
/-- Diagonal similarity of `nextGenMatrix q C d` via $\mathrm{diag}(\sqrt{q_i} / \sqrt{d_i})$ to
$\mathrm{diag}(\sqrt{q_i d_i})\, C\, \mathrm{diag}(\sqrt{q_i d_i})$ for `q, d > 0`. -/
theorem nextGenMatrix_eq_diagonal_mul_symm {q : n → ℝ} (hq : ∀ i, 0 < q i) (C : Matrix n n ℝ)
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    nextGenMatrix q C d =
      Matrix.diagonal (fun i ↦ √(q i) / √(d i)) *
        (Matrix.diagonal (fun i ↦ √(q i * d i)) * C * Matrix.diagonal (fun i ↦ √(q i * d i))) *
        Matrix.diagonal (fun i ↦ √(d i) / √(q i)) := by
  ext i j
  rw [nextGenMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Real.sqrt_mul (hq i).le, Real.sqrt_mul (hq j).le]
  have hqi := (Real.sqrt_pos.mpr (hq i)).ne'; have hqj := (Real.sqrt_pos.mpr (hq j)).ne'
  have hdi := (Real.sqrt_pos.mpr (hd i)).ne'; have hdj := (Real.sqrt_pos.mpr (hd j)).ne'
  field_simp; rw [Real.sq_sqrt (hq i).le, Real.sq_sqrt (hd j).le]; ring
private lemma charpoly_map_nextGenMatrix_eq_prod_real {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hC : C.IsSymm) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ μ : n → ℝ, ((nextGenMatrix q C d).map Complex.ofReal).charpoly =
      ∏ i : n, (X - Polynomial.C (μ i : ℂ)) := by
  let P : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((√(q i) / √(d i) : ℝ) : ℂ)
  let P' : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((√(d i) / √(q i) : ℝ) : ℂ)
  let S : Matrix n n ℝ :=
    Matrix.diagonal (fun i ↦ √(q i * d i)) * C * Matrix.diagonal (fun i ↦ √(q i * d i))
  let Sℂ : Matrix n n ℂ := S.map Complex.ofReal
  have hKℂ : (nextGenMatrix q C d).map Complex.ofReal = P * Sℂ * P' := by
    rw [nextGenMatrix_eq_diagonal_mul_symm hq C hd]; ext i j
    simp only [P, P', Sℂ, S, Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Complex.ofReal_mul]
  have hP'P : P' * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2; ext i
    have hqi := (Real.sqrt_pos.mpr (hq i)).ne'; have hdi := (Real.sqrt_pos.mpr (hd i)).ne'
    have hreal : (√(d i) / √(q i)) * (√(q i) / √(d i)) = 1 := by field_simp
    exact_mod_cast hreal
  have hS_symm : S.IsSymm := by
    dsimp only [S]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hC.eq, Matrix.mul_assoc]
  have hSH : Sℂ.IsHermitian := by
    ext i j; simp only [Sℂ, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]; exact congrArg Complex.ofReal (hS_symm.apply i j)
  refine ⟨hSH.eigenvalues, ?_⟩
  rw [hKℂ, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hP'P, Matrix.mul_one,
    hSH.charpoly_eq]; rfl
/-- For symmetric `C` and `q, d > 0`, all complex roots of the characteristic polynomial of
`(nextGenMatrix q C d).map Complex.ofReal` are real (`im = 0`). -/
theorem im_eq_zero_of_mem_roots_charpoly_nextGenMatrix {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hC : C.IsSymm) {d : n → ℝ} (hd : ∀ i, 0 < d i) {z : ℂ}
    (hz : z ∈ ((nextGenMatrix q C d).map Complex.ofReal).charpoly.roots) : z.im = 0 := by
  obtain ⟨μ, hchar⟩ := charpoly_map_nextGenMatrix_eq_prod_real hq hC hd
  have heval := isRoot_of_mem_roots hz; rw [IsRoot, hchar, eval_prod] at heval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp heval
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi; simp [hi]
/-- For symmetric `C` and `q, d > 0`, `nextGenMatrix q C d` is normal iff it is symmetric. -/
theorem isStarNormal_nextGenMatrix_iff_isSymm {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hC : C.IsSymm) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    IsStarNormal (nextGenMatrix q C d) ↔ (nextGenMatrix q C d).IsSymm := by
  set K := nextGenMatrix q C d
  refine ⟨fun hnorm ↦ ?_, fun hsymm ↦ ⟨by
    rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq]⟩⟩
  let Kℂ : Matrix n n ℂ := K.map Complex.ofReal
  have hKℂ_norm : IsStarNormal Kℂ := ⟨by
    rw [Commute, SemiconjBy]
    have hstar : star Kℂ = (star K).map Complex.ofReal := by
      ext i j; simp [Kℂ, Matrix.star_eq_conjTranspose]
    have hmap_mul (A B : Matrix n n ℝ) :
        A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hstar, hmap_mul, hmap_mul, hnorm.star_comm_self]⟩
  obtain ⟨U, hU, δ, hKℂ_diag⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star Kℂ).mp hKℂ_norm
  obtain ⟨μ, hchar_μ⟩ := charpoly_map_nextGenMatrix_eq_prod_real hq hC hd
  have hchar_δ : Kℂ.charpoly = ∏ j : n, (X - Polynomial.C (δ j)) := by
    rw [hKℂ_diag, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mul_one, Matrix.charpoly_diagonal]
  have hδ_star : star δ = δ := by
    ext j
    have heval : eval (δ j) Kℂ.charpoly = 0 := by
      rw [hchar_δ, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hchar_μ, eval_prod] at heval
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp heval
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi; simp [hi]
  have hKℂ_herm : Kℂᴴ = Kℂ := by
    rw [hKℂ_diag, ← Matrix.star_eq_conjTranspose]; simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [Matrix.star_eq_conjTranspose (Matrix.diagonal δ), Matrix.diagonal_conjTranspose, hδ_star]
  rw [Matrix.IsSymm.ext_iff]; intro i j; simpa [Kℂ] using congrFun (congrFun hKℂ_herm i) j
/-- For symmetric irreducible `C` on a nonempty finite type and `q, d > 0`, `nextGenMatrix q C d` is
normal iff `q = c • d` for some `c > 0`. -/
theorem isStarNormal_nextGenMatrix_iff_exists_pos_smul [Nonempty n] {C : Matrix n n ℝ}
    (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) {q d : n → ℝ} (hq : ∀ i, 0 < q i)
    (hd : ∀ i, 0 < d i) :
    IsStarNormal (nextGenMatrix q C d) ↔ ∃ c : ℝ, 0 < c ∧ q = c • d := by
  rw [isStarNormal_nextGenMatrix_iff_isSymm hq hCsymm hd]
  constructor
  · intro hKsymm; obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨q i₀ / d i₀, div_pos (hq i₀) (hd i₀), ?_⟩
    have hedge : ∀ a b : n, 0 < C a b → q a / d a = q b / d b := fun a b hab ↦ by
      have heq := hKsymm.apply b a
      rw [nextGenMatrix_apply, nextGenMatrix_apply, hCsymm.apply a b] at heq
      exact (div_eq_div_iff (hd a).ne' (hd b).ne').mpr
        (mul_left_cancel₀ hab.ne' (by linear_combination heq))
    let _ : Quiver n := C.toQuiver
    have hpath : ∀ {x y : n} (_ : Quiver.Path x y), q x / d x = q y / d y := by
      intro x y p; induction p with
      | nil => rfl
      | @cons b c _ e ih => exact ih.trans (hedge b c e.down)
    ext j; obtain ⟨p, _⟩ := hCirred.connected i₀ j
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hpath p, div_mul_cancel₀ _ (hd j).ne']
  · rintro ⟨c, _, rfl⟩; rw [Matrix.IsSymm.ext_iff]; intro i j
    simp only [nextGenMatrix_apply, Pi.smul_apply, smul_eq_mul]; rw [hCsymm.apply i j]; ring
/-- For symmetric irreducible `C` on a nonempty finite type and `q > 0`,
`susceptibilityNextGen q C` is normal iff `q` is constant across groups. -/
theorem isStarNormal_susceptibilityNextGen_iff_forall_eq [Nonempty n] {C : Matrix n n ℝ}
    (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) {q : n → ℝ} (hq : ∀ i, 0 < q i) :
    IsStarNormal (susceptibilityNextGen q C) ↔ ∀ i j, q i = q j := by
  rw [← nextGenMatrix_one_right,
    isStarNormal_nextGenMatrix_iff_exists_pos_smul hCsymm hCirred hq (d := 1) (fun _ ↦ one_pos)]
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨c, _, rfl⟩ i j; simp
  · obtain ⟨i₀⟩ := ‹Nonempty n›; refine ⟨q i₀, hq i₀, ?_⟩; ext j; simp [hall j i₀]
/-- For symmetric irreducible `C` on a nonempty finite type and `q > 0`,
`susceptibilityNextGen q C` is normal iff `Matrix.diagonal q` is a scalar multiple of `1`. -/
theorem isStarNormal_susceptibilityNextGen_iff_scalar [Nonempty n] {C : Matrix n n ℝ}
    (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) {q : n → ℝ} (hq : ∀ i, 0 < q i) :
    IsStarNormal (susceptibilityNextGen q C) ↔ ∃ c : ℝ, Matrix.diagonal q = c • 1 := by
  rw [isStarNormal_susceptibilityNextGen_iff_forall_eq hCsymm hCirred hq]
  constructor
  · intro hall; obtain ⟨i₀⟩ := ‹Nonempty n›; refine ⟨q i₀, ?_⟩; ext i j
    by_cases hij : i = j
    · subst hij; simp [hall i i₀]
    · simp [hij]
  · rintro ⟨c, hc⟩ i j
    have hi : q i = c := by simpa using congrFun (congrFun hc i) i
    have hj : q j = c := by simpa using congrFun (congrFun hc j) j
    exact hi.trans hj.symm

end NextGenOperators

section ProportionalProfileCounterexample
/-- All-ones symmetric `Fin 2` contact matrix witnessing normal non-scalar proportional profiles. -/
def proportionalProfileContact : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
/-- Definitional unfolding of `proportionalProfileContact`. -/
theorem proportionalProfileContact_def :
    proportionalProfileContact = Matrix.of ![![1, 1], ![1, 1]] := by rfl
/-- Non-uniform positive two-group profile $(1, 2)$. -/
def proportionalProfileVec : Fin 2 → ℝ := ![1, 2]
/-- Definitional unfolding of `proportionalProfileVec`. -/
theorem proportionalProfileVec_def : proportionalProfileVec = ![1, 2] := by rfl
/-- `proportionalProfileContact` is symmetric. -/
theorem isSymm_proportionalProfileContact : proportionalProfileContact.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> rfl
/-- `proportionalProfileContact` is irreducible. -/
theorem isIrreducible_proportionalProfileContact : proportionalProfileContact.IsIrreducible := by
  refine isIrreducible_of_forall_pos fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [proportionalProfileContact]
/-- Every coordinate of `proportionalProfileVec` is strictly positive. -/
theorem proportionalProfileVec_pos (i : Fin 2) : 0 < proportionalProfileVec i := by
  fin_cases i <;> simp [proportionalProfileVec]
/-- With shared non-uniform profile $q = d = (1, 2)$, `nextGenMatrix q C q` is normal. -/
theorem isStarNormal_nextGenMatrix_proportionalProfile :
    IsStarNormal (nextGenMatrix proportionalProfileVec proportionalProfileContact
      proportionalProfileVec) :=
  (isStarNormal_nextGenMatrix_iff_exists_pos_smul isSymm_proportionalProfileContact
    isIrreducible_proportionalProfileContact proportionalProfileVec_pos
    proportionalProfileVec_pos).mpr ⟨1, one_pos, (one_smul _ _).symm⟩
/-- `Matrix.diagonal proportionalProfileVec` is not a scalar multiple of the identity matrix. -/
theorem not_exists_diagonal_proportionalProfileVec_eq_smul_one :
    ¬ ∃ c : ℝ, Matrix.diagonal proportionalProfileVec = c • 1 := by
  rintro ⟨c, hc⟩
  have h0 : (1 : ℝ) = c := by simpa [proportionalProfileVec] using congrFun (congrFun hc 0) 0
  have h1 : (2 : ℝ) = c := by simpa [proportionalProfileVec] using congrFun (congrFun hc 1) 1
  linarith
end ProportionalProfileCounterexample

/-! ### 3. Burden & source eigenvectors, condition number $\kappa$, and angle $\theta$ -/

section VecNorm
variable {n : Type*} [Fintype n]

/-- Euclidean $\ell^2$ norm $\|v\|_2$ of a real group vector `v : n → ℝ`. -/
noncomputable def vecNorm (v : n → ℝ) : ℝ := ‖WithLp.toLp 2 v‖
/-- Definitional unfolding of `vecNorm`. -/
theorem vecNorm_def (v : n → ℝ) : vecNorm v = ‖WithLp.toLp 2 v‖ := by rfl
/-- Squared Euclidean norm `vecNorm v ^ 2 = v ⬝ᵥ v`. -/
@[simp, grind =] theorem vecNorm_sq (v : n → ℝ) : vecNorm v ^ 2 = v ⬝ᵥ v := by
  set u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hinner : ⟪u, u⟫ = v ⬝ᵥ v := by rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [vecNorm_def, ← real_inner_self_eq_norm_sq, hinner]
/-- `vecNorm v` is nonnegative. -/
theorem vecNorm_nonneg (v : n → ℝ) : 0 ≤ vecNorm v := by rw [vecNorm_def]; exact norm_nonneg _
/-- `vecNorm v = √(v ⬝ᵥ v)`. -/
theorem vecNorm_eq_sqrt_dotProduct (v : n → ℝ) : vecNorm v = √(v ⬝ᵥ v) := by
  rw [← vecNorm_sq, Real.sqrt_sq (vecNorm_nonneg v)]
/-- The Euclidean norm of `0` is `0`. -/
@[simp, grind =] theorem vecNorm_zero : vecNorm (0 : n → ℝ) = 0 := by simp [vecNorm_def]
/-- `vecNorm v = 0 ↔ v = 0`. -/
theorem vecNorm_eq_zero_iff {v : n → ℝ} : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm_def]; exact norm_eq_zero.trans ⟨congrArg WithLp.ofLp, fun h ↦ by simp [h]⟩
/-- `0 < vecNorm v ↔ v ≠ 0`. -/
theorem vecNorm_pos_iff {v : n → ℝ} : 0 < vecNorm v ↔ v ≠ 0 :=
  (vecNorm_nonneg v).lt_iff_ne'.trans vecNorm_eq_zero_iff.not
/-- Homogeneous scaling `vecNorm (c • v) = |c| * vecNorm v`. -/
theorem vecNorm_smul (c : ℝ) (v : n → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  have hlp : WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v := rfl
  rw [vecNorm_def, vecNorm_def, hlp, norm_smul, Real.norm_eq_abs]
/-- Cauchy–Schwarz inequality `|w ⬝ᵥ v| ≤ vecNorm v * vecNorm w`. -/
theorem abs_dotProduct_le_vecNorm_mul_vecNorm (v w : n → ℝ) :
    |w ⬝ᵥ v| ≤ vecNorm v * vecNorm w := by
  set u : EuclideanSpace ℝ n := WithLp.toLp 2 v; set z : EuclideanSpace ℝ n := WithLp.toLp 2 w
  have hinner : ⟪u, z⟫ = w ⬝ᵥ v := by rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  simpa only [vecNorm_def, hinner] using abs_real_inner_le_norm u z
/-- Cauchy–Schwarz equality for nonzero `v, w` holds iff `w = c • v` for some `c ≠ 0`. -/
theorem abs_dotProduct_eq_vecNorm_mul_vecNorm_iff {v w : n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    |w ⬝ᵥ v| = vecNorm v * vecNorm w ↔ ∃ c : ℝ, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro heq
    have hv_dot : 0 < v ⬝ᵥ v := vecNorm_sq v ▸ sq_pos_of_pos (vecNorm_pos_iff.mpr hv)
    have hwv_ne : w ⬝ᵥ v ≠ 0 :=
      abs_pos.mp (heq ▸ mul_pos (vecNorm_pos_iff.mpr hv) (vecNorm_pos_iff.mpr hw))
    set c : ℝ := (w ⬝ᵥ v) / (v ⬝ᵥ v)
    refine ⟨c, div_ne_zero hwv_ne hv_dot.ne', ?_⟩
    have hsq_eq : (w ⬝ᵥ v) ^ 2 = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
      rw [← sq_abs, heq, mul_pow, vecNorm_sq, vecNorm_sq]
    have hdiff_sq : vecNorm (w - c • v) ^ 2 = 0 := by
      rw [vecNorm_sq]
      have hexp : (w - c • v) ⬝ᵥ (w - c • v) =
          (w ⬝ᵥ w) - 2 * c * (w ⬝ᵥ v) + c ^ 2 * (v ⬝ᵥ v) := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm v w]; ring
      rw [hexp]; have hv_ne : v ⬝ᵥ v ≠ 0 := hv_dot.ne'; dsimp only [c]; field_simp; linarith
    exact sub_eq_zero.mp (vecNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hdiff_sq))
  · rintro ⟨c, _, rfl⟩
    rw [smul_dotProduct, smul_eq_mul, abs_mul, ← vecNorm_sq,
      abs_of_nonneg (sq_nonneg (vecNorm v)), vecNorm_smul]; ring
end VecNorm

section BurdenAndSourceVecs
variable {n : Type*} [Fintype n]

/-- Canonical unit right Perron eigenvector (burden distribution $v$, $K v = R_0 v$) of `K`. -/
noncomputable def burdenVec (K : Matrix n n ℝ) : n → ℝ := Matrix.perronVec K
/-- Definitional unfolding of `burdenVec`. -/
theorem burdenVec_def (K : Matrix n n ℝ) : burdenVec K = Matrix.perronVec K := by rfl
/-- Canonical unit left Perron eigenvector (source vector $w$, $w^{\top} K = R_0 w^{\top}$). -/
noncomputable def sourceVec (K : Matrix n n ℝ) : n → ℝ := Matrix.perronVec Kᵀ
/-- Definitional unfolding of `sourceVec`. -/
theorem sourceVec_def (K : Matrix n n ℝ) : sourceVec K = Matrix.perronVec Kᵀ := by rfl
/-- Strict positivity of `burdenVec K` for irreducible `K`. -/
theorem burdenVec_pos {K : Matrix n n ℝ} (hK : K.IsIrreducible) (i : n) : 0 < burdenVec K i :=
  Matrix.perronVec_pos hK i
/-- Strict positivity of `sourceVec K` for irreducible `K`. -/
theorem sourceVec_pos {K : Matrix n n ℝ} (hK : K.IsIrreducible) (i : n) : 0 < sourceVec K i :=
  Matrix.perronVec_pos hK.transpose i
/-- Unit self-inner-product `burdenVec K ⬝ᵥ burdenVec K = 1` for irreducible `K`. -/
@[simp, grind =] theorem burdenVec_dotProduct_self [Nonempty n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) : burdenVec K ⬝ᵥ burdenVec K = 1 := by
  rw [burdenVec_def]; exact Matrix.perronVec_dotProduct_self hK
/-- Unit self-inner-product `sourceVec K ⬝ᵥ sourceVec K = 1` for irreducible `K`. -/
@[simp, grind =] theorem sourceVec_dotProduct_self [Nonempty n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) : sourceVec K ⬝ᵥ sourceVec K = 1 := by
  rw [sourceVec_def]; exact Matrix.perronVec_dotProduct_self hK.transpose
/-- Unit Euclidean norm `vecNorm (burdenVec K) = 1` for irreducible `K`. -/
@[simp, grind =] theorem vecNorm_burdenVec [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    vecNorm (burdenVec K) = 1 := by
  rw [vecNorm_eq_sqrt_dotProduct, burdenVec_dotProduct_self hK, Real.sqrt_one]
/-- Unit Euclidean norm `vecNorm (sourceVec K) = 1` for irreducible `K`. -/
@[simp, grind =] theorem vecNorm_sourceVec [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    vecNorm (sourceVec K) = 1 := by
  rw [vecNorm_eq_sqrt_dotProduct, sourceVec_dotProduct_self hK, Real.sqrt_one]
/-- Right Perron eigenvalue equation `K *ᵥ burdenVec K = R_0 • burdenVec K`. -/
theorem mulVec_burdenVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    K *ᵥ burdenVec K = basicReproductionNumber K • burdenVec K := by
  rw [burdenVec_def, basicReproductionNumber_def]; exact Matrix.mulVec_perronVec hK
/-- Transpose right Perron equation `Kᵀ *ᵥ sourceVec K = R_0 • sourceVec K`. -/
theorem transpose_mulVec_sourceVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    Kᵀ *ᵥ sourceVec K = basicReproductionNumber K • sourceVec K := by
  rw [sourceVec_def, Matrix.mulVec_perronVec hK.transpose, ← basicReproductionNumber_def,
    basicReproductionNumber_transpose]
/-- Left Perron eigenvalue equation `sourceVec K ᵥ* K = R_0 • sourceVec K`. -/
theorem vecMul_sourceVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    sourceVec K ᵥ* K = basicReproductionNumber K • sourceVec K := by
  rw [← Matrix.mulVec_transpose, transpose_mulVec_sourceVec hK]
/-- Simplicity of the right Perron eigenspace spanned by `burdenVec K`. -/
theorem exists_eq_smul_burdenVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) {v : n → ℝ}
    (hv : K *ᵥ v = basicReproductionNumber K • v) : ∃ c : ℝ, v = c • burdenVec K := by
  rw [burdenVec_def]; rw [basicReproductionNumber_def] at hv
  exact Matrix.eq_smul_perronVec_of_mulVec_eq hK hv
/-- Simplicity of the left Perron eigenspace spanned by `sourceVec K`. -/
theorem exists_eq_smul_sourceVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) {w : n → ℝ}
    (hw : w ᵥ* K = basicReproductionNumber K • w) : ∃ c : ℝ, w = c • sourceVec K := by
  rw [sourceVec_def]
  have hwT : Kᵀ *ᵥ w = Matrix.perronRoot Kᵀ • w := by
    rw [Matrix.mulVec_transpose, hw, ← basicReproductionNumber_transpose,
      basicReproductionNumber_def]
  exact Matrix.eq_smul_perronVec_of_mulVec_eq hK.transpose hwT
/-- Nonzero nonnegative right eigenvectors of irreducible `K` are positive multiples of
`burdenVec K`. -/
theorem exists_pos_smul_burdenVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) {v : n → ℝ} {μ : ℝ}
    (hv_nn : 0 ≤ v) (hv0 : v ≠ 0) (hv : K *ᵥ v = μ • v) :
    ∃ c : ℝ, 0 < c ∧ v = c • burdenVec K :=
  hK.exists_pos_eq_smul_of_mulVec_eq_smul (burdenVec_pos hK) (mulVec_burdenVec hK) hv_nn hv0 hv
/-- Nonzero nonnegative left eigenvectors of irreducible `K` are positive multiples of
`sourceVec K`. -/
theorem exists_pos_smul_sourceVec {K : Matrix n n ℝ} (hK : K.IsIrreducible) {w : n → ℝ} {μ : ℝ}
    (hw_nn : 0 ≤ w) (hw0 : w ≠ 0) (hw : w ᵥ* K = μ • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • sourceVec K :=
  hK.transpose.exists_pos_eq_smul_of_mulVec_eq_smul (sourceVec_pos hK)
    (transpose_mulVec_sourceVec hK) hw_nn hw0 (by rwa [Matrix.mulVec_transpose])
/-- For symmetric `K`, `burdenVec K = sourceVec K`. -/
theorem burdenVec_eq_sourceVec_of_isSymm {K : Matrix n n ℝ} (hK : K.IsSymm) :
    burdenVec K = sourceVec K := by rw [burdenVec_def, sourceVec_def, hK.eq]
/-- Strict positivity `0 < sourceVec K ⬝ᵥ burdenVec K` for irreducible `K` on a nonempty type. -/
theorem sourceVec_dotProduct_burdenVec_pos [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    0 < sourceVec K ⬝ᵥ burdenVec K :=
  Finset.sum_pos (fun i _ ↦ mul_pos (sourceVec_pos hK i) (burdenVec_pos hK i)) Finset.univ_nonempty
end BurdenAndSourceVecs

section ConditionNumberAndAngle
variable {n : Type*} [Fintype n]

/-- Eigenvalue condition number $\kappa(v, w) = \|v\|_2 \|w\|_2 / |w^{\top} v|$. -/
noncomputable def eigConditionNumber (v w : n → ℝ) : ℝ := vecNorm v * vecNorm w / |w ⬝ᵥ v|
/-- Definitional unfolding of `eigConditionNumber`. -/
theorem eigConditionNumber_def (v w : n → ℝ) :
    eigConditionNumber v w = vecNorm v * vecNorm w / |w ⬝ᵥ v| := by rfl
/-- Source–burden misalignment angle $\theta(v, w) = \arccos(|w^{\top} v| / (\|v\| \|w\|))$. -/
noncomputable def sourceBurdenAngle (v w : n → ℝ) : ℝ :=
  Real.arccos (|w ⬝ᵥ v| / (vecNorm v * vecNorm w))
/-- Definitional unfolding of `sourceBurdenAngle`. -/
theorem sourceBurdenAngle_def (v w : n → ℝ) :
    sourceBurdenAngle v w = Real.arccos (|w ⬝ᵥ v| / (vecNorm v * vecNorm w)) := by rfl
/-- Leading-eigenvalue condition number $\kappa(K)$ of `K`. -/
noncomputable def operatorConditionNumber (K : Matrix n n ℝ) : ℝ :=
  eigConditionNumber (burdenVec K) (sourceVec K)
/-- Definitional unfolding of `operatorConditionNumber`. -/
theorem operatorConditionNumber_def (K : Matrix n n ℝ) :
    operatorConditionNumber K = eigConditionNumber (burdenVec K) (sourceVec K) := by rfl
/-- Source–burden misalignment angle $\theta(K)$ of `K`. -/
noncomputable def operatorAngle (K : Matrix n n ℝ) : ℝ :=
  sourceBurdenAngle (burdenVec K) (sourceVec K)
/-- Definitional unfolding of `operatorAngle`. -/
theorem operatorAngle_def (K : Matrix n n ℝ) :
    operatorAngle K = sourceBurdenAngle (burdenVec K) (sourceVec K) := by rfl
/-- Formula for `eigConditionNumber v w` when `0 < w ⬝ᵥ v`. -/
theorem eigConditionNumber_of_pos_dotProduct {v w : n → ℝ} (h : 0 < w ⬝ᵥ v) :
    eigConditionNumber v w = vecNorm v * vecNorm w / (w ⬝ᵥ v) := by
  rw [eigConditionNumber_def, abs_of_pos h]
/-- Formula for `sourceBurdenAngle v w` when `0 < w ⬝ᵥ v`. -/
theorem sourceBurdenAngle_of_pos_dotProduct {v w : n → ℝ} (h : 0 < w ⬝ᵥ v) :
    sourceBurdenAngle v w = Real.arccos ((w ⬝ᵥ v) / (vecNorm v * vecNorm w)) := by
  rw [sourceBurdenAngle_def, abs_of_pos h]
/-- Inverse-pairing formula for `operatorConditionNumber K` when `K` is irreducible. -/
theorem operatorConditionNumber_eq_inv_dotProduct [Nonempty n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) : operatorConditionNumber K = (sourceVec K ⬝ᵥ burdenVec K)⁻¹ := by
  rw [operatorConditionNumber_def,
    eigConditionNumber_of_pos_dotProduct (sourceVec_dotProduct_burdenVec_pos hK),
    vecNorm_burdenVec hK, vecNorm_sourceVec hK, mul_one, one_div]
/-- Arccosine-pairing formula for `operatorAngle K` when `K` is irreducible. -/
theorem operatorAngle_eq_arccos_dotProduct [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    operatorAngle K = Real.arccos (sourceVec K ⬝ᵥ burdenVec K) := by
  rw [operatorAngle_def,
    sourceBurdenAngle_of_pos_dotProduct (sourceVec_dotProduct_burdenVec_pos hK),
    vecNorm_burdenVec hK, vecNorm_sourceVec hK, mul_one, div_one]
/-- Scale invariance of `eigConditionNumber` in its first argument (`c ≠ 0`). -/
theorem eigConditionNumber_smul_left {c : ℝ} (hc : c ≠ 0) (v w : n → ℝ) :
    eigConditionNumber (c • v) w = eigConditionNumber v w := by
  rw [eigConditionNumber_def, eigConditionNumber_def, vecNorm_smul, dotProduct_smul, smul_eq_mul,
    abs_mul, mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- Scale invariance of `eigConditionNumber` in its second argument (`c ≠ 0`). -/
theorem eigConditionNumber_smul_right {c : ℝ} (hc : c ≠ 0) (v w : n → ℝ) :
    eigConditionNumber v (c • w) = eigConditionNumber v w := by
  rw [eigConditionNumber_def, eigConditionNumber_def, vecNorm_smul, smul_dotProduct, smul_eq_mul,
    abs_mul, show vecNorm v * (|c| * vecNorm w) = |c| * (vecNorm v * vecNorm w) by ring,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- Scale invariance of `sourceBurdenAngle` in its first argument (`c ≠ 0`). -/
theorem sourceBurdenAngle_smul_left {c : ℝ} (hc : c ≠ 0) (v w : n → ℝ) :
    sourceBurdenAngle (c • v) w = sourceBurdenAngle v w := by
  rw [sourceBurdenAngle_def, sourceBurdenAngle_def, vecNorm_smul, dotProduct_smul, smul_eq_mul,
    abs_mul, mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- Scale invariance of `sourceBurdenAngle` in its second argument (`c ≠ 0`). -/
theorem sourceBurdenAngle_smul_right {c : ℝ} (hc : c ≠ 0) (v w : n → ℝ) :
    sourceBurdenAngle v (c • w) = sourceBurdenAngle v w := by
  rw [sourceBurdenAngle_def, sourceBurdenAngle_def, vecNorm_smul, smul_dotProduct, smul_eq_mul,
    abs_mul, show vecNorm v * (|c| * vecNorm w) = |c| * (vecNorm v * vecNorm w) by ring,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- Nonzero right and left Perron eigenvectors of irreducible `K` evaluate
`operatorConditionNumber K`. -/
theorem eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
    {K : Matrix n n ℝ} (hK : K.IsIrreducible) {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : K *ᵥ v = basicReproductionNumber K • v)
    (hw : w ᵥ* K = basicReproductionNumber K • w) :
    eigConditionNumber v w = operatorConditionNumber K := by
  obtain ⟨c₁, rfl⟩ := exists_eq_smul_burdenVec hK hv
  obtain ⟨c₂, rfl⟩ := exists_eq_smul_sourceVec hK hw
  rw [eigConditionNumber_smul_left (fun h ↦ hv0 (by simp [h])),
    eigConditionNumber_smul_right (fun h ↦ hw0 (by simp [h])), operatorConditionNumber_def]
/-- Nonzero right and left Perron eigenvectors of irreducible `K` evaluate `operatorAngle K`. -/
theorem sourceBurdenAngle_eq_operatorAngle_of_eigenvectors
    {K : Matrix n n ℝ} (hK : K.IsIrreducible) {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : K *ᵥ v = basicReproductionNumber K • v)
    (hw : w ᵥ* K = basicReproductionNumber K • w) :
    sourceBurdenAngle v w = operatorAngle K := by
  obtain ⟨c₁, rfl⟩ := exists_eq_smul_burdenVec hK hv
  obtain ⟨c₂, rfl⟩ := exists_eq_smul_sourceVec hK hw
  rw [sourceBurdenAngle_smul_left (fun h ↦ hv0 (by simp [h])),
    sourceBurdenAngle_smul_right (fun h ↦ hw0 (by simp [h])), operatorAngle_def]
private lemma ne_zero_of_dotProduct_ne_zero {v w : n → ℝ} (h : w ⬝ᵥ v ≠ 0) : v ≠ 0 ∧ w ≠ 0 :=
  ⟨fun hv ↦ h (by simp [hv]), fun hw ↦ h (by simp [hw])⟩
/-- Whenever `w ⬝ᵥ v ≠ 0`, `1 ≤ eigConditionNumber v w`. -/
theorem one_le_eigConditionNumber {v w : n → ℝ} (h : w ⬝ᵥ v ≠ 0) :
    1 ≤ eigConditionNumber v w := by
  rw [eigConditionNumber_def, one_le_div (abs_pos.mpr h)]
  exact abs_dotProduct_le_vecNorm_mul_vecNorm v w
/-- For every irreducible `K` on a nonempty type, `1 ≤ operatorConditionNumber K`. -/
theorem one_le_operatorConditionNumber [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    1 ≤ operatorConditionNumber K :=
  one_le_eigConditionNumber (sourceVec_dotProduct_burdenVec_pos hK).ne'
/-- Whenever `w ⬝ᵥ v ≠ 0`, `Real.cos (sourceBurdenAngle v w) = (eigConditionNumber v w)⁻¹`. -/
theorem cos_sourceBurdenAngle {v w : n → ℝ} (h : w ⬝ᵥ v ≠ 0) :
    Real.cos (sourceBurdenAngle v w) = (eigConditionNumber v w)⁻¹ := by
  obtain ⟨hv, hw⟩ := ne_zero_of_dotProduct_ne_zero h
  have hprod_pos := mul_pos (vecNorm_pos_iff.mpr hv) (vecNorm_pos_iff.mpr hw)
  have hle1 := (div_le_one hprod_pos).mpr (abs_dotProduct_le_vecNorm_mul_vecNorm v w)
  have hge0 := div_nonneg (abs_nonneg (w ⬝ᵥ v)) hprod_pos.le
  rw [sourceBurdenAngle_def, Real.cos_arccos (by linarith) hle1, eigConditionNumber_def, inv_div]
/-- Whenever `w ⬝ᵥ v ≠ 0`, `sourceBurdenAngle v w = Real.arccos (eigConditionNumber v w)⁻¹`. -/
theorem sourceBurdenAngle_eq_arccos_inv {v w : n → ℝ} (h : w ⬝ᵥ v ≠ 0) :
    sourceBurdenAngle v w = Real.arccos (eigConditionNumber v w)⁻¹ := by
  rw [← cos_sourceBurdenAngle h, sourceBurdenAngle_def,
    Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)]
/-- When `w ⬝ᵥ v ≠ 0`, `eigConditionNumber v w = 1` iff `w` is a nonzero scalar multiple of `v`. -/
theorem eigConditionNumber_eq_one_iff {v w : n → ℝ} (h : w ⬝ᵥ v ≠ 0) :
    eigConditionNumber v w = 1 ↔ ∃ c : ℝ, c ≠ 0 ∧ w = c • v := by
  obtain ⟨hv, hw⟩ := ne_zero_of_dotProduct_ne_zero h
  rw [eigConditionNumber_def, div_eq_one_iff_eq (abs_ne_zero.mpr h), eq_comm]
  exact abs_dotProduct_eq_vecNorm_mul_vecNorm_iff hv hw
/-- When `w ⬝ᵥ v ≠ 0`, `sourceBurdenAngle v w = 0 ↔ eigConditionNumber v w = 1`. -/
theorem sourceBurdenAngle_eq_zero_iff {v w : n → ℝ} (h : w ⬝ᵥ v ≠ 0) :
    sourceBurdenAngle v w = 0 ↔ eigConditionNumber v w = 1 := by
  obtain ⟨hv, hw⟩ := ne_zero_of_dotProduct_ne_zero h
  have hprod_pos := mul_pos (vecNorm_pos_iff.mpr hv) (vecNorm_pos_iff.mpr hw)
  have hle1 := (div_le_one hprod_pos).mpr (abs_dotProduct_le_vecNorm_mul_vecNorm v w)
  rw [sourceBurdenAngle_def, Real.arccos_eq_zero, eigConditionNumber_def,
    div_eq_one_iff_eq (abs_ne_zero.mpr h)]
  exact ⟨fun hge1 ↦ ((div_eq_one_iff_eq hprod_pos.ne').mp (le_antisymm hle1 hge1)).symm,
    fun heq ↦ by rw [← heq, div_self hprod_pos.ne']⟩
/-- For symmetric irreducible `K` on a nonempty type, `operatorConditionNumber K = 1`. -/
theorem operatorConditionNumber_eq_one_of_isSymm [Nonempty n] {K : Matrix n n ℝ} (hKs : K.IsSymm)
    (hKi : K.IsIrreducible) : operatorConditionNumber K = 1 := by
  rw [operatorConditionNumber_eq_inv_dotProduct hKi, ← burdenVec_eq_sourceVec_of_isSymm hKs,
    burdenVec_dotProduct_self hKi, inv_one]
/-- For symmetric irreducible `K` on a nonempty type, `operatorAngle K = 0`. -/
theorem operatorAngle_eq_zero_of_isSymm [Nonempty n] {K : Matrix n n ℝ} (hKs : K.IsSymm)
    (hKi : K.IsIrreducible) : operatorAngle K = 0 :=
  (sourceBurdenAngle_eq_zero_iff (sourceVec_dotProduct_burdenVec_pos hKi).ne').mpr
    (operatorConditionNumber_eq_one_of_isSymm hKs hKi)
end ConditionNumberAndAngle

section EqualR0UnequalKappa
/-- Symmetric irreducible `Fin 2` next-generation matrix $\mathrm{diag}(3/2, 3/2)\, C$. -/
noncomputable def equalR0UniformNextGen : Matrix (Fin 2) (Fin 2) ℝ :=
  susceptibilityNextGen ![3 / 2, 3 / 2] proportionalProfileContact
/-- Skewed irreducible `Fin 2` next-generation matrix $\mathrm{diag}(1, 2)\, C$ ($R_0 = 3$). -/
def equalR0SkewedNextGen : Matrix (Fin 2) (Fin 2) ℝ :=
  susceptibilityNextGen proportionalProfileVec proportionalProfileContact
/-- `equalR0UniformNextGen` is irreducible. -/
theorem isIrreducible_equalR0UniformNextGen : equalR0UniformNextGen.IsIrreducible :=
  isIrreducible_susceptibilityNextGen (q := ![3 / 2, 3 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    isIrreducible_proportionalProfileContact
/-- `equalR0SkewedNextGen` is irreducible. -/
theorem isIrreducible_equalR0SkewedNextGen : equalR0SkewedNextGen.IsIrreducible :=
  isIrreducible_susceptibilityNextGen proportionalProfileVec_pos
    isIrreducible_proportionalProfileContact
private lemma isSymm_equalR0UniformNextGen : equalR0UniformNextGen.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp [equalR0UniformNextGen, proportionalProfileContact]
private lemma basicReproductionNumber_equalR0UniformNextGen :
    basicReproductionNumber equalR0UniformNextGen = 3 :=
  basicReproductionNumber_eq_of_isIrreducible_mulVec isIrreducible_equalR0UniformNextGen
    (by norm_num) (u := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num) <| by
      ext i; fin_cases i <;> norm_num [equalR0UniformNextGen, proportionalProfileContact,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma basicReproductionNumber_equalR0SkewedNextGen :
    basicReproductionNumber equalR0SkewedNextGen = 3 :=
  basicReproductionNumber_eq_of_isIrreducible_mulVec isIrreducible_equalR0SkewedNextGen
    (by norm_num) proportionalProfileVec_pos <| by
      ext i; fin_cases i <;> norm_num [equalR0SkewedNextGen, proportionalProfileVec,
        proportionalProfileContact, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- `equalR0UniformNextGen` and `equalR0SkewedNextGen` share the same $R_0 = 3$. -/
theorem basicReproductionNumber_equalR0_eq :
    basicReproductionNumber equalR0UniformNextGen =
      basicReproductionNumber equalR0SkewedNextGen := by
  rw [basicReproductionNumber_equalR0UniformNextGen, basicReproductionNumber_equalR0SkewedNextGen]
/-- `operatorConditionNumber equalR0UniformNextGen = 1`. -/
theorem operatorConditionNumber_equalR0UniformNextGen :
    operatorConditionNumber equalR0UniformNextGen = 1 :=
  operatorConditionNumber_eq_one_of_isSymm isSymm_equalR0UniformNextGen
    isIrreducible_equalR0UniformNextGen
/-- `operatorAngle equalR0UniformNextGen = 0`. -/
theorem operatorAngle_equalR0UniformNextGen : operatorAngle equalR0UniformNextGen = 0 :=
  operatorAngle_eq_zero_of_isSymm isSymm_equalR0UniformNextGen isIrreducible_equalR0UniformNextGen
/-- `1 < operatorConditionNumber equalR0SkewedNextGen`. -/
theorem one_lt_operatorConditionNumber_equalR0SkewedNextGen :
    1 < operatorConditionNumber equalR0SkewedNextGen := by
  let v : Fin 2 → ℝ := ![1, 2]; let w : Fin 2 → ℝ := ![1, 1]
  have hv0 : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h 0)
  have hw0 : w ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [w] using congrFun h 0)
  have hv_eig : equalR0SkewedNextGen *ᵥ v = basicReproductionNumber equalR0SkewedNextGen • v := by
    rw [basicReproductionNumber_equalR0SkewedNextGen]; ext i; fin_cases i <;>
      norm_num [equalR0SkewedNextGen, proportionalProfileVec, proportionalProfileContact, v,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw_eig : w ᵥ* equalR0SkewedNextGen = basicReproductionNumber equalR0SkewedNextGen • w := by
    rw [basicReproductionNumber_equalR0SkewedNextGen]; ext j; fin_cases j <;>
      norm_num [equalR0SkewedNextGen, proportionalProfileVec, proportionalProfileContact, w,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hwv : w ⬝ᵥ v ≠ 0 := by norm_num [v, w, dotProduct, Fin.sum_univ_two]
  have heq := eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
    isIrreducible_equalR0SkewedNextGen hv0 hw0 hv_eig hw_eig
  refine lt_of_le_of_ne (one_le_operatorConditionNumber isIrreducible_equalR0SkewedNextGen)
    fun h1 ↦ ?_
  obtain ⟨c, _, hcw⟩ := (eigConditionNumber_eq_one_iff hwv).mp (heq.trans h1.symm)
  have hc0 : (1 : ℝ) = c * 1 := by simpa [v, w] using congrFun hcw 0
  have hc1 : (1 : ℝ) = c * 2 := by simpa [v, w] using congrFun hcw 1
  linarith
/-- `0 < operatorAngle equalR0SkewedNextGen`. -/
theorem operatorAngle_equalR0SkewedNextGen_pos : 0 < operatorAngle equalR0SkewedNextGen := by
  have hnn : 0 ≤ operatorAngle equalR0SkewedNextGen := by
    rw [operatorAngle_def, sourceBurdenAngle_def]; exact Real.arccos_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have h1 := (sourceBurdenAngle_eq_zero_iff
    (sourceVec_dotProduct_burdenVec_pos isIrreducible_equalR0SkewedNextGen).ne').mp h0.symm
  exact one_lt_operatorConditionNumber_equalR0SkewedNextGen.ne' h1
/-- Two irreducible `Fin 2` next-generation matrices can share identical $R_0$ while one has
$\kappa = 1$ ($\theta = 0$) and the other has $\kappa > 1$ ($\theta > 0$). -/
theorem exists_equal_basicReproductionNumber_lt_conditionNumber :
    ∃ K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ,
      K₁.IsIrreducible ∧ K₂.IsIrreducible ∧
      basicReproductionNumber K₁ = basicReproductionNumber K₂ ∧
      operatorConditionNumber K₁ = 1 ∧ operatorAngle K₁ = 0 ∧
      1 < operatorConditionNumber K₂ ∧ 0 < operatorAngle K₂ :=
  ⟨equalR0UniformNextGen, equalR0SkewedNextGen,
    isIrreducible_equalR0UniformNextGen, isIrreducible_equalR0SkewedNextGen,
    basicReproductionNumber_equalR0_eq,
    operatorConditionNumber_equalR0UniformNextGen, operatorAngle_equalR0UniformNextGen,
    one_lt_operatorConditionNumber_equalR0SkewedNextGen, operatorAngle_equalR0SkewedNextGen_pos⟩
end EqualR0UnequalKappa

/-! ### 4. Two-sided monotonicity and non-multiplicativity of $R_0$ -/

section NonMultiplicativity
section Bounds
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lower bound `q_min * d_min * basicReproductionNumber C ≤ basicReproductionNumber (Q C D)`
for entrywise nonnegative `C` and `0 ≤ q_min ≤ q i`, `0 ≤ d_min ≤ d i`. -/
theorem le_basicReproductionNumber_nextGenMatrix {C : Matrix n n ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {q d : n → ℝ} {q_min d_min : ℝ} (hq_min : 0 ≤ q_min) (hd_min : 0 ≤ d_min)
    (hq : ∀ i, q_min ≤ q i) (hd : ∀ i, d_min ≤ d i) :
    q_min * d_min * basicReproductionNumber C ≤ basicReproductionNumber (nextGenMatrix q C d) := by
  rw [← basicReproductionNumber_smul_of_nonneg (mul_nonneg hq_min hd_min) C]
  refine basicReproductionNumber_mono_of_nonneg
    (fun i j ↦ mul_nonneg (mul_nonneg hq_min hd_min) (hC i j)) fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, nextGenMatrix_apply,
    show q i * C i j * d j = (q i * d j) * C i j by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hq i) (hd j) hd_min (hq_min.trans (hq i))) (hC i j)
/-- Upper bound `basicReproductionNumber (Q C D) ≤ q_max * d_max * basicReproductionNumber C`
for entrywise nonnegative `C` on `[Nonempty n]` and `0 ≤ q i ≤ q_max`, `0 ≤ d i ≤ d_max`. -/
theorem basicReproductionNumber_nextGenMatrix_le [Nonempty n] {C : Matrix n n ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {q d : n → ℝ} {q_max d_max : ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q_max) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ d_max) :
    basicReproductionNumber (nextGenMatrix q C d) ≤ q_max * d_max * basicReproductionNumber C := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hq_max : 0 ≤ q_max := (hq i₀).1.trans (hq i₀).2
  have hd_max : 0 ≤ d_max := (hd i₀).1.trans (hd i₀).2
  rw [← basicReproductionNumber_smul_of_nonneg (mul_nonneg hq_max hd_max) C]
  refine basicReproductionNumber_mono_of_nonneg
    (nextGenMatrix_nonneg (fun i ↦ (hq i).1) hC (fun i ↦ (hd i).1)) fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, nextGenMatrix_apply,
    show q i * C i j * d j = (q i * d j) * C i j by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hq i).2 (hd j).2 (hd j).1 hq_max) (hC i j)
/-- Two-sided sandwich bounds on `basicReproductionNumber (nextGenMatrix q C d)` for entrywise
nonnegative `C` on `[Nonempty n]` and `0 ≤ q_min ≤ q i ≤ q_max`, `0 ≤ d_min ≤ d i ≤ d_max`. -/
theorem basicReproductionNumber_nextGenMatrix_bounds [Nonempty n] {C : Matrix n n ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {q d : n → ℝ} {q_min q_max d_min d_max : ℝ} (hq_min : 0 ≤ q_min)
    (hd_min : 0 ≤ d_min) (hq : ∀ i, q_min ≤ q i ∧ q i ≤ q_max)
    (hd : ∀ i, d_min ≤ d i ∧ d i ≤ d_max) :
    q_min * d_min * basicReproductionNumber C ≤ basicReproductionNumber (nextGenMatrix q C d) ∧
      basicReproductionNumber (nextGenMatrix q C d) ≤
        q_max * d_max * basicReproductionNumber C :=
  ⟨le_basicReproductionNumber_nextGenMatrix hC hq_min hd_min (fun i ↦ (hq i).1) (fun i ↦ (hd i).1),
    basicReproductionNumber_nextGenMatrix_le hC
      (fun i ↦ ⟨hq_min.trans (hq i).1, (hq i).2⟩) (fun i ↦ ⟨hd_min.trans (hd i).1, (hd i).2⟩)⟩
end Bounds

section NonMultWitness
/-- Symmetric strictly positive `Fin 2` contact matrix `[[1, 2], [2, 1]]`. -/
def nonMultContact : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
/-- Definitional unfolding of `nonMultContact`. -/
theorem nonMultContact_def : nonMultContact = Matrix.of ![![1, 2], ![2, 1]] := by rfl
/-- Positive susceptibility profile `q = (2, 1)` for the non-multiplicativity witness. -/
def nonMultSusceptibility : Fin 2 → ℝ := ![2, 1]
/-- Definitional unfolding of `nonMultSusceptibility`. -/
theorem nonMultSusceptibility_def : nonMultSusceptibility = ![2, 1] := by rfl
/-- Positive infectious-duration profile `d = (1, 2)` for the non-multiplicativity witness. -/
def nonMultDuration : Fin 2 → ℝ := ![1, 2]
/-- Definitional unfolding of `nonMultDuration`. -/
theorem nonMultDuration_def : nonMultDuration = ![1, 2] := by rfl
/-- `nonMultContact` is symmetric. -/
theorem isSymm_nonMultContact : nonMultContact.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> rfl
/-- Every entry of `nonMultContact` is strictly positive. -/
theorem nonMultContact_pos (i j : Fin 2) : 0 < nonMultContact i j := by
  fin_cases i <;> fin_cases j <;> simp [nonMultContact]
/-- `nonMultContact` is irreducible. -/
theorem isIrreducible_nonMultContact : nonMultContact.IsIrreducible :=
  isIrreducible_of_forall_pos nonMultContact_pos
private lemma nonMultSusceptibility_pos (i : Fin 2) : 0 < nonMultSusceptibility i := by
  fin_cases i <;> simp [nonMultSusceptibility]
private lemma nonMultDuration_pos (i : Fin 2) : 0 < nonMultDuration i := by
  fin_cases i <;> simp [nonMultDuration]
private lemma basicReproductionNumber_nonMultContact : basicReproductionNumber nonMultContact = 3 :=
  basicReproductionNumber_eq_of_isIrreducible_mulVec isIrreducible_nonMultContact (by norm_num)
    (u := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num) <| by
      ext i; fin_cases i <;> norm_num [nonMultContact, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma basicReproductionNumber_diagonal_nonMultSusceptibility :
    basicReproductionNumber (Matrix.diagonal nonMultSusceptibility) = 2 := by
  rw [basicReproductionNumber_diagonal (fun i ↦ (nonMultSusceptibility_pos i).le)]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' nonMultSusceptibility (Finset.mem_univ (0 : Fin 2)))
  fin_cases i <;> simp [nonMultSusceptibility]
private lemma basicReproductionNumber_diagonal_nonMultDuration :
    basicReproductionNumber (Matrix.diagonal nonMultDuration) = 2 := by
  rw [basicReproductionNumber_diagonal (fun i ↦ (nonMultDuration_pos i).le)]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' nonMultDuration (Finset.mem_univ (1 : Fin 2)))
  fin_cases i <;> simp [nonMultDuration]
/-- Non-multiplicativity $\rho(Q C D) \ne \rho(Q)\, \rho(C)\, \rho(D)$ on `Fin 2`. -/
theorem basicReproductionNumber_nonMult_nextGen_ne_mul :
    basicReproductionNumber
        (nextGenMatrix nonMultSusceptibility nonMultContact nonMultDuration) ≠
      basicReproductionNumber (Matrix.diagonal nonMultSusceptibility) *
        basicReproductionNumber nonMultContact *
        basicReproductionNumber (Matrix.diagonal nonMultDuration) := by
  have hirr := isIrreducible_nextGenMatrix nonMultSusceptibility_pos nonMultDuration_pos
    isIrreducible_nonMultContact
  have hK : basicReproductionNumber
      (nextGenMatrix nonMultSusceptibility nonMultContact nonMultDuration) = 6 :=
    basicReproductionNumber_eq_of_isIrreducible_mulVec hirr (by norm_num) (u := ![2, 1])
      (fun i ↦ by fin_cases i <;> norm_num) <| by
        ext i; fin_cases i <;>
          norm_num [nextGenMatrix, nonMultSusceptibility, nonMultContact, nonMultDuration,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hK, basicReproductionNumber_diagonal_nonMultSusceptibility,
    basicReproductionNumber_nonMultContact, basicReproductionNumber_diagonal_nonMultDuration]
  norm_num
/-- Non-multiplicativity $\rho(Q C) \ne \rho(Q)\, \rho(C)$ on `Fin 2`. -/
theorem basicReproductionNumber_nonMult_susceptibility_ne_mul :
    basicReproductionNumber (susceptibilityNextGen nonMultSusceptibility nonMultContact) ≠
      basicReproductionNumber (Matrix.diagonal nonMultSusceptibility) *
        basicReproductionNumber nonMultContact := by
  have hirr := isIrreducible_susceptibilityNextGen nonMultSusceptibility_pos
    isIrreducible_nonMultContact
  have hle : basicReproductionNumber
      (susceptibilityNextGen nonMultSusceptibility nonMultContact) ≤ 5 := by
    rw [basicReproductionNumber_def]
    refine (hirr.perronRoot_le_sup'_div_mulVec (w := ![2, 1])
      (fun i ↦ by fin_cases i <;> norm_num)).trans (Finset.sup'_le _ _ fun i _ ↦ ?_)
    fin_cases i <;>
      norm_num [susceptibilityNextGen, nonMultSusceptibility, nonMultContact, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  rw [basicReproductionNumber_diagonal_nonMultSusceptibility,
    basicReproductionNumber_nonMultContact]
  linarith
end NonMultWitness
end NonMultiplicativity

end Papers.arxiv_2607_03979.EpidemicEigenstructure
