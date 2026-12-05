module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.Probability.RandomMatrixUniversality.HCIZ
public import Papers.arxiv_2603_12438.RootData
public import Papers.arxiv_2603_12438.SklyaninIntegral

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Hermitian Matrix Model with an External Source (Section 2.2)

Formalization of Subsection 2.2 of Taro Kimura, *"Determinantal formulas for Sklyanin--Whittaker
integrals"* (`arXiv:2603.12438v1`), on the genuine $n \times n$ Hermitian matrix space
$\mathsf{H}_n = \{H \in \mathbb{C}^{n \times n} \mid H = H^\dagger\}$:

* `HermitianMatrix`, `hermitianMatrixCoordEquiv`, `hermitianMatrixMeasure`, `hermitianTraceFn`:
  real linear coordinate isomorphism $\mathsf{H}_n \simeq \mathbb{R}^{n^2}$, flat Lebesgue measure
  $\mathrm{d}H$ on $\mathsf{H}_n$, and spectral trace $\mathrm{tr}\, V(H) = \sum_{i=1}^n
  V(\lambda_i(H))$.
* `matrixExternalSourceIntegral`: matrix integral with an external source
  $Z_{\mathsf{H}_n}(a) = \int_{\mathsf{H}_n} \mathrm{e}^{-\mathrm{tr}\, V(H) +
  \mathrm{tr}(HA)}\,\mathrm{d}H$ (eq. (2.16)).
* `hciz_formula_typeA`: Harish-Chandra--Itzykson--Zuber formula in type-$A_{n-1}$
  descending-exponent Vandermonde form (Lemma 2.7, eq. (2.17)).
* `matrixExternalSourceEigenvalueIntegral`, `matrixExternalSourceEigenvalueIntegral_def`,
  `matrixExternalSourceEigenvalueIntegral_eq_det`: eigenvalue integral and Andréief determinantal
  representation (eq. (2.18)).
* `matrixExternalSourceIntegral_eq_eigenvalueIntegral`: exact change-of-variables bridge
  identifying `matrixExternalSourceIntegral V a` with `matrixExternalSourceEigenvalueIntegral V a`
  up to $\pi^{n(n-1)/2} / \mathsf{G}(n+1)$ via the GUE+source joint eigenvalue density.
* `matrixExternalSource_weylVector_eq_sw` and `matrixExternalSourceIntegral_weylVector_eq_sw`:
  specialization at $A = \mathrm{diag}(\rho)$ and identification with `sklyaninWhittakerIntegral .A`
  (Proposition 2.8, eqs. (2.19)–(2.20)).
* `matrixExternalSourceIntegral_gaussian_fin_two`: non-vacuity and exact Gaussian evaluation for
  $n = 2$ and $V(x) = x^2 / 2$.
-/

public section

namespace Papers.arxiv_2603_12438

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-! ### Genuine Hermitian matrix space, Lebesgue measure, and external-source integral -/

/-- The real vector space $\mathsf{H}_n = \{H \in \mathbb{C}^{n \times n} \mid H = H^\dagger\}$
of $n \times n$ complex Hermitian matrices. -/
abbrev HermitianMatrix (n : ℕ) :=
  selfAdjoint (Matrix (Fin n) (Fin n) ℂ)

/-- Canonical $\mathbb{R}$-linear coordinate isomorphism $\mathsf{H}_n \simeq_{\mathbb{R}}
\mathbb{R}^{n \times n}$, sending $H$ to its real diagonal entries, real parts of strictly upper
entries, and imaginary parts of strictly upper entries. -/
@[expose] noncomputable def hermitianMatrixCoordEquiv (n : ℕ) :
    HermitianMatrix n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun H p :=
    if p.1 = p.2 then (H.1 p.1 p.1).re
    else if p.1 < p.2 then (H.1 p.1 p.2).re
    else (H.1 p.2 p.1).im
  map_add' H₁ H₂ := by
    ext ⟨i, j⟩
    simp only [Pi.add_apply, AddSubgroup.coe_add, Matrix.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> ring
  map_smul' c H := by
    ext ⟨i, j⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, selfAdjoint.val_smul,
      Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    split_ifs <;> ring
  invFun g := ⟨Matrix.of fun i j ↦
      if i = j then (g (i, i) : ℂ)
      else if i < j then (g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)
      else (g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ), by
    rw [selfAdjoint.mem_iff]; ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.ne', h.not_gt, sub_eq_add_neg]
    · simp
    · simp [h, h.ne, h.ne', h.not_gt, sub_eq_add_neg]⟩
  left_inv H := by
    apply Subtype.ext; ext i j
    have hH : star H.1 = H.1 := selfAdjoint.mem_iff.mp H.prop
    have hentry (a b : Fin n) : star (H.1 b a) = H.1 a b := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
        congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hH
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [Matrix.of_apply, hlt.ne, ↓reduceIte, hlt, hlt.ne', hlt.not_gt]
      simpa [mul_comm] using Complex.re_add_im (H.1 i j)
    · simp only [Matrix.of_apply, ↓reduceIte]
      have him : (H.1 i i).im = 0 := by
        have h := congrArg Complex.im (hentry i i)
        simp only [Complex.star_def, Complex.conj_im] at h; linarith
      exact Complex.ext (by simp) (by simp [him])
    · simp only [Matrix.of_apply, hgt.ne', ↓reduceIte, hgt.not_gt, hgt]
      rw [← hentry i j, Complex.star_def]
      exact Complex.ext (by simp [hgt.ne]) (by simp [hgt.ne])
  right_inv g := by
    ext ⟨i, j⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · simp
    · simp [hgt.ne, hgt.ne', hgt.not_gt, hgt]

/-- Evaluation of `hermitianMatrixCoordEquiv`. -/
@[simp]
theorem hermitianMatrixCoordEquiv_apply (n : ℕ) (H : HermitianMatrix n) (p : Fin n × Fin n) :
    hermitianMatrixCoordEquiv n H p =
      if p.1 = p.2 then (H.1 p.1 p.1).re
      else if p.1 < p.2 then (H.1 p.1 p.2).re
      else (H.1 p.2 p.1).im := rfl

/-- Evaluation of `(hermitianMatrixCoordEquiv n).symm` entrywise. -/
@[simp]
theorem hermitianMatrixCoordEquiv_symm_apply (n : ℕ) (g : Fin n × Fin n → ℝ) (i j : Fin n) :
    ((hermitianMatrixCoordEquiv n).symm g).1 i j =
      if i = j then (g (i, i) : ℂ)
      else if i < j then (g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)
      else (g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ) := rfl

/-- `hermitianMatrixCoordEquiv n` is continuous. -/
@[fun_prop]
theorem continuous_hermitianMatrixCoordEquiv (n : ℕ) :
    Continuous (hermitianMatrixCoordEquiv n) := by
  refine continuous_pi fun p ↦ ?_
  simp only [hermitianMatrixCoordEquiv_apply]
  have heval (a b : Fin n) : Continuous (fun H : HermitianMatrix n ↦ H.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  split_ifs
  · exact Complex.continuous_re.comp (heval p.1 p.1)
  · exact Complex.continuous_re.comp (heval p.1 p.2)
  · exact Complex.continuous_im.comp (heval p.2 p.1)

/-- `(hermitianMatrixCoordEquiv n).symm` is continuous. -/
@[fun_prop]
theorem continuous_hermitianMatrixCoordEquiv_symm (n : ℕ) :
    Continuous (hermitianMatrixCoordEquiv n).symm := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  change Continuous fun g : Fin n × Fin n → ℝ ↦
    if i = j then (g (i, i) : ℂ) else if i < j then
      (g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)
    else (g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)
  split_ifs <;> fun_prop

/-- `hermitianMatrixCoordEquiv n` is measurable. -/
@[fun_prop]
theorem measurable_hermitianMatrixCoordEquiv (n : ℕ) :
    Measurable (hermitianMatrixCoordEquiv n) :=
  (continuous_hermitianMatrixCoordEquiv n).measurable

/-- `(hermitianMatrixCoordEquiv n).symm` is measurable. -/
@[fun_prop]
theorem measurable_hermitianMatrixCoordEquiv_symm (n : ℕ) :
    Measurable (hermitianMatrixCoordEquiv n).symm :=
  (continuous_hermitianMatrixCoordEquiv_symm n).measurable

/-- Lebesgue measure $\mathrm{d}H = \prod_{i=1}^n \mathrm{d}H_{ii} \prod_{i < j}
\mathrm{d}(\mathrm{Re}\, H_{ij}) \mathrm{d}(\mathrm{Im}\, H_{ij})$ on $\mathsf{H}_n$. -/
@[expose] noncomputable def hermitianMatrixMeasure (n : ℕ) : Measure (HermitianMatrix n) :=
  Measure.map (hermitianMatrixCoordEquiv n).symm volume

/-- Spectral trace functional $\mathrm{tr}\, V(H) = \sum_{i=1}^n V(\lambda_i(H))$ on
$\mathsf{H}_n$. -/
@[expose] noncomputable def hermitianTraceFn (V : ℝ → ℝ) {n : ℕ} (H : HermitianMatrix n) : ℝ :=
  ∑ i : Fin n, V ((IsSelfAdjoint.isHermitian (selfAdjoint.mem_iff.mp H.prop)).eigenvalues₀
    (finCongr (Fintype.card_fin n).symm i))

/-- Hermitian matrix integral with an external source $A = \mathrm{diag}(a_1, \ldots, a_n)$
(eq. (2.16)): $Z_{\mathsf{H}_n}(a) = \int_{\mathsf{H}_n} \mathrm{e}^{-\mathrm{tr}\, V(H) +
\mathrm{tr}(HA)} \,\mathrm{d}H$. -/
@[expose] noncomputable def matrixExternalSourceIntegral {n : ℕ} (V : ℝ → ℝ)
    (a : Fin n → ℝ) : ℝ :=
  ∫ H : HermitianMatrix n,
    Real.exp (-hermitianTraceFn V H +
      ((H.1 * Matrix.diagonal fun i ↦ (a i : ℂ)).trace.re))
    ∂hermitianMatrixMeasure n

/-! ### HCIZ formula, eigenvalue integral, and determinantal evaluation -/

private lemma card_Ioi_sum_eq (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.Ioi (Fin.last m)).card = 0 := by simp
    have hcast : ∀ i : Fin m, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := fun i ↦ by
      rw [Fin.card_Ioi, Fin.card_Ioi]; simp only [Fin.val_castSucc]; omega
    simp_rw [hcast]
    rw [hlast, add_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ih]
    have h1' : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
    have h2' : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (Nat.mul_comm (m + 1) m ▸ even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have hquad : m * (m - 1) + 2 * m = (m + 1) * m := by
      cases m with | zero => simp | succ k => simp; ring
    simp only [Nat.add_sub_cancel]; linarith

private lemma det_vandermonde_desc_eq_neg_one_pow_mul {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det =
      (-1 : ℝ) ^ (n * (n - 1) / 2) * (Matrix.of fun i j : Fin n ↦ x i ^ j.1).det := by
  have h1 := additiveRootProd_A_eq_det x
  simp only [additiveRootProd_def] at h1
  rw [← h1, ← prod_Ioi_sub_eq_det_vandermonde]
  rw [show ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((-1 : ℝ) * (x j - x i)) from
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (Finset.Ioi i).card) (-1 : ℝ),
    card_Ioi_sum_eq]

private lemma sign_revPerm_real (n : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) = (-1 : ℝ) ^ (n * (n - 1) / 2) := by
  have h1 := det_vandermonde_desc_eq_neg_one_pow_mul (fun i : Fin n ↦ (i.1 : ℝ))
  have h2 : (Matrix.of fun i j : Fin n ↦ (i.1 : ℝ) ^ (n - 1 - j.1)).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
        (Matrix.of fun i j : Fin n ↦ (i.1 : ℝ) ^ j.1).det := by
    have hmat : (Matrix.of fun i j : Fin n ↦ (i.1 : ℝ) ^ (n - 1 - j.1)) =
        (Matrix.vandermonde (fun i : Fin n ↦ (i.1 : ℝ))).submatrix id Fin.revPerm := by
      ext i j; simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply,
        id_eq, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    rw [hmat, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]; rfl
  have hne : (Matrix.of fun i j : Fin n ↦ (i.1 : ℝ) ^ j.1).det ≠ 0 := by
    rw [← prod_Ioi_sub_eq_det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Finset.mem_Ioi, Fin.lt_def] at hj
    exact sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr hj))
  exact mul_right_cancel₀ hne (h2.symm.trans h1)

private lemma neg_one_pow_tri_sq (n : ℕ) :
    (-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ (n * (n - 1) / 2) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- **Lemma 2.7** (Harish-Chandra--Itzykson--Zuber formula of type $A_{n-1}$, eq. (2.17)):
for distinct spectra $a, b : \mathrm{Fin}\, n \to \mathbb{R}$,
$\int_{\mathrm{U}(n)} \mathrm{e}^{\mathrm{tr}\, U A U^\dagger B}\,\mathrm{d}U =
\frac{\mathsf{G}(n+1)}{\Delta(A)\Delta(B)} \det_{1 \le i,j \le n} \mathrm{e}^{a_i b_j}$. -/
theorem hciz_formula_typeA {n : ℕ} {a b : Fin n → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ProbabilityTheory.hcizIntegral a b =
      Real.barnesG ((n : ℝ) + 1) /
        ((Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det *
          (Matrix.of fun i j : Fin n ↦ b i ^ (n - 1 - j.1)).det) *
        (Matrix.of fun i j : Fin n ↦ Real.exp (a i * b j)).det := by
  have hva : (Matrix.of fun i j : Fin n ↦ a i ^ j.1) = Matrix.vandermonde a := by
    ext i j; simp
  have hvb : (Matrix.of fun i j : Fin n ↦ b i ^ j.1) = Matrix.vandermonde b := by
    ext i j; simp
  have hprod : (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det *
      (Matrix.of fun i j : Fin n ↦ b i ^ (n - 1 - j.1)).det =
      (Matrix.vandermonde a).det * (Matrix.vandermonde b).det := by
    rw [det_vandermonde_desc_eq_neg_one_pow_mul a, det_vandermonde_desc_eq_neg_one_pow_mul b,
      hva, hvb]
    calc _ = ((-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ (n * (n - 1) / 2)) *
            ((Matrix.vandermonde a).det * (Matrix.vandermonde b).det) := by ring
      _ = _ := by rw [neg_one_pow_tri_sq, one_mul]
  rw [ProbabilityTheory.hcizIntegral_eq_det_div_det_vandermonde ha hb,
    ← hprod, Real.barnesG_nat_add_one, ← Fin.prod_univ_eq_prod_range, div_mul_eq_mul_div]

/-- Eigenvalue integral representation of the Hermitian matrix integral with an external source
$A = \mathrm{diag}(a_1, \ldots, a_n)$ (eq. (2.18)):
$Z_{\mathsf{H}_n}(a) = \frac{\mathsf{G}(n+1)}{n!\,\Delta(A)}
\int_{\mathbb{R}^n} \Delta(x) \det_{i,j} \mathrm{e}^{x_i a_j} \prod_{i=1}^n \mathrm{e}^{-V(x_i)}
\,\mathrm{d}x_i$. -/
@[expose] noncomputable def matrixExternalSourceEigenvalueIntegral {n : ℕ} (V : ℝ → ℝ)
    (a : Fin n → ℝ) : ℝ :=
  (Real.barnesG ((n : ℝ) + 1) /
    ((n.factorial : ℝ) * (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det)) *
    ∫ x : Fin n → ℝ,
      (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
        (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
        ∏ i : Fin n, Real.exp (-V (x i))

/-- Definitional unfolding of `matrixExternalSourceEigenvalueIntegral`. -/
theorem matrixExternalSourceEigenvalueIntegral_def {n : ℕ} (V : ℝ → ℝ) (a : Fin n → ℝ) :
    matrixExternalSourceEigenvalueIntegral V a =
      (Real.barnesG ((n : ℝ) + 1) /
        ((n.factorial : ℝ) * (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det)) *
        ∫ x : Fin n → ℝ,
          (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
            (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
            ∏ i : Fin n, Real.exp (-V (x i)) := rfl

/-- Determinantal evaluation of `matrixExternalSourceEigenvalueIntegral` via Andréief's identity
(eq. (2.18)):
$Z_{\mathsf{H}_n}(a) = (-1)^{n(n-1)/2} \frac{\mathsf{G}(n+1)}{\Delta(A)}
\det_{0 \le i,j \le n-1}
\left(\int_{\mathbb{R}} x^i \mathrm{e}^{-V(x) + x a_j}\,\mathrm{d}x\right)$. -/
theorem matrixExternalSourceEigenvalueIntegral_eq_det {n : ℕ} {V : ℝ → ℝ} {a : Fin n → ℝ}
    (hV : ∀ i j : Fin n, Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (-V x + x * a j))) :
    matrixExternalSourceEigenvalueIntegral V a =
      (-1 : ℝ) ^ (n * (n - 1) / 2) *
        (Real.barnesG ((n : ℝ) + 1) / (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det) *
        (Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, x ^ i.1 * Real.exp (-V x + x * a j)).det := by
  let f : Fin n → ℝ → ℝ := fun i t ↦ t ^ i.1
  let g : Fin n → ℝ → ℝ := fun j t ↦ Real.exp (-V t + t * a j)
  have hpt (x : Fin n → ℝ) :
      (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
        (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
        ∏ i : Fin n, Real.exp (-V (x i)) =
      (-1 : ℝ) ^ (n * (n - 1) / 2) *
        ((Matrix.of fun i j : Fin n ↦ f i (x j)).det *
          (Matrix.of fun i j : Fin n ↦ g i (x j)).det) := by
    have hf_det : (Matrix.of fun i j : Fin n ↦ x i ^ j.1).det =
        (Matrix.of fun i j : Fin n ↦ f i (x j)).det := by rw [← Matrix.det_transpose]; rfl
    have hg_det : (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
        ∏ i : Fin n, Real.exp (-V (x i)) = (Matrix.of fun i j : Fin n ↦ g i (x j)).det := by
      rw [mul_comm, ← Matrix.det_mul_column, ← Matrix.det_transpose]
      congr 1; ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, g, ← Real.exp_add]
    rw [det_vandermonde_desc_eq_neg_one_pow_mul, hf_det]
    calc _ = (-1 : ℝ) ^ (n * (n - 1) / 2) * ((Matrix.of fun i j : Fin n ↦ f i (x j)).det *
            ((Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
              ∏ i : Fin n, Real.exp (-V (x i)))) := by ring
      _ = _ := by rw [hg_det]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  simp_rw [matrixExternalSourceEigenvalueIntegral_def, hpt]
  rw [integral_const_mul, hvol, ← andreief_formula hV, div_eq_mul_inv, div_eq_mul_inv,
    _root_.mul_inv_rev]; ring

/-! ### Bridging `matrixExternalSourceIntegral` on `HermitianMatrix n` to eigenvalue space -/

private noncomputable def unscaledHermitian (n : ℕ) (g : Fin n × Fin n → ℝ) :
    HermitianMatrix n :=
  ⟨(Real.sqrt n : ℂ) • TauCeti.Probability.gaussianEnsemble 2 n g,
    selfAdjoint.mem_iff.mpr <| Matrix.isHermitian_iff_isSelfAdjoint.mp <|
      (TauCeti.Probability.isHermitian_gaussianEnsemble 2 n g).smul
        (Complex.conj_ofReal (Real.sqrt n))⟩

private lemma measurable_unscaledHermitian (n : ℕ) : Measurable (unscaledHermitian n) :=
  ((TauCeti.Probability.continuous_gaussianEnsemble (β := 2) (n := n)).const_smul
    (Real.sqrt n : ℂ)).measurable.subtype_mk

private lemma sqrt_nat_ne_zero {n : ℕ} (hn : 1 ≤ n) : (Real.sqrt n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'

private lemma unscaledHermitian_diag {n : ℕ} (hn : 1 ≤ n) (g : Fin n × Fin n → ℝ) (i : Fin n) :
    (unscaledHermitian n g).1 i i = (g (i, i) : ℂ) := by
  simp only [unscaledHermitian, Matrix.smul_apply, smul_eq_mul,
    TauCeti.Probability.gaussianEnsemble_apply_self_of_ne_one (β := 2) g (by decide) i]
  rw [← mul_assoc, mul_inv_cancel₀ (sqrt_nat_ne_zero hn), one_mul]

private lemma unscaledHermitian_lt {n : ℕ} (hn : 1 ≤ n) (g : Fin n × Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    (unscaledHermitian n g).1 i j =
      ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)) / (Real.sqrt 2 : ℝ) := by
  simp only [unscaledHermitian, Matrix.smul_apply, smul_eq_mul,
    TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_ne_one (β := 2) g (by decide) hij]
  rw [← mul_assoc, mul_inv_cancel₀ (sqrt_nat_ne_zero hn), one_mul]

private lemma unscaledHermitian_gt {n : ℕ} (hn : 1 ≤ n) (g : Fin n × Fin n → ℝ)
    {i j : Fin n} (hji : j < i) :
    (unscaledHermitian n g).1 i j =
      ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)) / (Real.sqrt 2 : ℝ) := by
  simp only [unscaledHermitian, Matrix.smul_apply, smul_eq_mul,
    TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_ne_one (β := 2) g (by decide) hji]
  rw [← mul_assoc, mul_inv_cancel₀ (sqrt_nat_ne_zero hn), one_mul]

private noncomputable def gueCoordScale (n : ℕ) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then 1 else (Real.sqrt 2)⁻¹

private lemma hermitianCoord_unscaledHermitian {n : ℕ} (hn : 1 ≤ n) (g : Fin n × Fin n → ℝ) :
    hermitianMatrixCoordEquiv n (unscaledHermitian n g) =
      Matrix.toLin' (Matrix.diagonal (gueCoordScale n)) g := by
  ext ⟨i, j⟩
  rw [hermitianMatrixCoordEquiv_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  simp only [gueCoordScale]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte, hlt, unscaledHermitian_lt hn g hlt, div_eq_mul_inv,
      ← Complex.ofReal_inv]
    rw [mul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · simp only [↓reduceIte, unscaledHermitian_diag hn g i, Complex.ofReal_re, one_mul]
  · simp only [hgt.ne', ↓reduceIte, hgt.not_gt, unscaledHermitian_lt hn g hgt,
      div_eq_mul_inv, ← Complex.ofReal_inv]
    rw [mul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), Complex.im_ofReal_mul, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring

private lemma prod_gueCoordScale_inv (n : ℕ) :
    ∏ p : Fin n × Fin n, (gueCoordScale n p)⁻¹ = (2 : ℝ) ^ (n * (n - 1) / 2) := by
  have hfac (p : Fin n × Fin n) :
      (gueCoordScale n p)⁻¹ = if p.1 = p.2 then (1 : ℝ) else Real.sqrt 2 := by
    simp only [gueCoordScale]; split_ifs <;> simp
  simp_rw [hfac]
  have hflt : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card = n * (n - 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
      have himg : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin n ↦ (i, i)) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
    simp only [not_ne_iff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcomp
    rw [hdiag] at hcomp
    cases n with
    | zero => simp at hcomp ⊢
    | succ m =>
      have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      rw [Nat.add_sub_cancel]; omega
  have hprod_ite : ∏ p : Fin n × Fin n, (if p.1 = p.2 then (1 : ℝ) else Real.sqrt 2) =
      ∏ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), Real.sqrt 2 := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
  have hpow : (Real.sqrt 2) ^ (n * (n - 1)) = (2 : ℝ) ^ (n * (n - 1) / 2) := by
    conv_lhs => rw [← heven, pow_mul, Real.sq_sqrt two_pos.le]
  rw [hprod_ite, Finset.prod_const, hflt, hpow]

private lemma map_unscaledHermitian_volume {n : ℕ} (hn : 1 ≤ n) :
    Measure.map (unscaledHermitian n) volume =
      ENNReal.ofReal ((2 : ℝ) ^ (n * (n - 1) / 2)) • hermitianMatrixMeasure n := by
  let D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := Matrix.diagonal (gueCoordScale n)
  have hD_pos : 0 < D.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun p _ ↦ by simp only [gueCoordScale]; split_ifs <;> positivity
  have hD_inv : |D.det⁻¹| = (2 : ℝ) ^ (n * (n - 1) / 2) := by
    rw [abs_of_pos (inv_pos.mpr hD_pos), Matrix.det_diagonal, ← Finset.prod_inv_distrib,
      prod_gueCoordScale_inv]
  have hcomp : unscaledHermitian n = (hermitianMatrixCoordEquiv n).symm ∘ (Matrix.toLin' D) := by
    ext g : 1
    exact ((hermitianMatrixCoordEquiv n).symm_apply_apply _).symm.trans
      (congrArg (hermitianMatrixCoordEquiv n).symm (hermitianCoord_unscaledHermitian hn g))
  rw [hcomp, ← Measure.map_map (measurable_hermitianMatrixCoordEquiv_symm n)
      ((Matrix.toLin' D).continuous_of_finiteDimensional.measurable),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hD_pos.ne', hD_inv,
    Measure.map_smul, hermitianMatrixMeasure]
  exact (measurable_hermitianMatrixCoordEquiv_symm n).aemeasurable

private noncomputable def hermEig {n : ℕ} (H : HermitianMatrix n) : Fin n → ℝ :=
  fun j ↦ (IsSelfAdjoint.isHermitian (selfAdjoint.mem_iff.mp H.prop)).eigenvalues₀
    (finCongr (Fintype.card_fin n).symm j)

private lemma continuous_hermEig (n : ℕ) : Continuous (hermEig (n := n)) :=
  continuous_pi fun _ ↦ (continuous_apply _).comp
    ((Matrix.continuous_eigenvalues₀ (n := Fin n) (𝕜 := ℂ)).comp
      (continuous_subtype_val.subtype_mk _))

private lemma measurable_hermEig (n : ℕ) : Measurable (hermEig (n := n)) :=
  (continuous_hermEig n).measurable

private lemma sum_sq_eq_trace_sq_unscaledHermitian {n : ℕ} (hn : 1 ≤ n) (y : Fin n × Fin n → ℝ) :
    ∑ p : Fin n × Fin n, y p ^ 2 =
      (((unscaledHermitian n y).1 * (unscaledHermitian n y).1).trace).re := by
  have hH := IsSelfAdjoint.isHermitian (selfAdjoint.mem_iff.mp (unscaledHermitian n y).prop)
  have htr : ((unscaledHermitian n y).1 * (unscaledHermitian n y).1).trace.re =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((unscaledHermitian n y).1 i j) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : (unscaledHermitian n y).1 j i = star ((unscaledHermitian n y).1 i j) := by
      simpa [Matrix.conjTranspose_apply] using
        (congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M j i) hH.eq).symm
    rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hnormSq (u v : ℝ) :
      Complex.normSq (((u : ℂ) + Complex.I * (v : ℂ)) / (Real.sqrt 2 : ℝ)) =
        u ^ 2 / 2 + v ^ 2 / 2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt two_pos.le,
      Complex.normSq_apply]
    simp; ring
  have hentry (i j : Fin n) :
      Complex.normSq ((unscaledHermitian n y).1 i j) = y (i, j) ^ 2 / 2 + y (j, i) ^ 2 / 2 := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [unscaledHermitian_lt hn y hlt, hnormSq]
    · rw [unscaledHermitian_diag hn y i, Complex.normSq_ofReal]; ring
    · rw [unscaledHermitian_gt hn y hgt]
      simpa [sub_eq_add_neg, mul_neg, add_comm] using hnormSq (y (j, i)) (-y (i, j))
  rw [htr, Fintype.sum_prod_type]
  simp_rw [hentry, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ y (j, i) ^ 2 / 2), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_mul_self_eq_sum_hermEig_sq {n : ℕ} (H : HermitianMatrix n) :
    ((H.1 * H.1).trace).re = ∑ i : Fin n, hermEig H i ^ 2 := by
  have hH := IsSelfAdjoint.isHermitian (selfAdjoint.mem_iff.mp H.prop)
  have hpow : H.1 * H.1 = H.1 ^ 2 := (pow_two H.1).symm
  have htr := congrArg Complex.re (hH.trace_pow_eq_sum_eigenvalues_pow 2)
  rw [← hpow, Complex.re_sum] at htr
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Matrix.IsHermitian.eigenvalues] at htr
  rw [htr]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
    (fun k ↦ hH.eigenvalues₀ k ^ 2)).trans
    (Equiv.sum_comp (finCongr (Fintype.card_fin n).symm)
      (fun k ↦ hH.eigenvalues₀ k ^ 2)).symm

private lemma trace_unscaledHermitian_mul_diagonal {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n × Fin n → ℝ) (a : Fin n → ℝ) :
    (((unscaledHermitian n y).1 * Matrix.diagonal fun i ↦ (a i : ℂ)).trace).re =
      ∑ i : Fin n, y (i, i) * a i := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, unscaledHermitian_diag hn y i, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private noncomputable def radialCutoff (R : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, max 0 (min 1 ((R : ℝ) + 1 - |x i|))

private lemma radialCutoff_nonneg (R : ℕ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ radialCutoff R x :=
  Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _

private lemma radialCutoff_le_one (R : ℕ) {n : ℕ} (x : Fin n → ℝ) : radialCutoff R x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ le_max_left 0 _)
    (fun _ _ ↦ max_le zero_le_one (min_le_left 1 _))

private lemma radialCutoff_mono {n : ℕ} (x : Fin n → ℝ) :
    Monotone (fun R : ℕ ↦ radialCutoff R x) := fun R₁ R₂ hR ↦
  Finset.prod_le_prod₀ (fun _ _ ↦ le_max_left 0 _) fun i _ ↦
    max_le_max le_rfl (min_le_min le_rfl (by have : (R₁ : ℝ) ≤ R₂ := Nat.cast_le.mpr hR; linarith))

private lemma continuous_radialCutoff (R : ℕ) (n : ℕ) : Continuous (radialCutoff R (n := n)) := by
  unfold radialCutoff
  fun_prop

private lemma tendsto_radialCutoff {n : ℕ} (x : Fin n → ℝ) :
    Filter.Tendsto (fun R : ℕ ↦ radialCutoff R x) Filter.atTop (nhds 1) := by
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (∑ i : Fin n, |x i|)
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩)
  symm; refine Finset.prod_eq_one fun i _ ↦ ?_
  have hle : |x i| ≤ (R : ℝ) :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)).trans
      (hR₀.trans (Nat.cast_le.mpr hR))
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma integrable_vandermonde_exp_mul_exp_neg {n : ℕ} {V : ℝ → ℝ} {a : Fin n → ℝ}
    (hV : ∀ i j : Fin n, Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (-V x + x * a j))) :
    Integrable (fun x : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ∏ i : Fin n, ‖x i ^ (n - 1 - (σ i).1) * Real.exp (-V (x i) + x i * a (τ i))‖) := by
  refine integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ ?_
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  rw [hvol]
  refine Integrable.fintype_prod
    (f := fun (i : Fin n) (t : ℝ) ↦ ‖t ^ (n - 1 - (σ i).1) * Real.exp (-V t + t * a (τ i))‖)
    (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) fun i ↦ ?_
  let k : Fin n := ⟨n - 1 - (σ i).1, by have := (σ i).2; omega⟩
  exact (hV k (τ i)).norm

private lemma vandermondeProd_eq_det_desc {n : ℕ} (x : Fin n → ℝ) :
    ProbabilityTheory.vandermondeProd x =
      (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det := by
  rw [ProbabilityTheory.vandermondeProd_eq_prod]
  have h1 := additiveRootProd_A_eq_det x
  simp only [additiveRootProd_def] at h1
  rw [← h1]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ext j; simp

private lemma cast_choose2 (n : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
  have hr : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, h2]
    cases n with | zero => simp | succ m => push_cast; ring
  linarith

private lemma pow_two_pi_identity (n : ℕ) :
    (2 : ℝ) ^ (n * (n - 1) / 2) * (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (Real.pi ^ (n * (n - 1) / 2))⁻¹ := by
  rw [← Real.rpow_natCast 2, ← Real.rpow_natCast Real.pi, cast_choose2,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg Real.pi_pos.le]
  calc (2 : ℝ) ^ (((n : ℝ) ^ 2 - n) / 2) *
        ((2 : ℝ) ^ (-(n : ℝ) ^ 2 / 2) * Real.pi ^ (-(n : ℝ) ^ 2 / 2))
    _ = ((2 : ℝ) ^ (((n : ℝ) ^ 2 - n) / 2) * (2 : ℝ) ^ (-(n : ℝ) ^ 2 / 2)) *
          Real.pi ^ (-(n : ℝ) ^ 2 / 2) := by ring
    _ = (2 : ℝ) ^ (-(n : ℝ) / 2) *
          (Real.pi ^ (-(n : ℝ) / 2) * Real.pi ^ (-(((n : ℝ) ^ 2 - n) / 2))) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add Real.pi_pos]
        congr 2
        · ring
        · ring
    _ = _ := by ring

private lemma bounded_cutoff_weight {n : ℕ} {V : ℝ → ℝ} (hV_cont : Continuous V) (R : ℕ) :
    ∃ M : ℝ, ∀ x : Fin n → ℝ,
      |radialCutoff R x * ∏ i : Fin n, Real.exp (-V (x i) + x i ^ 2 / 2)| ≤ M := by
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(R : ℝ) - 1) ((R : ℝ) + 1)
  have hcont : Continuous fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-V (x i) + x i ^ 2 / 2) := by
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 C, fun x ↦ ?_⟩
  by_cases hx : x ∈ box
  · rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
    exact (mul_le_mul (radialCutoff_le_one R x) (hC x hx) (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact le_max_right 0 C)
  · simp only [box, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and_or, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    have hle : (R : ℝ) + 1 - |x i| ≤ 0 := by
      rcases hi with hlt | hlt
      · linarith [neg_le_abs (x i)]
      · linarith [le_abs_self (x i)]
    have hcut0 : radialCutoff R x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ((min_le_right 1 _).trans hle))
    simp [hcut0]

private noncomputable def extSourceIntegrand {n : ℕ} (V : ℝ → ℝ) (a : Fin n → ℝ)
    (H : HermitianMatrix n) : ℝ :=
  Real.exp (-hermitianTraceFn V H + ((H.1 * Matrix.diagonal fun i ↦ (a i : ℂ)).trace).re)

private lemma measurable_extSourceIntegrand {n : ℕ} {V : ℝ → ℝ} (hV_cont : Continuous V)
    (a : Fin n → ℝ) : Measurable (extSourceIntegrand V a) := by
  have htr : Measurable fun H : HermitianMatrix n ↦
      ((H.1 * Matrix.diagonal fun i ↦ (a i : ℂ)).trace).re := by
    refine Complex.continuous_re.measurable.comp ?_
    have htr_eq : (fun H : HermitianMatrix n ↦
        (H.1 * Matrix.diagonal fun i ↦ (a i : ℂ)).trace) =
        fun H ↦ ∑ i : Fin n, (H.1 * Matrix.diagonal fun i ↦ (a i : ℂ)) i i := rfl
    rw [htr_eq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_subtype_coe).mul measurable_const
  have hV_eig : Measurable fun H : HermitianMatrix n ↦ hermitianTraceFn V H :=
    Finset.measurable_sum _ fun i _ ↦
      hV_cont.measurable.comp ((measurable_pi_apply i).comp (measurable_hermEig n))
  exact (hV_eig.neg.add htr).exp

private noncomputable def evalIntegrand {n : ℕ} (V : ℝ → ℝ) (a : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (Real.pi ^ (n * (n - 1) / 2) /
      ((n.factorial : ℝ) * (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det)) *
    ((Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
      (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
      ∏ i : Fin n, Real.exp (-V (x i)))

private lemma det_exp_sub_sq_div_two_mul {n : ℕ} (hn : 1 ≤ n) (a x : Fin n → ℝ) (V : ℝ → ℝ)
    (R : ℕ) :
    (Matrix.of fun i j : Fin n ↦
        Real.exp (-(n : ℝ) / (2 * (n : ℝ)) * (x i - a j) ^ 2)).det *
        (radialCutoff R x * ∏ i : Fin n, Real.exp (-V (x i) + x i ^ 2 / 2)) =
      Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) *
        ((Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
          (∏ i : Fin n, Real.exp (-V (x i))) * radialCutoff R x) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmat : (Matrix.of fun i j : Fin n ↦
        Real.exp (-(n : ℝ) / (2 * (n : ℝ)) * (x i - a j) ^ 2)) =
      Matrix.of fun i j : Fin n ↦
        Real.exp (-(x i ^ 2 / 2)) * (Real.exp (-(a j ^ 2 / 2)) * Real.exp (x i * a j)) := by
    ext i j; simp only [Matrix.of_apply, ← Real.exp_add]; congr 1; field_simp [hnr]; ring
  have hdet_factor :
      (Matrix.of fun i j : Fin n ↦
          Real.exp (-(x i ^ 2 / 2)) * (Real.exp (-(a j ^ 2 / 2)) * Real.exp (x i * a j))).det =
        (∏ i : Fin n, Real.exp (-(x i ^ 2 / 2))) *
          (∏ j : Fin n, Real.exp (-(a j ^ 2 / 2))) *
          (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det := by
    let D₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.exp (-(x i ^ 2 / 2))
    let D₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j ↦ Real.exp (-(a j ^ 2 / 2))
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Real.exp (x i * a j)
    have hfac : (Matrix.of fun i j : Fin n ↦
          Real.exp (-(x i ^ 2 / 2)) * (Real.exp (-(a j ^ 2 / 2)) * Real.exp (x i * a j))) =
        D₁ * E * D₂ := by
      ext i j; simp only [D₁, D₂, E, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    ring
  have ha_exp : (∏ j : Fin n, Real.exp (-(a j ^ 2 / 2))) =
      Real.exp (-(∑ j : Fin n, a j ^ 2) / 2) := by
    rw [← Real.exp_sum]; congr 1; simp only [Finset.sum_neg_distrib, ← Finset.sum_div]; ring
  have hx_exp : (∏ i : Fin n, Real.exp (-(x i ^ 2 / 2))) *
        (∏ i : Fin n, Real.exp (-V (x i) + x i ^ 2 / 2)) =
      ∏ i : Fin n, Real.exp (-V (x i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hmat, hdet_factor, ha_exp]
  calc _ = Real.exp (-(∑ j : Fin n, a j ^ 2) / 2) *
          ((Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
            ((∏ i : Fin n, Real.exp (-(x i ^ 2 / 2))) *
              ∏ i : Fin n, Real.exp (-V (x i) + x i ^ 2 / 2)) * radialCutoff R x) := by ring
    _ = _ := by rw [hx_exp]

private lemma gaussian_diag_add_unscaled_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (g : Fin n × Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ (a i : ℂ)) +
        (Real.sqrt n : ℂ) • TauCeti.Probability.gaussianEnsemble 2 n g =
      (unscaledHermitian n (g + fun p ↦ if p.1 = p.2 then a p.1 else 0)).1 := by
  let c : Fin n × Fin n → ℝ := fun p ↦ if p.1 = p.2 then a p.1 else 0
  have hne := sqrt_nat_ne_zero hn
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, zero_add, unscaledHermitian_lt hn (g + c) hlt, Matrix.smul_apply,
      smul_eq_mul,
      TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_ne_one (β := 2) g (by decide) hlt,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp [c, hlt.ne, hlt.ne']
  · rw [ite_eq_left rfl, unscaledHermitian_diag hn (g + c) i, Matrix.smul_apply, smul_eq_mul,
      TauCeti.Probability.gaussianEnsemble_apply_self_of_ne_one (β := 2) g (by decide) i,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp [c, add_comm]
  · rw [ite_eq_right hgt.ne', zero_add, unscaledHermitian_gt hn (g + c) hgt, Matrix.smul_apply,
      smul_eq_mul,
      TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_ne_one (β := 2) g (by decide) hgt,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp [c, hgt.ne, hgt.ne']

private lemma lintegral_shifted_gaussian_eq_extSource {n : ℕ} (hn : 1 ≤ n) {V : ℝ → ℝ}
    (hV_cont : Continuous V) (a : Fin n → ℝ) (R : ℕ) :
    (∫⁻ g : Fin n × Fin n → ℝ,
        ENNReal.ofReal ((∏ p, ProbabilityTheory.gaussianPDFReal 0 1 (g p)) *
          (radialCutoff R (hermEig (unscaledHermitian n
            (g + fun p ↦ if p.1 = p.2 then a p.1 else 0))) *
            ∏ i : Fin n, Real.exp (-V (hermEig (unscaledHermitian n
              (g + fun p ↦ if p.1 = p.2 then a p.1 else 0)) i) +
              hermEig (unscaledHermitian n (g + fun p ↦ if p.1 = p.2 then a p.1 else 0)) i ^ 2 /
                2)))
        ∂volume) =
      ENNReal.ofReal (Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) *
          (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) * (2 : ℝ) ^ (n * (n - 1) / 2)) *
        ∫⁻ H : HermitianMatrix n,
          ENNReal.ofReal (radialCutoff R (hermEig H) * extSourceIntegrand V a H)
          ∂hermitianMatrixMeasure n := by
  let c : Fin n × Fin n → ℝ := fun p ↦ if p.1 = p.2 then a p.1 else 0
  let D_a : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (a i : ℂ)
  let fR (H : HermitianMatrix n) : ℝ := radialCutoff R (hermEig H) * extSourceIntegrand V a H
  have hfR_meas : Measurable fR :=
    ((continuous_radialCutoff R n).measurable.comp (measurable_hermEig n)).mul
      (measurable_extSourceIntegrand hV_cont a)
  rw [← lintegral_sub_right_eq_self _ c]
  have hrew (y : Fin n × Fin n → ℝ) :
      ENNReal.ofReal ((∏ p, ProbabilityTheory.gaussianPDFReal 0 1 ((y - c) p)) *
          (radialCutoff R (hermEig (unscaledHermitian n ((y - c) + c))) *
            ∏ i : Fin n, Real.exp (-V (hermEig (unscaledHermitian n ((y - c) + c)) i) +
              hermEig (unscaledHermitian n ((y - c) + c)) i ^ 2 / 2))) =
        ENNReal.ofReal (Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) *
          (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2)) * ENNReal.ofReal (fR (unscaledHermitian n y)) := by
    rw [sub_add_cancel]
    have hwG := TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin n × Fin n) (y - c)
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow] at hwG
    rw [hwG, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq_sub : ∑ p : Fin n × Fin n, (y - c) p ^ 2 =
        ∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2 -
          2 * (((unscaledHermitian n y).1 * D_a).trace).re + ∑ i : Fin n, a i ^ 2 := by
      have hs1 : ∑ p : Fin n × Fin n, (y - c) p ^ 2 =
          (∑ p, y p ^ 2) - 2 * (∑ p, y p * c p) + ∑ p, c p ^ 2 := by
        simp_rw [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc, ← Finset.mul_sum]
      have hs2 : ∑ p : Fin n × Fin n, y p * c p = ∑ i : Fin n, y (i, i) * a i := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by simp [c]
      have hs3 : ∑ p : Fin n × Fin n, c p ^ 2 = ∑ i : Fin n, a i ^ 2 := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by simp [c]
      rw [hs1, sum_sq_eq_trace_sq_unscaledHermitian hn, hs2,
        ← trace_unscaledHermitian_mul_diagonal hn y a, hs3,
        trace_mul_self_eq_sum_hermEig_sq (unscaledHermitian n y)]
    have hprod_exp : (∏ i : Fin n, Real.exp (-V (hermEig (unscaledHermitian n y) i) +
          hermEig (unscaledHermitian n y) i ^ 2 / 2)) =
        Real.exp (-hermitianTraceFn V (unscaledHermitian n y) +
          (∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2) / 2) := by
      rw [← Real.exp_sum]; congr 1
      simp only [hermitianTraceFn, hermEig, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_div]
    dsimp only [fR, extSourceIntegrand]
    rw [hsq_sub, hprod_exp]
    have hexp_mul : Real.exp (-((∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2 -
          2 * (((unscaledHermitian n y).1 * D_a).trace).re + ∑ i : Fin n, a i ^ 2) / 2)) *
        Real.exp (-hermitianTraceFn V (unscaledHermitian n y) +
          (∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2) / 2) =
        Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) *
          Real.exp (-hermitianTraceFn V (unscaledHermitian n y) +
            (((unscaledHermitian n y).1 * D_a).trace).re) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2 -
            2 * (((unscaledHermitian n y).1 * D_a).trace).re + ∑ i : Fin n, a i ^ 2) / 2) *
          (radialCutoff R (hermEig (unscaledHermitian n y)) *
            Real.exp (-hermitianTraceFn V (unscaledHermitian n y) +
              (∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2) / 2))
      _ = (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) * radialCutoff R (hermEig (unscaledHermitian n y)) *
            (Real.exp (-((∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2 -
                2 * (((unscaledHermitian n y).1 * D_a).trace).re + ∑ i : Fin n, a i ^ 2) / 2)) *
              Real.exp (-hermitianTraceFn V (unscaledHermitian n y) +
                (∑ i : Fin n, hermEig (unscaledHermitian n y) i ^ 2) / 2)) := by ring
      _ = _ := by rw [hexp_mul]; ring
  have hfR_comp_meas : Measurable fun y ↦ ENNReal.ofReal (fR (unscaledHermitian n y)) :=
    hfR_meas.ennreal_ofReal.comp (measurable_unscaledHermitian n)
  rw [lintegral_congr hrew, lintegral_const_mul _ hfR_comp_meas,
    ← lintegral_map hfR_meas.ennreal_ofReal (measurable_unscaledHermitian n),
    map_unscaledHermitian_volume hn, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma cutoff_rhs_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (Vfn : ℝ → ℝ) (R : ℕ) :
    ((n.factorial : ℝ) * ProbabilityTheory.vandermondeProd a)⁻¹ *
        ((n : ℝ) / (2 * Real.pi * (n : ℝ))) ^ ((n : ℝ) / 2) *
        ∫ x : Fin n → ℝ, ProbabilityTheory.vandermondeProd x *
          (Matrix.of fun i j : Fin n ↦
            Real.exp (-(n : ℝ) / (2 * (n : ℝ)) * (x i - a j) ^ 2)).det *
          (radialCutoff R x * ∏ i : Fin n, Real.exp (-Vfn (x i) + x i ^ 2 / 2)) =
      (Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) * (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) *
          (2 : ℝ) ^ (n * (n - 1) / 2)) *
        ∫ x : Fin n → ℝ, evalIntegrand Vfn a x * radialCutoff R x := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow2pi : ((n : ℝ) / (2 * Real.pi * (n : ℝ))) ^ ((n : ℝ) / 2) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [show (n : ℝ) / (2 * Real.pi * (n : ℝ)) = (2 * Real.pi)⁻¹ by
        field_simp [hnr, Real.pi_ne_zero],
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
  have hc₁_eq : (2 : ℝ) ^ (n * (n - 1) / 2) * (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) *
      Real.pi ^ (n * (n - 1) / 2) = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [pow_two_pi_identity, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), mul_one]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [vandermondeProd_eq_det_desc a, vandermondeProd_eq_det_desc x, hpow2pi,
    mul_assoc (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det,
    det_exp_sub_sq_div_two_mul hn a x Vfn R]
  dsimp only [evalIntegrand]
  calc ((n.factorial : ℝ) * (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det)⁻¹ *
        (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ((Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
          (Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) *
            ((Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
              (∏ i : Fin n, Real.exp (-Vfn (x i))) * radialCutoff R x)))
    _ = Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (((n.factorial : ℝ) * (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det)⁻¹ *
            ((Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
              (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
              ∏ i : Fin n, Real.exp (-Vfn (x i))) * radialCutoff R x) := by ring
    _ = _ := by rw [← hc₁_eq]; ring

private lemma lintegral_cutoff_extSource {n : ℕ} (hn : 1 ≤ n) {V : ℝ → ℝ}
    (hV_cont : Continuous V) {a : Fin n → ℝ} (ha : Function.Injective a) (R : ℕ) :
    (∫⁻ H : HermitianMatrix n,
        ENNReal.ofReal (radialCutoff R (hermEig H) * extSourceIntegrand V a H)
        ∂hermitianMatrixMeasure n) =
      ENNReal.ofReal (∫ x : Fin n → ℝ, evalIntegrand V a x * radialCutoff R x) ∧
      0 ≤ ∫ x : Fin n → ℝ, evalIntegrand V a x * radialCutoff R x := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let φR (x : Fin n → ℝ) : ℝ := radialCutoff R x * ∏ i : Fin n, Real.exp (-V (x i) + x i ^ 2 / 2)
  have hφR_nonneg (x : Fin n → ℝ) : 0 ≤ φR x :=
    mul_nonneg (radialCutoff_nonneg R x) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hφR_cont : Continuous φR :=
    (continuous_radialCutoff R n).mul (continuous_finsetProd _ fun _ _ ↦ by fun_prop)
  have hφR_symm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : φR (x ∘ σ) = φR x := by
    dsimp only [φR, radialCutoff]; simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun t ↦ max 0 (min 1 ((R : ℝ) + 1 - |x t|))),
      Equiv.prod_comp σ (fun t ↦ Real.exp (-V (x t) + x t ^ 2 / 2))]
  obtain ⟨M, hφR_bdd⟩ := bounded_cutoff_weight (n := n) hV_cont R
  have hgue := ProbabilityTheory.integral_symmetric_eigenvalues_add_gue_diagonal_of_injective
    hn_pos ha hnr_pos hφR_cont hφR_symm hφR_bdd
  let wG (g : Fin n × Fin n → ℝ) : ℝ :=
    ∏ p : Fin n × Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (g p)
  have hwG_meas : Measurable wG :=
    TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin n × Fin n)
  let c : Fin n × Fin n → ℝ := fun p ↦ if p.1 = p.2 then a p.1 else 0
  let c₁ : ℝ := Real.exp (-(∑ i : Fin n, a i ^ 2) / 2) *
    (2 * Real.pi) ^ (-(n ^ 2 : ℝ) / 2) * (2 : ℝ) ^ (n * (n - 1) / 2)
  have hc₁_pos : 0 < c₁ := by positivity
  let I_inf : ℝ≥0∞ := ∫⁻ H : HermitianMatrix n,
    ENNReal.ofReal (radialCutoff R (hermEig H) * extSourceIntegrand V a H) ∂hermitianMatrixMeasure n
  have hfun_eq (g : Fin n × Fin n → ℝ) :
      φR (fun j : Fin n ↦ ((ProbabilityTheory.isHermitian_diag_ofReal a).add
          ((TauCeti.Probability.isHermitian_gaussianEnsemble 2 n g).smul
            (Complex.conj_ofReal (Real.sqrt n)))).eigenvalues₀
          (j.cast (Fintype.card_fin n).symm)) = φR (hermEig (unscaledHermitian n (g + c))) :=
    congrArg φR (funext fun j ↦ congr_fun (ProbabilityTheory.eigenvalues₀_eq_of_charpoly_eq _ _
      (congrArg Matrix.charpoly (gaussian_diag_add_unscaled_eq hn a g))) _)
  have hcont_lhs : Continuous fun g ↦ φR (hermEig (unscaledHermitian n (g + c))) :=
    (hφR_cont.comp (continuous_hermEig n)).comp (Continuous.subtype_mk
      (((TauCeti.Probability.continuous_gaussianEnsemble (β := 2) (n := n)).comp
        (continuous_id.add continuous_const)).const_smul (Real.sqrt n : ℂ)) _)
  have hlhs_eq :
      (∫ g, φR (fun j : Fin n ↦ ((ProbabilityTheory.isHermitian_diag_ofReal a).add
          ((TauCeti.Probability.isHermitian_gaussianEnsemble 2 n g).smul
            (Complex.conj_ofReal (Real.sqrt n)))).eigenvalues₀
          (j.cast (Fintype.card_fin n).symm)) ∂ProbabilityTheory.gaussianMatrixMeasure n) =
        (∫⁻ g, ENNReal.ofReal (wG g * φR (hermEig (unscaledHermitian n (g + c))))
          ∂volume).toReal := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun_eq),
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun g ↦ hφR_nonneg _)
        hcont_lhs.aestronglyMeasurable,
      ProbabilityTheory.gaussianMatrixMeasure_def,
        TauCeti.Probability.pi_gaussianReal_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hwG_meas.ennreal_ofReal
        (hcont_lhs.measurable.ennreal_ofReal)]
    congr 1
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun g ↦
      (ENNReal.ofReal_mul (TauCeti.Probability.prod_gaussianPDFReal_pos _ g).le).symm)
  have hcov_lin :
      (∫⁻ g, ENNReal.ofReal (wG g * φR (hermEig (unscaledHermitian n (g + c)))) ∂volume) =
        ENNReal.ofReal c₁ * I_inf := lintegral_shifted_gaussian_eq_extSource hn hV_cont a R
  have hI_fin : I_inf < ⊤ := by
    have htot_fin :
        (∫⁻ g, ENNReal.ofReal (wG g * φR (hermEig (unscaledHermitian n (g + c)))) ∂volume) < ⊤ := by
      refine (lintegral_mono fun g ↦ ENNReal.ofReal_le_ofReal (by
        have hwpos : 0 ≤ wG g := (TauCeti.Probability.prod_gaussianPDFReal_pos _ g).le
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hφR_bdd _)) hwpos).trans_eq
          (mul_comm _ _))).trans_lt ?_
      simp_rw [ENNReal.ofReal_mul ((abs_nonneg _).trans (hφR_bdd 0))]
      rw [lintegral_const_mul _ hwG_meas.ennreal_ofReal]
      have hpi_univ : ∫⁻ g : Fin n × Fin n → ℝ, ENNReal.ofReal (wG g) ∂volume = 1 := by
        have h1 : (Measure.pi fun _ : Fin n × Fin n ↦
            (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ)) Set.univ = 1 := measure_univ
        rwa [TauCeti.Probability.pi_gaussianReal_eq_withDensity,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      rw [hpi_univ, mul_one]; exact ENNReal.ofReal_lt_top
    rw [hcov_lin] at htot_fin
    rcases ENNReal.mul_lt_top_iff.mp htot_fin with ⟨_, hI⟩ | h0 | h0
    · exact hI
    · exact absurd h0 (ENNReal.ofReal_pos.mpr hc₁_pos).ne'
    · simp [h0]
  have hI_eq : I_inf.toReal = ∫ x : Fin n → ℝ, evalIntegrand V a x * radialCutoff R x := by
    have hmul : c₁ * I_inf.toReal =
        c₁ * ∫ x : Fin n → ℝ, evalIntegrand V a x * radialCutoff R x := by
      have h1 := hlhs_eq.symm.trans (hgue.trans (cutoff_rhs_eq hn a V R))
      rwa [hcov_lin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁_pos.le] at h1
    exact mul_left_cancel₀ hc₁_pos.ne' hmul
  exact ⟨(ENNReal.ofReal_toReal hI_fin.ne).symm.trans (congrArg ENNReal.ofReal hI_eq),
    by rw [← hI_eq]; exact ENNReal.toReal_nonneg⟩

private lemma norm_evalIntegrand_le {n : ℕ} (V : ℝ → ℝ) (a x : Fin n → ℝ) :
    ‖(Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
        (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
        (∏ i : Fin n, Real.exp (-V (x i)))‖ ≤
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ∏ i : Fin n, ‖x i ^ (n - 1 - (σ i).1) * Real.exp (-V (x i) + x i * a (τ i))‖ := by
  have hexp_det : (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
        (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det *
        (∏ i : Fin n, Real.exp (-V (x i))) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ∏ i : Fin n, (x i ^ (n - 1 - (σ i).1) * Real.exp (-V (x i) + x i * a (τ i))) := by
    have hA : (Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin n, x i ^ (n - 1 - (σ i).1) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    have hB : (Matrix.of fun i j : Fin n ↦ Real.exp (x i * a j)).det =
        ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℝ) *
          ∏ i : Fin n, Real.exp (x i * a (τ i)) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      exact Finset.sum_congr rfl fun τ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    rw [hA, hB, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod : (∏ i : Fin n, x i ^ (n - 1 - (σ i).1)) * (∏ i : Fin n, Real.exp (x i * a (τ i))) *
          (∏ i : Fin n, Real.exp (-V (x i))) =
        ∏ i : Fin n, (x i ^ (n - 1 - (σ i).1) * Real.exp (-V (x i) + x i * a (τ i))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.exp_add]; ring
    rw [← hprod]; ring
  rw [hexp_det]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun τ _ ↦ ?_))
  have hsgn : ‖(Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;> simp [h1, h2]
  rw [norm_mul, hsgn, one_mul, Real.norm_eq_abs, abs_prod]; rfl

private lemma tendsto_evalIntegrand_cutoff {n : ℕ} {V : ℝ → ℝ} (hV_cont : Continuous V)
    {a : Fin n → ℝ}
    (hV : ∀ i j : Fin n, Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (-V x + x * a j))) :
    Filter.Tendsto (fun R : ℕ ↦ ∫ x : Fin n → ℝ, evalIntegrand V a x * radialCutoff R x)
      Filter.atTop
      (nhds ((Real.pi ^ (n * (n - 1) / 2) / Real.barnesG ((n : ℝ) + 1)) *
        matrixExternalSourceEigenvalueIntegral V a)) := by
  let cR : ℝ := Real.pi ^ (n * (n - 1) / 2) /
    ((n.factorial : ℝ) * (Matrix.of fun i j : Fin n ↦ a i ^ (n - 1 - j.1)).det)
  let bound (x : Fin n → ℝ) : ℝ :=
    |cR| * ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ∏ i : Fin n, ‖x i ^ (n - 1 - (σ i).1) * Real.exp (-V (x i) + x i * a (τ i))‖
  have hF_meas (R : ℕ) :
      AEStronglyMeasurable (fun x : Fin n → ℝ ↦ evalIntegrand V a x * radialCutoff R x) volume :=
    ((continuous_const.mul (((Continuous.matrix_det (continuous_matrix fun i _ ↦
        (continuous_apply i).pow _)).mul (Continuous.matrix_det (continuous_matrix fun i _ ↦
          Real.continuous_exp.comp ((continuous_apply i).mul continuous_const)))).mul
        (continuous_finsetProd _ fun i _ ↦
          Real.continuous_exp.comp (hV_cont.comp (continuous_apply i)).neg))).mul
      (continuous_radialCutoff R n)).aestronglyMeasurable
  have hF_le (R : ℕ) : ∀ᵐ x ∂volume, ‖evalIntegrand V a x * radialCutoff R x‖ ≤ bound x :=
    Filter.Eventually.of_forall fun x ↦ by
      have hcut : ‖radialCutoff R x‖ ≤ 1 := by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (radialCutoff_nonneg R x)]; exact radialCutoff_le_one R x
      dsimp only [evalIntegrand, bound]; rw [norm_mul, norm_mul, Real.norm_eq_abs cR]
      calc |cR| * ‖_‖ * ‖radialCutoff R x‖
        _ ≤ |cR| * (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
              ∏ i : Fin n, ‖x i ^ (n - 1 - (σ i).1) * Real.exp (-V (x i) + x i * a (τ i))‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_evalIntegrand_le V a x) (abs_nonneg _))
              hcut (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hdom := tendsto_integral_of_dominated_convergence bound hF_meas
    ((integrable_vandermonde_exp_mul_exp_neg hV).const_mul |cR|) hF_le
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [mul_one] using (tendsto_const_nhds (x :=
        evalIntegrand V a x)).mul (tendsto_radialCutoff x))
  have hG_ne : Real.barnesG ((n : ℝ) + 1) ≠ 0 := Real.barnesG_ne_zero_of_pos (by positivity)
  have hlim_eq : ∫ x : Fin n → ℝ, evalIntegrand V a x =
      (Real.pi ^ (n * (n - 1) / 2) / Real.barnesG ((n : ℝ) + 1)) *
        matrixExternalSourceEigenvalueIntegral V a := by
    simp only [evalIntegrand, integral_const_mul, matrixExternalSourceEigenvalueIntegral_def]
    field_simp [hG_ne]
  rwa [hlim_eq] at hdom

/-- Exact equality between the Hermitian matrix integral `matrixExternalSourceIntegral V a` over
$\mathsf{H}_n$ and `matrixExternalSourceEigenvalueIntegral V a` up to
$\pi^{n(n-1)/2} / \mathsf{G}(n+1)$,
  together with Lebesgue integrability on $\mathsf{H}_n$ (eq. (2.18)). -/
theorem matrixExternalSourceIntegral_eq_eigenvalueIntegral {n : ℕ} (hn : 1 ≤ n)
    {V : ℝ → ℝ} (hV_cont : Continuous V) {a : Fin n → ℝ} (ha : Function.Injective a)
    (hV : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (-V x + x * a j))) :
    Integrable (fun H : HermitianMatrix n ↦
        Real.exp (-hermitianTraceFn V H +
          ((H.1 * Matrix.diagonal fun i ↦ (a i : ℂ)).trace.re)))
      (hermitianMatrixMeasure n) ∧
      matrixExternalSourceIntegral V a =
        (Real.pi ^ (n * (n - 1) / 2) / Real.barnesG ((n : ℝ) + 1)) *
          matrixExternalSourceEigenvalueIntegral V a := by
  let f : HermitianMatrix n → ℝ := extSourceIntegrand V a
  let fR (R : ℕ) (H : HermitianMatrix n) : ℝ := radialCutoff R (hermEig H) * f H
  have hf_meas : Measurable f := measurable_extSourceIntegrand hV_cont a
  have hfR_meas (R : ℕ) : Measurable (fR R) :=
    ((continuous_radialCutoff R n).measurable.comp (measurable_hermEig n)).mul hf_meas
  have hRHS_lim := tendsto_evalIntegrand_cutoff hV_cont hV
  have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := hermitianMatrixMeasure n)
    (fun R ↦ (hfR_meas R).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall fun H _ _ hR ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (radialCutoff_mono _ hR) (Real.exp_pos _).le))
    (Filter.Eventually.of_forall fun H ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [fR] using (tendsto_radialCutoff (hermEig H)).mul_const (f H)))
  have hmct_rhs : Filter.Tendsto
      (fun R : ℕ ↦ ∫⁻ H : HermitianMatrix n, ENNReal.ofReal (fR R H) ∂hermitianMatrixMeasure n)
      Filter.atTop (nhds (ENNReal.ofReal ((Real.pi ^ (n * (n - 1) / 2) /
        Real.barnesG ((n : ℝ) + 1)) * matrixExternalSourceEigenvalueIntegral V a))) := by
    have hcongr : (fun R : ℕ ↦ ∫⁻ H : HermitianMatrix n, ENNReal.ofReal (fR R H)
          ∂hermitianMatrixMeasure n) =
        fun R : ℕ ↦ ENNReal.ofReal (∫ x : Fin n → ℝ, evalIntegrand V a x * radialCutoff R x) := by
      ext R; exact (lintegral_cutoff_extSource hn hV_cont ha R).1
    rw [hcongr]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRHS_lim
  have hlint_eq : ∫⁻ H : HermitianMatrix n, ENNReal.ofReal (f H) ∂hermitianMatrixMeasure n =
      ENNReal.ofReal ((Real.pi ^ (n * (n - 1) / 2) / Real.barnesG ((n : ℝ) + 1)) *
        matrixExternalSourceEigenvalueIntegral V a) :=
    tendsto_nhds_unique hmct hmct_rhs
  have hf_int : Integrable f (hermitianMatrixMeasure n) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : (fun H : HermitianMatrix n ↦ ‖f H‖ₑ) = fun H ↦ ENNReal.ofReal (f H) := by
      ext H; dsimp only [f, extSourceIntegrand]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [henorm, hlint_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  have hbochner := ofReal_integral_eq_lintegral_ofReal hf_int
    (Filter.Eventually.of_forall fun H ↦ (Real.exp_pos _).le)
  rw [hlint_eq] at hbochner
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun H ↦ (Real.exp_pos _).le)
    (ge_of_tendsto hRHS_lim (Filter.Eventually.of_forall fun R ↦
      (lintegral_cutoff_extSource hn hV_cont ha R).2))).mp hbochner

/-- **Proposition 2.8** (eqs. (2.19)–(2.20), eigenvalue integral form): evaluating
`matrixExternalSourceEigenvalueIntegral` at $a = \rho$ (`weylVector .A n`) yields the single
determinant
$\det_{0 \le i,j \le n-1}(\int_{\mathbb{R}} x^i \mathrm{e}^{-V(x) + x \rho_{n-1-j}}\,\mathrm{d}x)
= (-1)^{n(n-1)/2}
\det_{0 \le i,j \le n-1}(\int_{\mathbb{R}} x^i \mathrm{e}^{-V(x) + x \rho_j}\,\mathrm{d}x)$,
which agrees up to $(4\pi^2)^{n(n-1)/2}$ with `sklyaninWhittakerIntegral .A`. -/
theorem matrixExternalSource_weylVector_eq_sw {n : ℕ} {V : ℝ → ℝ}
    (hV : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (-V x + x * weylVector .A n j))) :
    matrixExternalSourceEigenvalueIntegral V (weylVector .A n) =
        (-1 : ℝ) ^ (n * (n - 1) / 2) *
          (Matrix.of fun i j : Fin n ↦
            ∫ x : ℝ, x ^ i.1 * Real.exp (-V x + x * weylVector .A n j)).det ∧
      matrixExternalSourceEigenvalueIntegral V (weylVector .A n) =
        (4 * Real.pi ^ 2) ^ (n * (n - 1) / 2) *
          sklyaninWhittakerIntegral .A n (fun x ↦ Real.exp (-V x)) := by
  have hΔ : (Matrix.of fun i j : Fin n ↦ weylVector .A n i ^ (n - 1 - j.1)).det =
      Real.barnesG ((n : ℝ) + 1) := det_vandermonde_weylVector_A_eq_barnesG n
  have hG_ne : Real.barnesG ((n : ℝ) + 1) ≠ 0 := Real.barnesG_ne_zero_of_pos (by positivity)
  have h1 : matrixExternalSourceEigenvalueIntegral V (weylVector .A n) =
      (-1 : ℝ) ^ (n * (n - 1) / 2) * (Matrix.of fun i j : Fin n ↦
          ∫ x : ℝ, x ^ i.1 * Real.exp (-V x + x * weylVector .A n j)).det := by
    rw [matrixExternalSourceEigenvalueIntegral_eq_det hV, hΔ, div_self hG_ne, mul_one]
  refine ⟨h1, ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    ∫ x : ℝ, x ^ i.1 * Real.exp (-V x + x * weylVector .A n j)
  have hrev_det : (-1 : ℝ) ^ (n * (n - 1) / 2) * M.det = (M.submatrix id Fin.revPerm).det := by
    rw [← Matrix.det_transpose (M.submatrix id Fin.revPerm), Matrix.transpose_submatrix,
      Matrix.det_permute, Matrix.det_transpose, sign_revPerm_real]
  have hrho_rev (j : Fin n) : weylVector .A n (Fin.revPerm j) =
      (j.1 : ℝ) - ((n : ℝ) - 1) / 2 := by
    simp only [weylVector_def, Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.cast_sub (by omega : j.1 + 1 ≤ n)]; push_cast; ring
  have hw_int : ∀ i j : Fin n, Integrable (fun x : ℝ ↦
      x ^ i.1 * Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * x) * Real.exp (-V x)) := fun i j ↦
    (hV i (Fin.revPerm j)).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hrho_rev j, mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hmat_eq : M.submatrix id Fin.revPerm = Matrix.of fun i j : Fin n ↦
      sklyaninMoment (fun x ↦ Real.exp (-V x)) i.1 ((j.1 : ℝ) - ((n : ℝ) - 1) / 2) := by
    ext i j; simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, sklyaninMoment_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hrho_rev j, mul_assoc, ← Real.exp_add]; congr 2; ring)
  have h4pi : (4 * Real.pi ^ 2) ^ (n * (n - 1) / 2) *
      (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  rw [h1]
  change (-1 : ℝ) ^ (n * (n - 1) / 2) * M.det = _
  rw [hrev_det, hmat_eq, sklyaninWhittakerIntegral_A_eq_det hw_int, ← mul_assoc, h4pi, one_mul]

private lemma weylVector_A_injective (n : ℕ) : Function.Injective (weylVector .A n) := by
  intro i j hij; simp only [weylVector_def] at hij
  ext; exact Nat.cast_injective (R := ℝ) (by linarith)

/-- **Proposition 2.8** (eqs. (2.19)–(2.20), full $\mathsf{H}_n$ matrix integral form): for
$1 \le n$ and continuous $V$ satisfying the moment integrability condition at $a = \rho$,
`matrixExternalSourceIntegral V (weylVector .A n)` evaluates to the shifted-Weyl moment
determinant and coincides up to an explicit $(\pi, \mathsf{G})$ constant with
`sklyaninWhittakerIntegral .A n (fun x ↦ Real.exp (-V x))`. -/
theorem matrixExternalSourceIntegral_weylVector_eq_sw {n : ℕ} (hn : 1 ≤ n)
    {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (-V x + x * weylVector .A n j))) :
    matrixExternalSourceIntegral V (weylVector .A n) =
        (Real.pi ^ (n * (n - 1) / 2) / Real.barnesG ((n : ℝ) + 1)) *
          ((-1 : ℝ) ^ (n * (n - 1) / 2) *
            (Matrix.of fun i j : Fin n ↦
              ∫ x : ℝ, x ^ i.1 * Real.exp (-V x + x * weylVector .A n j)).det) ∧
      matrixExternalSourceIntegral V (weylVector .A n) =
        ((Real.pi ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2) ^ (n * (n - 1) / 2)) /
          Real.barnesG ((n : ℝ) + 1)) *
            sklyaninWhittakerIntegral .A n (fun x ↦ Real.exp (-V x)) := by
  obtain ⟨_, hbridge⟩ :=
    matrixExternalSourceIntegral_eq_eigenvalueIntegral hn hV_cont (weylVector_A_injective n) hV
  obtain ⟨hdet, hsw⟩ := matrixExternalSource_weylVector_eq_sw hV
  exact ⟨by rw [hbridge, hdet], by rw [hbridge, hsw]; ring⟩

/-! ### Non-vacuity witness for `n = 2` and `V(x) = x^2 / 2` -/

private lemma integrable_linear_exp_neg_sq_div_two :
    Integrable (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (1 : ℝ))
    (by norm_num)
  exact h.congr (Filter.Eventually.of_forall fun u ↦ by simp)

private lemma integral_zero_exp_neg_sq_div_two_add (s : ℝ) :
    ∫ x : ℝ, (x ^ 0) * Real.exp (-(x ^ 2 / 2) + x * s) =
      Real.sqrt (2 * Real.pi) * Real.exp (s ^ 2 / 2) := by
  have hexp : (fun x : ℝ ↦ x ^ 0 * Real.exp (-(x ^ 2 / 2) + x * s)) =
      fun x : ℝ ↦ Real.exp (s ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2) := by
    ext x; simp only [pow_zero, one_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) s,
    integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  ring

private lemma integral_one_exp_neg_sq_div_two_add (s : ℝ) :
    ∫ x : ℝ, (x ^ 1) * Real.exp (-(x ^ 2 / 2) + x * s) =
      s * Real.sqrt (2 * Real.pi) * Real.exp (s ^ 2 / 2) := by
  have h1 : (fun x : ℝ ↦ x ^ 1 * Real.exp (-(x ^ 2 / 2) + x * s)) =
      fun x : ℝ ↦ Real.exp (s ^ 2 / 2) *
        (((x - s) * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2)) +
          s * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2)) := by
    ext x
    have hexp : Real.exp (-(x ^ 2 / 2) + x * s) =
        Real.exp (s ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [pow_one, hexp]; ring
  have hodd : ∫ u : ℝ, u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) = 0 := by
    have hneg := integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume
    have hneg2 : ∫ u : ℝ, (-u) * Real.exp (-(1 / 2 : ℝ) * (-u) ^ 2) =
        -(∫ u : ℝ, u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
    linarith
  have hint_const : Integrable (fun u : ℝ ↦ s * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul s
  rw [h1, integral_const_mul, integral_sub_right_eq_self
      (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) + s * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) s,
    integral_add integrable_linear_exp_neg_sq_div_two hint_const, hodd, zero_add,
    integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  ring

/-- Non-vacuity and exact evaluation of the Hermitian external-source matrix integral
(`n = 2`, quadratic potential $V(x) = x^2 / 2$, Weyl-vector source $a = \rho$):
the integrand is Lebesgue integrable on $\mathsf{H}_2$ and
$Z_{\mathsf{H}_2}(\rho) = 2\pi^2 \mathrm{e}^{1/4} > 0$. -/
theorem matrixExternalSourceIntegral_gaussian_fin_two :
    Integrable (fun H : HermitianMatrix 2 ↦
        Real.exp (-hermitianTraceFn (fun x : ℝ ↦ x ^ 2 / 2) H +
          ((H.1 * Matrix.diagonal fun i ↦ (weylVector .A 2 i : ℂ)).trace.re)))
      (hermitianMatrixMeasure 2) ∧
      matrixExternalSourceIntegral (fun x : ℝ ↦ x ^ 2 / 2) (weylVector .A 2) =
        2 * Real.pi ^ 2 * Real.exp (1 / 4) ∧
      0 < matrixExternalSourceIntegral (fun x : ℝ ↦ x ^ 2 / 2) (weylVector .A 2) := by
  have hV_cont : Continuous (fun x : ℝ ↦ x ^ 2 / 2) := by fun_prop
  have hV_int : ∀ i j : Fin 2, Integrable (fun x : ℝ ↦
      x ^ i.1 * Real.exp (-(x ^ 2 / 2) + x * weylVector .A 2 j)) := by
    intro i j
    let s := weylVector .A 2 j
    have h0 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    fin_cases i
    · have heq : (fun x : ℝ ↦ x ^ 0 * Real.exp (-(x ^ 2 / 2) + x * s)) =
          fun x ↦ Real.exp (s ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2) := by
        ext x; simp only [pow_zero, one_mul, ← Real.exp_add]; congr 1; ring
      rw [heq]; exact (h0.comp_sub_right s).const_mul _
    · have heq : (fun x : ℝ ↦ x ^ 1 * Real.exp (-(x ^ 2 / 2) + x * s)) =
          fun x ↦ Real.exp (s ^ 2 / 2) * ((x - s) * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2) +
            s * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2)) := by
        ext x
        have h : Real.exp (-(x ^ 2 / 2) + x * s) =
            Real.exp (s ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (x - s) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [pow_one, h]; ring
      rw [heq]
      exact ((integrable_linear_exp_neg_sq_div_two.comp_sub_right s).add
        ((h0.const_mul s).comp_sub_right s)).const_mul _
  obtain ⟨hint, _⟩ := matrixExternalSourceIntegral_eq_eigenvalueIntegral
    (by decide : 1 ≤ 2) hV_cont (weylVector_A_injective 2) hV_int
  obtain ⟨hdet, _⟩ := matrixExternalSourceIntegral_weylVector_eq_sw
    (by decide : 1 ≤ 2) hV_cont hV_int
  have hw0 : weylVector .A 2 0 = 1 / 2 := by simp [weylVector_def]; norm_num
  have hw1 : weylVector .A 2 1 = -(1 / 2) := by simp [weylVector_def]; norm_num
  have heval : matrixExternalSourceIntegral (fun x : ℝ ↦ x ^ 2 / 2) (weylVector .A 2) =
      2 * Real.pi ^ 2 * Real.exp (1 / 4) := by
    rw [hdet, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [integral_zero_exp_neg_sq_div_two_add, integral_zero_exp_neg_sq_div_two_add,
      integral_one_exp_neg_sq_div_two_add, integral_one_exp_neg_sq_div_two_add, hw0, hw1]
    have hcoeff : Real.pi ^ (2 * (2 - 1) / 2) / Real.barnesG (((2 : ℕ) : ℝ) + 1) *
        (-1 : ℝ) ^ (2 * (2 - 1) / 2) = -Real.pi := by
      rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, Real.barnesG_three]; norm_num
    have hexp : Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * Real.exp ((-(1 / 2 : ℝ)) ^ 2 / 2) =
        Real.exp (1 / 4) := by rw [← Real.exp_add]; congr 1; ring
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [← mul_assoc, hcoeff]
    calc -Real.pi * (Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2) *
            (-(1 / 2) * Real.sqrt (2 * Real.pi) * Real.exp ((-(1 / 2 : ℝ)) ^ 2 / 2)) -
          Real.sqrt (2 * Real.pi) * Real.exp ((-(1 / 2 : ℝ)) ^ 2 / 2) *
            (1 / 2 * Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2)))
      _ = Real.pi * ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            (Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * Real.exp ((-(1 / 2 : ℝ)) ^ 2 / 2))) := by ring
      _ = Real.pi * (2 * Real.pi * Real.exp (1 / 4)) := by rw [hsq, hexp]
      _ = 2 * Real.pi ^ 2 * Real.exp (1 / 4) := by ring
  exact ⟨hint, heval, by rw [heval]; positivity⟩

end Papers.arxiv_2603_12438
