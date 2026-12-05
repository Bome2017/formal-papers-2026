module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15507.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Lossless Label Coding, Component KLT Properties, Pruning, and Offline EM Updates

Formalizes Section 4 Steps (2)–(6), Figure 2, and Appendix D of `arXiv:2605.15507v1`: lossless
label coding and the dyadic Huffman
benchmark, KLT orthogonality, inversion, Parseval conservation, Gaussian pushforward & coordinate
independence, reverse-waterfilling pruning, and real and proper-complex CSI EM with Tikhonov.

## Main declarations

- `priorEntropyBits_eq_pmfEntropyBase`, `priorEntropyBits_le_logb_card`,
  `exists_isPrefixFreeCode_normalizedLabelRate_bounds`,
  `exists_isPrefixFreeCode_block_labelRate_bounds`, `dyadicFourPrior`, `dyadicFourHuffmanCode`
- `kltMatrix_transpose_mul_cov_mul`, `kltEncode_map_multivariateGaussian`,
  `multivariateGaussian_diagonal_eq_map_pi`, `map_eval_kltEncode_multivariateGaussian`,
  `iIndepFun_kltEncode_multivariateGaussian`, `componentWaterfillingRate_eq_sum_activeEigenmodes`
- `emResponsibility`, `emNewWeight`, `emNewMean`, `outerProdMatrix`, `emNewCov`,
  `tikhonovRegCov`, `complexEmResponsibility`, `complexEmNewMean`, `complexOuterProdMatrix`,
  `complexEmNewCov`, `complexTikhonovRegCov`

## Source correspondence

- `arXiv:2605.15507v1`, Section 4 Steps (2)–(6), Figure 2,
  and Appendix D.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Section 4 Step (2) & Figure 2: Lossless Label Coding & Dyadic Huffman Benchmark -/

section LabelCoding

variable {κ : Type*}

/-- Bridge between `priorEntropyBits p` and `InformationTheory.pmfEntropyBase 2 (priorPMF p)`. -/
theorem priorEntropyBits_eq_pmfEntropyBase [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    priorEntropyBits p = pmfEntropyBase 2 (priorPMF p) := by
  rw [priorEntropyBits_def, pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toReal_priorPMF_apply, Real.negMulLog, Real.logb, Nat.cast_ofNat]; ring

/-- **Nonnegativity of component prior entropy**: $0 \le H(C)$. -/
theorem priorEntropyBits_nonneg [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    0 ≤ priorEntropyBits p := by
  rw [priorEntropyBits_eq_pmfEntropyBase]; exact pmfEntropyBase_nonneg 2 (priorPMF p)

/-- Uniform upper bound on component prior entropy:
$H(C) \le \log_2 |\kappa|$. -/
theorem priorEntropyBits_le_logb_card [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    priorEntropyBits p ≤ Real.logb 2 (Fintype.card κ) := by
  rw [priorEntropyBits_eq_pmfEntropyBase, Real.logb]
  obtain ⟨c₀, _⟩ := p.support_weights_nonempty
  have _ : Nonempty κ := ⟨c₀⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hle : pmfShannonEntropy (priorPMF p) ≤ ENNReal.ofReal (Real.log (Fintype.card κ)) := by
    rw [← pmfRenyiEntropy_one]; exact pmfRenyiEntropy_le_log_card 1 (priorPMF p)
  rw [pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (D := 2) (by norm_num) (priorPMF p),
    ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hcard)] at hle
  exact (le_div_iff₀' hlog2).mpr hle

/-- Single-label prefix-free coding bound normalized per source dimension (`\label{sec:prismquant}`,
Step (2)): binary prefix-free code rate in $[R_{\mathrm{lbl}}, R_{\mathrm{lbl}} + 1/n)$. -/
theorem exists_isPrefixFreeCode_normalizedLabelRate_bounds [Fintype κ] {n : ℕ} (hn : 1 ≤ n)
    {p : StdSimplex ℝ≥0 κ} (hp : ∀ c : κ, 0 < p.weights c) :
    ∃ code : κ → List Bool, IsPrefixFreeCode code ∧
      normalizedLabelRate n p ≤
        expectedCodeLength (priorPMF p) (fun c ↦ (code c).length) / (n : ℝ) ∧
      expectedCodeLength (priorPMF p) (fun c ↦ (code c).length) / (n : ℝ) <
        normalizedLabelRate n p + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp_ne : ∀ c : κ, priorPMF p c ≠ 0 := fun c ↦ by
    simp only [priorPMF_apply, ne_eq, ENNReal.coe_eq_zero]; exact (hp c).ne'
  obtain ⟨code, hpf, _, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (A := Bool) (by simp) hp_ne
  simp only [Fintype.card_bool, ← priorEntropyBits_eq_pmfEntropyBase] at hlo hhi
  refine ⟨code, hpf, ?_, ?_⟩
  · rw [normalizedLabelRate_def]; exact div_le_div_of_nonneg_right hlo hn_pos.le
  · rw [normalizedLabelRate_def, ← add_div]; exact div_lt_div_of_pos_right hhi hn_pos

/-- Length-$n$ block prefix-free label coding bound (`\label{sec:prismquant}`, lines 289–290):
binary prefix-free block code achieving per-symbol rate within $1/n$ bits of $H(C)$. -/
theorem exists_isPrefixFreeCode_block_labelRate_bounds [Fintype κ] {n : ℕ} (hn : 1 ≤ n)
    {p : StdSimplex ℝ≥0 κ} (hp : ∀ c : κ, 0 < p.weights c) :
    ∃ code : (Fin n → κ) → List Bool, IsPrefixFreeCode code ∧
      priorEntropyBits p ≤
        expectedCodeLength (PMF.pi fun _ : Fin n ↦ priorPMF p) (fun u ↦ (code u).length) /
          (n : ℝ) ∧
      expectedCodeLength (PMF.pi fun _ : Fin n ↦ priorPMF p) (fun u ↦ (code u).length) /
          (n : ℝ) < priorEntropyBits p + 1 / (n : ℝ) := by
  have hp_ne : ∀ c : κ, priorPMF p c ≠ 0 := fun c ↦ by
    simp only [priorPMF_apply, ne_eq, ENNReal.coe_eq_zero]; exact (hp c).ne'
  obtain ⟨code, hpf, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_blockRate_bounds (A := Bool) hn (by simp) hp_ne
  simp only [Fintype.card_bool, ← priorEntropyBits_eq_pmfEntropyBase] at hlo hhi
  exact ⟨code, hpf, hlo, hhi⟩

/-- The 4-component dyadic prior $\pi = (1/2, 1/4, 1/8, 1/8)$. -/
def dyadicFourPrior : StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 / 2 : ℝ≥0), 1 / 4, 1 / 8, 1 / 8]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_four]; ext
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]; norm_num

/-- Optimal binary Huffman prefix-free code $(0, 10, 110, 111)$. -/
def dyadicFourHuffmanCode : Fin 4 → List Bool :=
  ![[false], [true, false], [true, true, false], [true, true, true]]

/-- Definitional unfolding of `dyadicFourHuffmanCode`. -/
theorem dyadicFourHuffmanCode_def : dyadicFourHuffmanCode =
    ![[false], [true, false], [true, true, false], [true, true, true]] := by rfl

/-- `dyadicFourHuffmanCode` is an injective binary prefix-free code. -/
theorem isPrefixFreeCode_dyadicFourHuffmanCode : IsPrefixFreeCode dyadicFourHuffmanCode :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp [dyadicFourHuffmanCode] at ht ⊢

private lemma dyadicFourPrior_weights_real :
    (dyadicFourPrior.weights 0 : ℝ) = 1 / 2 ∧ (dyadicFourPrior.weights 1 : ℝ) = 1 / 4 ∧
      (dyadicFourPrior.weights 2 : ℝ) = 1 / 8 ∧ (dyadicFourPrior.weights 3 : ℝ) = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp [dyadicFourPrior]

/-- Shannon entropy of `dyadicFourPrior` is $7/4$ bits/symbol. -/
theorem priorEntropyBits_dyadicFourPrior : priorEntropyBits dyadicFourPrior = 7 / 4 := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ := dyadicFourPrior_weights_real
  have hlog (k : ℝ) : Real.logb 2 (((2 : ℝ) ^ k)⁻¹) = -k := by
    rw [Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [priorEntropyBits_def, Fin.sum_univ_four, hw0, hw1, hw2, hw3,
    show (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℝ))⁻¹ by norm_num,
    show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num,
    show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℝ))⁻¹ by norm_num, hlog 1, hlog 2, hlog 3]
  norm_num

/-- Expected codeword length of `dyadicFourHuffmanCode` under `dyadicFourPrior` attains
$H(\pi) = 7/4$. -/
theorem expectedCodeLength_dyadicFourHuffmanCode :
    expectedCodeLength (priorPMF dyadicFourPrior) (fun c ↦ (dyadicFourHuffmanCode c).length) =
      priorEntropyBits dyadicFourPrior := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ := dyadicFourPrior_weights_real
  rw [priorEntropyBits_dyadicFourPrior, expectedCodeLength_def, Fin.sum_univ_four]
  simp only [toReal_priorPMF_apply, hw0, hw1, hw2, hw3, dyadicFourHuffmanCode,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    List.length_cons, List.length_nil]; norm_num

end LabelCoding

/-! ### 2. Section 4 Steps (3)–(6): Component KLT, Gaussian Pushforward, and Pruning -/

section KLTAndPruning

variable {ι : Type*} [Fintype ι]

section KLT

variable [DecidableEq ι] {R_c : Matrix ι ι ℝ} (hR : R_c.IsHermitian)

/-- Left orthogonality $U_c^\top U_c = I$ of `kltMatrix hR`. -/
@[simp, grind =]
theorem kltMatrix_transpose_mul_self : (kltMatrix hR)ᵀ * kltMatrix hR = 1 := by
  simpa [kltMatrix_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hR.eigenvectorUnitary

/-- Right orthogonality $U_c U_c^\top = I$ of `kltMatrix hR`. -/
@[simp, grind =]
theorem kltMatrix_mul_transpose_self : kltMatrix hR * (kltMatrix hR)ᵀ = 1 := by
  simpa [kltMatrix_def, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hR.eigenvectorUnitary

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Exact synthesis-analysis inversion (`\label{sec:prismquant}`, Steps (3) and (6)). -/
@[grind =]
theorem kltDecode_kltEncode (μ_c x : EuclideanSpace ℝ ι) :
    kltDecode (kltMatrix hR) μ_c (kltEncode (kltMatrix hR) μ_c x) = x := by
  rw [kltDecode_apply, kltEncode_apply, toEuclideanLin_mul_apply, kltMatrix_mul_transpose_self]
  simp

/-- Exact analysis-synthesis inversion $U_c^\top((\mu_c + U_c \hat{s}) - \mu_c) = \hat{s}$. -/
@[grind =]
theorem kltEncode_kltDecode (μ_c sHat : EuclideanSpace ℝ ι) :
    kltEncode (kltMatrix hR) μ_c (kltDecode (kltMatrix hR) μ_c sHat) = sHat := by
  rw [kltEncode_apply, kltDecode_apply, add_sub_cancel_left, toEuclideanLin_mul_apply,
    kltMatrix_transpose_mul_self]; simp

/-- Parseval / Euclidean MSE conservation (`\label{sec:prismquant}`, Steps (3) and (6)):
$\|x - (\mu_c + U_c \hat{s})\|^2 = \|U_c^\top(x - \mu_c) - \hat{s}\|^2$. -/
theorem norm_sub_kltDecode_sq (μ_c x sHat : EuclideanSpace ℝ ι) :
    ‖x - kltDecode (kltMatrix hR) μ_c sHat‖ ^ 2 =
      ‖kltEncode (kltMatrix hR) μ_c x - sHat‖ ^ 2 := by
  set v : EuclideanSpace ℝ ι := kltEncode (kltMatrix hR) μ_c x - sHat
  have hdiff : x - kltDecode (kltMatrix hR) μ_c sHat = (kltMatrix hR).toEuclideanLin v := by
    conv_lhs => rw [(kltDecode_kltEncode hR μ_c x).symm]
    simp only [kltDecode_apply, add_sub_add_left_eq_sub, ← map_sub, v]
  rw [hdiff, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_mul_apply,
    kltMatrix_transpose_mul_self]; simp

/-- Spectral covariance diagonalization (`\label{sec:prismquant}`, Step (3)):
$U_c^\top R_c U_c = \mathrm{diag}(\lambda_{c,1}, \dots, \lambda_{c,n})$. -/
theorem kltMatrix_transpose_mul_cov_mul :
    (kltMatrix hR)ᵀ * R_c * kltMatrix hR = Matrix.diagonal (kltEigenvalues hR) := by
  simpa [kltMatrix_def, kltEigenvalues_def, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose] using hR.conjStarAlgAut_star_eigenvectorUnitary

private lemma measurable_kltEncode (U_c : Matrix ι ι ℝ) (μ_c : EuclideanSpace ℝ ι) :
    Measurable (kltEncode U_c μ_c) := by
  change Measurable fun x ↦ kltEncode U_c μ_c x; simp_rw [kltEncode_apply]; fun_prop

/-- Component-matched KLT Gaussian pushforward (`\label{sec:prismquant}`, Step (3)): under
$X \sim \mathcal{N}(\mu_c, R_c)$ with $R_c \succ 0$, $s = U_c^\top(X - \mu_c)$ has law
$\mathcal{N}(0, \mathrm{diag}(\lambda_{c,\cdot}))$. -/
theorem kltEncode_map_multivariateGaussian (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ}
    (hRc : R_c.PosDef) :
    (multivariateGaussian μ_c R_c).map (kltEncode (kltMatrix hRc.isHermitian) μ_c) =
      multivariateGaussian 0 (Matrix.diagonal (kltEigenvalues hRc.isHermitian)) := by
  let L : Matrix ι ι ℝ := (kltMatrix hRc.isHermitian)ᵀ
  have henc : kltEncode (kltMatrix hRc.isHermitian) μ_c =
      fun x ↦ L.toEuclideanLin x + -(L.toEuclideanLin μ_c) := funext fun x ↦ by
    rw [kltEncode_apply, map_sub, sub_eq_add_neg]
  rw [henc, map_affine_multivariateGaussian μ_c hRc.posSemidef L (-(L.toEuclideanLin μ_c)),
    add_neg_cancel, show L * R_c * Lᵀ = (kltMatrix hRc.isHermitian)ᵀ * R_c *
      kltMatrix hRc.isHermitian by simp only [L, Matrix.transpose_transpose],
    kltMatrix_transpose_mul_cov_mul hRc.isHermitian]

/-- Product factorization of a diagonal multivariate Gaussian: for `∀ i, 0 ≤ d i`,
$\mathcal{N}(0, \mathrm{diag}(d))$ equals the `WithLp.toLp 2` pushforward of
$\bigotimes_{i \in \iota} \mathcal{N}(0, d_i)$. -/
theorem multivariateGaussian_diagonal_eq_map_pi {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.diagonal d) =
      (Measure.pi fun i ↦ gaussianReal 0 (d i).toNNReal).map (WithLp.toLp 2) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = Matrix.diagonal d := by
    ext i j
    simp only [L, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs <;> simp [Real.mul_self_sqrt (hd _)]
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hcov] at haff
  rw [← haff, multivariateGaussian_one_eq_map_pi 0]
  have hmLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  rw [Measure.map_map (by fun_prop) hmLp]
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ fun x i ↦ Real.sqrt (d i) * x i := by
    funext x; ext i
    simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hcomp, ← Measure.map_map hmLp (by fun_prop),
    Measure.pi_map_pi (f := fun i t ↦ Real.sqrt (d i) * t) (fun _ ↦ by fun_prop)]
  refine congrArg (Measure.map (WithLp.toLp 2)) (congrArg Measure.pi (funext fun i ↦ ?_))
  simp only [PiLp.zero_apply, gaussianReal_map_const_mul, mul_zero]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk, Real.sq_sqrt (hd i),
    Real.coe_toNNReal (d i) (hd i)]

/-- Marginal law of each KLT transform coordinate (`\label{sec:prismquant}`, Step (3)): under
$X \sim \mathcal{N}(\mu_c, R_c)$ with $R_c \succ 0$, $s_i \sim \mathcal{N}(0, \lambda_{c,i})$. -/
theorem map_eval_kltEncode_multivariateGaussian (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ}
    (hRc : R_c.PosDef) (i : ι) :
    (multivariateGaussian μ_c R_c).map
        (fun x ↦ kltEncode (kltMatrix hRc.isHermitian) μ_c x i) =
      gaussianReal 0 (kltEigenvalues hRc.isHermitian i).toNNReal := by
  have hcomp : (fun x ↦ kltEncode (kltMatrix hRc.isHermitian) μ_c x i) =
      (fun s : EuclideanSpace ℝ ι ↦ s i) ∘ kltEncode (kltMatrix hRc.isHermitian) μ_c := rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
    (measurable_kltEncode _ _), kltEncode_map_multivariateGaussian μ_c hRc]
  have hdiag_psd : (Matrix.diagonal (kltEigenvalues hRc.isHermitian)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun j ↦ by
      rw [kltEigenvalues_def]; exact (hRc.eigenvalues_pos j).le
  simpa only [PiLp.zero_apply, Matrix.diagonal_apply_eq] using
    (measurePreserving_eval_multivariateGaussian (μ := 0) hdiag_psd (i := i)).map_eq

/-- Mutual independence of KLT transform coordinates (`\label{sec:prismquant}`, Step (3)):
under $X \sim \mathcal{N}(\mu_c, R_c)$ with $R_c \succ 0$, $\{s_i\}_{i \in \iota}$ are
mutually independent. -/
theorem iIndepFun_kltEncode_multivariateGaussian (μ_c : EuclideanSpace ℝ ι) {R_c : Matrix ι ι ℝ}
    (hRc : R_c.PosDef) :
    iIndepFun (fun i x ↦ kltEncode (kltMatrix hRc.isHermitian) μ_c x i)
      (multivariateGaussian μ_c R_c) := by
  have henc_meas := measurable_kltEncode (kltMatrix hRc.isHermitian) μ_c
  have hcoord_meas (i : ι) :
      AEMeasurable (fun x ↦ kltEncode (kltMatrix hRc.isHermitian) μ_c x i)
        (multivariateGaussian μ_c R_c) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp henc_meas).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hcoord_meas).mpr ?_
  have hcomp : (fun x i ↦ kltEncode (kltMatrix hRc.isHermitian) μ_c x i) =
      WithLp.ofLp ∘ kltEncode (kltMatrix hRc.isHermitian) μ_c := rfl
  have hlam_nn (i : ι) : 0 ≤ kltEigenvalues hRc.isHermitian i := by
    rw [kltEigenvalues_def]; exact (hRc.eigenvalues_pos i).le
  rw [hcomp, ← Measure.map_map (by fun_prop) henc_meas, kltEncode_map_multivariateGaussian μ_c hRc,
    multivariateGaussian_diagonal_eq_map_pi hlam_nn, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Measure.map_id']
  exact congrArg Measure.pi (funext fun i ↦
    (map_eval_kltEncode_multivariateGaussian μ_c hRc i).symm)

end KLT

/-- Nonnegativity of per-eigenmode reverse-waterfilling rate $r_{c,i}^\star(\mu) \ge 0$. -/
theorem modeRate_nonneg (lam μ : ℝ) : 0 ≤ modeRate lam μ := by rw [modeRate_def]; positivity

/-- For $0 < \mu$ and $0 < \lambda_{c,i}$, $r_{c,i}^\star(\mu) > 0 \iff i \in A_c(\mu)$
(`\label{sec:prismquant}`, Cross-component pruning). -/
theorem modeRate_pos_iff_mem_activeEigenmodes {lam_c : ι → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {i : ι} (hlam : 0 < lam_c i) :
    0 < modeRate (lam_c i) μ ↔ i ∈ activeEigenmodes lam_c μ := by
  rw [modeRate_def, mem_activeEigenmodes_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_pos_iff_of_pos_left (by norm_num), lt_max_iff]
  simp only [lt_irrefl, false_or, Real.logb]
  refine ⟨fun hdiv ↦ ?_, fun hlt ↦ div_pos (Real.log_pos ((one_lt_div hμ).mpr hlt)) hlog2⟩
  by_contra hnot
  have hnp := Real.log_nonpos (div_pos hlam hμ).le ((div_le_one hμ).mpr (not_lt.mp hnot))
  linarith [div_nonpos_of_nonpos_of_nonneg hnp hlog2.le]

/-- For $0 < \mu$ and $0 < \lambda_{c,i}$, $r_{c,i}^\star(\mu) = 0 \iff i \notin A_c(\mu)$. -/
theorem modeRate_eq_zero_iff_notMem_activeEigenmodes {lam_c : ι → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {i : ι} (hlam : 0 < lam_c i) :
    modeRate (lam_c i) μ = 0 ↔ i ∉ activeEigenmodes lam_c μ := by
  rw [← not_iff_not, not_not, ← modeRate_pos_iff_mem_activeEigenmodes hμ hlam]
  exact ⟨fun h ↦ lt_of_le_of_ne (modeRate_nonneg _ _) (Ne.symm h), fun h ↦ h.ne'⟩

/-- Inactive eigenmodes incur $d_{c,i}^\star(\mu) = \lambda_{c,i}$. -/
theorem modeDistortion_of_notMem_activeEigenmodes {lam_c : ι → ℝ} {μ : ℝ} {i : ι}
    (hi : i ∉ activeEigenmodes lam_c μ) : modeDistortion (lam_c i) μ = lam_c i := by
  rw [mem_activeEigenmodes_iff, not_lt] at hi; rw [modeDistortion_def]; exact min_eq_left hi

/-- Active eigenmodes incur distortion $d_{c,i}^\star(\mu) = \mu$. -/
theorem modeDistortion_of_mem_activeEigenmodes {lam_c : ι → ℝ} {μ : ℝ} {i : ι}
    (hi : i ∈ activeEigenmodes lam_c μ) : modeDistortion (lam_c i) μ = μ := by
  rw [mem_activeEigenmodes_iff] at hi; rw [modeDistortion_def]; exact min_eq_right hi.le

/-- Active eigenmodes at $\mu > 0$ receive rate
$r_{c,i}^\star(\mu) = \frac{1}{2}\log_2(\lambda_{c,i}/\mu)$. -/
theorem modeRate_of_mem_activeEigenmodes {lam_c : ι → ℝ} {μ : ℝ} (hμ : 0 < μ) {i : ι}
    (hi : i ∈ activeEigenmodes lam_c μ) :
    modeRate (lam_c i) μ = 2⁻¹ * Real.logb 2 (lam_c i / μ) := by
  have hlt : μ < lam_c i := mem_activeEigenmodes_iff.mp hi
  have hlog : 0 ≤ Real.logb 2 (lam_c i / μ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hμ).mpr hlt.le)) (Real.log_pos one_lt_two).le
  rw [modeRate_def, max_eq_right hlog]

/-- Active-set decomposition of `componentWaterfillingRate` (`\label{app:proof_water}`,
eq. (13)). -/
theorem componentWaterfillingRate_eq_sum_activeEigenmodes {lam_c : ι → ℝ}
    (hlam : ∀ i : ι, 0 < lam_c i) {μ : ℝ} (hμ : 0 < μ) :
    componentWaterfillingRate lam_c μ = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i ∈ activeEigenmodes lam_c μ, 2⁻¹ * Real.logb 2 (lam_c i / μ) := by
  rw [componentWaterfillingRate_def]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (activeEigenmodes lam_c μ))
    fun i _ hi ↦ (modeRate_eq_zero_iff_notMem_activeEigenmodes hμ (hlam i)).mpr hi]
  exact Finset.sum_congr rfl fun i hi ↦ modeRate_of_mem_activeEigenmodes hμ hi

/-- Active-set decomposition of `componentWaterfillingDistortion` (`\label{app:proof_water}`,
eq. (13)). -/
theorem componentWaterfillingDistortion_eq_sum_compl_add_activeEigenmodeCount [DecidableEq ι]
    (lam_c : ι → ℝ) (μ : ℝ) :
    componentWaterfillingDistortion lam_c μ = (Fintype.card ι : ℝ)⁻¹ *
      ((∑ i ∈ (activeEigenmodes lam_c μ)ᶜ, lam_c i) + (activeEigenmodeCount lam_c μ : ℝ) * μ) := by
  rw [componentWaterfillingDistortion_def, activeEigenmodeCount_def]; congr 1
  rw [← Finset.sum_compl_add_sum (activeEigenmodes lam_c μ)]; congr 1
  · exact Finset.sum_congr rfl fun i hi ↦
      modeDistortion_of_notMem_activeEigenmodes (Finset.mem_compl.mp hi)
  · rw [Finset.sum_congr rfl fun i hi ↦ modeDistortion_of_mem_activeEigenmodes hi,
      Finset.sum_const, nsmul_eq_mul]

/-- Antitonicity of `activeEigenmodes`: $A_c(\mu_2) \subseteq A_c(\mu_1)$ for $\mu_1 \le \mu_2$. -/
theorem activeEigenmodes_anti (lam_c : ι → ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    activeEigenmodes lam_c μ₂ ⊆ activeEigenmodes lam_c μ₁ := fun _ hi ↦
  mem_activeEigenmodes_iff.mpr (hμ.trans_lt (mem_activeEigenmodes_iff.mp hi))

/-- Antitonicity of `activeEigenmodeCount`: $L_c(\mu_2) \le L_c(\mu_1)$ for $\mu_1 \le \mu_2$. -/
theorem activeEigenmodeCount_anti (lam_c : ι → ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    activeEigenmodeCount lam_c μ₂ ≤ activeEigenmodeCount lam_c μ₁ := by
  rw [activeEigenmodeCount_def, activeEigenmodeCount_def]
  exact Finset.card_le_card (activeEigenmodes_anti lam_c hμ)

end KLTAndPruning

/-! ### 3. Appendix D: Offline Real and Proper-Complex EM Updates -/

section RealEMUpdates

variable {τ κ ι : Type*}

/-- E-step posterior responsibility $r_{j,c}$ for real Gaussian-mixture EM (`\label{app:em}`,
eq. (23)). -/
def emResponsibility [Fintype κ] [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (c : κ) : ℝ :=
  mapPosteriorScore p μ R c x / ∑ d : κ, mapPosteriorScore p μ R d x

/-- Definitional unfolding of `emResponsibility`. -/
theorem emResponsibility_def [Fintype κ] [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (c : κ) :
    emResponsibility p μ R x c =
      mapPosteriorScore p μ R c x / ∑ d : κ, mapPosteriorScore p μ R d x := by rfl

/-- M-step prior weight update $\pi_c^{\mathrm{new}}$ (`\label{app:em}`, eq. (24)). -/
def emNewWeight [Fintype τ] (r : τ → κ → ℝ) (c : κ) : ℝ :=
  (Fintype.card τ : ℝ)⁻¹ * ∑ j : τ, r j c

/-- Definitional unfolding of `emNewWeight`. -/
theorem emNewWeight_def [Fintype τ] (r : τ → κ → ℝ) (c : κ) :
    emNewWeight r c = (Fintype.card τ : ℝ)⁻¹ * ∑ j : τ, r j c := by rfl

/-- M-step component mean update $\mu_c^{\mathrm{new}}$ (`\label{app:em}`, eq. (24)). -/
def emNewMean [Fintype τ] (r : τ → κ → ℝ) (x : τ → EuclideanSpace ℝ ι) (c : κ) :
    EuclideanSpace ℝ ι :=
  (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • x j

/-- Definitional unfolding of `emNewMean`. -/
theorem emNewMean_def [Fintype τ] (r : τ → κ → ℝ) (x : τ → EuclideanSpace ℝ ι) (c : κ) :
    emNewMean r x c = (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • x j := by rfl

/-- Rank-one outer product $v v^\top \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$. -/
def outerProdMatrix (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := Matrix.of fun i₁ i₂ ↦ v i₁ * v i₂

@[simp, grind =]
theorem outerProdMatrix_apply (v : EuclideanSpace ℝ ι) (i₁ i₂ : ι) :
    outerProdMatrix v i₁ i₂ = v i₁ * v i₂ := by rfl

/-- M-step component covariance update $R_c^{\mathrm{new}}$ (`\label{app:em}`, eq. (24)). -/
def emNewCov [Fintype τ] (r : τ → κ → ℝ) (x : τ → EuclideanSpace ℝ ι)
    (μ_new : EuclideanSpace ℝ ι) (c : κ) : Matrix ι ι ℝ :=
  (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • outerProdMatrix (x j - μ_new)

/-- Definitional unfolding of `emNewCov`. -/
theorem emNewCov_def [Fintype τ] (r : τ → κ → ℝ) (x : τ → EuclideanSpace ℝ ι)
    (μ_new : EuclideanSpace ℝ ι) (c : κ) : emNewCov r x μ_new c =
      (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • outerProdMatrix (x j - μ_new) := by rfl

/-- Tikhonov-regularized covariance update $R_c^{\mathrm{new}} + \lambda I$. -/
def tikhonovRegCov [DecidableEq ι] (R_c : Matrix ι ι ℝ) (lam : ℝ) : Matrix ι ι ℝ :=
  R_c + lam • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `tikhonovRegCov`. -/
theorem tikhonovRegCov_def [DecidableEq ι] (R_c : Matrix ι ι ℝ) (lam : ℝ) :
    tikhonovRegCov R_c lam = R_c + lam • (1 : Matrix ι ι ℝ) := by rfl

private lemma mapPosteriorScore_nonneg_aux [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (c : κ) (x : EuclideanSpace ℝ ι) :
    0 ≤ mapPosteriorScore p μ R c x := by
  rw [mapPosteriorScore_apply]
  exact mul_nonneg (NNReal.coe_nonneg _) (multivariateGaussianPDFReal_nonneg (μ c) (R c) x)

private lemma sum_mapPosteriorScore_pos [Fintype κ] [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (h : ∃ c : κ, 0 < p.weights c ∧ (R c).PosDef) (x : EuclideanSpace ℝ ι) :
    0 < ∑ d : κ, mapPosteriorScore p μ R d x := by
  obtain ⟨c, hpc, hRc⟩ := h
  refine Finset.sum_pos' (fun d _ ↦ mapPosteriorScore_nonneg_aux p μ R d x)
    ⟨c, Finset.mem_univ c, ?_⟩
  rw [mapPosteriorScore_apply]
  exact mul_pos (by exact_mod_cast hpc) (multivariateGaussianPDFReal_pos hRc.det_pos (μ c) x)

/-- Nonnegativity of E-step responsibilities $r_{j,c} \ge 0$ (`\label{app:em}`, eq. (23)). -/
theorem emResponsibility_nonneg [Fintype κ] [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (c : κ) :
    0 ≤ emResponsibility p μ R x c :=
  div_nonneg (mapPosteriorScore_nonneg_aux p μ R c x)
    (Finset.sum_nonneg fun d _ ↦ mapPosteriorScore_nonneg_aux p μ R d x)

/-- Normalization $\sum_{c \in \kappa} r_{j,c} = 1$ of E-step responsibilities (`\label{app:em}`,
eq. (23)). -/
theorem sum_emResponsibility_eq_one [Fintype κ] [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (h : ∃ c : κ, 0 < p.weights c ∧ (R c).PosDef) (x : EuclideanSpace ℝ ι) :
    ∑ c : κ, emResponsibility p μ R x c = 1 := by
  simp only [emResponsibility_def, ← Finset.sum_div]
  exact div_self (sum_mapPosteriorScore_pos μ h x).ne'

/-- Equivalence between MAP component selection and maximum E-step responsibility. -/
theorem isMAPComponent_iff_emResponsibility_le [Fintype κ] [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (h : ∃ d : κ, 0 < p.weights d ∧ (R d).PosDef) (x : EuclideanSpace ℝ ι) (c : κ) :
    IsMAPComponent p μ R x c ↔
      ∀ d : κ, emResponsibility p μ R x d ≤ emResponsibility p μ R x c := by
  have hpos := sum_mapPosteriorScore_pos μ h x
  simp only [isMAPComponent_iff, emResponsibility_def, div_le_div_iff_of_pos_right hpos]

/-- Nonnegativity of M-step prior weights $\pi_c^{\mathrm{new}} \ge 0$ (`\label{app:em}`,
eq. (24)). -/
theorem emNewWeight_nonneg [Fintype τ] {r : τ → κ → ℝ} {c : κ} (hr : ∀ j : τ, 0 ≤ r j c) :
    0 ≤ emNewWeight r c := by
  rw [emNewWeight_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ hr j)

/-- Simplex normalization of M-step prior weights (`\label{app:em}`, eq. (24)). -/
theorem sum_emNewWeight_eq_one [Fintype τ] [Nonempty τ] [Fintype κ] {r : τ → κ → ℝ}
    (hr : ∀ j : τ, ∑ c : κ, r j c = 1) : ∑ c : κ, emNewWeight r c = 1 := by
  have hcard : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [emNewWeight_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]

/-- Zero-mean specialization of `emNewMean` (`\label{app:em}`, lines 688–689). -/
@[simp, grind =]
theorem emNewMean_zero [Fintype τ] (r : τ → κ → ℝ) (c : κ) :
    emNewMean r (fun _ : τ ↦ (0 : EuclideanSpace ℝ ι)) c = 0 := by simp [emNewMean_def]

/-- First-order stationarity $\sum_j r_{j,c}(x^{(j)} - \mu_c^{\mathrm{new}}) = 0$. -/
theorem sum_smul_sub_emNewMean_eq_zero [Fintype τ] {r : τ → κ → ℝ}
    (x : τ → EuclideanSpace ℝ ι) {c : κ} (hr : ∑ j : τ, r j c ≠ 0) :
    ∑ j : τ, r j c • (x j - emNewMean r x c) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, emNewMean_def,
    smul_inv_smul₀ hr, sub_self]

/-- Weighted least-squares bias-variance decomposition for `emNewMean`. -/
theorem sum_mul_norm_sub_sq_eq_emNewMean [Fintype τ] [Fintype ι] {r : τ → κ → ℝ}
    (x : τ → EuclideanSpace ℝ ι) {c : κ} (hr : ∑ j : τ, r j c ≠ 0) (m : EuclideanSpace ℝ ι) :
    ∑ j : τ, r j c * ‖x j - m‖ ^ 2 =
      (∑ j : τ, r j c * ‖x j - emNewMean r x c‖ ^ 2) +
        (∑ j : τ, r j c) * ‖emNewMean r x c - m‖ ^ 2 := by
  set μ_c := emNewMean r x c
  have hterm (j : τ) : r j c * ‖x j - m‖ ^ 2 = r j c * ‖x j - μ_c‖ ^ 2 +
      2 * ⟪r j c • (x j - μ_c), μ_c - m⟫ + r j c * ‖μ_c - m‖ ^ 2 := by
    rw [show x j - m = (x j - μ_c) + (μ_c - m) by abel, norm_add_sq_real, inner_smul_left]
    simp only [conj_trivial]; ring
  have h0 : ⟪∑ j : τ, r j c • (x j - μ_c), μ_c - m⟫ = 0 := by
    rw [sum_smul_sub_emNewMean_eq_zero x hr, inner_zero_left]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    ← Finset.sum_mul, h0, mul_zero, add_zero]

/-- Weighted least-squares optimality of `emNewMean`. -/
theorem sum_mul_norm_sub_emNewMean_sq_le [Fintype τ] [Fintype ι] {r : τ → κ → ℝ}
    (x : τ → EuclideanSpace ℝ ι) {c : κ} (hr_nn : ∀ j : τ, 0 ≤ r j c)
    (hr_ne : ∑ j : τ, r j c ≠ 0) (m : EuclideanSpace ℝ ι) :
    ∑ j : τ, r j c * ‖x j - emNewMean r x c‖ ^ 2 ≤ ∑ j : τ, r j c * ‖x j - m‖ ^ 2 := by
  rw [sum_mul_norm_sub_sq_eq_emNewMean x hr_ne m]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hr_nn j) (sq_nonneg _))

/-- Every rank-one outer product matrix `outerProdMatrix v` is symmetric/Hermitian. -/
theorem isHermitian_outerProdMatrix (v : EuclideanSpace ℝ ι) : (outerProdMatrix v).IsHermitian := by
  ext i₁ i₂; simp [outerProdMatrix_apply, mul_comm]

/-- Every rank-one outer product matrix `outerProdMatrix v` is positive semidefinite. -/
theorem posSemidef_outerProdMatrix [Finite ι] (v : EuclideanSpace ℝ ι) :
    (outerProdMatrix v).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_outerProdMatrix v, fun u ↦ ?_⟩
  have hquad : star u ⬝ᵥ (outerProdMatrix v *ᵥ u) = (∑ i : ι, u i * v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, outerProdMatrix_apply, Pi.star_apply, star_trivial,
      sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact sq_nonneg _

/-- Symmetry / Hermitian property of M-step covariance `emNewCov` (`\label{app:em}`, eq. (24)). -/
theorem isHermitian_emNewCov [Fintype τ] (r : τ → κ → ℝ) (x : τ → EuclideanSpace ℝ ι)
    (μ_new : EuclideanSpace ℝ ι) (c : κ) : (emNewCov r x μ_new c).IsHermitian := by
  ext i₁ i₂
  simp [emNewCov_def, Matrix.sum_apply, outerProdMatrix_apply, mul_comm (x _ i₁ - μ_new i₁)]

/-- Positive semidefiniteness of M-step covariance `emNewCov` (`\label{app:em}`, eq. (24)). -/
theorem posSemidef_emNewCov [Fintype τ] [Finite ι] {r : τ → κ → ℝ}
    (x : τ → EuclideanSpace ℝ ι) (μ_new : EuclideanSpace ℝ ι) {c : κ}
    (hr : ∀ j : τ, 0 ≤ r j c) : (emNewCov r x μ_new c).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_emNewCov r x μ_new c, fun u ↦ ?_⟩
  have hquad : star u ⬝ᵥ (emNewCov r x μ_new c *ᵥ u) =
      (∑ j : τ, r j c)⁻¹ * ∑ j : τ, r j c * (star u ⬝ᵥ (outerProdMatrix (x j - μ_new) *ᵥ u)) := by
    simp only [emNewCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sum_mulVec, dotProduct_sum]
  rw [hquad]
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ hr j))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr j)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (posSemidef_outerProdMatrix (x j - μ_new))).2 u))

/-- Strict positive definiteness of `tikhonovRegCov R_c lam` for $R_c \succeq 0$ and $\lambda > 0$
(`\label{app:em}`, lines 694–697). -/
theorem posDef_tikhonovRegCov [Finite ι] [DecidableEq ι] {R_c : Matrix ι ι ℝ}
    (hR : R_c.PosSemidef) {lam : ℝ} (hlam : 0 < lam) : (tikhonovRegCov R_c lam).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [tikhonovRegCov_def, add_comm]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef hR

/-- Strict positive definiteness under the trace-scaled Tikhonov schedule
$\lambda = 10^{-4}\mathrm{tr}(R_c^{\mathrm{new}})/n$ (`\label{app:em}`, line 696). -/
theorem posDef_tikhonovRegCov_trace_schedule [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {R_c : Matrix ι ι ℝ} (hR : R_c.PosSemidef) (htr : 0 < R_c.trace) :
    (tikhonovRegCov R_c (10⁻¹ ^ 4 * R_c.trace / (Fintype.card ι : ℝ))).PosDef :=
  posDef_tikhonovRegCov hR (by positivity)

end RealEMUpdates

/-! ### 4. Proper-Complex CSI EM Updates and Tikhonov Regularization -/

section ComplexEMUpdates

variable {τ κ ι : Type*}

/-- Proper-complex E-step posterior responsibility (`\label{app:em}`, lines 671–677). -/
def complexEmResponsibility [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) (c : κ) : ℝ :=
  ((p.weights c : ℝ) * properComplexGaussianPDFReal (μ c) (C c) z) /
    ∑ d : κ, (p.weights d : ℝ) * properComplexGaussianPDFReal (μ d) (C d) z

/-- Definitional unfolding of `complexEmResponsibility`. -/
theorem complexEmResponsibility_def [Fintype κ] [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 κ)
    (μ : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) (c : κ) :
    complexEmResponsibility p μ C z c =
      ((p.weights c : ℝ) * properComplexGaussianPDFReal (μ c) (C c) z) /
        ∑ d : κ, (p.weights d : ℝ) * properComplexGaussianPDFReal (μ d) (C d) z := by rfl

/-- Nonnegativity of proper-complex E-step responsibilities (`\label{app:em}`, eq. (23)). -/
theorem complexEmResponsibility_nonneg [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → ι → ℂ) (C : κ → Matrix ι ι ℂ) (z : ι → ℂ) (c : κ) :
    0 ≤ complexEmResponsibility p μ C z c :=
  div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg _ _ _))

/-- Normalization of proper-complex E-step responsibilities (`\label{app:em}`, eq. (23)). -/
theorem sum_complexEmResponsibility_eq_one [Fintype κ] [Fintype ι] [DecidableEq ι]
    {p : StdSimplex ℝ≥0 κ} (μ : κ → ι → ℂ) {C : κ → Matrix ι ι ℂ}
    (h : ∃ c : κ, 0 < p.weights c ∧ (C c).PosDef) (z : ι → ℂ) :
    ∑ c : κ, complexEmResponsibility p μ C z c = 1 := by
  obtain ⟨c₀, hpc₀, hCc₀⟩ := h
  have hsum_pos :
      0 < ∑ d : κ, (p.weights d : ℝ) * properComplexGaussianPDFReal (μ d) (C d) z :=
    Finset.sum_pos'
      (fun d _ ↦ mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg _ _ _))
      ⟨c₀, Finset.mem_univ c₀,
        mul_pos (by exact_mod_cast hpc₀) (properComplexGaussianPDFReal_pos _ _ hCc₀)⟩
  simp only [complexEmResponsibility_def, ← Finset.sum_div]; exact div_self hsum_pos.ne'

/-- Proper-complex M-step component mean update $\mu_c^{\mathrm{new}}$ (`\label{app:em}`,
eq. (24)). -/
def complexEmNewMean [Fintype τ] (r : τ → κ → ℝ) (z : τ → ι → ℂ) (c : κ) : ι → ℂ :=
  (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • z j

/-- Definitional unfolding of `complexEmNewMean`. -/
theorem complexEmNewMean_def [Fintype τ] (r : τ → κ → ℝ) (z : τ → ι → ℂ) (c : κ) :
    complexEmNewMean r z c = (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • z j := by rfl

/-- Zero-mean specialization of `complexEmNewMean` (`\label{app:em}`, lines 688–689). -/
@[simp, grind =]
theorem complexEmNewMean_zero [Fintype τ] (r : τ → κ → ℝ) (c : κ) :
    complexEmNewMean r (fun _ : τ ↦ (0 : ι → ℂ)) c = 0 := by simp [complexEmNewMean_def]

/-- Rank-one Hermitian outer product
$v v^{\mathrm{H}} \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb{C}$. -/
def complexOuterProdMatrix (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i₁ i₂ ↦ v i₁ * star (v i₂)

@[simp, grind =]
theorem complexOuterProdMatrix_apply (v : ι → ℂ) (i₁ i₂ : ι) :
    complexOuterProdMatrix v i₁ i₂ = v i₁ * star (v i₂) := by rfl

/-- Every complex rank-one outer product matrix `complexOuterProdMatrix v` is Hermitian. -/
theorem isHermitian_complexOuterProdMatrix (v : ι → ℂ) :
    (complexOuterProdMatrix v).IsHermitian := by
  ext i₁ i₂; simp [complexOuterProdMatrix_apply, mul_comm]

/-- Every complex rank-one outer product matrix `complexOuterProdMatrix v` is PSD. -/
theorem posSemidef_complexOuterProdMatrix [Finite ι] (v : ι → ℂ) :
    (complexOuterProdMatrix v).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_complexOuterProdMatrix v, fun u ↦ ?_⟩
  have hquad : star u ⬝ᵥ (complexOuterProdMatrix v *ᵥ u) =
      star (∑ i : ι, star (v i) * u i) * (∑ i : ι, star (v i) * u i) := by
    simp only [dotProduct, Matrix.mulVec, complexOuterProdMatrix_apply, Pi.star_apply,
      star_sum, star_mul, star_star]
    rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact star_mul_self_nonneg _

/-- Proper-complex M-step component covariance update $C_c^{\mathrm{new}}$
(`\label{app:em}`, eq. (24)). -/
def complexEmNewCov [Fintype τ] (r : τ → κ → ℝ) (z : τ → ι → ℂ)
    (μ_new : ι → ℂ) (c : κ) : Matrix ι ι ℂ :=
  (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • complexOuterProdMatrix (z j - μ_new)

/-- Definitional unfolding of `complexEmNewCov`. -/
theorem complexEmNewCov_def [Fintype τ] (r : τ → κ → ℝ) (z : τ → ι → ℂ)
    (μ_new : ι → ℂ) (c : κ) : complexEmNewCov r z μ_new c =
      (∑ j : τ, r j c)⁻¹ • ∑ j : τ, r j c • complexOuterProdMatrix (z j - μ_new) := by rfl

/-- Hermitian property of `complexEmNewCov` (`\label{app:em}`, eq. (24)). -/
theorem isHermitian_complexEmNewCov [Fintype τ] (r : τ → κ → ℝ) (z : τ → ι → ℂ)
    (μ_new : ι → ℂ) (c : κ) : (complexEmNewCov r z μ_new c).IsHermitian := by
  ext i₁ i₂
  simp only [complexEmNewCov_def, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.sum_apply, Complex.real_smul, complexOuterProdMatrix_apply, star_mul, star_sum,
    star_star]
  simp only [Complex.star_def, Complex.conj_ofReal, mul_comm _ (((∑ j, r j c)⁻¹ : ℝ) : ℂ)]
  exact congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Positive semidefiniteness of `complexEmNewCov` (`\label{app:em}`, eq. (24)). -/
theorem posSemidef_complexEmNewCov [Fintype τ] [Finite ι] {r : τ → κ → ℝ}
    (z : τ → ι → ℂ) (μ_new : ι → ℂ) {c : κ}
    (hr : ∀ j : τ, 0 ≤ r j c) : (complexEmNewCov r z μ_new c).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_complexEmNewCov r z μ_new c, fun u ↦ ?_⟩
  have hquad : star u ⬝ᵥ (complexEmNewCov r z μ_new c *ᵥ u) =
      (((∑ j : τ, r j c)⁻¹ : ℝ) : ℂ) *
        ∑ j : τ, (r j c : ℂ) * (star u ⬝ᵥ (complexOuterProdMatrix (z j - μ_new) *ᵥ u)) := by
    simp only [complexEmNewCov_def, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
      Matrix.sum_mulVec, dotProduct_sum]
  rw [hquad]
  exact mul_nonneg
    (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ hr j), rfl⟩)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Complex.nonneg_iff.mpr ⟨hr j, rfl⟩)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (posSemidef_complexOuterProdMatrix (z j - μ_new))).2 u))

/-- Complex Tikhonov-regularized covariance update $C_c^{\mathrm{new}} + \lambda I$
(`\label{app:em}`, lines 694–697). -/
def complexTikhonovRegCov [DecidableEq ι] (C_c : Matrix ι ι ℂ) (lam : ℝ) : Matrix ι ι ℂ :=
  C_c + (lam : ℂ) • 1

/-- Definitional unfolding of `complexTikhonovRegCov`. -/
theorem complexTikhonovRegCov_def [DecidableEq ι] (C_c : Matrix ι ι ℂ) (lam : ℝ) :
    complexTikhonovRegCov C_c lam = C_c + (lam : ℂ) • 1 := by rfl

/-- Strict positive definiteness of `complexTikhonovRegCov C_c lam` for $C_c \succeq 0$ and
$\lambda > 0$ (`\label{app:em}`, lines 694–697). -/
theorem posDef_complexTikhonovRegCov [Finite ι] [DecidableEq ι] {C_c : Matrix ι ι ℂ}
    (hC : C_c.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (complexTikhonovRegCov C_c lam).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [complexTikhonovRegCov_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · refine hC.isHermitian.add ?_
    ext i₁ i₂
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal, eq_comm (a := i₂)]
    split_ifs <;> simp
  · have hsum : star u ⬝ᵥ ((C_c + (lam : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ u) =
        (star u ⬝ᵥ (C_c *ᵥ u)) + (lam : ℂ) * (star u ⬝ᵥ u) := by
      simp [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul]
    have h1 := Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 u)
    have h2 := Complex.pos_iff.mp
      ((Matrix.posDef_iff_dotProduct_mulVec.mp (Matrix.PosDef.one (n := ι) (R := ℂ))).2 hu)
    simp only [Matrix.one_mulVec] at h2
    rw [hsum, Complex.pos_iff]
    exact ⟨by simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; nlinarith [h1.1, h2.1],
      by simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, ← h1.2, ← h2.2, mul_zero]⟩

/-- Strict positive definiteness under the trace-scaled Tikhonov schedule
$\lambda = 10^{-4}\mathrm{Re}\,\mathrm{tr}(C_c^{\mathrm{new}})/n$ (`\label{app:em}`, line 696). -/
theorem posDef_complexTikhonovRegCov_trace_schedule [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {C_c : Matrix ι ι ℂ} (hC : C_c.PosSemidef) (htr : 0 < (C_c.trace).re) :
    (complexTikhonovRegCov C_c
      (10⁻¹ ^ 4 * (C_c.trace).re / (Fintype.card ι : ℝ))).PosDef :=
  posDef_complexTikhonovRegCov hC (by positivity)

end ComplexEMUpdates

end Papers.arxiv_2605_15507
