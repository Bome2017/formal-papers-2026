module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Oehme, "Randomized Methods for
   Kernelized DMD", arXiv:2601.22867, https://arxiv.org/abs/2601.22867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedPartialCholesky
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2601_22867.Defs
public import TauCeti.Analysis.Bochner.CharFun.Bochner
public import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Random Fourier Features, oASIS Diagonal Pivoting, and Randomly Pivoted Partial Cholesky

This module formalizes Sections 3.1–3.3 (lines 145–184) of Peter Oehme, *Randomized Methods for
Kernelized DMD* (`arXiv:2601.22867`, `paper.tex`):

1. **Random Fourier Features (RFF)** (`\label{sec:randomized-kdmd}`, Section 3.1):
   complex exponential features `ψ_ℓ(x) = exp(i ⟨x, z_ℓ⟩)`, the sample-average kernel
   estimator `k_S(x, y) = S⁻¹ ∑_{ℓ=1}^S ψ_ℓ(x) star (ψ_ℓ(y))`, positive semidefiniteness of RFF
   Gram matrices, Bochner spectral measure representation (`rffKernelApprox_unbiased_of_bochner`),
   the `O(1/S)` mean-squared error bound (`rffKernelApprox_mse_eq`,
   `rffKernelApprox_mse_le_one_div`), and Gaussian RBF spectral sampling
   (`rffKernelApprox_gaussian_unbiased`).
2. **Nyström Approximation and oASIS Diagonal Pivoting** (`\label{subsec:diagonal-pivoting}`,
   Section 3.2): connection to `Matrix.nystromApprox`, equivalence of the oASIS incremental
   diagonal update `d - colsum(C_k ⊙ star R_k)` with the Schur complement diagonal
   `diag(G - C_k G[I_k, I_k]⁻¹ C_kᴴ)` (`oasis_diag_update_eq`, `oasis_greedy_pivot_iff`),
   breakdown avoidance (`oasis_greedy_pivot_pos_of_ne_zero`), and exact equivalence between the
   Nyström Schur complement and the pivoted partial Cholesky residual `G - L_k L_kᴴ`.
3. **Randomly Pivoted Partial Cholesky (RPCholesky)** (Section 3.3): positive semidefiniteness
   preservation under rank-1 Schur updates, the diagonal sampling distribution `rpCholeskyPMF`
   `ℙ(i_{k+1} = j) = diag(G_k)[j] / tr(G_k)`, one-step expected trace identity and contraction
   `≤ (1 - 1 / M) tr(G_k)` (`rpCholesky_expected_trace_le`), and `S`-step expected trace
   contraction `≤ (1 - 1 / M)^S tr(G)` (`rpCholesky_multistep_expected_trace_le`).

## Main declarations

- `Papers.arxiv_2601_22867.rffFeature`, `Papers.arxiv_2601_22867.rffKernelApprox`,
  `Papers.arxiv_2601_22867.gramMatrix_rffKernelApprox_posSemidef`,
  `Papers.arxiv_2601_22867.rffKernelApprox_unbiased`,
  `Papers.arxiv_2601_22867.rffKernelApprox_unbiased_of_bochner`,
  `Papers.arxiv_2601_22867.rffKernelApprox_mse_eq`,
  `Papers.arxiv_2601_22867.rffKernelApprox_mse_le_one_div`,
  `Papers.arxiv_2601_22867.rffKernelApprox_gaussian_unbiased`: Random Fourier Feature kernel
  estimator and its algebraic, Bochner, MSE, and Gaussian spectral properties.
- `Papers.arxiv_2601_22867.partialCholeskyCol`, `Papers.arxiv_2601_22867.partialCholeskyStep`,
  `Papers.arxiv_2601_22867.partialCholeskyStep_posSemidef`,
  `Papers.arxiv_2601_22867.partialCholeskyFactor`,
  `Papers.arxiv_2601_22867.partialCholeskyResidual`,
  `Papers.arxiv_2601_22867.partialCholesky_mul_conjTranspose_eq_nystromApprox`,
  `Papers.arxiv_2601_22867.oasis_diag_update_eq`,
  `Papers.arxiv_2601_22867.oasis_greedy_pivot_iff`,
  `Papers.arxiv_2601_22867.oasis_greedy_pivot_pos_of_ne_zero`,
  `Papers.arxiv_2601_22867.exists_oasis_greedy_pivot_of_ne_zero`: pivoted partial Cholesky
  factorization, Nyström Schur-complement equivalence, and oASIS greedy pivoting.
- `Papers.arxiv_2601_22867.rpCholeskyProb`, `Papers.arxiv_2601_22867.rpCholeskyPMF`,
  `Papers.arxiv_2601_22867.rpCholesky_expected_trace_residual`,
  `Papers.arxiv_2601_22867.rpCholesky_expected_trace_le`,
  `Papers.arxiv_2601_22867.rpCholeskySeqPMF`,
  `Papers.arxiv_2601_22867.rpCholesky_multistep_expected_trace_le`: RPCholesky sampling
  distribution and one-step / multi-step expected trace contraction bounds.

## Source correspondence

- `paper.tex`, Section 3.1 (`Random Fourier Features (RFF)`,
  lines 145–154): `rffFeature`, `rffKernelApprox`, `rffKernelApprox_eq_sum_exp`,
  `rffKernelApprox_hermitian`, `rffKernelApprox_self`, `rffKernelApprox_re_eq_cos`,
  `gramMatrix_rffKernelApprox_posSemidef`, `rffKernelApprox_unbiased`,
  `rffKernelApprox_unbiased_of_bochner`, `rffKernelApprox_mse_eq`,
  `rffKernelApprox_mse_le_one_div`, `rffKernelApprox_gaussian_unbiased`.
- `paper.tex`, Section 3.2 (`Diagonal Pivoting and oASIS`, lines 155–177):
  `nystromApprox_eq_inv_of_isUnit`, `oasis_diag_update_eq`, `oasis_greedy_pivot_iff`,
  `oasis_greedy_pivot_pos_of_ne_zero`, `partialCholesky_mul_conjTranspose_eq_nystromApprox`.
- `paper.tex`, Section 3.3 (`Randomly Pivoted Partial Cholesky
  Factorization`, lines 178–185): `partialCholeskyCol`, `partialCholeskyStep`,
  `partialCholeskyStep_posSemidef`, `rpCholeskyProb`, `rpCholeskyPMF`,
  `rpCholeskyProb_nonneg`, `sum_rpCholeskyProb_eq_one`, `rpCholesky_expected_trace_residual`,
  `rpCholesky_expected_trace_le`, `rpCholesky_multistep_expected_trace_le`.

## Formalization Notes

- In `paper.tex:159`, the Nyström approximation is written `G[I, :] G[I, I]^{-1} G[:, I]^*`; for
  an `M × M` matrix `G` and `S` pivots `I`, `G[:, I]` has shape `M × S`, `G[I, I]^{-1}` has shape
  `S × S`, and `G[:, I]^*` has shape `S × M` (`Matrix.nystromApprox` in
  `PaperLib.LinearAlgebra.Matrix.CrossApproximation`), coinciding with
  `G[I, :]ᴴ G[I, I]⁻¹ G[I, :]` when `G` is Hermitian.
- In `paper.tex:170–171`, the oASIS diagonal update is written `G[j, j] - ∑_ℓ C_k[j, ℓ] R_k[j, ℓ]`
  for `R_k = G[:, I_k] G[I_k, I_k]^{-*}`; over `ℂ`, `(C_k G[I_k, I_k]^{-1} C_k^*)[j, j]` equals
  `∑_ℓ C_k[j, ℓ] star (R_k[j, ℓ])` (`oasis_diag_update_eq`), reducing to the unconjugated sum
  over `ℝ`.
-/

public section

open scoped ComplexOrder RealInnerProductSpace

namespace Papers.arxiv_2601_22867

open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Random Fourier Features (Section 3.1) -/

section RandomFourierFeatures

/-- The Random Fourier Feature observable `ψ_z(x) = exp(i ⟨x, z⟩)` for `x, z : Fin N → ℝ`. -/
@[expose]
noncomputable def rffFeature {N : ℕ} (z x : Fin N → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((dotProduct x z : ℝ) : ℂ))

/-- Definitional expansion of `rffFeature`. -/
theorem rffFeature_def {N : ℕ} (z x : Fin N → ℝ) :
    rffFeature z x = Complex.exp (Complex.I * ((dotProduct x z : ℝ) : ℂ)) := rfl

/-- Complex conjugate of `rffFeature z x` equals `exp(-i ⟨x, z⟩)`. -/
theorem star_rffFeature {N : ℕ} (z x : Fin N → ℝ) :
    star (rffFeature z x) = Complex.exp (-Complex.I * ((dotProduct x z : ℝ) : ℂ)) := by
  rw [rffFeature_def, Complex.star_def, ← Complex.exp_conj]
  simp [mul_comm]

/-- Product `ψ_z(x) * star (ψ_z(y)) = exp(i ⟨x - y, z⟩)` for shift-invariant RFF features. -/
theorem rffFeature_mul_star {N : ℕ} (z x y : Fin N → ℝ) :
    rffFeature z x * star (rffFeature z y) =
      Complex.exp (Complex.I * ((dotProduct (x - y) z : ℝ) : ℂ)) := by
  rw [rffFeature_def, star_rffFeature, ← Complex.exp_add, sub_dotProduct, Complex.ofReal_sub]
  congr 1
  ring

/-- The Random Fourier Features sample-average kernel estimator
`k_S(x, y) = S⁻¹ ∑_{ℓ=1}^S ψ_{z_ℓ}(x) star (ψ_{z_ℓ}(y))`. -/
@[expose]
noncomputable def rffKernelApprox {N S : ℕ}
    (z : Fin S → Fin N → ℝ) (x y : Fin N → ℝ) : ℂ :=
  (1 / (S : ℂ)) * ∑ l : Fin S, rffFeature (z l) x * star (rffFeature (z l) y)

/-- Definitional expansion of `rffKernelApprox`. -/
theorem rffKernelApprox_def {N S : ℕ}
    (z : Fin S → Fin N → ℝ) (x y : Fin N → ℝ) :
    rffKernelApprox z x y =
      (1 / (S : ℂ)) * ∑ l : Fin S, rffFeature (z l) x * star (rffFeature (z l) y) := rfl

/-- Shift-invariant expansion `k_S(x, y) = S⁻¹ ∑_{ℓ=1}^S exp(i ⟨x - y, z_ℓ⟩)`. -/
theorem rffKernelApprox_eq_sum_exp {N S : ℕ}
    (z : Fin S → Fin N → ℝ) (x y : Fin N → ℝ) :
    rffKernelApprox z x y =
      (1 / (S : ℂ)) *
        ∑ l : Fin S, Complex.exp (Complex.I * ((dotProduct (x - y) (z l) : ℝ) : ℂ)) := by
  simp only [rffKernelApprox_def, rffFeature_mul_star]

/-- Conjugate symmetry `k_S(y, x) = star (k_S(x, y))` of the RFF kernel estimator. -/
theorem rffKernelApprox_hermitian {N S : ℕ}
    (z : Fin S → Fin N → ℝ) (x y : Fin N → ℝ) :
    rffKernelApprox z y x = star (rffKernelApprox z x y) := by
  simp only [rffKernelApprox_def, star_mul', star_sum, star_div₀, star_one, star_natCast,
    star_star, mul_comm (star (rffFeature _ x))]

/-- Diagonal normalization `k_S(x, x) = 1` for `S > 0`. -/
theorem rffKernelApprox_self {N S : ℕ} (hS : 0 < S)
    (z : Fin S → Fin N → ℝ) (x : Fin N → ℝ) :
    rffKernelApprox z x x = 1 := by
  have hSne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  simp [rffKernelApprox_eq_sum_exp, hSne]

/-- Real part `(k_S(x, y)).re = S⁻¹ ∑_{ℓ=1}^S cos(⟨x - y, z_ℓ⟩)`. -/
theorem rffKernelApprox_re_eq_cos {N S : ℕ}
    (z : Fin S → Fin N → ℝ) (x y : Fin N → ℝ) :
    (rffKernelApprox z x y).re =
      (1 / (S : ℝ)) * ∑ l : Fin S, Real.cos (dotProduct (x - y) (z l)) := by
  rw [rffKernelApprox_eq_sum_exp]
  have h1 : (1 / (S : ℂ)) = ((1 / (S : ℝ) : ℝ) : ℂ) := by simp
  rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- The RFF Gram matrix `G_S[i, j] = k_S(X.col j, X.col i)` is Hermitian positive semidefinite
for any frequencies `z : Fin S → Fin N → ℝ` and data matrix `X : Matrix (Fin N) (Fin M) ℝ`. -/
theorem gramMatrix_rffKernelApprox_posSemidef {N M S : ℕ}
    (z : Fin S → Fin N → ℝ) (X : Matrix (Fin N) (Fin M) ℝ) :
    (Matrix.of fun i j : Fin M ↦ rffKernelApprox z (X.col j) (X.col i)).PosSemidef := by
  let Psi : (Fin N → ℂ) → Fin S → ℂ := fun x l ↦
    (1 / ((Real.sqrt S : ℝ) : ℂ)) * star (rffFeature (z l) (fun j ↦ (x j).re))
  have hEq :
      (Matrix.of fun i j : Fin M ↦ rffKernelApprox z (X.col j) (X.col i)) =
        gramMatrix (featureKernel Psi) (X.map Complex.ofReal) := by
    ext i j
    simp only [Matrix.of_apply, rffKernelApprox_def, gramMatrix_apply, featureKernel_def, Psi,
      dotProduct, Pi.star_apply, star_mul', star_star, Matrix.col_apply, Matrix.map_apply,
      Complex.ofReal_re]
    have hcoeff :
        (1 / ((Real.sqrt S : ℝ) : ℂ)) * star (1 / ((Real.sqrt S : ℝ) : ℂ)) = 1 / (S : ℂ) := by
      rw [star_div₀, star_one, ← Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal,
        div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg S)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hcoeff]
    change (1 / ((Real.sqrt S : ℝ) : ℂ)) * star (1 / ((Real.sqrt S : ℝ) : ℂ)) *
        (rffFeature (z l) (fun a ↦ X a j) * star (rffFeature (z l) (fun a ↦ X a i))) =
      ((1 / ((Real.sqrt S : ℝ) : ℂ)) * star (rffFeature (z l) (fun a ↦ X a i))) *
        (star (1 / ((Real.sqrt S : ℝ) : ℂ)) * rffFeature (z l) (fun a ↦ X a j))
    ring
  rw [hEq]
  exact gramMatrix_featureKernel_posSemidef Psi (X.map Complex.ofReal)

private lemma integral_fin_sum {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (g : Fin m → Ω → E) (hg : ∀ l : Fin m, Integrable (g l) P) :
    Integrable (fun ω ↦ ∑ l : Fin m, g l ω) P ∧
      ∫ ω, ∑ l : Fin m, g l ω ∂P = ∑ l : Fin m, ∫ ω, g l ω ∂P := by
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨hint_init, hval_init⟩ := ih (fun l ↦ g l.castSucc) (fun l ↦ hg l.castSucc)
      simp only [Fin.sum_univ_castSucc]
      exact ⟨hint_init.add (hg (Fin.last m)),
        by rw [integral_add hint_init (hg (Fin.last m)), hval_init]⟩

/-- **Unbiasedness of Random Fourier Features (`paper.tex:147–150`)**:
If `z_1, …, z_S` are identically distributed draws from the spectral measure `μ` of a
shift-invariant Bochner kernel `k(x, y) = ∫ w, exp(i ⟨x - y, w⟩) ∂μ(w)` and `0 < S`, then
`𝔼[k_S(x, y)] = k(x, y)`. -/
theorem rffKernelApprox_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N S : ℕ} (hS : 0 < S) {μ : Measure (Fin N → ℝ)}
    {z : Fin S → Ω → Fin N → ℝ} (hz_meas : ∀ l : Fin S, Measurable (z l))
    (hz_law : ∀ l : Fin S, Measure.map (z l) P = μ)
    (x y : Fin N → ℝ) :
    ∫ ω, rffKernelApprox (fun l ↦ z l ω) x y ∂P =
      ∫ w, Complex.exp (Complex.I * ((dotProduct (x - y) w : ℝ) : ℂ)) ∂μ := by
  let f : (Fin N → ℝ) → ℂ := fun w ↦
    Complex.exp (Complex.I * ((dotProduct (x - y) w : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf_norm : ∀ w : Fin N → ℝ, ‖f w‖ = 1 := by
    intro w
    dsimp [f]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hf_int : ∀ l : Fin S, Integrable (fun ω ↦ f (z l ω)) P := by
    intro l
    exact Integrable.of_bound (hf_cont.aestronglyMeasurable.comp_measurable (hz_meas l)) 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [hf_norm])
  have hlaw_int : ∀ l : Fin S, ∫ ω, f (z l ω) ∂P = ∫ w, f w ∂μ := by
    intro l
    rw [← hz_law l, integral_map (hz_meas l).aemeasurable hf_cont.aestronglyMeasurable]
  have hSne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  simp_rw [rffKernelApprox_eq_sum_exp]
  rw [integral_const_mul, (integral_fin_sum _ hf_int).2]
  simp only [hlaw_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div_mul_cancel hSne, one_mul]

/-- **Bochner's theorem representation and unbiasedness for RFF (`paper.tex:147–150`)**:
For any continuous, positive-definite, normalized function `k : EuclideanSpace ℝ (Fin N) → ℂ`
(`k 0 = 1`), there exists a unique spectral Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin N)` such that i.i.d. draws `z_1, …, z_S` (`0 < S`) from `μ` satisfy
`𝔼[k_S(x, y)] = k(x - y)` for all `x, y : EuclideanSpace ℝ (Fin N)`. -/
theorem rffKernelApprox_unbiased_of_bochner {N : ℕ}
    {k : EuclideanSpace ℝ (Fin N) → ℂ}
    (hcont : Continuous k) (hpd : TauCeti.IsPositiveDefiniteSub k) (hk0 : k 0 = 1) :
    ∃! μ : Measure (EuclideanSpace ℝ (Fin N)),
      IsProbabilityMeasure μ ∧
        charFun μ = k ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {S : ℕ} (_hS : 0 < S) {z : Fin S → Ω → EuclideanSpace ℝ (Fin N)}
          (_hz_meas : ∀ l : Fin S, Measurable (z l))
          (_hz_law : ∀ l : Fin S, Measure.map (z l) P = μ)
          (x y : EuclideanSpace ℝ (Fin N)),
          ∫ ω, rffKernelApprox (fun l ↦ WithLp.ofLp (z l ω))
            (WithLp.ofLp x) (WithLp.ofLp y) ∂P = k (x - y) := by
  obtain ⟨μ, ⟨hμ_prob, hμ_char⟩, huniq⟩ :=
    (TauCeti.bochner_charFun_probabilityMeasure k).mp ⟨hcont, hpd, hk0⟩
  refine ⟨μ, ⟨hμ_prob, hμ_char, ?_⟩, fun ν ⟨hν_prob, hν_char, _⟩ ↦ huniq ν ⟨hν_prob, hν_char⟩⟩
  intro Ω _ P _ S hS z hz_meas hz_law x y
  have hofLp_cont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).continuous
  have hz'_meas : ∀ l : Fin S, Measurable (fun ω ↦ WithLp.ofLp (z l ω)) :=
    fun l ↦ hofLp_cont.measurable.comp (hz_meas l)
  have hz'_law : ∀ l : Fin S,
      Measure.map (fun ω ↦ WithLp.ofLp (z l ω)) P = μ.map WithLp.ofLp := by
    intro l
    change Measure.map (WithLp.ofLp ∘ z l) P = μ.map WithLp.ofLp
    rw [← Measure.map_map hofLp_cont.measurable (hz_meas l), hz_law l]
  rw [rffKernelApprox_unbiased hS hz'_meas hz'_law (WithLp.ofLp x) (WithLp.ofLp y)]
  have hint_cont : Continuous (fun w : Fin N → ℝ ↦
      Complex.exp (Complex.I * ((dotProduct (WithLp.ofLp x - WithLp.ofLp y) w : ℝ) : ℂ))) := by
    fun_prop
  rw [integral_map hofLp_cont.aemeasurable hint_cont.aestronglyMeasurable]
  have hchar :
      (∫ u : EuclideanSpace ℝ (Fin N),
        Complex.exp (Complex.I *
          ((dotProduct (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp u) : ℝ) : ℂ)) ∂μ) =
      charFun μ (x - y) := by
    rw [MeasureTheory.charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hinner :
        inner ℝ u (x - y) = dotProduct (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp u) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hinner, mul_comm Complex.I]
  rw [hchar, hμ_char]

/-- **Exact Mean-Squared Error of Random Fourier Features (`paper.tex:153`)**:
For pairwise independent spectral draws `z_1, …, z_S` (`0 < S`) with
`𝔼[exp(i ⟨x - y, z_ℓ⟩)] = k`,
`𝔼[‖k_S(x, y) - k‖²] = (1 - ‖k‖²) / S`. -/
theorem rffKernelApprox_mse_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N S : ℕ} (hS : 0 < S) {z : Fin S → Ω → Fin N → ℝ}
    (hz_meas : ∀ l : Fin S, Measurable (z l))
    (hz_indep : Pairwise (fun l₁ l₂ ↦ IndepFun (z l₁) (z l₂) P))
    (x y : Fin N → ℝ) (k : ℂ)
    (hk : ∀ l : Fin S,
      ∫ ω, Complex.exp (Complex.I * ((dotProduct (x - y) (z l ω) : ℝ) : ℂ)) ∂P = k) :
    ∫ ω, ‖rffKernelApprox (fun l ↦ z l ω) x y - k‖ ^ 2 ∂P =
      (1 - ‖k‖ ^ 2) / (S : ℝ) := by
  let f : (Fin N → ℝ) → ℂ := fun w ↦
    Complex.exp (Complex.I * ((dotProduct (x - y) w : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf_norm : ∀ w : Fin N → ℝ, ‖f w‖ = 1 := by
    intro w
    dsimp [f]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hf_int : ∀ l : Fin S, Integrable (fun ω ↦ f (z l ω)) P := fun l ↦
    Integrable.of_bound (hf_cont.aestronglyMeasurable.comp_measurable (hz_meas l)) 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [hf_norm])
  let Y : Fin S → Ω → ℂ := fun l ω ↦ f (z l ω) - k
  have hY_meas : ∀ l : Fin S, Measurable (Y l) :=
    fun l ↦ (hf_cont.measurable.comp (hz_meas l)).sub_const k
  have hY_int : ∀ l : Fin S, Integrable (Y l) P := fun l ↦
    Integrable.of_bound (hY_meas l).aestronglyMeasurable (1 + ‖k‖)
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [Y]
        exact (norm_sub_le (f (z l ω)) k).trans (by rw [hf_norm]))
  have hY_mean : ∀ l : Fin S, ∫ ω, Y l ω ∂P = 0 := by
    intro l
    dsimp [Y]
    rw [integral_sub (hf_int l) (integrable_const k), integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul, hk l, sub_self]
  have hprod_int : ∀ l₁ l₂ : Fin S, Integrable (fun ω ↦ Y l₁ ω * star (Y l₂ ω)) P := by
    intro l₁ l₂
    have hmeas : Measurable (fun ω ↦ Y l₁ ω * star (Y l₂ ω)) :=
      (hY_meas l₁).mul (continuous_star.measurable.comp (hY_meas l₂))
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 + ‖k‖) * (1 + ‖k‖))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_star]
    have hb₁ : ‖Y l₁ ω‖ ≤ 1 + ‖k‖ := (norm_sub_le (f (z l₁ ω)) k).trans (by rw [hf_norm])
    have hb₂ : ‖Y l₂ ω‖ ≤ 1 + ‖k‖ := (norm_sub_le (f (z l₂ ω)) k).trans (by rw [hf_norm])
    exact mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
  have hprod_re_int : ∀ l₁ l₂ : Fin S,
      Integrable (fun ω ↦ (Y l₁ ω * star (Y l₂ ω)).re) P :=
    fun l₁ l₂ ↦ (hprod_int l₁ l₂).re
  have hdiag_int : ∀ l : Fin S,
      (∫ ω, Y l ω * star (Y l ω) ∂P).re = 1 - ‖k‖ ^ 2 := by
    intro l
    have hexp_eq : (fun ω ↦ Y l ω * star (Y l ω)) =
        fun ω ↦ (1 : ℂ) - star k * f (z l ω) - k * star (f (z l ω)) + k * star k := by
      ext ω
      dsimp [Y]
      have hff : f (z l ω) * star (f (z l ω)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf_norm]
        norm_num
      calc
        (f (z l ω) - k) * star (f (z l ω) - k)
            = f (z l ω) * star (f (z l ω)) - star k * f (z l ω) -
                k * star (f (z l ω)) + k * star k := by
              rw [star_sub]
              ring
        _ = 1 - star k * f (z l ω) - k * star (f (z l ω)) + k * star k := by rw [hff]
    rw [hexp_eq]
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) P := integrable_const 1
    have h2 : Integrable (fun ω ↦ star k * f (z l ω)) P := (hf_int l).const_mul (star k)
    have h3 : Integrable (fun ω ↦ k * star (f (z l ω))) P := by
      refine Integrable.of_bound
        ((continuous_const.mul (continuous_star.comp hf_cont)).aestronglyMeasurable.comp_measurable
          (hz_meas l)) ‖k‖ (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_star, hf_norm, mul_one]
    have h4 : Integrable (fun _ : Ω ↦ k * star k) P := integrable_const (k * star k)
    have h12 : Integrable (fun ω ↦ (1 : ℂ) - star k * f (z l ω)) P := h1.sub h2
    have h123 : Integrable (fun ω ↦ (1 : ℂ) - star k * f (z l ω) - k * star (f (z l ω))) P :=
      h12.sub h3
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, one_smul, integral_const_mul, integral_const_mul]
    have hint_conj : ∫ ω, star (f (z l ω)) ∂P = star k := by
      simp_rw [Complex.star_def]
      rw [integral_conj, hk l]
    rw [hint_conj, hk l]
    have hkk : k * star k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hcalc : (1 : ℂ) - star k * k - k * star k + k * star k = 1 - ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hkk]
      ring
    rw [hcalc, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  have hoff_int : ∀ l₁ l₂ : Fin S, l₁ ≠ l₂ →
      (∫ ω, Y l₁ ω * star (Y l₂ ω) ∂P).re = 0 := by
    intro l₁ l₂ hne
    have hind : IndepFun (Y l₁) (fun ω ↦ star (Y l₂ ω)) P :=
      (hz_indep hne).comp ((hf_cont.measurable).sub_const k)
        (continuous_star.measurable.comp ((hf_cont.measurable).sub_const k))
    have hY₂_star_int : Integrable (fun ω ↦ star (Y l₂ ω)) P :=
      Integrable.of_bound (continuous_star.measurable.comp (hY_meas l₂)).aestronglyMeasurable
        (1 + ‖k‖) (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [Y]
          rw [Complex.norm_conj]
          exact (norm_sub_le (f (z l₂ ω)) k).trans (by rw [hf_norm]))
    have hmul := hind.integral_mul_eq_mul_integral
      (hY_int l₁).aestronglyMeasurable hY₂_star_int.aestronglyMeasurable
    change (∫ ω, (Y l₁ * fun ω' ↦ star (Y l₂ ω')) ω ∂P).re = 0
    rw [hmul, hY_mean l₁, zero_mul, Complex.zero_re]
  have hSne_c : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have hSne_r : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  have hnorm_eq :
      (fun ω ↦ ‖rffKernelApprox (fun l ↦ z l ω) x y - k‖ ^ 2) =
        fun ω ↦ (1 / (S : ℝ) ^ 2) *
          ∑ l₁ : Fin S, ∑ l₂ : Fin S, (Y l₁ ω * star (Y l₂ ω)).re := by
    ext ω
    have hdiff : rffKernelApprox (fun l ↦ z l ω) x y - k =
        (1 / (S : ℂ)) * ∑ l : Fin S, Y l ω := by
      rw [rffKernelApprox_eq_sum_exp]
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_sub, ← mul_assoc, one_div_mul_cancel hSne_c, one_mul]
    have hsq : ‖∑ l : Fin S, Y l ω‖ ^ 2 =
        ((∑ l₁ : Fin S, Y l₁ ω) * star (∑ l₂ : Fin S, Y l₂ ω)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj]
      rfl
    rw [hdiff, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast, _root_.one_div_pow,
      hsq, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum]
  rw [hnorm_eq, integral_const_mul,
    (integral_fin_sum (fun l₁ ω ↦ ∑ l₂ : Fin S, (Y l₁ ω * star (Y l₂ ω)).re)
      (fun l₁ ↦ (integral_fin_sum (fun l₂ ω ↦ (Y l₁ ω * star (Y l₂ ω)).re)
        (fun l₂ ↦ hprod_re_int l₁ l₂)).1)).2]
  have hinner_sum : ∀ l₁ : Fin S,
      (∫ ω, ∑ l₂ : Fin S, (Y l₁ ω * star (Y l₂ ω)).re ∂P) = 1 - ‖k‖ ^ 2 := by
    intro l₁
    rw [(integral_fin_sum (fun l₂ ω ↦ (Y l₁ ω * star (Y l₂ ω)).re)
      (fun l₂ ↦ hprod_re_int l₁ l₂)).2]
    have hite : ∀ l₂ : Fin S,
        (∫ ω, (Y l₁ ω * star (Y l₂ ω)).re ∂P) =
          if l₁ = l₂ then 1 - ‖k‖ ^ 2 else 0 := by
      intro l₂
      have hre : (∫ ω, (Y l₁ ω * star (Y l₂ ω)).re ∂P) =
          (∫ ω, Y l₁ ω * star (Y l₂ ω) ∂P).re :=
        integral_re (hprod_int l₁ l₂)
      rw [hre]
      split_ifs with heq
      · subst heq
        exact hdiag_int l₁
      · exact hoff_int l₁ l₂ heq
    simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hSne_r]

/-- **$O(1/S)$ Mean-Squared Error Upper Bound (`paper.tex:153`)**:
For pairwise independent spectral draws `z_1, …, z_S` (`0 < S`) with
`𝔼[exp(i ⟨x - y, z_ℓ⟩)] = k`,
`𝔼[‖k_S(x, y) - k‖²] ≤ 1 / S`. -/
theorem rffKernelApprox_mse_le_one_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N S : ℕ} (hS : 0 < S) {z : Fin S → Ω → Fin N → ℝ}
    (hz_meas : ∀ l : Fin S, Measurable (z l))
    (hz_indep : Pairwise (fun l₁ l₂ ↦ IndepFun (z l₁) (z l₂) P))
    (x y : Fin N → ℝ) (k : ℂ)
    (hk : ∀ l : Fin S,
      ∫ ω, Complex.exp (Complex.I * ((dotProduct (x - y) (z l ω) : ℝ) : ℂ)) ∂P = k) :
    ∫ ω, ‖rffKernelApprox (fun l ↦ z l ω) x y - k‖ ^ 2 ∂P ≤ 1 / (S : ℝ) := by
  rw [rffKernelApprox_mse_eq hS hz_meas hz_indep x y k hk]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (sq_nonneg ‖k‖)) (Nat.cast_nonneg S)

/-- **Gaussian Kernel Spectral Measure and Unbiasedness (`paper.tex:153`)**:
When `z_1, …, z_S` (`0 < S`) are drawn from `(stdGaussian (EuclideanSpace ℝ (Fin N))).map
(Real.sqrt (2 * sigma) • ·)` (`0 ≤ sigma`), the RFF estimator is unbiased for the Gaussian RBF
kernel: `𝔼[k_S(x, y)] = exp(-sigma * ‖x - y‖₂²)`. -/
theorem rffKernelApprox_gaussian_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N S : ℕ} (hS : 0 < S) {sigma : ℝ} (hsigma : 0 ≤ sigma)
    {z : Fin S → Ω → EuclideanSpace ℝ (Fin N)}
    (hz_meas : ∀ l : Fin S, Measurable (z l))
    (hz_law : ∀ l : Fin S,
      Measure.map (z l) P =
        (stdGaussian (EuclideanSpace ℝ (Fin N))).map
          (fun w ↦ Real.sqrt (2 * sigma) • w))
    (x y : Fin N → ℝ) :
    ∫ ω, rffKernelApprox (fun l ↦ WithLp.ofLp (z l ω)) x y ∂P =
      Complex.exp (-(sigma * ‖WithLp.toLp 2 (x - y)‖ ^ 2 : ℝ)) := by
  have hofLp_cont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).continuous
  let μ : Measure (EuclideanSpace ℝ (Fin N)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin N))).map (fun w ↦ Real.sqrt (2 * sigma) • w)
  have hz'_meas : ∀ l : Fin S, Measurable (fun ω ↦ WithLp.ofLp (z l ω)) :=
    fun l ↦ hofLp_cont.measurable.comp (hz_meas l)
  have hz'_law : ∀ l : Fin S,
      Measure.map (fun ω ↦ WithLp.ofLp (z l ω)) P = μ.map WithLp.ofLp := by
    intro l
    change Measure.map (WithLp.ofLp ∘ z l) P = μ.map WithLp.ofLp
    rw [← Measure.map_map hofLp_cont.measurable (hz_meas l), hz_law l]
  rw [rffKernelApprox_unbiased hS hz'_meas hz'_law x y]
  have hint_cont : Continuous (fun w : Fin N → ℝ ↦
      Complex.exp (Complex.I * ((dotProduct (x - y) w : ℝ) : ℂ))) := by
    fun_prop
  rw [integral_map hofLp_cont.aemeasurable hint_cont.aestronglyMeasurable]
  have hchar :
      (∫ u : EuclideanSpace ℝ (Fin N),
        Complex.exp (Complex.I * ((dotProduct (x - y) (WithLp.ofLp u) : ℝ) : ℂ)) ∂μ) =
      charFun μ (WithLp.toLp 2 (x - y)) := by
    rw [MeasureTheory.charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hinner :
        inner ℝ u (WithLp.toLp 2 (x - y)) = dotProduct (x - y) (WithLp.ofLp u) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hinner, mul_comm Complex.I]
  rw [hchar]
  dsimp [μ]
  rw [MeasureTheory.charFun_map_smul, TauCeti.charFun_stdGaussian_sqrt_smul hsigma]

end RandomFourierFeatures

/-! ### 2. Nyström Approximation, Partial Cholesky Schur Updates, and oASIS -/

section PartialCholeskyAndOasis

/-- When `M.submatrix J J` is invertible (`IsUnit (M.submatrix J J)`), `M.nystromApprox J`
simplifies to `M.submatrix id J * (M.submatrix J J)⁻¹ * (M.submatrix id J)ᴴ` (`paper.tex:159`). -/
theorem nystromApprox_eq_inv_of_isUnit {m q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix m m ℂ) (J : q → m) (hJ : IsUnit (M.submatrix J J)) :
    M.nystromApprox J =
      M.submatrix id J * (M.submatrix J J)⁻¹ * (M.submatrix id J)ᴴ := by
  rw [Matrix.nystromApprox_def, hJ.pinv_eq_inv]

/-- Single-step partial Cholesky column vector `ℓ_p(i) = G_k[i, p] / √(Re(G_k[p, p]))` for
pivot `p : Fin M`. -/
@[expose]
noncomputable def partialCholeskyCol {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (p : Fin M) : Fin M → ℂ :=
  Matrix.partialCholeskyCol G_k p

/-- Definitional expansion of `partialCholeskyCol`. -/
theorem partialCholeskyCol_def {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (p : Fin M) :
    partialCholeskyCol G_k p = fun i ↦ G_k i p / ((Real.sqrt (G_k p p).re : ℝ) : ℂ) :=
  Matrix.partialCholeskyCol_def G_k p

/-- Entrywise evaluation of `partialCholeskyCol`. -/
@[simp, grind =]
theorem partialCholeskyCol_apply {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (p i : Fin M) :
    partialCholeskyCol G_k p i = G_k i p / ((Real.sqrt (G_k p p).re : ℝ) : ℂ) :=
  Matrix.partialCholeskyCol_apply G_k p i

/-- Rank-1 partial Cholesky residual update `G_{k+1} = G_k - ℓ_p * ℓ_pᴴ`. -/
@[expose]
noncomputable def partialCholeskyStep {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (p : Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.partialCholeskyStep G_k p

/-- Definitional expansion of `partialCholeskyStep`. -/
theorem partialCholeskyStep_def {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (p : Fin M) :
    partialCholeskyStep G_k p =
      G_k - Matrix.vecMulVec (partialCholeskyCol G_k p) (star (partialCholeskyCol G_k p)) :=
  Matrix.partialCholeskyStep_def G_k p

/-- Entrywise evaluation of `partialCholeskyStep`: when `0 < (G_k p p).re`,
`(partialCholeskyStep G_k p) i j = G_k i j - G_k i p * star (G_k j p) / ((G_k p p).re : ℂ)`. -/
theorem partialCholeskyStep_apply {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} {p : Fin M} (hp : 0 < (G_k p p).re) (i j : Fin M) :
    partialCholeskyStep G_k p i j =
      G_k i j - G_k i p * star (G_k j p) / ((G_k p p).re : ℂ) :=
  Matrix.partialCholeskyStep_apply hp i j

/-- After pivoting on index `p` (`0 < (G_k p p).re`), the `p`-th column of the Hermitian residual
`partialCholeskyStep G_k p` vanishes identically. -/
theorem partialCholeskyStep_col_eq_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hH : G_k.IsHermitian)
    {p : Fin M} (hp : 0 < (G_k p p).re) (i : Fin M) :
    partialCholeskyStep G_k p i p = 0 :=
  Matrix.partialCholeskyStep_col_eq_zero hH hp i

/-- After pivoting on index `p` (`0 < (G_k p p).re`), the `p`-th row of the Hermitian residual
`partialCholeskyStep G_k p` vanishes identically. -/
theorem partialCholeskyStep_row_eq_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hH : G_k.IsHermitian)
    {p : Fin M} (hp : 0 < (G_k p p).re) (j : Fin M) :
    partialCholeskyStep G_k p p j = 0 :=
  Matrix.partialCholeskyStep_row_eq_zero hH hp j

/-- **Positive semidefiniteness of the rank-1 partial Cholesky / Schur complement residual**:
if `G_k.PosSemidef` and `0 < (G_k p p).re`, then `(partialCholeskyStep G_k p).PosSemidef`. -/
theorem partialCholeskyStep_posSemidef {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef)
    {p : Fin M} (hp : 0 < (G_k p p).re) :
    (partialCholeskyStep G_k p).PosSemidef :=
  Matrix.partialCholeskyStep_posSemidef hGk hp

/-- **Real trace decrease under a rank-1 partial Cholesky step**:
`Re(tr(G_{k+1})) = Re(tr(G_k)) - (∑_i ‖G_k[i, p]‖²) / Re(G_k[p, p])`. -/
theorem partialCholeskyStep_trace_re {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} {p : Fin M} (hp : 0 < (G_k p p).re) :
    (Matrix.trace (partialCholeskyStep G_k p)).re =
      (Matrix.trace G_k).re - (∑ i : Fin M, Complex.normSq (G_k i p)) / (G_k p p).re := by
  have hstep : partialCholeskyStep G_k p = Matrix.partialCholeskyStep G_k p := rfl
  rw [hstep]
  simpa using Matrix.partialCholeskyStep_trace_re (𝕜 := ℂ) hp

/-- **oASIS incremental diagonal update equivalence (`paper.tex:168–173`)**:
For `d[j] = Re(G[j, j])`, `C_k = G[:, I_k]`, and `R_k = C_k * (G[I_k, I_k]⁻¹)ᴴ`, the oASIS
update `d[j] - ∑_ℓ Re(C_k[j, ℓ] * star (R_k[j, ℓ]))` equals the diagonal entry
`Re((G - C_k * G[I_k, I_k]⁻¹ * C_kᴴ)[j, j])`. -/
theorem oasis_diag_update_eq {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (I : Fin k → Fin M) (j : Fin M) :
    let Ck : Matrix (Fin M) (Fin k) ℂ := G.submatrix id I
    let Rk : Matrix (Fin M) (Fin k) ℂ := Ck * ((G.submatrix I I)⁻¹)ᴴ
    (G j j).re - ∑ l : Fin k, (Ck j l * star (Rk j l)).re =
      ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) j j).re :=
  Matrix.schur_diag_update_eq G I j

/-- **oASIS greedy diagonal pivoting equivalence (`paper.tex:163, 168–173`)**:
An index `p : Fin M` maximizes the Schur complement diagonal
`Re((G - C_k * G[I_k, I_k]⁻¹ * C_kᴴ)[j, j])` over `j : Fin M` if and only if `p` maximizes
the oASIS incremental update `Re(G[j, j]) - ∑_ℓ Re(C_k[j, ℓ] * star (R_k[j, ℓ]))`. -/
theorem oasis_greedy_pivot_iff {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (I : Fin k → Fin M) (p : Fin M) :
    let Ck : Matrix (Fin M) (Fin k) ℂ := G.submatrix id I
    let Rk : Matrix (Fin M) (Fin k) ℂ := Ck * ((G.submatrix I I)⁻¹)ᴴ
    (∀ j : Fin M,
      ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) j j).re ≤
        ((G - Ck * (G.submatrix I I)⁻¹ * Ckᴴ) p p).re) ↔
      (∀ j : Fin M,
        (G j j).re - ∑ l : Fin k, (Ck j l * star (Rk j l)).re ≤
          (G p p).re - ∑ l : Fin k, (Ck p l * star (Rk p l)).re) :=
  Matrix.greedy_schur_pivot_iff G I p

/-- **Breakdown avoidance of greedy diagonal pivoting (`paper.tex:174`)**:
Whenever the residual matrix `G_k` is positive semidefinite and nonzero, any greedy diagonal pivot
`p` maximizing `(G_k j j).re` satisfies `0 < (G_k p p).re`, preventing square-root / division
breakdown. -/
theorem oasis_greedy_pivot_pos_of_ne_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef) (hne : G_k ≠ 0)
    {p : Fin M} (hp : ∀ j : Fin M, (G_k j j).re ≤ (G_k p p).re) :
    0 < (G_k p p).re :=
  Matrix.pos_diag_of_greedy_pivot_of_posSemidef_ne_zero hGk hne hp

/-- Existence of a strictly positive greedy diagonal pivot for any nonzero positive semidefinite
matrix `G_k` (`paper.tex:163, 174`). -/
theorem exists_oasis_greedy_pivot_of_ne_zero {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef) (hne : G_k ≠ 0) :
    ∃ p : Fin M, (∀ j : Fin M, (G_k j j).re ≤ (G_k p p).re) ∧ 0 < (G_k p p).re :=
  Matrix.exists_pos_diag_pivot_of_posSemidef_ne_zero hGk hne

/-- The first `m` pivots of a `k`-step pivot sequence `I : Fin k → Fin M`. -/
@[expose]
def prefixPivots {M k m : ℕ} (I : Fin k → Fin M) (hm : m ≤ k) : Fin m → Fin M :=
  Matrix.prefixPivots I hm

/-- Recursive multi-step pivoted partial Cholesky state `(G_k, L_k)` after `k` pivot steps
`I : Fin k → Fin M`, starting from `(G, 0)` at `k = 0`. -/
@[expose]
noncomputable def partialCholeskyState {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) :
    ∀ {k : ℕ}, (Fin k → Fin M) → Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M) (Fin k) ℂ :=
  Matrix.partialCholeskyState G

/-- The residual Schur complement matrix `G_k` after `k` pivoted partial Cholesky steps. -/
@[expose]
noncomputable def partialCholeskyResidual {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (I : Fin k → Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.partialCholeskyResidual G I

/-- The `M × k` partial Cholesky factor `L_k` after `k` pivoted partial Cholesky steps. -/
@[expose]
noncomputable def partialCholeskyFactor {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (I : Fin k → Fin M) : Matrix (Fin M) (Fin k) ℂ :=
  Matrix.partialCholeskyFactor G I

/-- **Exact additive decomposition `G_k + L_k * L_kᴴ = G`** for every step `k` of pivoted
partial Cholesky factorization (`paper.tex:167`). -/
theorem partialCholeskyResidual_add_factor_mul_conjTranspose {M k : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (I : Fin k → Fin M) :
    partialCholeskyResidual G I +
      partialCholeskyFactor G I * (partialCholeskyFactor G I)ᴴ = G :=
  Matrix.partialCholeskyResidual_add_factor_mul_conjTranspose G I

/-- When `G` is positive semidefinite and every selected pivot diagonal is strictly positive,
the `k`-step partial Cholesky residual `G_k` remains positive semidefinite and vanishes on every
pivoted row and column (`paper.tex:167`). -/
theorem partialCholeskyState_posSemidef_and_pivot_zero {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t)).re) :
    (partialCholeskyResidual G I).PosSemidef ∧
      ∀ t : Fin k, ∀ i : Fin M,
        partialCholeskyResidual G I i (I t) = 0 ∧
          partialCholeskyResidual G I (I t) i = 0 :=
  Matrix.partialCholeskyState_posSemidef_and_pivot_zero hG I hpiv

/-- **Equivalence between pivoted partial Cholesky and the Nyström approximation
(`paper.tex:167`)**: Under positive pivot diagonals along `I : Fin k → Fin M` for a positive
semidefinite matrix `G`, the principal submatrix `G[I, I]` is invertible and
`L_k * L_kᴴ = G.nystromApprox I`. -/
theorem partialCholesky_mul_conjTranspose_eq_nystromApprox {M k : ℕ}
    {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.PosSemidef) (I : Fin k → Fin M)
    (hpiv : ∀ t : Fin k,
      0 < ((partialCholeskyResidual G (prefixPivots I (Nat.le_of_lt t.isLt)))
        (I t) (I t)).re) :
    IsUnit (G.submatrix I I) ∧
      partialCholeskyFactor G I * (partialCholeskyFactor G I)ᴴ = G.nystromApprox I :=
  Matrix.partialCholesky_mul_conjTranspose_eq_nystromApprox hG I hpiv

end PartialCholeskyAndOasis

/-! ### 3. RPCholesky Sampling Distribution and Expected Trace Contraction (Section 3.3) -/

section RpCholesky

/-- The RPCholesky pivot sampling probability `ℙ(i_{k+1} = j) = Re(G_k[j, j]) / Re(tr(G_k))`
(`paper.tex:182`). -/
@[expose]
noncomputable def rpCholeskyProb {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (j : Fin M) : ℝ :=
  Matrix.diagWeightedPivotProb G_k j

/-- Definitional expansion of `rpCholeskyProb`. -/
theorem rpCholeskyProb_def {M : ℕ}
    (G_k : Matrix (Fin M) (Fin M) ℂ) (j : Fin M) :
    rpCholeskyProb G_k j = (G_k j j).re / (Matrix.trace G_k).re :=
  Matrix.diagWeightedPivotProb_def G_k j

/-- When `G_k` is positive semidefinite, every RPCholesky sampling weight is nonnegative. -/
theorem rpCholeskyProb_nonneg {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef) (j : Fin M) :
    0 ≤ rpCholeskyProb G_k j :=
  Matrix.diagWeightedPivotProb_nonneg hGk j

/-- Whenever `Re(tr(G_k)) ≠ 0`, the RPCholesky pivot weights sum to `1`. -/
theorem sum_rpCholeskyProb_eq_one {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (htr : (Matrix.trace G_k).re ≠ 0) :
    ∑ j : Fin M, rpCholeskyProb G_k j = 1 :=
  Matrix.sum_diagWeightedPivotProb_eq_one htr

/-- Canonical probability mass function `PMF (Fin M)` for RPCholesky pivot sampling
(`paper.tex:182`) when `G_k.PosSemidef` and `0 < (Matrix.trace G_k).re`. -/
@[expose]
noncomputable def rpCholeskyPMF {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef)
    (htr : 0 < (Matrix.trace G_k).re) : PMF (Fin M) :=
  Matrix.diagWeightedPivotPMF hGk htr

/-- Evaluation of `rpCholeskyPMF` at index `j : Fin M`. -/
@[simp]
theorem rpCholeskyPMF_apply {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef)
    (htr : 0 < (Matrix.trace G_k).re) (j : Fin M) :
    rpCholeskyPMF hGk htr j = ENNReal.ofReal (rpCholeskyProb G_k j) :=
  Matrix.diagWeightedPivotPMF_apply hGk htr j

/-- **One-step expected trace identity for RPCholesky**:
When `G_k` is positive semidefinite with `0 < Re(tr(G_k))`, the expected trace of the residual
`G_{k+1} = partialCholeskyStep G_k p` under `p ~ rpCholeskyProb G_k` equals
`Re(tr(G_k)) - ‖G_k‖_F² / Re(tr(G_k))`. -/
theorem rpCholesky_expected_trace_residual {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef) (htr : 0 < (Matrix.trace G_k).re) :
    ∑ p : Fin M, rpCholeskyProb G_k p * (Matrix.trace (partialCholeskyStep G_k p)).re =
      (Matrix.trace G_k).re -
        (∑ i : Fin M, ∑ j : Fin M, Complex.normSq (G_k i j)) / (Matrix.trace G_k).re :=
  Matrix.diagWeightedPivot_expected_trace_residual hGk htr

/-- **One-step expected trace contraction inequality for RPCholesky**:
When `G_k` is positive semidefinite with `0 < Re(tr(G_k))`,
`∑ p, rpCholeskyProb G_k p * Re(tr(G_{k+1}^{(p)})) ≤ (1 - 1 / M) * Re(tr(G_k))`. -/
theorem rpCholesky_expected_trace_le {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef) (htr : 0 < (Matrix.trace G_k).re) :
    ∑ p : Fin M, rpCholeskyProb G_k p * (Matrix.trace (partialCholeskyStep G_k p)).re ≤
      (1 - 1 / (M : ℝ)) * (Matrix.trace G_k).re :=
  Matrix.diagWeightedPivot_expected_trace_le hGk htr

/-- **One-step `PMF` expected trace contraction inequality for RPCholesky**:
`∫ p, Re(tr(partialCholeskyStep G_k p)) ∂(rpCholeskyPMF hGk htr).toMeasure ≤
(1 - 1 / M) * Re(tr(G_k))`. -/
theorem rpCholeskyPMF_expected_trace_le {M : ℕ}
    {G_k : Matrix (Fin M) (Fin M) ℂ} (hGk : G_k.PosSemidef) (htr : 0 < (Matrix.trace G_k).re) :
    ∫ p, (Matrix.trace (partialCholeskyStep G_k p)).re ∂(rpCholeskyPMF hGk htr).toMeasure ≤
      (1 - 1 / (M : ℝ)) * (Matrix.trace G_k).re := by
  have hint : Integrable (fun p : Fin M ↦ (Matrix.trace (partialCholeskyStep G_k p)).re)
      (rpCholeskyPMF hGk htr).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ q : Fin M, ‖(Matrix.trace (partialCholeskyStep G_k q)).re‖)
      (Filter.Eventually.of_forall fun p ↦
        Finset.single_le_sum
          (f := fun q : Fin M ↦ ‖(Matrix.trace (partialCholeskyStep G_k q)).re‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p))
  rw [integral_fintype (hf := hint)]
  have hsum :
      (∑ p : Fin M, ((rpCholeskyPMF hGk htr).toMeasure).real {p} •
          (Matrix.trace (partialCholeskyStep G_k p)).re) =
        ∑ p : Fin M, rpCholeskyProb G_k p * (Matrix.trace (partialCholeskyStep G_k p)).re := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton p),
      smul_eq_mul]
    exact congrArg (· * _) (Matrix.diagWeightedPivotPMF_toReal hGk htr p)
  rw [hsum]
  exact rpCholesky_expected_trace_le hGk htr

/-- Joint path probability `ℙ(i_1, …, i_S)` of an `S`-step RPCholesky pivot sequence
`I : Fin S → Fin M` starting from `G`. -/
@[expose]
noncomputable def rpCholeskySeqProb {M : ℕ} (hM : 0 < M)
    (G : Matrix (Fin M) (Fin M) ℂ) : ∀ {S : ℕ}, (Fin S → Fin M) → ℝ :=
  Matrix.diagWeightedPivotSeqProb hM G

/-- Canonical joint probability mass function `PMF (Fin S → Fin M)` for `S` steps of
RPCholesky on `G`. -/
@[expose]
noncomputable def rpCholeskySeqPMF {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.PosSemidef) (S : ℕ) : PMF (Fin S → Fin M) :=
  Matrix.diagWeightedPivotSeqPMF hM hG S

/-- **Multi-step expected trace contraction inequality for RPCholesky (`paper.tex:182–185`)**:
For any positive semidefinite matrix `G : Matrix (Fin M) (Fin M) ℂ` (`0 < M`) and any number of
RPCholesky steps `S : ℕ`,
`𝔼[Re(tr(G_S))] ≤ (1 - 1 / M)^S * Re(tr(G))`. -/
theorem rpCholesky_multistep_expected_trace_le {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.PosSemidef) (S : ℕ) :
    ∑ I : Fin S → Fin M,
        rpCholeskySeqProb hM G I * (Matrix.trace (partialCholeskyResidual G I)).re ≤
      (1 - 1 / (M : ℝ)) ^ S * (Matrix.trace G).re :=
  Matrix.diagWeightedPivot_multistep_expected_trace_le hM hG S

/-- **Multi-step `PMF` expected trace contraction inequality for RPCholesky**:
`∫ I, Re(tr(partialCholeskyResidual G I)) ∂(rpCholeskySeqPMF hM hG S).toMeasure ≤
(1 - 1 / M)^S * Re(tr(G))`. -/
theorem rpCholeskySeqPMF_expected_trace_le {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.PosSemidef) (S : ℕ) :
    ∫ I, (Matrix.trace (partialCholeskyResidual G I)).re
        ∂(rpCholeskySeqPMF hM hG S).toMeasure ≤
      (1 - 1 / (M : ℝ)) ^ S * (Matrix.trace G).re := by
  have hint : Integrable (fun I : Fin S → Fin M ↦ (Matrix.trace (partialCholeskyResidual G I)).re)
      (rpCholeskySeqPMF hM hG S).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ J : Fin S → Fin M, ‖(Matrix.trace (partialCholeskyResidual G J)).re‖)
      (Filter.Eventually.of_forall fun I ↦
        Finset.single_le_sum
          (f := fun J : Fin S → Fin M ↦ ‖(Matrix.trace (partialCholeskyResidual G J)).re‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ I))
  rw [integral_fintype (hf := hint)]
  have hsum :
      (∑ I : Fin S → Fin M, ((rpCholeskySeqPMF hM hG S).toMeasure).real {I} •
          (Matrix.trace (partialCholeskyResidual G I)).re) =
        ∑ I : Fin S → Fin M,
          rpCholeskySeqProb hM G I * (Matrix.trace (partialCholeskyResidual G I)).re := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton I),
      smul_eq_mul]
    exact congrArg (· * _) (Matrix.diagWeightedPivotSeqPMF_toReal hM hG S I)
  rw [hsum]
  exact rpCholesky_multistep_expected_trace_le hM hG S

end RpCholesky

end Papers.arxiv_2601_22867
