module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2609_23098.GoldenThompson
public import Papers.arxiv_2609_23098.MatrixFeynmanKac
public import Papers.arxiv_2609_23098.MatrixResolvent

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Matrix Markov Chain Hoeffding Inequality

Formalization of the matrix Markov Hoeffding theorem (`\label{thm:matrix-hoeffding}`), the
Golden–Thompson reduction (`\label{eq:matrix-gt}`), the noncommutative moment generating function
bound (`\label{eq:matrix-mgf-final}`), Remark (`\label{rem:centering}`), and the complex Hermitian
corollary (`\label{cor:complex-hermitian}`) from Section 3 of Oleksii Kachaiev, *"A short operator
proof of Hoeffding inequalities for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `matrix_markov_mgf_bound`: noncommutative MGF bound (`\label{eq:matrix-mgf-final}`).
* `matrix_markov_gt_tail_bound`: Golden–Thompson and Markov tail bound (`\label{eq:matrix-gt}`).
* `matrix_markov_hoeffding` and `matrix_markov_hoeffding_pi_sq`: matrix Markov Hoeffding
  inequality (`\label{thm:matrix-hoeffding}`) for mean-zero Hermitian observables.
* `matrix_markov_hoeffding_lower` and `matrix_markov_hoeffding_opNorm`: lower-tail and spectral
  operator-norm consequences of `matrix_markov_hoeffding`.
* `matrix_markov_hoeffding_noncentered`: Remark (`\label{rem:centering}`) for uncentered
  Hermitian observables `F_t - π(F_t)`, with width doubling and factor-`4` exponent loss.
* `matrix_markov_hoeffding_real_symmetric` and `matrix_markov_hoeffding_complex_hermitian`:
  complex Hermitian corollary (`\label{cor:complex-hermitian}`), matching real-symmetric and
  complex-Hermitian dimensional prefactors `d ^ (2 - π / 4)` and exponents.

## Source correspondence

* Section 3, matrix Markov Hoeffding (`\label{thm:matrix-hoeffding}`), Remark `rem:centering`, and
  complex Hermitian corollary (`\label{cor:complex-hermitian}`,
  `main.tex`, lines 650–724 and 887–894):
  `matrix_markov_mgf_bound`, `matrix_markov_gt_tail_bound`, `matrix_markov_hoeffding`,
  `matrix_markov_hoeffding_pi_sq`, `matrix_markov_hoeffding_lower`,
  `matrix_markov_hoeffding_opNorm`, `matrix_markov_hoeffding_noncentered`,
  `matrix_markov_hoeffding_real_symmetric`, `matrix_markov_hoeffding_complex_hermitian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct Matrix MatrixOrder ComplexOrder

section MatrixHoeffding

variable {𝒳 : Type*} [MeasurableSpace 𝒳]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Finite sums of Hermitian matrices are Hermitian. -/
theorem isHermitian_sum {α R ι : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (s : Finset α) (M : α → Matrix ι ι R) (hM : ∀ a ∈ s, (M a).IsHermitian) :
    (∑ a ∈ s, M a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hM a ha).eq

private lemma maxEigenvalue_congr {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [Nonempty d] {A B : Matrix d d 𝕜} (hAB : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst hAB
  rfl

/-! ### Noncommutative MGF bound (`\label{eq:matrix-mgf-final}`) -/

/-- Noncommutative MGF bound (`\label{eq:matrix-mgf-final}`): for a stationary Markov chain
`(X_t)` with invariant probability measure `π` and spectral bound `‖P - Π‖ ≤ lam < 1`, and
mean-zero Hermitian matrix observables `F_t(x) ∈ [a_t I_d, b_t I_d]` with `a_t < b_t`,
`ℳ_φ(θ) ≤ d * exp(((1 + lam) / (1 - lam)) * (θ^2 / 8) * ∑_{t=1}^n (b_t - a_t)^2)` uniformly in
`φ ∈ [-π / 2, π / 2]`. -/
theorem matrix_markov_mgf_bound {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (n : ℕ) :
    noncommMGF μ d X F φ θ n ≤ (Fintype.card d : ℝ) * Real.exp ((1 + lam) / (1 - lam) *
      (θ ^ 2 / 8) * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2) := by
  classical
  by_cases hd : Nonempty d
  · have hlam_lift : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam := by
      rwa [norm_liftedMarkovOp_sub_liftedConstProj_eq]
    let F' : ℕ → 𝒳 → Matrix d d ℂ := fun t x ↦ if t = 0 then 0 else F t x
    let a' : ℕ → ℝ := fun t ↦ if t = 0 then 0 else a t
    let b' : ℕ → ℝ := fun t ↦ if t = 0 then 1 else b t
    have hab' : ∀ t, a' t < b' t := fun t ↦ by
      cases t with
      | zero => simp [a', b']
      | succ k => simpa [a', b'] using hab k
    have hF'_meas : ∀ t i j, Measurable (fun x ↦ F' t x i j) := fun t i j ↦ by
      cases t with
      | zero => simp [F']
      | succ k => simpa [F'] using hF_meas (k + 1) i j
    have hF'_herm : ∀ t x, (F' t x).IsHermitian := fun t x ↦ by
      cases t with
      | zero => simp [F']
      | succ k => simpa [F'] using hF_herm k x
    have hF'_mean : ∀ t i j, ∫ x, F' t x i j ∂π = 0 := fun t i j ↦ by
      cases t with
      | zero => simp [F']
      | succ k => simpa [F'] using hF_mean k i j
    have ha' : ∀ t x, ((a' t : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F' t x := fun t x ↦ by
      cases t with
      | zero => simp [F', a']
      | succ k => simpa [F', a'] using ha k x
    have hb' : ∀ t x, F' t x ≤ ((b' t : ℝ) : ℂ) • (1 : Matrix d d ℂ) := fun t x ↦ by
      cases t with
      | zero => simp [F', b']
      | succ k => simpa [F', b'] using hb k x
    open scoped Matrix.Norms.Elementwise in
    have hF'_bound : ∀ t, ∃ C : ℝ, ∀ x, ‖F' t x‖ ≤ C := fun t ↦
      ⟨max |a' t| |b' t|, fun x ↦
        norm_le_max_abs_of_loewner (hF'_herm t x) (ha' t x) (hb' t x)⟩
    have hmgf_eq : noncommMGF μ d X F φ θ n = noncommMGF μ d X F' φ θ n := by
      simp only [noncommMGF_def]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp [F']
    rw [hmgf_eq]
    have hprod := matrix_operator_product_bound hMC d hπ hlam0 hlam_lift hp0 F' hF'_meas hF'_herm
      hF'_bound φ θ n
    have hstep : ∏ t ∈ Finset.range n,
        ‖stepExpMulOp d π F' (t + 1) φ (θ / 2) (hF_meas := hF'_meas) (hF_bound := hF'_bound) *
          liftedLeonPerronOp d π lam *
          stepExpMulOp d π F' (t + 1) φ (θ / 2) (hF_meas := hF'_meas) (hF_bound := hF'_bound)‖ ≤
        Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 / 8) *
          ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2) := by
      have hterm : ∀ t ∈ Finset.range n,
          ‖stepExpMulOp d π F' (t + 1) φ (θ / 2) (hF_meas := hF'_meas) (hF_bound := hF'_bound) *
            liftedLeonPerronOp d π lam *
            stepExpMulOp d π F' (t + 1) φ (θ / 2) (hF_meas := hF'_meas) (hF_bound := hF'_bound)‖ ≤
            Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 * (b (t + 1) - a (t + 1)) ^ 2 / 8)) := by
        intro t _
        have h1 := matrix_one_step_bound_seq π hab' hF'_meas hF'_herm hF'_mean ha' hb' hF'_bound
          hlam0 hlam1 θ hφ (t + 1)
        simpa [a', b'] using h1
      calc ∏ t ∈ Finset.range n,
            ‖stepExpMulOp d π F' (t + 1) φ (θ / 2) (hF_meas := hF'_meas)
                (hF_bound := hF'_bound) *
              liftedLeonPerronOp d π lam *
              stepExpMulOp d π F' (t + 1) φ (θ / 2) (hF_meas := hF'_meas)
                (hF_bound := hF'_bound)‖
        _ ≤ ∏ t ∈ Finset.range n,
              Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 * (b (t + 1) - a (t + 1)) ^ 2 / 8)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
        _ = Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 / 8) *
              ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2) := by
            rw [← Real.exp_sum]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            ring
    exact hprod.trans (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hzero : ∀ A : HSMatrix d, A = 0 := fun A ↦ by
      apply HSMatrix.ext; ext i; exact False.elim (IsEmpty.false i)
    simp [noncommMGF_def, hzero]

/-! ### Spectral trace, `HSMatrix`, and Fubini bridges -/

section InternalBridges

private lemma hsMatrix_exp_toMatrix {d : Type*} [Fintype d] [DecidableEq d]
    (c : ℂ) (M : Matrix d d ℂ) :
    (NormedSpace.exp (c • (⟨M⟩ : HSMatrix d))).toMatrix = NormedSpace.exp (c • M) := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix d d ℂ →L[ℂ] HSMatrix d :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ (⟨A⟩ : HSMatrix d)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt (Fintype.card d)) fun A ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq : ‖(⟨A⟩ : HSMatrix d)‖ ^ 2 ≤ (Fintype.card d : ℝ) * ‖A‖ ^ 2 := by
          rw [HSMatrix.norm_sq_eq_sum, ← frobeniusNormSq_def A]
          exact frobeniusNormSq_le_card_mul_sq_norm A
        have hrhs : (Real.sqrt (Fintype.card d) * ‖A‖) ^ 2 =
            (Fintype.card d : ℝ) * ‖A‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
          (hsq.trans_eq hrhs.symm)
  have hpow : ∀ k : ℕ, L ((c • M) ^ k) = (L (c • M)) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      apply HSMatrix.ext
      simp [L]
  open scoped Matrix.Norms.L2Operator in
  have : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hexp : NormedSpace.exp (c • (⟨M⟩ : HSMatrix d)) = L (NormedSpace.exp (c • M)) := by
    change NormedSpace.exp (L (c • M)) = L (NormedSpace.exp (c • M))
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ,
      ContinuousLinearMap.map_tsum L (NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • M))]
    exact tsum_congr fun k ↦ by simp only [map_smul, hpow]
  rw [hexp]
  rfl

private lemma hsMatrix_list_prod_toMatrix {d : Type*} [Fintype d] [DecidableEq d]
    (L : List (Matrix d d ℂ)) :
    (L.map (fun A ↦ (⟨A⟩ : HSMatrix d))).prod.toMatrix = L.prod := by
  induction L with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, List.prod_cons, HSMatrix.toMatrix_mul, ih]

private lemma frobeniusNormSq_list_exp_eq_hs_norm_sq {d : Type*} [Fintype d] [DecidableEq d]
    {n : ℕ} (c : Fin n → ℂ) (F : Fin n → Matrix d d ℂ) :
    frobeniusNormSq ((List.ofFn fun t : Fin n ↦ NormedSpace.exp (c t • F t)).prod) =
      ‖(List.ofFn fun t : Fin n ↦
        NormedSpace.exp (c t • (⟨F t⟩ : HSMatrix d))).prod‖ ^ 2 := by
  rw [HSMatrix.norm_sq_eq_sum, frobeniusNormSq_def]
  have hprod : (List.ofFn fun t : Fin n ↦
      NormedSpace.exp (c t • (⟨F t⟩ : HSMatrix d))).prod.toMatrix =
      (List.ofFn fun t : Fin n ↦ NormedSpace.exp (c t • F t)).prod := by
    have hmap : (List.ofFn fun t : Fin n ↦ NormedSpace.exp (c t • (⟨F t⟩ : HSMatrix d))) =
        (List.ofFn fun t : Fin n ↦ NormedSpace.exp (c t • F t)).map
          (fun A ↦ (⟨A⟩ : HSMatrix d)) := by
      rw [List.map_ofFn]
      congr 1
      funext t
      apply HSMatrix.ext
      exact hsMatrix_exp_toMatrix (c t) (F t)
    rw [hmap, hsMatrix_list_prod_toMatrix]
  rw [hprod]

private lemma exp_smul_maxEigenvalue_le_re_trace_exp {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {A : Matrix d d ℂ} (hA : A.IsHermitian) (s : ℝ) :
    Real.exp (s * hA.maxEigenvalue) ≤
      ((NormedSpace.exp ((s : ℂ) • A)).trace).re := by
  have hsmul_herm : ((s : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def,
      Complex.conj_ofReal]
  have hspec : (s : ℂ) • A =
      (hA.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun i ↦ ((s * hA.eigenvalues i : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.star_eq_conjTranspose]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hmem : s * hA.maxEigenvalue ∈ Set.range hsmul_herm.eigenvalues := by
    obtain ⟨i₀, hi₀⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hchar : ((s : ℂ) • A).charpoly =
        ∏ i : d, (Polynomial.X - Polynomial.C ((s * hA.eigenvalues i : ℝ) : ℂ)) := by
      conv_lhs => rw [hspec]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul,
        Matrix.charpoly_diagonal]
    have hroots : (((s : ℂ) • A).charpoly).roots =
        Multiset.map (Complex.ofReal ∘ fun i : d ↦ s * hA.eigenvalues i) Finset.univ.val := by
      rw [hchar, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rfl
    have hmult : Multiset.map (Complex.ofReal ∘ hsmul_herm.eigenvalues) Finset.univ.val =
        Multiset.map (Complex.ofReal ∘ fun i : d ↦ s * hA.eigenvalues i) Finset.univ.val := by
      have hr := hsmul_herm.roots_charpoly_eq_eigenvalues
      simp only [RCLike.ofReal_eq_complex_ofReal] at hr
      rw [← hr, hroots]
    have hmemC : ((s * hA.maxEigenvalue : ℝ) : ℂ) ∈
        Multiset.map (Complex.ofReal ∘ hsmul_herm.eigenvalues) Finset.univ.val := by
      rw [hmult, Multiset.mem_map]
      exact ⟨i₀, Finset.mem_univ i₀, by simp [hi₀]⟩
    rw [Multiset.mem_map] at hmemC
    obtain ⟨j, _, hj⟩ := hmemC
    exact ⟨j, Complex.ofReal_injective hj⟩
  obtain ⟨j, hj⟩ := hmem
  simpa only [RCLike.re_to_complex, hj] using hsmul_herm.exp_eigenvalues_le_re_trace_exp j

private lemma measurable_list_prod_hsMatrix {α d : Type*} [MeasurableSpace α]
    [Fintype d] [DecidableEq d] {n : ℕ} (f : Fin n → α → HSMatrix d)
    (hf : ∀ t, Measurable (f t)) :
    Measurable (fun x ↦ (List.ofFn fun t : Fin n ↦ f t x).prod) := by
  induction n with
  | zero => simp [measurable_const]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih (fun t x ↦ f t.succ x) (fun t ↦ hf t.succ))

private lemma measurable_prod_gtPhase_hs_norm_sq {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω}
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d]
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (s : ℝ) (n : ℕ) :
    Measurable (Function.uncurry fun ω (φ : ℝ) ↦
      ‖(List.ofFn fun t : Fin n ↦
        NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
          (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2) := by
  have hX_meas : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  let g : Fin n → Ω × ℝ → HSMatrix d := fun t p ↦
    NormedSpace.exp (((s : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) / (2 : ℂ)) •
      (⟨F (t + 1) (X (t + 1) p.1)⟩ : HSMatrix d))
  have hg_meas : ∀ t, Measurable (g t) := fun t ↦ by
    have hcoeff : Measurable (fun p : Ω × ℝ ↦
        ((s : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) / (2 : ℂ))) := by
      fun_prop
    have hmat : Measurable (fun p : Ω × ℝ ↦ (⟨F (t + 1) (X (t + 1) p.1)⟩ : HSMatrix d)) :=
      (HSMatrix.measurable_mk (hF_meas (t + 1))).comp ((hX_meas (t + 1)).comp measurable_fst)
    exact NormedSpace.exp_continuous.measurable.comp (hcoeff.smul hmat)
  exact ((measurable_list_prod_hsMatrix g hg_meas).norm).pow_const 2

private lemma integrable_prod_gtPhase_hs_norm_sq {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d]
    (a b : ℕ → ℝ) (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    (s : ℝ) (n : ℕ) :
    Integrable (Function.uncurry fun ω (φ : ℝ) ↦
      ‖(List.ofFn fun t : Fin n ↦
        NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
          (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2)
      (μ.prod gtPhaseMeasure) := by
  let g : Fin n → Ω × ℝ → HSMatrix d := fun t p ↦
    NormedSpace.exp (((s : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) / (2 : ℂ)) •
      (⟨F (t + 1) (X (t + 1) p.1)⟩ : HSMatrix d))
  have hprod_meas : Measurable (fun p : Ω × ℝ ↦
      ‖(List.ofFn fun t : Fin n ↦ g t p).prod‖ ^ 2) :=
    measurable_prod_gtPhase_hs_norm_sq hMC d F hF_meas s n
  have hentry_le : ∀ (t : Fin n) (p : Ω × ℝ),
      ‖(⟨F (t + 1) (X (t + 1) p.1)⟩ : HSMatrix d)‖ ≤
        (Fintype.card d : ℝ) * max |a (t + 1)| |b (t + 1)| := fun t p ↦ by
    open scoped Matrix.Norms.Elementwise in
    exact (HSMatrix.norm_mk_le_card_mul _).trans
      (mul_le_mul_of_nonneg_left
        (norm_le_max_abs_of_loewner (hF_herm t (X (t + 1) p.1)) (ha t _) (hb t _))
        (Nat.cast_nonneg _))
  let C : Fin n → ℝ := fun t ↦
    Real.sqrt (Fintype.card d) *
      Real.exp ((|s| / 2) * ((Fintype.card d : ℝ) * max |a (t + 1)| |b (t + 1)|))
  let B : ℝ := (max ‖(1 : HSMatrix d)‖ 1 * ∏ t : Fin n, C t) ^ 2
  have hg_le : ∀ t p, ‖g t p‖ ≤ C t := fun t p ↦ by
    dsimp [g, C]
    have hexp_le : ‖NormedSpace.exp (((s : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) / (2 : ℂ)) •
        (⟨F (t + 1) (X (t + 1) p.1)⟩ : HSMatrix d))‖ ≤
        Real.sqrt (Fintype.card d) *
          Real.exp ‖((s : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) / (2 : ℂ)) •
            (⟨F (t + 1) (X (t + 1) p.1)⟩ : HSMatrix d)‖ := by
      by_cases hd : Nonempty d
      · have h1 : ‖(1 : HSMatrix d)‖ = Real.sqrt (Fintype.card d) := by
          rw [← Real.sqrt_sq (norm_nonneg _), HSMatrix.norm_one_sq]
        have hexp_tsum : ∀ Z : HSMatrix d,
            ‖NormedSpace.exp Z‖ ≤ Real.sqrt (Fintype.card d) * Real.exp ‖Z‖ := fun Z ↦ by
          rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
          dsimp only
          rw [← tsum_mul_left]
          refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Z)).trans
            ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Z).tsum_le_tsum (fun m ↦ ?_)
              ((NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖).mul_left _))
          simp only [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
          cases m with
          | zero =>
            simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one, h1,
              le_rfl]
          | succ m =>
            refine (mul_le_mul_of_nonneg_left (norm_pow_le' Z m.succ_pos)
              (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
            exact le_mul_of_one_le_left (by positivity)
              (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Fintype.card_pos (α := d))))
        exact hexp_tsum _
      · have : IsEmpty d := not_nonempty_iff.mp hd
        have hzero : ∀ A : HSMatrix d, A = 0 := fun A ↦ by
          apply HSMatrix.ext; ext i; exact False.elim (IsEmpty.false i)
        rw [hzero (NormedSpace.exp _), norm_zero]
        positivity
    refine hexp_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
    rw [norm_smul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.exp ((p.2 : ℂ) * Complex.I) = Complex.exp (↑p.2 * Complex.I) from rfl,
      Complex.norm_exp_ofReal_mul_I, mul_one, show ‖(2 : ℂ)‖ = 2 by simp]
    exact mul_le_mul_of_nonneg_left (hentry_le t p) (by positivity)
  have hprod_le : ∀ L : List (HSMatrix d),
      ‖L.prod‖ ≤ max ‖(1 : HSMatrix d)‖ 1 * (L.map norm).prod := fun L ↦ by
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.prod_cons, List.map_cons]
      exact (norm_mul_le a as.prod).trans
        ((mul_le_mul_of_nonneg_left ih (norm_nonneg a)).trans_eq (by ring))
  refine Integrable.of_bound hprod_meas.aestronglyMeasurable B (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ?_
  refine (hprod_le _).trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_right _ _)))
  rw [List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ hg_le t p

private lemma matrix_gt_expectation_le {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    (a b : ℕ → ℝ) (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    (s : ℝ) (n : ℕ) :
    ∫ ω, ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
        ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re ∂μ ≤
      (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
        ∫ φ : ℝ, noncommMGF μ d X F φ s n ∂gtPhaseMeasure := by
  have hX_meas : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  have hF_meas_sum : Measurable (fun ω ↦
      ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
        ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re) := by
    let hsSum : Ω → HSMatrix d := fun ω ↦
      ((Real.pi * s / 4 : ℝ) : ℂ) • ∑ t : Fin n, (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d)
    have hsum_meas : Measurable (fun ω ↦ ∑ t : Fin n, (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d)) :=
      Finset.measurable_sum _ fun t _ ↦
        (HSMatrix.measurable_mk (hF_meas (t + 1))).comp (hX_meas (t + 1))
    have hhs_meas : Measurable hsSum := hsum_meas.const_smul ((Real.pi * s / 4 : ℝ) : ℂ)
    have hexp_eq : (fun ω ↦ ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
        ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re) =
        fun ω ↦ (∑ i : d, entryCLM d i i (NormedSpace.exp (hsSum ω))).re := by
      ext ω
      have htoMat : (NormedSpace.exp (hsSum ω)).toMatrix =
          NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
            ∑ t : Fin n, F (t + 1) (X (t + 1) ω)) := by
        dsimp only [hsSum]
        have hsum_eq : ∑ t : Fin n, (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d) =
            ⟨∑ t : Fin n, F (t + 1) (X (t + 1) ω)⟩ := by
          apply HSMatrix.ext
          rw [HSMatrix.toMatrix_sum]
        rw [hsum_eq, hsMatrix_exp_toMatrix]
      rw [← htoMat]
      simp [Matrix.trace, Matrix.diag]
    rw [hexp_eq]
    have htr_meas : Measurable (fun ω ↦ ∑ i : d, entryCLM d i i (NormedSpace.exp (hsSum ω))) :=
      Finset.measurable_sum _ fun i _ ↦
        (entryCLM d i i).continuous.measurable.comp
          (NormedSpace.exp_continuous.measurable.comp hhs_meas)
    exact Complex.continuous_re.measurable.comp htr_meas
  have hsum_herm : ∀ ω, (∑ t : Fin n, F (t + 1) (X (t + 1) ω)).IsHermitian := fun ω ↦
    isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
  have hpt_gt : ∀ ω, ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
      ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re ≤
      (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
        ∫ φ : ℝ, ‖(List.ofFn fun t : Fin n ↦
          NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
            (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂gtPhaseMeasure := fun ω ↦ by
    have hgt := bounded_multi_matrix_golden_thompson_scaled s
      (fun t : Fin n ↦ F (t + 1) (X (t + 1) ω)) (fun t ↦ hF_herm t (X (t + 1) ω))
    refine hgt.trans_eq ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
    have hc : ((s / 2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
        (s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ) := by
      push_cast; ring
    dsimp only
    rw [frobeniusNormSq_list_exp_eq_hs_norm_sq, hc]
  have hFubini_int := integrable_prod_gtPhase_hs_norm_sq hMC d a b F hF_meas hF_herm ha hb s n
  have hswap := integral_integral_swap hFubini_int
  have hrhs_int : Integrable (fun ω ↦
      ∫ φ : ℝ, ‖(List.ofFn fun t : Fin n ↦
        NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
          (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂gtPhaseMeasure) μ :=
    hFubini_int.integral_prod_left
  have hlhs_le : ∀ ω, 0 ≤ ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
      ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re := fun ω ↦ by
    have hs_herm : (((Real.pi * s / 4 : ℝ) : ℂ) •
        ∑ t : Fin n, F (t + 1) (X (t + 1) ω)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hsum_herm ω).eq, Complex.star_def,
        Complex.conj_ofReal]
    simpa using hs_herm.re_trace_exp_pos.le
  have hlhs_int : Integrable (fun ω ↦ ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
      ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re) μ := by
    refine Integrable.mono (hrhs_int.const_mul ((Fintype.card d : ℝ) ^ (1 - Real.pi / 4)))
      hF_meas_sum.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hlhs_le ω), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact hpt_gt ω
  calc ∫ ω, ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
          ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re ∂μ
    _ ≤ ∫ ω, (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
          ∫ φ : ℝ, ‖(List.ofFn fun t : Fin n ↦
            NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
              (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂gtPhaseMeasure ∂μ :=
        integral_mono hlhs_int (hrhs_int.const_mul _) hpt_gt
    _ = (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
          ∫ ω, ∫ φ : ℝ, ‖(List.ofFn fun t : Fin n ↦
            NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
              (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂gtPhaseMeasure ∂μ :=
        integral_const_mul _ _
    _ = (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
          ∫ φ : ℝ, noncommMGF μ d X F φ s n ∂gtPhaseMeasure := by
        rw [hswap]
        simp only [noncommMGF_def]

end InternalBridges

/-! ### Golden–Thompson tail bound (`\label{eq:matrix-gt}`) and matrix Markov Hoeffding
(`\label{thm:matrix-hoeffding}`) -/

/-- Golden–Thompson and Markov tail bound (`\label{eq:matrix-gt}`): for any `θ > 0`,
`ℙ_π(λ_max(∑_{t=1}^n F_t(X_t)) ≥ ε) ≤ d ^ (1 - π / 4) * exp(-θ ε) * ∫ ℳ_φ(4 θ / π) dξ(φ)`. -/
theorem matrix_markov_gt_tail_bound {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    (a b : ℕ → ℝ) (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {θ : ℝ} (hθ : 0 < θ) (ε : ℝ) (n : ℕ) :
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
    μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) * Real.exp (-θ * ε) *
        ∫ φ : ℝ, noncommMGF μ d X F φ (4 * θ / Real.pi) n ∂gtPhaseMeasure := by
  intro hsum_herm
  have hX_meas : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  set s : ℝ := 4 * θ / Real.pi
  have hs_nonneg : 0 ≤ s := div_nonneg (mul_nonneg (by positivity) hθ.le) Real.pi_pos.le
  have hpi_s : Real.pi * s / 4 = θ := by
    dsimp [s]; have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  have hsum_eq : ∀ ω, ∑ t : Fin n, F (t + 1) (X (t + 1) ω) =
      ∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω) := fun ω ↦
    (Fin.sum_univ_eq_sum_range (fun t ↦ F (t + 1) (X (t + 1) ω)) n)
  let trExp : Ω → ℝ := fun ω ↦
    ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
      ∑ t : Fin n, F (t + 1) (X (t + 1) ω))).trace).re
  have htrExp_nonneg : ∀ ω, 0 ≤ trExp ω := fun ω ↦ by
    have hh : (((Real.pi * s / 4 : ℝ) : ℂ) •
        ∑ t : Fin n, F (t + 1) (X (t + 1) ω)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        (isHermitian_sum Finset.univ (fun t : Fin n ↦ F (t + 1) (X (t + 1) ω))
          fun t _ ↦ hF_herm t (X (t + 1) ω)).eq,
        Complex.star_def, Complex.conj_ofReal]
    simpa [trExp] using hh.re_trace_exp_pos.le
  have hFubini_int := integrable_prod_gtPhase_hs_norm_sq hMC d a b F hF_meas hF_herm ha hb s n
  have hgt_exp := matrix_gt_expectation_le hMC d a b F hF_meas hF_herm ha hb s n
  have htr_meas : Measurable trExp := by
    let hsSum : Ω → HSMatrix d := fun ω ↦
      ((Real.pi * s / 4 : ℝ) : ℂ) • ∑ t : Fin n, (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d)
    have hsum_meas : Measurable (fun ω ↦ ∑ t : Fin n, (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d)) :=
      Finset.measurable_sum _ fun t _ ↦
        (HSMatrix.measurable_mk (hF_meas (t + 1))).comp (hX_meas (t + 1))
    have hhs_meas : Measurable hsSum := hsum_meas.const_smul ((Real.pi * s / 4 : ℝ) : ℂ)
    have hexp_eq : trExp = fun ω ↦ (∑ i : d, entryCLM d i i (NormedSpace.exp (hsSum ω))).re := by
      ext ω
      have htoMat : (NormedSpace.exp (hsSum ω)).toMatrix =
          NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) •
            ∑ t : Fin n, F (t + 1) (X (t + 1) ω)) := by
        dsimp only [hsSum]
        have hsum_eq' : ∑ t : Fin n, (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d) =
            ⟨∑ t : Fin n, F (t + 1) (X (t + 1) ω)⟩ := by
          apply HSMatrix.ext
          rw [HSMatrix.toMatrix_sum]
        rw [hsum_eq', hsMatrix_exp_toMatrix]
      dsimp only [trExp]
      rw [← htoMat]
      simp [Matrix.trace, Matrix.diag]
    rw [hexp_eq]
    exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦
        (entryCLM d i i).continuous.measurable.comp
          (NormedSpace.exp_continuous.measurable.comp hhs_meas))
  have htr_int : Integrable trExp μ := by
    have hpt_le : ∀ ω, trExp ω ≤ (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
        ∫ φ : ℝ, ‖(List.ofFn fun t : Fin n ↦
          NormedSpace.exp (((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ)) •
            (⟨F (t + 1) (X (t + 1) ω)⟩ : HSMatrix d))).prod‖ ^ 2 ∂gtPhaseMeasure := fun ω ↦ by
      have hgt := bounded_multi_matrix_golden_thompson_scaled s
        (fun t : Fin n ↦ F (t + 1) (X (t + 1) ω)) (fun t ↦ hF_herm t (X (t + 1) ω))
      refine hgt.trans_eq ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
      have hc : ((s / 2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
          (s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (2 : ℂ) := by
        push_cast; ring
      dsimp only
      rw [frobeniusNormSq_list_exp_eq_hs_norm_sq, hc]
    refine Integrable.mono
      (hFubini_int.integral_prod_left.const_mul ((Fintype.card d : ℝ) ^ (1 - Real.pi / 4)))
      htr_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (htrExp_nonneg ω), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact hpt_le ω
  have hset_sub : {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ⊆
      {ω | Real.exp (θ * ε) ≤ trExp ω} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : Real.exp (θ * ε) ≤ Real.exp (θ * (hsum_herm ω).maxEigenvalue) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ.le)
    have h2 : Real.exp (θ * (hsum_herm ω).maxEigenvalue) ≤ trExp ω := by
      have hspec := exp_smul_maxEigenvalue_le_re_trace_exp (hsum_herm ω) θ
      refine hspec.trans_eq ?_
      simp [trExp, hpi_s, hsum_eq]
    exact h1.trans h2
  have hmarkov : Real.exp (θ * ε) * μ.real {ω | Real.exp (θ * ε) ≤ trExp ω} ≤ ∫ ω, trExp ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall htrExp_nonneg) htr_int
      (Real.exp (θ * ε))
  have hprob_le : μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      Real.exp (-θ * ε) * ∫ ω, trExp ω ∂μ := by
    have h1 : Real.exp (θ * ε) * μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
        ∫ ω, trExp ω ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hset_sub) (Real.exp_pos _).le).trans hmarkov
    calc μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue}
      _ = Real.exp (-θ * ε) * (Real.exp (θ * ε) *
            μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue}) := by
          rw [← mul_assoc, ← Real.exp_add, show -θ * ε + θ * ε = 0 by ring, Real.exp_zero,
            one_mul]
      _ ≤ Real.exp (-θ * ε) * ∫ ω, trExp ω ∂μ :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  calc μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue}
    _ ≤ Real.exp (-θ * ε) * ∫ ω, trExp ω ∂μ := hprob_le
    _ ≤ Real.exp (-θ * ε) * ((Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
          ∫ φ : ℝ, noncommMGF μ d X F φ s n ∂gtPhaseMeasure) :=
        mul_le_mul_of_nonneg_left hgt_exp (Real.exp_pos _).le
    _ = (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) * Real.exp (-θ * ε) *
          ∫ φ : ℝ, noncommMGF μ d X F φ (4 * θ / Real.pi) n ∂gtPhaseMeasure := by
        simp only [s]; ring

private lemma matrix_markov_hoeffding_of_theta {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {θ : ℝ} (hθ : 0 < θ) (ε : ℝ) (n : ℕ) :
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
    μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-θ * ε +
        (1 + lam) / (1 - lam) * (2 * θ ^ 2 / Real.pi ^ 2) *
          ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2) := by
  intro hsum_herm
  set W : ℝ := ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2
  set M : ℝ := (Fintype.card d : ℝ) *
    Real.exp ((1 + lam) / (1 - lam) * ((4 * θ / Real.pi) ^ 2 / 8) * W)
  have hmgf_unif : ∀ φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      noncommMGF μ d X F φ (4 * θ / Real.pi) n ≤ M := fun φ hφ ↦ by
    have hφ' : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hφ.1], hφ.2⟩
    exact matrix_markov_mgf_bound hMC d hπ hlam0 hlam1 hlam hp0 a b hab F hF_meas hF_herm
      hF_mean ha hb (4 * θ / Real.pi) hφ' n
  have hint_gt_le : ∫ φ : ℝ, noncommMGF μ d X F φ (4 * θ / Real.pi) n ∂gtPhaseMeasure ≤ M := by
    rw [integral_gtPhaseMeasure]
    have hconst_int : IntegrableOn (fun φ : ℝ ↦ ((1 / 2) * Real.cos φ) * M)
        (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
      (continuous_const.mul Real.continuous_cos).continuousOn.integrableOn_Icc.mul_const M
    have hmgf_set_int : IntegrableOn
        (fun φ : ℝ ↦ ((1 / 2) * Real.cos φ) * noncommMGF μ d X F φ (4 * θ / Real.pi) n)
        (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
      have hmeas_mgf : Measurable (fun φ ↦ noncommMGF μ d X F φ (4 * θ / Real.pi) n) := by
        simpa only [noncommMGF_def] using
          (measurable_prod_gtPhase_hs_norm_sq hMC d F hF_meas
            (4 * θ / Real.pi) n).stronglyMeasurable.integral_prod_left.measurable
      have hm_set : AEStronglyMeasurable
          (fun φ : ℝ ↦ ((1 / 2) * Real.cos φ) * noncommMGF μ d X F φ (4 * θ / Real.pi) n)
          (volume.restrict (Set.Icc (-Real.pi / 2) (Real.pi / 2))) :=
        ((continuous_const.mul Real.continuous_cos).measurable.mul hmeas_mgf).aestronglyMeasurable
      refine Integrable.mono hconst_int hm_set
        (ae_restrict_of_forall_mem measurableSet_Icc fun φ hφ ↦ ?_)
      have hcos0 : 0 ≤ (1 / 2) * Real.cos φ := mul_nonneg (by positivity)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
      have hmgf0 : 0 ≤ noncommMGF μ d X F φ (4 * θ / Real.pi) n := by
        rw [noncommMGF_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcos0 hmgf0), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hcos0 hM0)]
      exact mul_le_mul_of_nonneg_left (hmgf_unif φ hφ) hcos0
    calc ∫ φ in Set.Icc (-Real.pi / 2) (Real.pi / 2),
          ((1 / 2) * Real.cos φ) * noncommMGF μ d X F φ (4 * θ / Real.pi) n
      _ ≤ ∫ φ in Set.Icc (-Real.pi / 2) (Real.pi / 2), ((1 / 2) * Real.cos φ) * M := by
          refine integral_mono_ae hmgf_set_int hconst_int
            (ae_restrict_of_forall_mem measurableSet_Icc fun φ hφ ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hmgf_unif φ hφ) (mul_nonneg (by positivity)
            (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩))
      _ = M := by
          rw [← integral_gtPhaseMeasure (fun _ ↦ M), integral_const, probReal_univ, smul_eq_mul,
            one_mul]
  have hgt := matrix_markov_gt_tail_bound hMC d a b F hF_meas hF_herm ha hb hθ ε n
  have hrpow : (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) * (Fintype.card d : ℝ) =
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) := by
    have hcard_pos : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nth_rw 2 [← Real.rpow_one (Fintype.card d : ℝ)]
    rw [← Real.rpow_add hcard_pos]
    congr 1
    ring
  have hexp_eq : Real.exp (-θ * ε) *
      Real.exp ((1 + lam) / (1 - lam) * ((4 * θ / Real.pi) ^ 2 / 8) * W) =
      Real.exp (-θ * ε + (1 + lam) / (1 - lam) * (2 * θ ^ 2 / Real.pi ^ 2) * W) := by
    rw [← Real.exp_add]
    congr 1
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  calc μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue}
    _ ≤ (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) * Real.exp (-θ * ε) * M :=
        hgt.trans (mul_le_mul_of_nonneg_left hint_gt_le
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le))
    _ = ((Fintype.card d : ℝ) ^ (1 - Real.pi / 4) * (Fintype.card d : ℝ)) *
          (Real.exp (-θ * ε) *
            Real.exp ((1 + lam) / (1 - lam) * ((4 * θ / Real.pi) ^ 2 / 8) * W)) := by
        dsimp [M]; ring
    _ = (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-θ * ε +
          (1 + lam) / (1 - lam) * (2 * θ ^ 2 / Real.pi ^ 2) * W) := by
        rw [hrpow, hexp_eq]

/-- Matrix Markov Hoeffding theorem (`\label{thm:matrix-hoeffding}`): for a stationary Markov chain
`(X_t)` with invariant probability measure `π` and spectral bound `‖P - Π‖ ≤ lam < 1`, mean-zero
Hermitian matrix observables `F_t(x) ∈ [a_t I_d, b_t I_d]` with `a_t < b_t`, `n > 0`, and `ε > 0`,
`ℙ_π(λ_max(∑_{t=1}^n F_t(X_t)) ≥ ε) ≤
d ^ (2 - π / 4) * exp(-(1 - lam) / (1 + lam) * (ε^2 / (8 ∑_{t=1}^n (b_t - a_t)^2 / π^2)))`. -/
theorem matrix_markov_hoeffding {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
    μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) := by
  intro hsum_herm
  set W : ℝ := ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2
  have hW_pos : 0 < W := Finset.sum_pos (fun t _ ↦ sq_pos_of_pos (sub_pos.mpr (hab t)))
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1p_pos : 0 < 1 + lam := by linarith
  set θ_opt : ℝ := (1 - lam) / (1 + lam) * (Real.pi ^ 2 * ε / (4 * W))
  have hθ_pos : 0 < θ_opt := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  have hopt := matrix_markov_hoeffding_of_theta hMC d hπ hlam0 hlam1 hlam hp0 a b hab F
    hF_meas hF_herm hF_mean ha hb hθ_pos ε n
  refine hopt.trans_eq ?_
  congr 2
  have hW0 : W ≠ 0 := ne_of_gt hW_pos
  have h1m0 : 1 - lam ≠ 0 := ne_of_gt h1m_pos
  have h1p0 : 1 + lam ≠ 0 := ne_of_gt h1p_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hW_eq : ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 = W := rfl
  dsimp only [θ_opt]
  rw [← Finset.sum_div, hW_eq]
  field_simp
  ring

/-- Equivalent `π^2 * ε^2 / (8 * W)` form of the matrix Markov Hoeffding bound
(`\label{thm:matrix-hoeffding}`, `main.tex`, line 721). -/
theorem matrix_markov_hoeffding_pi_sq {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
    μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (Real.pi ^ 2 * ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2))) := by
  intro hsum_herm
  refine (matrix_markov_hoeffding hMC d hπ hlam0 hlam1 hlam hp0 a b hab F hF_meas hF_herm
    hF_mean ha hb hn hε).trans_eq ?_
  congr 2
  set W : ℝ := ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2
  have hW_pos : 0 < W := Finset.sum_pos (fun t _ ↦ sq_pos_of_pos (sub_pos.mpr (hab t)))
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
  have hW_eq : ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 = W := rfl
  rw [← Finset.sum_div, hW_eq]
  have hW0 : W ≠ 0 := ne_of_gt hW_pos
  have h1p0 : 1 + lam ≠ 0 := by linarith
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Lower-tail matrix Markov Hoeffding bound for `-λ_min(∑ F_t(X_t))`, obtained by applying
`matrix_markov_hoeffding` to `-F_t` on `[-b_t I_d, -a_t I_d]`. -/
theorem matrix_markov_hoeffding_lower {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
    μ.real {ω | ε ≤ -(hsum_herm ω).minEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) := by
  intro hsum_herm
  have hneg_ha : ∀ t x, ((-b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ -F (t + 1) x :=
    fun t x ↦ by
      rw [Matrix.le_iff]
      have hsub := Matrix.le_iff.mp (hb t x)
      have heq : -F (t + 1) x - ((-b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) =
          ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - F (t + 1) x := by
        rw [Complex.ofReal_neg, neg_smul]
        abel
      rwa [heq]
  have hneg_hb : ∀ t x, -F (t + 1) x ≤ ((-a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) :=
    fun t x ↦ by
      rw [Matrix.le_iff]
      have hsub := Matrix.le_iff.mp (ha t x)
      have heq : ((-a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - (-F (t + 1) x) =
          F (t + 1) x - ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
        rw [Complex.ofReal_neg, neg_smul]
        abel
      rwa [heq]
  have hbound := matrix_markov_hoeffding hMC d hπ hlam0 hlam1 hlam hp0
    (fun t ↦ -b t) (fun t ↦ -a t) (fun t ↦ neg_lt_neg (hab t))
    (fun t x ↦ -F t x) (fun t i j ↦ (hF_meas t i j).neg) (fun t x ↦ (hF_herm t x).neg)
    (fun t i j ↦ by simp [integral_neg, hF_mean t i j]) hneg_ha hneg_hb hn hε
  refine le_trans (le_of_eq ?_) (hbound.trans_eq ?_)
  · congr 1
    ext ω
    have hneg_sum : -(∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)) =
        ∑ t ∈ Finset.range n, -F (t + 1) (X (t + 1) ω) := by
      simp [Finset.sum_neg_distrib]
    have hcongr := maxEigenvalue_congr hneg_sum (hsum_herm ω).neg
      (isHermitian_sum _ _ fun t _ ↦ (hF_herm t (X (t + 1) ω)).neg)
    rw [(hsum_herm ω).maxEigenvalue_neg] at hcongr
    simp only [Set.mem_ofPred_eq, hcongr]
  · congr 5
    exact Finset.sum_congr rfl fun t _ ↦ by ring

open scoped Matrix.Norms.L2Operator in
/-- Two-sided spectral (`ℓ²` operator-norm) Markov Hoeffding bound, combining the upper and lower
tail bounds via `‖A‖ = max |λ_min(A)| |λ_max(A)|`. -/
theorem matrix_markov_hoeffding_opNorm {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)‖} ≤
      2 * (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) := by
  let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
    fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
  have hunion : {ω | ε ≤ ‖∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)‖} ⊆
      {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ∪ {ω | ε ≤ -(hsum_herm ω).minEigenvalue} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [(hsum_herm ω).l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue] at hω
      have hmin_le := (hsum_herm ω).minEigenvalue_le_maxEigenvalue
      rcases le_max_iff.mp hω with h1 | h2
      · rcases le_abs.mp h1 with hpos | hneg
        · left; exact hpos.trans hmin_le
        · right; exact hneg
      · rcases le_abs.mp h2 with hpos | hneg
        · left; exact hpos
        · right; linarith
  have hup := matrix_markov_hoeffding hMC d hπ hlam0 hlam1 hlam hp0 a b hab F hF_meas hF_herm
    hF_mean ha hb hn hε
  have hlo := matrix_markov_hoeffding_lower hMC d hπ hlam0 hlam1 hlam hp0 a b hab F hF_meas
    hF_herm hF_mean ha hb hn hε
  calc μ.real {ω | ε ≤ ‖∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)‖}
    _ ≤ μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} +
          μ.real {ω | ε ≤ -(hsum_herm ω).minEigenvalue} :=
        (measureReal_mono hunion).trans (measureReal_union_le _ _)
    _ ≤ 2 * (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
          (ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) := by
        linarith

/-! ### Remark (`\label{rem:centering}`) and complex Hermitian corollary
(`\label{cor:complex-hermitian}`) -/

private lemma integral_matrix_isHermitian {d : Type*}
    (π : Measure 𝒳) {F : 𝒳 → Matrix d d ℂ}
    (hF_herm : ∀ x, (F x).IsHermitian)
    (hF_int : ∀ i j, Integrable (fun x ↦ F x i j) π) :
    (Matrix.of fun i j ↦ ∫ x, F x i j ∂π).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  change (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ) (∫ x, F x j i ∂π) =
    ∫ x, F x i j ∂π
  rw [← (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).integral_comp_comm
    (hF_int j i)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    change star (F x j i) = F x i j
    exact congrFun (congrFun (hF_herm x) i) j)

open scoped Matrix.Norms.Elementwise in
/-- Entrywise `π`-expectation of a Hermitian matrix observable in `[a I_d, b I_d]` is Hermitian
and satisfies `a I_d ⪯ π(F) ⪯ b I_d`. -/
theorem integral_matrix_loewner_bounds {d : Type*} [Finite d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] {F : 𝒳 → Matrix d d ℂ}
    (hF_meas : ∀ i j, Measurable (fun x ↦ F x i j))
    (hF_herm : ∀ x, (F x).IsHermitian) {a b : ℝ}
    (ha : ∀ x, ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F x)
    (hb : ∀ x, F x ≤ ((b : ℝ) : ℂ) • (1 : Matrix d d ℂ)) :
    let πF : Matrix d d ℂ := Matrix.of fun i j ↦ ∫ x, F x i j ∂π
    πF.IsHermitian ∧
      ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ πF ∧
      πF ≤ ((b : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  have _inst : Fintype d := Fintype.ofFinite d
  intro πF
  have hF_bound : ∀ x, ‖F x‖ ≤ max |a| |b| := fun x ↦
    norm_le_max_abs_of_loewner (hF_herm x) (ha x) (hb x)
  have hF_int : ∀ i j, Integrable (fun x ↦ F x i j) π := fun i j ↦ by
    refine Integrable.of_bound (hF_meas i j).aestronglyMeasurable (max |a| |b|)
      (Eventually.of_forall fun x ↦ ?_)
    exact (Matrix.norm_apply_le_norm (F x)).trans (hF_bound x)
  have hπF_herm : πF.IsHermitian := integral_matrix_isHermitian π hF_herm hF_int
  have hre_quad : ∀ v : d → ℂ,
      a * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (πF *ᵥ v)).re ∧
        (star v ⬝ᵥ (πF *ᵥ v)).re ≤ b * (star v ⬝ᵥ v).re := fun v ↦ by
    have hv_eq : (fun x ↦ (star v ⬝ᵥ (F x *ᵥ v)).re) =
        fun x ↦ ∑ i : d, ∑ j : d, (star (v i) * v j * F x i j).re := by
      ext x
      simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; simp only [Pi.star_apply]; ring
    have hπv_eq : (star v ⬝ᵥ (πF *ᵥ v)).re =
        ∑ i : d, ∑ j : d, (star (v i) * v j * ∫ x, F x i j ∂π).re := by
      simp only [πF, dotProduct, Matrix.mulVec, Matrix.of_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; simp only [Pi.star_apply]; ring
    have hint_term : ∀ i j : d, Integrable (fun x ↦ (star (v i) * v j * F x i j).re) π :=
      fun i j ↦ Complex.reCLM.integrable_comp ((hF_int i j).const_mul _)
    have hint_quad : Integrable (fun x ↦ (star v ⬝ᵥ (F x *ᵥ v)).re) π := by
      rw [hv_eq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j
    have hquad_int_eq : ∫ x, (star v ⬝ᵥ (F x *ᵥ v)).re ∂π = (star v ⬝ᵥ (πF *ᵥ v)).re := by
      rw [hv_eq, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hint_term i j]
      rw [hπv_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_term i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm ((hF_int i j).const_mul _), integral_const_mul]
    have hpt : ∀ x, a * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (F x *ᵥ v)).re ∧
        (star v ⬝ᵥ (F x *ᵥ v)).re ≤ b * (star v ⬝ᵥ v).re := fun x ↦
      posSemidef_re_dotProduct_bounds (Matrix.le_iff.mp (ha x)) (Matrix.le_iff.mp (hb x)) v
    rw [← hquad_int_eq]
    exact ⟨by simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const (a * (star v ⬝ᵥ v).re)) hint_quad fun x ↦ (hpt x).1,
      by simpa [integral_const, probReal_univ] using
        integral_mono hint_quad (integrable_const (b * (star v ⬝ᵥ v).re)) fun x ↦ (hpt x).2⟩
  have hquad_pos : ∀ (M : Matrix d d ℂ), M.IsHermitian →
      (∀ v : d → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re) → M.PosSemidef := fun M hM hq ↦ by
    rw [Matrix.PosSemidef]
    refine ⟨hM, fun x ↦ ?_⟩
    rw [Complex.nonneg_iff]
    have him : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj).im = 0 := by
      have hself : star (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
          x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj := by
        simp only [Finsupp.sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hMji : star (M j i) = M i j := congrFun (congrFun hM i) j
        rw [hMji]
        ring
      exact Complex.conj_eq_iff_im.mp hself
    refine ⟨?_, him.symm⟩
    have hv := hq (fun i ↦ x i)
    have hsum_eq : (star (fun i ↦ x i) ⬝ᵥ (M *ᵥ (fun i ↦ x i))) =
        x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finsupp.sum]
      rw [← Finset.sum_subset (Finset.subset_univ x.support) (fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ x.support) (fun j _ hj ↦ by
          simp [Finsupp.notMem_support_iff.mp hj])]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [← hsum_eq]
  have ha_le : ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ πF := by
    rw [Matrix.le_iff]
    refine hquad_pos _ (hπF_herm.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal a)))
      fun v ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact sub_nonneg.mpr (hre_quad v).1
  have hb_le : πF ≤ ((b : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    rw [Matrix.le_iff]
    refine hquad_pos _ ((Matrix.isHermitian_one.smul (Complex.conj_ofReal b)).sub hπF_herm)
      fun v ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact sub_nonneg.mpr (hre_quad v).2
  exact ⟨hπF_herm, ha_le, hb_le⟩

/-- Remark (`\label{rem:centering}`): without assuming `π(F_t) = 0`, centering `F_t - π(F_t)`
satisfies `a_t I_d ⪯ π(F_t) ⪯ b_t I_d` and hence `-(b_t - a_t) I_d ⪯ F_t(x) - π(F_t) ⪯
(b_t - a_t) I_d`, doubling the Loewner width and yielding the matrix Markov Hoeffding bound with
denominator `32 ∑_{t=1}^n (b_t - a_t)^2 / π^2` (factor `4` loss in the exponent). -/
theorem matrix_markov_hoeffding_noncentered {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let πF : ℕ → Matrix d d ℂ := fun t ↦ Matrix.of fun i j ↦ ∫ x, F t x i j ∂π
    let Fc : ℕ → 𝒳 → Matrix d d ℂ := fun t x ↦ F t x - πF t
    (∀ t, (πF (t + 1)).IsHermitian ∧
      ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ πF (t + 1) ∧
      πF (t + 1) ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ)) ∧
    (∀ t x, (-(b (t + 1) - a (t + 1)) : ℂ) • (1 : Matrix d d ℂ) ≤ Fc (t + 1) x ∧
      Fc (t + 1) x ≤ ((b (t + 1) - a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ)) ∧
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, Fc (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦
        (hF_herm t (X (t + 1) ω)).sub (integral_matrix_loewner_bounds π (hF_meas (t + 1))
          (hF_herm t) (ha t) (hb t)).1
    μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (32 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) := by
  intro πF Fc
  have hmean_props : ∀ t, (πF (t + 1)).IsHermitian ∧
      ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ πF (t + 1) ∧
      πF (t + 1) ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := fun t ↦
    integral_matrix_loewner_bounds π (hF_meas (t + 1)) (hF_herm t) (ha t) (hb t)
  have hFc_bounds : ∀ t x, (-(b (t + 1) - a (t + 1)) : ℂ) • (1 : Matrix d d ℂ) ≤ Fc (t + 1) x ∧
      Fc (t + 1) x ≤ ((b (t + 1) - a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := fun t x ↦ by
    obtain ⟨_, hπa, hπb⟩ := hmean_props t
    have ha_x := Matrix.le_iff.mp (ha t x)
    have hb_x := Matrix.le_iff.mp (hb t x)
    have hπa' := Matrix.le_iff.mp hπa
    have hπb' := Matrix.le_iff.mp hπb
    refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · have heq : Fc (t + 1) x - (-(b (t + 1) - a (t + 1)) : ℂ) • (1 : Matrix d d ℂ) =
          (F (t + 1) x - ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ)) +
            (((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - πF (t + 1)) := by
        dsimp only [Fc]
        rw [neg_sub, sub_smul]
        abel
      rw [heq]
      exact ha_x.add hπb'
    · have heq : ((b (t + 1) - a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - Fc (t + 1) x =
          (((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - F (t + 1) x) +
            (πF (t + 1) - ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ)) := by
        dsimp only [Fc]
        rw [Complex.ofReal_sub, sub_smul]
        abel
      rw [heq]
      exact hb_x.add hπa'
  refine ⟨hmean_props, hFc_bounds, ?_⟩
  intro hsum_herm
  have hFc_meas : ∀ t i j, Measurable (fun x ↦ Fc t x i j) :=
    fun t i j ↦ (hF_meas t i j).sub measurable_const
  have hFc_herm : ∀ t x, (Fc (t + 1) x).IsHermitian :=
    fun t x ↦ (hF_herm t x).sub (hmean_props t).1
  have hFc_mean : ∀ t i j, ∫ x, Fc (t + 1) x i j ∂π = 0 := fun t i j ↦ by
    have hint : Integrable (fun x ↦ F (t + 1) x i j) π := by
      refine Integrable.of_bound (hF_meas (t + 1) i j).aestronglyMeasurable
        (max |a (t + 1)| |b (t + 1)|) (Eventually.of_forall fun x ↦ ?_)
      open scoped Matrix.Norms.Elementwise in
      exact (Matrix.norm_apply_le_norm (F (t + 1) x)).trans
        (norm_le_max_abs_of_loewner (hF_herm t x) (ha t x) (hb t x))
    simp [Fc, πF, integral_sub hint (integrable_const _)]
  have ha' : ∀ t x, ((-(b (t + 1) - a (t + 1)) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ Fc (t + 1) x :=
    fun t x ↦ by simpa using (hFc_bounds t x).1
  have hb' : ∀ t x, Fc (t + 1) x ≤ ((b (t + 1) - a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) :=
    fun t x ↦ (hFc_bounds t x).2
  have hbound := matrix_markov_hoeffding hMC d hπ hlam0 hlam1 hlam hp0
    (fun t ↦ -(b t - a t)) (fun t ↦ b t - a t) (fun t ↦ by linarith [hab t])
    Fc hFc_meas hFc_herm hFc_mean ha' hb' hn hε
  refine hbound.trans_eq ?_
  congr 2
  have hsum_width : ∑ t ∈ Finset.range n, ((b (t + 1) - a (t + 1)) - -(b (t + 1) - a (t + 1))) ^ 2 =
      4 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [← Finset.sum_div]
  rw [hsum_width]
  ring

private lemma maxEigenvalue_map_ofReal {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    (hA.map Complex.ofReal fun _ ↦ by simp).maxEigenvalue = hA.maxEigenvalue := by
  let hAc : (A.map Complex.ofReal).IsHermitian := hA.map Complex.ofReal fun _ ↦ by simp
  have hchar : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    simpa only [Complex.coe_algebraMap] using Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hA.eigenvalues₀) Finset.univ.val := by
    rw [hchar, hA.charpoly_eq, Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Complex.coe_algebraMap,
      RCLike.ofReal_real_eq_id, id_eq]
    let e : d ≃ Fin (Fintype.card d) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
    have hmap : Multiset.map (fun i : d ↦ (hA.eigenvalues i : ℂ)) Finset.univ.val =
        Multiset.map (Complex.ofReal ∘ hA.eigenvalues₀) (Multiset.map e Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [hmap]
    exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv e))
  have heig_eq : hAc.eigenvalues₀ = hA.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hAc.sort_roots_charpoly_eq_eigenvalues₀,
      hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    simp only [Function.comp_def, RCLike.re_to_complex, Complex.ofReal_re]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hA.eigenvalues₀_antitone.sortedGE_ofFn)
  rw [Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_def, heig_eq]

private lemma posSemidef_map_ofReal {d : Type*}
    {A : Matrix d d ℝ} (hA : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by
  have hAc : (A.map Complex.ofReal).IsHermitian := hA.1.map Complex.ofReal fun _ ↦ by simp
  refine ⟨hAc, fun x ↦ ?_⟩
  have hid : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal) i j * xj) =
      ((x.sum fun i xi ↦ x.sum fun j xj ↦ xi.re * A i j * xj.re) +
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi.im * A i j * xj.im) : ℝ) := by
    have him :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal) i j * xj).im = 0 := by
      have hself : star (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * (A.map Complex.ofReal) i j * xj) =
          x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal) i j * xj := by
        simp only [Finsupp.sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : star ((A.map Complex.ofReal) j i) = (A.map Complex.ofReal) i j :=
          congrFun (congrFun hAc i) j
        rw [hji]
        ring
      exact Complex.conj_eq_iff_im.mp hself
    refine Complex.ext ?_ (by simpa using him)
    simp only [Finsupp.sum, Matrix.map_apply, Complex.ofReal_re, Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_nn : 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ xi.re * A i j * xj.re := by
    have h1 := hA.2 (x.mapRange Complex.re rfl)
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)] at h1
    simpa [Finsupp.sum_mapRange_index] using h1
  have him_nn : 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ xi.im * A i j * xj.im := by
    have h1 := hA.2 (x.mapRange Complex.im rfl)
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)] at h1
    simpa [Finsupp.sum_mapRange_index] using h1
  rw [hid]
  exact Complex.zero_le_real.mpr (add_nonneg hre_nn him_nn)

/-- Real symmetric specialization (`\label{cor:complex-hermitian}` comparison):
for mean-zero real symmetric observables `F_t : 𝒳 → Matrix d d ℝ` in `[a_t I_d, b_t I_d]`,
`ℙ_π(λ_max(∑_{t=1}^n F_t(X_t)) ≥ ε) ≤
d ^ (2 - π / 4) * exp(-(1 - lam) / (1 + lam) * (ε^2 / (8 ∑_{t=1}^n (b_t - a_t)^2 / π^2)))`. -/
theorem matrix_markov_hoeffding_real_symmetric {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℝ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_symm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, a (t + 1) • (1 : Matrix d d ℝ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ b (t + 1) • (1 : Matrix d d ℝ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let hsum_symm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_symm t (X (t + 1) ω)
    μ.real {ω | ε ≤ (hsum_symm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) := by
  intro hsum_symm
  let Fc : ℕ → 𝒳 → Matrix d d ℂ := fun t x ↦ (F t x).map Complex.ofReal
  have hFc_meas : ∀ t i j, Measurable (fun x ↦ Fc t x i j) := fun t i j ↦
    Complex.continuous_ofReal.measurable.comp (hF_meas t i j)
  have hFc_herm : ∀ t x, (Fc (t + 1) x).IsHermitian := fun t x ↦
    (hF_symm t x).map Complex.ofReal fun _ ↦ by simp
  have hFc_a : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ Fc (t + 1) x := fun t x ↦ by
    rw [Matrix.le_iff]
    have hsub := posSemidef_map_ofReal (Matrix.le_iff.mp (ha t x))
    have heq : Fc (t + 1) x - ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) =
        (F (t + 1) x - a (t + 1) • (1 : Matrix d d ℝ)).map Complex.ofReal := by
      ext p q
      by_cases h : p = q <;> simp [Fc, h]
    rwa [heq]
  have hFc_b : ∀ t x, Fc (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := fun t x ↦ by
    rw [Matrix.le_iff]
    have hsub := posSemidef_map_ofReal (Matrix.le_iff.mp (hb t x))
    have heq : ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) - Fc (t + 1) x =
        (b (t + 1) • (1 : Matrix d d ℝ) - F (t + 1) x).map Complex.ofReal := by
      ext p q
      by_cases h : p = q <;> simp [Fc, h]
    rwa [heq]
  have hFc_mean : ∀ t i j, ∫ x, Fc (t + 1) x i j ∂π = 0 := fun t i j ↦ by
    have hint : Integrable (fun x ↦ F (t + 1) x i j) π := by
      refine Integrable.of_bound (hF_meas (t + 1) i j).aestronglyMeasurable
        (max |a (t + 1)| |b (t + 1)|) (Eventually.of_forall fun x ↦ ?_)
      open scoped Matrix.Norms.Elementwise in
      have hle := (Matrix.norm_apply_le_norm (Fc (t + 1) x) (i := i) (j := j)).trans
        (norm_le_max_abs_of_loewner (hFc_herm t x) (hFc_a t x) (hFc_b t x))
      simpa [Fc] using hle
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint
    simpa [Fc, Complex.ofRealCLM_apply, hF_mean t i j] using hcomm
  have hbound := matrix_markov_hoeffding hMC d hπ hlam0 hlam1 hlam hp0 a b hab
    Fc hFc_meas hFc_herm hFc_mean hFc_a hFc_b hn hε
  refine le_trans (le_of_eq ?_) hbound
  congr 1
  ext ω
  have hsum_map : ∑ t ∈ Finset.range n, Fc (t + 1) (X (t + 1) ω) =
      (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).map Complex.ofReal := by
    ext i j
    simp [Fc, Matrix.sum_apply, Complex.ofReal_sum]
  have hcongr := maxEigenvalue_congr hsum_map
    (isHermitian_sum _ _ fun t _ ↦ hFc_herm t (X (t + 1) ω))
    ((hsum_symm ω).map Complex.ofReal fun _ ↦ by simp)
  simp only [Set.mem_ofPred_eq, hcongr, maxEigenvalue_map_ofReal (hsum_symm ω)]

/-- Complex Hermitian observables (`\label{cor:complex-hermitian}`): the matrix Markov Hoeffding
bound holds directly for complex Hermitian observables `F_t : 𝒳 → Matrix d d ℂ` with the exact same
dimensional prefactor `d ^ (2 - π / 4)` and the exact same exponent as in the real symmetric case
`matrix_markov_hoeffding_real_symmetric`. -/
theorem matrix_markov_hoeffding_complex_hermitian {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1))
    (F : ℕ → 𝒳 → Matrix d d ℂ)
    (hF_meas : ∀ t i j, Measurable (fun x ↦ F t x i j))
    (hF_herm : ∀ t x, (F (t + 1) x).IsHermitian)
    (hF_mean : ∀ t i j, ∫ x, F (t + 1) x i j ∂π = 0)
    (ha : ∀ t x, ((a (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ) ≤ F (t + 1) x)
    (hb : ∀ t x, F (t + 1) x ≤ ((b (t + 1) : ℝ) : ℂ) • (1 : Matrix d d ℂ))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let hsum_herm : ∀ ω, (∑ t ∈ Finset.range n, F (t + 1) (X (t + 1) ω)).IsHermitian :=
      fun ω ↦ isHermitian_sum _ _ fun t _ ↦ hF_herm t (X (t + 1) ω)
    μ.real {ω | ε ≤ (hsum_herm ω).maxEigenvalue} ≤
      (Fintype.card d : ℝ) ^ (2 - Real.pi / 4) * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (8 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / Real.pi ^ 2))) :=
  matrix_markov_hoeffding hMC d hπ hlam0 hlam1 hlam hp0 a b hab F hF_meas hF_herm
    hF_mean ha hb hn hε

end MatrixHoeffding

end

end Papers.arxiv_2609_23098
