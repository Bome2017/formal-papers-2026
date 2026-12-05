module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Papers.arxiv_2607_07572.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Unambiguous State Discrimination and Gram-Matrix Bounds (Lemmas 1–2, Eq. 407)

This module formalizes the Gram-matrix minimum eigenvalue characterization, Lemma 1
(`main.tex:923-954`), Lemma 2 (`main.tex:1014-1026`), and the overlap chain Eq. (407)
(`main.tex:406-410`, Appendix F) of `arXiv:2607.07572`.

## Main results

* `le_minEigenvalue_iff_posSemidef`: spectral characterization `p ≤ λ_min(G) ↔ 0 ≤ G - p • 1`.
* `minEigenvalue_pos_of_linearIndependent`: linearly independent states have `0 < λ_min(G)`.
* `minEigenvalue_le_one_of_unit`: unit states satisfy `λ_min(G) ≤ 1`.
* `lemma_unambiguous_discrimination`: **Lemma 1** (`main.tex:923-954`), proving existence and
  optimality of an unambiguous state-discrimination POVM with constant inconclusive probability
  `1 - λ_min(G)` for linearly independent pure states.
* `auxiliary_result_lemma`: **Lemma 2** (`main.tex:1014-1026`), monotonicity of optimal
  constant inconclusive probability under passing to a subset of states.
* `minEigenvalue_gram_chain`: **Eq. (407)** (`main.tex:406-410`, Appendix F), proving
  `λ_min(G) ≤ 1 - max_{i ≠ j} |⟨ψ_i | ψ_j⟩| ≤ -ln(max_{i ≠ j} |⟨ψ_i | ψ_j⟩|) ≤ -(1 / 2) ln F`.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder MatrixOrder ENNReal NNReal BigOperators

/-! ### Gram-matrix minimum eigenvalue characterization -/

/-- `p ≤ λ_min(G)` iff `G - p • 1` is positive semidefinite. -/
theorem le_minEigenvalue_iff_posSemidef {N : ℕ} [NeZero N] {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (p : ℝ) :
    p ≤ minEigenvalue hG ↔ (G - p • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  let U : Matrix (Fin N) (Fin N) ℂ := hG.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hspec : G - p • (1 : Matrix (Fin N) (Fin N) ℂ) =
      U * diagonal (fun i => ((hG.eigenvalues i - p : ℝ) : ℂ)) * Uᴴ := by
    have h1 : G = U * diagonal (fun i => (hG.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hG.spectral_theorem
    have h2 : p • (1 : Matrix (Fin N) (Fin N) ℂ) = U * diagonal (fun _ => (p : ℂ)) * Uᴴ := by
      have hdiag : diagonal (fun _ : Fin N => (p : ℂ)) = p • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    conv_lhs => rw [h1, h2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j <;> simp [hij]
  constructor
  · intro hp
    rw [hspec]
    have hdiag : (diagonal fun i => ((hG.eigenvalues i - p : ℝ) : ℂ)).PosSemidef := by
      rw [posSemidef_diagonal_iff]
      intro i
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hp.trans (minEigenvalue_le hG i)), rfl⟩
    exact hdiag.mul_mul_conjTranspose_same U
  · intro hpsd
    refine le_minEigenvalue hG fun i => ?_
    have hconj : (diagonal fun j => ((hG.eigenvalues j - p : ℝ) : ℂ)).PosSemidef := by
      have heq : Uᴴ * (G - p • (1 : Matrix (Fin N) (Fin N) ℂ)) * U =
          diagonal fun j => ((hG.eigenvalues j - p : ℝ) : ℂ) := by
        rw [hspec]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul, Matrix.mul_one]
      rw [← heq]
      exact hpsd.conjTranspose_mul_mul_same U
    have hi := (posSemidef_diagonal_iff.mp hconj) i
    exact sub_nonneg.mp (Complex.nonneg_iff.mp hi).1

/-- For a Gram matrix `G = Hᴴ * H`, `star c ⬝ᵥ (G *ᵥ c) = ‖∑ j, c j • ψ j‖^2`. -/
theorem star_dotProduct_gram_mulVec {ι : Type*} [Fintype ι] {N : ℕ}
    (ψ : Fin N → EuclideanSpace ℂ ι) (c : Fin N → ℂ) :
    (star c ⬝ᵥ (stateGramMatrix ψ *ᵥ c)).re = ‖∑ j : Fin N, c j • ψ j‖ ^ 2 := by
  have hinner : inner ℂ (∑ j : Fin N, c j • ψ j) (∑ k : Fin N, c k • ψ k) =
      star c ⬝ᵥ (stateGramMatrix ψ *ᵥ c) := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, stateGramMatrix_apply,
      Finset.mul_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hinner, inner_self_eq_norm_sq_to_K]
  change ((‖∑ j : Fin N, c j • ψ j‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Linearly independent states have strictly positive minimum Gram eigenvalue `0 < λ_min(G)`. -/
theorem minEigenvalue_pos_of_linearIndependent {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    {ψ : Fin N → EuclideanSpace ℂ ι} (hli : LinearIndependent ℂ ψ) :
    0 < minEigenvalue (stateGramMatrix_posSemidef ψ).isHermitian := by
  set hG := (stateGramMatrix_posSemidef ψ).isHermitian
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEigenvalue hG
  have hge0 : 0 ≤ minEigenvalue hG := by
    rw [← hi₀]; exact (stateGramMatrix_posSemidef ψ).eigenvalues_nonneg i₀
  rcases hge0.eq_or_lt with h0 | hpos
  · exfalso
    let v : EuclideanSpace ℂ (Fin N) := hG.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i₀
    have hv_ne : v.ofLp ≠ 0 := by
      intro h
      have : ‖v‖ = 0 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, EuclideanSpace.norm_sq_eq]; simp [h]
      linarith
    have heig : stateGramMatrix ψ *ᵥ v.ofLp = ((hG.eigenvalues i₀ : ℝ) : ℂ) • v.ofLp := by
      simpa [v] using hG.mulVec_eigenvectorBasis i₀
    have hzero : ‖∑ j : Fin N, v.ofLp j • ψ j‖ ^ 2 = 0 := by
      rw [← star_dotProduct_gram_mulVec, heig, hi₀, ← h0]
      simp
    have hlin : ∑ j : Fin N, v.ofLp j • ψ j = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli v.ofLp hlin
    exact hv_ne (funext hcoeff0)
  · exact hpos

/-- Unit states always have `λ_min(G) ≤ 1`. -/
theorem minEigenvalue_le_one_of_unit {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    {ψ : Fin N → EuclideanSpace ℂ ι} (hψ : ∀ i, ‖ψ i‖ = 1) :
    minEigenvalue (stateGramMatrix_posSemidef ψ).isHermitian ≤ 1 := by
  set hG := (stateGramMatrix_posSemidef ψ).isHermitian
  have hpsd := (le_minEigenvalue_iff_posSemidef hG (minEigenvalue hG)).mp le_rfl
  let c : Fin N → ℂ := Pi.single 0 1
  have hq := hpsd.dotProduct_mulVec_nonneg c
  have h1 : (star c ⬝ᵥ ((stateGramMatrix ψ - minEigenvalue hG • 1) *ᵥ c)).re =
      1 - minEigenvalue hG := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.sub_re, Complex.smul_re, star_dotProduct_gram_mulVec]
    have hsum : ∑ j : Fin N, c j • ψ j = ψ 0 := by simp [c]
    have hcc : star c ⬝ᵥ c = 1 := by
      rw [dotProduct, Finset.sum_eq_single (0 : Fin N)]
      · simp [c]
      · intro k _ hk; simp [c, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hψ 0, hcc]; simp
  linarith [(Complex.nonneg_iff.mp hq).1]

/-! ### Lemma 1: Optimal constant-inconclusive unambiguous state discrimination -/

private theorem posSemidef_zero_row_col_of_diag_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) {j : Fin N} (hj : A j j = 0) :
    ∀ k : Fin N, A j k = 0 ∧ A k j = 0 := by
  intro k
  let B := CFC.sqrt A
  have hBh : Bᴴ = B := by
    simpa [B] using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (a := A))).isHermitian.eq
  have hBB : Bᴴ * B = A := by rw [hBh]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hcol0 : ∀ r : Fin N, B r j = 0 := by
    have hsum : ∑ r : Fin N, Complex.normSq (B r j) = 0 := by
      have hjj : (Bᴴ * B) j j = 0 := by rw [hBB, hj]
      have hre := congrArg Complex.re hjj
      rw [Matrix.mul_apply, Complex.re_sum] at hre
      have hterm : ∀ r : Fin N, (Bᴴ j r * B r j).re = Complex.normSq (B r j) := fun r => by
        rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa only [hterm, Complex.zero_re] using hre
    intro r
    have hr0 : Complex.normSq (B r j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Complex.normSq_nonneg _).mp hsum r
        (Finset.mem_univ r)
    exact Complex.normSq_eq_zero.mp hr0
  constructor
  · rw [← hBB, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [conjTranspose_apply, hcol0 r, star_zero, zero_mul]
  · rw [← hBB, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hcol0 r, mul_zero]

/-- **Lemma 1 (`lemma_unambiguous_discrimination`, `main.tex:923-954`)**:
for any `N ≥ 1` linearly independent unit quantum states `ψ : Fin N → EuclideanSpace ℂ ι`,
1. there exists an unambiguous POVM `M : POVM (Option (Fin N)) ι` with constant inconclusive
   probability `M.densityProb (pureState (ψ i)) none = 1 - λ_min(G)` (and conclusive success
   probability `λ_min(G)` on each `ψ i`);
2. for every unambiguous POVM `M' : POVM (Option (Fin N)) ι` with constant inconclusive
   probability `q`, we have `1 - λ_min(G) ≤ q`. -/
theorem lemma_unambiguous_discrimination {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] {ψ : Fin N → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) (hli : LinearIndependent ℂ ψ) :
    let hG := (stateGramMatrix_posSemidef ψ).isHermitian
    (∃ M : POVM (Option (Fin N)) ι,
      (∀ i j : Fin N, i ≠ j → M.densityProb (pureState (ψ i)) (some j) = 0) ∧
      (∀ i : Fin N, M.densityProb (pureState (ψ i)) (some i) = minEigenvalue hG) ∧
      (∀ i : Fin N, M.densityProb (pureState (ψ i)) none = 1 - minEigenvalue hG)) ∧
    (∀ (M' : POVM (Option (Fin N)) ι) (q : ℝ),
      (∀ i j : Fin N, i ≠ j → M'.densityProb (pureState (ψ i)) (some j) = 0) →
      (∀ i : Fin N, M'.densityProb (pureState (ψ i)) none = q) →
      1 - minEigenvalue hG ≤ q) := by
  intro hG
  let G : Matrix (Fin N) (Fin N) ℂ := stateGramMatrix ψ
  let H : Matrix ι (Fin N) ℂ := fun k j => (ψ j).ofLp k
  have hG_eq : G = Hᴴ * H := by
    ext i j
    dsimp only [G]
    rw [stateGramMatrix_apply, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply]; simp [RCLike.inner_apply, H, mul_comm]
  have hlam_pos : 0 < minEigenvalue hG := minEigenvalue_pos_of_linearIndependent hli
  have hG_unit : IsUnit G.det := by
    rw [isUnit_iff_ne_zero, hG.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hlam_pos (minEigenvalue_le hG i)).ne'
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_unit
  have hGinv_h : G⁻¹ᴴ = G⁻¹ := by
    have h1 : G⁻¹ᴴ * Gᴴ = 1 := by
      have := congrArg Matrix.conjTranspose hGGinv
      rwa [conjTranspose_mul, conjTranspose_one] at this
    rw [hG.eq] at h1
    calc
      G⁻¹ᴴ = G⁻¹ᴴ * (G * G⁻¹) := by rw [hGGinv, Matrix.mul_one]
      _ = (G⁻¹ᴴ * G) * G⁻¹ := by rw [Matrix.mul_assoc]
      _ = G⁻¹ := by rw [h1, Matrix.one_mul]
  constructor
  · -- Existence: dual states `φ i = col i (H * G⁻¹)` scaled by `λ_min(G)`.
    let F : Matrix ι (Fin N) ℂ := H * G⁻¹
    let φ : Fin N → EuclideanSpace ℂ ι := fun i => WithLp.toLp 2 fun k => F k i
    have hbiorth : ∀ i j : Fin N, inner ℂ (φ i) (ψ j) = if i = j then 1 else 0 := fun i j => by
      have hFH : Fᴴ * H = 1 := by
        dsimp only [F]
        rw [conjTranspose_mul, hGinv_h, Matrix.mul_assoc, ← hG_eq, hGinvG]
      have hij : (Fᴴ * H) i j = inner ℂ (φ i) (ψ j) := by
        rw [Matrix.mul_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [conjTranspose_apply]; simp [RCLike.inner_apply, φ, H, mul_comm]
      rw [← hij, hFH, Matrix.one_apply]
    have hsum_pure : ∑ i : Fin N, pureState (φ i) = F * Fᴴ := by
      ext r s
      rw [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pureState_apply, φ, conjTranspose_apply]
    let lam := minEigenvalue hG
    let E : Option (Fin N) → Matrix ι ι ℂ := fun o =>
      match o with
      | some i => lam • pureState (φ i)
      | none => 1 - ∑ i : Fin N, lam • pureState (φ i)
    have hEnone_psd : (E none).PosSemidef := by
      let P : Matrix ι ι ℂ := H * G⁻¹ * Hᴴ
      have hPh : Pᴴ = P := by
        simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, hGinv_h, Matrix.mul_assoc]
      have hPsq : P * P = P := by
        simp only [P, Matrix.mul_assoc]
        have hmid : Hᴴ * (H * (G⁻¹ * Hᴴ)) = Hᴴ := by
          rw [← Matrix.mul_assoc Hᴴ H, ← hG_eq, ← Matrix.mul_assoc G G⁻¹, hGGinv, Matrix.one_mul]
        rw [hmid]
      have h1mP : (1 - P).PosSemidef := by
        have heq : (1 - P) = (1 - P)ᴴ * (1 - P) := by
          rw [conjTranspose_sub, conjTranspose_one, hPh]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPsq]
          abel
        rw [heq]; exact posSemidef_conjTranspose_mul_self _
      have hPsub : (P - lam • (F * Fᴴ)).PosSemidef := by
        have heq : P - lam • (F * Fᴴ) = F * (G - lam • (1 : Matrix (Fin N) (Fin N) ℂ)) * Fᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, F, conjTranspose_mul, hGinv_h, Matrix.mul_assoc]
          have h1 : G⁻¹ * (G * (G⁻¹ * Hᴴ)) = G⁻¹ * Hᴴ := by
            rw [← Matrix.mul_assoc G⁻¹ G, hGinvG, Matrix.one_mul]
          rw [h1]
          simp only [P, Matrix.mul_assoc]
        rw [heq]
        exact ((le_minEigenvalue_iff_posSemidef hG lam).mp le_rfl).mul_mul_conjTranspose_same F
      have hdecomp : E none = (1 - P) + (P - lam • (F * Fᴴ)) := by
        change 1 - ∑ i : Fin N, lam • pureState (φ i) = _
        rw [← Finset.smul_sum, hsum_pure]; abel
      rw [hdecomp]; exact h1mP.add hPsub
    let M : POVM (Option (Fin N)) ι :=
      { effect := E
        posSemidef := fun o => by
          cases o with
          | none => exact hEnone_psd
          | some i => exact (posSemidef_pureState (φ i)).smul hlam_pos.le
        sum_effect := by
          rw [Fintype.sum_option]
          simp [E] }
    have hprob_some : ∀ i j : Fin N,
        M.densityProb (pureState (ψ i)) (some j) = if j = i then lam else 0 := fun i j => by
      change (lam • pureState (φ j) * pureState (ψ i)).trace.re = _
      rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
      have htr : (pureState (φ j) * pureState (ψ i)).trace =
          ((‖inner ℂ (φ j) (ψ i)‖ ^ 2 : ℝ) : ℂ) := by
        have hmul : pureState (φ j) * pureState (ψ i) =
            inner ℂ (φ j) (ψ i) • vecMulVec (φ j).ofLp (star (ψ i).ofLp) := by
          ext r s
          simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, vecMulVec_apply,
            Pi.star_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmul, trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
        have hdot : (φ j).ofLp ⬝ᵥ star (ψ i).ofLp = star (inner ℂ (φ j) (ψ i)) := by
          simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
            Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hdot, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [htr, Complex.ofReal_re, hbiorth j i]
      by_cases hji : j = i <;> simp [hji]
    refine ⟨M, fun i j hij => by rw [hprob_some, ite_eq_right hij.symm],
      fun i => by rw [hprob_some, ite_eq_left rfl], fun i => ?_⟩
    have hdens : IsDensityMatrix (pureState (ψ i)) :=
      ⟨posSemidef_pureState _, by rw [trace_pureState, hψ i]; norm_num⟩
    have hsum := M.sum_densityProb (pureState (ψ i))
    rw [Fintype.sum_option, hdens.trace_eq_one, Complex.one_re] at hsum
    have hsum_some : ∑ j : Fin N, M.densityProb (pureState (ψ i)) (some j) = lam := by
      simp [hprob_some]
    linarith
  · -- Optimality: for any unambiguous `M'` with constant inconclusive prob `q`, `1 - λ_min(G) ≤ q`.
    intro M' q hunamb hinc
    have hdens : ∀ i : Fin N, IsDensityMatrix (pureState (ψ i)) := fun i =>
      ⟨posSemidef_pureState _, by rw [trace_pureState, hψ i]; norm_num⟩
    have hprob_self : ∀ i : Fin N, M'.densityProb (pureState (ψ i)) (some i) = 1 - q := fun i => by
      have hsum := M'.sum_densityProb (pureState (ψ i))
      rw [Fintype.sum_option, hinc i, (hdens i).trace_eq_one, Complex.one_re] at hsum
      have honly : ∑ j : Fin N, M'.densityProb (pureState (ψ i)) (some j) =
          M'.densityProb (pureState (ψ i)) (some i) :=
        Finset.sum_eq_single i (fun j _ hji => hunamb i j hji.symm)
          (fun h => absurd (Finset.mem_univ i) h)
      linarith
    have hA_eq : ∀ i : Fin N,
        Hᴴ * M'.effect (some i) * H =
          Matrix.single i i ((1 - q : ℝ) : ℂ) := fun i => by
      let A := Hᴴ * M'.effect (some i) * H
      have hA_psd : A.PosSemidef := (M'.posSemidef (some i)).conjTranspose_mul_mul_same H
      have hdiag : ∀ j : Fin N, A j j = ((M'.densityProb (pureState (ψ j)) (some i) : ℝ) : ℂ) :=
        fun j => by
          have htr_eq : (M'.effect (some i) * pureState (ψ j)).trace = A j j := by
            rw [Matrix.trace]
            simp only [A, Matrix.mul_apply, pureState_apply, diag_apply]
            have h1 : ∀ r : ι, (∑ s : ι, Hᴴ j s * M'.effect (some i) s r) * H r j =
                ∑ s : ι, (Hᴴ j s * M'.effect (some i) s r * H r j) := fun r => Finset.sum_mul ..
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.conjTranspose_apply]
            dsimp only [H]
            ring
          have him : (M'.effect (some i) * pureState (ψ j)).trace.im = 0 :=
            (Complex.nonneg_iff.mp ((M'.posSemidef (some i)).trace_mul_nonneg
              (posSemidef_pureState (ψ j)))).2.symm
          rw [← htr_eq]
          exact Complex.ext rfl him
      ext j k
      change A j k = _
      by_cases hji : j = i
      · subst hji
        by_cases hki : k = j
        · subst k
          rw [hdiag j, hprob_self j, Matrix.single_apply_same]
        · have hkk : A k k = 0 := by rw [hdiag k, hunamb k j hki]; simp
          rw [(posSemidef_zero_row_col_of_diag_zero hA_psd hkk j).2]
          simp [Ne.symm hki]
      · have hjj : A j j = 0 := by rw [hdiag j, hunamb j i hji]; simp
        rw [(posSemidef_zero_row_col_of_diag_zero hA_psd hjj k).1]
        simp [Ne.symm hji]
    have hsumA : ∑ i : Fin N, Hᴴ * M'.effect (some i) * H =
        (1 - q) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      simp_rw [hA_eq]
      ext j k
      rw [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
      by_cases hjk : j = k
      · subst hjk
        rw [Finset.sum_eq_single j
          (fun i _ hij => by simp [hij])
          (fun h => absurd (Finset.mem_univ j) h), Matrix.single_apply_same, Matrix.one_apply_eq,
          mul_one]
      · rw [Finset.sum_eq_zero fun i _ => by
            simp only [Matrix.single_apply]
            split_ifs with h
            · exact absurd (h.1.symm.trans h.2) hjk
            · rfl,
          Matrix.one_apply_ne hjk, mul_zero]
    have hnone_psd : (G - (1 - q) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
      have hE_none : M'.effect none = 1 - ∑ i : Fin N, M'.effect (some i) := by
        have hs := M'.sum_effect
        rw [Fintype.sum_option] at hs
        exact eq_sub_of_add_eq hs
      have hconj : Hᴴ * M'.effect none * H =
          G - (1 - q) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        rw [hE_none, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hG_eq,
          Matrix.mul_sum, Matrix.sum_mul, hsumA]
      rw [← hconj]
      exact (M'.posSemidef none).conjTranspose_mul_mul_same H
    have hle := (le_minEigenvalue_iff_posSemidef hG (1 - q)).mpr hnone_psd
    linarith

/-! ### Lemma 2 and Eq. (407) (`main.tex:406-410`, Appendix F) -/

/-- **Lemma 2 (`auxiliary_result_lemma`, `main.tex:1014-1026`)**: passing to any nonempty subset
`ψ ∘ f` of linearly independent unit states cannot increase the optimal constant inconclusive
probability (equivalently `λ_min(G) ≤ λ_min(G_S)`). -/
theorem auxiliary_result_lemma {ι : Type*} [Fintype ι]
    {N M : ℕ} [NeZero N] [NeZero M] {ψ : Fin N → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) (hli : LinearIndependent ℂ ψ)
    {f : Fin M → Fin N} (hf : Function.Injective f) :
    1 - minEigenvalue (stateGramMatrix_posSemidef (ψ ∘ f)).isHermitian ≤
      1 - minEigenvalue (stateGramMatrix_posSemidef ψ).isHermitian := by
  classical
  have hli_sub : LinearIndependent ℂ (ψ ∘ f) := hli.comp f hf
  obtain ⟨⟨Mfull, hunamb, -, hinc⟩, -⟩ := lemma_unambiguous_discrimination hψ hli
  obtain ⟨-, hopt⟩ := lemma_unambiguous_discrimination (fun i => hψ (f i)) hli_sub
  let Esub : Option (Fin M) → Matrix ι ι ℂ := fun o =>
    match o with
    | some j => Mfull.effect (some (f j))
    | none => Mfull.effect none +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ Set.range f), Mfull.effect (some k)
  have hsum_split : (∑ j : Fin M, Mfull.effect (some (f j))) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ Set.range f), Mfull.effect (some k) =
      ∑ k : Fin N, Mfull.effect (some k) := by
    have himg : ∑ j : Fin M, Mfull.effect (some (f j)) =
        ∑ k ∈ Finset.univ.image f, Mfull.effect (some k) :=
      (Finset.sum_image (f := fun k => Mfull.effect (some k)) fun _ _ _ _ h => hf h).symm
    rw [himg, ← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk1
      exact (Finset.mem_filter.mp hk2).2 ⟨j, rfl⟩)]
    refine Finset.sum_congr (by
      ext k; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_range, iff_true]; exact em _) fun _ _ => rfl
  let Msub : POVM (Option (Fin M)) ι :=
    { effect := Esub
      posSemidef := fun o => by
        cases o with
        | some j => exact Mfull.posSemidef (some (f j))
        | none =>
          refine (Mfull.posSemidef none).add ?_
          clear hsum_split
          induction (Finset.univ.filter fun k : Fin N => k ∉ Set.range f)
            using Finset.induction_on with
          | empty => simpa using Matrix.PosSemidef.zero
          | insert a s ha ih => rw [Finset.sum_insert ha]; exact (Mfull.posSemidef _).add ih
      sum_effect := by
        rw [Fintype.sum_option]
        dsimp only [Esub]
        have h1 : Mfull.effect none + ∑ k : Fin N, Mfull.effect (some k) = 1 := by
          simpa [Fintype.sum_option] using Mfull.sum_effect
        rw [← h1, ← hsum_split]; abel }
  refine hopt Msub (1 - minEigenvalue (stateGramMatrix_posSemidef ψ).isHermitian) ?_ ?_
  · intro i j hij
    exact hunamb (f i) (f j) (fun h => hij (hf h))
  · intro i
    change ((Mfull.effect none +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ Set.range f), Mfull.effect (some k)) *
      pureState (ψ (f i))).trace.re = _
    rw [Matrix.add_mul, Matrix.sum_mul, trace_add, trace_sum, Complex.add_re, Complex.re_sum]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ∉ Set.range f),
        (Mfull.effect (some k) * pureState (ψ (f i))).trace.re = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : f i ≠ k := fun h => (Finset.mem_filter.mp hk).2 ⟨i, h⟩
      exact hunamb (f i) k hne
    rw [h0, add_zero]
    exact hinc (f i)

/-- Pairwise upper bound (`main.tex:1043`): for any `i ≠ j`, `λ_min(G) ≤ 1 - |⟨ψ_i | ψ_j⟩|`. -/
theorem minEigenvalue_le_one_sub_norm_inner {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    {ψ : Fin N → EuclideanSpace ℂ ι} (hψ : ∀ k, ‖ψ k‖ = 1) {i j : Fin N} (hij : i ≠ j) :
    minEigenvalue (stateGramMatrix_posSemidef ψ).isHermitian ≤ 1 - ‖inner ℂ (ψ i) (ψ j)‖ := by
  set hG := (stateGramMatrix_posSemidef ψ).isHermitian
  have hpsd := (le_minEigenvalue_iff_posSemidef hG (minEigenvalue hG)).mp le_rfl
  let z : ℂ := inner ℂ (ψ i) (ψ j)
  let u : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with hz
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  have huz : (u * z).re = ‖z‖ := by
    dsimp only [u]
    split_ifs with hz
    · simp [hz]
    · have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : star z / (‖z‖ : ℂ) * z = ((‖z‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm (star z) z, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
      rw [hmul, Complex.ofReal_re]
  let c : Fin N → ℂ := Pi.single i 1 - Pi.single j u
  have hq := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg c)).1
  have hnorm_c : (star c ⬝ᵥ c).re = 2 := by
    have hdot : star c ⬝ᵥ c = ∑ k : Fin N, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hdot, Complex.re_sum]
    have hsplit : ∑ k : Fin N, ‖c k‖ ^ 2 = ‖c i‖ ^ 2 + ‖c j‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin N))), Finset.sum_pair hij]
      intro k _ hk
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      simp [c, hki, hkj]
    have hci : ‖c i‖ = 1 := by
      simp [c, Pi.single_eq_of_ne hij]
    have hcj : ‖c j‖ = 1 := by
      simp [c, Pi.single_eq_of_ne hij.symm, hu_norm]
    simp_rw [Complex.ofReal_re]
    rw [hsplit, hci, hcj]
    norm_num
  have hgram_c : (star c ⬝ᵥ (stateGramMatrix ψ *ᵥ c)).re = 2 - 2 * ‖z‖ := by
    rw [star_dotProduct_gram_mulVec]
    have hsum : ∑ k : Fin N, c k • ψ k = ψ i - u • ψ j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin N))), Finset.sum_pair hij]
      · simp [c, hij, hij.symm, sub_eq_add_neg]
      · intro k _ hk
        have hki : k ≠ i := fun h => hk (by simp [h])
        have hkj : k ≠ j := fun h => hk (by simp [h])
        simp [c, hki, hkj]
    rw [hsum, norm_sub_sq_real, norm_smul, hu_norm, one_mul, hψ i, hψ j]
    have hre : @inner ℝ (EuclideanSpace ℂ ι) _ (ψ i) (u • ψ j) =
        (inner ℂ (ψ i) (u • ψ j)).re := by
      simp only [PiLp.inner_apply, Complex.re_sum, RCLike.inner_apply, Complex.inner,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hre, inner_smul_right, show inner ℂ (ψ i) (ψ j) = z from rfl, huz]
    ring
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, hgram_c, hnorm_c] at hq
  linarith

/-- **Eq. (407) (`main.tex:406-410`, Appendix F)**: for `N ≥ 2` unit states `ψ` and any concept
class `C` on `Set.range ψ`, letting `M = max_{i ≠ j} |⟨ψ_i | ψ_j⟩|`,
`λ_min(G) ≤ 1 - M ≤ -ln M ≤ -(1 / 2) ln F`. -/
theorem minEigenvalue_gram_chain {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 2 ≤ N) {ψ : Fin N → EuclideanSpace ℂ ι} (hψ : ∀ k, ‖ψ k‖ = 1)
    (C : ConceptClass (Set.range ψ) Bool) :
    have : NeZero N := ⟨by omega⟩
    let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hoff : offDiag.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offDiag, Fin.ext_iff]⟩
    let M : ℝ := offDiag.sup' hoff fun p => ‖inner ℂ (ψ p.1) (ψ p.2)‖
    let hG := (stateGramMatrix_posSemidef ψ).isHermitian
    minEigenvalue hG ≤ 1 - M ∧
    ENNReal.ofReal (1 - M) ≤ negLogENNReal M ∧
    negLogENNReal M ≤ ENNReal.ofReal (1 / 2) * negLogENNReal (maxOppositeFidelity C) := by
  intro _ offDiag hoff M hG
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun p : Fin N × Fin N => ‖inner ℂ (ψ p.1) (ψ p.2)‖) hoff.choose_spec)
  have hM_le1 : M ≤ 1 := by
    refine Finset.sup'_le hoff _ fun p _ => ?_
    calc
      ‖inner ℂ (ψ p.1) (ψ p.2)‖ ≤ ‖ψ p.1‖ * ‖ψ p.2‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hψ p.1, hψ p.2, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, hpeq⟩ :=
      Finset.exists_mem_eq_sup' hoff fun p => ‖inner ℂ (ψ p.1) (ψ p.2)‖
    rw [show M = ‖inner ℂ (ψ p.1) (ψ p.2)‖ from hpeq]
    exact minEigenvalue_le_one_sub_norm_inner hψ (Finset.mem_filter.mp hp).2
  · by_cases hMpos : 0 < M
    · rw [negLogENNReal_pos hMpos]
      apply ENNReal.ofReal_le_ofReal
      have hlog := Real.log_le_sub_one_of_pos hMpos
      linarith
    · rw [negLogENNReal_nonpos (not_lt.mp hMpos)]; exact le_top
  · -- Show `maxOppositeFidelity C ≤ M ^ 2`, giving `-ln M ≤ -(1 / 2) ln F`.
    have hF_le : maxOppositeFidelity C ≤ M ^ 2 := by
      refine maxOppositeFidelity_le_of_forall (sq_nonneg M) fun a b hab => ?_
      obtain ⟨c, -, c', -, hc1, -, hc3, -⟩ := isOppositePair_iff.mp hab
      have hab_ne : a ≠ b := fun h => by rw [h, hc3] at hc1; cases hc1
      obtain ⟨i, hi⟩ := a.2
      obtain ⟨j, hj⟩ := b.2
      have hij : i ≠ j := fun h => hab_ne (Subtype.ext (by rw [← hi, ← hj, h]))
      have hleM : ‖inner ℂ a.1 b.1‖ ≤ M := by
        rw [← hi, ← hj]
        exact Finset.le_sup' (f := fun p : Fin N × Fin N => ‖inner ℂ (ψ p.1) (ψ p.2)‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
      exact pow_le_pow_left₀ (norm_nonneg _) hleM 2
    by_cases hMpos : 0 < M
    · have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
      have hhalf : negLogENNReal M = ENNReal.ofReal (1 / 2) * negLogENNReal (M ^ 2) := by
        rw [negLogENNReal_pos hMpos, negLogENNReal_pos hM2pos, ← ENNReal.ofReal_mul (by norm_num),
          Real.log_pow]
        congr 1; push_cast; ring
      rw [hhalf]
      exact mul_le_mul_right (negLogENNReal_antitone hF_le) _
    · have hM0 : M = 0 := le_antisymm (not_lt.mp hMpos) hM_nn
      rw [hM0] at hF_le ⊢
      have hF0 : maxOppositeFidelity C ≤ 0 := by simpa using hF_le
      rw [negLogENNReal_zero, negLogENNReal_nonpos hF0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']

end Papers.arxiv_2607_07572
