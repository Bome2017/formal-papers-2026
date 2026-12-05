module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_25223.EventTrigger
public import Papers.arxiv_2607_25223.GradientSystem
public import Papers.arxiv_2607_25223.Stability

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Appendix B Lemma A (`lem:A(i)` and `lem:A(ii)`) on the Frozen Vector Field

Formalizes `0`-`sorry`, standard-Lean-axioms results for Appendix B `lem:A(i)` and `lem:A(ii)`
(`TAC2026ROKA_v1.tex:1029-1059`, `arXiv:2607.25223v1`) on
`frozenField`:

## Main declarations
- `lemA_i_frozenField_not_periodic`: refutes `lem:A(i)` (`TAC2026ROKA_v1.tex:1038, 1050`) at
  `h = 0.1` under all standing Assumptions 1-2.
- `lemA_i_frozenField_not_periodic_smallStep`: refutes `lem:A(i)` for arbitrarily small `h > 0`.
- `lemA_ii_frozenField_lipschitz_x`: proves Appendix A `(A1)` uniformly in `k : ℤ` and
  `h ∈ (0, h₀]` on any closed ball `closedBall 0 r` (`TAC2026ROKA_v1.tex:980, 1039`).
- `lemA_ii_not_lipschitz_h`: refutes Appendix A `(A2)` (`TAC2026ROKA_v1.tex:982, 1039`) both
  literally (`≤ l₂ |h₁ - h₂| ‖x‖`) and with affine relaxation (`≤ l₂ |h₁ - h₂| (1 + ‖x‖)`)
  under all standing Assumptions 1-2.
-/

public section

namespace Papers.arxiv_2607_25223

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### 1. Shared 1D Plant Witnesses and `lem:A(i)` Non-Periodicity -/

section RefutedLemmaAi

private lemma cube_eq_cube_real {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | hq
  · exact sub_eq_zero.mp hab
  · have h1 : (a + b / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    have hb : b = 0 := sq_eq_zero_iff.mp h2
    have ha : a + b / 2 = 0 := sq_eq_zero_iff.mp h1
    linarith

private lemma sin_sub_sin_prod (x y : ℝ) :
    Real.sin x - Real.sin y = 2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
  have hx : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hy : (x + y) / 2 - (x - y) / 2 = y := by ring
  have hid : Real.sin ((x + y) / 2 + (x - y) / 2) - Real.sin ((x + y) / 2 - (x - y) / 2) =
      2 * Real.cos ((x + y) / 2) * Real.sin ((x - y) / 2) := by
    rw [Real.sin_add, Real.sin_sub]; ring
  simpa only [hx, hy] using hid

private lemma fin1_posDef {c : ℝ} (hc : 0 < c) : (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl))
    fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  nlinarith

private lemma fin1_isNonResonantFreq_one : IsNonResonantFreq (![1] : Fin 1 → ℝ) := by
  simp only [isNonResonantFreq_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact (hij rfl).elim,
    fun i j k hjk ↦ by fin_cases i; fin_cases j; fin_cases k; exact (hjk rfl).elim,
    fun i j k ↦ by fin_cases i; fin_cases j; fin_cases k; norm_num,
    fun i k l ↦ by fin_cases i; fin_cases k; fin_cases l; norm_num⟩

private lemma fin1_stein_witness {h : ℝ} (hh0 : 0 < h) (hh15 : h ≤ 0.15) :
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := !![h * (2 - h)]
    ∃ hQ : Q.PosDef, P.PosDef ∧
      (∀ i, (![1] : Fin 1 → ℝ) i * h < Real.pi) ∧
      (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
      Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
      alphaLowerBound HStar K P Q hQ h < 1.70 := by
  intro HStar K P Q
  have hq_pos : 0 < h * (2 - h) := mul_pos hh0 (by linarith)
  have hQ_pos : Q.PosDef := fin1_posDef hq_pos
  have hP_pos : P.PosDef := fin1_posDef one_pos
  have hlt : ∀ i, (![1] : Fin 1 → ℝ) i * h < Real.pi := fun i ↦ by
    fin_cases i; change (1 : ℝ) * h < Real.pi; linarith [Real.pi_gt_three]
  have hstein : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q := by
    ext i j; fin_cases i; fin_cases j
    dsimp only [HStar, K, P, Q]
    simp [Matrix.steinLinearMap_apply, Matrix.mul_apply]
    ring
  have hsch1 : (1 - h • (HStar * K)).IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, Q, hP_pos, hQ_pos, hstein⟩
  have hsch2 : (1 - h • (K * HStar)).IsSchurStable := by
    rwa [show K * HStar = HStar * K by ext i j; fin_cases i; fin_cases j; simp [HStar, K]]
  have hminQ : hQ_pos.isHermitian.minEigenvalue = h * (2 - h) := by
    have hQeq : Q = Matrix.diagonal fun _ : Fin 1 ↦ h * (2 - h) := by
      ext i j; fin_cases i; fin_cases j; simp [Q]
    have hlo : h * (2 - h) ≤ hQ_pos.isHermitian.minEigenvalue := by
      simpa only [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, ← hQeq] using
        Matrix.le_eigenvalues₀_last_diagonal (ι := Fin 1) (d := fun _ ↦ h * (2 - h))
          (c := h * (2 - h)) fun _ ↦ le_rfl
    have hhi : hQ_pos.isHermitian.maxEigenvalue ≤ h * (2 - h) := by
      simpa only [Matrix.IsHermitian.maxEigenvalue_def, ← hQeq] using
        Matrix.eigenvalues₀_zero_diagonal_le (ι := Fin 1) (d := fun _ ↦ h * (2 - h))
          (C := h * (2 - h)) fun _ ↦ le_rfl
    exact le_antisymm (hQ_pos.isHermitian.minEigenvalue_le_maxEigenvalue.trans hhi) hlo
  have hm1 : (1 - h • (HStar * K))ᵀ * P * (HStar * K) =
      Matrix.diagonal fun _ : Fin 1 ↦ 1 - h := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.sub_apply, HStar, K, P]
  have hm2 : Kᵀ * HStarᵀ * P * (HStar * K) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, HStar, K, P]
  have hnorm1 : ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ≤ 1 - h := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
    rw [hm1]
    have h0 := congr_fun (Matrix.ofLp_toEuclideanCLM
      (Matrix.diagonal fun _ : Fin 1 ↦ 1 - h) x) 0
    rw [Matrix.mulVec_diagonal] at h0
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.isValue, h0, Real.norm_eq_abs, sq_abs, mul_pow, Real.sqrt_mul (sq_nonneg _)]
    rw [Real.sqrt_sq (by linarith)]
  have hnorm2 : ‖Kᵀ * HStarᵀ * P * (HStar * K)‖ ≤ 1 := by
    rw [hm2, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  refine ⟨hQ_pos, hP_pos, hlt, hsch1, hsch2, hstein, ?_⟩
  rw [alphaLowerBound_def, hminQ]
  have hrad : 4 * ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 +
      2 * (h * (2 - h)) * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖ ≤ 4 := by
    have h1sq : ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 ≤ (1 - h) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
    have hle4 : 4 * (1 - h) ^ 2 + 2 * (h * (2 - h)) * 1 ≤ 4 := by
      have : 4 * (1 - h) ^ 2 + 2 * (h * (2 - h)) * 1 = 4 - 2 * h * (2 - h) := by ring
      linarith
    have hle1 : 2 * (h * (2 - h)) * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖ ≤ 2 * (h * (2 - h)) * 1 :=
      mul_le_mul_of_nonneg_left hnorm2 (by linarith)
    linarith
  have hsqrt_le : Real.sqrt (4 * ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 +
      2 * (h * (2 - h)) * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖) ≤ 2 := by
    calc Real.sqrt (4 * ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 +
          2 * (h * (2 - h)) * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hrad
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hratio : h / (h * (2 - h)) ≤ (1 / 1.85 : ℝ) := by
    have hden : (0 : ℝ) < 2 - h := by linarith
    have heq : h / (h * (2 - h)) = (2 - h)⁻¹ := by field_simp [hh0.ne']
    rw [heq, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hbound : (h / (h * (2 - h))) * Real.sqrt
      (4 * ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 +
        2 * (h * (2 - h)) * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖) ≤ (1 / 1.85 : ℝ) * 2 :=
    mul_le_mul hratio hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
  linarith

private lemma frozenField_fin1_zero_snd (h : ℝ) (k : ℤ) :
    (frozenField 0 !![1] !![1] ![1] ![1] k 0 h 0).snd 0 = -(Real.sin (h * (k : ℝ))) ^ 3 := by
  have hfst0 : (0 : AugState 1).fst = 0 := rfl
  have hsnd0 : (0 : AugState 1).snd = 0 := rfl
  have hK1 : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [frozenField_snd, frozenField2_def, hfst0, hsnd0]
  dsimp only
  simp only [sub_zero, map_zero, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
    zero_smul, neg_zero, zero_sub, hK1, map_one, one_apply_eq_self, PiLp.neg_apply,
    perturbationVec_apply]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.one_apply_eq, zero_div, zero_mul, zero_add,
    one_mul, mul_one, Matrix.cons_val_fin_one]
  have htri : Real.sin (h * (k : ℝ)) ^ 3 = (1 / 4 : ℝ) *
      (Real.sin ((1 + 1 - 1) * h * (k : ℝ)) + Real.sin ((1 - 1 + 1) * h * (k : ℝ)) -
        Real.sin ((1 + 1 + 1) * h * (k : ℝ)) - Real.sin ((1 - 1 - 1) * h * (k : ℝ))) := by
    have hid : Real.sin (3 * (h * (k : ℝ))) =
        3 * Real.sin (h * (k : ℝ)) - 4 * Real.sin (h * (k : ℝ)) ^ 3 := by
      rw [show 3 * (h * (k : ℝ)) = 2 * (h * (k : ℝ)) + (h * (k : ℝ)) by ring,
        Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      rw [show 2 * Real.sin (h * (k : ℝ)) * Real.cos (h * (k : ℝ)) * Real.cos (h * (k : ℝ)) =
          2 * Real.sin (h * (k : ℝ)) * Real.cos (h * (k : ℝ)) ^ 2 by ring, Real.cos_sq']
      ring
    rw [show (1 + 1 - 1 : ℝ) * h * (k : ℝ) = h * (k : ℝ) by ring,
      show (1 - 1 + 1 : ℝ) * h * (k : ℝ) = h * (k : ℝ) by ring,
      show (1 + 1 + 1 : ℝ) * h * (k : ℝ) = 3 * (h * (k : ℝ)) by ring,
      show (1 - 1 - 1 : ℝ) * h * (k : ℝ) = -(h * (k : ℝ)) by ring,
      Real.sin_neg, hid]
    ring
  linarith

private lemma fin1_init_zero (h σ α : ℝ) :
    etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h σ α 0 0 = 0 ∧
    etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h σ α 0 0 = 0 := by
  have hg0 : etGradEst (0 : ℝ) !![1] !![1] 0 ![1] ![1] h σ α 0 0 = 0 := by
    ext i; fin_cases i; simp [etGradEst_apply, gradEst_apply]
  have haug0 : etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h σ α 0 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [etAugState_fst, etAugState_snd, hg0]
  have hheld0 : etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h σ α 0 0 = 0 := by
    rw [etHeldGrad_zero, hg0]
  exact ⟨haug0, hheld0⟩

private lemma fin1_frozenField_not_periodic_of_inv_nat {m : ℕ} (hm : 0 < m) :
    ∀ (k₀ p : ℕ), 0 < p →
      frozenField 0 !![1] !![1] ![1] ![1] ((k₀ + p : ℕ) : ℤ) 0 (m : ℝ)⁻¹ 0 ≠
        frozenField 0 !![1] !![1] ![1] ![1] (k₀ : ℤ) 0 (m : ℝ)⁻¹ 0 := by
  intro k₀ p hp heq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc := congr_arg (fun x : AugState 1 ↦ x.snd 0) heq
  rw [frozenField_fin1_zero_snd, frozenField_fin1_zero_snd] at hc
  have hcube :
      Real.sin ((m : ℝ)⁻¹ * ((k₀ + p : ℕ) : ℝ)) ^ 3 = Real.sin ((m : ℝ)⁻¹ * (k₀ : ℝ)) ^ 3 := by
    push_cast at hc ⊢; linarith
  have hsub := sub_eq_zero.mpr (cube_eq_cube_real hcube)
  rw [sin_sub_sin_prod] at hsub
  rcases mul_eq_zero.mp hsub with hcos | hsin
  · rcases mul_eq_zero.mp hcos with h2 | hcos0
    · norm_num at h2
    · obtain ⟨q, hq⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hq2 : (2 * (q : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * q + 1 ≠ 0)
      refine irrational_pi ⟨(2 * (k₀ : ℤ) + p : ℚ) / (m * (2 * q + 1)), ?_⟩
      push_cast
      have harg : ((m : ℝ)⁻¹ * ((k₀ + p : ℕ) : ℝ) + (m : ℝ)⁻¹ * (k₀ : ℝ)) / 2 =
          (2 * (k₀ : ℝ) + p) / (2 * (m : ℝ)) := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [harg] at hq
      have hq' : (2 * (k₀ : ℝ) + p) = (m : ℝ) * (2 * (q : ℝ) + 1) * Real.pi := by
        field_simp [hm_pos.ne'] at hq; linarith
      field_simp [hm_pos.ne', hq2]
      linarith
  · obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin
    have harg : (p : ℝ) / (2 * (m : ℝ)) = (q : ℝ) * Real.pi := by
      have hid : ((m : ℝ)⁻¹ * ((k₀ + p : ℕ) : ℝ) - (m : ℝ)⁻¹ * (k₀ : ℝ)) / 2 =
          (p : ℝ) / (2 * (m : ℝ)) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have hq_ne : q ≠ 0 := by
      intro hq0; subst hq0
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hdiv_pos : 0 < (p : ℝ) / (2 * (m : ℝ)) := by positivity
      linarith
    have hq_ne_r : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq_ne
    refine irrational_pi ⟨(p : ℚ) / (2 * m * q), ?_⟩
    push_cast
    have harg' : (p : ℝ) = 2 * (m : ℝ) * (q : ℝ) * Real.pi := by
      field_simp [hm_pos.ne'] at harg; linarith
    field_simp [hm_pos.ne', hq_ne_r]; linarith

/-- Refutation of Appendix B `lem:A(i)` (`TAC2026ROKA_v1.tex:1038, 1050`): on `n = 1` with
`H* = !![1]`, `K = !![1]`, `a = ![1]`, `ω = ![1]`, `h = 0.1`, `σ = 0.8`, `α = 1.70`, `Q* = 0`, and
`θ̃[0] = 0`, ALL standing Assumptions 1-2 hold (with explicit Stein pair `P = !![1]`, `Q = !![0.19]`
and `alphaLowerBound < α`), `etAugState ... 0 = 0` and `etHeldGrad ... 0 = 0`, yet `frozenField` at
`(0, 0)` has NO positive integer period `p` starting from any `k₀ : ℕ`. -/
theorem lemA_i_frozenField_not_periodic :
    let QStar : ℝ := 0
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let thetaStar : EuclideanSpace ℝ (Fin 1) := 0
    let a : Fin 1 → ℝ := ![1]
    let ω : Fin 1 → ℝ := ![1]
    let h : ℝ := 0.1
    let σ : ℝ := 0.8
    let α : ℝ := 1.70
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := !![0.19]
    let thetaTilde0 : EuclideanSpace ℝ (Fin 1) := 0
    HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
      0 < h ∧ (∀ i, ω i * h < Real.pi) ∧
      (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
      (∃ hQ : Q.PosDef, P.PosDef ∧
        Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
        alphaLowerBound HStar K P Q hQ h < α) ∧
      0 < σ ∧ σ < 1 ∧ 0 < α ∧
      etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 ∧
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 ∧
      (∀ (k₀ p : ℕ), 0 < p →
        frozenField QStar HStar K a ω ((k₀ + p : ℕ) : ℤ) 0 h 0 ≠
          frozenField QStar HStar K a ω (k₀ : ℤ) 0 h 0) ∧
      (¬ ∃ p : ℕ, 0 < p ∧ ∀ x : AugState 1, ∀ zeta : EuclideanSpace ℝ (Fin 1), ∀ k : ℕ,
        frozenField QStar HStar K a ω ((k + p : ℕ) : ℤ) x h zeta =
          frozenField QStar HStar K a ω (k : ℤ) x h zeta) := by
  intro QStar HStar K thetaStar a ω h σ α P Q thetaTilde0
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i; norm_num [a]
  obtain ⟨hQ_tmp, hP_pos, hlt, hschur1, hschur2, _, hα_tmp⟩ :=
    fin1_stein_witness (h := h) (by norm_num [h]) (by norm_num [h])
  have hQeq : Q = !![h * (2 - h)] := by norm_num [Q, h]
  have hQ_pos : Q.PosDef := by rwa [hQeq]
  have hstein : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q := by rwa [hQeq]
  have hα_lt : alphaLowerBound HStar K P Q hQ_pos h < α := by
    have hmin_eq : hQ_pos.isHermitian.minEigenvalue = hQ_tmp.isHermitian.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr hQeq _ _
    rwa [alphaLowerBound_def, hmin_eq, ← alphaLowerBound_def]
  obtain ⟨haug0, hheld0⟩ := fin1_init_zero h σ α
  have hno_per : ∀ (k₀ p : ℕ), 0 < p →
      frozenField QStar HStar K a ω ((k₀ + p : ℕ) : ℤ) 0 h 0 ≠
        frozenField QStar HStar K a ω (k₀ : ℤ) 0 h 0 := by
    have hh_inv : h = ((10 : ℕ) : ℝ)⁻¹ := by norm_num [h]
    rw [hh_inv]
    exact fin1_frozenField_not_periodic_of_inv_nat (by decide)
  refine ⟨fin1_posDef one_pos, fin1_posDef one_pos, ha, fin1_isNonResonantFreq_one,
    by norm_num [h], hlt, hschur1, hschur2, ⟨hQ_pos, hP_pos, hstein, hα_lt⟩,
    by norm_num [σ], by norm_num [σ], by norm_num [α], haug0, hheld0, hno_per,
    fun ⟨p, hp, hper⟩ ↦ hno_per 0 p hp (hper 0 0 0)⟩

/-- Small-step refutation of Appendix B `lem:A(i)` (`TAC2026ROKA_v1.tex:1038, 1050`):
for EVERY `h₁ > 0`, choosing `h = (m : ℝ)⁻¹ ∈ (0, min h₁ 0.15]` satisfies ALL standing
Assumptions 1-2 (including Stein pair `(P, Q)` and `alphaLowerBound < α`), yet `frozenField`
at `(0, 0)` still has NO positive integer period `p` starting from any `k₀ : ℕ`. -/
theorem lemA_i_frozenField_not_periodic_smallStep :
    ∀ h₁ > 0, ∃ h ∈ Set.Ioc (0 : ℝ) h₁, ∃ P Q : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ : Q.PosDef,
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (∀ i, (![1] : Fin 1 → ℝ) i ≠ 0) ∧
      IsNonResonantFreq (![1] : Fin 1 → ℝ) ∧
      (∀ i, (![1] : Fin 1 → ℝ) i * h < Real.pi) ∧
      (1 - h • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
      (1 - h • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
      P.PosDef ∧
      Matrix.steinLinearMap (1 - h • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P = Q ∧
      alphaLowerBound !![1] !![1] P Q hQ h < (1.70 : ℝ) ∧
      (0 : ℝ) < 0.8 ∧ (0.8 : ℝ) < 1 ∧ (0 : ℝ) < 1.70 ∧
      etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h 0.8 1.70 0 0 = 0 ∧
      etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h 0.8 1.70 0 0 = 0 ∧
      (∀ (k₀ p : ℕ), 0 < p →
        frozenField (0 : ℝ) !![1] !![1] ![1] ![1] ((k₀ + p : ℕ) : ℤ) 0 h 0 ≠
          frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k₀ : ℤ) 0 h 0) ∧
      (¬ ∃ p : ℕ, 0 < p ∧ ∀ x : AugState 1, ∀ zeta : EuclideanSpace ℝ (Fin 1), ∀ k : ℕ,
        frozenField (0 : ℝ) !![1] !![1] ![1] ![1] ((k + p : ℕ) : ℤ) x h zeta =
          frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) x h zeta) := by
  intro h₁ hh₁
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (1 / h₁) 7)
  have hm_7 : (7 : ℝ) < m := (le_max_right _ _).trans_lt hm_gt
  have hm_h₁ : 1 / h₁ < m := (le_max_left _ _).trans_lt hm_gt
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm_nat : 0 < m := by exact_mod_cast hm_pos
  let h : ℝ := (m : ℝ)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr hm_pos
  have hh_le_h₁ : h ≤ h₁ := by
    have : (m : ℝ)⁻¹ < h₁ := (inv_lt_comm₀ hm_pos hh₁).mpr (by simpa [one_div] using hm_h₁)
    exact this.le
  have hh_le_15 : h ≤ 0.15 := by
    have : (m : ℝ)⁻¹ ≤ (7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm_7.le
    exact this.trans (by norm_num)
  obtain ⟨hQ_pos, hP_pos, hlt, hsch1, _, hstein, hα_lt⟩ := fin1_stein_witness hh_pos hh_le_15
  obtain ⟨haug0, hheld0⟩ := fin1_init_zero h 0.8 1.70
  have ha : ∀ i, (![1] : Fin 1 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i; norm_num
  have hno_per := fin1_frozenField_not_periodic_of_inv_nat hm_nat
  exact ⟨h, ⟨hh_pos, hh_le_h₁⟩, !![1], !![h * (2 - h)], hQ_pos,
    fin1_posDef one_pos, fin1_posDef one_pos, ha, fin1_isNonResonantFreq_one,
    hlt, hsch1, hsch1, hP_pos, hstein, hα_lt, by norm_num, by norm_num, by norm_num,
    haug0, hheld0, hno_per, fun ⟨p, hp, hper⟩ ↦ hno_per 0 p hp (hper 0 0 0)⟩

end RefutedLemmaAi

/-! ### 2. Appendix B `lem:A(ii)`: Verification of `(A1)` and Refutation of `(A2)` -/

section RefutedLemmaAii

private lemma sum_sq_le_sq_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 := Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have h2 := hf a (Finset.mem_insert_self a s)
    nlinarith [ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

private lemma norm_euclidean_le_sum_abs' {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {B : Fin n → ℝ}
    (hv : ∀ i, |v i| ≤ B i) : ‖v‖ ≤ ∑ i : Fin n, B i := by
  have hB : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ B i := fun i _ ↦ (abs_nonneg _).trans (hv i)
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg hB, (Finset.sum_le_sum fun i _ ↦ by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (v i)) (hB i (Finset.mem_univ i))).mpr (hv i)).trans
    (sum_sq_le_sq_sum' Finset.univ hB)⟩

private lemma l2_opNorm_le_of_entry_abs_le' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) : ‖A‖ ≤ (n : ℝ) * M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc ∑ i, (∑ j, A i j * x j) ^ 2
      ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
    _ ≤ ∑ _i : Fin n, ((n : ℝ) * M ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        exact (Finset.sum_le_sum fun j _ ↦ by simpa [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (A i j)) hM).mpr (hA i j)).trans (by simp [nsmul_eq_mul])
    _ = ((n : ℝ) * M * ‖x‖) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma norm_toEuclideanCLM_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v

private lemma abs_bilinear_sub_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    |WithLp.ofLp u₁ ⬝ᵥ M *ᵥ WithLp.ofLp v₁ - WithLp.ofLp u₂ ⬝ᵥ M *ᵥ WithLp.ofLp v₂| ≤
      ‖M‖ * (‖v₁‖ * ‖u₁ - u₂‖ + ‖u₂‖ * ‖v₁ - v₂‖) := by
  rw [← Matrix.inner_toEuclideanCLM, ← Matrix.inner_toEuclideanCLM]
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hid : ⟪u₁, T v₁⟫_ℝ - ⟪u₂, T v₂⟫_ℝ = ⟪u₁ - u₂, T v₁⟫_ℝ + ⟪u₂, T (v₁ - v₂)⟫_ℝ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have h1 : |⟪u₁ - u₂, T v₁⟫_ℝ| ≤ ‖u₁ - u₂‖ * (‖M‖ * ‖v₁‖) := by
    have hcs := (Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm (u₁ - u₂) (T v₁))
    exact hcs.trans (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_le M v₁) (norm_nonneg _))
  have h2 : |⟪u₂, T (v₁ - v₂)⟫_ℝ| ≤ ‖u₂‖ * (‖M‖ * ‖v₁ - v₂‖) := by
    have hcs := (Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm u₂ (T (v₁ - v₂)))
    exact hcs.trans
      (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_le M (v₁ - v₂)) (norm_nonneg _))
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

private lemma norm_inv_smul_demodDiff_le {n : ℕ} (a ω : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0)
    (k : ℤ) :
    ‖(1 / (2 * h) : ℝ) • demodDiff a ω h k‖ ≤ ∑ i : Fin n, |ω i| / |a i| := by
  refine norm_euclidean_le_sum_abs' _ fun i ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, demodDiff_apply, demodVec_apply, demodVec_apply]
  by_cases hai : a i = 0
  · simp [hai]
  · have heq : (1 / (2 * h) : ℝ) * (2 * Real.sin (ω i * h * ((k + 1 : ℤ) : ℝ)) / a i -
        2 * Real.sin (ω i * h * (k : ℝ)) / a i) =
      (Real.sin (ω i * h * ((k + 1 : ℤ) : ℝ)) - Real.sin (ω i * h * (k : ℝ))) / (h * a i) := by
      field_simp [hh, hai]
    rw [heq, abs_div, abs_mul]
    have hsin : |Real.sin (ω i * h * ((k + 1 : ℤ) : ℝ)) - Real.sin (ω i * h * (k : ℝ))| ≤
        |ω i| * |h| := by
      refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
      rw [show ω i * h * ((k + 1 : ℤ) : ℝ) - ω i * h * (k : ℝ) = ω i * h by push_cast; ring,
        abs_mul]
    have hdiv := div_le_div_of_nonneg_right hsin (mul_nonneg (abs_nonneg h) (abs_nonneg (a i)))
    have hcancel : (|ω i| * |h|) / (|h| * |a i|) = |ω i| / |a i| := by
      have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh
      have haabs : |a i| ≠ 0 := abs_ne_zero.mpr hai
      field_simp [hhabs, haabs]
    linarith

private lemma norm_deltaHessian_uniform_le {n : ℕ} (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k : ℤ) :
    ‖deltaHessian HStar a ω h k‖ ≤
      (n : ℝ) * ∑ r : Fin n, ∑ s : Fin n,
        (|HStar r s| + 2 * ∑ l : Fin n, |HStar l s * (a l / a r)|) := by
  let g (r s : Fin n) := |HStar r s| + 2 * ∑ l : Fin n, |HStar l s * (a l / a r)|
  let M : ℝ := ∑ r : Fin n, ∑ s : Fin n, g r s
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by positivity
  refine l2_opNorm_le_of_entry_abs_le' hM fun i j ↦ ?_
  have hcos : ∀ φ : Fin n → ℝ, |∑ l ∈ Finset.univ.erase i,
      HStar l j * (a l / a i) * Real.cos (φ l)| ≤ ∑ l : Fin n, |HStar l j * (a l / a i)| :=
    fun φ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        (fun _ _ _ ↦ abs_nonneg _)))
  have hloc : |deltaHessian HStar a ω h k i j| ≤ g i j := by
    rw [deltaHessian_apply]; dsimp only [g]
    have hadd1 := abs_add_le (-HStar i j * Real.cos (2 * ω i * h * k))
      (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k))
    have hsub := abs_sub (-HStar i j * Real.cos (2 * ω i * h * k) +
      ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i - ω l) * h * k))
      (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) * Real.cos ((ω i + ω l) * h * k))
    have h0 : |-HStar i j * Real.cos (2 * ω i * h * k)| ≤ |HStar i j| := by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    linarith [hcos (fun l ↦ (ω i - ω l) * h * k), hcos (fun l ↦ (ω i + ω l) * h * k)]
  exact hloc.trans ((Finset.single_le_sum (f := g i) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ s, g r s)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)))

private lemma norm_inv_smul_deltaHessianDiff_le {n : ℕ} (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    ‖(1 / h : ℝ) • deltaHessianDiff HStar a ω h k‖ ≤
      (n : ℝ) * ∑ r : Fin n, ∑ s : Fin n,
        (|HStar r s| * |2 * ω r| +
          ∑ l : Fin n, |HStar l s * (a l / a r)| * (|ω r - ω l| + |ω r + ω l|)) := by
  let g (r s : Fin n) := |HStar r s| * |2 * ω r| +
    ∑ l : Fin n, |HStar l s * (a l / a r)| * (|ω r - ω l| + |ω r + ω l|)
  let M : ℝ := ∑ r : Fin n, ∑ s : Fin n, g r s
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by positivity
  refine l2_opNorm_le_of_entry_abs_le' hM fun i j ↦ ?_
  have hcos_sub : ∀ c : ℝ, |Real.cos (c * h * ((k + 1 : ℤ) : ℝ)) -
      Real.cos (c * h * (k : ℝ))| ≤ |c| * |h| := fun c ↦
    (Real.abs_cos_sub_cos_le _ _).trans_eq <| by
      rw [show c * h * ((k + 1 : ℤ) : ℝ) - c * h * (k : ℝ) = c * h by push_cast; ring, abs_mul]
  have hdiff_eq : deltaHessianDiff HStar a ω h k i j =
      (-HStar i j * (Real.cos (2 * ω i * h * ((k + 1 : ℤ) : ℝ)) -
          Real.cos (2 * ω i * h * (k : ℝ)))) +
        (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
          (Real.cos ((ω i - ω l) * h * ((k + 1 : ℤ) : ℝ)) -
            Real.cos ((ω i - ω l) * h * (k : ℝ)))) -
        (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
          (Real.cos ((ω i + ω l) * h * ((k + 1 : ℤ) : ℝ)) -
            Real.cos ((ω i + ω l) * h * (k : ℝ)))) := by
    simp only [deltaHessianDiff_apply, deltaHessian_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum_bd : ∀ ψ : Fin n → ℝ,
      |∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
        (Real.cos (ψ l * h * ((k + 1 : ℤ) : ℝ)) - Real.cos (ψ l * h * (k : ℝ)))| ≤
      |h| * ∑ l : Fin n, |HStar l j * (a l / a i)| * |ψ l| := fun ψ ↦ by
    calc |∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
          (Real.cos (ψ l * h * ((k + 1 : ℤ) : ℝ)) - Real.cos (ψ l * h * (k : ℝ)))|
        ≤ ∑ l ∈ Finset.univ.erase i, |HStar l j * (a l / a i)| *
            |Real.cos (ψ l * h * ((k + 1 : ℤ) : ℝ)) - Real.cos (ψ l * h * (k : ℝ))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ ↦ by rw [abs_mul])
      _ ≤ ∑ l ∈ Finset.univ.erase i, |HStar l j * (a l / a i)| * (|ψ l| * |h|) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hcos_sub (ψ l)) (abs_nonneg _)
      _ ≤ ∑ l : Fin n, |HStar l j * (a l / a i)| * (|ψ l| * |h|) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            (fun _ _ _ ↦ by positivity)
      _ = |h| * ∑ l : Fin n, |HStar l j * (a l / a i)| * |ψ l| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hraw : |deltaHessianDiff HStar a ω h k i j| ≤ |h| * g i j := by
    rw [hdiff_eq]; dsimp only [g]
    have h0 : |-HStar i j * (Real.cos (2 * ω i * h * ((k + 1 : ℤ) : ℝ)) -
        Real.cos (2 * ω i * h * (k : ℝ)))| ≤ |h| * (|HStar i j| * |2 * ω i|) := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hcos_sub (2 * ω i)) (abs_nonneg _)).trans_eq (by ring)
    have hsub := abs_sub
      (-HStar i j * (Real.cos (2 * ω i * h * ((k + 1 : ℤ) : ℝ)) -
          Real.cos (2 * ω i * h * (k : ℝ))) +
        ∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
          (Real.cos ((ω i - ω l) * h * ((k + 1 : ℤ) : ℝ)) -
            Real.cos ((ω i - ω l) * h * (k : ℝ))))
      (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
        (Real.cos ((ω i + ω l) * h * ((k + 1 : ℤ) : ℝ)) -
          Real.cos ((ω i + ω l) * h * (k : ℝ))))
    have hadd1 := abs_add_le
      (-HStar i j * (Real.cos (2 * ω i * h * ((k + 1 : ℤ) : ℝ)) -
          Real.cos (2 * ω i * h * (k : ℝ))))
      (∑ l ∈ Finset.univ.erase i, HStar l j * (a l / a i) *
        (Real.cos ((ω i - ω l) * h * ((k + 1 : ℤ) : ℝ)) -
          Real.cos ((ω i - ω l) * h * (k : ℝ))))
    have hm1 := hsum_bd (fun l ↦ ω i - ω l)
    have hm2 := hsum_bd (fun l ↦ ω i + ω l)
    have hsum_eq : |h| * (|HStar i j| * |2 * ω i| +
        ∑ l : Fin n, |HStar l j * (a l / a i)| * (|ω i - ω l| + |ω i + ω l|)) =
        |h| * (|HStar i j| * |2 * ω i|) +
          |h| * ∑ l : Fin n, |HStar l j * (a l / a i)| * |ω i - ω l| +
          |h| * ∑ l : Fin n, |HStar l j * (a l / a i)| * |ω i + ω l| := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    linarith
  have hloc : |((1 / h : ℝ) • deltaHessianDiff HStar a ω h k) i j| ≤ g i j := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv]
    have hh_pos : 0 < |h| := abs_pos.mpr hh
    calc |h|⁻¹ * |deltaHessianDiff HStar a ω h k i j|
        ≤ |h|⁻¹ * (|h| * g i j) := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hh_pos.le)
      _ = g i j := inv_mul_cancel_left₀ hh_pos.ne' _
  exact hloc.trans ((Finset.single_le_sum (f := g i) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ s, g r s)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)))

/-- Verification of Appendix A `(A1)` for `frozenField` (`lem:A(ii)`,
`TAC2026ROKA_v1.tex:980, 1039, 1052-1056`): on every ball `closedBall 0 r` (`r ≥ 0`) and step
range `0 < h ≤ h₀`, `x ↦ frozenField Q* H* K a ω k x h ζ` is Lipschitz in `x` with constant `l₁`
uniform in `k : ℤ` and `h ∈ (0, h₀]`. -/
theorem lemA_ii_frozenField_lipschitz_x {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) {h₀ r : ℝ} (hh₀ : 0 < h₀) (hr : 0 ≤ r)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    ∃ l₁ ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ k : ℤ,
      ∀ x₁ ∈ Metric.closedBall (0 : AugState n) r,
      ∀ x₂ ∈ Metric.closedBall (0 : AugState n) r,
        ‖frozenField QStar HStar K a ω k x₁ h zeta -
          frozenField QStar HStar K a ω k x₂ h zeta‖ ≤ l₁ * ‖x₁ - x₂‖ := by
  let mNorm := Real.sqrt (∑ i : Fin n, (2 / a i) ^ 2)
  let Cddiff := ∑ i : Fin n, |ω i| / |a i|
  let CdH := (n : ℝ) * ∑ r' : Fin n, ∑ s' : Fin n,
    (|HStar r' s'| + 2 * ∑ l : Fin n, |HStar l s' * (a l / a r')|)
  let CdHDiff := (n : ℝ) * ∑ r' : Fin n, ∑ s' : Fin n,
    (|HStar r' s'| * |2 * ω r'| +
      ∑ l : Fin n, |HStar l s' * (a l / a r')| * (|ω r' - ω l| + |ω r' + ω l|))
  let L₁ : ℝ :=
    ‖HStar‖ * (2 * r) * Cddiff +
      (h₀ / 2) * ‖Kᵀ * HStar * K‖ * (2 * r) * (3 * mNorm) +
      (h₀ / 2) * ‖Kᵀ * HStar * K‖ * (2 * (‖zeta‖ + r)) * (3 * mNorm) +
      h₀ * ‖Kᵀ * HStar * K‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) +
      ‖HStar * K‖ * (2 * r) * (3 * mNorm) +
      ‖HStar * K‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) +
      CdHDiff + (‖HStar‖ + 3 * CdH) * ‖K‖ + (‖HStar‖ + 3 * CdH) * ‖K‖
  let L₂ : ℝ :=
    (1 / 2 : ℝ) * ‖HStar‖ * (2 * r) * (‖K‖ * mNorm) + ‖K‖ * (‖HStar‖ + CdH) + ‖K‖
  have hL₁_nn : 0 ≤ L₁ := by positivity
  have hL₂_nn : 0 ≤ L₂ := by positivity
  refine ⟨L₁ + L₂, by linarith, fun h hh k x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hx₁_r : ‖x₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₁
  have hx₂_r : ‖x₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₂
  set u₁ := x₁.fst; set v₁ := x₁.snd; set u₂ := x₂.fst; set v₂ := x₂.snd
  set e₁ := zeta - u₁; set e₂ := zeta - u₂
  have hu₁ : ‖u₁‖ ≤ r := (WithLp.norm_fst_le _ x₁).trans hx₁_r
  have hv₁ : ‖v₁‖ ≤ r := (WithLp.norm_snd_le _ x₁).trans hx₁_r
  have hu₂ : ‖u₂‖ ≤ r := (WithLp.norm_fst_le _ x₂).trans hx₂_r
  have hv₂ : ‖v₂‖ ≤ r := (WithLp.norm_snd_le _ x₂).trans hx₂_r
  have he₁ : ‖e₁‖ ≤ ‖zeta‖ + r := (norm_sub_le _ _).trans (add_le_add le_rfl hu₁)
  have he₂ : ‖e₂‖ ≤ ‖zeta‖ + r := (norm_sub_le _ _).trans (add_le_add le_rfl hu₂)
  have hdu : ‖u₁ - u₂‖ ≤ ‖x₁ - x₂‖ := WithLp.norm_fst_le _ (x₁ - x₂)
  have hdv : ‖v₁ - v₂‖ ≤ ‖x₁ - x₂‖ := WithLp.norm_snd_le _ (x₁ - x₂)
  have hde : ‖e₁ - e₂‖ ≤ ‖x₁ - x₂‖ := by
    have : e₁ - e₂ = -(u₁ - u₂) := by simp only [e₁, e₂]; abel
    rw [this, norm_neg]; exact hdu
  have hdm : ‖demodVec a ω h k‖ ≤ mNorm := norm_demodVec_le a ω h k
  have hdm_sum : ‖demodVec a ω h k + demodDiff a ω h k‖ ≤ 3 * mNorm :=
    (norm_add_le _ _).trans (by linarith [hdm, norm_demodDiff_le a ω h k])
  have hddiff : ‖(1 / (2 * h) : ℝ) • demodDiff a ω h k‖ ≤ Cddiff :=
    norm_inv_smul_demodDiff_le a ω hh.1.ne' k
  have hdH : ‖deltaHessian HStar a ω h k‖ ≤ CdH := norm_deltaHessian_uniform_le HStar a ω h k
  have hdH_diff : ‖deltaHessianDiff HStar a ω h k‖ ≤ 2 * CdH :=
    (norm_sub_le _ _).trans (by
      linarith [norm_deltaHessian_uniform_le HStar a ω h (k + 1), hdH])
  have hdH_inv : ‖(1 / h : ℝ) • deltaHessianDiff HStar a ω h k‖ ≤ CdHDiff :=
    norm_inv_smul_deltaHessianDiff_le HStar a ω hh.1.ne' k
  have hMsum_le : ‖(HStar + deltaHessian HStar a ω h k + deltaHessianDiff HStar a ω h k) * K‖ ≤
      (‖HStar‖ + 3 * CdH) * ‖K‖ := by
    have htri1 := norm_add_le (HStar + deltaHessian HStar a ω h k) (deltaHessianDiff HStar a ω h k)
    have htri2 := norm_add_le HStar (deltaHessian HStar a ω h k)
    have hsum : ‖HStar + deltaHessian HStar a ω h k + deltaHessianDiff HStar a ω h k‖ ≤
        ‖HStar‖ + 3 * CdH := by linarith
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg K))
  have hKH_le : ‖K * (HStar + deltaHessian HStar a ω h k)‖ ≤ ‖K‖ * (‖HStar‖ + CdH) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl hdH)) (norm_nonneg K))
  have hquad_bd : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin n))
      {Ra Rb : ℝ}, ‖a₂‖ ≤ Ra → ‖b₁‖ ≤ Rb →
      ‖a₁ - a₂‖ ≤ ‖x₁ - x₂‖ → ‖b₁ - b₂‖ ≤ ‖x₁ - x₂‖ →
      |WithLp.ofLp a₁ ⬝ᵥ M *ᵥ WithLp.ofLp b₁ - WithLp.ofLp a₂ ⬝ᵥ M *ᵥ WithLp.ofLp b₂| ≤
        ‖M‖ * (Rb + Ra) * ‖x₁ - x₂‖ := fun M a₁ a₂ b₁ b₂ Ra Rb ha₂ hb₁ hda hdb ↦ by
    refine (abs_bilinear_sub_le M a₁ a₂ b₁ b₂).trans ?_
    calc ‖M‖ * (‖b₁‖ * ‖a₁ - a₂‖ + ‖a₂‖ * ‖b₁ - b₂‖)
        ≤ ‖M‖ * (Rb * ‖x₁ - x₂‖ + Ra * ‖x₁ - x₂‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg M)
          · exact mul_le_mul hb₁ hda (norm_nonneg _) ((norm_nonneg _).trans hb₁)
          · exact mul_le_mul ha₂ hdb (norm_nonneg _) ((norm_nonneg _).trans ha₂)
      _ = ‖M‖ * (Rb + Ra) * ‖x₁ - x₂‖ := by ring
  have h1_le : ‖frozenField1 QStar HStar K a ω k x₁ h zeta -
      frozenField1 QStar HStar K a ω k x₂ h zeta‖ ≤ L₁ * ‖x₁ - x₂‖ := by
    let dmSum := demodVec a ω h k + demodDiff a ω h k
    let KHK := Kᵀ * HStar * K
    let HsumK := (HStar + deltaHessian HStar a ω h k + deltaHessianDiff HStar a ω h k) * K
    let t1 := ((1 / (2 * h) : ℝ) * (WithLp.ofLp v₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₁ -
      WithLp.ofLp v₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₂)) • demodDiff a ω h k
    let t2 := ((h / 2 : ℝ) * (WithLp.ofLp u₁ ⬝ᵥ KHK *ᵥ WithLp.ofLp u₁ -
      WithLp.ofLp u₂ ⬝ᵥ KHK *ᵥ WithLp.ofLp u₂)) • dmSum
    let t3 := ((h / 2 : ℝ) * (WithLp.ofLp e₁ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₁ -
      WithLp.ofLp e₂ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₂)) • dmSum
    let t4 := (h * (WithLp.ofLp u₁ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₁ -
      WithLp.ofLp u₂ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₂)) • dmSum
    let t5 := (WithLp.ofLp v₁ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp u₁ -
      WithLp.ofLp v₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp u₂) • dmSum
    let t6 := (WithLp.ofLp v₁ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp e₁ -
      WithLp.ofLp v₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp e₂) • dmSum
    let t7 :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 / h : ℝ) • deltaHessianDiff HStar a ω h k) (v₁ - v₂)
    let t8 := Matrix.toEuclideanCLM (𝕜 := ℝ) HsumK (u₁ - u₂)
    let t9 := Matrix.toEuclideanCLM (𝕜 := ℝ) HsumK (e₁ - e₂)
    have hsplit : frozenField1 QStar HStar K a ω k x₁ h zeta -
        frozenField1 QStar HStar K a ω k x₂ h zeta =
        t1 + t2 + t3 + t4 - t5 - t6 + t7 - t8 - t9 := by
      simp only [frozenField1_def]
      dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, dmSum, KHK, HsumK, e₁, e₂]
      dsimp only [u₁, v₁, u₂, v₂]
      simp only [smul_apply, map_sub, map_smul, mul_sub, sub_smul]
      abel
    have ht1 : ‖t1‖ ≤ ‖HStar‖ * (2 * r) * Cddiff * ‖x₁ - x₂‖ := by
      have heq : t1 = (WithLp.ofLp v₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₁ -
          WithLp.ofLp v₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₂) •
          ((1 / (2 * h) : ℝ) • demodDiff a ω h k) := by
        dsimp only [t1]; rw [smul_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_eq_abs]
      have hq := hquad_bd HStar v₁ v₂ v₁ v₂ hv₂ hv₁ hdv hdv
      calc |WithLp.ofLp v₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₁ -
            WithLp.ofLp v₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₂| *
            ‖(1 / (2 * h) : ℝ) • demodDiff a ω h k‖
          ≤ (‖HStar‖ * (r + r) * ‖x₁ - x₂‖) * Cddiff :=
            mul_le_mul hq hddiff (norm_nonneg _) (by positivity)
        _ = ‖HStar‖ * (2 * r) * Cddiff * ‖x₁ - x₂‖ := by ring
    have ht2 : ‖t2‖ ≤ (h₀ / 2) * ‖KHK‖ * (2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by
      dsimp only [t2]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hh.1 two_pos)]
      have hq := hquad_bd KHK u₁ u₂ u₁ u₂ hu₂ hu₁ hdu hdu
      calc (h / 2) * |WithLp.ofLp u₁ ⬝ᵥ KHK *ᵥ WithLp.ofLp u₁ -
            WithLp.ofLp u₂ ⬝ᵥ KHK *ᵥ WithLp.ofLp u₂| * ‖dmSum‖
          ≤ (h₀ / 2) * (‖KHK‖ * (r + r) * ‖x₁ - x₂‖) * (3 * mNorm) := by gcongr; exact hh.2
        _ = (h₀ / 2) * ‖KHK‖ * (2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by ring
    have ht3 : ‖t3‖ ≤
        (h₀ / 2) * ‖KHK‖ * (2 * (‖zeta‖ + r)) * (3 * mNorm) * ‖x₁ - x₂‖ := by
      dsimp only [t3]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hh.1 two_pos)]
      have hq := hquad_bd KHK e₁ e₂ e₁ e₂ he₂ he₁ hde hde
      calc (h / 2) * |WithLp.ofLp e₁ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₁ -
            WithLp.ofLp e₂ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₂| * ‖dmSum‖
          ≤ (h₀ / 2) * (‖KHK‖ * ((‖zeta‖ + r) + (‖zeta‖ + r)) * ‖x₁ - x₂‖) *
              (3 * mNorm) := by gcongr; exact hh.2
        _ = (h₀ / 2) * ‖KHK‖ * (2 * (‖zeta‖ + r)) * (3 * mNorm) * ‖x₁ - x₂‖ := by ring
    have ht4 : ‖t4‖ ≤ h₀ * ‖KHK‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by
      dsimp only [t4]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh.1]
      have hq := hquad_bd KHK u₁ u₂ e₁ e₂ hu₂ he₁ hdu hde
      calc h * |WithLp.ofLp u₁ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₁ -
            WithLp.ofLp u₂ ⬝ᵥ KHK *ᵥ WithLp.ofLp e₂| * ‖dmSum‖
          ≤ h₀ * (‖KHK‖ * ((‖zeta‖ + r) + r) * ‖x₁ - x₂‖) * (3 * mNorm) := by
            gcongr; exact hh.2
        _ = h₀ * ‖KHK‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by ring
    have ht5 : ‖t5‖ ≤ ‖HStar * K‖ * (2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by
      dsimp only [t5]; rw [norm_smul, Real.norm_eq_abs]
      have hq := hquad_bd (HStar * K) v₁ v₂ u₁ u₂ hv₂ hu₁ hdv hdu
      calc |WithLp.ofLp v₁ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp u₁ -
            WithLp.ofLp v₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp u₂| * ‖dmSum‖
          ≤ (‖HStar * K‖ * (r + r) * ‖x₁ - x₂‖) * (3 * mNorm) := by gcongr
        _ = ‖HStar * K‖ * (2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by ring
    have ht6 : ‖t6‖ ≤ ‖HStar * K‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by
      dsimp only [t6]; rw [norm_smul, Real.norm_eq_abs]
      have hq := hquad_bd (HStar * K) v₁ v₂ e₁ e₂ hv₂ he₁ hdv hde
      calc |WithLp.ofLp v₁ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp e₁ -
            WithLp.ofLp v₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp e₂| * ‖dmSum‖
          ≤ (‖HStar * K‖ * ((‖zeta‖ + r) + r) * ‖x₁ - x₂‖) * (3 * mNorm) := by gcongr
        _ = ‖HStar * K‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ := by ring
    have ht7 : ‖t7‖ ≤ CdHDiff * ‖x₁ - x₂‖ :=
      (norm_toEuclideanCLM_le _ _).trans (mul_le_mul hdH_inv hdv (norm_nonneg _) (by positivity))
    have ht8 : ‖t8‖ ≤ (‖HStar‖ + 3 * CdH) * ‖K‖ * ‖x₁ - x₂‖ :=
      (norm_toEuclideanCLM_le _ _).trans (mul_le_mul hMsum_le hdu (norm_nonneg _) (by positivity))
    have ht9 : ‖t9‖ ≤ (‖HStar‖ + 3 * CdH) * ‖K‖ * ‖x₁ - x₂‖ :=
      (norm_toEuclideanCLM_le _ _).trans (mul_le_mul hMsum_le hde (norm_nonneg _) (by positivity))
    rw [hsplit]
    have htri := (norm_sub_le _ t9).trans (add_le_add ((norm_sub_le _ t8).trans (add_le_add
      ((norm_add_le _ t7).trans (add_le_add ((norm_sub_le _ t6).trans (add_le_add
      ((norm_sub_le _ t5).trans (add_le_add ((norm_add_le _ t4).trans (add_le_add
      ((norm_add_le _ t3).trans (add_le_add (norm_add_le t1 t2) le_rfl)) le_rfl)) le_rfl))
      le_rfl)) le_rfl)) le_rfl)) le_rfl)
    refine htri.trans ?_
    calc ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ + ‖t6‖ + ‖t7‖ + ‖t8‖ + ‖t9‖
        ≤ ‖HStar‖ * (2 * r) * Cddiff * ‖x₁ - x₂‖ +
            (h₀ / 2) * ‖KHK‖ * (2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ +
            (h₀ / 2) * ‖KHK‖ * (2 * (‖zeta‖ + r)) * (3 * mNorm) * ‖x₁ - x₂‖ +
            h₀ * ‖KHK‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ +
            ‖HStar * K‖ * (2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ +
            ‖HStar * K‖ * (‖zeta‖ + 2 * r) * (3 * mNorm) * ‖x₁ - x₂‖ +
            CdHDiff * ‖x₁ - x₂‖ + (‖HStar‖ + 3 * CdH) * ‖K‖ * ‖x₁ - x₂‖ +
            (‖HStar‖ + 3 * CdH) * ‖K‖ * ‖x₁ - x₂‖ := by linarith
      _ = L₁ * ‖x₁ - x₂‖ := by dsimp only [L₁, KHK]; ring
  have h2_le : ‖frozenField2 QStar HStar K a ω k x₁ h zeta -
      frozenField2 QStar HStar K a ω k x₂ h zeta‖ ≤ L₂ * ‖x₁ - x₂‖ := by
    let s1 := ((1 / 2 : ℝ) * (WithLp.ofLp v₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₁ -
      WithLp.ofLp v₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₂)) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k)
    let s2 := Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω h k)) (v₁ - v₂)
    let s3 := Matrix.toEuclideanCLM (𝕜 := ℝ) K (e₁ - e₂)
    have hsplit : frozenField2 QStar HStar K a ω k x₁ h zeta -
        frozenField2 QStar HStar K a ω k x₂ h zeta = -s1 - s2 - s3 := by
      simp only [frozenField2_def]
      dsimp only [s1, s2, s3, e₁, e₂]
      dsimp only [u₁, v₁, u₂, v₂]
      simp only [map_sub, mul_sub, sub_smul, neg_smul]
      abel
    have hs1 : ‖s1‖ ≤ (1 / 2 : ℝ) * ‖HStar‖ * (2 * r) * (‖K‖ * mNorm) * ‖x₁ - x₂‖ := by
      dsimp only [s1]; rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hq := hquad_bd HStar v₁ v₂ v₁ v₂ hv₂ hv₁ hdv hdv
      have hKm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k)‖ ≤ ‖K‖ * mNorm :=
        (norm_toEuclideanCLM_le K _).trans (mul_le_mul_of_nonneg_left hdm (norm_nonneg _))
      calc (1 / 2 : ℝ) * |WithLp.ofLp v₁ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₁ -
            WithLp.ofLp v₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp v₂| *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k)‖
          ≤ (1 / 2 : ℝ) * (‖HStar‖ * (r + r) * ‖x₁ - x₂‖) * (‖K‖ * mNorm) := by gcongr
        _ = (1 / 2 : ℝ) * ‖HStar‖ * (2 * r) * (‖K‖ * mNorm) * ‖x₁ - x₂‖ := by ring
    have hs2 : ‖s2‖ ≤ ‖K‖ * (‖HStar‖ + CdH) * ‖x₁ - x₂‖ :=
      (norm_toEuclideanCLM_le _ _).trans (mul_le_mul hKH_le hdv (norm_nonneg _) (by positivity))
    have hs3 : ‖s3‖ ≤ ‖K‖ * ‖x₁ - x₂‖ :=
      (norm_toEuclideanCLM_le _ _).trans (mul_le_mul_of_nonneg_left hde (norm_nonneg _))
    rw [hsplit]
    have htri := (norm_sub_le _ s3).trans (add_le_add ((norm_sub_le (-s1) s2).trans
      (add_le_add (by rw [norm_neg]) le_rfl)) le_rfl)
    refine htri.trans ?_
    calc ‖s1‖ + ‖s2‖ + ‖s3‖
        ≤ (1 / 2 : ℝ) * ‖HStar‖ * (2 * r) * (‖K‖ * mNorm) * ‖x₁ - x₂‖ +
            ‖K‖ * (‖HStar‖ + CdH) * ‖x₁ - x₂‖ + ‖K‖ * ‖x₁ - x₂‖ := by linarith
      _ = L₂ * ‖x₁ - x₂‖ := by dsimp only [L₂]; ring
  have hprod : ‖frozenField QStar HStar K a ω k x₁ h zeta -
      frozenField QStar HStar K a ω k x₂ h zeta‖ ≤
      ‖frozenField1 QStar HStar K a ω k x₁ h zeta -
        frozenField1 QStar HStar K a ω k x₂ h zeta‖ +
      ‖frozenField2 QStar HStar K a ω k x₁ h zeta -
        frozenField2 QStar HStar K a ω k x₂ h zeta‖ := by
    let d1 := frozenField1 QStar HStar K a ω k x₁ h zeta -
      frozenField1 QStar HStar K a ω k x₂ h zeta
    let d2 := frozenField2 QStar HStar K a ω k x₁ h zeta -
      frozenField2 QStar HStar K a ω k x₂ h zeta
    have hsq : ‖frozenField QStar HStar K a ω k x₁ h zeta -
        frozenField QStar HStar K a ω k x₂ h zeta‖ ^ 2 ≤ (‖d1‖ + ‖d2‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd, frozenField_fst, frozenField_snd]
      change ‖d1‖ ^ 2 + ‖d2‖ ^ 2 ≤ (‖d1‖ + ‖d2‖) ^ 2
      nlinarith [norm_nonneg d1, norm_nonneg d2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc ‖frozenField QStar HStar K a ω k x₁ h zeta - frozenField QStar HStar K a ω k x₂ h zeta‖
      ≤ L₁ * ‖x₁ - x₂‖ + L₂ * ‖x₁ - x₂‖ := hprod.trans (add_le_add h1_le h2_le)
    _ = (L₁ + L₂) * ‖x₁ - x₂‖ := by ring

/-- Refutation of Appendix B `lem:A(ii)`'s step-size Lipschitz condition `(A2)`
(`TAC2026ROKA_v1.tex:982, 1039`): on the `n = 1` plant (`Q* = 0`, `H* = !![1]`, `K = !![1]`,
`a = ![1]`, `ω = ![1]`, `σ = 0.8`, `α = 1.70`) initialized at `θ̃[0] = 0` (`x = 0`, `ζ₀ = 0`),
for every `h₀ > 0`, `r ≥ 0`, and `l₂ : ℝ`, choosing `h₁ = π / (2 M)` and
`h₂ = π / M ≤ min h₀ 0.15` satisfies ALL standing Assumptions 1-2 (including Stein pairs and
`alphaLowerBound < α`) while yielding
`1 ≤ ‖frozenField ... M 0 h₁ 0 - frozenField ... M 0 h₂ 0‖` above both `l₂ |h₁ - h₂| ‖0‖`
and the affine relaxation `l₂ |h₁ - h₂| (1 + ‖0‖)`. -/
theorem lemA_ii_not_lipschitz_h :
    ((!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧ (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (∀ i, (![1] : Fin 1 → ℝ) i ≠ 0) ∧ IsNonResonantFreq (![1] : Fin 1 → ℝ) ∧
      (0 : ℝ) < 0.8 ∧ (0.8 : ℝ) < 1 ∧ (0 : ℝ) < 1.70) ∧
    (∀ h₀ > 0, ∀ r ≥ 0, ∀ l₂ : ℝ, ∃ h₁ ∈ Set.Ioc (0 : ℝ) h₀, ∃ h₂ ∈ Set.Ioc (0 : ℝ) h₀,
      ∃ k : ℕ, 0 < k ∧
        (∀ i, (![1] : Fin 1 → ℝ) i * h₁ < Real.pi) ∧
        (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
        (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
        (∃ P₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₁ : Q₁.PosDef, P₁.PosDef ∧
          Matrix.steinLinearMap (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₁ = Q₁ ∧
          alphaLowerBound !![1] !![1] P₁ Q₁ hQ₁ h₁ < (1.70 : ℝ)) ∧
        (∀ i, (![1] : Fin 1 → ℝ) i * h₂ < Real.pi) ∧
        (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
        (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
        (∃ P₂ Q₂ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₂ : Q₂.PosDef, P₂.PosDef ∧
          Matrix.steinLinearMap (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₂ = Q₂ ∧
          alphaLowerBound !![1] !![1] P₂ Q₂ hQ₂ h₂ < (1.70 : ℝ)) ∧
        etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₁ 0.8 1.70 0 0 = 0 ∧
        etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₁ 0.8 1.70 0 0 = 0 ∧
        etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₂ 0.8 1.70 0 0 = 0 ∧
        etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₂ 0.8 1.70 0 0 = 0 ∧
        (0 : AugState 1) ∈ Metric.closedBall (0 : AugState 1) r ∧
        1 ≤ ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₁ 0 -
          frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₂ 0‖ ∧
        l₂ * |h₁ - h₂| * ‖(0 : AugState 1)‖ <
          ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₁ 0 -
            frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₂ 0‖ ∧
        l₂ * |h₁ - h₂| * (1 + ‖(0 : AugState 1)‖) <
          ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₁ 0 -
            frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₂ 0‖) ∧
    (∀ r : ℝ, 0 ≤ r → ¬ ∃ h₀ > 0, ∃ l₂ : ℝ, ∀ h₁ ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ h₂ ∈ Set.Ioc (0 : ℝ) h₀,
        ((∃ P₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₁ : Q₁.PosDef, P₁.PosDef ∧
          Matrix.steinLinearMap (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₁ = Q₁ ∧
          alphaLowerBound !![1] !![1] P₁ Q₁ hQ₁ h₁ < (1.70 : ℝ)) ∧
        (∃ P₂ Q₂ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₂ : Q₂.PosDef, P₂.PosDef ∧
          Matrix.steinLinearMap (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₂ = Q₂ ∧
          alphaLowerBound !![1] !![1] P₂ Q₂ hQ₂ h₂ < (1.70 : ℝ))) →
        ∀ k : ℕ, ∀ x ∈ Metric.closedBall (0 : AugState 1) r,
          ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) x h₁ 0 -
            frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) x h₂ 0‖ ≤ l₂ * |h₁ - h₂| * ‖x‖) ∧
    (∀ r : ℝ, 0 ≤ r → ¬ ∃ h₀ > 0, ∃ l₂ : ℝ, ∀ h₁ ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ h₂ ∈ Set.Ioc (0 : ℝ) h₀,
        ((∃ P₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₁ : Q₁.PosDef, P₁.PosDef ∧
          Matrix.steinLinearMap (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₁ = Q₁ ∧
          alphaLowerBound !![1] !![1] P₁ Q₁ hQ₁ h₁ < (1.70 : ℝ)) ∧
        (∃ P₂ Q₂ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₂ : Q₂.PosDef, P₂.PosDef ∧
          Matrix.steinLinearMap (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₂ = Q₂ ∧
          alphaLowerBound !![1] !![1] P₂ Q₂ hQ₂ h₂ < (1.70 : ℝ))) →
        ∀ k : ℕ, ∀ x ∈ Metric.closedBall (0 : AugState 1) r,
          ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) x h₁ 0 -
            frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) x h₂ 0‖ ≤
              l₂ * |h₁ - h₂| * (1 + ‖x‖)) := by
  have ha : ∀ i, (![1] : Fin 1 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i; norm_num
  have hpart1 :
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧ (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
        (∀ i, (![1] : Fin 1 → ℝ) i ≠ 0) ∧ IsNonResonantFreq (![1] : Fin 1 → ℝ) ∧
        (0 : ℝ) < 0.8 ∧ (0.8 : ℝ) < 1 ∧ (0 : ℝ) < 1.70 :=
    ⟨fin1_posDef one_pos, fin1_posDef one_pos, ha, fin1_isNonResonantFreq_one,
      by norm_num, by norm_num, by norm_num⟩
  have hpart2 :
      ∀ h₀ > 0, ∀ r ≥ 0, ∀ l₂ : ℝ, ∃ h₁ ∈ Set.Ioc (0 : ℝ) h₀, ∃ h₂ ∈ Set.Ioc (0 : ℝ) h₀,
        ∃ k : ℕ, 0 < k ∧
          (∀ i, (![1] : Fin 1 → ℝ) i * h₁ < Real.pi) ∧
          (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
          (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
          (∃ P₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₁ : Q₁.PosDef, P₁.PosDef ∧
            Matrix.steinLinearMap (1 - h₁ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₁ =
              Q₁ ∧
            alphaLowerBound !![1] !![1] P₁ Q₁ hQ₁ h₁ < (1.70 : ℝ)) ∧
          (∀ i, (![1] : Fin 1 → ℝ) i * h₂ < Real.pi) ∧
          (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
          (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])).IsSchurStable ∧
          (∃ P₂ Q₂ : Matrix (Fin 1) (Fin 1) ℝ, ∃ hQ₂ : Q₂.PosDef, P₂.PosDef ∧
            Matrix.steinLinearMap (1 - h₂ • ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * !![1])) P₂ =
              Q₂ ∧
            alphaLowerBound !![1] !![1] P₂ Q₂ hQ₂ h₂ < (1.70 : ℝ)) ∧
          etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₁ 0.8 1.70 0 0 = 0 ∧
          etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₁ 0.8 1.70 0 0 = 0 ∧
          etAugState (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₂ 0.8 1.70 0 0 = 0 ∧
          etHeldGrad (0 : ℝ) !![1] !![1] 0 ![1] ![1] h₂ 0.8 1.70 0 0 = 0 ∧
          (0 : AugState 1) ∈ Metric.closedBall (0 : AugState 1) r ∧
          1 ≤ ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₁ 0 -
            frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₂ 0‖ ∧
          l₂ * |h₁ - h₂| * ‖(0 : AugState 1)‖ <
            ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₁ 0 -
              frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₂ 0‖ ∧
          l₂ * |h₁ - h₂| * (1 + ‖(0 : AugState 1)‖) <
            ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₁ 0 -
              frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (k : ℤ) 0 h₂ 0‖ := by
    intro h₀ hh₀ r hr l₂
    set B := min h₀ 0.15
    have hB_pos : 0 < B := lt_min hh₀ (by norm_num)
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (Real.pi / B) (max l₂ 0 * Real.pi / 2) + 1)
    have hM_pi : Real.pi / B < M :=
      by linarith [le_max_left (Real.pi / B) (max l₂ 0 * Real.pi / 2)]
    have hM_l2 : max l₂ 0 * Real.pi / 2 < M :=
      by linarith [le_max_right (Real.pi / B) (max l₂ 0 * Real.pi / 2)]
    have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (div_pos Real.pi_pos hB_pos) hM_pi.le
    have hM_nat : 0 < M := by exact_mod_cast hM_pos
    let h₁ : ℝ := Real.pi / (2 * (M : ℝ))
    let h₂ : ℝ := Real.pi / (M : ℝ)
    have hh₁_pos : 0 < h₁ := by positivity [Real.pi_pos]
    have hh₂_pos : 0 < h₂ := by positivity [Real.pi_pos]
    have hh₂_le_B : h₂ ≤ B := (div_le_iff₀ hM_pos).mpr
      ((div_lt_iff₀ hB_pos).mp hM_pi |>.le.trans_eq (mul_comm _ _))
    have hh₁_le_h₂ : h₁ ≤ h₂ :=
      div_le_div_of_nonneg_left Real.pi_pos.le hM_pos (by linarith)
    have hh₂_le_h₀ : h₂ ≤ h₀ := hh₂_le_B.trans (min_le_left _ _)
    have hh₂_le_15 : h₂ ≤ 0.15 := hh₂_le_B.trans (min_le_right _ _)
    have hh₁_le_h₀ : h₁ ≤ h₀ := hh₁_le_h₂.trans hh₂_le_h₀
    have hh₁_le_15 : h₁ ≤ 0.15 := hh₁_le_h₂.trans hh₂_le_15
    obtain ⟨hQ₁, hP₁, hlt₁, hsch1₁, _, hst₁, hα₁⟩ := fin1_stein_witness hh₁_pos hh₁_le_15
    obtain ⟨hQ₂, hP₂, hlt₂, hsch1₂, _, hst₂, hα₂⟩ := fin1_stein_witness hh₂_pos hh₂_le_15
    obtain ⟨haug₁, hheld₁⟩ := fin1_init_zero h₁ 0.8 1.70
    obtain ⟨haug₂, hheld₂⟩ := fin1_init_zero h₂ 0.8 1.70
    have hsnd₁ :
        (frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₁ 0).snd 0 = -1 := by
      rw [frozenField_fin1_zero_snd, Int.cast_natCast]
      have harg : h₁ * (M : ℝ) = Real.pi / 2 := by dsimp only [h₁]; field_simp [hM_pos.ne']
      rw [harg, Real.sin_pi_div_two]; norm_num
    have hsnd₂ :
        (frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₂ 0).snd 0 = 0 := by
      rw [frozenField_fin1_zero_snd, Int.cast_natCast]
      have harg : h₂ * (M : ℝ) = Real.pi := by dsimp only [h₂]; field_simp [hM_pos.ne']
      rw [harg, Real.sin_pi]; norm_num
    have hge1 : 1 ≤ ‖frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₁ 0 -
        frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₂ 0‖ := by
      have h1 : (1 : ℝ) =
          ‖(frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₁ 0 -
            frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₂ 0).snd 0‖ := by
        rw [WithLp.sub_snd, PiLp.sub_apply]
        change 1 = |(frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₁ 0).snd 0 -
          (frozenField (0 : ℝ) !![1] !![1] ![1] ![1] (M : ℤ) 0 h₂ 0).snd 0|
        rw [hsnd₁, hsnd₂]; norm_num
      exact h1.trans_le ((PiLp.norm_apply_le _ 0).trans (WithLp.norm_snd_le _ _))
    have hdiff_abs : |h₁ - h₂| = Real.pi / (2 * (M : ℝ)) := by
      have hsub : h₁ - h₂ = -(Real.pi / (2 * (M : ℝ))) := by
        dsimp only [h₁, h₂]; field_simp [hM_pos.ne']; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
    have hl₂_lt : l₂ * |h₁ - h₂| * (1 + ‖(0 : AugState 1)‖) < 1 := by
      rw [norm_zero, add_zero, mul_one, hdiff_abs]
      have hmul_le : l₂ * (Real.pi / (2 * (M : ℝ))) ≤
          max l₂ 0 * (Real.pi / (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [Real.pi_pos])
      have hdiv_lt : max l₂ 0 * (Real.pi / (2 * (M : ℝ))) < 1 := by
        rw [show max l₂ 0 * (Real.pi / (2 * (M : ℝ))) = (max l₂ 0 * Real.pi / 2) / (M : ℝ) by
          ring, div_lt_one hM_pos]
        exact hM_l2
      exact hmul_le.trans_lt hdiv_lt
    have hzero_lt : l₂ * |h₁ - h₂| * ‖(0 : AugState 1)‖ < 1 := by simp
    exact ⟨h₁, ⟨hh₁_pos, hh₁_le_h₀⟩, h₂, ⟨hh₂_pos, hh₂_le_h₀⟩, M, hM_nat,
      hlt₁, hsch1₁, hsch1₁, ⟨!![1], !![h₁ * (2 - h₁)], hQ₁, hP₁, hst₁, hα₁⟩,
      hlt₂, hsch1₂, hsch1₂, ⟨!![1], !![h₂ * (2 - h₂)], hQ₂, hP₂, hst₂, hα₂⟩,
      haug₁, hheld₁, haug₂, hheld₂, Metric.mem_closedBall_self hr, hge1,
      hzero_lt.trans_le hge1, hl₂_lt.trans_le hge1⟩
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · rintro r hr ⟨h₀, hh₀, l₂, hbd⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, k, _, _, _, _, hL₁, _, _, _, hL₂, _, _, _, _, hx0, _, hlt, _⟩ :=
      hpart2 h₀ hh₀ r hr l₂
    exact hlt.not_ge (hbd h₁ hh₁ h₂ hh₂ ⟨hL₁, hL₂⟩ k 0 hx0)
  · rintro r hr ⟨h₀, hh₀, l₂, hbd⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, k, _, _, _, _, hL₁, _, _, _, hL₂, _, _, _, _, hx0, _, _, hlt⟩ :=
      hpart2 h₀ hh₀ r hr l₂
    exact hlt.not_ge (hbd h₁ hh₁ h₂ hh₂ ⟨hL₁, hL₂⟩ k 0 hx0)

end RefutedLemmaAii

end Papers.arxiv_2607_25223
