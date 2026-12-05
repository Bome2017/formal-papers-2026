module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2607_14940.Model

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Order.Compact

/-!
# Counterexamples for Statement Discrepancies (`arXiv:2607.14940v1`)

Self-contained counterexamples proved under standard Lean axioms on the sequential Ising
trajectory, Dobrushin comparison, and finite-probability carriers of `Papers.«arxiv-2607.14940»`
and `PaperLib`, satisfying all standing and local assumptions of Paschalidis, Daskalakis, and
Shah (`arXiv:2607.14940v1`).

## Main declarations

- `erratum_eq1_missing_half_factor`
- `erratum_lemma19_transposed_resolvent_counterexample`
- `erratum_lemma12_missing_prefactor`, `erratum_lemma13_missing_prefactor`
- `erratum_lemma17_peeling_J_le_one`, `erratum_lemma17_peeling_zero_floor`
- `erratum_T_eq_one_unidentifiable`

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

1. `\label{eq:model}` (Eq. (1)) vs `\label{eq:score}` (Eq. (12), missing `1/2` factor on
   ordered-pair interaction): `erratum_eq1_missing_half_factor`.
2. `\label{lem:foll_comp_thm}` (Lemma 19, transposed resolvent-vector product `(b D)_i` vs
   `(D b)_i`): `erratum_lemma19_transposed_resolvent_counterexample`.
3. `\label{lem:ising_model_conc}` (Lemma 12) and `\label{lem:quadr_conc}` (Lemma 13, missing
   multiplicative tail prefactor `C ≥ 2`): `erratum_lemma12_missing_prefactor`,
   `erratum_lemma13_missing_prefactor`.
4. `\label{lem:martingale_mgf_peeling}` (Lemma 17, missing variance floor and additive slice
   constant): `erratum_lemma17_peeling_J_le_one`, `erratum_lemma17_peeling_zero_floor`.
5. `\label{lem:ext_field_identifiability}` (Lemma 7) and `\label{thm:param_est}` (Theorem 1,
   single-step `T = 1` non-identifiability under conditioned initial state `x^{(0)}` at `k = 1`):
   `erratum_T_eq_one_unidentifiable`.
-/

public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 0. Shared hyperbolic, Ising-expectation, and Markov-factorization helpers -/

section SharedHelpers

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have hden1 : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'
  have hden2 : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  have hprod : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  rw [one_sub_div hden2, div_eq_div_iff hden1 hden2]
  linear_combination -2 * hprod

private lemma tanh_strictMono : StrictMono Real.tanh := fun a b hab ↦ by
  rw [tanh_eq_one_sub_two_div a, tanh_eq_one_sub_two_div b]
  have hexp : Real.exp (2 * a) + 1 < Real.exp (2 * b) + 1 := by
    linarith [Real.exp_lt_exp.mpr (by linarith : 2 * a < 2 * b)]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) hexp]

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [tanh_eq_one_sub_two_div]; linarith [show (0 : ℝ) < 2 / (Real.exp (2 * x) + 1) by positivity]

private lemma tanh_mul_isingSpin (c : ℝ) (b : Bool) :
    Real.tanh (c * isingSpin b) = Real.tanh c * isingSpin b := by
  cases b <;> simp [isingSpin_true, isingSpin_false, Real.tanh_neg]

private lemma nine_fourths_le_exp_one : (9 / 4 : ℝ) ≤ Real.exp 1 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (9 / 4 : ℝ) ≤ Real.exp (1 / 2) * Real.exp (1 / 2) := by nlinarith
  rwa [← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h2

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by nlinarith [Real.exp_pos (1 / 4 : ℝ)]) 4
  rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num] at h4
  linarith [show (4 / 3 : ℝ) ^ 4 < 4 by norm_num]

private lemma isingGibbsVec_expect_mul_spin {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (h : V → ℝ) (i : V) (hdiag : J i i = 0)
    (g : (V → Bool) → ℝ) (hg : ∀ σ u, g (Function.update σ i u) = g σ) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ * (g σ * isingSpin (σ i)) =
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ * (g σ * Real.tanh (isingLocalField J h i σ)) := by
  set μ := isingGibbsVec 1 J h
  let f : (V → Bool) → ℝ := fun σ ↦ g σ * isingSpin (σ i)
  have hstat : μ ᵥ* heatBathSite μ i = μ :=
    (isReversibleMeasure_heatBathSite μ i).isStationaryMeasure
      (isStochasticMatrix_heatBathSite (isingGibbsVec_pos 1 J h) i)
  have hproj : ∑ σ : V → Bool, μ σ * f σ = ∑ σ : V → Bool, μ σ * (heatBathSite μ i *ᵥ f) σ := by
    simpa only [dotProduct, hstat] using (Matrix.dotProduct_mulVec μ (heatBathSite μ i) f).symm
  rw [hproj]; refine Finset.sum_congr rfl fun σ _ ↦ congrArg (μ σ * ·) ?_
  rw [heatBathSite_mulVec, show ∑ u : Bool, siteCondDist μ i σ u * f (Function.update σ i u) =
      g σ * ∑ u : Bool, siteCondDist μ i σ u * isingSpin u by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
      dsimp only [f]; rw [hg σ u, Function.update_self]; ring,
    ising_cond_expect_spin_eq_tanh hJ_symm hdiag h σ]

private def swapMat2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else c

private lemma swapMat2_symm (c : ℝ) : (swapMat2 c).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, swapMat2, Matrix.of_apply, eq_comm]

private lemma swapMat2_diag (c : ℝ) (i : Fin 2) : swapMat2 c i i = 0 := by simp [swapMat2]

private lemma swapMat2_infNorm_one : matrixInfNorm (swapMat2 1) = 1 := by
  rw [matrixInfNorm_def]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have hrow (i : Fin 2) : ∑ j : Fin 2, |swapMat2 1 i j| = 1 := by
    fin_cases i <;> simp [Fin.sum_univ_two, swapMat2]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hrow i).le)
    ((hrow 0).symm.le.trans (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j, |swapMat2 1 i j|) (mem_univ 0)))

private lemma eq_zero_of_rank_le_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : A.rank ≤ 0) : A = 0 := by
  have hbot : LinearMap.range A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
  ext i t
  have hmem : A.mulVecLin (Pi.single t 1) ∈ (⊥ : Submodule ℝ (Fin m → ℝ)) :=
    hbot ▸ LinearMap.mem_range_self A.mulVecLin (Pi.single t 1)
  rw [Submodule.mem_bot] at hmem
  have hzero := congrFun hmem i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hzero

private lemma hasExcitableInterventions_zero_rank {N T : ℕ} {B : ℝ} {θStar : ModelParam N T}
    (hA0 : θStar.latents = 0) (z : Fin T → Fin N → Bool) :
    HasExcitableInterventions 0 B 0 θStar z := by
  rw [hasExcitableInterventions_iff]; intro θ hθ; rw [mem_paramSpace_iff] at hθ
  rw [eq_zero_of_rank_le_zero hθ.2.2.2.2, hA0, sub_self, zero_add, matrixFrobSq_zero, zero_add,
    neg_zero, zero_mul, Real.exp_zero, one_mul, matrixFrobSq_def]
  simp only [Matrix.smul_apply, intervMatrix_apply, smul_eq_mul, mul_pow, isingSpin_sq, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma markovTrajProb_cons {T : ℕ} {S : Type*} (x0 s : S)
    (step : Fin (T + 1) → S → S → ℝ) (y : Fin T → S) :
    markovTrajProb x0 step (Fin.cons s y) =
      step 0 x0 s * markovTrajProb s (fun t ↦ step t.succ) y := by
  rw [markovTrajProb_def, markovTrajProb_def, Fin.prod_univ_succ, prevState_zero, Fin.cons_zero]
  refine congrArg (step 0 x0 s * ·) (Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [prevState_succ, Fin.cons_succ]
  cases T with
  | zero => exact t.elim0
  | succ T =>
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨k, rfl⟩
    · simp [prevState_def]
    · simp only [Fin.castSucc_succ, Fin.cons_succ, prevState_succ]

private lemma sum_markovTrajProb_first {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    (step : Fin (T + 1) → S → S → ℝ) (hsum : ∀ t s₁, ∑ s₂, step t s₁ s₂ = 1) (g : S → ℝ) :
    ∑ x : Fin (T + 1) → S, markovTrajProb x0 step x * g (x 0) = ∑ s : S, step 0 x0 s * g s := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (T + 1) ↦ S))]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.cons_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [markovTrajProb_cons, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [markovTrajProb_sum s (fun t ↦ step t.succ) (fun t ↦ hsum t.succ), one_mul]

private lemma sum_markovTrajProb_first_two {T : ℕ} {S : Type*} [Fintype S] (x0 : S)
    (step : Fin (T + 2) → S → S → ℝ) (hsum : ∀ t s₁, ∑ s₂, step t s₁ s₂ = 1)
    (g : S → S → ℝ) :
    ∑ x : Fin (T + 2) → S, markovTrajProb x0 step x * g (x 0) (x 1) =
      ∑ s₀ : S, step 0 x0 s₀ * ∑ s₁ : S, step 1 s₀ s₁ * g s₀ s₁ := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (T + 2) ↦ S))]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.cons_zero]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  have h1 (y : Fin (T + 1) → S) : (Fin.cons s₀ y : Fin (T + 2) → S) 1 = y 0 := rfl
  simp_rw [h1, markovTrajProb_cons, mul_assoc, ← Finset.mul_sum]
  exact congrArg (step 0 x0 s₀ * ·)
    (sum_markovTrajProb_first s₀ (fun t ↦ step t.succ) (fun t ↦ hsum t.succ) (g s₀))

end SharedHelpers

/-! ### 1. Erratum 1: Missing `1/2` factor in Eq. (1) vs Eq. (10) -/

section Erratum1

/-- Omitting the `1 / 2` factor on the ordered-pair interaction sum `∑_{i ≠ j} Γ_{i, j} x_i x_j`
doubles the effective spatial coupling: on an interacting `N = 2, T = 2` sequential Ising model
satisfying `HasLowRankLatent`, `HasBoundedInteraction`, and `HasExcitableInterventions`, the
Gibbs distribution `isingGibbsVec 1 ((2 * ξ*) • Γ) h` matches the unhalved ordered-pair Boltzmann
weight and satisfies Dobrushin uniqueness, yet its single-site conditional spin expectation
differs from `tanh(ξ* (Γ x)_i + h_i)` and the conditional expectation of `scoreTerm` is
nonzero. -/
theorem erratum_eq1_missing_half_factor :
    ∃ (Γ : Matrix (Fin 2) (Fin 2) ℝ) (θStar θ : ModelParam 2 2)
      (z : Fin 2 → Fin 2 → Bool) (xPrev : Fin 2 → Bool),
      HasLowRankLatent 1 θStar ∧ HasBoundedInteraction Γ θStar 1 ∧
      HasExcitableInterventions 1 1 3 θStar z ∧ θ ∈ paramSpace 2 2 1 1 ∧
      let μ_noHalf := isingGibbsVec 1 ((2 * θStar.xi) • Γ) (extField θStar z 0 xPrev)
      SatisfiesDobrushinUniqueness μ_noHalf ∧
      (∀ σ : Fin 2 → Bool,
        isingBoltzmannWeight 1 ((2 * θStar.xi) • Γ) (extField θStar z 0 xPrev) σ =
          Real.exp ((∑ i : Fin 2, extField θStar z 0 xPrev i * isingSpin (σ i)) +
            θStar.xi * ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (· ≠ i),
              Γ i j * isingSpin (σ i) * isingSpin (σ j))) ∧
      (∑ u : Bool, siteCondDist μ_noHalf 0 (fun _ ↦ true) u * isingSpin u) ≠
        Real.tanh (siteLocalField Γ θStar z 0 xPrev (fun _ ↦ true) 0) ∧
      (∑ xCurr : Fin 2 → Bool, μ_noHalf xCurr * scoreTerm Γ θStar θ z 0 xPrev xCurr) ≠ 0 := by
  let Γ := swapMat2 1
  let θStar : ModelParam 2 2 := ⟨0, 0, 1 / 4, 0⟩
  let θ : ModelParam 2 2 := ⟨0, 0, 1 / 2, 0⟩
  let z : Fin 2 → Fin 2 → Bool := fun t i ↦ !(decide (t = 1 ∧ i = 1))
  let xPrev : Fin 2 → Bool := fun _ ↦ true
  have hLow : HasLowRankLatent 1 θStar :=
    (hasLowRankLatent_iff_exists_factorization θStar).mpr ⟨0, 0, by simp [θStar]⟩
  have hBound : HasBoundedInteraction Γ θStar 1 := by
    rw [hasBoundedInteraction_iff]
    exact ⟨swapMat2_symm 1, swapMat2_diag 1, swapMat2_infNorm_one, le_rfl,
      by simp [θStar]; norm_num, fun _ _ ↦ by simp [θStar], by simp [θStar], by simp [θStar]⟩
  have hθ_mem : θ ∈ paramSpace 2 2 1 1 := by
    rw [mem_paramSpace_iff]
    exact ⟨fun _ _ ↦ by simp [θ], by simp [θ], by simp [θ]; norm_num, by simp [θ],
      (hasLowRankLatent_iff_exists_factorization θ).mpr ⟨0, 0, by simp [θ]⟩⟩
  have hExc : HasExcitableInterventions 1 1 3 θStar z := by
    rw [hasExcitableInterventions_iff]; intro θ' hθ'; rw [mem_paramSpace_iff] at hθ'
    set Δ := θ'.latents - θStar.latents; set γ := θ'.beta - θStar.beta
    set Z := intervMatrix z; set M := Δ + γ • Z
    have hker_ne : LinearMap.ker Δ.mulVecLin ≠ ⊥ := fun hbot ↦ by
      have hrn := LinearMap.finrank_range_add_finrank_ker Δ.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hbot, finrank_bot,
        ← Matrix.rank, show Δ = θ'.latents by simp [Δ, θStar]] at hrn
      have := hθ'.2.2.2.2; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hΔv : Δ *ᵥ v = 0 := by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv_mem
    set s := (v 0) ^ 2 + (v 1) ^ 2
    have hs_pos : 0 < s := by
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv_ne (funext fun j ↦ by fin_cases j <;> simp [hall])
      rcases hne with h0 | h1 <;>
        nlinarith [sq_pos_of_ne_zero (by assumption), sq_nonneg (v 0), sq_nonneg (v 1)]
    have hMv_le : ∑ i : Fin 2, ((M *ᵥ v) i) ^ 2 ≤ matrixFrobSq M * s := by
      rw [matrixFrobSq_def, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, s]
      nlinarith [sq_nonneg (M i 0 * v 1 - M i 1 * v 0)]
    have hMv_ge : 2 * γ ^ 2 * s ≤ ∑ i : Fin 2, ((M *ᵥ v) i) ^ 2 := by
      rw [show M *ᵥ v = γ • (Z *ᵥ v) by simp [M, Matrix.add_mulVec, hΔv, Matrix.smul_mulVec],
        Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Z,
        intervMatrix_apply, z]
      norm_num [isingSpin_true, isingSpin_false]; exact le_of_eq (by dsimp only [s]; ring)
    have hγ_le : 2 * γ ^ 2 ≤ matrixFrobSq M := by have := hMv_ge.trans hMv_le; nlinarith
    have hΔ_le : matrixFrobSq Δ ≤ 2 * matrixFrobSq M + 8 * γ ^ 2 := by
      rw [matrixFrobSq_def, matrixFrobSq_def]
      have hpt (i t : Fin 2) : (Δ i t) ^ 2 ≤ 2 * (M i t) ^ 2 + 2 * γ ^ 2 := by
        have hM_eq : M i t = Δ i t + γ * Z i t := by simp [M]
        have hZsq : (Z i t) ^ 2 = 1 := by simp [Z, intervMatrix_apply]
        nlinarith [sq_nonneg (M i t + γ * Z i t),
          show 2 * (M i t) ^ 2 + 2 * (γ * Z i t) ^ 2 - (Δ i t) ^ 2 = (M i t + γ * Z i t) ^ 2 by
            rw [hM_eq]; ring, show (γ * Z i t) ^ 2 = γ ^ 2 by rw [mul_pow, hZsq, mul_one]]
      exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hpt i t).trans_eq (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring)
    have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have hcube : (9 / 4 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) nine_fourths_le_exp_one 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at hcube
      linarith [show (8 : ℝ) ≤ (9 / 4 : ℝ) ^ 3 by norm_num]
    rw [show (-3 * 1 : ℝ) = -3 by ring, Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos 3)).mpr
      ((by linarith : matrixFrobSq Δ + (2 : ℝ) * (2 : ℝ) * γ ^ 2 ≤ 8 * matrixFrobSq M).trans
        (mul_le_mul_of_nonneg_right hexp3 (matrixFrobSq_nonneg M)))
  set θDouble : ModelParam 2 2 := ⟨0, 0, 2 * θStar.xi, 0⟩
  have hext_zero (i : Fin 2) : extField θStar z 0 xPrev i = 0 := by
    rw [extField_def]; simp [θStar]
  set J₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 * θStar.xi) • Γ
  have hJ₂_symm : J₂.IsSymm := by ext i j; simp [J₂, Γ, swapMat2, eq_comm]
  have hJ₂_diag (i : Fin 2) : J₂ i i = 0 := by simp [J₂, Γ, swapMat2_diag]
  have hDob : SatisfiesDobrushinUniqueness (isingGibbsVec 1 J₂ (extField θStar z 0 xPrev)) := by
    have hμ_eq : isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) = stepProb Γ θDouble z 0 xPrev :=
      rfl
    rw [hμ_eq]; refine satisfiesDobrushinUniqueness_stepProb (B := 1) ?_ z 0 xPrev
    rw [hasBoundedInteraction_iff]
    exact ⟨swapMat2_symm 1, swapMat2_diag 1, swapMat2_infNorm_one, le_rfl,
      by simp [θDouble, θStar]; norm_num, fun _ _ ↦ by simp [θDouble],
      by simp [θDouble], by simp [θDouble]⟩
  have hBoltz (σ : Fin 2 → Bool) :
      isingBoltzmannWeight 1 J₂ (extField θStar z 0 xPrev) σ =
        Real.exp ((∑ i : Fin 2, extField θStar z 0 xPrev i * isingSpin (σ i)) +
          θStar.xi * ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (· ≠ i),
            Γ i j * isingSpin (σ i) * isingSpin (σ j)) := by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]; congr 1
    have hoff (i : Fin 2) : ∑ j ∈ Finset.univ.filter (· ≠ i),
        Γ i j * isingSpin (σ i) * isingSpin (σ j) =
        ∑ j : Fin 2, Γ i j * isingSpin (σ i) * isingSpin (σ j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ i)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ ¬ j ≠ i),
          Γ i j * isingSpin (σ i) * isingSpin (σ j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [not_ne_iff.mp (Finset.mem_filter.mp hj).2]; simp [Γ, swapMat2_diag]
      rw [h0, add_zero]
    have hquad : ∑ i : Fin 2, ∑ j : Fin 2, J₂ i j * isingSpin (σ i) * isingSpin (σ j) =
        2 * (θStar.xi * ∑ i : Fin 2, ∑ j : Fin 2, Γ i j * isingSpin (σ i) * isingSpin (σ j)) := by
      simp only [J₂, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hoff]; rw [hquad]; ring
  have hcond_ne :
      (∑ u : Bool, siteCondDist (isingGibbsVec 1 J₂ (extField θStar z 0 xPrev)) 0
        (fun _ ↦ true) u * isingSpin u) ≠
      Real.tanh (siteLocalField Γ θStar z 0 xPrev (fun _ ↦ true) 0) := by
    rw [ising_cond_expect_spin_eq_tanh hJ₂_symm (hJ₂_diag 0), siteLocalField_def]
    have hm1 : isingLocalField J₂ (extField θStar z 0 xPrev) 0 (fun _ ↦ true) = 1 / 2 := by
      rw [isingLocalField_def, hext_zero 0, Fin.sum_univ_two]
      simp [J₂, θStar, Γ, swapMat2, isingSpin_true]; norm_num
    have hm2 : isingLocalField (θStar.xi • Γ) (extField θStar z 0 xPrev) 0 (fun _ ↦ true) =
        1 / 4 := by
      rw [isingLocalField_def, hext_zero 0, Fin.sum_univ_two]
      simp [θStar, Γ, swapMat2, isingSpin_true]
    rw [hm1, hm2]; exact (tanh_strictMono (by norm_num : (1 / 4 : ℝ) < 1 / 2)).ne'
  have hscore_ne : (∑ xCurr : Fin 2 → Bool,
      isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) xCurr *
        scoreTerm Γ θStar θ z 0 xPrev xCurr) ≠ 0 := by
    have hscore_pt (σ : Fin 2 → Bool) : scoreTerm Γ θStar θ z 0 xPrev σ =
        (1 / 2 : ℝ) * (Real.tanh (1 / 4) - isingSpin (σ 1) * isingSpin (σ 0)) := by
      rw [scoreTerm_def, Fin.sum_univ_two]
      simp only [siteLocalField_def, isingLocalField_def, Fin.sum_univ_two, hext_zero,
        extField_def, ModelParam.sub_latents, ModelParam.sub_beta, ModelParam.sub_xi,
        ModelParam.sub_eta, Matrix.sub_apply]
      simp only [θStar, θ, Γ, swapMat2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [tanh_mul_isingSpin]
      linear_combination (1 / 4 : ℝ) * Real.tanh (1 / 4) * isingSpin_sq (σ 1) +
        (1 / 4 : ℝ) * Real.tanh (1 / 4) * isingSpin_sq (σ 0)
    have hexp_corr : ∑ σ : Fin 2 → Bool,
        isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) σ * (isingSpin (σ 1) * isingSpin (σ 0)) =
        Real.tanh (1 / 2) := by
      rw [isingGibbsVec_expect_mul_spin hJ₂_symm _ 0 (hJ₂_diag 0) (fun σ ↦ isingSpin (σ 1))
        (fun _ _ ↦ by simp)]
      have hterm (σ : Fin 2 → Bool) :
          isingSpin (σ 1) * Real.tanh (isingLocalField J₂ (extField θStar z 0 xPrev) 0 σ) =
            Real.tanh (1 / 2) := by
        rw [isingLocalField_def, hext_zero 0, Fin.sum_univ_two]
        simp only [J₂, θStar, Γ, swapMat2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        norm_num [tanh_mul_isingSpin]
        linear_combination Real.tanh (1 / 2) * isingSpin_sq (σ 1)
      simp_rw [hterm, ← Finset.sum_mul, sum_isingGibbsVec_eq_one, one_mul]
    have hsum_eval : ∑ σ : Fin 2 → Bool,
        isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) σ * scoreTerm Γ θStar θ z 0 xPrev σ =
        (1 / 2 : ℝ) * (Real.tanh (1 / 4) - Real.tanh (1 / 2)) := by
      simp_rw [hscore_pt]
      rw [show (∑ σ : Fin 2 → Bool, isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) σ *
          ((1 / 2 : ℝ) * (Real.tanh (1 / 4) - isingSpin (σ 1) * isingSpin (σ 0)))) =
          (1 / 2 : ℝ) * ((∑ σ : Fin 2 → Bool, isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) σ) *
            Real.tanh (1 / 4) - ∑ σ : Fin 2 → Bool,
              isingGibbsVec 1 J₂ (extField θStar z 0 xPrev) σ *
                (isingSpin (σ 1) * isingSpin (σ 0))) by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_isingGibbsVec_eq_one, one_mul, hexp_corr]
    rw [hsum_eval]; linarith [tanh_strictMono (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
  exact ⟨Γ, θStar, θ, z, xPrev, hLow, hBound, hExc, hθ_mem, hDob, hBoltz, hcond_ne, hscore_ne⟩

end Erratum1

/-! ### 2. Erratum 2: Transposed resolvent-vector product `(b D)_i` vs `(D b)_i` in Lemma 19 -/

section Erratum2

private lemma swapHalf_dobrushinMatrix_offDiag :
    let J := swapMat2 (1 / 2)
    let hμ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let C := dobrushinMatrix (isingGibbsVec 1 J hμ)
    C 0 1 = (Real.tanh (5 / 2) - Real.tanh (3 / 2)) / 2 ∧ C 1 0 = Real.tanh (1 / 2) := by
  let J := swapMat2 (1 / 2)
  let hμ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  set μ := isingGibbsVec 1 J hμ
  have hJ_symm : J.IsSymm := swapMat2_symm (1 / 2)
  have hJ_diag : ∀ i : Fin 2, J i i = 0 := swapMat2_diag (1 / 2)
  refine ⟨?_, ?_⟩
  · have hlt := tanh_strictMono (by norm_num : (3 / 2 : ℝ) < 5 / 2)
    rw [dobrushinMatrix_bool_eq_sup'_abs_flip (isingGibbsVec_pos 1 J hμ) (by decide)]
    have hval (z : Fin 2 → Bool) :
        |siteCondDist μ 0 z true - siteCondDist μ 0 (Function.update z 1 (!z 1)) true| =
          (Real.tanh (5 / 2) - Real.tanh (3 / 2)) / 2 := by
      rw [siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 0) hμ z,
        siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 0) hμ (Function.update z 1 (!z 1))]
      simp only [isingLocalField_def, Fin.sum_univ_two, J, swapMat2, Matrix.of_apply, hμ]
      cases z 1 <;>
        simp only [Function.update_self, Bool.not_false, Bool.not_true,
          isingSpin_false, isingSpin_true] <;> norm_num
      · rw [show (1 + Real.tanh (3 / 2)) / 2 - (1 + Real.tanh (5 / 2)) / 2 =
          -((Real.tanh (5 / 2) - Real.tanh (3 / 2)) / 2) by ring, abs_neg,
          abs_of_pos (by linarith)]
      · rw [show (1 + Real.tanh (5 / 2)) / 2 - (1 + Real.tanh (3 / 2)) / 2 =
          (Real.tanh (5 / 2) - Real.tanh (3 / 2)) / 2 by ring, abs_of_pos (by linarith)]
    exact le_antisymm (Finset.sup'_le _ _ fun z _ ↦ (hval z).le)
      ((hval (fun _ ↦ true)).symm.le.trans (Finset.le_sup'
        (fun z : Fin 2 → Bool ↦
          |siteCondDist μ 0 z true - siteCondDist μ 0 (Function.update z 1 (!z 1)) true|)
        (mem_univ (fun _ ↦ true))))
  · have ht_pos : 0 < Real.tanh (1 / 2) := by
      simpa using tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
    rw [dobrushinMatrix_bool_eq_sup'_abs_flip (isingGibbsVec_pos 1 J hμ) (by decide)]
    have hval (z : Fin 2 → Bool) :
        |siteCondDist μ 1 z true - siteCondDist μ 1 (Function.update z 0 (!z 0)) true| =
          Real.tanh (1 / 2) := by
      rw [siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 1) hμ z,
        siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 1) hμ (Function.update z 0 (!z 0))]
      simp only [isingLocalField_def, Fin.sum_univ_two, J, swapMat2, Matrix.of_apply, hμ]
      cases z 0 <;>
        simp only [Function.update_self, Bool.not_false, Bool.not_true,
          isingSpin_false, isingSpin_true] <;> norm_num [Real.tanh_neg]
      · rw [show (1 + -Real.tanh (1 / 2)) / 2 - (1 + Real.tanh (1 / 2)) / 2 =
          -Real.tanh (1 / 2) by ring, abs_neg, abs_of_pos ht_pos]
      · rw [show (1 + Real.tanh (1 / 2)) / 2 - (1 + -Real.tanh (1 / 2)) / 2 =
          Real.tanh (1 / 2) by ring, abs_of_pos ht_pos]
    exact le_antisymm (Finset.sup'_le _ _ fun z _ ↦ (hval z).le)
      ((hval (fun _ ↦ true)).symm.le.trans (Finset.le_sup'
        (fun z : Fin 2 → Bool ↦
          |siteCondDist μ 1 z true - siteCondDist μ 1 (Function.update z 0 (!z 0)) true|)
        (mem_univ (fun _ ↦ true))))

/-- Failure of the transposed Dobrushin resolvent-vector product `∑_i (b ᵥ* D)_i δ_i(f)` in
Lemma 19 (`\label{lem:foll_comp_thm}`): there exist strictly positive interacting Ising Gibbs
distributions `μ = isingGibbsVec 1 J hμ` and `ν = isingGibbsVec 1 J hν` on `Fin 2 → Bool` with
symmetric zero-diagonal `J` (`‖J‖_∞ = 1/2 < 1`), both satisfying Dobrushin's uniqueness condition,
such that `dobrushinMatrix μ` is non-symmetric and `∑_i (b ᵥ* D)_i δ_i(f)` is strictly smaller
than `|E_μ[f] - E_ν[f]|` for the single-spin observable `f(σ) = s(σ_1)`. -/
theorem erratum_lemma19_transposed_resolvent_counterexample :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (hμ hν : Fin 2 → ℝ) (f : (Fin 2 → Bool) → ℝ),
      let μ := isingGibbsVec 1 J hμ
      let ν := isingGibbsVec 1 J hν
      let D := dobrushinResolvent (dobrushinMatrix μ)
      let b : Fin 2 → ℝ :=
        fun k ↦ ∑ σ : Fin 2 → Bool, ν σ * tvDistVec (siteCondDist μ k σ) (siteCondDist ν k σ)
      J.IsSymm ∧ (∀ i, J i i = 0) ∧ matrixInfNorm J < 1 ∧
      IsProbDist μ ∧ IsProbDist ν ∧
      SatisfiesDobrushinUniqueness μ ∧ SatisfiesDobrushinUniqueness ν ∧
      ¬ (dobrushinMatrix μ).IsSymm ∧
      ∑ i : Fin 2, (b ᵥ* D) i * finSiteOsc (Ξ := fun _ ↦ Bool) f i <
        |∑ σ : Fin 2 → Bool, μ σ * f σ - ∑ σ : Fin 2 → Bool, ν σ * f σ| := by
  let J := swapMat2 (1 / 2)
  let hμ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let hν : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 0
  let f : (Fin 2 → Bool) → ℝ := fun σ ↦ isingSpin (σ 1)
  set μ := isingGibbsVec 1 J hμ; set ν := isingGibbsVec 1 J hν
  set C := dobrushinMatrix μ; set D := dobrushinResolvent C
  set b : Fin 2 → ℝ :=
    fun k ↦ ∑ σ : Fin 2 → Bool, ν σ * tvDistVec (siteCondDist μ k σ) (siteCondDist ν k σ)
  have hJ_symm : J.IsSymm := swapMat2_symm (1 / 2)
  have hJ_diag : ∀ i : Fin 2, J i i = 0 := swapMat2_diag (1 / 2)
  have hJ_row (i : Fin 2) : ∑ j : Fin 2, |J i j| = 1 / 2 := by
    fin_cases i <;> simp [Fin.sum_univ_two, J, swapMat2]
  have hJ_inf : matrixInfNorm J < 1 := by
    rw [matrixInfNorm_def]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
    exact (Finset.sup'_le _ _ fun i _ ↦ (hJ_row i).le).trans_lt (by norm_num)
  have hDob_of_field (h : Fin 2 → ℝ) : SatisfiesDobrushinUniqueness (isingGibbsVec 1 J h) := by
    rw [satisfiesDobrushinUniqueness_iff, dobrushinCoeff_def]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    exact (Finset.sup'_le _ _ fun i _ ↦ (Finset.sum_le_sum fun k _ ↦
      dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) h k).trans_eq (hJ_row i)).trans_lt
      (by norm_num)
  obtain ⟨hC01, hC10⟩ : C 0 1 = (Real.tanh (5 / 2) - Real.tanh (3 / 2)) / 2 ∧
      C 1 0 = Real.tanh (1 / 2) := swapHalf_dobrushinMatrix_offDiag
  have ht32_gt : 5 / 6 < Real.tanh (3 / 2) := by
    rw [tanh_eq_one_sub_two_div (3 / 2), show (2 : ℝ) * (3 / 2) = 3 by norm_num]
    have hexp3 : (11 : ℝ) < Real.exp 3 := by
      have hcube : (9 / 4 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) nine_fourths_le_exp_one 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at hcube
      linarith [show (11 : ℝ) < (9 / 4 : ℝ) ^ 3 by norm_num]
    linarith [(div_lt_div_iff₀ (by positivity : 0 < Real.exp 3 + 1) (by norm_num)).mpr
      (by linarith : (2 : ℝ) * 6 < 1 * (Real.exp 3 + 1))]
  have ht12_ge : 5 / 13 ≤ Real.tanh (1 / 2) := by
    rw [tanh_eq_one_sub_two_div (1 / 2), show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    linarith [(div_le_div_iff₀ (by positivity : 0 < Real.exp 1 + 1) (by norm_num)).mpr
      (by linarith [nine_fourths_le_exp_one] : (2 : ℝ) * 13 ≤ 8 * (Real.exp 1 + 1))]
  have hC01_lt : C 0 1 < 1 / 12 := by rw [hC01]; linarith [tanh_lt_one (5 / 2), ht32_gt]
  have hC_not_symm : ¬ C.IsSymm := fun hsymm ↦ by
    have heq := hsymm.apply 0 1; rw [hC10, hC01] at heq; linarith [hC01_lt, ht12_ge]
  have hid := dobrushinResolvent_one_sub_mul (dobrushinMatrix_nonneg μ)
    (by norm_num : (1 / 2 : ℝ) < 1) fun i ↦
      (Finset.sum_le_sum fun k _ ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) hμ k
        ).trans_eq (hJ_row i)
  have e01 : D 0 1 = C 0 1 * D 1 1 := by
    have h := congrFun (congrFun hid 0) 1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), dobrushinMatrix_diag μ 0] at h
    dsimp only [C, D]; linarith
  have e11 : D 1 1 - C 1 0 * D 0 1 = 1 := by
    have h := congrFun (congrFun hid 1) 1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), dobrushinMatrix_diag μ 1] at h
    dsimp only [C, D]; linarith
  have hD01_lt : D 0 1 < 1 / 11 := by
    have hden_gt : 11 / 12 < 1 - C 0 1 * C 1 0 := by
      nlinarith [dobrushinMatrix_nonneg μ 0 1, dobrushinMatrix_nonneg μ 1 0,
        hC10 ▸ tanh_lt_one (1 / 2), hC01_lt]
    have hD11_nn : 0 ≤ D 1 1 := dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) 1 1
    nlinarith [e01, e11, hC01_lt, hden_gt]
  have hb1 : b 1 = 0 := Finset.sum_eq_zero fun σ _ ↦ by
    have hsame : siteCondDist μ 1 σ = siteCondDist ν 1 σ := by
      ext u; have hlf : isingLocalField J hμ 1 σ = isingLocalField J hν 1 σ := by
        simp [isingLocalField_def, hμ, hν]
      cases u
      · rw [siteCondDist_isingGibbsVec_false hJ_symm (hJ_diag 1),
          siteCondDist_isingGibbsVec_false hJ_symm (hJ_diag 1), hlf]
      · rw [siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 1),
          siteCondDist_isingGibbsVec_true hJ_symm (hJ_diag 1), hlf]
    rw [hsame, tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist (isingGibbsVec_pos 1 J hν) 1 σ)
      (isProbDist_siteCondDist (isingGibbsVec_pos 1 J hν) 1 σ), sub_self, abs_zero, mul_zero]
  have hb0_le : b 0 ≤ 1 := by
    refine (Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (c := 1) ?_
      (isingGibbsVec_nonneg 1 J hν σ)).trans_eq
      (by simp only [mul_one]; exact sum_isingGibbsVec_eq_one 1 J hν)
    have hp := isProbDist_siteCondDist (isingGibbsVec_pos 1 J hμ) 0 σ
    have hq := isProbDist_siteCondDist (isingGibbsVec_pos 1 J hν) 0 σ
    rw [tvDistVec_bool_eq_abs_true hp hq, abs_le]
    have hp1 := hp.sum_eq_one; have hq1 := hq.sum_eq_one
    rw [Fintype.sum_bool] at hp1 hq1
    exact ⟨by linarith [hp.nonneg true, hq.nonneg false],
      by linarith [hq.nonneg true, hp.nonneg false]⟩
  have hb0_nn : 0 ≤ b 0 := Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (isingGibbsVec_nonneg 1 J hν σ) (tvDistVec_nonneg _ _)
  have hosc0 : finSiteOsc (Ξ := fun _ ↦ Bool) f 0 = 0 :=
    le_antisymm (finSiteOsc_le_of_forall le_rfl fun z u ↦ by simp [f]) (finSiteOsc_nonneg _ 0)
  have hosc1 : finSiteOsc (Ξ := fun _ ↦ Bool) f 1 = 2 := by
    rw [finSiteOsc_bool_eq]
    have hval (z : Fin 2 → Bool) :
        |f (Function.update z 1 true) - f (Function.update z 1 false)| = 2 := by
      simp [f, isingSpin_true, isingSpin_false]; norm_num
    exact le_antisymm (Finset.sup'_le _ _ fun z _ ↦ (hval z).le)
      ((hval (fun _ ↦ true)).symm.le.trans (Finset.le_sup'
        (fun z : Fin 2 → Bool ↦ |f (Function.update z 1 true) - f (Function.update z 1 false)|)
        (mem_univ (fun _ ↦ true))))
  have hrhs_lt : ∑ i : Fin 2, (b ᵥ* D) i * finSiteOsc (Ξ := fun _ ↦ Bool) f i < 2 / 11 := by
    rw [Fin.sum_univ_two, hosc0, hosc1]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb1, zero_mul, mul_zero, add_zero]
    nlinarith [hb0_le, hb0_nn, hD01_lt, dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) 0 1]
  have hexp_spin1 (h : Fin 2 → ℝ) (hh1 : h 1 = 0) :
      ∑ σ : Fin 2 → Bool, isingGibbsVec 1 J h σ * f σ =
        Real.tanh (1 / 2) * ∑ σ : Fin 2 → Bool, isingGibbsVec 1 J h σ * isingSpin (σ 0) := by
    have h1 := isingGibbsVec_expect_mul_spin hJ_symm h 1 (hJ_diag 1) (fun _ ↦ 1) (fun _ _ ↦ rfl)
    simp only [one_mul] at h1
    rw [show f = (fun σ : Fin 2 → Bool ↦ isingSpin (σ 1)) from rfl, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show isingLocalField J h 1 σ = (1 / 2 : ℝ) * isingSpin (σ 0) by
      rw [isingLocalField_def, hh1, Fin.sum_univ_two]; simp [J, swapMat2], tanh_mul_isingSpin]
    ring
  have hμ0_ge : 5 / 6 ≤ ∑ σ : Fin 2 → Bool, μ σ * isingSpin (σ 0) := by
    have h1 := isingGibbsVec_expect_mul_spin hJ_symm hμ 0 (hJ_diag 0) (fun _ ↦ 1) (fun _ _ ↦ rfl)
    simp only [one_mul] at h1; rw [h1]
    refine (by rw [← Finset.sum_mul, sum_isingGibbsVec_eq_one, one_mul] :
      (5 / 6 : ℝ) = ∑ σ : Fin 2 → Bool, μ σ * (5 / 6)).le.trans
      (Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (isingGibbsVec_nonneg 1 J hμ σ))
    exact ht32_gt.le.trans (tanh_strictMono.monotone (by
      rw [isingLocalField_def, Fin.sum_univ_two]; simp only [J, swapMat2, Matrix.of_apply, hμ]
      cases σ 1 <;> simp [isingSpin_true, isingSpin_false] <;> norm_num))
  have hν0_le : ∑ σ : Fin 2 → Bool, ν σ * isingSpin (σ 0) ≤ -(5 / 6 : ℝ) := by
    have h1 := isingGibbsVec_expect_mul_spin hJ_symm hν 0 (hJ_diag 0) (fun _ ↦ 1) (fun _ _ ↦ rfl)
    simp only [one_mul] at h1; rw [h1]
    refine (Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
      (isingGibbsVec_nonneg 1 J hν σ)).trans_eq
      (by rw [← Finset.sum_mul, sum_isingGibbsVec_eq_one, one_mul])
    have ht_le := tanh_strictMono.monotone (show isingLocalField J hν 0 σ ≤ -(3 / 2 : ℝ) by
      rw [isingLocalField_def, Fin.sum_univ_two]; simp only [J, swapMat2, Matrix.of_apply, hν]
      cases σ 1 <;> simp [isingSpin_true, isingSpin_false] <;> norm_num)
    rw [Real.tanh_neg] at ht_le; linarith
  have hlhs_ge : 25 / 39 ≤ |∑ σ : Fin 2 → Bool, μ σ * f σ - ∑ σ : Fin 2 → Bool, ν σ * f σ| :=
    (show 25 / 39 ≤ ∑ σ : Fin 2 → Bool, μ σ * f σ - ∑ σ : Fin 2 → Bool, ν σ * f σ by
      rw [hexp_spin1 hμ (by simp [hμ]), hexp_spin1 hν (by simp [hν]), ← mul_sub]
      nlinarith [ht12_ge, hμ0_ge, hν0_le]).trans (le_abs_self _)
  exact ⟨J, hμ, hν, f, hJ_symm, hJ_diag, hJ_inf, isProbDist_isingGibbsVec 1 J hμ,
    isProbDist_isingGibbsVec 1 J hν, hDob_of_field hμ, hDob_of_field hν, hC_not_symm,
    lt_of_lt_of_le hrhs_lt (by norm_num : (2 / 11 : ℝ) ≤ 25 / 39) |>.trans_le hlhs_ge⟩

end Erratum2

/-! ### 3. Erratum 3: Missing prefactor `C ≥ 2` in Lemmas 12 & 13 -/

section Erratum3

private lemma zero_field_pair_setup :
    let J := swapMat2 (1 / 2)
    let M := swapMat2 1
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let μ := isingGibbsVec 1 J 0
    SatisfiesDobrushinUniqueness μ ∧
    (∀ i : Fin 2, ∑ σ : Fin 2 → Bool, μ σ * isingSpin (σ i) = 0) ∧
    (∑ i : Fin 2, (∑ σ : Fin 2 → Bool, μ σ * (∑ j : Fin 2, M i j * isingSpin (σ j) + b i)) ^ 2 =
      1) ∧
    matrixFrobSq M = 2 ∧ 0 < ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖ := by
  set J := swapMat2 (1 / 2); set M := swapMat2 1
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  set μ := isingGibbsVec 1 J 0
  have hDob : SatisfiesDobrushinUniqueness μ := by
    rw [satisfiesDobrushinUniqueness_iff, dobrushinCoeff_def]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    refine (Finset.sup'_le _ _ fun i _ ↦ ?_).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    refine (Finset.sum_le_sum fun k _ ↦ dobrushinMatrix_isingGibbsVec_le
      (swapMat2_symm (1 / 2)) (swapMat2_diag (1 / 2) i) 0 k).trans ?_
    fin_cases i <;> simp [Fin.sum_univ_two, swapMat2]
  have hrel (a c : Fin 2) (hac : a ≠ c) :
      ∑ σ : Fin 2 → Bool, μ σ * isingSpin (σ a) =
        Real.tanh (1 / 2) * ∑ σ : Fin 2 → Bool, μ σ * isingSpin (σ c) := by
    have h1 := isingGibbsVec_expect_mul_spin (swapMat2_symm (1 / 2)) 0 a (swapMat2_diag (1 / 2) a)
      (fun _ ↦ 1) (fun _ _ ↦ rfl)
    simp only [one_mul] at h1; rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hlf : isingLocalField J 0 a σ = (1 / 2 : ℝ) * isingSpin (σ c) := by
      fin_cases a <;> fin_cases c <;>
        [exact absurd rfl hac; (rw [isingLocalField_def, Fin.sum_univ_two]; simp [J, swapMat2]);
         (rw [isingLocalField_def, Fin.sum_univ_two]; simp [J, swapMat2]); exact absurd rfl hac]
    rw [hlf, tanh_mul_isingSpin]; ring
  have h01 := hrel 0 1 (by decide); have h10 := hrel 1 0 (by decide)
  have ht_pos : 0 < Real.tanh (1 / 2) := by
    simpa using tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
  have hsq_lt1 : Real.tanh (1 / 2) ^ 2 < 1 := by nlinarith [tanh_lt_one (1 / 2)]
  have he0 : ∑ σ : Fin 2 → Bool, μ σ * isingSpin (σ 0) = 0 := by nlinarith
  have hspin0 (i : Fin 2) : ∑ σ : Fin 2 → Bool, μ σ * isingSpin (σ i) = 0 := by
    fin_cases i
    · simpa using he0
    · simpa [he0] using h10
  have hmean : ∑ i : Fin 2,
      (∑ σ : Fin 2 → Bool, μ σ * (∑ j : Fin 2, M i j * isingSpin (σ j) + b i)) ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    have hm0 : ∑ σ : Fin 2 → Bool, μ σ * (∑ j : Fin 2, M 0 j * isingSpin (σ j) + b 0) = 1 := by
      simp_rw [show ∀ σ : Fin 2 → Bool, ∑ j : Fin 2, M 0 j * isingSpin (σ j) + b 0 =
        isingSpin (σ 1) + 1 from fun _ ↦ by simp [Fin.sum_univ_two, M, swapMat2, b],
        mul_add, mul_one]
      rw [Finset.sum_add_distrib, hspin0 1, zero_add, sum_isingGibbsVec_eq_one]
    have hm1 : ∑ σ : Fin 2 → Bool, μ σ * (∑ j : Fin 2, M 1 j * isingSpin (σ j) + b 1) = 0 := by
      simp_rw [show ∀ σ : Fin 2 → Bool, ∑ j : Fin 2, M 1 j * isingSpin (σ j) + b 1 =
        isingSpin (σ 0) from fun _ ↦ by simp [Fin.sum_univ_two, M, swapMat2, b]]
      exact hspin0 0
    rw [hm0, hm1]; norm_num
  have hfrob : matrixFrobSq M = 2 := by
    rw [matrixFrobSq_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, M, swapMat2]; norm_num
  have hop : 0 < ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖ :=
    norm_pos_iff.mpr ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).map_ne_zero_iff.mpr
      fun h0 ↦ by have := congrFun (congrFun h0 0) 1; simp [M, swapMat2] at this)
  exact ⟨hDob, hspin0, hmean, hfrob, hop⟩

/-- Necessity of a multiplicative prefactor `> 1` in centered Ising bilinear concentration:
on a Dobrushin Ising model `μ = isingGibbsVec 1 J 0` over `Fin 2 → Bool` with symmetric
zero-diagonal `M` and `b = (1, 0)` (having strictly positive `‖E[M σ + b]‖_2^2`, `‖M‖_F^2`, and
`‖M‖_2`), `|f(σ)| ≥ 1 - tanh(1/2) > 0` holds for every spin configuration (`finProb = 1`), whereas
`exp(-c min(...)) < 1` for every `c > 0`, refuting prefactor `1`. -/
theorem erratum_lemma12_missing_prefactor :
    ∃ (J M : Matrix (Fin 2) (Fin 2) ℝ) (w b : Fin 2 → ℝ),
      let μ := isingGibbsVec 1 J w
      let f : (Fin 2 → Bool) → ℝ := fun σ ↦
        ∑ i : Fin 2, (∑ j : Fin 2, M i j * isingSpin (σ j) + b i) *
          (isingSpin (σ i) - Real.tanh (isingLocalField J w i σ))
      let meanNormSq : ℝ :=
        ∑ i : Fin 2, (∑ σ : Fin 2 → Bool, μ σ * (∑ j : Fin 2, M i j * isingSpin (σ j) + b i)) ^ 2
      let opNormM : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖
      J.IsSymm ∧ (∀ i, J i i = 0) ∧ IsProbDist μ ∧ SatisfiesDobrushinUniqueness μ ∧
      M.IsSymm ∧ (∀ i, M i i = 0) ∧ 0 < meanNormSq ∧ 0 < matrixFrobSq M ∧ 0 < opNormM ∧
      ¬ ∃ c > 0, ∀ u > 0,
        finProb μ {σ | u ≤ |f σ|} ≤
          Real.exp (-c * min (min (u ^ 2 / meanNormSq) (u ^ 2 / matrixFrobSq M))
            (u / opNormM)) := by
  obtain ⟨hDob, _, hmean_eq, hfrob_eq, hop_pos⟩ := zero_field_pair_setup
  let J := swapMat2 (1 / 2); let M := swapMat2 1
  let w : Fin 2 → ℝ := 0; let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  set μ := isingGibbsVec 1 J w
  let f : (Fin 2 → Bool) → ℝ := fun σ ↦
    ∑ i : Fin 2, (∑ j : Fin 2, M i j * isingSpin (σ j) + b i) *
      (isingSpin (σ i) - Real.tanh (isingLocalField J w i σ))
  set opNormM : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖
  refine ⟨J, M, w, b, swapMat2_symm (1 / 2), swapMat2_diag (1 / 2),
    isProbDist_isingGibbsVec 1 J w, hDob, swapMat2_symm 1, swapMat2_diag 1,
    by linarith, by linarith, hop_pos, ?_⟩
  rintro ⟨c, hc, htail⟩
  set u₀ : ℝ := 1 - Real.tanh (1 / 2)
  have ht_lt1 : Real.tanh (1 / 2) < 1 := tanh_lt_one (1 / 2)
  have ht_pos : 0 < Real.tanh (1 / 2) := by
    simpa using tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
  have hu₀ : 0 < u₀ := sub_pos.mpr ht_lt1
  have hall (σ : Fin 2 → Bool) : u₀ ≤ |f σ| := by
    have hlf0 : isingLocalField J w 0 σ = (1 / 2 : ℝ) * isingSpin (σ 1) := by
      rw [isingLocalField_def, Fin.sum_univ_two]; simp [J, swapMat2, w]
    have hlf1 : isingLocalField J w 1 σ = (1 / 2 : ℝ) * isingSpin (σ 0) := by
      rw [isingLocalField_def, Fin.sum_univ_two]; simp [J, swapMat2, w]
    dsimp only [f, u₀]; rw [Fin.sum_univ_two, hlf0, hlf1, tanh_mul_isingSpin, tanh_mul_isingSpin]
    simp only [Fin.sum_univ_two, M, swapMat2, Matrix.of_apply, b, Fin.isValue, one_ne_zero,
      zero_ne_one, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero]
    cases σ 0 <;> cases σ 1 <;> simp only [isingSpin_true, isingSpin_false]
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith
    · rw [le_abs]; right; linarith
    · rw [le_abs]; left; linarith
  have hprob1 : finProb μ {σ | u₀ ≤ |f σ|} = 1 := by
    rw [show {σ : Fin 2 → Bool | u₀ ≤ |f σ|} = Set.univ from Set.eq_univ_of_forall hall,
      finProb_univ, sum_isingGibbsVec_eq_one]
  have hbd := htail u₀ hu₀; rw [hprob1, hmean_eq, hfrob_eq] at hbd
  have hmin_pos : 0 < min (min (u₀ ^ 2 / 1) (u₀ ^ 2 / 2)) (u₀ / opNormM) :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  linarith [Real.exp_lt_one_iff.mpr (by nlinarith :
    -c * min (min (u₀ ^ 2 / 1) (u₀ ^ 2 / 2)) (u₀ / opNormM) < 0)]

/-- Necessity of a multiplicative prefactor `> 1` in quadratic Ising concentration:
on a Dobrushin Ising model `μ = isingGibbsVec 1 J 0` over `Fin 2 → Bool` with symmetric
zero-diagonal `M` and `b = (1, 0)`, `|‖M σ + b‖_2^2 - E[‖M σ + b‖_2^2]| = 2` holds identically for
all spin configurations (`finProb = 1` at `u = 2`), whereas `exp(-(c / ‖M‖_2^2) min(...)) < 1` for
every `c > 0`, refuting prefactor `1`. -/
theorem erratum_lemma13_missing_prefactor :
    ∃ (J M : Matrix (Fin 2) (Fin 2) ℝ) (w b : Fin 2 → ℝ),
      let μ := isingGibbsVec 1 J w
      let Q : (Fin 2 → Bool) → ℝ := fun σ ↦
        ∑ i : Fin 2, (∑ j : Fin 2, M i j * isingSpin (σ j) + b i) ^ 2
      let meanNormSq : ℝ :=
        ∑ i : Fin 2, (∑ σ : Fin 2 → Bool, μ σ * (∑ j : Fin 2, M i j * isingSpin (σ j) + b i)) ^ 2
      let opNormM : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖
      J.IsSymm ∧ (∀ i, J i i = 0) ∧ IsProbDist μ ∧ SatisfiesDobrushinUniqueness μ ∧
      M.IsSymm ∧ (∀ i, M i i = 0) ∧ 0 < meanNormSq ∧ 0 < matrixFrobSq M ∧ 0 < opNormM ∧
      ¬ ∃ c > 0, ∀ u > 0,
        finProb μ {σ | u ≤ |Q σ - ∑ τ : Fin 2 → Bool, μ τ * Q τ|} ≤
          Real.exp (-(c / opNormM ^ 2) * min (u ^ 2 / (matrixFrobSq M + meanNormSq)) u) := by
  obtain ⟨hDob, hspin0, hmean_eq, hfrob_eq, hop_pos⟩ := zero_field_pair_setup
  let J := swapMat2 (1 / 2); let M := swapMat2 1
  let w : Fin 2 → ℝ := 0; let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  set μ := isingGibbsVec 1 J w
  let Q : (Fin 2 → Bool) → ℝ := fun σ ↦
    ∑ i : Fin 2, (∑ j : Fin 2, M i j * isingSpin (σ j) + b i) ^ 2
  set opNormM : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖
  refine ⟨J, M, w, b, swapMat2_symm (1 / 2), swapMat2_diag (1 / 2),
    isProbDist_isingGibbsVec 1 J w, hDob, swapMat2_symm 1, swapMat2_diag 1,
    by linarith, by linarith, hop_pos, ?_⟩
  rintro ⟨c, hc, htail⟩
  have hQ_pt (σ : Fin 2 → Bool) : Q σ = 3 + 2 * isingSpin (σ 1) := by
    dsimp only [Q]; simp [Fin.sum_univ_two, M, swapMat2, b, add_sq, isingSpin_sq]; ring
  have hEQ : ∑ τ : Fin 2 → Bool, μ τ * Q τ = 3 := by
    simp_rw [hQ_pt, mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_isingGibbsVec_eq_one, one_mul,
      show (∑ x : Fin 2 → Bool, μ x * 2 * isingSpin (x 1)) =
        2 * ∑ x : Fin 2 → Bool, μ x * isingSpin (x 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hspin0 1, mul_zero, add_zero]
  have hall (σ : Fin 2 → Bool) : (2 : ℝ) ≤ |Q σ - ∑ τ : Fin 2 → Bool, μ τ * Q τ| := by
    rw [hQ_pt σ, hEQ, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_isingSpin, mul_one]
  have hprob1 : finProb μ {σ | (2 : ℝ) ≤ |Q σ - ∑ τ : Fin 2 → Bool, μ τ * Q τ|} = 1 := by
    rw [show {σ : Fin 2 → Bool | (2 : ℝ) ≤ |Q σ - ∑ τ : Fin 2 → Bool, μ τ * Q τ|} = Set.univ from
      Set.eq_univ_of_forall hall, finProb_univ, sum_isingGibbsVec_eq_one]
  have hbd := htail 2 (by norm_num); rw [hprob1, hmean_eq, hfrob_eq] at hbd
  have hpos : 0 < (c / opNormM ^ 2) * min ((2 : ℝ) ^ 2 / (2 + 1)) 2 :=
    mul_pos (by positivity) (lt_min (by norm_num) (by norm_num))
  linarith [Real.exp_lt_one_iff.mpr (by linarith :
    -(c / opNormM ^ 2) * min ((2 : ℝ) ^ 2 / (2 + 1)) 2 < 0)]

end Erratum3

/-! ### 4. Erratum 4: Missing variance floor and slice constant in Lemma 17 -/

section Erratum4

private noncomputable def triGraph : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)

private noncomputable def antiferroParam : ModelParam 3 3 := ⟨0, 0, -(1 / 4), 0⟩

private def diagInterv : Fin 3 → Fin 3 → Bool := fun t i ↦ decide (i ≠ t)

private noncomputable def pulseSpin (σ : Fin 3 → Bool) : ℝ :=
  if σ = (fun _ ↦ true) then 1 else if σ = (fun _ ↦ false) then -1 else 0

private lemma abs_pulseSpin_le_one (σ : Fin 3 → Bool) : |pulseSpin σ| ≤ 1 := by
  dsimp only [pulseSpin]; split_ifs <;> norm_num

private lemma antiferro_assumptions :
    HasLowRankLatent 0 antiferroParam ∧ HasBoundedInteraction triGraph antiferroParam 1 ∧
      HasExcitableInterventions 0 1 0 antiferroParam diagInterv := by
  have hΓ_symm : triGraph.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, triGraph, Matrix.of_apply, eq_comm]
  have hΓ_row (i : Fin 3) : ∑ j : Fin 3, |triGraph i j| = 1 := by
    fin_cases i <;> simp [Fin.sum_univ_three, triGraph] <;> norm_num
  have hΓ_inf : matrixInfNorm triGraph = 1 := by
    rw [matrixInfNorm_def]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hΓ_row i).le)
      ((hΓ_row 0).symm.le.trans
        (Finset.le_sup' (fun i : Fin 3 ↦ ∑ j, |triGraph i j|) (mem_univ 0)))
  have hLow : HasLowRankLatent 0 antiferroParam :=
    (hasLowRankLatent_iff_exists_factorization antiferroParam).mpr
      ⟨0, 0, by simp [antiferroParam]⟩
  have hBound : HasBoundedInteraction triGraph antiferroParam 1 := by
    rw [hasBoundedInteraction_iff]
    exact ⟨hΓ_symm, fun i ↦ by simp [triGraph], hΓ_inf, le_rfl,
      by simp [antiferroParam]; norm_num, fun _ _ ↦ by simp [antiferroParam],
      by simp [antiferroParam], by simp [antiferroParam]⟩
  exact ⟨hLow, hBound, hasExcitableInterventions_zero_rank rfl diagInterv⟩

private lemma stepProb_antiferro_pulseSpin_props (t : Fin 3) (prev : Fin 3 → Bool) :
    let μ := stepProb triGraph antiferroParam diagInterv t prev
    (∑ s : Fin 3 → Bool, μ s * pulseSpin s = 0) ∧
    0 < μ (fun _ ↦ true) + μ (fun _ ↦ false) ∧
    μ (fun _ ↦ true) + μ (fun _ ↦ false) ≤ 1 / 4 := by
  set J := (-(1 / 4) : ℝ) • triGraph
  have hμ_eq : stepProb triGraph antiferroParam diagInterv t prev = isingGibbsVec 1 J 0 := by
    rw [stepProb_def]; congr 1; ext i; rw [extField_def]; simp [antiferroParam]
  dsimp only; rw [hμ_eq]
  set σT : Fin 3 → Bool := fun _ ↦ true; set σF : Fin 3 → Bool := fun _ ↦ false
  have hw_eq : isingBoltzmannWeight 1 J 0 σT = isingBoltzmannWeight 1 J 0 σF := by
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, isingHamiltonian_def,
      isingHamiltonian_def]; congr 1; simp [Fin.sum_univ_three, σT, σF, J, triGraph]
  have hμ_symm : isingGibbsVec 1 J 0 σT = isingGibbsVec 1 J 0 σF := by
    rw [isingGibbsVec_def, isingGibbsVec_def, hw_eq]
  have hneTF : σT ≠ σF := fun h ↦ by have := congrFun h 0; simp [σT, σF] at this
  have hmean : ∑ s : Fin 3 → Bool, isingGibbsVec 1 J 0 s * pulseSpin s = 0 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ σT),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneTF.symm, mem_univ σF⟩),
      Finset.sum_eq_zero fun s hs ↦ by
        have h1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs)).1
        have h2 := (Finset.mem_erase.mp hs).1
        dsimp only [σT, σF] at h1 h2
        simp [pulseSpin, h1, h2]]
    dsimp only [σT, σF] at hneTF hμ_symm ⊢
    simp [pulseSpin, hneTF.symm, hμ_symm]
  have hwT : isingBoltzmannWeight 1 J 0 σT = Real.exp (-(3 / 8 : ℝ)) := by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]
    congr 1; simp [Fin.sum_univ_three, σT, J, triGraph]; norm_num
  have hw_other (s : Fin 3 → Bool) (h1 : s ≠ σT) (h2 : s ≠ σF) :
      isingBoltzmannWeight 1 J 0 σT ≤ isingBoltzmannWeight 1 J 0 s := by
    rw [hwT, isingBoltzmannWeight_def, isingHamiltonian_def]; refine Real.exp_le_exp.mpr ?_
    have hnotall : ¬ (s 0 = true ∧ s 1 = true ∧ s 2 = true) := fun hall ↦
      h1 (funext fun i ↦ by fin_cases i <;> simp [σT, hall])
    have hnotnone : ¬ (s 0 = false ∧ s 1 = false ∧ s 2 = false) := fun hall ↦
      h2 (funext fun i ↦ by fin_cases i <;> simp [σF, hall])
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2 <;>
      first
      | exact False.elim (hnotnone ⟨hs0, hs1, hs2⟩)
      | exact False.elim (hnotall ⟨hs0, hs1, hs2⟩)
      | (simp [Fin.sum_univ_three, hs0, hs1, hs2, J, triGraph]; norm_num)
  have hpart_ge : 8 * isingBoltzmannWeight 1 J 0 σT ≤ isingPartition 1 J 0 := by
    rw [← sum_isingBoltzmannWeight_eq_isingPartition 1 J 0]
    refine (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]; norm_num :
      8 * isingBoltzmannWeight 1 J 0 σT = ∑ _s : Fin 3 → Bool, isingBoltzmannWeight 1 J 0 σT
        ).le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
    by_cases h1 : s = σT
    · subst h1; exact le_rfl
    · by_cases h2 : s = σF <;> [ (subst h2; exact hw_eq.le); exact hw_other s h1 h2 ]
  have hsum_le : isingGibbsVec 1 J 0 σT + isingGibbsVec 1 J 0 σF ≤ 1 / 4 := by
    rw [← hμ_symm, isingGibbsVec_def, show isingBoltzmannWeight 1 J 0 σT / isingPartition 1 J 0 +
        isingBoltzmannWeight 1 J 0 σT / isingPartition 1 J 0 =
        (2 * isingBoltzmannWeight 1 J 0 σT) / isingPartition 1 J 0 by ring,
      div_le_iff₀ (isingPartition_pos 1 J 0)]
    linarith
  exact ⟨hmean, add_pos (isingGibbsVec_pos 1 J 0 σT) (isingGibbsVec_pos 1 J 0 σF), hsum_le⟩

private lemma quarter_le_exp_neg_sq {u : ℝ} (hu : u ≤ 1) (hu0 : 0 ≤ u) :
    (1 / 4 : ℝ) ≤ Real.exp (-1 * u ^ 2) := by
  have hexp_inv : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [exp_one_lt_four]
  exact hexp_inv.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- Martingale MGF peeling (Lemma 17, `\label{lem:martingale_mgf_peeling}`) with prefactor `log J`
fails at `J = 1` (`log 1 = 0`): on an interacting `N = 3, T = 3` sequential Ising trajectory
satisfying `HasLowRankLatent`, `HasBoundedInteraction`, and `HasExcitableInterventions`, there
exist centered martingale increments `D` and predictable variance proxies `A` bounded by `J = 1`
satisfying the slice tail bound `exp(-1 * u^2)` with `b = 1` for all `u, v > 0`, yet violating
`log 1 * exp(-c * u^2)` for every `c > 0`. -/
theorem erratum_lemma17_peeling_J_le_one :
    ∃ (Γ : Matrix (Fin 3) (Fin 3) ℝ) (θStar : ModelParam 3 3)
      (z : Fin 3 → Fin 3 → Bool) (x0 : Fin 3 → Bool)
      (D : Fin 3 → (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ)
      (A : Fin 3 → (Fin 3 → Bool) → ℝ),
      HasLowRankLatent 0 θStar ∧ HasBoundedInteraction Γ θStar 1 ∧
      HasExcitableInterventions 0 1 0 θStar z ∧
      (∀ t prev, ∑ s, stepProb Γ θStar z t prev s * D t prev s = 0) ∧
      (∀ x, 0 ≤ ∑ t, A t (prevState x0 x t) ∧ Real.sqrt (∑ t, A t (prevState x0 x t)) ≤ (1 : ℝ)) ∧
      (∀ u > 0, ∀ v > 0,
        finProb (trajProb Γ θStar z x0)
          {x | max (u * v) ((1 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
            ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤ Real.exp (-1 * u ^ 2)) ∧
      ¬ ∃ c > 0, ∀ u > 0,
        finProb (trajProb Γ θStar z x0)
          {x | max (u * Real.sqrt (∑ t, A t (prevState x0 x t))) ((1 : ℝ) * u ^ 2) ≤
            |∑ t, D t (prevState x0 x t) (x t)|} ≤
          Real.log (1 : ℝ) * Real.exp (-c * u ^ 2) := by
  let x0 : Fin 3 → Bool := fun _ ↦ true
  let D : Fin 3 → (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ :=
    fun t _ s ↦ if t = 0 then pulseSpin s else 0
  let A : Fin 3 → (Fin 3 → Bool) → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  obtain ⟨hLow, hBound, hExc⟩ := antiferro_assumptions
  set p := trajProb triGraph antiferroParam diagInterv x0
  set μ₀ := stepProb triGraph antiferroParam diagInterv 0 x0
  set σT : Fin 3 → Bool := fun _ ↦ true; set σF : Fin 3 → Bool := fun _ ↦ false
  have hD_sum (x : Fin 3 → Fin 3 → Bool) :
      ∑ t : Fin 3, D t (prevState x0 x t) (x t) = pulseSpin (x 0) := by simp [D]
  have hA_sum (x : Fin 3 → Fin 3 → Bool) : ∑ t : Fin 3, A t (prevState x0 x t) = 1 := by simp [A]
  have hmean (t : Fin 3) (prev : Fin 3 → Bool) :
      ∑ s, stepProb triGraph antiferroParam diagInterv t prev s * D t prev s = 0 := by
    by_cases ht : t = 0
    · subst ht; simpa [D] using (stepProb_antiferro_pulseSpin_props 0 prev).1
    · simp [D, ht]
  have hp_pulse : finProb p {x | x 0 = σT ∨ x 0 = σF} = μ₀ σT + μ₀ σF := by
    let g : (Fin 3 → Bool) → ℝ := fun s ↦ if s = σT ∨ s = σF then 1 else 0
    have hind : finProb p {x | x 0 = σT ∨ x 0 = σF} = ∑ x, p x * g (x 0) := by
      rw [finProb_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x 0 = σT ∨ x 0 = σF <;> simp [Set.indicator, g, hx]
    rw [hind, show p = markovTrajProb x0 (stepProb triGraph antiferroParam diagInterv) from
      trajProb_def _ _ _ _, sum_markovTrajProb_first x0 _
      (fun t s₁ ↦ stepProb_sum_eq_one _ _ _ t s₁) g]
    have hneTF : σT ≠ σF := fun h ↦ by have := congrFun h 0; simp [σT, σF] at this
    rw [← Finset.add_sum_erase _ _ (mem_univ σT),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneTF.symm, mem_univ σF⟩),
      Finset.sum_eq_zero fun s hs ↦ by
        simp [g, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs)).1,
          (Finset.mem_erase.mp hs).1]]
    simp [g]; ring
  have hslice (u : ℝ) (hu : 0 < u) (v : ℝ) (hv : 0 < v) :
      finProb p {x | max (u * v) ((1 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
        ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤ Real.exp (-1 * u ^ 2) := by
    by_cases hv1 : v < 1
    · have hemp : {x | max (u * v) ((1 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
          ∑ t, A t (prevState x0 x t) ≤ v ^ 2} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun x ⟨_, hAx⟩ ↦ by rw [hA_sum x] at hAx; nlinarith
      rw [hemp, finProb_empty]; exact (Real.exp_pos _).le
    · by_cases hu1 : 1 < u
      · have hemp : {x | max (u * v) ((1 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
            ∑ t, A t (prevState x0 x t) ≤ v ^ 2} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨hDx, _⟩ ↦ by
            rw [hD_sum x] at hDx
            have := (le_max_right (u * v) ((1 : ℝ) * u ^ 2)).trans hDx
            nlinarith [abs_pulseSpin_le_one (x 0)]
        rw [hemp, finProb_empty]; exact (Real.exp_pos _).le
      · push Not at hv1 hu1
        have hsub : {x | max (u * v) ((1 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
            ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ⊆ {x | x 0 = σT ∨ x 0 = σF} :=
          fun x ⟨hDx, _⟩ ↦ by
          rw [hD_sum x] at hDx
          have hpos : 0 < |pulseSpin (x 0)| :=
            lt_of_lt_of_le (mul_pos hu hv) ((le_max_left _ _).trans hDx)
          by_cases hT : x 0 = σT
          · exact Or.inl hT
          · by_cases hF : x 0 = σF
            · exact Or.inr hF
            · dsimp only [σT, σF] at hT hF; simp [pulseSpin, hT, hF] at hpos
        exact (finProb_mono (trajProb_nonneg _ _ _ x0) hsub).trans
          (hp_pulse.le.trans ((stepProb_antiferro_pulseSpin_props 0 x0).2.2.trans
            (quarter_le_exp_neg_sq hu1 hu.le)))
  have hnot : ¬ ∃ c > 0, ∀ u > 0,
      finProb p {x | max (u * Real.sqrt (∑ t, A t (prevState x0 x t))) ((1 : ℝ) * u ^ 2) ≤
        |∑ t, D t (prevState x0 x t) (x t)|} ≤ Real.log (1 : ℝ) * Real.exp (-c * u ^ 2) := by
    rintro ⟨c, _, htail⟩
    have hbd := htail 1 zero_lt_one; rw [Real.log_one, zero_mul] at hbd
    have hsub : {x : Fin 3 → Fin 3 → Bool | x 0 = σT ∨ x 0 = σF} ⊆
        {x | max (1 * Real.sqrt (∑ t, A t (prevState x0 x t))) ((1 : ℝ) * 1 ^ 2) ≤
          |∑ t, D t (prevState x0 x t) (x t)|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, hA_sum x, hD_sum x, Real.sqrt_one]
      rcases hx with hxT | hxF
      · simp [hxT, pulseSpin, σT]
      · have hneTF : σF ≠ σT := fun h ↦ by have := congrFun h 0; simp [σT, σF] at this
        dsimp only [σT, σF] at hneTF hxF
        simp [hxF, pulseSpin, hneTF]
    have hge := (stepProb_antiferro_pulseSpin_props 0 x0).2.1.trans_le
      (hp_pulse.symm.le.trans (finProb_mono (trajProb_nonneg _ _ _ x0) hsub))
    linarith
  exact ⟨triGraph, antiferroParam, diagInterv, x0, D, A, hLow, hBound, hExc, hmean,
    fun x ↦ ⟨by rw [hA_sum x]; norm_num, by rw [hA_sum x, Real.sqrt_one]⟩, hslice, hnot⟩

/-- Martingale MGF peeling (Lemma 17, `\label{lem:martingale_mgf_peeling}`) without a positive
variance floor fails for every `J > exp 1`: on an interacting `N = 3, T = 3` sequential Ising
trajectory satisfying `HasLowRankLatent`, `HasBoundedInteraction`, and
`HasExcitableInterventions`, there exist nontrivial centered martingale increments `D` and
predictable variance proxies `A` taking both `0` and `J^2` (`0 ≤ √(∑ A_t) ≤ J`) that satisfy the
slice tail bound `exp(-1 * u^2)` with `b = 0` for all `u, v > 0`, yet admit no constant `c > 0`
with self-normalized tail bound `log J * exp(-c * u^2)`. -/
theorem erratum_lemma17_peeling_zero_floor (J : ℝ) (hJ : Real.exp 1 < J) :
    ∃ (Γ : Matrix (Fin 3) (Fin 3) ℝ) (θStar : ModelParam 3 3)
      (z : Fin 3 → Fin 3 → Bool) (x0 : Fin 3 → Bool)
      (D : Fin 3 → (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ)
      (A : Fin 3 → (Fin 3 → Bool) → ℝ),
      HasLowRankLatent 0 θStar ∧ HasBoundedInteraction Γ θStar 1 ∧
      HasExcitableInterventions 0 1 0 θStar z ∧
      (∃ x, ∑ t, D t (prevState x0 x t) (x t) ≠ 0) ∧
      (∃ x, 0 < ∑ t, A t (prevState x0 x t)) ∧
      (∀ t prev, ∑ s, stepProb Γ θStar z t prev s * D t prev s = 0) ∧
      (∀ x, 0 ≤ ∑ t, A t (prevState x0 x t) ∧ Real.sqrt (∑ t, A t (prevState x0 x t)) ≤ J) ∧
      (∀ u > 0, ∀ v > 0,
        finProb (trajProb Γ θStar z x0)
          {x | max (u * v) ((0 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
            ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤ Real.exp (-1 * u ^ 2)) ∧
      ¬ ∃ c > 0, ∀ u > 0,
        finProb (trajProb Γ θStar z x0)
          {x | max (u * Real.sqrt (∑ t, A t (prevState x0 x t))) ((0 : ℝ) * u ^ 2) ≤
            |∑ t, D t (prevState x0 x t) (x t)|} ≤
          Real.log J * Real.exp (-c * u ^ 2) := by
  have hJ_pos : 0 < J := (Real.exp_pos 1).trans hJ
  have hlogJ_gt1 : 1 < Real.log J := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hJ
  set σT : Fin 3 → Bool := fun _ ↦ true; set σF : Fin 3 → Bool := fun _ ↦ false
  have hneFT : σF ≠ σT := fun h ↦ by have := congrFun h 0; simp [σT, σF] at this
  let x0 : Fin 3 → Bool := σT
  let D : Fin 3 → (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ :=
    fun t prev s ↦ if t = 1 ∧ prev ≠ σT then J * pulseSpin s else 0
  let A : Fin 3 → (Fin 3 → Bool) → ℝ :=
    fun t prev ↦ if t = 1 ∧ prev ≠ σT then J ^ 2 else 0
  obtain ⟨hLow, hBound, hExc⟩ := antiferro_assumptions
  set p := trajProb triGraph antiferroParam diagInterv x0
  have hprev1 (x : Fin 3 → Fin 3 → Bool) : prevState x0 x 1 = x 0 := prevState_succ x0 x 0
  have hD_sum (x : Fin 3 → Fin 3 → Bool) :
      ∑ t : Fin 3, D t (prevState x0 x t) (x t) =
        if x 0 ≠ σT then J * pulseSpin (x 1) else 0 := by
    rw [Fin.sum_univ_three]; simp [D, hprev1]
  have hA_sum (x : Fin 3 → Fin 3 → Bool) :
      ∑ t : Fin 3, A t (prevState x0 x t) = if x 0 ≠ σT then J ^ 2 else 0 := by
    rw [Fin.sum_univ_three]; simp [A, hprev1]
  have hmean (t : Fin 3) (prev : Fin 3 → Bool) :
      ∑ s, stepProb triGraph antiferroParam diagInterv t prev s * D t prev s = 0 := by
    by_cases hc : t = 1 ∧ prev ≠ σT
    · have hD_eq (s : Fin 3 → Bool) : D t prev s = J * pulseSpin s := by
        dsimp only [D]; split_ifs; rfl
      simp_rw [hD_eq]
      rw [show (∑ s : Fin 3 → Bool, stepProb triGraph antiferroParam diagInterv t prev s *
          (J * pulseSpin s)) =
          J * ∑ s : Fin 3 → Bool, stepProb triGraph antiferroParam diagInterv t prev s *
            pulseSpin s by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        (stepProb_antiferro_pulseSpin_props t prev).1, mul_zero]
    · have hD_eq (s : Fin 3 → Bool) : D t prev s = 0 := by dsimp only [D]; split_ifs; rfl
      simp [hD_eq]
  have hp_step1 : finProb p {x | x 1 = σT ∨ x 1 = σF} ≤ 1 / 4 := by
    let g : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ := fun _ s₁ ↦ if s₁ = σT ∨ s₁ = σF then 1 else 0
    have hind : finProb p {x | x 1 = σT ∨ x 1 = σF} = ∑ x, p x * g (x 0) (x 1) := by
      rw [finProb_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x 1 = σT ∨ x 1 = σF <;> simp [Set.indicator, g, hx]
    rw [hind, show p = markovTrajProb x0 (stepProb triGraph antiferroParam diagInterv) from
      trajProb_def _ _ _ _, sum_markovTrajProb_first_two x0 _
      (fun t s₁ ↦ stepProb_sum_eq_one _ _ _ t s₁) g]
    refine (Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left ?_
      (stepProb_nonneg _ _ _ 0 x0 s₀)).trans_eq
      (by rw [← Finset.sum_mul, stepProb_sum_eq_one, one_mul])
    rw [← Finset.add_sum_erase _ _ (mem_univ σT),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hneFT, mem_univ σF⟩),
      Finset.sum_eq_zero fun s₁ hs₁ ↦ by
        simp [g, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs₁)).1,
          (Finset.mem_erase.mp hs₁).1]]
    simpa [g] using (stepProb_antiferro_pulseSpin_props 1 s₀).2.2
  have hslice (u : ℝ) (hu : 0 < u) (v : ℝ) (hv : 0 < v) :
      finProb p {x | max (u * v) ((0 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
        ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤ Real.exp (-1 * u ^ 2) := by
    have hmax : max (u * v) ((0 : ℝ) * u ^ 2) = u * v := max_eq_left (by nlinarith)
    by_cases hvJ : v < J
    · have hemp : {x | max (u * v) ((0 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
          ∑ t, A t (prevState x0 x t) ≤ v ^ 2} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun x ⟨hDx, hAx⟩ ↦ by
          rw [hmax, hD_sum x] at hDx; rw [hA_sum x] at hAx
          split_ifs at hDx hAx with hx0
          · nlinarith
          · rw [abs_zero] at hDx; nlinarith [mul_pos hu hv]
      rw [hemp, finProb_empty]; exact (Real.exp_pos _).le
    · by_cases hu1 : 1 < u
      · push Not at hvJ
        have hemp : {x | max (u * v) ((0 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
            ∑ t, A t (prevState x0 x t) ≤ v ^ 2} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨hDx, _⟩ ↦ by
            rw [hmax, hD_sum x] at hDx
            have hleJ : |if x 0 ≠ σT then J * pulseSpin (x 1) else 0| ≤ J := by
              split_ifs
              · rw [abs_mul, abs_of_pos hJ_pos]
                exact mul_le_of_le_one_right hJ_pos.le (abs_pulseSpin_le_one (x 1))
              · simp [hJ_pos.le]
            nlinarith
        rw [hemp, finProb_empty]; exact (Real.exp_pos _).le
      · push Not at hvJ hu1
        have hsub : {x | max (u * v) ((0 : ℝ) * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
            ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ⊆ {x | x 1 = σT ∨ x 1 = σF} :=
          fun x ⟨hDx, _⟩ ↦ by
            rw [hmax, hD_sum x] at hDx
            split_ifs at hDx with hx0
            · rw [abs_mul, abs_of_pos hJ_pos] at hDx
              have hpos : 0 < |pulseSpin (x 1)| := by nlinarith [mul_pos hu hv]
              by_cases hT : x 1 = σT
              · exact Or.inl hT
              · by_cases hF : x 1 = σF
                · exact Or.inr hF
                · dsimp only [σT, σF] at hT hF; simp [pulseSpin, hT, hF] at hpos
            · rw [abs_zero] at hDx; linarith [mul_pos hu hv]
        exact (finProb_mono (trajProb_nonneg _ _ _ x0) hsub).trans
          (hp_step1.trans (quarter_le_exp_neg_sq hu1 hu.le))
  have hnot : ¬ ∃ c > 0, ∀ u > 0,
      finProb p {x | max (u * Real.sqrt (∑ t, A t (prevState x0 x t))) ((0 : ℝ) * u ^ 2) ≤
        |∑ t, D t (prevState x0 x t) (x t)|} ≤ Real.log J * Real.exp (-c * u ^ 2) := by
    rintro ⟨c, hc, htail⟩
    set p₀ := stepProb triGraph antiferroParam diagInterv 0 x0 σT
    have hp₀_pos : 0 < p₀ := stepProb_pos _ _ _ 0 x0 σT
    have hp₀_eq : finProb p {x | x 0 = σT} = p₀ := by
      let g : (Fin 3 → Bool) → ℝ := fun s ↦ if s = σT then 1 else 0
      have hind : finProb p {x | x 0 = σT} = ∑ x, p x * g (x 0) := by
        rw [finProb_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x 0 = σT <;> simp [Set.indicator, g, hx]
      rw [hind, show p = markovTrajProb x0 (stepProb triGraph antiferroParam diagInterv) from
        trajProb_def _ _ _ _, sum_markovTrajProb_first x0 _
        (fun t s₁ ↦ stepProb_sum_eq_one _ _ _ t s₁) g, Fintype.sum_eq_single σT
        fun s hs ↦ by simp [g, hs]]
      simp [g, p₀]
    set u₁ : ℝ := 1 + (Real.log J / p₀) / c
    have hu₁_ge1 : 1 ≤ u₁ := by
      dsimp only [u₁]; linarith [show 0 ≤ (Real.log J / p₀) / c by positivity]
    have hsub : {x : Fin 3 → Fin 3 → Bool | x 0 = σT} ⊆
        {x | max (u₁ * Real.sqrt (∑ t, A t (prevState x0 x t))) ((0 : ℝ) * u₁ ^ 2) ≤
          |∑ t, D t (prevState x0 x t) (x t)|} := fun x hx ↦ by
      simp [hA_sum x, hD_sum x, show x 0 = σT from hx]
    have hge : p₀ ≤ finProb p {x | max (u₁ * Real.sqrt (∑ t, A t (prevState x0 x t)))
        ((0 : ℝ) * u₁ ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)|} :=
      hp₀_eq.symm.le.trans (finProb_mono (trajProb_nonneg _ _ _ x0) hsub)
    have hbd := htail u₁ (lt_of_lt_of_le zero_lt_one hu₁_ge1)
    have hcu : Real.log J / p₀ < 1 + c * u₁ ^ 2 := by
      have h1 : Real.log J / p₀ = c * (u₁ - 1) := by
        dsimp only [u₁]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
      nlinarith [hc, hu₁_ge1, sq_nonneg (u₁ - 1)]
    have hexp_gt : Real.log J < p₀ * Real.exp (c * u₁ ^ 2) := by
      have hle : 1 + c * u₁ ^ 2 ≤ Real.exp (c * u₁ ^ 2) := by
        linarith [Real.add_one_le_exp (c * u₁ ^ 2)]
      have h2 := (div_lt_iff₀ hp₀_pos).mp (hcu.trans_le hle)
      linarith
    have hrhs_lt : Real.log J * Real.exp (-c * u₁ ^ 2) < p₀ := by
      rw [show -c * u₁ ^ 2 = -(c * u₁ ^ 2) by ring, Real.exp_neg]
      exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr hexp_gt
    linarith
  refine ⟨triGraph, antiferroParam, diagInterv, x0, D, A, hLow, hBound, hExc,
    ⟨fun _ ↦ σF, ?_⟩, ⟨fun _ ↦ σF, ?_⟩, hmean, fun x ↦ ?_, hslice, hnot⟩
  · rw [hD_sum]; dsimp only [σT, σF] at hneFT ⊢; simp [hneFT, pulseSpin]; linarith
  · rw [hA_sum]; split_ifs; positivity
  · rw [hA_sum]; split_ifs
    · exact ⟨sq_nonneg J, by rw [Real.sqrt_sq hJ_pos.le]⟩
    · exact ⟨le_rfl, by rw [Real.sqrt_zero]; exact hJ_pos.le⟩

end Erratum4

/-! ### 5. Erratum 5: Single-step `T = 1` non-identifiability under deterministic `x^{(0)}` -/

section Erratum5

private def pairGraph (m : ℕ) : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

private lemma rev_ne_self_even (m : ℕ) (i : Fin (2 * (m + 1))) : Fin.rev i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_rev] at hv; omega

private lemma pairGraph_props (m : ℕ) :
    (pairGraph m).IsSymm ∧ (∀ i, pairGraph m i i = 0) ∧
    matrixInfNorm (pairGraph m) = 1 ∧ matrixFrobSq (pairGraph m) = (2 * (m + 1) : ℝ) := by
  have hsymm : (pairGraph m).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, pairGraph, Matrix.of_apply]
    have hiff : (i = Fin.rev j) ↔ (j = Fin.rev i) :=
      ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
    simp [hiff]
  have hdiag (i : Fin (2 * (m + 1))) : pairGraph m i i = 0 := by
    simp [pairGraph, (rev_ne_self_even m i).symm]
  have hrow (i : Fin (2 * (m + 1))) : ∑ j, |pairGraph m i j| = 1 := by
    rw [Fintype.sum_eq_single (Fin.rev i) fun j hj ↦ by simp [pairGraph, hj]]
    simp [pairGraph]
  have hinf : matrixInfNorm (pairGraph m) = 1 := by
    have hpos : 0 < 2 * (m + 1) := by omega
    rw [matrixInfNorm_def]; simp only [hpos, ↓reduceDIte]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hrow i).le)
      ((hrow ⟨0, hpos⟩).symm.le.trans (Finset.le_sup'
        (fun i : Fin (2 * (m + 1)) ↦ ∑ j, |pairGraph m i j|) (mem_univ ⟨0, hpos⟩)))
  have hfrob : matrixFrobSq (pairGraph m) = (2 * (m + 1) : ℝ) := by
    rw [matrixFrobSq_def]
    have hsq (i : Fin (2 * (m + 1))) : ∑ j, (pairGraph m i j) ^ 2 = 1 := by
      rw [Fintype.sum_eq_single (Fin.rev i) fun j hj ↦ by simp [pairGraph, hj]]
      simp [pairGraph]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  exact ⟨hsymm, hdiag, hinf, hfrob⟩

private lemma balanced_pair_sq_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (β : ℝ) :
    (1 / 4 : ℝ) * (u ^ 2 + v ^ 2 + 2 * β ^ 2) ≤ (u - β) ^ 2 + (v + β) ^ 2 := by
  rcases le_total 0 β with hβ | hβ
  · nlinarith [sq_nonneg (u - (4 / 3 : ℝ) * β), sq_nonneg β, sq_nonneg v, mul_nonneg hv hβ]
  · nlinarith [sq_nonneg (v + (4 / 3 : ℝ) * β), sq_nonneg β, sq_nonneg u,
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hu) hβ]

private def halfSpin (m : ℕ) : Fin (2 * (m + 1)) → Bool := fun i ↦ decide (i.val < m + 1)

private lemma hasLowRankLatent_one_fin_one {N : ℕ} (θ : ModelParam N 1) :
    HasLowRankLatent 1 θ :=
  (hasLowRankLatent_iff_exists_factorization θ).mpr
    ⟨θ.latents, Matrix.of fun _ _ ↦ 1, by
      ext i t; rw [Fin.eq_zero t, Matrix.mul_apply, Fin.sum_univ_one]; simp⟩

private lemma hasExcitableInterventions_t_eq_one_rank_one (m : ℕ) :
    let θStar : ModelParam (2 * (m + 1)) 1 := ⟨Matrix.of (fun _ _ ↦ 1), 0, 1 / 2, 0⟩
    let z : Fin 1 → Fin (2 * (m + 1)) → Bool := fun _ ↦ halfSpin m
    HasExcitableInterventions 1 1 2 θStar z := by
  intro θStar z; rw [hasExcitableInterventions_iff]; intro θ hθ; rw [mem_paramSpace_iff] at hθ
  let f : Fin (2 * (m + 1)) → ℝ :=
    fun i ↦ ((θ.latents i 0 - 1) + θ.beta * isingSpin (halfSpin m i)) ^ 2
  let g : Fin (2 * (m + 1)) → ℝ := fun i ↦ (θ.latents i 0 - 1) ^ 2 + θ.beta ^ 2
  have hpt (i : Fin (2 * (m + 1))) : (1 / 4 : ℝ) * (g i + g (Fin.rev i)) ≤ f i + f (Fin.rev i) := by
    have hu : 0 ≤ 1 - θ.latents i 0 := by linarith [(abs_le.mp (hθ.1 i 0)).2]
    have hv : 0 ≤ 1 - θ.latents (Fin.rev i) 0 := by linarith [(abs_le.mp (hθ.1 (Fin.rev i) 0)).2]
    by_cases hi : i.val < m + 1
    · have hri : ¬ (Fin.rev i).val < m + 1 := by simp only [Fin.val_rev]; omega
      have h1 := balanced_pair_sq_ge hu hv θ.beta
      dsimp only [f, g, halfSpin]; simp only [hi, hri, decide_true, decide_false, isingSpin_true,
        isingSpin_false]; linarith
    · have hri : (Fin.rev i).val < m + 1 := by simp only [Fin.val_rev]; omega
      have h1 := balanced_pair_sq_ge hv hu θ.beta
      dsimp only [f, g, halfSpin]; simp only [hi, hri, decide_true, decide_false, isingSpin_true,
        isingSpin_false]; linarith
  have hrev_f : ∑ i, f (Fin.rev i) = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  have hrev_g : ∑ i, g (Fin.rev i) = ∑ i, g i := Equiv.sum_comp Fin.revPerm g
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hlhs : ∑ i, (1 / 4 : ℝ) * (g i + g (Fin.rev i)) = (1 / 2 : ℝ) * ∑ i, g i := by
    rw [← Finset.mul_sum, show ∑ i, (g i + g (Fin.rev i)) = (∑ i, g i) + ∑ i, g (Fin.rev i) from
      Finset.sum_add_distrib, hrev_g]; ring
  have hrhs : ∑ i, (f i + f (Fin.rev i)) = 2 * ∑ i, f i := by
    rw [show ∑ i, (f i + f (Fin.rev i)) = (∑ i, f i) + ∑ i, f (Fin.rev i) from
      Finset.sum_add_distrib, hrev_f]; ring
  rw [hlhs, hrhs] at hsum
  have hf_eq : ∑ i, f i =
      matrixFrobSq ((θ.latents - θStar.latents) + (θ.beta - θStar.beta) • intervMatrix z) := by
    rw [matrixFrobSq_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_one]; simp [f, θStar, z, intervMatrix_apply]
  have hg_eq : ∑ i, g i = matrixFrobSq (θ.latents - θStar.latents) +
      ((2 * (m + 1) : ℕ) : ℝ) * (1 : ℝ) * (θ.beta - θStar.beta) ^ 2 := by
    rw [matrixFrobSq_def, show ∑ i, g i = (∑ i, (θ.latents i 0 - 1) ^ 2) + ∑ _i, θ.beta ^ 2 from
      Finset.sum_add_distrib]
    simp only [Fin.sum_univ_one, θStar, Matrix.sub_apply, Matrix.of_apply, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hexp : Real.exp (-2 * 1) ≤ (1 / 4 : ℝ) := by
    rw [show (-2 * 1 : ℝ) = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
    have h4 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by simpa using h4)
  have hrhs_nn : 0 ≤ matrixFrobSq (θ.latents - θStar.latents) +
      ((2 * (m + 1) : ℕ) : ℝ) * (1 : ℝ) * (θ.beta - θStar.beta) ^ 2 :=
    add_nonneg (matrixFrobSq_nonneg _) (by positivity)
  rw [hf_eq, hg_eq] at hsum
  simp only [Nat.cast_one]
  exact (mul_le_mul_of_nonneg_right hexp hrhs_nn).trans (by linarith)

private lemma exists_t_eq_one_bad_mple_rank_one {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (z x : Fin 1 → Fin N → Bool) :
    let x0 : Fin N → Bool := z 0
    let θStar : ModelParam N 1 := ⟨Matrix.of (fun _ _ ↦ 1), 0, 1 / 2, 0⟩
    ∃ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat ∧ 1 / 16 ≤ starredNormSq θHat θStar := by
  intro x0 θStar
  let toP : ((Fin N → ℝ) × ℝ × ℝ × ℝ) → ModelParam N 1 :=
    fun p ↦ ⟨Matrix.of (fun i _ ↦ p.1 i), p.2.1, p.2.2.1, p.2.2.2⟩
  have hobj_sum_only (a : Fin N → ℝ) (β₁ η₁ β₂ η₂ ξ₀ : ℝ) (hsum : β₁ + η₁ = β₂ + η₂) :
      seqMpleObj Γ (toP (a, β₁, ξ₀, η₁)) z x0 x = seqMpleObj Γ (toP (a, β₂, ξ₀, η₂)) z x0 x := by
    have hstep : stepProb Γ (toP (a, β₁, ξ₀, η₁)) z 0 x0 =
        stepProb Γ (toP (a, β₂, ξ₀, η₂)) z 0 x0 := by
      rw [stepProb_def, stepProb_def]; congr 1; ext i
      simp only [extField_def, toP, Matrix.of_apply, x0]
      linear_combination isingSpin (z 0 i) * hsum
    rw [seqMpleObj_def, seqMpleObj_def, Fin.sum_univ_one, Fin.sum_univ_one, prevState_zero,
      seqMpleStep_def, seqMpleStep_def, hstep]
  let K : Set ((Fin N → ℝ) × ℝ × ℝ × ℝ) := (Set.univ.pi fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) ×ˢ
    (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
  have hK_comp : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hK_ne : K.Nonempty := ⟨(0, 0, 0, 0), ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  let g : ((Fin N → ℝ) × ℝ × ℝ × ℝ) → ℝ := fun p ↦ seqMpleObj Γ (toP p) z x0 x
  have hg_eq : g = fun p ↦ ∑ i : Fin N,
      (Real.log (2 * Real.cosh ((∑ j : Fin N, p.2.2.1 * Γ i j * isingSpin (x 0 j)) +
        (p.1 i + (p.2.1 + p.2.2.2) * isingSpin (z 0 i)))) - isingSpin (x 0 i) *
          ((∑ j : Fin N, p.2.2.1 * Γ i j * isingSpin (x 0 j)) +
            (p.1 i + (p.2.1 + p.2.2.2) * isingSpin (z 0 i)))) := by
    ext p; dsimp only [g]
    rw [seqMpleObj_def, Fin.sum_univ_one, prevState_zero,
      seqMpleStep_eq_sum_log_cosh hΓ_symm hΓ_diag]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [siteLocalField_def, isingLocalField_def, extField_def, toP, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, x0]; ring
  have hg_cont : Continuous g := by
    rw [hg_eq]
    have hpt (i : Fin N) : Continuous (fun p : (Fin N → ℝ) × ℝ × ℝ × ℝ ↦
        Real.log (2 * Real.cosh ((∑ j : Fin N, p.2.2.1 * Γ i j * isingSpin (x 0 j)) +
          (p.1 i + (p.2.1 + p.2.2.2) * isingSpin (z 0 i)))) - isingSpin (x 0 i) *
            ((∑ j : Fin N, p.2.2.1 * Γ i j * isingSpin (x 0 j)) +
              (p.1 i + (p.2.1 + p.2.2.2) * isingSpin (z 0 i)))) := by
      have hlin : Continuous (fun p : (Fin N → ℝ) × ℝ × ℝ × ℝ ↦
          (∑ j : Fin N, p.2.2.1 * Γ i j * isingSpin (x 0 j)) +
            (p.1 i + (p.2.1 + p.2.2.2) * isingSpin (z 0 i))) := by fun_prop
      exact (Continuous.log (continuous_const.mul (Real.continuous_cosh.comp hlin))
        fun _ ↦ (mul_pos zero_lt_two (Real.cosh_pos _)).ne').sub (continuous_const.mul hlin)
    fun_prop
  obtain ⟨⟨a₀, β₀, ξ₀, η₀⟩, hmemK, hminK⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
  rw [isMinOn_iff] at hminK
  have hmem_of_K {p : (Fin N → ℝ) × ℝ × ℝ × ℝ} (hp : p ∈ K) : toP p ∈ paramSpace N 1 1 1 :=
    ⟨fun i _ ↦ abs_le.mpr (hp.1 i (Set.mem_univ i)), abs_le.mpr hp.2.1,
      abs_le.mpr hp.2.2.1, abs_le.mpr hp.2.2.2, hasLowRankLatent_one_fin_one _⟩
  have hmple0 : IsSeqMPLE Γ 1 1 z x0 x (toP (a₀, β₀, ξ₀, η₀)) := ⟨hmem_of_K hmemK, fun θ hθ ↦ by
    have hθ_eq : θ = toP (fun i ↦ θ.latents i 0, θ.beta, θ.xi, θ.eta) := by
      ext i t; · (rw [Fin.eq_zero t]; rfl)
      all_goals rfl
    have hle := hminK (fun i ↦ θ.latents i 0, θ.beta, θ.xi, θ.eta)
      ⟨fun i _ ↦ abs_le.mp (hθ.1 i 0), abs_le.mp hθ.2.1, abs_le.mp hθ.2.2.1, abs_le.mp hθ.2.2.2.1⟩
    dsimp only [g] at hle; rwa [← hθ_eq] at hle⟩
  by_cases hsmall : |β₀| < 1 / 4 ∧ |η₀| < 1 / 4
  · let θHat := toP (a₀, β₀ + 1 / 2, ξ₀, η₀ - 1 / 2)
    have hbd1 : β₀ + 1 / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp hsmall.1).1], by linarith [(abs_lt.mp hsmall.1).2]⟩
    have hbd2 : η₀ - 1 / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp hsmall.2).1], by linarith [(abs_lt.mp hsmall.2).2]⟩
    refine ⟨θHat, ⟨hmem_of_K ⟨hmemK.1, hbd1, hmemK.2.2.1, hbd2⟩, fun θ hθ ↦ by
      rw [show seqMpleObj Γ θHat z x0 x = seqMpleObj Γ (toP (a₀, β₀, ξ₀, η₀)) z x0 x from
        hobj_sum_only a₀ (β₀ + 1 / 2) (η₀ - 1 / 2) β₀ η₀ ξ₀ (by ring)]
      exact hmple0.2 θ hθ⟩, ?_⟩
    have hlat_nn : 0 ≤ matrixFrobSq (θHat.latents - θStar.latents) / ((N : ℝ) * (1 : ℝ)) :=
      div_nonneg (matrixFrobSq_nonneg _) (by positivity)
    rw [starredNormSq_def]; dsimp only [θHat, toP, θStar]
    nlinarith [(abs_lt.mp hsmall.1).1, sq_nonneg (ξ₀ - 1 / 2), sq_nonneg (η₀ - 1 / 2 - 0)]
  · refine ⟨toP (a₀, β₀, ξ₀, η₀), hmple0, ?_⟩
    have hlat_nn : 0 ≤
        matrixFrobSq ((toP (a₀, β₀, ξ₀, η₀)).latents - θStar.latents) / ((N : ℝ) * (1 : ℝ)) :=
      div_nonneg (matrixFrobSq_nonneg _) (by positivity)
    rw [starredNormSq_def]; dsimp only [toP, θStar]; rw [not_and_or, not_lt, not_lt] at hsmall
    rcases hsmall with hβ | hη
    · have := pow_le_pow_left₀ (by norm_num) hβ 2
      rw [sq_abs] at this; nlinarith [sq_nonneg (ξ₀ - 1 / 2), sq_nonneg (η₀ - 0)]
    · have := pow_le_pow_left₀ (by norm_num) hη 2
      rw [sq_abs] at this; nlinarith [sq_nonneg (β₀ - 0), sq_nonneg (ξ₀ - 1 / 2)]

/-- Single-step (`T = 1`) non-identifiability in Lemma 7 (`\label{lem:ext_field_identifiability}`)
and Theorem 1 (`\label{thm:param_est}`) under conditioned initial boundary state `x0`:
across an infinite family of interacting `T = 1` sequential Ising models (`N = 2(m + 1)`, `k = 1`,
`B = 1`, `c_exc = 2`, `A* = 1`, `ξ* = 1/2`, `‖Γ‖_F^2 = N`, balanced `z 0 = x0`) satisfying `1 ≤ k`,
`HasLowRankLatent 1`, `HasBoundedInteraction`, and `HasExcitableInterventions 1 1 2`:
1. `θ₁ = (1, 1/2, 1/2, -1/2)` has `extField (θ₁ - θ*) = 0` and identical trajectory law to
   `θ* = (1, 0, 1/2, 0)` while `‖θ₁ - θ*‖_⋆ = 1/2`, and every trajectory `x` admits a sequential
   MPLE `θHat` (`IsSeqMPLE Γ 1 1`) with `‖θHat - θ*‖_⋆ ≥ 1/16`;
2. no constants `c₇, C₇ > 0` satisfy Lemma 7 (`\label{lem:ext_field_identifiability}`) at
   `T = 1, k = 1`;
3. no constant `C_B > 0` bounds `starredNormSq θHat θStar` by
   `C_B * ((k(N + T) log T + log(1/δ)) / (T ‖Γ‖_F^2))` with probability `≥ 1 - δ` at
   `T = 1, k = 1`. -/
theorem erratum_T_eq_one_unidentifiable :
    (∀ m : ℕ,
      ∃ (Γ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
        (θStar θ₁ : ModelParam (2 * (m + 1)) 1)
        (z : Fin 1 → Fin (2 * (m + 1)) → Bool) (x0 : Fin (2 * (m + 1)) → Bool),
        θStar.latents ≠ 0 ∧ θStar.xi ≠ 0 ∧ matrixFrobSq Γ = (2 * (m + 1) : ℝ) ∧
        HasLowRankLatent 1 θStar ∧ HasBoundedInteraction Γ θStar 1 ∧
        HasExcitableInterventions 1 1 2 θStar z ∧ θ₁ ∈ paramSpace (2 * (m + 1)) 1 1 1 ∧
        starredNormSq θ₁ θStar = 1 / 2 ∧ trajProb Γ θ₁ z x0 = trajProb Γ θStar z x0 ∧
        (∀ i, extField (θ₁.sub θStar) z 0 x0 i = 0) ∧
        (∀ x, ∃ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat ∧ 1 / 16 ≤ starredNormSq θHat θStar)) ∧
    (¬ ∃ c₇ > 0, ∃ C₇ > 0, ∀ (N : ℕ) (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar θ : ModelParam N 1) (z : Fin 1 → Fin N → Bool) (x0 : Fin N → Bool),
        HasLowRankLatent 1 θStar → HasBoundedInteraction Γ θStar 1 →
        HasExcitableInterventions 1 1 2 θStar z → θ ∈ paramSpace N 1 1 1 →
        1 - C₇ * Real.exp (-Real.exp (-c₇ * 1) * detDistH Γ θStar θ) ≤
          finProb (trajProb Γ θStar z x0) {x |
            Real.exp (-c₇ * 1) * (matrixFrobSq (θ.latents - θStar.latents) +
              (1 : ℝ) * (N : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)) ≤
              ∑ t : Fin 1, ∑ i : Fin N,
                (extField (θ.sub θStar) z t (prevState x0 x t) i) ^ 2}) ∧
    (¬ ∃ C_B > 0, ∀ (N : ℕ) (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar : ModelParam N 1) (z : Fin 1 → Fin N → Bool) (x0 : Fin N → Bool),
        HasLowRankLatent 1 θStar → HasBoundedInteraction Γ θStar 1 →
        HasExcitableInterventions 1 1 2 θStar z → ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        1 - δ ≤ finProb (trajProb Γ θStar z x0) {x |
          ∀ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat →
            starredNormSq θHat θStar ≤
              C_B * ((((1 : ℕ) : ℝ) * ((N : ℝ) + (1 : ℝ)) * Real.log (1 : ℝ) +
                Real.log (1 / δ)) / ((1 : ℝ) * matrixFrobSq Γ))}) := by
  have hwit_full (m : ℕ) :
      ∃ (Γ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ)
        (θStar θ₁ : ModelParam (2 * (m + 1)) 1)
        (z : Fin 1 → Fin (2 * (m + 1)) → Bool) (x0 : Fin (2 * (m + 1)) → Bool),
        θStar.latents ≠ 0 ∧ θStar.xi ≠ 0 ∧ matrixFrobSq Γ = (2 * (m + 1) : ℝ) ∧
        HasLowRankLatent 1 θStar ∧ HasBoundedInteraction Γ θStar 1 ∧
        HasExcitableInterventions 1 1 2 θStar z ∧ θ₁ ∈ paramSpace (2 * (m + 1)) 1 1 1 ∧
        starredNormSq θ₁ θStar = 1 / 2 ∧ trajProb Γ θ₁ z x0 = trajProb Γ θStar z x0 ∧
        (∀ i, extField (θ₁.sub θStar) z 0 x0 i = 0) ∧
        (∀ x, ∃ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat ∧ 1 / 16 ≤ starredNormSq θHat θStar) ∧
        detDistH Γ θStar θ₁ = (m : ℝ) + 1 ∧
        matrixFrobSq (θ₁.latents - θStar.latents) +
          (1 : ℝ) * ((2 * (m + 1) : ℕ) : ℝ) *
            ((θ₁.beta - θStar.beta) ^ 2 + (θ₁.eta - θStar.eta) ^ 2) = (m : ℝ) + 1 := by
    obtain ⟨hΓ_symm, hΓ_diag, hΓ_inf, hΓ_frob⟩ := pairGraph_props m
    let Γ := pairGraph m
    let θStar : ModelParam (2 * (m + 1)) 1 := ⟨Matrix.of (fun _ _ ↦ 1), 0, 1 / 2, 0⟩
    let θ₁ : ModelParam (2 * (m + 1)) 1 := ⟨Matrix.of (fun _ _ ↦ 1), 1 / 2, 1 / 2, -(1 / 2)⟩
    let z : Fin 1 → Fin (2 * (m + 1)) → Bool := fun _ ↦ halfSpin m
    let x0 : Fin (2 * (m + 1)) → Bool := halfSpin m
    have hA_ne : θStar.latents ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrFun h ⟨0, by omega⟩) 0; simp [θStar] at h0
    have hBound : HasBoundedInteraction Γ θStar 1 :=
      ⟨hΓ_symm, hΓ_diag, hΓ_inf, le_rfl, by simp [θStar]; norm_num,
        fun _ _ ↦ by simp [θStar], by simp [θStar], by simp [θStar]⟩
    have hθ₁_mem : θ₁ ∈ paramSpace (2 * (m + 1)) 1 1 1 :=
      ⟨fun _ _ ↦ by simp [θ₁], by simp [θ₁]; norm_num, by simp [θ₁]; norm_num,
        by simp [θ₁]; norm_num, hasLowRankLatent_one_fin_one θ₁⟩
    have hext_diff (i : Fin (2 * (m + 1))) : extField (θ₁.sub θStar) z 0 x0 i = 0 := by
      rw [extField_def]
      simp only [ModelParam.sub_latents, ModelParam.sub_beta, ModelParam.sub_eta,
        Matrix.sub_apply, θ₁, θStar, Matrix.of_apply, z, x0]; ring
    have htraj_eq : trajProb Γ θ₁ z x0 = trajProb Γ θStar z x0 := by
      ext x; rw [trajProb_def, trajProb_def, markovTrajProb_def, markovTrajProb_def]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rcases Fin.eq_zero t with rfl; rw [prevState_zero, stepProb_def, stepProb_def]
      congr 1; ext i; rw [← sub_eq_zero, ← extField_sub, hext_diff i]
    exact ⟨Γ, θStar, θ₁, z, x0, hA_ne, by simp [θStar], hΓ_frob, hasLowRankLatent_one_fin_one θStar,
      hBound, hasExcitableInterventions_t_eq_one_rank_one m, hθ₁_mem,
      by rw [starredNormSq_def]; simp [θ₁, θStar]; norm_num, htraj_eq, hext_diff,
      exists_t_eq_one_bad_mple_rank_one hΓ_symm hΓ_diag z,
      by rw [detDistH_def, hΓ_frob]; simp [θ₁, θStar]; ring, by simp [θ₁, θStar]; ring⟩
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · obtain ⟨Γ, θStar, θ₁, z, x0, hA, hxi, hfrob, hLow, hBound, hExc, hmem, hnorm, htraj, hext,
      hmple, _, _⟩ := hwit_full m
    exact ⟨Γ, θStar, θ₁, z, x0, hA, hxi, hfrob, hLow, hBound, hExc, hmem, hnorm, htraj, hext, hmple⟩
  · rintro ⟨c₇, _, C₇, hC₇, hlem7⟩
    set m : ℕ := Nat.ceil (C₇ * Real.exp (c₇ * 1))
    obtain ⟨Γ, θStar, θ₁, z, x0, _, _, _, hLow, hBound, hExc, hθ₁_mem, _, _, hext0, _,
      hdetH, hlhs_dist⟩ := hwit_full m
    have hbd := hlem7 (2 * (m + 1)) Γ θStar θ₁ z x0 hLow hBound hExc hθ₁_mem
    have hemp : {x : Fin 1 → Fin (2 * (m + 1)) → Bool |
        Real.exp (-c₇ * 1) * (matrixFrobSq (θ₁.latents - θStar.latents) +
          (1 : ℝ) * ((2 * (m + 1) : ℕ) : ℝ) *
            ((θ₁.beta - θStar.beta) ^ 2 + (θ₁.eta - θStar.eta) ^ 2)) ≤
          ∑ t : Fin 1, ∑ i : Fin (2 * (m + 1)),
            (extField (θ₁.sub θStar) z t (prevState x0 x t) i) ^ 2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, hlhs_dist, Fin.sum_univ_one, prevState_zero, hext0,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hx
        linarith [mul_pos (Real.exp_pos (-c₇ * 1)) (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    rw [hemp, finProb_empty, hdetH] at hbd
    have hmul := mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one (m : ℝ))) (Real.exp_pos (-c₇ * 1))
    have hexp_prod : Real.exp (c₇ * 1) * Real.exp (-c₇ * 1) = 1 := by rw [← Real.exp_add]; simp
    have hexp_gt : C₇ < Real.exp (Real.exp (-c₇ * 1) * ((m : ℝ) + 1)) := by
      nlinarith [hexp_prod, hC₇, Real.add_one_le_exp (Real.exp (-c₇ * 1) * ((m : ℝ) + 1))]
    have hprod_lt1 : C₇ * Real.exp (-Real.exp (-c₇ * 1) * ((m : ℝ) + 1)) < 1 := by
      rw [show -Real.exp (-c₇ * 1) * ((m : ℝ) + 1) =
        -(Real.exp (-c₇ * 1) * ((m : ℝ) + 1)) by ring, Real.exp_neg]
      exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by rw [one_mul]; exact hexp_gt)
    linarith
  · rintro ⟨C_B, hC_B, hthm1⟩
    set m : ℕ := Nat.ceil (8 * C_B * Real.log 4)
    obtain ⟨Γ, θStar, _, z, x0, _, _, hΓ_frob, hLow, hBound, hExc, _, _, _, _, hmple, _, _⟩ :=
      hwit_full m
    have hbd := hthm1 (2 * (m + 1)) Γ θStar z x0 hLow hBound hExc (1 / 4) (by norm_num)
    set rhs : ℝ := C_B * ((((1 : ℕ) : ℝ) * (((2 * (m + 1) : ℕ) : ℝ) + (1 : ℝ)) *
      Real.log (1 : ℝ) + Real.log (1 / (1 / 4 : ℝ))) / ((1 : ℝ) * matrixFrobSq Γ))
    have hrhs_lt : rhs < 1 / 16 := by
      have hrhs_eq : rhs = (C_B * Real.log 4) / (2 * ((m : ℝ) + 1)) := by
        dsimp only [rhs]; rw [hΓ_frob, show (1 / (1 / 4 : ℝ)) = 4 by norm_num]
        simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, one_mul]; ring
      rw [hrhs_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
      linarith [Nat.le_ceil (8 * C_B * Real.log 4), Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    have hemp : {x : Fin 1 → Fin (2 * (m + 1)) → Bool |
        ∀ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat → starredNormSq θHat θStar ≤ rhs} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        obtain ⟨θHat, hHat_mple, hHat_ge⟩ := hmple x; linarith [hx θHat hHat_mple]
    rw [hemp, finProb_empty] at hbd; linarith

end Erratum5

end Papers.arxiv_2607_14940
