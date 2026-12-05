module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13767.Defs

/-!
# Generalization Bounds for Fine-Tuned Feedforward Neural Networks

Formalization of the generalization error bounds for fine-tuned $L$-layer feedforward neural
networks from `arXiv:2606.13767v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including the repaired nonlinear generalization bound, linear and one-layer
specializations, zero-perturbation tightness, and concrete counterexamples to the literal main-text
`P`, `H`, and `\Phi_{W_0}` index formulas.

## Main declarations

* `Papers.«arxiv-2606.13767».mat_add_mulVec_norm_le`,
  `Papers.«arxiv-2606.13767».mat_mulVec_norm_le_spectralNorm`,
  `Papers.«arxiv-2606.13767».lipschitz_activation_zero_bound`: Appendix inequalities (1)–(3).
* `Papers.«arxiv-2606.13767».norm_ffnEval_sub_le`,
  `Papers.«arxiv-2606.13767».norm_ffnEval_sub_delta_le`: recursive tree-collapse perturbation
  bounds for `ffnEval`.
* `Papers.«arxiv-2606.13767».abs_generalizationError_sub_le`,
  `Papers.«arxiv-2606.13767».nonlinearGenBound`,
  `Papers.«arxiv-2606.13767».nonlinearGenBound_nonvacuous`: repaired bound and non-vacuity.
* `Papers.«arxiv-2606.13767».pFactorLiteral_counterexample`,
  `Papers.«arxiv-2606.13767».hFactorLiteral_counterexample`,
  `Papers.«arxiv-2606.13767».phiW0Literal_counterexample`: counterexamples to literal formulas.
* `Papers.«arxiv-2606.13767».linearGenBound`, `Papers.«arxiv-2606.13767».oneLayerLinearGenBound`,
  `Papers.«arxiv-2606.13767».phiDeltaW_eq_zero_of_delta_zero`,
  `Papers.«arxiv-2606.13767».phiW0_eq_zero_of_w0_zero`,
  `Papers.«arxiv-2606.13767».generalizationError_eq_of_delta_zero`: special cases and tightness.

## Source correspondence

* `Sections/3-Theoretical_Insights.tex` (`\label{theorem:nonlinearGenBound}`).
* `Sections/6-Appendix.tex` (`\label{eq:triangle_inequality}`–`\label{eq:zero_inequality}`,
  `\label{subsubsec:proof_of_theorem}`, `\label{corollary:lineargen}`,
  `\label{rmk:lineargenbound}`, `\label{appendix:tightness of bound}`).
-/

public section

open MeasureTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2606_13767

/-! ### 1. Matrix and Activation Norm Inequalities -/

section BasicInequalities

/-- Triangle inequality for matrix-vector multiplication (`\label{eq:triangle_inequality}`). -/
theorem mat_add_mulVec_norm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(A + B).toEuclideanLin x‖ ≤ ‖A.toEuclideanLin x‖ + ‖B.toEuclideanLin x‖ := by
  rw [map_add, LinearMap.add_apply]
  exact norm_add_le _ _

/-- Spectral-norm operator bound `‖A x‖ ≤ ‖A‖₂ ‖x‖` (`\label{eq:norm_bound_inequality}`). -/
theorem mat_mulVec_norm_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ Matrix.spectralNorm A * ‖x‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm A x

/-- Offset-Lipschitz activation bound `‖σ(A x)‖ ≤ L_σ ‖A x‖ + ‖σ(0)‖`
(`\label{eq:zero_inequality}`). -/
theorem lipschitz_activation_zero_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {L_σ : ℝ} {σ : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    (hσ : ∀ u v, ‖σ u - σ v‖ ≤ L_σ * ‖u - v‖)
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖σ (A.toEuclideanLin x)‖ ≤ L_σ * ‖A.toEuclideanLin x‖ + ‖σ 0‖ := by
  have h0 := hσ (A.toEuclideanLin x) 0
  rw [sub_zero] at h0
  calc ‖σ (A.toEuclideanLin x)‖
      = ‖(σ (A.toEuclideanLin x) - σ 0) + σ 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖σ (A.toEuclideanLin x) - σ 0‖ + ‖σ 0‖ := norm_add_le _ _
    _ ≤ L_σ * ‖A.toEuclideanLin x‖ + ‖σ 0‖ := by linarith

end BasicInequalities

/-! ### 2. Binary Bitwise Product Expansion and Tree-Collapse Helpers -/

section BinaryCollapseHelpers

private theorem notPowTwoSubOne_iff (L i : ℕ) :
    NotPowTwoSubOne L i ↔ ∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a - 1 := by
  have h1 : decide (NotPowTwoSubOne L i) =
      @decide (∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a - 1) Finset.decidableDforallFinset := rfl
  rw [← decide_eq_true_eq (p := NotPowTwoSubOne L i), h1,
    @decide_eq_true_eq _ Finset.decidableDforallFinset]

private theorem notPowTwo_iff (L i : ℕ) :
    NotPowTwo L i ↔ ∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a := by
  have h1 : decide (NotPowTwo L i) =
      @decide (∀ a ∈ Finset.Icc 1 L, i ≠ 2 ^ a) Finset.decidableDforallFinset := rfl
  rw [← decide_eq_true_eq (p := NotPowTwo L i), h1,
    @decide_eq_true_eq _ Finset.decidableDforallFinset]

private theorem psiLog_two_pow_add {p s : ℕ} (hs : s < 2 ^ p) : psiLog (2 ^ p + s) = p := by
  rw [psiLog_def]
  have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ, mul_two]
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by omega⟩

private theorem psiLog_bounds {i : ℕ} (hi : 0 < i) :
    2 ^ psiLog i ≤ i ∧ i < 2 ^ (psiLog i + 1) := by
  rw [psiLog_def]
  exact ⟨Nat.pow_log_le_self 2 hi.ne', Nat.lt_pow_succ_log_self (by norm_num) i⟩

private theorem fOffsetTerm_eq_of_psiLog {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
    {i p : ℕ} (hp : psiLog i = p) (hpL : p < L) :
    fOffsetTerm W₀ ΔW L_σ σ i =
      ‖σ ⟨L - p - 1, by omega⟩ 0‖ *
        ∏ j ∈ Finset.Icc 1 p,
          if hj : 1 ≤ j ∧ j ≤ L then L_σ ⟨L - j, by omega⟩ * hFactor W₀ ΔW i j else 0 := by
  rw [fOffsetTerm_def, dite_eq_left (by omega : psiLog i < L)]
  have h1 : (⟨L - psiLog i - 1, by omega⟩ : Fin L) = ⟨L - p - 1, by omega⟩ := by
    ext; simp [hp]
  rw [h1, hp]

private theorem fOffsetTermLiteral_eq_of_psiLog {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
    {i p : ℕ} (hp : psiLog i = p) (hpL : p < L) :
    fOffsetTermLiteral W₀ ΔW L_σ σ i =
      ‖σ ⟨L - p - 1, by omega⟩ 0‖ *
        ∏ j ∈ Finset.Icc 1 p,
          if hj : 1 ≤ j ∧ j ≤ L then
            L_σ ⟨L - j, by omega⟩ * hFactorLiteral W₀ ΔW i j
          else 0 := by
  rw [fOffsetTermLiteral_def, dite_eq_left (by omega : psiLog i < L)]
  have h1 : (⟨L - psiLog i - 1, by omega⟩ : Fin L) = ⟨L - p - 1, by omega⟩ := by
    ext; simp [hp]
  rw [h1, hp]

private def bitProd (a b : ℕ → ℝ) (k s : ℕ) : ℝ :=
  ∏ r ∈ Finset.range k, if (s / 2 ^ r) % 2 = 1 then a r else b r

private theorem bit_add_two_pow_mod {r k s : ℕ} (hr : r < k) :
    ((2 ^ k + s) / 2 ^ r) % 2 = (s / 2 ^ r) % 2 := by
  have hdvd : 2 ^ r ∣ 2 ^ k := Nat.pow_dvd_pow 2 hr.le
  have heven : 2 ∣ 2 ^ k / 2 ^ r := by
    rw [Nat.pow_div hr.le (by norm_num)]
    exact dvd_pow_self 2 (by omega)
  rw [Nat.add_div_of_dvd_right hdvd]
  obtain ⟨m, hm⟩ := heven
  rw [hm, Nat.mul_add_mod]

private theorem bit_two_pow_sub_one {r k : ℕ} (hr : r < k) :
    ((2 ^ k - 1) / 2 ^ r) % 2 = 1 := by
  have hposr : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
  have h1 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hr.le
  have hmul : 2 ^ (k - r) * 2 ^ r = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hr.le]
  have hdecomp : 2 ^ k - 1 = (2 ^ (k - r) - 1) * 2 ^ r + (2 ^ r - 1) := by
    rw [Nat.sub_mul, one_mul, hmul]; omega
  have hdiv : (2 ^ k - 1) / 2 ^ r = 2 ^ (k - r) - 1 := by
    rw [hdecomp, mul_comm, Nat.mul_add_div hposr, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hdiv]
  obtain ⟨m, hm⟩ := dvd_pow_self 2 (show k - r ≠ 0 by omega)
  have : 0 < 2 ^ (k - r) := Nat.pow_pos (by norm_num)
  omega

private theorem bit_compl_div_add {k L s : ℕ} (hk : k < L) (hs : s < 2 ^ L) :
    s / 2 ^ k + (2 ^ L - 1 - s) / 2 ^ k = 2 ^ (L - k) - 1 := by
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  have h2L : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hk.le
  have hmul : 2 ^ (L - k) * 2 ^ k = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hk.le]
  have hdecomp : 2 ^ L - 1 = (2 ^ (L - k) - 1) * 2 ^ k + (2 ^ k - 1) := by
    rw [Nat.sub_mul, one_mul, hmul]; omega
  set t := 2 ^ L - 1 - s
  have hst : s + t = 2 ^ L - 1 := by omega
  have hs_dm := Nat.div_add_mod s (2 ^ k)
  have ht_dm := Nat.div_add_mod t (2 ^ k)
  have hr1 : s % 2 ^ k < 2 ^ k := Nat.mod_lt s h2k
  have hr2 : t % 2 ^ k < 2 ^ k := Nat.mod_lt t h2k
  have hsum_mod : s % 2 ^ k + t % 2 ^ k = 2 ^ k - 1 := by
    by_contra hne
    have hmod : (s + t) % 2 ^ k = (2 ^ L - 1) % 2 ^ k := congrArg (· % 2 ^ k) hst
    have hmodR : (2 ^ L - 1) % 2 ^ k = 2 ^ k - 1 := by
      rw [hdecomp, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mod, hmodR] at hmod
    rcases lt_or_ge (s % 2 ^ k + t % 2 ^ k) (2 ^ k) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hne hmod
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hq : 2 ^ k * (s / 2 ^ k + t / 2 ^ k) = 2 ^ k * (2 ^ (L - k) - 1) := by
    have hadd : 2 ^ k * (s / 2 ^ k) + s % 2 ^ k + (2 ^ k * (t / 2 ^ k) + t % 2 ^ k) =
        2 ^ L - 1 := by omega
    rw [hdecomp, mul_comm (2 ^ (L - k) - 1) (2 ^ k)] at hadd
    linarith
  exact Nat.eq_of_mul_eq_mul_left h2k hq

private theorem bit_compl_mod_two_iff {k L s : ℕ} (hk : k < L) (hs : s < 2 ^ L) :
    ((2 ^ L - 1 - s) / 2 ^ k) % 2 = 1 ↔ (s / 2 ^ k) % 2 ≠ 1 := by
  have hsum := bit_compl_div_add hk hs
  obtain ⟨m, hm⟩ := dvd_pow_self 2 (show L - k ≠ 0 by omega)
  have : 0 < 2 ^ (L - k) := Nat.pow_pos (by norm_num)
  omega

private theorem sum_bitProd_eq_prod_add (a b : ℕ → ℝ) :
    ∀ k : ℕ, ∑ s ∈ Finset.range (2 ^ k), bitProd a b k s = ∏ r ∈ Finset.range k, (a r + b r)
  | 0 => by simp [bitProd]
  | k + 1 => by
      have ih := sum_bitProd_eq_prod_add a b k
      rw [pow_succ, mul_two, Finset.sum_range_add]
      have hleft : ∑ s ∈ Finset.range (2 ^ k), bitProd a b (k + 1) s =
          (∑ s ∈ Finset.range (2 ^ k), bitProd a b k s) * b k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' : s < 2 ^ k := Finset.mem_range.mp hs
        simp only [bitProd, Finset.prod_range_succ, Nat.div_eq_of_lt hs', Nat.zero_mod,
          zero_ne_one, ↓reduceIte]
      have hright : ∑ s ∈ Finset.range (2 ^ k), bitProd a b (k + 1) (2 ^ k + s) =
          (∑ s ∈ Finset.range (2 ^ k), bitProd a b k s) * a k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' : s < 2 ^ k := Finset.mem_range.mp hs
        have htop : ((2 ^ k + s) / 2 ^ k) % 2 = 1 := by
          rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.pow_pos (by norm_num)),
            Nat.div_eq_of_lt hs', add_zero]
        simp only [bitProd, Finset.prod_range_succ, ite_eq_left_iff.mpr (fun h ↦ (h htop).elim)]
        congr 1
        exact Finset.prod_congr rfl fun r hr ↦ by rw [bit_add_two_pow_mod (Finset.mem_range.mp hr)]
      rw [hleft, hright, ih, Finset.prod_range_succ]
      ring

private theorem sum_bitProd_range_sub_one (a b : ℕ → ℝ) (k : ℕ) :
    ∑ s ∈ Finset.range (2 ^ k - 1), bitProd a b k s =
      ∏ r ∈ Finset.range k, (a r + b r) - ∏ r ∈ Finset.range k, a r := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsplit : ∑ s ∈ Finset.range (2 ^ k), bitProd a b k s =
      ∑ s ∈ Finset.range (2 ^ k - 1), bitProd a b k s + bitProd a b k (2 ^ k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Finset.sum_range_succ]
  have hlast : bitProd a b k (2 ^ k - 1) = ∏ r ∈ Finset.range k, a r := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [bit_two_pow_sub_one (Finset.mem_range.mp hr)]
    exact ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
  rw [sum_bitProd_eq_prod_add, hlast] at hsplit
  linarith

private theorem sum_prod_pFactor_eq {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) :
    ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j =
      ∏ r : Fin L, (Matrix.spectralNorm (W₀ r) + Matrix.spectralNorm (ΔW r)) -
        ∏ r : Fin L, Matrix.spectralNorm (W₀ r) := by
  let a : ℕ → ℝ := fun r ↦ if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0
  let b : ℕ → ℝ := fun r ↦ if hr : r < L then Matrix.spectralNorm (ΔW ⟨r, hr⟩) else 0
  have hbij : ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j =
      ∑ s ∈ Finset.range (2 ^ L - 1), bitProd a b L s := by
    refine Finset.sum_bij' (fun i _ ↦ i - 1) (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro _ _; omega
    · intro i _
      refine Finset.prod_bij' (fun j _ ↦ L - j) (fun r _ ↦ L - r) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro r hr; rw [Finset.mem_range] at hr; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [pFactor_def, dite_eq_left hj]
        simp only [a, b, dite_eq_left (show L - j < L by omega)]
  rw [hbij, sum_bitProd_range_sub_one]
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range (fun r ↦ a r + b r)]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [a, b, r.isLt]
  · rw [← Fin.prod_univ_eq_prod_range a]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [a, r.isLt]

private theorem mem_filter_notPowTwoSubOne_iff (L i : ℕ) :
    i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L) ↔
      ∃ p ∈ Finset.Ico 1 L, ∃ s ∈ Finset.range (2 ^ p - 1), i = 2 ^ p + s := by
  rw [Finset.mem_filter, Finset.mem_Icc, notPowTwoSubOne_iff]
  constructor
  · rintro ⟨⟨hi1, hi2⟩, hnot⟩
    have hL2 : 2 ≤ L := by
      by_contra hlt
      rcases (by omega : L = 0 ∨ L = 1) with rfl | rfl <;> norm_num at hi2 <;> omega
    have hi_lt : i < 2 ^ L := by
      have : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2; omega
    have hp_b := psiLog_bounds (by omega : 0 < i)
    set p := psiLog i
    have hp_le : 2 ^ p ≤ i := hp_b.1
    have hp_lt : i < 2 ^ (p + 1) := hp_b.2
    have hpL : p < L := by
      by_contra hge
      have : 2 ^ L ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      rw [hpz, pow_one] at hp_lt
      exact hnot 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by omega)
    have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    refine ⟨p, Finset.mem_Ico.mpr ⟨hp1, hpL⟩, i - 2 ^ p, Finset.mem_range.mpr ?_, by omega⟩
    by_contra hge
    have : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ, mul_two]
    exact hnot (p + 1) (Finset.mem_Icc.mpr ⟨by omega, hpL⟩) (by omega)
  · rintro ⟨p, hp, s, hs, rfl⟩
    rw [Finset.mem_Ico] at hp
    rw [Finset.mem_range] at hs
    have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    have h2pL : 2 ^ (p + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hp.2
    have h2p2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ, mul_two]
    refine ⟨⟨by omega, by omega⟩, fun a ha heq ↦ ?_⟩
    rw [Finset.mem_Icc] at ha
    have h2a_ge : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
    have h2a1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
    have h2a_eq : 2 ^ a = 2 ^ (a - 1) + 2 ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha.1, pow_succ, mul_two]
    have hlog2 : Nat.log 2 (2 ^ a - 1) = a - 1 :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by omega⟩
    have hlog1 : psiLog (2 ^ p + s) = p := psiLog_two_pow_add (by omega)
    have ha_eq : a = p + 1 := by
      have h := congrArg (Nat.log 2) heq
      rw [psiLog_def] at hlog1; rw [hlog1, hlog2] at h; omega
    rw [ha_eq] at heq; omega

private theorem mem_filter_notPowTwo_iff (L i : ℕ) :
    i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L) ↔
      ∃ p ∈ Finset.Ico 1 L, ∃ s ∈ Finset.range (2 ^ p - 1), i = 2 ^ p + (2 ^ p - 1 - s) := by
  rw [Finset.mem_filter, Finset.mem_Icc, notPowTwo_iff]
  constructor
  · rintro ⟨⟨hi1, hi2⟩, hnot⟩
    have hL2 : 2 ≤ L := by
      by_contra hlt
      rcases (by omega : L = 0 ∨ L = 1) with rfl | rfl <;> norm_num at hi2 <;> omega
    have hp_b := psiLog_bounds (by omega : 0 < i)
    set p := psiLog i
    have hp_le : 2 ^ p ≤ i := hp_b.1
    have hp_lt : i < 2 ^ (p + 1) := hp_b.2
    have hpL : p < L := by
      by_contra hge
      have : 2 ^ L ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      rw [hpz, pow_one] at hp_lt; omega
    have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    have hi_ne : i ≠ 2 ^ p := hnot p (Finset.mem_Icc.mpr ⟨hp1, hpL.le⟩)
    have h2p2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
    refine ⟨p, Finset.mem_Ico.mpr ⟨hp1, hpL⟩, 2 ^ (p + 1) - 1 - i, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · omega
  · rintro ⟨p, hp, s, hs, rfl⟩
    rw [Finset.mem_Ico] at hp
    rw [Finset.mem_range] at hs
    have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    have h2pL : 2 ^ (p + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hp.2
    have h2p2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ, mul_two]
    refine ⟨⟨by omega, by omega⟩, fun a ha heq ↦ ?_⟩
    have hlog1 : psiLog (2 ^ p + (2 ^ p - 1 - s)) = p := psiLog_two_pow_add (by omega)
    have ha_eq : a = p := by
      have h := congrArg (Nat.log 2) heq
      rw [psiLog_def] at hlog1
      rw [hlog1, Nat.log_pow (by norm_num)] at h
      exact h.symm
    rw [ha_eq] at heq; omega

private theorem sum_fOffsetTerm_eq {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
        fOffsetTerm W₀ ΔW L_σ σ i =
      ∑ m ∈ Finset.range L,
        (if hm : m < L then ‖σ ⟨m, hm⟩ 0‖ else 0) *
          (∏ r ∈ Finset.Ico (m + 1) L, if hr : r < L then L_σ ⟨r, hr⟩ else 0) *
          (∏ r ∈ Finset.Ico (m + 1) L,
              ((if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0) +
               (if hr : r < L then Matrix.spectralNorm (ΔW ⟨r, hr⟩) else 0)) -
            ∏ r ∈ Finset.Ico (m + 1) L,
              if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0) := by
  let a : ℕ → ℝ := fun r ↦ if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0
  let b : ℕ → ℝ := fun r ↦ if hr : r < L then Matrix.spectralNorm (ΔW ⟨r, hr⟩) else 0
  let ell : ℕ → ℝ := fun r ↦ if hr : r < L then L_σ ⟨r, hr⟩ else 0
  let z : ℕ → ℝ := fun m ↦ if hm : m < L then ‖σ ⟨m, hm⟩ 0‖ else 0
  have hpart :
      ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
          fOffsetTerm W₀ ΔW L_σ σ i =
        ∑ p ∈ Finset.Ico 1 L, ∑ s ∈ Finset.range (2 ^ p - 1),
          fOffsetTerm W₀ ΔW L_σ σ (2 ^ p + s) := by
    trans ∑ x ∈ (Finset.Ico 1 L).sigma (fun p ↦ Finset.range (2 ^ p - 1)),
        fOffsetTerm W₀ ΔW L_σ σ (2 ^ x.1 + x.2)
    · refine Finset.sum_bij'
        (fun i _ ↦ ⟨psiLog i, i - 2 ^ psiLog i⟩) (fun x _ ↦ 2 ^ x.1 + x.2) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨p, hp, s, hs, rfl⟩ := (mem_filter_notPowTwoSubOne_iff L i).mp hi
        have hs' := Finset.mem_range.mp hs
        rw [psiLog_two_pow_add (p := p) (s := s) (by omega), Nat.add_sub_cancel_left]
        exact Finset.mem_sigma.mpr ⟨hp, hs⟩
      · intro x hx
        rw [Finset.mem_sigma] at hx
        exact (mem_filter_notPowTwoSubOne_iff L _).mpr ⟨x.1, hx.1, x.2, hx.2, rfl⟩
      · intro i hi
        obtain ⟨p, _, s, hs, rfl⟩ := (mem_filter_notPowTwoSubOne_iff L i).mp hi
        have hs' := Finset.mem_range.mp hs
        dsimp only; rw [psiLog_two_pow_add (p := p) (s := s) (by omega)]; omega
      · intro ⟨p, s⟩ hx
        rw [Finset.mem_sigma] at hx; dsimp only at hx ⊢
        have hs' := Finset.mem_range.mp hx.2
        rw [psiLog_two_pow_add (p := p) (s := s) (by omega), Nat.add_sub_cancel_left]
      · intro i hi
        obtain ⟨p, _, s, hs, rfl⟩ := (mem_filter_notPowTwoSubOne_iff L i).mp hi
        have hs' := Finset.mem_range.mp hs
        dsimp only; rw [psiLog_two_pow_add (p := p) (s := s) (by omega), Nat.add_sub_cancel_left]
    · exact (Finset.sum_sigma' (Finset.Ico 1 L) (fun p ↦ Finset.range (2 ^ p - 1))
        (fun p s ↦ fOffsetTerm W₀ ΔW L_σ σ (2 ^ p + s))).symm
  rw [hpart]
  have hinner : ∀ p ∈ Finset.Ico 1 L,
      ∑ s ∈ Finset.range (2 ^ p - 1), fOffsetTerm W₀ ΔW L_σ σ (2 ^ p + s) =
        z (L - 1 - p) * (∏ r ∈ Finset.Ico (L - p) L, ell r) *
          (∏ r ∈ Finset.Ico (L - p) L, (a r + b r) - ∏ r ∈ Finset.Ico (L - p) L, a r) := by
    intro p hp
    rw [Finset.mem_Ico] at hp
    have hsum_s : ∑ s ∈ Finset.range (2 ^ p - 1), fOffsetTerm W₀ ΔW L_σ σ (2 ^ p + s) =
        z (L - 1 - p) * (∏ r ∈ Finset.Ico (L - p) L, ell r) *
          ∑ s ∈ Finset.range (2 ^ p - 1),
            bitProd (fun q ↦ a (L - p + q)) (fun q ↦ b (L - p + q)) p s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' := Finset.mem_range.mp hs
      have hlog := psiLog_two_pow_add (p := p) (s := s) (by omega)
      rw [fOffsetTerm_eq_of_psiLog W₀ ΔW L_σ σ hlog hp.2]
      have hz : ‖σ ⟨L - p - 1, by omega⟩ 0‖ = z (L - 1 - p) := by
        simp only [z, dite_eq_left (by omega : L - 1 - p < L)]
        exact congrArg (fun i : Fin L ↦ ‖σ i 0‖) (Fin.ext (Nat.sub_right_comm L p 1))
      rw [hz, mul_assoc]
      congr 1
      have hprod_split :
          ∏ j ∈ Finset.Icc 1 p,
            (if hj : 1 ≤ j ∧ j ≤ L then
              L_σ ⟨L - j, by omega⟩ * hFactor W₀ ΔW (2 ^ p + s) j else 0) =
          (∏ j ∈ Finset.Icc 1 p,
            if hj : 1 ≤ j ∧ j ≤ L then L_σ ⟨L - j, by omega⟩ else 0) *
          (∏ j ∈ Finset.Icc 1 p, hFactor W₀ ΔW (2 ^ p + s) j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjm := Finset.mem_Icc.mp hj
        have hjl : 1 ≤ j ∧ j ≤ L := ⟨hjm.1, by omega⟩
        rw [dite_eq_left hjl, dite_eq_left hjl]
      rw [hprod_split]
      congr 1
      · refine Finset.prod_bij' (fun j _ ↦ L - j) (fun r _ ↦ L - r) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
        · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_Icc]; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro r hr; rw [Finset.mem_Ico] at hr; omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [dite_eq_left (⟨hj.1, by omega⟩ : 1 ≤ j ∧ j ≤ L)]
          simp only [ell, dite_eq_left (by omega : L - j < L)]
      · refine Finset.prod_bij' (fun j _ ↦ p - j) (fun q _ ↦ p - q) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro q hq; rw [Finset.mem_range] at hq; rw [Finset.mem_Icc]; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro q hq; rw [Finset.mem_range] at hq; omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [hFactor_def, dite_eq_left (⟨hj.1, by omega⟩ : 1 ≤ j ∧ j ≤ L), hlog,
            bit_add_two_pow_mod (r := p - j) (k := p) (s := s) (by omega)]
          simp only [a, b, show L - p + (p - j) = L - j by omega,
            dite_eq_left (by omega : L - j < L)]
    rw [hsum_s, sum_bitProd_range_sub_one]
    have hshift (f : ℕ → ℝ) :
        ∏ q ∈ Finset.range p, f (L - p + q) = ∏ r ∈ Finset.Ico (L - p) L, f r := by
      refine Finset.prod_bij' (fun q _ ↦ L - p + q) (fun r _ ↦ r - (L - p)) ?_ ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_range] at hq; rw [Finset.mem_Ico]; omega
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro _ _; omega
      · intro r hr; rw [Finset.mem_Ico] at hr; omega
      · intro _ _; rfl
    rw [hshift (fun r ↦ a r + b r), hshift a]
  rw [Finset.sum_congr rfl hinner]
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp
  · have hsplit_range :
        ∑ m ∈ Finset.range L, z m * (∏ r ∈ Finset.Ico (m + 1) L, ell r) *
            (∏ r ∈ Finset.Ico (m + 1) L, (a r + b r) - ∏ r ∈ Finset.Ico (m + 1) L, a r) =
        ∑ m ∈ Finset.range (L - 1), z m * (∏ r ∈ Finset.Ico (m + 1) L, ell r) *
            (∏ r ∈ Finset.Ico (m + 1) L, (a r + b r) - ∏ r ∈ Finset.Ico (m + 1) L, a r) := by
      have hLsucc : (L - 1) + 1 = L := Nat.sub_add_cancel hLpos
      conv_lhs => rw [← hLsucc, Finset.sum_range_succ]
      simp [hLsucc]
    rw [hsplit_range]
    refine Finset.sum_bij' (fun p _ ↦ L - 1 - p) (fun m _ ↦ L - 1 - m) ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_Ico] at hp; rw [Finset.mem_range]; omega
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
    · intro p hp; rw [Finset.mem_Ico] at hp; omega
    · intro m hm; rw [Finset.mem_range] at hm; omega
    · intro p hp; rw [Finset.mem_Ico] at hp; rw [show L - 1 - p + 1 = L - p by omega]

private theorem tree_upper_alg (a b ell z : ℕ → ℝ) (C : ℝ) (k : ℕ) :
    ell k * (a k + b k) *
      (C * (∏ r ∈ Finset.range k, ell r) * (∏ r ∈ Finset.range k, (a r + b r)) +
        ∑ m ∈ Finset.range k,
          z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) * (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r))) +
      z k =
    C * (∏ r ∈ Finset.range (k + 1), ell r) * (∏ r ∈ Finset.range (k + 1), (a r + b r)) +
      ∑ m ∈ Finset.range (k + 1),
        z m * (∏ r ∈ Finset.Ico (m + 1) (k + 1), ell r) *
          (∏ r ∈ Finset.Ico (m + 1) (k + 1), (a r + b r)) := by
  rw [mul_add, Finset.mul_sum, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.sum_range_succ]
  have hsum :
      ∑ m ∈ Finset.range k, ell k * (a k + b k) *
        (z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) * (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r))) =
      ∑ m ∈ Finset.range k,
        z m * (∏ r ∈ Finset.Ico (m + 1) (k + 1), ell r) *
          (∏ r ∈ Finset.Ico (m + 1) (k + 1), (a r + b r)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    rw [Finset.prod_Ico_succ_top hm', Finset.prod_Ico_succ_top hm']
    ring
  rw [hsum]
  simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
  ring

private theorem tree_diff_alg (a b ell z : ℕ → ℝ) (C : ℝ) (k : ℕ) :
    ell k * b k *
      (C * (∏ r ∈ Finset.range k, ell r) * (∏ r ∈ Finset.range k, (a r + b r)) +
        ∑ m ∈ Finset.range k,
          z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) * (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r))) +
    ell k * a k *
      (C * (∏ r ∈ Finset.range k, ell r) *
          (∏ r ∈ Finset.range k, (a r + b r) - ∏ r ∈ Finset.range k, a r) +
        ∑ m ∈ Finset.range k,
          z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
            (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r) - ∏ r ∈ Finset.Ico (m + 1) k, a r)) =
    C * (∏ r ∈ Finset.range (k + 1), ell r) *
        (∏ r ∈ Finset.range (k + 1), (a r + b r) - ∏ r ∈ Finset.range (k + 1), a r) +
      ∑ m ∈ Finset.range (k + 1),
        z m * (∏ r ∈ Finset.Ico (m + 1) (k + 1), ell r) *
          (∏ r ∈ Finset.Ico (m + 1) (k + 1), (a r + b r) -
            ∏ r ∈ Finset.Ico (m + 1) (k + 1), a r) := by
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.sum_range_succ, add_add_add_comm, ← Finset.sum_add_distrib]
  have hsum :
      ∑ m ∈ Finset.range k,
        (ell k * b k * (z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
            (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r))) +
         ell k * a k * (z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
            (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r) - ∏ r ∈ Finset.Ico (m + 1) k, a r))) =
      ∑ m ∈ Finset.range k,
        z m * (∏ r ∈ Finset.Ico (m + 1) (k + 1), ell r) *
          (∏ r ∈ Finset.Ico (m + 1) (k + 1), (a r + b r) -
            ∏ r ∈ Finset.Ico (m + 1) (k + 1), a r) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    rw [Finset.prod_Ico_succ_top hm', Finset.prod_Ico_succ_top hm', Finset.prod_Ico_succ_top hm']
    ring
  rw [hsum]
  simp only [Finset.Ico_self, Finset.prod_empty, sub_self, mul_zero, add_zero]
  ring

private theorem norm_ffnEvalUpTo_sub_le_aux {L : ℕ} {d : Fin (L + 1) → ℕ}
    {C : ℝ} (W₀ ΔW : LayerWeights L d) {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ C) (hσ : AreActivationsLipschitz L_σ σ) :
    let a : ℕ → ℝ := fun r ↦ if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0
    let b : ℕ → ℝ := fun r ↦ if hr : r < L then Matrix.spectralNorm (ΔW ⟨r, hr⟩) else 0
    let ell : ℕ → ℝ := fun r ↦ if hr : r < L then L_σ ⟨r, hr⟩ else 0
    let z : ℕ → ℝ := fun m ↦ if hm : m < L then ‖σ ⟨m, hm⟩ 0‖ else 0
    ∀ (k : ℕ) (hk : k ≤ L),
      ‖ffnEvalUpTo L d (W₀ + ΔW) σ k hk x‖ ≤
          C * (∏ r ∈ Finset.range k, ell r) * (∏ r ∈ Finset.range k, (a r + b r)) +
            ∑ m ∈ Finset.range k,
              z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
                (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r)) ∧
      ‖ffnEvalUpTo L d (W₀ + ΔW) σ k hk x - ffnEvalUpTo L d W₀ σ k hk x‖ ≤
          C * (∏ r ∈ Finset.range k, ell r) *
              (∏ r ∈ Finset.range k, (a r + b r) - ∏ r ∈ Finset.range k, a r) +
            ∑ m ∈ Finset.range k,
              z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
                (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r) -
                  ∏ r ∈ Finset.Ico (m + 1) k, a r) := by
  intro a b ell z k
  have hσ_lip := (areActivationsLipschitz_iff L_σ σ).mp hσ
  induction k with
  | zero =>
      intro hk
      have hzx : ffnEvalUpTo L d (W₀ + ΔW) σ 0 hk x = ffnEvalUpTo L d W₀ σ 0 hk x :=
        (ffnEvalUpTo_zero _ _ _ _ hk x).trans (ffnEvalUpTo_zero _ _ _ _ hk x).symm
      rw [hzx, sub_self, norm_zero]
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, Finset.sum_empty, add_zero,
        sub_self, mul_zero]
      exact ⟨(congrArg norm (ffnEvalUpTo_zero _ _ _ _ hk x)) ▸ hx, le_rfl⟩
  | succ k ih =>
      intro hk
      have hk_lt : k < L := hk
      have hk_le : k ≤ L := Nat.le_of_lt hk
      obtain ⟨ihU, ihD⟩ := ih hk_le
      set idx : Fin L := ⟨k, hk⟩
      set u := ffnEvalUpTo L d (W₀ + ΔW) σ k hk_le x
      set v := ffnEvalUpTo L d W₀ σ k hk_le x
      have ha_eq : Matrix.spectralNorm (W₀ idx) = a k := by simp [a, hk_lt, idx]
      have hb_eq : Matrix.spectralNorm (ΔW idx) = b k := by simp [b, hk_lt, idx]
      have hℓ_eq : L_σ idx = ell k := by simp [ell, hk_lt, idx]
      have hz_eq : ‖σ idx 0‖ = z k := by simp [z, hk_lt, idx]
      have hℓ_nonneg : 0 ≤ ell k := hℓ_eq ▸ (hσ_lip idx).1
      have ha_nonneg : 0 ≤ a k := ha_eq ▸ Matrix.spectralNorm_nonneg (W₀ idx)
      have hb_nonneg : 0 ≤ b k := hb_eq ▸ Matrix.spectralNorm_nonneg (ΔW idx)
      have hU_step : ‖ffnEvalUpTo L d (W₀ + ΔW) σ (k + 1) hk x‖ ≤
          ell k * (a k + b k) *
            (C * (∏ r ∈ Finset.range k, ell r) * (∏ r ∈ Finset.range k, (a r + b r)) +
              ∑ m ∈ Finset.range k, z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
                (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r))) + z k := by
        rw [ffnEvalUpTo_succ]
        have hact := lipschitz_activation_zero_bound (hσ_lip idx).2 ((W₀ + ΔW) idx) u
        rw [hℓ_eq, hz_eq] at hact
        have hadd : ‖((W₀ + ΔW) idx).toEuclideanLin u‖ ≤ (a k + b k) * ‖u‖ := by
          have htri := mat_add_mulVec_norm_le (W₀ idx) (ΔW idx) u
          have h1 := mat_mulVec_norm_le_spectralNorm (W₀ idx) u
          have h2 := mat_mulVec_norm_le_spectralNorm (ΔW idx) u
          rw [ha_eq] at h1; rw [hb_eq] at h2
          change ‖(W₀ idx + ΔW idx).toEuclideanLin u‖ ≤ (a k + b k) * ‖u‖; linarith
        have hmul := mul_le_mul_of_nonneg_left hadd hℓ_nonneg
        have hmulU := mul_le_mul_of_nonneg_left ihU
          (mul_nonneg hℓ_nonneg (add_nonneg ha_nonneg hb_nonneg))
        linarith
      have hD_step : ‖ffnEvalUpTo L d (W₀ + ΔW) σ (k + 1) hk x -
            ffnEvalUpTo L d W₀ σ (k + 1) hk x‖ ≤
          ell k * b k *
            (C * (∏ r ∈ Finset.range k, ell r) * (∏ r ∈ Finset.range k, (a r + b r)) +
              ∑ m ∈ Finset.range k, z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
                (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r))) +
          ell k * a k *
            (C * (∏ r ∈ Finset.range k, ell r) *
                (∏ r ∈ Finset.range k, (a r + b r) - ∏ r ∈ Finset.range k, a r) +
              ∑ m ∈ Finset.range k, z m * (∏ r ∈ Finset.Ico (m + 1) k, ell r) *
                (∏ r ∈ Finset.Ico (m + 1) k, (a r + b r) -
                  ∏ r ∈ Finset.Ico (m + 1) k, a r)) := by
        rw [ffnEvalUpTo_succ, ffnEvalUpTo_succ]
        have hact := (hσ_lip idx).2 (((W₀ + ΔW) idx).toEuclideanLin u)
          ((W₀ idx).toEuclideanLin v)
        rw [hℓ_eq] at hact
        have hlin : ((W₀ + ΔW) idx).toEuclideanLin u - (W₀ idx).toEuclideanLin v =
            (ΔW idx).toEuclideanLin u + (W₀ idx).toEuclideanLin (u - v) := by
          change (W₀ idx + ΔW idx).toEuclideanLin u - (W₀ idx).toEuclideanLin v = _
          rw [map_add, LinearMap.add_apply, map_sub]; abel
        have hnorm : ‖((W₀ + ΔW) idx).toEuclideanLin u - (W₀ idx).toEuclideanLin v‖ ≤
            b k * ‖u‖ + a k * ‖u - v‖ := by
          rw [hlin]
          have htri := norm_add_le ((ΔW idx).toEuclideanLin u) ((W₀ idx).toEuclideanLin (u - v))
          have h1 := mat_mulVec_norm_le_spectralNorm (ΔW idx) u
          have h2 := mat_mulVec_norm_le_spectralNorm (W₀ idx) (u - v)
          rw [hb_eq] at h1; rw [ha_eq] at h2; linarith
        have hmul1 := mul_le_mul_of_nonneg_left hnorm hℓ_nonneg
        have hmulU := mul_le_mul_of_nonneg_left ihU (mul_nonneg hℓ_nonneg hb_nonneg)
        have hmulD := mul_le_mul_of_nonneg_left ihD (mul_nonneg hℓ_nonneg ha_nonneg)
        linarith
      exact ⟨hU_step.trans_eq (tree_upper_alg a b ell z C k),
        hD_step.trans_eq (tree_diff_alg a b ell z C k)⟩

private theorem sum_prod_pFactor_swap {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) :
    ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor ΔW W₀ i j =
      ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j := by
  refine Finset.sum_bij' (fun i _ ↦ 2 ^ L + 1 - i) (fun i' _ ↦ 2 ^ L + 1 - i') ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i' hi'; rw [Finset.mem_Icc] at hi' ⊢; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega
  · intro i' hi'; rw [Finset.mem_Icc] at hi'; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [pFactor_def, pFactor_def, dite_eq_left hj, dite_eq_left hj,
      show (2 ^ L + 1 - i) - 1 = 2 ^ L - 1 - (i - 1) by omega]
    have hcompl := bit_compl_mod_two_iff (k := L - j) (L := L) (s := i - 1) (by omega) (by omega)
    by_cases hbit : ((i - 1) / 2 ^ (L - j)) % 2 = 1
    · have hbit' : ((2 ^ L - 1 - (i - 1)) / 2 ^ (L - j)) % 2 ≠ 1 := fun h ↦ hcompl.mp h hbit
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hbit).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hbit' h).elim)]
    · have hbit' : ((2 ^ L - 1 - (i - 1)) / 2 ^ (L - j)) % 2 = 1 := hcompl.mpr hbit
      rw [ite_eq_right_iff.mpr (fun h ↦ (hbit h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hbit').elim)]

private theorem sum_fOffsetTerm_swap {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L), fOffsetTerm ΔW W₀ L_σ σ i =
      ∑ i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L), fOffsetTerm W₀ ΔW L_σ σ i := by
  refine Finset.sum_bij'
    (fun i _ ↦ 3 * 2 ^ psiLog i - 1 - i) (fun i' _ ↦ 3 * 2 ^ psiLog i' - 1 - i') ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨p, hp, s, hs, rfl⟩ := (mem_filter_notPowTwoSubOne_iff L i).mp hi
    have hs' := Finset.mem_range.mp hs
    rw [psiLog_two_pow_add (p := p) (s := s) (by omega),
      show 3 * 2 ^ p - 1 - (2 ^ p + s) = 2 ^ p + (2 ^ p - 1 - s) by omega]
    exact (mem_filter_notPowTwo_iff L _).mpr ⟨p, hp, s, hs, rfl⟩
  · intro i' hi'
    obtain ⟨p, hp, s, hs, rfl⟩ := (mem_filter_notPowTwo_iff L i').mp hi'
    have hs' := Finset.mem_range.mp hs
    rw [psiLog_two_pow_add (p := p) (s := 2 ^ p - 1 - s) (by omega),
      show 3 * 2 ^ p - 1 - (2 ^ p + (2 ^ p - 1 - s)) = 2 ^ p + s by omega]
    exact (mem_filter_notPowTwoSubOne_iff L _).mpr ⟨p, hp, s, hs, rfl⟩
  · intro i hi
    obtain ⟨p, _, s, hs, rfl⟩ := (mem_filter_notPowTwoSubOne_iff L i).mp hi
    have hs' := Finset.mem_range.mp hs
    rw [psiLog_two_pow_add (p := p) (s := s) (by omega),
      show 3 * 2 ^ p - 1 - (2 ^ p + s) = 2 ^ p + (2 ^ p - 1 - s) by omega,
      psiLog_two_pow_add (p := p) (s := 2 ^ p - 1 - s) (by omega)]
    omega
  · intro i' hi'
    obtain ⟨p, _, s, hs, rfl⟩ := (mem_filter_notPowTwo_iff L i').mp hi'
    have hs' := Finset.mem_range.mp hs
    rw [psiLog_two_pow_add (p := p) (s := 2 ^ p - 1 - s) (by omega),
      show 3 * 2 ^ p - 1 - (2 ^ p + (2 ^ p - 1 - s)) = 2 ^ p + s by omega,
      psiLog_two_pow_add (p := p) (s := s) (by omega)]
    omega
  · intro i hi
    obtain ⟨p, hp, s, hs, rfl⟩ := (mem_filter_notPowTwoSubOne_iff L i).mp hi
    rw [Finset.mem_Ico] at hp
    have hs' := Finset.mem_range.mp hs
    have hlog1 : psiLog (2 ^ p + s) = p := psiLog_two_pow_add (p := p) (s := s) (by omega)
    have hi'_eq : 3 * 2 ^ p - 1 - (2 ^ p + s) = 2 ^ p + (2 ^ p - 1 - s) := by omega
    have hlog2 : psiLog (3 * 2 ^ p - 1 - (2 ^ p + s)) = p := by
      rw [hi'_eq]; exact psiLog_two_pow_add (p := p) (s := 2 ^ p - 1 - s) (by omega)
    rw [hlog1, fOffsetTerm_eq_of_psiLog ΔW W₀ L_σ σ hlog1 hp.2,
      fOffsetTerm_eq_of_psiLog W₀ ΔW L_σ σ hlog2 hp.2]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hjl : 1 ≤ j ∧ j ≤ L := ⟨hj.1, by omega⟩
    rw [dite_eq_left hjl, dite_eq_left hjl]
    congr 1
    rw [hFactor_def, hFactor_def, dite_eq_left hjl, dite_eq_left hjl, hlog1, hlog2, hi'_eq,
      bit_add_two_pow_mod (r := p - j) (k := p) (s := s) (by omega),
      bit_add_two_pow_mod (r := p - j) (k := p) (s := 2 ^ p - 1 - s) (by omega)]
    have hcompl := bit_compl_mod_two_iff (k := p - j) (L := p) (s := s) (by omega) (by omega)
    by_cases hbit : (s / 2 ^ (p - j)) % 2 = 1
    · have hbit' : ((2 ^ p - 1 - s) / 2 ^ (p - j)) % 2 ≠ 1 := fun h ↦ hcompl.mp h hbit
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hbit).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hbit' h).elim)]
    · have hbit' : ((2 ^ p - 1 - s) / 2 ^ (p - j)) % 2 = 1 := hcompl.mpr hbit
      rw [ite_eq_right_iff.mpr (fun h ↦ (hbit h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hbit').elim)]

end BinaryCollapseHelpers

/-! ### 3. Perturbation Bounds for `ffnEval` -/

section PerturbationBounds

/-- Symmetry between `phiDeltaW` with swapped arguments and `phiW0`. -/
theorem phiDeltaW_swap_eq_phiW0 {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    phiDeltaW C L_L ΔW W₀ L_σ σ = phiW0 C L_L W₀ ΔW L_σ σ := by
  rw [phiDeltaW_def, phiW0_def, sum_prod_pFactor_swap, sum_fOffsetTerm_swap]

/-- Recursive tree-collapse upper bound on `‖ffnEval L d (W₀ + ΔW) σ x - ffnEval L d W₀ σ x‖`
(`\label{subsubsec:proof_of_theorem}`). -/
theorem norm_ffnEval_sub_le {L : ℕ} {d : Fin (L + 1) → ℕ} {C : ℝ}
    {W₀ ΔW : LayerWeights L d} {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ C)
    (hσ : AreActivationsLipschitz L_σ σ) :
    ‖ffnEval L d (W₀ + ΔW) σ x - ffnEval L d W₀ σ x‖ ≤
      C * (∏ i : Fin L, L_σ i) *
          ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
        ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
          fOffsetTerm W₀ ΔW L_σ σ i := by
  have hmain := (norm_ffnEvalUpTo_sub_le_aux W₀ ΔW hx hσ L le_rfl).2
  rw [ffnEval_def, ffnEval_def]
  refine hmain.trans_eq ?_
  have hL : ∏ r ∈ Finset.range L, (if hr : r < L then L_σ ⟨r, hr⟩ else 0) = ∏ i : Fin L, L_σ i := by
    rw [← Fin.prod_univ_eq_prod_range (fun r ↦ if hr : r < L then L_σ ⟨r, hr⟩ else 0)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  have hA : ∏ r ∈ Finset.range L, (if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0) =
      ∏ r : Fin L, Matrix.spectralNorm (W₀ r) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  have hAB :
      ∏ r ∈ Finset.range L,
        ((if hr : r < L then Matrix.spectralNorm (W₀ ⟨r, hr⟩) else 0) +
         (if hr : r < L then Matrix.spectralNorm (ΔW ⟨r, hr⟩) else 0)) =
      ∏ r : Fin L, (Matrix.spectralNorm (W₀ r) + Matrix.spectralNorm (ΔW r)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hL, hA, hAB, ← sum_prod_pFactor_eq W₀ ΔW, ← sum_fOffsetTerm_eq W₀ ΔW L_σ σ]

/-- Symmetric tree-collapse upper bound on `‖ffnEval L d (W₀ + ΔW) σ x - ffnEval L d ΔW σ x‖`
(`\label{subsubsec:proof_of_theorem}`). -/
theorem norm_ffnEval_sub_delta_le {L : ℕ} {d : Fin (L + 1) → ℕ} {C : ℝ}
    {W₀ ΔW : LayerWeights L d} {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ C)
    (hσ : AreActivationsLipschitz L_σ σ) :
    ‖ffnEval L d (W₀ + ΔW) σ x - ffnEval L d ΔW σ x‖ ≤
      C * (∏ i : Fin L, L_σ i) *
          ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
        ∑ i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L),
          fOffsetTerm W₀ ΔW L_σ σ i := by
  have h := norm_ffnEval_sub_le (W₀ := ΔW) (ΔW := W₀) hx hσ
  rw [add_comm ΔW W₀] at h
  refine h.trans_eq ?_
  rw [sum_prod_pFactor_swap W₀ ΔW, sum_fOffsetTerm_swap W₀ ΔW L_σ σ]

end PerturbationBounds

/-! ### 4. Repaired Generalization Error Bounds and Non-Vacuity -/

section MainGeneralizationBound

/-- Absolute generalization-error perturbation bound around `W₀`
(`\label{theorem:nonlinearGenBound}`). -/
theorem abs_generalizationError_sub_le {L n : ℕ} (hn : 0 < n) {d : Fin (L + 1) → ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C L_L : ℝ}
    {W₀ ΔW : LayerWeights L d} {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
      EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν]
    {N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))}
    (h𝒳 : IsInputBounded C 𝒳) (hℓ : IsLossLipschitz L_L ℓ)
    (hσ : AreActivationsLipschitz L_σ σ)
    (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (hN𝒳 : ∀ i : Fin n, (N i).1 ∈ 𝒳)
    (hInt₁ : Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν)
    (hInt₀ : Integrable (fun p ↦ ℓ (ffnEval L d W₀ σ p.1) p.2) ν) :
    |generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N -
        generalizationError ℓ (ffnEval L d W₀ σ) ν N| ≤
      phiDeltaW C L_L W₀ ΔW L_σ σ := by
  set B :=
    C * (∏ i : Fin L, L_σ i) *
        ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
      ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
        fOffsetTerm W₀ ΔW L_σ σ i
  obtain ⟨_, hx𝒳⟩ := (isInputBounded_iff C 𝒳).mp h𝒳
  obtain ⟨hLL, hℓlip⟩ := (isLossLipschitz_iff L_L ℓ).mp hℓ
  have htrue :
      |trueRisk ℓ (ffnEval L d (W₀ + ΔW) σ) ν - trueRisk ℓ (ffnEval L d W₀ σ) ν| ≤ L_L * B := by
    rw [trueRisk_def, trueRisk_def, ← integral_sub hInt₁ hInt₀]
    have h_ae :
        (fun p ↦ ‖ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2 - ℓ (ffnEval L d W₀ σ p.1) p.2‖) ≤ᵐ[ν]
          fun _ ↦ L_L * B := by
      filter_upwards [hν𝒳] with p hp
      rw [Real.norm_eq_abs]
      exact (hℓlip _ _ p.2).trans
        (mul_le_mul_of_nonneg_left (norm_ffnEval_sub_le (hx𝒳 p.1 hp) hσ) hLL)
    have hmono : (∫ p, ‖ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2 -
          ℓ (ffnEval L d W₀ σ p.1) p.2‖ ∂ν) ≤ L_L * B := by
      refine (integral_mono_ae (hInt₁.sub hInt₀).norm (integrable_const (L_L * B)) h_ae).trans ?_
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hmono
  have hemp :
      |empiricalRisk ℓ (ffnEval L d (W₀ + ΔW) σ) N -
          empiricalRisk ℓ (ffnEval L d W₀ σ) N| ≤ L_L * B := by
    rw [empiricalRisk_def, empiricalRisk_def, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
    have hsum :
        |∑ i : Fin n,
            (ℓ (ffnEval L d (W₀ + ΔW) σ (N i).1) (N i).2 -
             ℓ (ffnEval L d W₀ σ (N i).1) (N i).2)| ≤ (n : ℝ) * (L_L * B) := by
      calc |∑ i : Fin n,
              (ℓ (ffnEval L d (W₀ + ΔW) σ (N i).1) (N i).2 -
               ℓ (ffnEval L d W₀ σ (N i).1) (N i).2)|
          ≤ ∑ i : Fin n,
              |ℓ (ffnEval L d (W₀ + ΔW) σ (N i).1) (N i).2 -
               ℓ (ffnEval L d W₀ σ (N i).1) (N i).2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (L_L * B) := Finset.sum_le_sum fun i _ ↦ (hℓlip _ _ (N i).2).trans
            (mul_le_mul_of_nonneg_left (norm_ffnEval_sub_le (hx𝒳 (N i).1 (hN𝒳 i)) hσ) hLL)
        _ = (n : ℝ) * (L_L * B) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L_L * B)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = L_L * B := by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [generalizationError_def, generalizationError_def, phiDeltaW_def]
  have htri := abs_sub
    (trueRisk ℓ (ffnEval L d (W₀ + ΔW) σ) ν - trueRisk ℓ (ffnEval L d W₀ σ) ν)
    (empiricalRisk ℓ (ffnEval L d (W₀ + ΔW) σ) N - empiricalRisk ℓ (ffnEval L d W₀ σ) N)
  have hrew :
      (trueRisk ℓ (ffnEval L d (W₀ + ΔW) σ) ν - empiricalRisk ℓ (ffnEval L d (W₀ + ΔW) σ) N) -
      (trueRisk ℓ (ffnEval L d W₀ σ) ν - empiricalRisk ℓ (ffnEval L d W₀ σ) N) =
      (trueRisk ℓ (ffnEval L d (W₀ + ΔW) σ) ν - trueRisk ℓ (ffnEval L d W₀ σ) ν) -
      (empiricalRisk ℓ (ffnEval L d (W₀ + ΔW) σ) N -
        empiricalRisk ℓ (ffnEval L d W₀ σ) N) := by ring
  rw [hrew]
  linarith

/-- Symmetric absolute generalization-error perturbation bound around `ΔW`
(`\label{theorem:nonlinearGenBound}`). -/
theorem abs_generalizationError_sub_delta_le {L n : ℕ} (hn : 0 < n) {d : Fin (L + 1) → ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C L_L : ℝ}
    {W₀ ΔW : LayerWeights L d} {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
      EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν]
    {N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))}
    (h𝒳 : IsInputBounded C 𝒳) (hℓ : IsLossLipschitz L_L ℓ)
    (hσ : AreActivationsLipschitz L_σ σ)
    (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (hN𝒳 : ∀ i : Fin n, (N i).1 ∈ 𝒳)
    (hInt₁ : Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν)
    (hIntΔ : Integrable (fun p ↦ ℓ (ffnEval L d ΔW σ p.1) p.2) ν) :
    |generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N -
        generalizationError ℓ (ffnEval L d ΔW σ) ν N| ≤
      phiW0 C L_L W₀ ΔW L_σ σ := by
  have h := abs_generalizationError_sub_le hn (W₀ := ΔW) (ΔW := W₀) h𝒳 hℓ hσ hν𝒳 hN𝒳
    (by simpa only [add_comm W₀ ΔW] using hInt₁) hIntΔ
  rwa [add_comm ΔW W₀, phiDeltaW_swap_eq_phiW0] at h

/-- Repaired nonlinear generalization bound (`\label{theorem:nonlinearGenBound}`):
generalization error of the fine-tuned network `W₀ + ΔW` is bounded by the minimum of the
baseline-shifted bound and the update-shifted bound. -/
theorem nonlinearGenBound {L n : ℕ} (hn : 0 < n) {d : Fin (L + 1) → ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C L_L : ℝ}
    {W₀ ΔW : LayerWeights L d} {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
      EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν]
    {N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))}
    (h𝒳 : IsInputBounded C 𝒳) (hℓ : IsLossLipschitz L_L ℓ)
    (hσ : AreActivationsLipschitz L_σ σ)
    (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (hN𝒳 : ∀ i : Fin n, (N i).1 ∈ 𝒳)
    (hInt₁ : Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν)
    (hInt₀ : Integrable (fun p ↦ ℓ (ffnEval L d W₀ σ p.1) p.2) ν)
    (hIntΔ : Integrable (fun p ↦ ℓ (ffnEval L d ΔW σ p.1) p.2) ν) :
    generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
      min (generalizationError ℓ (ffnEval L d W₀ σ) ν N + phiDeltaW C L_L W₀ ΔW L_σ σ)
        (generalizationError ℓ (ffnEval L d ΔW σ) ν N + phiW0 C L_L W₀ ΔW L_σ σ) := by
  have h1 := (abs_sub_le_iff.mp (abs_generalizationError_sub_le hn h𝒳 hℓ hσ hν𝒳 hN𝒳 hInt₁ hInt₀)).1
  have h2 := (abs_sub_le_iff.mp
    (abs_generalizationError_sub_delta_le hn h𝒳 hℓ hσ hν𝒳 hN𝒳 hInt₁ hIntΔ)).1
  exact le_min (by linarith) (by linarith)

private theorem norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem toEuclideanLin_fin1_eq (A : Matrix (Fin 1) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    A.toEuclideanLin x = WithLp.toLp 2 (fun _ ↦ A 0 0 * x.ofLp 0) := by
  ext i
  rw [Subsingleton.elim i 0]
  change ∑ j : Fin 1, A 0 j * x.ofLp j = A 0 0 * x.ofLp 0
  simp

private theorem spectralNorm_one_fin1 :
    Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (by norm_num)]
    intro x
    rw [toEuclideanLin_fin1_eq, norm_fin1, norm_fin1, WithLp.ofLp_toLp]
    simp
  · let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have h := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) x₁
    rw [toEuclideanLin_fin1_eq, norm_fin1, norm_fin1] at h
    simpa [x₁] using h

private theorem isInputBounded_unitBall_fin1 :
    IsInputBounded 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  rw [isInputBounded_iff]
  exact ⟨by norm_num, fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩

private theorem isLossLipschitz_norm_fin1 :
    IsLossLipschitz 1 (fun z y : EuclideanSpace ℝ (Fin 1) ↦ ‖z - y‖) := by
  rw [isLossLipschitz_iff]
  refine ⟨by norm_num, fun z₁ z₂ y ↦ ?_⟩
  simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - y) (z₂ - y)

private theorem ae_mem_unitBall_dirac {x₀ y₀ : EuclideanSpace ℝ (Fin 1)}
    (hx : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ∀ᵐ p ∂(Measure.dirac (x₀, y₀)),
      p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact hx

private theorem generalizationError_dirac_fin1
    (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x₀ y₀ x₁ y₁ : EuclideanSpace ℝ (Fin 1)) :
    generalizationError (fun z y ↦ ‖z - y‖) f (Measure.dirac (x₀, y₀))
        (fun _ : Fin 1 ↦ (x₁, y₁)) =
      ‖f x₀ - y₀‖ - ‖f x₁ - y₁‖ := by
  rw [generalizationError_def, trueRisk_def, empiricalRisk_def, integral_dirac]
  simp

private theorem ffnEval_two_fin1 (W : LayerWeights 2 (fun _ ↦ 1))
    (σ : LayerActivations 2 (fun _ ↦ 1)) (x : EuclideanSpace ℝ (Fin 1)) :
    ffnEval 2 (fun _ ↦ 1) W σ x =
      σ 1 (WithLp.toLp 2 (fun _ ↦
        (W 1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
          (σ 0 (WithLp.toLp 2 (fun _ ↦
            (W 0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * x.ofLp 0))).ofLp 0)) := by
  rw [ffnEval_def, ffnEvalUpTo_succ, ffnEvalUpTo_succ, ffnEvalUpTo_zero]
  dsimp only
  rw [toEuclideanLin_fin1_eq, toEuclideanLin_fin1_eq]
  rfl

/-- Joint non-vacuity of `nonlinearGenBound` on a concrete 2-layer network with nonzero
weights, nonzero updates, and nonlinear shifted-ReLU activations. -/
theorem nonlinearGenBound_nonvacuous :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C L_L : ℝ)
      (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))),
      0 < n ∧ L = 2 ∧ (∀ i, W₀ i ≠ 0) ∧ (∀ i, ΔW i ≠ 0) ∧ (∀ i, σ i 0 ≠ 0) ∧
      IsProbabilityMeasure ν ∧
      IsInputBounded C 𝒳 ∧ IsLossLipschitz L_L ℓ ∧ AreActivationsLipschitz L_σ σ ∧
      (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧ (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
      Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d W₀ σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d ΔW σ p.1) p.2) ν ∧
      generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
        min (generalizationError ℓ (ffnEval L d W₀ σ) ν N + phiDeltaW C L_L W₀ ΔW L_σ σ)
          (generalizationError ℓ (ffnEval L d ΔW σ) ν N + phiW0 C L_L W₀ ΔW L_σ σ) := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let W₀ : LayerWeights 2 (fun _ ↦ 1) := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let ΔW : LayerWeights 2 (fun _ ↦ 1) :=
    fun i ↦ if i = 0 then 1 else (-1 : Matrix (Fin 1) (Fin 1) ℝ)
  let L_σ : Fin 2 → ℝ := fun _ ↦ 1
  let σ : LayerActivations 2 (fun _ ↦ 1) := fun _ u ↦ WithLp.toLp 2 (fun j ↦ max 0 (u.ofLp j) + 1)
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ ‖z - y‖
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Measure.dirac (x₁, 0)
  let N : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun _ ↦ (x₁, 0)
  have hx₁ : x₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, norm_fin1, x₁]
  have hσ : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    intro i
    refine ⟨by norm_num, fun u v ↦ ?_⟩
    rw [norm_fin1, norm_fin1]
    simp only [L_σ, σ, one_mul, PiLp.sub_apply]
    rw [show (max 0 (u.ofLp 0) + 1) - (max 0 (v.ofLp 0) + 1) =
      max 0 (u.ofLp 0) - max 0 (v.ofLp 0) by ring]
    simpa only [max_comm] using abs_max_sub_max_le_abs (u.ofLp 0) (v.ofLp 0) (0 : ℝ)
  have hν𝒳 := ae_mem_unitBall_dirac (y₀ := 0) hx₁
  refine ⟨2, 1, (fun _ ↦ 1), 𝒳, 1, 1, W₀, ΔW, L_σ, σ, ℓ, ν, N, by omega, rfl, ?_, ?_, ?_,
    inferInstance, isInputBounded_unitBall_fin1, isLossLipschitz_norm_fin1, hσ, hν𝒳, fun _ ↦ hx₁,
    integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp),
    nonlinearGenBound (by omega) isInputBounded_unitBall_fin1 isLossLipschitz_norm_fin1 hσ hν𝒳
      (fun _ ↦ hx₁) (integrable_dirac (by simp)) (integrable_dirac (by simp))
      (integrable_dirac (by simp))⟩
  · intro i h; have := congrArg (· 0 0) h; norm_num [W₀] at this
  · intro i h; fin_cases i <;>
      [have := congrArg (· 0 0) h; have := congrArg (· 0 0) h] <;> simp [ΔW] at this
  · intro i h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; simp [σ] at this

end MainGeneralizationBound

/-! ### 5. Counterexamples to Literal Main-Text Index Formulas -/

section LiteralCounterexamples

/-- Counterexample to the literal `P(i, j)` formula (`\label{theorem:nonlinearGenBound}`):
all standing assumptions hold on a 2-layer identity network with `W₀ = ![1, 0]` and `ΔW = ![0, 1]`,
yet both `phiDeltaWLiteral` / `phiW0Literal` and the variant with `pFactorLiteral` + repaired
`fOffsetTerm` evaluate to `0`, yielding `-100 < -98`. -/
theorem pFactorLiteral_counterexample :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C L_L : ℝ)
      (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))),
      0 < L ∧ 0 < n ∧ IsProbabilityMeasure ν ∧
      IsInputBounded C 𝒳 ∧ IsLossLipschitz L_L ℓ ∧ AreActivationsLipschitz L_σ σ ∧
      (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧ (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
      Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d W₀ σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d ΔW σ p.1) p.2) ν ∧
      min (generalizationError ℓ (ffnEval L d W₀ σ) ν N +
            phiDeltaWLiteral C L_L W₀ ΔW L_σ σ)
          (generalizationError ℓ (ffnEval L d ΔW σ) ν N +
            phiW0Literal C L_L W₀ ΔW L_σ σ) <
        generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ∧
      min (generalizationError ℓ (ffnEval L d W₀ σ) ν N +
            2 * L_L * (C * (∏ i : Fin L, L_σ i) *
              ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactorLiteral W₀ ΔW i j +
              ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
                fOffsetTerm W₀ ΔW L_σ σ i))
          (generalizationError ℓ (ffnEval L d ΔW σ) ν N +
            2 * L_L * (C * (∏ i : Fin L, L_σ i) *
              ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactorLiteral W₀ ΔW i j +
              ∑ i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L),
                fOffsetTerm W₀ ΔW L_σ σ i)) <
        generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let W₀ : LayerWeights 2 (fun _ ↦ 1) := fun i ↦ if i = 0 then 1 else 0
  let ΔW : LayerWeights 2 (fun _ ↦ 1) := fun i ↦ if i = 0 then 0 else 1
  let L_σ : Fin 2 → ℝ := fun _ ↦ 1
  let σ : LayerActivations 2 (fun _ ↦ 1) := fun _ u ↦ u
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ ‖z - y‖
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y₁₀₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (100 : ℝ))
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Measure.dirac (x₁, 0)
  let N : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun _ ↦ (x₁, y₁₀₀)
  have hx₁ : x₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, norm_fin1, x₁]
  have hσ : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    exact fun _ ↦ ⟨by norm_num, fun u v ↦ by simp [L_σ, σ]⟩
  have hsum_eval : ∀ x : EuclideanSpace ℝ (Fin 1), ffnEval 2 (fun _ ↦ 1) (W₀ + ΔW) σ x = x := by
    intro x
    rw [ffnEval_two_fin1]
    ext i; rw [Subsingleton.elim i 0]
    simp [W₀, ΔW, σ]
  have hW₀_eval : ∀ x : EuclideanSpace ℝ (Fin 1), ffnEval 2 (fun _ ↦ 1) W₀ σ x = 0 := by
    intro x; rw [ffnEval_two_fin1]; ext i; simp [W₀, σ]
  have hΔW_eval : ∀ x : EuclideanSpace ℝ (Fin 1), ffnEval 2 (fun _ ↦ 1) ΔW σ x = 0 := by
    intro x; rw [ffnEval_two_fin1]; ext i; simp [ΔW, σ]
  have hG1 : generalizationError ℓ (ffnEval 2 (fun _ ↦ 1) (W₀ + ΔW) σ) ν N = -98 := by
    rw [generalizationError_dirac_fin1, hsum_eval, norm_fin1, norm_fin1]
    simp only [sub_zero, PiLp.sub_apply, x₁, y₁₀₀, WithLp.ofLp_toLp]; norm_num
  have hG0 : generalizationError ℓ (ffnEval 2 (fun _ ↦ 1) W₀ σ) ν N = -100 := by
    rw [generalizationError_dirac_fin1, hW₀_eval, norm_fin1, norm_fin1]
    simp [y₁₀₀]
  have hGΔ : generalizationError ℓ (ffnEval 2 (fun _ ↦ 1) ΔW σ) ν N = -100 := by
    rw [generalizationError_dirac_fin1, hΔW_eval, norm_fin1, norm_fin1]
    simp [y₁₀₀]
  have hp_zero : ∀ i ∈ Finset.Icc 1 4,
      ∏ j ∈ Finset.Icc 1 2, pFactorLiteral W₀ ΔW i j = 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
      simp [Finset.prod_Icc_succ_top, pFactorLiteral_def, W₀, ΔW]
  have hP1 : ∑ i ∈ Finset.Icc 1 (2 ^ 2 - 1),
      ∏ j ∈ Finset.Icc 1 2, pFactorLiteral W₀ ΔW i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hp_zero i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩)
  have hP2 : ∑ i ∈ Finset.Icc 2 (2 ^ 2),
      ∏ j ∈ Finset.Icc 1 2, pFactorLiteral W₀ ΔW i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hp_zero i (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)
  have hf_lit : ∀ i, fOffsetTermLiteral W₀ ΔW L_σ σ i = 0 := by
    intro i; rw [fOffsetTermLiteral_def]; split_ifs <;> simp [σ]
  have hf_rep : ∀ i, fOffsetTerm W₀ ΔW L_σ σ i = 0 := by
    intro i; rw [fOffsetTerm_def]; split_ifs <;> simp [σ]
  have hν𝒳 := ae_mem_unitBall_dirac (y₀ := 0) hx₁
  refine ⟨2, 1, (fun _ ↦ 1), 𝒳, 1, 1, W₀, ΔW, L_σ, σ, ℓ, ν, N, by omega, by omega, inferInstance,
    isInputBounded_unitBall_fin1, isLossLipschitz_norm_fin1, hσ, hν𝒳, fun _ ↦ hx₁,
    integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp), ?_, ?_⟩
  · rw [phiDeltaWLiteral_def, phiW0Literal_def, hP1, hP2, hG0, hGΔ, hG1]
    simp [hf_lit]; norm_num
  · rw [hP1, hP2, hG0, hGΔ, hG1]
    simp [hf_rep]; norm_num

/-- Counterexample to the literal `H(i, j)` formula (`\label{theorem:nonlinearGenBound}`):
with repaired `pFactor` and `σ₀(u) = u + 10`, `σ₁(u) = u`, literal `hFactorLiteral` yields
`-98 < -80`. -/
theorem hFactorLiteral_counterexample :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C L_L : ℝ)
      (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))),
      0 < L ∧ 0 < n ∧ IsProbabilityMeasure ν ∧
      IsInputBounded C 𝒳 ∧ IsLossLipschitz L_L ℓ ∧ AreActivationsLipschitz L_σ σ ∧
      (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧ (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
      Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d W₀ σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d ΔW σ p.1) p.2) ν ∧
      min (generalizationError ℓ (ffnEval L d W₀ σ) ν N +
            2 * L_L * (C * (∏ i : Fin L, L_σ i) *
              ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
              ∑ i ∈ (Finset.Icc 1 (2 ^ L - 2)).filter (NotPowTwoSubOne L),
                fOffsetTermLiteral W₀ ΔW L_σ σ i))
          (generalizationError ℓ (ffnEval L d ΔW σ) ν N +
            2 * L_L * (C * (∏ i : Fin L, L_σ i) *
              ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
              ∑ i ∈ (Finset.Icc 3 (2 ^ L - 1)).filter (NotPowTwo L),
                fOffsetTermLiteral W₀ ΔW L_σ σ i)) <
        generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let W₀ : LayerWeights 2 (fun _ ↦ 1) := fun i ↦ if i = 0 then 1 else 0
  let ΔW : LayerWeights 2 (fun _ ↦ 1) := fun i ↦ if i = 0 then 0 else 1
  let L_σ : Fin 2 → ℝ := fun _ ↦ 1
  let b₁₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
  let σ : LayerActivations 2 (fun _ ↦ 1) := fun i u ↦ if i = 0 then u + b₁₀ else u
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ ‖z - y‖
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y₁₀₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (100 : ℝ))
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Measure.dirac (x₁, 0)
  let N : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun _ ↦ (-x₁, y₁₀₀)
  have hx₁ : x₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, norm_fin1, x₁]
  have hmx₁ : -x₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, norm_fin1, x₁]
  have hσ : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    intro i; refine ⟨by norm_num, fun u v ↦ ?_⟩
    fin_cases i <;> simp [L_σ, σ, add_sub_add_right_eq_sub]
  have hsum_eval :
      ∀ x : EuclideanSpace ℝ (Fin 1), ffnEval 2 (fun _ ↦ 1) (W₀ + ΔW) σ x = x + b₁₀ := by
    intro x; rw [ffnEval_two_fin1]; ext i; rw [Subsingleton.elim i 0]; simp [W₀, ΔW, σ]
  have hW₀_eval : ∀ x : EuclideanSpace ℝ (Fin 1), ffnEval 2 (fun _ ↦ 1) W₀ σ x = 0 := by
    intro x; rw [ffnEval_two_fin1]; ext i; simp [W₀, σ]
  have hΔW_eval : ∀ x : EuclideanSpace ℝ (Fin 1), ffnEval 2 (fun _ ↦ 1) ΔW σ x = b₁₀ := by
    intro x; rw [ffnEval_two_fin1]; ext i; rw [Subsingleton.elim i 0]; simp [ΔW, σ]
  have hG1 : generalizationError ℓ (ffnEval 2 (fun _ ↦ 1) (W₀ + ΔW) σ) ν N = -80 := by
    rw [generalizationError_dirac_fin1, hsum_eval, hsum_eval, norm_fin1, norm_fin1]
    simp only [sub_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, x₁, b₁₀, y₁₀₀]
    norm_num
  have hG0 : generalizationError ℓ (ffnEval 2 (fun _ ↦ 1) W₀ σ) ν N = -100 := by
    rw [generalizationError_dirac_fin1, hW₀_eval, hW₀_eval, norm_fin1, norm_fin1]
    simp [y₁₀₀]
  have hP1 : ∑ i ∈ Finset.Icc 1 (2 ^ 2 - 1), ∏ j ∈ Finset.Icc 1 2, pFactor W₀ ΔW i j = 1 := by
    rw [sum_prod_pFactor_eq]
    simp [W₀, ΔW, Fin.prod_univ_two, spectralNorm_one_fin1]
  have hF_dom : (Finset.Icc 1 (2 ^ 2 - 2)).filter (NotPowTwoSubOne 2) = {2} := by decide
  have hF_lit2 : fOffsetTermLiteral W₀ ΔW L_σ σ 2 = 0 := by
    have hlog2 : psiLog 2 = 1 := by rw [psiLog_def]; decide
    rw [fOffsetTermLiteral_eq_of_psiLog W₀ ΔW L_σ σ hlog2 (by decide),
      Finset.Icc_self, Finset.prod_singleton, dite_eq_left (by decide),
      hFactorLiteral_def, dite_eq_left (by decide), hlog2]
    simp [W₀]
  have hν𝒳 := ae_mem_unitBall_dirac (y₀ := 0) hx₁
  refine ⟨2, 1, (fun _ ↦ 1), 𝒳, 1, 1, W₀, ΔW, L_σ, σ, ℓ, ν, N, by omega, by omega, inferInstance,
    isInputBounded_unitBall_fin1, isLossLipschitz_norm_fin1, hσ, hν𝒳, fun _ ↦ hmx₁,
    integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp), ?_⟩
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  rw [hP1, hF_dom, Finset.sum_singleton, hF_lit2, hG0, hG1]
  simp [L_σ]
  norm_num

/-- Counterexample to the literal `\Phi_{W_0}` lower-index formula
(`\label{theorem:nonlinearGenBound}`): at `W₀ = 0` with nonzero activation offsets,
`phiW0Literal > 0` (even with repaired `pFactor` and `hFactor`), while the actual difference
and repaired `phiW0` both vanish. -/
theorem phiW0Literal_counterexample :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C L_L : ℝ)
      (W₀ ΔW : LayerWeights L d) (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))),
      1 < L ∧ 0 < n ∧ W₀ = 0 ∧ (∀ i, σ i 0 ≠ 0) ∧ IsProbabilityMeasure ν ∧
      IsInputBounded C 𝒳 ∧ IsLossLipschitz L_L ℓ ∧ AreActivationsLipschitz L_σ σ ∧
      (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧ (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
      Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d W₀ σ p.1) p.2) ν ∧
      Integrable (fun p ↦ ℓ (ffnEval L d ΔW σ p.1) p.2) ν ∧
      0 < phiW0Literal C L_L W₀ ΔW L_σ σ ∧
      0 < 2 * L_L * (C * (∏ i : Fin L, L_σ i) *
            ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j +
          ∑ i ∈ (Finset.Icc 1 (2 ^ L - 1)).filter (NotPowTwo L),
            fOffsetTerm W₀ ΔW L_σ σ i) ∧
      |generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N -
          generalizationError ℓ (ffnEval L d ΔW σ) ν N| = 0 ∧
      phiW0 C L_L W₀ ΔW L_σ σ = 0 := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let W₀ : LayerWeights 2 (fun _ ↦ 1) := 0
  let ΔW : LayerWeights 2 (fun _ ↦ 1) := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let L_σ : Fin 2 → ℝ := fun _ ↦ 1
  let b₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let σ : LayerActivations 2 (fun _ ↦ 1) := fun _ u ↦ u + b₁
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ ‖z - y‖
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Measure.dirac (b₁, 0)
  let N : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun _ ↦ (b₁, 0)
  have hb₁ : b₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, norm_fin1, b₁]
  have hσ : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    exact fun _ ↦ ⟨by norm_num, fun u v ↦ by simp [L_σ, σ, add_sub_add_right_eq_sub]⟩
  have hdom : (Finset.Icc 1 (2 ^ 2 - 1)).filter (NotPowTwo 2) = {1, 3} := by decide
  have hb₁_norm : ‖b₁‖ = 1 := by rw [norm_fin1]; simp [b₁]
  have hF1_rep : fOffsetTerm W₀ ΔW L_σ σ 1 = 1 := by
    have hlog1 : psiLog 1 = 0 := by rw [psiLog_def]; decide
    rw [fOffsetTerm_eq_of_psiLog W₀ ΔW L_σ σ hlog1 (by decide)]
    simp [σ, hb₁_norm]
  have hF3_rep : fOffsetTerm W₀ ΔW L_σ σ 3 = 0 := by
    have hlog3 : psiLog 3 = 1 := by rw [psiLog_def]; decide
    rw [fOffsetTerm_eq_of_psiLog W₀ ΔW L_σ σ hlog3 (by decide),
      Finset.Icc_self, Finset.prod_singleton, dite_eq_left (by decide),
      hFactor_def, dite_eq_left (by decide), hlog3,
      ite_eq_left_iff.mpr (fun h ↦ (h (by decide)).elim)]
    simp [W₀]
  have hF1_lit : fOffsetTermLiteral W₀ ΔW L_σ σ 1 = 1 := by
    have hlog1 : psiLog 1 = 0 := by rw [psiLog_def]; decide
    rw [fOffsetTermLiteral_eq_of_psiLog W₀ ΔW L_σ σ hlog1 (by decide)]
    simp [σ, hb₁_norm]
  have hF3_lit : fOffsetTermLiteral W₀ ΔW L_σ σ 3 = 1 := by
    have hlog3 : psiLog 3 = 1 := by rw [psiLog_def]; decide
    rw [fOffsetTermLiteral_eq_of_psiLog W₀ ΔW L_σ σ hlog3 (by decide),
      Finset.Icc_self, Finset.prod_singleton, dite_eq_left (by decide),
      hFactorLiteral_def, dite_eq_left (by decide), hlog3,
      ite_eq_left_iff.mpr (fun h ↦ (h (by decide)).elim)]
    have hσ0 : ‖σ 0 0‖ = 1 := by simp [σ, hb₁_norm]
    have hΔ1 : Matrix.spectralNorm (ΔW 1) = 1 := spectralNorm_one_fin1
    simp [L_σ, hσ0, hΔ1]
  have hP_rep : ∑ i ∈ Finset.Icc 2 (2 ^ 2), ∏ j ∈ Finset.Icc 1 2, pFactor W₀ ΔW i j = 0 := by
    rw [← sum_prod_pFactor_swap, sum_prod_pFactor_eq]; simp [W₀]
  have hP_lit_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 2 (2 ^ 2),
      ∏ j ∈ Finset.Icc 1 2, pFactorLiteral W₀ ΔW i j := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦ ?_
    rw [pFactorLiteral_def, dite_eq_left (Finset.mem_Icc.mp hj)]
    split_ifs <;> exact Matrix.spectralNorm_nonneg _
  have hphi_rep : phiW0 1 1 W₀ ΔW L_σ σ = 0 := by
    rw [← phiDeltaW_swap_eq_phiW0, phiDeltaW_def, sum_prod_pFactor_eq, sum_fOffsetTerm_eq]
    simp [W₀]
  have hν𝒳 := ae_mem_unitBall_dirac (y₀ := 0) hb₁
  refine ⟨2, 1, (fun _ ↦ 1), 𝒳, 1, 1, W₀, ΔW, L_σ, σ, ℓ, ν, N, by omega, by omega, rfl, ?_,
    inferInstance, isInputBounded_unitBall_fin1, isLossLipschitz_norm_fin1, hσ, hν𝒳, fun _ ↦ hb₁,
    integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp),
    ?_, ?_, ?_, hphi_rep⟩
  · intro i h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp [σ, b₁] at this
  · rw [phiW0Literal_def, hdom, Finset.sum_pair (by decide), hF1_lit, hF3_lit]
    have hprod_nonneg : 0 ≤ (1 : ℝ) * (∏ i : Fin 2, L_σ i) *
        ∑ i ∈ Finset.Icc 2 (2 ^ 2), ∏ j ∈ Finset.Icc 1 2, pFactorLiteral W₀ ΔW i j :=
      mul_nonneg (by simp [L_σ]) hP_lit_nonneg
    linarith
  · rw [hP_rep, hdom, Finset.sum_pair (by decide), hF1_rep, hF3_rep]; norm_num
  · simp [W₀]

end LiteralCounterexamples

/-! ### 6. Linear Specializations and Zero-Perturbation Tightness -/

section SpecialCasesAndTightness

/-- Linear-network generalization bound (`\label{corollary:lineargen}`): when `σ_i = id` for all
layers (`L_σ = 1`, zero offsets), all `F(i)` terms vanish. -/
theorem linearGenBound {L n : ℕ} (hn : 0 < n) {d : Fin (L + 1) → ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C L_L : ℝ}
    {W₀ ΔW : LayerWeights L d}
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
      EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν]
    {N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))}
    (h𝒳 : IsInputBounded C 𝒳) (hℓ : IsLossLipschitz L_L ℓ)
    (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (hN𝒳 : ∀ i : Fin n, (N i).1 ∈ 𝒳)
    (hInt₁ : Integrable (fun p ↦ ℓ (ffnEval L d (W₀ + ΔW) (fun _ u ↦ u) p.1) p.2) ν)
    (hInt₀ : Integrable (fun p ↦ ℓ (ffnEval L d W₀ (fun _ u ↦ u) p.1) p.2) ν)
    (hIntΔ : Integrable (fun p ↦ ℓ (ffnEval L d ΔW (fun _ u ↦ u) p.1) p.2) ν) :
    generalizationError ℓ (ffnEval L d (W₀ + ΔW) (fun _ u ↦ u)) ν N ≤
      min (generalizationError ℓ (ffnEval L d W₀ (fun _ u ↦ u)) ν N +
            2 * C * L_L *
              ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j)
          (generalizationError ℓ (ffnEval L d ΔW (fun _ u ↦ u)) ν N +
            2 * C * L_L *
              ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j) := by
  let L_σ : Fin L → ℝ := fun _ ↦ 1
  let σ : LayerActivations L d := fun _ u ↦ u
  have hσ : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    exact fun _ ↦ ⟨by norm_num, fun u v ↦ by simp [L_σ, σ]⟩
  have hmain := nonlinearGenBound hn h𝒳 hℓ hσ hν𝒳 hN𝒳 hInt₁ hInt₀ hIntΔ
  have hf_zero : ∀ i, fOffsetTerm W₀ ΔW L_σ σ i = 0 := by
    intro i; rw [fOffsetTerm_def]; split_ifs <;> simp [σ]
  have hphiD : phiDeltaW C L_L W₀ ΔW L_σ σ =
      2 * C * L_L * ∑ i ∈ Finset.Icc 1 (2 ^ L - 1), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j := by
    rw [phiDeltaW_def]
    simp only [L_σ, Finset.prod_const_one, mul_one, hf_zero, Finset.sum_const_zero, add_zero]
    ring
  have hphi0 : phiW0 C L_L W₀ ΔW L_σ σ =
      2 * C * L_L * ∑ i ∈ Finset.Icc 2 (2 ^ L), ∏ j ∈ Finset.Icc 1 L, pFactor W₀ ΔW i j := by
    rw [phiW0_def]
    simp only [L_σ, Finset.prod_const_one, mul_one, hf_zero, Finset.sum_const_zero, add_zero]
    ring
  rwa [hphiD, hphi0] at hmain

/-- One-layer linear specialization (`\label{rmk:lineargenbound}`). -/
theorem oneLayerLinearGenBound {n : ℕ} (hn : 0 < n) {d : Fin 2 → ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C L_L : ℝ}
    {W₀ ΔW : LayerWeights 1 d}
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last 1))) →
      EuclideanSpace ℝ (Fin (d (Fin.last 1))) → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last 1))))}
    [IsProbabilityMeasure ν]
    {N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last 1)))}
    (h𝒳 : IsInputBounded C 𝒳) (hℓ : IsLossLipschitz L_L ℓ)
    (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (hN𝒳 : ∀ i : Fin n, (N i).1 ∈ 𝒳)
    (hInt₁ : Integrable (fun p ↦ ℓ (ffnEval 1 d (W₀ + ΔW) (fun _ u ↦ u) p.1) p.2) ν)
    (hInt₀ : Integrable (fun p ↦ ℓ (ffnEval 1 d W₀ (fun _ u ↦ u) p.1) p.2) ν)
    (hIntΔ : Integrable (fun p ↦ ℓ (ffnEval 1 d ΔW (fun _ u ↦ u) p.1) p.2) ν) :
    generalizationError ℓ (ffnEval 1 d (W₀ + ΔW) (fun _ u ↦ u)) ν N ≤
      min (generalizationError ℓ (ffnEval 1 d W₀ (fun _ u ↦ u)) ν N +
            2 * C * L_L * Matrix.spectralNorm (ΔW 0))
          (generalizationError ℓ (ffnEval 1 d ΔW (fun _ u ↦ u)) ν N +
            2 * C * L_L * Matrix.spectralNorm (W₀ 0)) := by
  have hlin := linearGenBound hn h𝒳 hℓ hν𝒳 hN𝒳 hInt₁ hInt₀ hIntΔ
  have hP1 : ∑ i ∈ Finset.Icc 1 (2 ^ 1 - 1), ∏ j ∈ Finset.Icc 1 1, pFactor W₀ ΔW i j =
      Matrix.spectralNorm (ΔW 0) := by
    rw [show (2 ^ 1 - 1 : ℕ) = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Finset.prod_singleton, pFactor_def, dite_eq_left (by decide)]
    simp
  have hP2 : ∑ i ∈ Finset.Icc 2 (2 ^ 1), ∏ j ∈ Finset.Icc 1 1, pFactor W₀ ΔW i j =
      Matrix.spectralNorm (W₀ 0) := by
    rw [show (2 ^ 1 : ℕ) = 2 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_self, Finset.prod_singleton, pFactor_def, dite_eq_left (by decide)]
    simp
  rwa [hP1, hP2] at hlin

/-- Zero-perturbation tightness (`\label{appendix:tightness of bound}`): if `ΔW = 0`, the
correction term `phiDeltaW` vanishes identically. -/
theorem phiDeltaW_eq_zero_of_delta_zero {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) (W₀ : LayerWeights L d) {ΔW : LayerWeights L d} (hΔ : ΔW = 0)
    (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    phiDeltaW C L_L W₀ ΔW L_σ σ = 0 := by
  subst hΔ
  rw [phiDeltaW_def, sum_prod_pFactor_eq, sum_fOffsetTerm_eq]
  simp

/-- Symmetric zero-pretrained tightness: if `W₀ = 0`, the correction term `phiW0` vanishes
identically. -/
theorem phiW0_eq_zero_of_w0_zero {L : ℕ} {d : Fin (L + 1) → ℕ}
    (C L_L : ℝ) {W₀ : LayerWeights L d} (hW₀ : W₀ = 0) (ΔW : LayerWeights L d)
    (L_σ : Fin L → ℝ) (σ : LayerActivations L d) :
    phiW0 C L_L W₀ ΔW L_σ σ = 0 := by
  rw [← phiDeltaW_swap_eq_phiW0]
  exact phiDeltaW_eq_zero_of_delta_zero C L_L ΔW hW₀ L_σ σ

/-- Exact generalization-error equality at `ΔW = 0` (`\label{appendix:tightness of bound}`). -/
theorem generalizationError_eq_of_delta_zero {L n : ℕ} {d : Fin (L + 1) → ℕ}
    {W₀ ΔW : LayerWeights L d} (hΔ : ΔW = 0) (σ : LayerActivations L d)
    (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
      EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
    (N : Fin n → EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))) :
    generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N =
      generalizationError ℓ (ffnEval L d W₀ σ) ν N := by
  rw [hΔ, add_zero]

end SpecialCasesAndTightness

end Papers.arxiv_2606_13767
