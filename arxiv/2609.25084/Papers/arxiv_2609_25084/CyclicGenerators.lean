module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.CanonicalCTMC
public import Papers.arxiv_2609_25084.RationalCertificates

import Mathlib.Data.ZMod.Basic

/-!
# Cyclic Shift-Plus-Refresh Markov Generator and Autocovariance

Constructs the cyclic shift-plus-refresh Markov generator `cyclicGenerator m η` on `ZMod m` and
its arrival-rate observable `cyclicObservable m` (`\eqref{eq:generator}`, `\label{lem:cycle}`),
proving injectivity, strict range bounds `(1, 3)`, stationary mean `2`, positive off-diagonal
transition rates, irreducibility, and the exact autocovariance
`Cov(g_m(X_0), g_m(X_t)) = (1 / 2) * exp (-d |t|) * cos t`.

## Main declarations

* `Papers.«arxiv-2609.25084».isIrreducible_offDiagPart_of_pos_offDiag`.
* `Papers.«arxiv-2609.25084».cyclicShiftMatrix`, `Papers.«arxiv-2609.25084».uniformProjMatrix`,
  `Papers.«arxiv-2609.25084».cyclicGenerator`, `Papers.«arxiv-2609.25084».cyclicObservable`,
  `Papers.«arxiv-2609.25084».uniformZMod`.
* `Papers.«arxiv-2609.25084».isMarkovGenerator_cyclicGenerator`,
  `Papers.«arxiv-2609.25084».pos_offDiag_cyclicGenerator`,
  `Papers.«arxiv-2609.25084».isIrreducible_offDiagPart_cyclicGenerator`,
  `Papers.«arxiv-2609.25084».isProbDist_uniformZMod`,
  `Papers.«arxiv-2609.25084».vecMul_cyclicGenerator_uniform`,
  `Papers.«arxiv-2609.25084».injective_cyclicObservable`,
  `Papers.«arxiv-2609.25084».cyclicObservable_mem_Ioo`,
  `Papers.«arxiv-2609.25084».integral_cyclicObservable`,
  `Papers.«arxiv-2609.25084».covariance_cyclicObservable`,
  `Papers.«arxiv-2609.25084».integral_mul_cyclicObservable`.

## Source correspondence

`main.tex` (`arXiv:2609.25084v1`):
* Section `\label{sec:cycle}` (`\eqref{eq:generator}`, `\label{lem:cycle}`,
  `\eqref{eq:covariance}`): `cyclicGenerator`, `cyclicObservable`, `injective_cyclicObservable`,
  `cyclicObservable_mem_Ioo`, `integral_cyclicObservable`, `covariance_cyclicObservable`,
  `integral_mul_cyclicObservable`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2609_25084

/-! ### 1. General irreducibility and exponential-eigenvector helpers -/

section MatrixHelpers

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Any Markov generator on a nontrivial finite state space with strictly positive off-diagonal
entries has irreducible off-diagonal part. -/
public theorem isIrreducible_offDiagPart_of_pos_offDiag [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hpos : ∀ i j, i ≠ j → 0 < Q i j) :
    Q.offDiagPart.IsIrreducible := by
  have hoff_nn : ∀ i j, 0 ≤ Q.offDiagPart i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne Q hij]; exact hQ.isMetzler i j hij
  rw [Matrix.isIrreducible_iff_exists_pow_pos hoff_nn]
  intro i j
  by_cases hij : i = j
  · subst hij
    obtain ⟨w, hwi⟩ := exists_ne i
    refine ⟨2, Nat.two_pos, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ Q.offDiagPart i k * Q.offDiagPart k i := fun k _ ↦
      mul_nonneg
        (by
          by_cases hik : i = k
          · subst hik; simp
          · rw [Matrix.offDiagPart_apply_of_ne Q hik]; exact hQ.isMetzler i k hik)
        (by
          by_cases hki : k = i
          · subst hki; simp
          · rw [Matrix.offDiagPart_apply_of_ne Q hki]; exact hQ.isMetzler k i hki)
    have hterm : 0 < Q.offDiagPart i w * Q.offDiagPart w i := by
      rw [Matrix.offDiagPart_apply_of_ne Q hwi.symm, Matrix.offDiagPart_apply_of_ne Q hwi]
      exact mul_pos (hpos i w hwi.symm) (hpos w i hwi)
    exact hterm.trans_le (Finset.single_le_sum hnn (Finset.mem_univ w))
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, Matrix.offDiagPart_apply_of_ne Q hij]
    exact hpos i j hij

private lemma mulVec_exp_smul_complex_eigenvector {Q : Matrix S S ℝ} (v : S → ℂ) (μ : ℂ)
    (hv : Q.map Complex.ofReal *ᵥ v = μ • v) (t : ℝ) :
    (NormedSpace.exp (t • Q)).map Complex.ofReal *ᵥ v = Complex.exp ((t : ℂ) * μ) • v := by
  let QC : Matrix S S ℂ := Q.map Complex.ofReal
  have hpow (n : ℕ) : ((t : ℂ) • QC) ^ n *ᵥ v = ((t : ℂ) * μ) ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ', mul_assoc, mul_comm ((t : ℂ) * μ) _]
  have hpow_map (n : ℕ) : ((t • Q) ^ n).map Complex.ofReal = ((t : ℂ) • QC) ^ n := by
    induction n with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext i j
      simp [Matrix.mul_apply, QC, mul_left_comm, Finset.mul_sum]
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * μ) ^ n) • v)
      ((NormedSpace.exp (t • Q)).map Complex.ofReal *ᵥ v) := by
    let ev : Matrix S S ℝ →+ (S → ℂ) :=
      ⟨⟨fun A ↦ A.map Complex.ofReal *ᵥ v, by ext i; simp [Matrix.mulVec, dotProduct]⟩,
        fun A B ↦ by ext i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]⟩
    have hcont : Continuous ev := continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply_apply i j)).mul continuous_const
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map ev hcont).congr_fun
      fun n ↦ ?_
    dsimp only [Function.comp_apply, ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hsmul_map : ((n.factorial : ℝ)⁻¹ • (t • Q) ^ n).map Complex.ofReal =
        (n.factorial : ℂ)⁻¹ • ((t : ℂ) • QC) ^ n := by
      rw [← hpow_map n]
      ext i j
      simp
    rw [hsmul_map, Matrix.smul_mulVec, hpow n, smul_smul]
  have hsum2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * μ) ^ n) • v)
      (Complex.exp ((t : ℂ) * μ) • v) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * μ)).smul_const v).congr_fun
      fun n ↦ ?_
    simp
  exact hsum.unique hsum2

public theorem mulVec_exp_smul_re_eigenvector {Q : Matrix S S ℝ} (v : S → ℂ) (μ : ℂ)
    (hv : Q.map Complex.ofReal *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ (fun j ↦ (v j).re) =
      fun j ↦ (Complex.exp ((t : ℂ) * μ) * v j).re := by
  have hc := congrFun (mulVec_exp_smul_complex_eigenvector v μ hv t)
  ext j
  have hcj := congrArg Complex.re (hc j)
  simpa [Matrix.mulVec, dotProduct, Complex.mul_re] using hcj

end MatrixHelpers

/-! ### 2. Cyclic shift-plus-refresh generator (`\eqref{eq:generator}`, `\label{lem:cycle}`) -/

section CyclicEnvironment

/-- Clockwise cyclic shift matrix `P_m` on `ZMod m`: `P_m j k = 1` if `k = j + 1`, else `0`. -/
public def cyclicShiftMatrix (m : ℕ) : Matrix (ZMod m) (ZMod m) ℝ :=
  Matrix.of fun j k : ZMod m ↦ if k = j + 1 then 1 else 0

/-- Uniform averaging projection matrix `Π_m` on `ZMod m`: `Π_m j k = (m : ℝ)⁻¹`. -/
public noncomputable def uniformProjMatrix (m : ℕ) : Matrix (ZMod m) (ZMod m) ℝ :=
  Matrix.of fun _ _ : ZMod m ↦ (m : ℝ)⁻¹

/-- Cyclic shift-plus-refresh Markov generator
`Q_{m,η} = (P_m - I) / sin(2π/m) + η (Π_m - I)` on `ZMod m`. -/
public noncomputable def cyclicGenerator (m : ℕ) (η : ℝ) : Matrix (ZMod m) (ZMod m) ℝ :=
  (Real.sin (2 * Real.pi / m))⁻¹ • (cyclicShiftMatrix m - 1) + η • (uniformProjMatrix m - 1)

/-- Cyclic arrival-rate observable `g_m(j) = 2 + cos(2π j.val / m + π / (2m))` on `ZMod m`. -/
public noncomputable def cyclicObservable (m : ℕ) (j : ZMod m) : ℝ :=
  2 + Real.cos (2 * Real.pi * (j.val : ℝ) / m + Real.pi / (2 * m))

/-- Uniform probability distribution `π_m(j) = (m : ℝ)⁻¹` on `ZMod m`. -/
public noncomputable def uniformZMod (m : ℕ) : ZMod m → ℝ := fun _ ↦ (m : ℝ)⁻¹

/-- Pointwise evaluation of `uniformZMod`. -/
public theorem uniformZMod_apply (m : ℕ) (j : ZMod m) : uniformZMod m j = (m : ℝ)⁻¹ := (rfl)

private lemma sin_two_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.sin (2 * Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hm_pos]
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [Real.pi_pos]

/-- Every off-diagonal entry of `cyclicGenerator m η` is at least `η / m > 0` (`m ≥ 3`, `η > 0`). -/
public theorem pos_offDiag_cyclicGenerator {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη : 0 < η)
    {j k : ZMod m} (hjk : j ≠ k) :
    0 < cyclicGenerator m η j k := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsin := sin_two_pi_div_pos hm
  simp only [cyclicGenerator, cyclicShiftMatrix, uniformProjMatrix, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hjk, sub_zero,
    smul_eq_mul]
  have hshift : 0 ≤ (Real.sin (2 * Real.pi / m))⁻¹ * (if k = j + 1 then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have href : 0 < η * (m : ℝ)⁻¹ := by positivity
  linarith

/-- `cyclicGenerator m η` is a valid Markov generator for `m ≥ 3` and `η ≥ 0`. -/
public theorem isMarkovGenerator_cyclicGenerator {m : ℕ} [NeZero m] (hm : 3 ≤ m) {η : ℝ}
    (hη : 0 ≤ η) : (cyclicGenerator m η).IsMarkovGenerator := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsin := sin_two_pi_div_pos hm
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun j k hjk ↦ ?_, fun j ↦ ?_⟩
  · simp only [cyclicGenerator, cyclicShiftMatrix, uniformProjMatrix, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hjk, sub_zero,
      smul_eq_mul]
    split_ifs <;> positivity
  · simp only [cyclicGenerator, cyclicShiftMatrix, uniformProjMatrix, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs1 : ∑ k : ZMod m, ((if k = j + 1 then (1 : ℝ) else 0) - if j = k then 1 else 0) = 0 := by
      simp [Finset.sum_sub_distrib]
    have hs2 : ∑ k : ZMod m, ((m : ℝ)⁻¹ - if j = k then 1 else 0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_inv_cancel₀ hm_pos.ne', Finset.sum_ite_eq Finset.univ j (fun _ ↦ (1 : ℝ)),
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h, sub_self]
    rw [hs1, hs2, mul_zero, mul_zero, add_zero]

/-- Off-diagonal irreducibility of `cyclicGenerator m η` for `m ≥ 3` and `η > 0`. -/
public theorem isIrreducible_offDiagPart_cyclicGenerator {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {η : ℝ} (hη : 0 < η) : (cyclicGenerator m η).offDiagPart.IsIrreducible := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  exact isIrreducible_offDiagPart_of_pos_offDiag (isMarkovGenerator_cyclicGenerator hm hη.le)
    fun _ _ hjk ↦ pos_offDiag_cyclicGenerator hm hη hjk

/-- The uniform distribution `uniformZMod m` is a probability distribution for `0 < m`. -/
public theorem isProbDist_uniformZMod {m : ℕ} [NeZero m] (hm : 0 < m) :
    IsProbDist (uniformZMod m) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  refine ⟨fun _ ↦ by unfold uniformZMod; positivity, ?_⟩
  simp [uniformZMod, ZMod.card, mul_inv_cancel₀ hm_pos.ne']

/-- The uniform distribution `uniformZMod m` is stationary for `cyclicGenerator m η` (`m ≥ 3`). -/
public theorem vecMul_cyclicGenerator_uniform {m : ℕ} [NeZero m] (hm : 3 ≤ m) (η : ℝ) :
    uniformZMod m ᵥ* cyclicGenerator m η = 0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  ext k
  simp only [Matrix.vecMul, dotProduct, uniformZMod, cyclicGenerator, cyclicShiftMatrix,
    uniformProjMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Pi.zero_apply]
  rw [← Finset.mul_sum]
  have hs1 : ∑ j : ZMod m, ((if k = j + 1 then (1 : ℝ) else 0) - if j = k then 1 else 0) = 0 := by
    have hshift : (∑ j : ZMod m, if k = j + 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (k - 1)]
      · simp
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun hk ↦ absurd (eq_sub_of_add_eq hk.symm) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [Finset.sum_sub_distrib, hshift]
  have hs2 : ∑ j : ZMod m, ((m : ℝ)⁻¹ - if j = k then 1 else 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne', Finset.sum_ite_eq' Finset.univ k (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ k) h, sub_self]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2,
    mul_zero, mul_zero, add_zero, mul_zero]

/-- Injectivity of the cyclic observable `g_m : ZMod m → ℝ` for `m ≥ 3`. -/
public theorem injective_cyclicObservable {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (cyclicObservable m) := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  intro j k hjk
  set jv : ℕ := j.val
  set kv : ℕ := k.val
  have hjv_lt : jv < m := ZMod.val_lt j
  have hkv_lt : kv < m := ZMod.val_lt k
  simp only [cyclicObservable, add_right_inj] at hjk
  rw [Real.cos_eq_cos_iff] at hjk
  rcases hjk with ⟨n, hn | hn⟩
  · have hsub0 : (kv : ℝ) - (jv : ℝ) - n * m = 0 := by
      have h1 : (2 * Real.pi * (kv : ℝ) / m + Real.pi / (2 * m)) -
          (2 * Real.pi * (jv : ℝ) / m + Real.pi / (2 * m)) = (n : ℝ) * (2 * Real.pi) := by
        linarith
      have hmul : (2 * Real.pi / m) * ((kv : ℝ) - (jv : ℝ) - n * m) = 0 := by
        convert sub_eq_zero.mpr h1 using 1
        field_simp [hm_pos.ne']
        ring
      rcases mul_eq_zero.mp hmul with hpi | hzero
      · exact absurd hpi (div_ne_zero (by positivity [Real.pi_pos]) (by positivity))
      · exact hzero
    have hval_eq : (kv : ℤ) - (jv : ℤ) = n * (m : ℤ) := by
      exact_mod_cast (show (kv : ℝ) - (jv : ℝ) = (n : ℝ) * (m : ℝ) by linarith)
    have hkj_lt : |(kv : ℤ) - (jv : ℤ)| < m := by
      rw [abs_lt]
      omega
    have hn0 : n = 0 := by
      by_contra hn_ne
      have habs : (m : ℤ) ≤ |n * (m : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
        have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
        nlinarith
      rw [← hval_eq] at habs
      omega
    have hvals : jv = kv := by
      rw [hn0, zero_mul] at hval_eq
      omega
    exact ZMod.val_injective m hvals
  · exfalso
    have hint0 : (4 * ((kv : ℝ) + (jv : ℝ)) + 2 - 4 * n * m) = 0 := by
      have h1 : (2 * Real.pi * (kv : ℝ) / m + Real.pi / (2 * m)) +
          (2 * Real.pi * (jv : ℝ) / m + Real.pi / (2 * m)) - (n : ℝ) * (2 * Real.pi) = 0 := by
        linarith
      have hmul : (Real.pi / (2 * m)) * (4 * ((kv : ℝ) + (jv : ℝ)) + 2 - 4 * n * m) = 0 := by
        convert h1 using 1
        field_simp [hm_pos.ne']
        ring
      rcases mul_eq_zero.mp hmul with hpi | hzero
      · exact absurd hpi (div_ne_zero (by positivity [Real.pi_pos]) (by positivity))
      · exact hzero
    have hint_z : 4 * ((kv : ℤ) + (jv : ℤ)) + 2 = 4 * (n * (m : ℤ)) := by
      exact_mod_cast (show 4 * ((kv : ℝ) + (jv : ℝ)) + 2 = 4 * ((n : ℝ) * (m : ℝ)) by linarith)
    omega

/-- Strict range bounds `1 < cyclicObservable m j < 3` for `m ≥ 3`. -/
public theorem cyclicObservable_mem_Ioo {m : ℕ} (hm : 3 ≤ m) (j : ZMod m) :
    cyclicObservable m j ∈ Set.Ioo 1 3 := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  set θ := 2 * Real.pi * (j.val : ℝ) / m + Real.pi / (2 * m)
  set jv : ℕ := j.val
  have hjv_lt : jv < m := ZMod.val_lt j
  have hnot_one : Real.cos θ ≠ 1 := by
    intro h1
    rw [Real.cos_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hmul : (Real.pi / (2 * m)) * (4 * (jv : ℝ) + 1 - 4 * n * m) = 0 := by
      have hsub : θ - (n : ℝ) * (2 * Real.pi) = 0 := sub_eq_zero.mpr hn.symm
      convert hsub using 1
      dsimp only [θ, jv]; field_simp [hm_pos.ne']; ring
    rcases mul_eq_zero.mp hmul with hpi | hzero
    · exact div_ne_zero (by positivity [Real.pi_pos]) (by positivity) hpi
    · have hz : 4 * (jv : ℤ) + 1 = 4 * (n * (m : ℤ)) := by
        exact_mod_cast (show 4 * (jv : ℝ) + 1 = 4 * ((n : ℝ) * (m : ℝ)) by linarith)
      omega
  have hnot_neg_one : Real.cos θ ≠ -1 := by
    intro h1
    rw [Real.cos_eq_neg_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hmul : (Real.pi / (2 * m)) * (4 * (jv : ℝ) + 1 - 2 * (2 * n + 1) * m) = 0 := by
      have hsub : θ - (Real.pi + (n : ℝ) * (2 * Real.pi)) = 0 := sub_eq_zero.mpr hn.symm
      convert hsub using 1
      dsimp only [θ, jv]; field_simp [hm_pos.ne']; ring
    rcases mul_eq_zero.mp hmul with hpi | hzero
    · exact div_ne_zero (by positivity [Real.pi_pos]) (by positivity) hpi
    · have hz : 4 * (jv : ℤ) + 1 = 2 * ((2 * n + 1) * (m : ℤ)) := by
        exact_mod_cast
          (show 4 * (jv : ℝ) + 1 = 2 * ((2 * (n : ℝ) + 1) * (m : ℝ)) by linarith)
      omega
  have hlt1 : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) hnot_one
  have hgt1 : -1 < Real.cos θ := lt_of_le_of_ne (Real.neg_one_le_cos θ) hnot_neg_one.symm
  simp only [cyclicObservable, Set.mem_Ioo]
  constructor <;> linarith

/-- Complex Fourier character `exp (i (2π j / m + π / (2m)))` on `ZMod m`. -/
@[expose] public noncomputable def cyclicChar (m : ℕ) (j : ZMod m) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (j.val : ℝ) / m + Real.pi / (2 * m) : ℝ) : ℂ))

/-- Real part of `cyclicChar m j` equals `cyclicObservable m j - 2`. -/
public theorem cyclicChar_re (m : ℕ) (j : ZMod m) :
    (cyclicChar m j).re = cyclicObservable m j - 2 := by
  rw [cyclicChar, cyclicObservable, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  ring

/-- Step rotation of `cyclicChar m` under `j ↦ j + 1`. -/
public theorem cyclicChar_succ {m : ℕ} (hm : 3 ≤ m) (j : ZMod m) :
    cyclicChar m (j + 1) =
      Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ)) * cyclicChar m j := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [cyclicChar, ← Complex.exp_add]
  have hmod : ((j + 1 : ZMod m).val : ℝ) = (j.val : ℝ) + 1 ∨
      ((j + 1 : ZMod m).val : ℝ) + m = (j.val : ℝ) + 1 := by
    have hv : (j + 1 : ZMod m).val = (j.val + 1) % m := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
      simp [Nat.add_mod]
    by_cases hlt : j.val + 1 < m
    · left; rw [hv, Nat.mod_eq_of_lt hlt]; push_cast; ring
    · right
      have heq : j.val + 1 = m := by have := ZMod.val_lt j; omega
      have heq_r : (j.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast heq
      rw [hv, heq, Nat.mod_self]; push_cast; linarith
  rcases hmod with h1 | h2
  · congr 1
    have h1c : ((j + 1 : ZMod m).val : ℂ) = (j.val : ℂ) + 1 := by exact_mod_cast h1
    push_cast
    rw [h1c]
    field_simp [hm_pos.ne', hm_c]
    ring
  · have hdiff : Complex.I * ((2 * Real.pi * ((j + 1 : ZMod m).val : ℝ) / m +
        Real.pi / (2 * m) : ℝ) : ℂ) =
      (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * (j.val : ℝ) / m + Real.pi / (2 * m) : ℝ) : ℂ)) +
      (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      have h2' : ((j + 1 : ZMod m).val : ℝ) = (j.val : ℝ) + 1 - m := by linarith
      have h2c : ((j + 1 : ZMod m).val : ℂ) = (j.val : ℂ) + 1 - (m : ℂ) := by exact_mod_cast h2'
      push_cast
      rw [h2c]
      field_simp [hm_pos.ne', hm_c]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Orthogonality of `cyclicChar m` against constants (`∑ j, cyclicChar m j = 0`). -/
public theorem sum_cyclicChar_eq_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∑ j : ZMod m, cyclicChar m j = 0 := by
  set ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ))
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.intCast_re, Complex.intCast_im, mul_zero,
      Complex.mul_re, Complex.re_ofNat] at him
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmul : (2 * Real.pi / m) * (1 - (n : ℝ) * m) = 0 := by
      have hsub : 2 * Real.pi / m - (n : ℝ) * (2 * Real.pi) = 0 := by linarith
      convert hsub using 1; field_simp [hm_pos.ne']
    rcases mul_eq_zero.mp hmul with hpi | hzero
    · exact div_ne_zero (by positivity [Real.pi_pos]) (by positivity) hpi
    · have hz : (1 : ℤ) = n * (m : ℤ) := by
        exact_mod_cast (show (1 : ℝ) = (n : ℝ) * (m : ℝ) by linarith)
      have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      rcases le_or_gt n 0 with hn0 | hn1
      · nlinarith
      · nlinarith
  have hsum_shift : ∑ j : ZMod m, cyclicChar m (j + 1) = ∑ j : ZMod m, cyclicChar m j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (cyclicChar m)
  have hmul_sum : ω * ∑ j : ZMod m, cyclicChar m j = ∑ j : ZMod m, cyclicChar m j := by
    rw [Finset.mul_sum]
    simpa only [cyclicChar_succ hm] using hsum_shift
  have hfac : (ω - 1) * ∑ j : ZMod m, cyclicChar m j = 0 := by linear_combination hmul_sum
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)

private lemma sum_cyclicChar_sq_eq_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∑ j : ZMod m, (cyclicChar m j) ^ 2 = 0 := by
  set ω2 : ℂ := Complex.exp (Complex.I * ((4 * Real.pi / m : ℝ) : ℂ))
  have hω2_ne : ω2 ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.intCast_re, Complex.intCast_im, mul_zero,
      Complex.mul_re, Complex.re_ofNat] at him
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmul : (2 * Real.pi / m) * (2 - (n : ℝ) * m) = 0 := by
      have hsub : 4 * Real.pi / m - (n : ℝ) * (2 * Real.pi) = 0 := by linarith
      convert hsub using 1; field_simp [hm_pos.ne']; ring
    rcases mul_eq_zero.mp hmul with hpi | hzero
    · exact div_ne_zero (by positivity [Real.pi_pos]) (by positivity) hpi
    · have hz : (2 : ℤ) = n * (m : ℤ) := by
        exact_mod_cast (show (2 : ℝ) = (n : ℝ) * (m : ℝ) by linarith)
      have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      rcases le_or_gt n 0 with hn0 | hn1
      · nlinarith
      · nlinarith
  have hsucc2 (j : ZMod m) : (cyclicChar m (j + 1)) ^ 2 = ω2 * (cyclicChar m j) ^ 2 := by
    rw [cyclicChar_succ hm j, mul_pow]
    congr 1
    simp only [ω2, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsum_shift : ∑ j : ZMod m, (cyclicChar m (j + 1)) ^ 2 =
      ∑ j : ZMod m, (cyclicChar m j) ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun j ↦ (cyclicChar m j) ^ 2
  have hmul_sum : ω2 * ∑ j : ZMod m, (cyclicChar m j) ^ 2 = ∑ j : ZMod m, (cyclicChar m j) ^ 2 := by
    rw [Finset.mul_sum]
    simpa only [hsucc2] using hsum_shift
  have hfac : (ω2 - 1) * ∑ j : ZMod m, (cyclicChar m j) ^ 2 = 0 := by linear_combination hmul_sum
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω2_ne)

private lemma cyclic_eigenvalue_identity {m : ℕ} (hm : 3 ≤ m) (η : ℝ) :
    ((Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ)) - 1) /
      ((Real.sin (2 * Real.pi / m) : ℝ) : ℂ) - (η : ℂ)) =
      ((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsin := sin_two_pi_div_pos hm
  have hsin_c : ((Real.sin (2 * Real.pi / m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  rw [div_sub' hsin_c]
  apply (div_eq_iff hsin_c).mpr
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  have h2a : 2 * Real.pi / m = 2 * (Real.pi / m) := by ring
  rw [h2a, Real.cos_two_mul, Real.sin_two_mul]
  have hcos_ne : Real.cos (Real.pi / m) ≠ 0 := by
    have hp1 : 0 < Real.pi / m := by positivity [Real.pi_pos]
    have hp2 : Real.pi / m < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hm_pos (by norm_num)]
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hp2⟩).ne'
  apply Complex.ext
  · simp only [cyclicDamping_apply, Real.tan_eq_sin_div_cos, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.one_re]
    field_simp [hcos_ne]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / m)]
  · simp only [cyclicDamping_apply, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.one_im]
    ring

/-- Eigenvector equation `Q_{m,η} *ᵥ cyclicChar m = (-d_{m,η} + i) • cyclicChar m`. -/
public theorem cyclicGenerator_mulVec_cyclicChar {m : ℕ} [NeZero m] (hm : 3 ≤ m) (η : ℝ) :
    (cyclicGenerator m η).map Complex.ofReal *ᵥ cyclicChar m =
      (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I) • cyclicChar m := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [← cyclic_eigenvalue_identity hm η]
  ext j
  dsimp only [Matrix.mulVec, dotProduct, Matrix.map_apply, cyclicGenerator, cyclicShiftMatrix,
    uniformProjMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Pi.smul_apply]
  have hterm (k : ZMod m) :
      (((Real.sin (2 * Real.pi / m))⁻¹ * ((if k = j + 1 then (1 : ℝ) else 0) -
          if j = k then 1 else 0) +
        η * ((m : ℝ)⁻¹ - if j = k then 1 else 0) : ℝ) : ℂ) * cyclicChar m k =
      ((Real.sin (2 * Real.pi / m) : ℝ) : ℂ)⁻¹ *
        ((if k = j + 1 then (1 : ℂ) else 0) * cyclicChar m k) -
      ((Real.sin (2 * Real.pi / m) : ℝ) : ℂ)⁻¹ *
        ((if j = k then (1 : ℂ) else 0) * cyclicChar m k) +
      (η : ℂ) * ((m : ℂ)⁻¹ * cyclicChar m k) -
      (η : ℂ) * ((if j = k then (1 : ℂ) else 0) * cyclicChar m k) := by
    split_ifs <;> push_cast <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs1 : ∑ k : ZMod m, (if k = j + 1 then (1 : ℂ) else 0) * cyclicChar m k =
      Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ)) * cyclicChar m j := by
    rw [Finset.sum_eq_single (j + 1)]
    · simp [cyclicChar_succ hm j]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ k : ZMod m, (if j = k then (1 : ℂ) else 0) * cyclicChar m k = cyclicChar m j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2, sum_cyclicChar_eq_zero hm]
  simp only [mul_zero, add_zero, div_eq_mul_inv, sub_mul, one_mul]
  ring

/-- Zero-mean identity `∑ j, (g_m(j) - 2) = 0`. -/
public theorem sum_cyclicObservable_sub_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∑ j : ZMod m, (cyclicObservable m j - 2) = 0 := by
  have h := congrArg Complex.re (sum_cyclicChar_eq_zero hm)
  simpa [cyclicChar_re] using h

/-- Orthogonality identity `∑ j, (g_m(j) - 2) * Re(exp(t (-d_{m,0} + i)) cyclicChar m j) =
(m / 2) exp(-d_{m,0} t) cos t`. -/
public theorem sum_cyclicObservable_mul_exp_re {m : ℕ} [NeZero m] (hm : 3 ≤ m) (t : ℝ) :
    ∑ j : ZMod m, (cyclicObservable m j - 2) *
      (Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
        cyclicChar m j).re =
      (m : ℝ) / 2 * Real.exp (-(cyclicDamping m 0) * t) * Real.cos t := by
  have hre_prod (j : ZMod m) :
      (cyclicObservable m j - 2) *
        (Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
          cyclicChar m j).re =
      (1 / 2 : ℝ) * Real.exp (-(cyclicDamping m 0) * t) * Real.cos t +
      (1 / 2 : ℝ) * (Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
        (cyclicChar m j) ^ 2).re := by
    rw [← cyclicChar_re]
    set w := Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I))
    set z := cyclicChar m j
    have hw_re : w.re = Real.exp (-(cyclicDamping m 0) * t) * Real.cos t := by
      dsimp only [w]
      rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one,
        Complex.exp_ofReal_re, Complex.exp_ofReal_im, mul_comm t (-(cyclicDamping m 0))]
    have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : Complex.normSq z = 1 := by
        dsimp only [z, cyclicChar]
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add, ← sq]
        simp only [zero_pow two_ne_zero, add_zero, Real.cos_sq_add_sin_sq]
      linarith [Complex.normSq_apply z]
    simp only [Complex.mul_re, Complex.mul_im, sq, hw_re]
    linear_combination (1 / 2 * Real.exp (-(cyclicDamping m 0) * t) * Real.cos t) * hnorm
  simp_rw [hre_prod]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hzero : ∑ j : ZMod m,
      (Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
        (cyclicChar m j) ^ 2).re = 0 := by
    have hs : ∑ j : ZMod m,
        Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
          (cyclicChar m j) ^ 2 = 0 := by
      rw [← Finset.mul_sum, sum_cyclicChar_sq_eq_zero hm, mul_zero]
    simpa using congrArg Complex.re hs
  have hzero2 : ∑ j : ZMod m,
      (1 / 2 : ℝ) * (Complex.exp ((t : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
        (cyclicChar m j) ^ 2).re = 0 := by
    rw [← Finset.mul_sum, hzero, mul_zero]
  rw [hzero2, add_zero]
  ring

/-- Stationary expectation `𝔼[g_m(X_t)] = 2` for `m ≥ 3` and `η ≥ 0`. -/
public theorem integral_cyclicObservable {m : ℕ} [NeZero m] (hm : 3 ≤ m) {η : ℝ} (hη : 0 ≤ η)
    (t : ℝ) :
    ∫ ω, cyclicObservable m (ctmcProcess t ω) ∂(ctmcPathMeasure (cyclicGenerator m η)
      (uniformZMod m)) = 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [integral_ctmcProcess (isMarkovGenerator_cyclicGenerator hm hη)
    (isProbDist_uniformZMod (by omega)) (vecMul_cyclicGenerator_uniform hm η)]
  have hdecomp : ∀ j : ZMod m, uniformZMod m j * cyclicObservable m j =
      2 * (m : ℝ)⁻¹ + (m : ℝ)⁻¹ * (cyclicObservable m j - 2) := fun j ↦ by
    simp only [uniformZMod]; ring
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum, sum_cyclicObservable_sub_two hm, mul_zero, add_zero]
  field_simp [hm_pos.ne']

/-- Exact autocovariance `Cov(g_m(X_0), g_m(X_t)) = (1 / 2) * exp (-d |t|) * cos t`
(`\eqref{eq:covariance}`,
`\label{lem:cycle}`) for all `t ∈ ℝ`, `m ≥ 3`, `η ≥ 0`, where `d = cyclicDamping m η`. -/
public theorem covariance_cyclicObservable {m : ℕ} [NeZero m] (hm : 3 ≤ m) {η : ℝ} (hη : 0 ≤ η)
    (t : ℝ) :
    cov[fun ω ↦ cyclicObservable m (ctmcProcess 0 ω),
        fun ω ↦ cyclicObservable m (ctmcProcess t ω);
        ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m)] =
      (1 / 2 : ℝ) * Real.exp (-(cyclicDamping m η) * |t|) * Real.cos t := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hQ := isMarkovGenerator_cyclicGenerator hm hη
  have hπ_prob := isProbDist_uniformZMod (m := m) (by omega)
  have hπ := vecMul_cyclicGenerator_uniform hm η
  have hnonneg (s : ℝ) (hs : 0 ≤ s) :
      cov[fun ω ↦ cyclicObservable m (ctmcProcess 0 ω),
          fun ω ↦ cyclicObservable m (ctmcProcess s ω);
          ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m)] =
        (1 / 2 : ℝ) * Real.exp (-(cyclicDamping m η) * s) * Real.cos s := by
    rw [covariance_ctmcProcess hQ hπ_prob hπ _ _ hs]
    have hmean : ∑ j : ZMod m, uniformZMod m j * cyclicObservable m j = 2 := by
      have h := integral_cyclicObservable hm hη 0
      rwa [integral_ctmcProcess hQ hπ_prob hπ] at h
    rw [hmean]
    have hexp_vec := congrFun (mulVec_exp_smul_re_eigenvector (cyclicChar m)
      (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)
      (cyclicGenerator_mulVec_cyclicChar hm η) s)
    have hrow (j : ZMod m) :
        ∑ k : ZMod m, NormedSpace.exp (s • cyclicGenerator m η) j k * cyclicObservable m k =
          2 + (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
            cyclicChar m j).re := by
      have hsto := Matrix.isStochasticMatrix_exp_smul hQ hs
      have hsplit : ∀ k : ZMod m,
          NormedSpace.exp (s • cyclicGenerator m η) j k * cyclicObservable m k =
            2 * NormedSpace.exp (s • cyclicGenerator m η) j k +
              NormedSpace.exp (s • cyclicGenerator m η) j k * (cyclicObservable m k - 2) :=
        fun k ↦ by ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsto.row_sum j, mul_one]
      congr 1
      simpa [Matrix.mulVec, dotProduct, cyclicChar_re] using hexp_vec j
    have hdbl : ∑ j : ZMod m, ∑ k : ZMod m,
        uniformZMod m j * cyclicObservable m j *
          NormedSpace.exp (s • cyclicGenerator m η) j k * cyclicObservable m k =
        ∑ j : ZMod m, uniformZMod m j * cyclicObservable m j *
          (∑ k : ZMod m, NormedSpace.exp (s • cyclicGenerator m η) j k * cyclicObservable m k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdbl]
    simp_rw [hrow]
    have hsimp_j : ∀ j : ZMod m,
        uniformZMod m j * cyclicObservable m j *
          (2 + (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
            cyclicChar m j).re) =
        2 * (uniformZMod m j * cyclicObservable m j) +
          2 * (m : ℝ)⁻¹ * (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
            cyclicChar m j).re +
          (m : ℝ)⁻¹ * ((cyclicObservable m j - 2) *
            (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
              cyclicChar m j).re) := fun j ↦ by
      simp only [uniformZMod]; ring
    simp_rw [hsimp_j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hzero_lin : ∑ j : ZMod m,
        (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
          cyclicChar m j).re = 0 := by
      have hs0 : ∑ j : ZMod m,
          Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
            cyclicChar m j = 0 := by
        rw [← Finset.mul_sum, sum_cyclicChar_eq_zero hm, mul_zero]
      simpa using congrArg Complex.re hs0
    have hquad_d : ∑ j : ZMod m, (cyclicObservable m j - 2) *
        (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
          cyclicChar m j).re =
        (m : ℝ) / 2 * Real.exp (-(cyclicDamping m η) * s) * Real.cos s := by
      have hfactor : Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) =
          ((Real.exp (-η * s) : ℝ) : ℂ) *
            Complex.exp ((s : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [cyclicDamping_apply, add_zero]
        push_cast; ring
      have hre_f : ∀ j : ZMod m,
          (Complex.exp ((s : ℂ) * (((-(cyclicDamping m η) : ℝ) : ℂ) + Complex.I)) *
            cyclicChar m j).re =
          Real.exp (-η * s) *
            (Complex.exp ((s : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
              cyclicChar m j).re := fun j ↦ by
        rw [hfactor, mul_assoc, Complex.re_ofReal_mul]
      simp_rw [hre_f]
      have hpull : ∀ j : ZMod m,
          (cyclicObservable m j - 2) * (Real.exp (-η * s) *
            (Complex.exp ((s : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
              cyclicChar m j).re) =
          Real.exp (-η * s) * ((cyclicObservable m j - 2) *
            (Complex.exp ((s : ℂ) * (((-(cyclicDamping m 0) : ℝ) : ℂ) + Complex.I)) *
              cyclicChar m j).re) := fun j ↦ by ring
      simp_rw [hpull, ← Finset.mul_sum, sum_cyclicObservable_mul_exp_re hm s]
      have hexp_add : Real.exp (-η * s) * Real.exp (-(cyclicDamping m 0) * s) =
          Real.exp (-(cyclicDamping m η) * s) := by
        rw [← Real.exp_add]
        congr 1
        simp only [cyclicDamping_apply, add_zero]
        ring
      calc Real.exp (-η * s) * ((m : ℝ) / 2 * Real.exp (-(cyclicDamping m 0) * s) * Real.cos s)
          = (m : ℝ) / 2 * (Real.exp (-η * s) * Real.exp (-(cyclicDamping m 0) * s)) *
              Real.cos s := by ring
        _ = (m : ℝ) / 2 * Real.exp (-(cyclicDamping m η) * s) * Real.cos s := by rw [hexp_add]
    rw [hzero_lin, mul_zero, add_zero, hquad_d]
    have hcancel : (m : ℝ)⁻¹ * ((m : ℝ) / 2 * Real.exp (-(cyclicDamping m η) * s) * Real.cos s) =
        (1 / 2 : ℝ) * Real.exp (-(cyclicDamping m η) * s) * Real.cos s := by
      field_simp [hm_pos.ne']
    linarith [hcancel]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hnonneg t ht
  · have hstat := isStationaryProcess_ctmcProcess hQ hπ_prob hπ (cyclicObservable m)
    have hmem (s : ℝ) :
        MemLp (fun ω ↦ cyclicObservable m (ctmcProcess s ω)) 2
          (ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m)) := by
      have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
      refine MemLp.of_bound ((hstat.measurable_eval s).aestronglyMeasurable) 3
        (Eventually.of_forall fun ω ↦ ?_)
      have hb := cyclicObservable_mem_Ioo hm (ctmcProcess s ω)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hb.1, hb.2]
    have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
    rw [ProbabilityTheory.covariance_comm, hstat.covariance_eq t 0, zero_sub,
      abs_of_nonpos ht, ← Real.cos_neg t]
    exact hnonneg (-t) (neg_nonneg.mpr ht)

/-- Exact two-time correlation `𝔼[g_m(X_0) g_m(X_t)] = 4 + (1 / 2) * exp (-d |t|) * cos t`
(`\eqref{eq:covariance}`) for all `t ∈ ℝ`, `m ≥ 3`, `η ≥ 0`. -/
public theorem integral_mul_cyclicObservable {m : ℕ} [NeZero m] (hm : 3 ≤ m) {η : ℝ} (hη : 0 ≤ η)
    (t : ℝ) :
    ∫ ω, cyclicObservable m (ctmcProcess 0 ω) * cyclicObservable m (ctmcProcess t ω)
        ∂(ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m)) =
      4 + (1 / 2 : ℝ) * Real.exp (-(cyclicDamping m η) * |t|) * Real.cos t := by
  have hQ := isMarkovGenerator_cyclicGenerator hm hη
  have hπ_prob := isProbDist_uniformZMod (m := m) (by omega)
  have hπ := vecMul_cyclicGenerator_uniform hm η
  have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hstat := isStationaryProcess_ctmcProcess hQ hπ_prob hπ (cyclicObservable m)
  have hmem (s : ℝ) :
      MemLp (fun ω ↦ cyclicObservable m (ctmcProcess s ω)) 2
        (ctmcPathMeasure (cyclicGenerator m η) (uniformZMod m)) := by
    refine MemLp.of_bound ((hstat.measurable_eval s).aestronglyMeasurable) 3
      (Eventually.of_forall fun ω ↦ ?_)
    have hb := cyclicObservable_mem_Ioo hm (ctmcProcess s ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hcov := covariance_cyclicObservable hm hη t
  rw [ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem t), integral_cyclicObservable hm hη 0,
    integral_cyclicObservable hm hη t] at hcov
  dsimp only [Pi.mul_apply] at hcov
  linarith

end CyclicEnvironment


end Papers.arxiv_2609_25084
