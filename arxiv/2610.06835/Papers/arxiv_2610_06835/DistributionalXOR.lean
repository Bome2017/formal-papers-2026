module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.MultiplicativeGamma2

/-!
# Distributional XOR Lemma for Quantum Query Complexity

This module formalizes Section 8.3 of arXiv:2610.06835 ("Distributional Quantum Query
Complexity"):

- `xorPow` and `decSignMat_xorPow`: $k$-fold XOR of a Boolean decision problem and tensor
  factorization of its sign matrix $S_{f^{\oplus k}} = S_f^{\otimes k}$.
- `decision_delta2_bounds` (`lem:decision-delta2-bounds`): characterization of distributional
  quantum query complexity of a Boolean decision problem via $\bar{\delta}_2^\mu$.
- `distributional_xor` (`thm:distributional-xor`): distributional quantum query XOR lemma.
-/

namespace Papers.arxiv_2610_06835

open Matrix Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder

public section

/-- The `k`-fold XOR `f^{⊕ k}(x_1, …, x_k) = f(x_1) ⊕ ⋯ ⊕ f(x_k)` of a Boolean function `f`. -/
@[expose] def xorPow {Dom : Type*} (k : ℕ) (f : Dom → Bool) : (Fin k → Dom) → Bool :=
  fun x => Fin.foldl k (fun acc i => xor acc (f (x i))) false

private lemma sign_xorPow {Dom : Type*} (k : ℕ) (f : Dom → Bool) (x : Fin k → Dom) :
    (if xorPow k f x then (-1 : ℂ) else 1) =
      ∏ i : Fin k, (if f (x i) then (-1 : ℂ) else 1) := by
  induction k with
  | zero => simp [xorPow]
  | succ k ih =>
    unfold xorPow
    rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc]
    have hprev := ih (fun i : Fin k => x i.castSucc)
    dsimp only [xorPow] at hprev
    have hxor : ∀ a b : Bool,
        (if (a ^^ b) = true then (-1 : ℂ) else 1) =
          (if a = true then (-1 : ℂ) else 1) * (if b = true then (-1 : ℂ) else 1) := by
      intro a b; cases a <;> cases b <;> simp
    rw [← hprev, hxor]
    rfl

/-- The decision sign matrix of `xorPow k f` equals the `k`-fold tensor power of `decSignMat f`. -/
lemma decSignMat_xorPow {Dom : Type*} (k : ℕ) (f : Dom → Bool) :
    decSignMat (xorPow k f) = matTensorPow k (decSignMat f) := by
  ext x y
  simp only [decSignMat_apply, matTensorPow_apply]
  have h1 : ∀ a b : Bool,
      (if a = b then (1 : ℂ) else -1) =
        (if a then (-1 : ℂ) else 1) * (if b then (-1 : ℂ) else 1) := by
    intro a b; cases a <;> cases b <;> simp
  rw [h1, sign_xorPow, sign_xorPow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => (h1 (f (x i)) (f (y i))).symm

/-- Lemma 8.9 (`lem:decision-delta2-bounds`): characterization of distributional query complexity
of a Boolean decision problem `g` with bias `β ∈ (0, 1)` via `distDelta2`. -/
theorem decision_delta2_bounds {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (((1 / 2 : ℝ) : EReal) *
        distDelta2 inp μ (allOnes Dom) ((((β ^ 2)⁻¹ : ℝ) : ℂ) • decSignMat g) ≤
      (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : EReal)) ∧
    ((distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : EReal) ≤
      (((20 * Real.logb 2 (2 / β) / (1 - β) : ℝ) : EReal)) *
        distDelta2 inp μ (allOnes Dom) (((β⁻¹ : ℝ) : ℂ) • decSignMat g)) := by
  have hfeas : ∃ T : ℕ, ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T := by
    refine ⟨Fintype.card ι, (computesWithError_iff_exists_validGram hμ (by linarith) _).mpr ?_⟩
    have h1_mem : (1 : Matrix Dom Dom ℂ) ∈ witnessSet (fun x => {g x}) μ :=
      one_mem_witnessSet hμ (fun x => ⟨g x, rfl⟩)
    have h1_gram : IsGramMatrix (1 : Matrix Dom Dom ℂ) := ⟨Matrix.PosSemidef.one, fun _ => by simp⟩
    refine ⟨1, ⟨h1_gram, 1, h1_mem, ?_⟩, canConvert_allOnes_one_of_injective hinj⟩
    have hpsd : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).PosSemidef :=
      Matrix.PosSemidef.one.hadamard (distProj_posSemidef μ)
    have h1_tr : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).trace = 1 :=
      witnessSet_trace_distProj h1_mem
    have hrf1 : rootFidelity ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ)
        ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) = 1 := by
      unfold rootFidelity
      rw [CFC.sqrt_mul_sqrt_self ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) hpsd.nonneg,
        PosSemidef.traceNorm_eq_trace_re hpsd, h1_tr, Complex.one_re]
    rw [hrf1]
    exact Real.sqrt_le_one.mpr (by linarith)
  have hQmem : ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2)
      (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2)) :=
    Nat.sInf_mem (s := {T : ℕ | ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T}) hfeas
  have hSg_tr : (decSignMat g ⊙ distProj μ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, decSignMat_apply, distProj_apply,
      ↓reduceIte, one_mul]
    have h1 : ∑ x : Dom, ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)) =
        ∑ x : Dom, (μ x : ℂ) := Finset.sum_congr rfl fun x _ => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
    rw [h1, ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
  constructor
  · -- Lower bound: (1/2) * δ_2(J, S_g / β^2) ≤ Q_{(1-β)/2}(g)
    obtain ⟨Φ, hΦ_gram, hΦ_fid, hΦ_conv⟩ := decision_sign_characterization_upper g hμ hQmem
    have hΦ_fid' : Real.sqrt (β ^ 2) ≤
      rootFidelity (Φ ⊙ distProj μ) (decSignMat g ⊙ distProj μ) := by
      rwa [Real.sqrt_sq (le_of_lt hβ0)]
    have hlow := filtered_delta2_lowerbound hμ (decSignMat_isGramMatrix g).1 hSg_tr
      (pow_pos hβ0 2) (by nlinarith) hΦ_gram hΦ_fid' hΦ_conv
    have hhalf_pos : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (((1 / 2 : ℝ) : EReal)) *
            distDelta2 inp μ (allOnes Dom) ((((β ^ 2)⁻¹ : ℝ) : ℂ) • decSignMat g)
        ≤ (((1 / 2 : ℝ) : EReal)) *
            (((2 * distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : ℕ) : EReal)) :=
          mul_le_mul_of_nonneg_left hlow hhalf_pos
      _ = (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : EReal) := by
          have hcast : ((2 * distQueryComplexity inp (fun x => {g x}) μ
              ((1 - β) / 2) : ℕ) : EReal) =
              (((2 * (distQueryComplexity inp (fun x => {g x}) μ
                ((1 - β) / 2) : ℝ) : ℝ)) : EReal) := by
            push_cast; rfl
          rw [hcast, ← EReal.coe_mul]
          have hval : (1 / 2 : ℝ) * (2 * (distQueryComplexity inp (fun x => {g x}) μ
              ((1 - β) / 2) : ℝ)) =
              (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : ℝ) := by ring
          rw [hval]; rfl
  · -- Upper bound: Q_{(1-β)/2}(g) ≤ (20 log₂(2/β) / (1 - β)) * δ_2(J, S_g / β)
    have hcoef_pos : 0 < 20 * Real.logb 2 (2 / β) / (1 - β) := by
      have h2β : 1 < 2 / β := by rw [one_lt_div hβ0]; linarith
      have hlog : 0 < Real.logb 2 (2 / β) := Real.logb_pos (by norm_num) h2β
      exact div_pos (by positivity) (by linarith)
    by_cases htop : distDelta2 inp μ (allOnes Dom) (((β⁻¹ : ℝ) : ℂ) • decSignMat g) = ⊤
    · rw [htop, EReal.mul_top_of_pos (by exact_mod_cast hcoef_pos)]; exact le_top
    have hfin : distDelta2 inp μ (allOnes Dom) (((β⁻¹ : ℝ) : ℂ) • decSignMat g) < ⊤ :=
      lt_top_iff_ne_top.mpr htop
    have hβ2_pos : 0 < β ^ 2 := pow_pos hβ0 2
    have hβ2_lt : β ^ 2 < β := by nlinarith
    obtain ⟨Ψ, T, _hΨ_gram, hΨ_fid, hΨ_conv, hT_le⟩ :=
      filtered_delta2_upperbound hμ (decSignMat_isGramMatrix g).1 hSg_tr hβ2_pos hβ2_lt hβ1 hfin
    rw [Real.sqrt_sq (le_of_lt hβ0)] at hΨ_fid
    have hComp : ComputesWithError inp (fun x => {g x}) μ ((1 - β) / 2) T :=
      decision_sign_characterization_lower g hμ hβ0 hΨ_fid hΨ_conv
    have hQ_le_T : (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.sInf_le hComp
    have hd_nn : 0 ≤ (distDelta2 inp μ (allOnes Dom) (((β⁻¹ : ℝ) : ℂ) • decSignMat g)).toReal := by
      have h := distDelta2_nonneg inp μ allOnes_posSemidef
        ((decSignMat_isGramMatrix g).1.smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr hβ0))))
      rw [← EReal.coe_toReal htop (distDelta2_ne_bot _ _ _ _), ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h
      exact h
    have hfac1 : 10 * β / (β - β ^ 2) = 10 / (1 - β) := by
      have h1 : β ≠ 0 := ne_of_gt hβ0
      have h2 : 1 - β ≠ 0 := by linarith
      field_simp
    have harg : 2 * (1 - β ^ 2) / (β - β ^ 2) = 2 * (1 + β) / β := by
      have h1 : β ≠ 0 := ne_of_gt hβ0
      have h2 : 1 - β ≠ 0 := by linarith
      field_simp; ring
    have hlog_le : Real.logb 2 (2 * (1 + β) / β) ≤ 2 * Real.logb 2 (2 / β) := by
      have hle : 2 * (1 + β) / β ≤ (2 / β) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hβ0 (pow_pos hβ0 2)]; nlinarith
      calc Real.logb 2 (2 * (1 + β) / β)
          ≤ Real.logb 2 ((2 / β) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = 2 * Real.logb 2 (2 / β) := by rw [Real.logb_pow]; norm_num
    have hcoef_le : (10 * β / (β - β ^ 2)) * Real.logb 2 (2 * (1 - β ^ 2) / (β - β ^ 2)) ≤
        20 * Real.logb 2 (2 / β) / (1 - β) := by
      rw [hfac1, harg]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 10 / (1 - β))
      have hrew : 10 / (1 - β) * (2 * Real.logb 2 (2 / β)) =
          20 * Real.logb 2 (2 / β) / (1 - β) := by ring
      linarith
    have hreal : (distQueryComplexity inp (fun x => {g x}) μ ((1 - β) / 2) : ℝ) ≤
        (20 * Real.logb 2 (2 / β) / (1 - β)) *
          (distDelta2 inp μ (allOnes Dom) (((β⁻¹ : ℝ) : ℂ) • decSignMat g)).toReal :=
      hQ_le_T.trans (hT_le.trans (mul_le_mul_of_nonneg_right hcoef_le hd_nn))
    have hbot := distDelta2_ne_bot inp μ (allOnes Dom) (((β⁻¹ : ℝ) : ℂ) • decSignMat g)
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul]
    exact_mod_cast hreal

/-- Theorem 8.8 (`thm:distributional-xor`): distributional XOR lemma for quantum query
complexity. For `ε ∈ (0, 1/2)` and `k ≥ 1`,
`Q^{\mu^{\otimes k}}_{1/2 - (1/2)(2ε)^{k/2}}(f^{⊕ k}) ≥
  (k(1 - 2ε) / (40 log₂(1/ε))) Q^\mu_{1/2 - ε}(f)`. -/
theorem distributional_xor {Dom ι : Type*} [Fintype Dom]
    [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) * (1 - 2 * ε) / (40 * Real.logb 2 (1 / ε))) *
        (distQueryComplexity inp (fun x => {f x}) μ (1 / 2 - ε) : ℝ) ≤
      (distQueryComplexity (prodInp k inp) (fun x => {xorPow k f x}) (prodProbDist k μ)
        (1 / 2 - (1 / 2) * (2 * ε) ^ ((k : ℝ) / 2)) : ℝ) := by
  classical
  have h2ε0 : 0 < 2 * ε := by linarith
  have h2ε1 : 2 * ε < 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hup := (decision_delta2_bounds hinj f hμ h2ε0 h2ε1).2
  have hε_eq : (1 - 2 * ε) / 2 = 1 / 2 - ε := by ring
  have h2div : 2 / (2 * ε) = 1 / ε := by have hne := ne_of_gt hε0; field_simp
  rw [hε_eq, h2div] at hup
  let βk : ℝ := (2 * ε) ^ ((k : ℝ) / 2)
  have hβk0 : 0 < βk := Real.rpow_pos_of_pos h2ε0 _
  have hβk1 : βk < 1 := Real.rpow_lt_one (le_of_lt h2ε0) h2ε1 (by positivity)
  have hlow := (decision_delta2_bounds (prodInp_injective hinj k) (xorPow k f)
    (prodProbDist_isProbDist hμ k) hβk0 hβk1).1
  have hβk_err : (1 - βk) / 2 = 1 / 2 - (1 / 2) * (2 * ε) ^ ((k : ℝ) / 2) := by
    dsimp only [βk]; ring
  have hβk_sq : βk ^ 2 = (2 * ε) ^ k := by
    dsimp only [βk]
    rw [← Real.rpow_natCast ((2 * ε) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt h2ε0)]
    norm_num
  rw [hβk_err, hβk_sq] at hlow
  have hten : distDelta2 (prodInp k inp) (prodProbDist k μ) (allOnes (Fin k → Dom))
      (((((2 * ε) ^ k)⁻¹ : ℝ) : ℂ) • decSignMat (xorPow k f)) =
      (k : EReal) * distDelta2 inp μ (allOnes Dom) ((((2 * ε)⁻¹ : ℝ) : ℂ) • decSignMat f) := by
    have hSf_psd : ((((2 * ε)⁻¹ : ℝ) : ℂ) • decSignMat f).PosSemidef :=
      (decSignMat_isGramMatrix f).1.smul (Complex.zero_le_real.mpr (le_of_lt (inv_pos.mpr h2ε0)))
    have h1 := distDelta2_tensorPow inp hμ.1 allOnes_posSemidef hSf_psd hk
    rw [matTensorPow_allOnes, matTensorPow_smul, ← decSignMat_xorPow] at h1
    have hpow : ((((2 * ε)⁻¹ : ℝ) : ℂ)) ^ k = ((((2 * ε) ^ k)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow]
    rwa [hpow] at h1
  rw [hten] at hlow
  have hδ_ntop : distDelta2 inp μ (allOnes Dom) ((((2 * ε)⁻¹ : ℝ) : ℂ) • decSignMat f) ≠ ⊤ := by
    intro htop
    rw [htop] at hlow
    have hk_epos : (0 : EReal) < (k : EReal) := by exact_mod_cast hk_pos
    have hhalf_epos : (0 : EReal) < ((1 / 2 : ℝ) : EReal) := by
      exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
    rw [EReal.mul_top_of_pos hk_epos, EReal.mul_top_of_pos hhalf_epos] at hlow
    exact not_le_of_gt (EReal.coe_lt_top _) hlow
  have hδ_nbot := distDelta2_ne_bot inp μ (allOnes Dom) ((((2 * ε)⁻¹ : ℝ) : ℂ) • decSignMat f)
  set d : ℝ := (distDelta2 inp μ (allOnes Dom) ((((2 * ε)⁻¹ : ℝ) : ℂ) • decSignMat f)).toReal
  have hd_eq : distDelta2 inp μ (allOnes Dom) ((((2 * ε)⁻¹ : ℝ) : ℂ) • decSignMat f) =
      (d : EReal) :=
    (EReal.coe_toReal hδ_ntop hδ_nbot).symm
  rw [hd_eq] at hup hlow
  have hlow_r : ((k : ℝ) / 2) * d ≤
      (distQueryComplexity (prodInp k inp) (fun x => {xorPow k f x}) (prodProbDist k μ)
        (1 / 2 - (1 / 2) * (2 * ε) ^ ((k : ℝ) / 2)) : ℝ) := by
    have hrew : ((1 / 2 : ℝ) : EReal) * ((k : EReal) * (d : EReal)) =
        ((((k : ℝ) / 2) * d : ℝ) : EReal) := by
      have hk_coe : (k : EReal) = ((k : ℝ) : EReal) := rfl
      rw [hk_coe, ← EReal.coe_mul, ← EReal.coe_mul]; congr 1; ring
    rw [hrew] at hlow
    exact_mod_cast hlow
  have hup_r : (distQueryComplexity inp (fun x => {f x}) μ (1 / 2 - ε) : ℝ) ≤
      (20 * Real.logb 2 (1 / ε) / (1 - 2 * ε)) * d := by
    rw [← EReal.coe_mul] at hup
    exact_mod_cast hup
  have hlog_pos : 0 < Real.logb 2 (1 / ε) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hε0]; linarith)
  have hfactor_pos : 0 < (k : ℝ) * (1 - 2 * ε) / (40 * Real.logb 2 (1 / ε)) := by
    have h1 : 0 < 1 - 2 * ε := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hup_r (le_of_lt hfactor_pos)
  have hcancel : (k : ℝ) * (1 - 2 * ε) / (40 * Real.logb 2 (1 / ε)) *
      (20 * Real.logb 2 (1 / ε) / (1 - 2 * ε) * d) = ((k : ℝ) / 2) * d := by
    have h1 : 1 - 2 * ε ≠ 0 := by linarith
    have h2 : Real.logb 2 (1 / ε) ≠ 0 := ne_of_gt hlog_pos
    field_simp; ring
  linarith

end
end Papers.arxiv_2610_06835
