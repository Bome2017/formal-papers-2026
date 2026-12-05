module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.CarberyWright
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Noise Sensitivity and Low-Degree Concentration of Polynomial Threshold Functions

This module formalizes Appendix B (`appendix/s.ptfs-low-degree-concentration.tex`) of
arXiv:2604.22742, establishing the `p`-biased noise sensitivity bound for degree-`k` polynomial
threshold functions:

- `IsSignRep`, `exists_signRep_of_isPTF`: normalized degree-`k` `p`-biased sign-representations
- `IsRegularPoly`, `IsRegularPTF`, `regularity_is_small_influence` (**Claim B.2**)
- `ptf_noise_sensitivity_regular` (**Lemma B.6**): regular PTF noise sensitivity bound
- `criticalIndex`, `criticalPrefix`, `polyRestrict`, `boolRestrict`: critical indices and
  coordinate restrictions
- `random_restriction_regular` (**Lemma B.8**) and `random_restriction_determined` (**Lemma B.9**)
- `aux_for_induction` (**Claim B.10**): one-step random restriction dichotomy
- `ptf_noise_sensitivity_bound` (**Theorem B.1**):
  `NS_{1 - δ}^{(p)}[f] ≤ C(λ, k) * δ ^ (1 / (8 k + 2))` for `p ∈ (λ, 1 - λ)` and `f ∈ PTF_k`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Sign-representations, regularity, and Claim B.2 -/

/-- Boolean sign function: `sgnBool x = true ↔ 0 < x`. -/
@[expose] noncomputable def sgnBool (x : ℝ) : Bool := decide (0 < x)

theorem sgnBool_eq_decide (x : ℝ) : sgnBool x = decide (0 < x) := rfl

@[simp]
theorem sgnBool_eq_true_iff (x : ℝ) : sgnBool x = true ↔ 0 < x := by
  simp [sgnBool]

@[simp]
theorem sgnBool_eq_false_iff (x : ℝ) : sgnBool x = false ↔ x ≤ 0 := by
  simp [sgnBool]

/-- Multilinear polynomial `Q` has degree at most `k`. -/
@[expose] def IsMultilinearDeg {n : ℕ} (k : ℕ) (Q : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), k < S.card → Q S = 0

/-- Multilinear polynomial `Q` is normalized: `∑_{S ≠ ∅} Q_S^2 = 1`. -/
@[expose] def IsNormalizedPoly {n : ℕ} (Q : Finset (Fin n) → ℝ) : Prop :=
  ∑ S with S ≠ ∅, Q S ^ 2 = 1

theorem isNormalizedPoly_iff {n : ℕ} (Q : Finset (Fin n) → ℝ) :
    IsNormalizedPoly Q ↔ ∑ S with S ≠ ∅, Q S ^ 2 = 1 := Iff.rfl

/-- Degree-`k` `p`-biased sign-representation of `f : (Fin n → Bool) → Bool`. -/
@[expose] def IsSignRep {n : ℕ} (p : ℝ) (k : ℕ) (f : (Fin n → Bool) → Bool)
    (Q : Finset (Fin n) → ℝ) : Prop :=
  IsMultilinearDeg k Q ∧ IsNormalizedPoly Q ∧
    ∀ x : Fin n → Bool, f x = sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))

/-- `ε`-regularity of a multilinear polynomial `Q`: `∑_i w_i^4(Q) ≤ ε^2 (∑_i w_i^2(Q))^2`. -/
@[expose] def IsRegularPoly {n : ℕ} (ε : ℝ) (Q : Finset (Fin n) → ℝ) : Prop :=
  ∑ i : Fin n, multilinearInfluence Q i ^ 2 ≤
    ε ^ 2 * (∑ i : Fin n, multilinearInfluence Q i) ^ 2

theorem isRegularPoly_iff {n : ℕ} (ε : ℝ) (Q : Finset (Fin n) → ℝ) :
    IsRegularPoly ε Q ↔
      ∑ i : Fin n, multilinearInfluence Q i ^ 2 ≤
        ε ^ 2 * (∑ i : Fin n, multilinearInfluence Q i) ^ 2 := Iff.rfl

/-- A Boolean function `f` is `ε`-regular of degree `k` over `μ_p` if it admits an `ε`-regular
degree-`k` sign-representation over `μ_p`. -/
@[expose] def IsRegularPTF {n : ℕ} (p : ℝ) (k : ℕ) (ε : ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ Q : Finset (Fin n) → ℝ, IsSignRep p k f Q ∧ IsRegularPoly ε Q

/-- Evaluating a multilinear polynomial on `χ^{(p)}(x)` recovers its Fourier expansion. -/
theorem multilinearEval_biasedChiSingle {n : ℕ} (p : ℝ) (Q : Finset (Fin n) → ℝ)
    (x : Fin n → Bool) :
    multilinearEval Q (fun i => biasedChiSingle p (x i)) =
      ∑ S : Finset (Fin n), Q S * biasedChi p S x := by
  rw [multilinearEval_def]; rfl

theorem biasedFourierCoeff_multilinearEval {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Q : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p (fun x => multilinearEval Q (fun i => biasedChiSingle p (x i))) S =
      Q S := by
  simp_rw [multilinearEval_biasedChiSingle]
  rw [biasedFourierCoeff_sum]
  simp_rw [biasedFourierCoeff_const_mul, biasedFourierCoeff_biasedChi hp0 hp1]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact (h (Finset.mem_univ S)).elim

/-- Every `f ∈ PTF_k` admits an unnormalized degree-`k` multilinear polynomial `Q` over
`χ^{(p)}` whose sign equals `f`. -/
theorem exists_multilinear_sign_of_isPTF {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (Fin n → Bool) → Bool} (hf : IsPTF k f) :
    ∃ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q ∧
      ∀ x : Fin n → Bool, f x = sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i))) := by
  obtain ⟨c, hcdeg, hc⟩ := isPTF_iff_exists_multilinear_pos.1 hf
  set s : ℝ := Real.sqrt (p * (1 - p))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1))
  let Q : Finset (Fin n) → ℝ := fun T =>
    ∑ S : Finset (Fin n), if T ⊆ S then c S * p ^ (S.card - T.card) * s ^ T.card else 0
  refine ⟨Q, fun T hT => ?_, fun x => ?_⟩
  · refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with hTS
    · rw [hcdeg S (lt_of_lt_of_le hT (Finset.card_le_card hTS))]; ring
    · rfl
  · have hbit (i : Fin n) : bitVal ℝ (x i) = s * biasedChiSingle p (x i) + p := by
      simp only [biasedChiSingle_eq, s]
      field_simp [hs_pos.ne']; ring
    have heval : multilinearEval Q (fun i => biasedChiSingle p (x i)) =
        ∑ S : Finset (Fin n), c S * ∏ i ∈ S, bitVal ℝ (x i) := by
      rw [multilinearEval_def]
      have hexp (S : Finset (Fin n)) :
          ∏ i ∈ S, bitVal ℝ (x i) =
            ∑ T ∈ S.powerset, p ^ (S.card - T.card) * s ^ T.card *
              ∏ i ∈ T, biasedChiSingle p (x i) := by
        simp_rw [hbit]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTS : T ⊆ S := Finset.mem_powerset.1 hT
        rw [Finset.prod_const, Finset.card_sdiff_of_subset hTS, Finset.prod_mul_distrib,
          Finset.prod_const]
        ring
      simp_rw [hexp, Finset.mul_sum]
      calc ∑ T : Finset (Fin n), Q T * ∏ i ∈ T, biasedChiSingle p (x i)
          = ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
              if T ⊆ S then
                c S * (p ^ (S.card - T.card) * s ^ T.card * ∏ i ∈ T, biasedChiSingle p (x i))
              else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            simp only [Q, Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        _ = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              if T ⊆ S then
                c S * (p ^ (S.card - T.card) * s ^ T.card * ∏ i ∈ T, biasedChiSingle p (x i))
              else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext T; simp
    rw [heval]
    cases hfx : f x
    · symm; simp only [sgnBool_eq_false_iff]
      by_contra hlt
      have ht := (hc x).2 (not_le.1 hlt)
      rw [hfx] at ht; exact Bool.false_ne_true ht
    · exact ((sgnBool_eq_true_iff _).2 ((hc x).1 hfx)).symm

/-- Every non-constant `f ∈ PTF_k` admits a normalized degree-`k` sign-representation over `μ_p`. -/
theorem exists_signRep_of_isPTF {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (Fin n → Bool) → Bool} (hf : IsPTF k f) (hnc : ∃ x y, f x ≠ f y) :
    ∃ Q : Finset (Fin n) → ℝ, IsSignRep p k f Q := by
  obtain ⟨Q, hdeg, hsgn⟩ := exists_multilinear_sign_of_isPTF hp0 hp1 hf
  set V : ℝ := ∑ S with S ≠ ∅, Q S ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_pos : 0 < V := by
    rcases eq_or_lt_of_le hV_nn with h0 | hpos
    · exfalso
      have hQ0 : ∀ S : Finset (Fin n), S ≠ ∅ → Q S = 0 := fun S hS => by
        have hle : Q S ^ 2 ≤ V :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _)
            (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
        have hsq : Q S ^ 2 = 0 := le_antisymm (hle.trans h0.symm.le) (sq_nonneg _)
        exact sq_eq_zero_iff.1 hsq
      obtain ⟨x, y, hxy⟩ := hnc
      have hconst (z : Fin n → Bool) :
          multilinearEval Q (fun i => biasedChiSingle p (z i)) = Q ∅ :=
        multilinearEval_of_forall_nonempty (fun S hS => hQ0 S hS.ne_empty) _
      rw [hsgn x, hsgn y, hconst x, hconst y] at hxy
      exact hxy rfl
    · exact hpos
  let r : ℝ := (Real.sqrt V)⁻¹
  have hr_pos : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hV_pos)
  refine ⟨fun S => r * Q S, fun S hS => by dsimp only; rw [hdeg S hS, mul_zero], ?_, fun x => ?_⟩
  · simp only [IsNormalizedPoly, mul_pow, ← Finset.mul_sum]
    have hsq : r ^ 2 = V⁻¹ := by rw [inv_pow, Real.sq_sqrt hV_pos.le]
    rw [hsq, inv_mul_cancel₀ hV_pos.ne']
  · have hmul : multilinearEval (fun S => r * Q S) (fun i => biasedChiSingle p (x i)) =
        r * multilinearEval Q (fun i => biasedChiSingle p (x i)) := by
      simp only [multilinearEval_def, mul_assoc, ← Finset.mul_sum]
    rw [hsgn x, hmul]
    by_cases hpos : 0 < multilinearEval Q (fun i => biasedChiSingle p (x i))
    · simp [sgnBool, hpos, mul_pos hr_pos hpos]
    · simp [sgnBool, hpos, not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr_pos.le (not_lt.1 hpos))]

/-- **Claim B.2** (`appendix/s.ptfs-low-degree-concentration.tex:66-79`):
if `Q` is normalized, `ε`-regular, and of degree `≤ k`, then `w_j^2(Q) ≤ ε * k` for every `j`. -/
theorem regularity_is_small_influence {n k : ℕ} {Q : Finset (Fin n) → ℝ}
    (hdeg : IsMultilinearDeg k Q) (hnorm : IsNormalizedPoly Q) {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : IsRegularPoly ε Q) (j : Fin n) :
    multilinearInfluence Q j ≤ ε * (k : ℝ) := by
  have hsum_le : ∑ i : Fin n, multilinearInfluence Q i ≤ (k : ℝ) := by
    rw [sum_multilinearInfluence]
    calc ∑ S : Finset (Fin n), (S.card : ℝ) * Q S ^ 2
        ≤ ∑ S : Finset (Fin n), (k : ℝ) * (if S ≠ ∅ then Q S ^ 2 else 0) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : S = ∅
          · subst hS; simp
          · simp only [hS, ne_eq, not_false_eq_true, ↓reduceIte]
            rcases le_or_gt S.card k with hk | hk
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
            · rw [hdeg S hk]; simp
      _ = (k : ℝ) * ∑ S with S ≠ ∅, Q S ^ 2 := by rw [← Finset.mul_sum, Finset.sum_filter]
      _ = (k : ℝ) := by rw [hnorm, mul_one]
  have hsum_nn : 0 ≤ ∑ i : Fin n, multilinearInfluence Q i :=
    Finset.sum_nonneg fun i _ => multilinearInfluence_nonneg Q i
  have hsq : multilinearInfluence Q j ^ 2 ≤ (ε * (k : ℝ)) ^ 2 := by
    calc multilinearInfluence Q j ^ 2
        ≤ ∑ i : Fin n, multilinearInfluence Q i ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ε ^ 2 * (∑ i : Fin n, multilinearInfluence Q i) ^ 2 := hreg
      _ ≤ ε ^ 2 * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_le 2) (sq_nonneg ε)
      _ = (ε * (k : ℝ)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (multilinearInfluence_nonneg Q j) (by positivity) two_ne_zero).1 hsq

/-! ### Lemma B.6: Noise sensitivity of regular PTFs -/

private theorem one_sub_pow_le_mul {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ r ≤ (r : ℝ) * ε := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (1 - ε) ^ r := pow_nonneg (by linarith) r
    have h2 : (1 - ε) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- Second moment of `Q(χ(x)) - Q(χ(y))` under the `(p, 1 - ε)`-noisy pair `(x, y)`. -/
private theorem noisy_diff_sq_expect_le {n k : ℕ} {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {Q : Finset (Fin n) → ℝ} (hdeg : IsMultilinearDeg k Q)
    (hnorm : IsNormalizedPoly Q) :
    ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p ε x y *
          (multilinearEval Q (fun i => biasedChiSingle p (x i)) -
            multilinearEval Q (fun i => biasedChiSingle p (y i))) ^ 2 ≤
      2 * (k : ℝ) * ε := by
  let g : (Fin n → Bool) → ℝ := fun x => multilinearEval Q (fun i => biasedChiSingle p (x i))
  have hEx : ∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p ε x y * g x ^ 2 =
      ∑ S : Finset (Fin n), Q S ^ 2 := by
    have h1 : ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p ε x y * g x ^ 2 =
        bernoulliAverage p (fun x => g x ^ 2) := by
      simp only [bernoulliAverage]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, sum_noisyWeight_right, one_mul]
    rw [h1, biased_parseval hp0 hp1]
    exact Finset.sum_congr rfl fun S _ => by rw [biasedFourierCoeff_multilinearEval hp0 hp1]
  have hEy : ∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p ε x y * g y ^ 2 =
      ∑ S : Finset (Fin n), Q S ^ 2 := by
    have h1 : ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p ε x y * g y ^ 2 =
        bernoulliAverage p (fun y => g y ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [bernoulliAverage]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ∑ x : Fin n → Bool, bernoulliWeight p x * (noisyWeight p ε x y * g y ^ 2) =
          (∑ x : Fin n → Bool, bernoulliWeight p x * noisyWeight p ε x y) * g y ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this, sum_bernoulliWeight_mul_noisyWeight]
    rw [h1, biased_parseval hp0 hp1]
    exact Finset.sum_congr rfl fun S _ => by rw [biasedFourierCoeff_multilinearEval hp0 hp1]
  have hExy : ∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x * g y) =
      ∑ S : Finset (Fin n), (1 - ε) ^ S.card * Q S ^ 2 := by
    have h1 : ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x * g y) =
        biasedInner p g (biasedNoiseOp p ε g) := by
      simp only [biasedInner_eq_bernoulliAverage, bernoulliAverage, biasedNoiseOp_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h1, biased_plancherel hp0 hp1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1, biasedFourierCoeff_multilinearEval hp0 hp1]
    ring
  have hexp : ∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2 =
      2 * ∑ S : Finset (Fin n), (1 - (1 - ε) ^ S.card) * Q S ^ 2 := by
    have hlin : ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2 =
        (∑ x : Fin n → Bool, bernoulliWeight p x *
          ∑ y : Fin n → Bool, noisyWeight p ε x y * g x ^ 2) +
        (∑ x : Fin n → Bool, bernoulliWeight p x *
          ∑ y : Fin n → Bool, noisyWeight p ε x y * g y ^ 2) -
        2 * (∑ x : Fin n → Bool, bernoulliWeight p x *
          ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x * g y)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hlin, hEx, hEy, hExy, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  change ∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2 ≤ _
  rw [hexp]
  calc 2 * ∑ S : Finset (Fin n), (1 - (1 - ε) ^ S.card) * Q S ^ 2
      ≤ 2 * ∑ S : Finset (Fin n), ((k : ℝ) * ε) * (if S ≠ ∅ then Q S ^ 2 else 0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (by norm_num)
        by_cases hS : S = ∅
        · subst hS; simp
        · simp only [hS, ne_eq, not_false_eq_true, ↓reduceIte]
          rcases le_or_gt S.card k with hk | hk
          · have h1 : 1 - (1 - ε) ^ S.card ≤ (S.card : ℝ) * ε := one_sub_pow_le_mul hε0 hε1
            have h2 : (S.card : ℝ) * ε ≤ (k : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε0
            exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
          · rw [hdeg S hk]; simp
    _ = 2 * ((k : ℝ) * ε * ∑ S with S ≠ ∅, Q S ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_filter]
    _ = 2 * (k : ℝ) * ε := by rw [hnorm, mul_one]; ring

/-- Parametrized regular PTF noise sensitivity bound with separate noise rate `ε ∈ (0, 1]` and
regularity parameter `ε_reg > 0`:
`NS_{1 - ε}^{(p)}[f] ≤ C(λ, k) * (ε ^ (1 / (2k + 1)) + ε_reg ^ (1 / (3k + 1)))`. -/
theorem ptf_noise_sensitivity_of_regular_param {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p ε ε_reg : ℝ}, lam < p → p < 1 - lam →
      0 < ε → ε ≤ 1 → 0 < ε_reg →
      ∀ f : (Fin n → Bool) → Bool, IsRegularPTF p k ε_reg f →
        biasedNoiseSensitivity p ε f ≤
          C * (ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) + ε_reg ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨Cac, hCac_pos, hac⟩ := hypercube_anticoncentration hlam0 hlam1.le hk
  let C : ℝ := Cac + 2 * (k : ℝ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {n p ε ε_reg} hlp hpl hε0 hε1 hreg_pos f
      ⟨Q, ⟨hdeg, hnorm, hsgn⟩, hreg⟩ => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  let g : (Fin n → Bool) → ℝ := fun x => multilinearEval Q (fun i => biasedChiSingle p (x i))
  let Δ : ℝ := ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hε0 _
  let α : ℝ := Real.sqrt (ε / Δ)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (div_pos hε0 hΔ_pos)
  have hα_sq : α ^ 2 = ε / Δ := Real.sq_sqrt (div_pos hε0 hΔ_pos).le
  -- Pointwise split: `f x ≠ f y` implies `|g x| ≤ α` or `α ≤ |g x - g y|`.
  have hpt (x y : Fin n → Bool) :
      (if f x ≠ f y then (1 : ℝ) else 0) ≤
        (if |g x| ≤ α then 1 else 0) + (g x - g y) ^ 2 / α ^ 2 := by
    by_cases hne : f x ≠ f y
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hsmall : |g x| ≤ α
      · simp only [hsmall, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
      · simp only [hsmall, ↓reduceIte, zero_add]
        push Not at hsmall
        have hdiff_ge : α ≤ |g x - g y| := by
          by_contra hlt; push Not at hlt
          have hsame : sgnBool (g x) = sgnBool (g y) := by
            rcases lt_or_ge 0 (g x) with hgx | hgx
            · have h1 : α < g x := by rwa [abs_of_pos hgx] at hsmall
              have h2 : 0 < g y := by linarith [(abs_lt.1 hlt).2]
              simp [sgnBool, hgx, h2]
            · have h1 : α < -g x := by rwa [abs_of_nonpos hgx] at hsmall
              have h2 : g y ≤ 0 := by linarith [(abs_lt.1 hlt).1]
              simp [sgnBool, not_lt.2 hgx, not_lt.2 h2]
          exact hne ((hsgn x).trans (hsame.trans (hsgn y).symm))
        rw [one_le_div (sq_pos_of_pos hα_pos)]
        calc α ^ 2 ≤ |g x - g y| ^ 2 := pow_le_pow_left₀ hα_pos.le hdiff_ge 2
          _ = (g x - g y) ^ 2 := sq_abs _
    · simp only [hne, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if |g x| ≤ α then 1 else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ (g x - g y) ^ 2 / α ^ 2 := by positivity
      linarith
  have hsplit : biasedNoiseSensitivity p ε f ≤
      (∑ x with |g x| ≤ α, bernoulliWeight p x) +
        (∑ x : Fin n → Bool, bernoulliWeight p x *
          ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2) / α ^ 2 := by
    calc biasedNoiseSensitivity p ε f
        ≤ ∑ x : Fin n → Bool, bernoulliWeight p x *
            ∑ y : Fin n → Bool, noisyWeight p ε x y *
              ((if |g x| ≤ α then 1 else 0) + (g x - g y) ^ 2 / α ^ 2) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt x y) (noisyWeight_nonneg hp0.le hp1.le hε0.le hε1 x y))
              (bernoulliWeight_nonneg hp0.le hp1.le x)
      _ = (∑ x : Fin n → Bool, bernoulliWeight p x *
            (if |g x| ≤ α then 1 else 0)) +
          (∑ x : Fin n → Bool, bernoulliWeight p x *
            ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2) / α ^ 2 := by
          have h1 : ∀ x : Fin n → Bool,
              ∑ y : Fin n → Bool, noisyWeight p ε x y *
                ((if |g x| ≤ α then 1 else 0) + (g x - g y) ^ 2 / α ^ 2) =
              (if |g x| ≤ α then 1 else 0) +
                (∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2) / α ^ 2 := by
            intro x
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_mul, sum_noisyWeight_right, one_mul]
            · rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun y _ => (mul_div_assoc _ _ _).symm
          simp_rw [h1, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => (mul_div_assoc _ _ _).symm
      _ = _ := by
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have hterm1 : ∑ x with |g x| ≤ α, bernoulliWeight p x ≤
      Cac * (α ^ ((k : ℝ)⁻¹) + ε_reg ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹)) := by
    have hprob := measureReal_pi_biasedChiMeasure hp0.le hp1.le
      {z : Fin n → ℝ | |multilinearEval Q z - 0| ≤ α}
    have heq_set : ∑ x with |g x| ≤ α, bernoulliWeight p x =
        (Measure.pi fun _ : Fin n => biasedChiMeasure p).real
          {z : Fin n → ℝ | |multilinearEval Q z - 0| ≤ α} := by
      rw [hprob, bernoulliProb_eq_sum]
      refine Finset.sum_congr (by ext x; simp [g]) fun _ _ => rfl
    rw [heq_set]
    exact hac hlp.le hpl.le Q hdeg hnorm hreg_pos hreg 0 hα_pos
  have hα_exp : α ^ ((k : ℝ)⁻¹) = Δ := by
    dsimp only [α, Δ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hε0 hΔ_pos).le,
      show ε / ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) = ε ^ (1 - ((2 * k + 1 : ℕ) : ℝ)⁻¹) by
        rw [Real.rpow_sub hε0, Real.rpow_one],
      ← Real.rpow_mul hε0.le]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hden : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk_ne, hden]; ring
  have hterm2 : (∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p ε x y * (g x - g y) ^ 2) / α ^ 2 ≤
      2 * (k : ℝ) * Δ := by
    have hnum := noisy_diff_sq_expect_le hp0 hp1 hε0.le hε1 hdeg hnorm
    calc _ ≤ (2 * (k : ℝ) * ε) / α ^ 2 := div_le_div_of_nonneg_right hnum (sq_pos_of_pos hα_pos).le
      _ = 2 * (k : ℝ) * Δ := by rw [hα_sq]; field_simp [hε0.ne', hΔ_pos.ne']
  rw [hα_exp] at hterm1
  have h1_nn : 0 ≤ Δ := hΔ_pos.le
  have h2_nn : 0 ≤ ε_reg ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by positivity
  dsimp only [C, Δ] at *
  nlinarith

/-- **Lemma B.6** (`appendix/s.ptfs-low-degree-concentration.tex:154-191`):
if `f ∈ PTF_k` is `ε`-regular over `μ_p` (`p ∈ (λ, 1 - λ)`, `ε ∈ (0, 1]`), then
`NS_{1 - ε}^{(p)}[f] ≤ C(λ, k) * ε ^ (1 / (8 k))`. -/
theorem ptf_noise_sensitivity_regular {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p ε : ℝ}, lam < p → p < 1 - lam → 0 < ε → ε ≤ 1 →
      ∀ f : (Fin n → Bool) → Bool, IsRegularPTF p k ε f →
        biasedNoiseSensitivity p ε f ≤ C * ε ^ (((8 * k : ℕ) : ℝ)⁻¹) := by
  obtain ⟨C₀, hC0_pos, hmain⟩ := ptf_noise_sensitivity_of_regular_param hlam0 hlam1 hk
  refine ⟨2 * C₀, by positivity, fun {n p ε} hlp hpl hε0 hε1 f hf => ?_⟩
  have h1 := hmain hlp hpl hε0 hε1 hε0 f hf
  have he1 : ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) ≤ ε ^ (((8 * k : ℕ) : ℝ)⁻¹) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1 ?_
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 8 * k))
  have he2 : ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) ≤ ε ^ (((8 * k : ℕ) : ℝ)⁻¹) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1 ?_
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : 3 * k + 1 ≤ 8 * k))
  nlinarith

/-! ### Coordinate restrictions, critical indices, and Lemmas B.8 & B.9 -/

/-- Restriction of a multilinear polynomial `Q` obtained by fixing coordinates `i ∈ Z` to `x i`.
Coefficients on sets intersecting `Z` are set to `0`, keeping the same ambient index `Fin n`. -/
@[expose] def polyRestrict {n : ℕ} (Q : Finset (Fin n) → ℝ) (Z : Finset (Fin n))
    (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if Disjoint S Z then ∑ T ∈ Z.powerset, Q (S ∪ T) * ∏ i ∈ T, x i else 0

/-- Restriction of a Boolean function `f` obtained by fixing coordinates `i ∈ Z` to `a i`. -/
@[expose] def boolRestrict {n : ℕ} (f : (Fin n → Bool) → Bool) (Z : Finset (Fin n))
    (a : Fin n → Bool) (y : Fin n → Bool) : Bool :=
  f (Z.piecewise a y)

theorem boolRestrict_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (Z : Finset (Fin n))
    (a y : Fin n → Bool) : boolRestrict f Z a y = f (Z.piecewise a y) := rfl

theorem polyRestrict_deg {n k : ℕ} {Q : Finset (Fin n) → ℝ} (hdeg : IsMultilinearDeg k Q)
    (Z : Finset (Fin n)) (x : Fin n → ℝ) : IsMultilinearDeg k (polyRestrict Q Z x) := by
  intro S hS
  simp only [polyRestrict]
  split_ifs
  · refine Finset.sum_eq_zero fun T _ => ?_
    rw [hdeg (S ∪ T) (lt_of_lt_of_le hS (Finset.card_le_card Finset.subset_union_left)), zero_mul]
  · rfl

theorem multilinearEval_polyRestrict {n : ℕ} (Q : Finset (Fin n) → ℝ) (Z : Finset (Fin n))
    (x y : Fin n → ℝ) :
    multilinearEval (polyRestrict Q Z x) y = multilinearEval Q (Z.piecewise x y) := by
  rw [multilinearEval_def, multilinearEval_def]
  have hsplit (U : Finset (Fin n)) :
      ∏ i ∈ U, Z.piecewise x y i = (∏ i ∈ U ∩ Z, x i) * (∏ i ∈ U \ Z, y i) := by
    rw [← Finset.prod_inter_mul_prod_sdiff U Z]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by
        rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_inter.1 hi).2]
    · refine Finset.prod_congr rfl fun i hi => by
        rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_sdiff.1 hi).2]
  have hsum : ∑ S : Finset (Fin n), polyRestrict Q Z x S * ∏ i ∈ S, y i =
      ∑ S ∈ Zᶜ.powerset, ∑ T ∈ Z.powerset, Q (S ∪ T) * (∏ i ∈ T, x i) * (∏ i ∈ S, y i) := by
    calc ∑ S : Finset (Fin n), polyRestrict Q Z x S * ∏ i ∈ S, y i
        = ∑ S with Disjoint S Z,
            (∑ T ∈ Z.powerset, Q (S ∪ T) * ∏ i ∈ T, x i) * ∏ i ∈ S, y i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [polyRestrict]; split_ifs <;> simp
      _ = ∑ S ∈ Zᶜ.powerset, ∑ T ∈ Z.powerset, Q (S ∪ T) * (∏ i ∈ T, x i) * (∏ i ∈ S, y i) := by
          refine Finset.sum_congr ?_ fun S _ => ?_
          · ext S; simp [Finset.subset_compl_iff_disjoint_right]
          · rw [Finset.sum_mul]
  rw [hsum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 heq
    simp only [Finset.mem_product, Finset.mem_powerset] at h1 h2
    have hdisj1 : Disjoint S₁ Z := Finset.subset_compl_iff_disjoint_right.1 h1.1
    have hdisj2 : Disjoint S₂ Z := Finset.subset_compl_iff_disjoint_right.1 h2.1
    have hT : T₁ = T₂ := by
      have h1' : (S₁ ∪ T₁) ∩ Z = T₁ := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hdisj1,
          Finset.empty_union, Finset.inter_eq_left.2 h1.2]
      have h2' : (S₂ ∪ T₂) ∩ Z = T₂ := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hdisj2,
          Finset.empty_union, Finset.inter_eq_left.2 h2.2]
      rw [← h1', ← h2', heq]
    have hS : S₁ = S₂ := by
      have h1' : (S₁ ∪ T₁) \ Z = S₁ := by
        rw [Finset.union_sdiff_distrib, hdisj1.sdiff_eq_left,
          Finset.sdiff_eq_empty_iff_subset.2 h1.2, Finset.union_empty]
      have h2' : (S₂ ∪ T₂) \ Z = S₂ := by
        rw [Finset.union_sdiff_distrib, hdisj2.sdiff_eq_left,
          Finset.sdiff_eq_empty_iff_subset.2 h2.2, Finset.union_empty]
      rw [← h1', ← h2', heq]
    exact Prod.ext hS hT
  · intro U _
    refine ⟨(U \ Z, U ∩ Z), ?_, Finset.sdiff_union_inter U Z⟩
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.subset_compl_iff_disjoint_right.2 Finset.sdiff_disjoint,
      Finset.inter_subset_right⟩
  · rintro ⟨S, T⟩ hST
    simp only [Finset.mem_product, Finset.mem_powerset] at hST
    have hdisj : Disjoint S Z := Finset.subset_compl_iff_disjoint_right.1 hST.1
    rw [hsplit (S ∪ T)]
    have h1 : (S ∪ T) ∩ Z = T := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
        Finset.empty_union, Finset.inter_eq_left.2 hST.2]
    have h2 : (S ∪ T) \ Z = S := by
      rw [Finset.union_sdiff_distrib, hdisj.sdiff_eq_left,
        Finset.sdiff_eq_empty_iff_subset.2 hST.2, Finset.union_empty]
    rw [h1, h2]; ring

/-- Helper: `polyRestrict Q Z (χ(x)) S` is a degree-`≤ k` multilinear polynomial in `χ(x)`. -/
private def restrictCoeffPoly {n : ℕ} (Q : Finset (Fin n) → ℝ) (Z S : Finset (Fin n)) :
    Finset (Fin n) → ℝ :=
  fun T => if T ⊆ Z then Q (S ∪ T) else 0

private theorem polyRestrict_eq_multilinearEval {n : ℕ} (Q : Finset (Fin n) → ℝ)
    (Z S : Finset (Fin n)) (hdisj : Disjoint S Z) (x : Fin n → ℝ) :
    polyRestrict Q Z x S = multilinearEval (restrictCoeffPoly Q Z S) x := by
  simp only [polyRestrict, hdisj, ↓reduceIte, multilinearEval_def, restrictCoeffPoly]
  have hterm (T : Finset (Fin n)) :
      (if T ⊆ Z then Q (S ∪ T) else 0) * ∏ i ∈ T, x i =
        if T ⊆ Z then Q (S ∪ T) * ∏ i ∈ T, x i else 0 := by
    by_cases h : T ⊆ Z <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; simp

private theorem restrictCoeffPoly_deg {n k : ℕ} {Q : Finset (Fin n) → ℝ}
    (hdeg : IsMultilinearDeg k Q) (Z S : Finset (Fin n)) :
    IsMultilinearDeg k (restrictCoeffPoly Q Z S) := by
  intro T hT
  simp only [restrictCoeffPoly]
  split_ifs
  · exact hdeg (S ∪ T) (lt_of_lt_of_le hT (Finset.card_le_card Finset.subset_union_right))
  · rfl

private theorem distExpect_polyRestrict_sq {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Q : Finset (Fin n) → ℝ) (Z S : Finset (Fin n)) (hdisj : Disjoint S Z) :
    distExpect (bernoulliWeight p)
        (fun x => polyRestrict Q Z (fun i => biasedChiSingle p (x i)) S ^ 2) =
      ∑ T ∈ Z.powerset, Q (S ∪ T) ^ 2 := by
  simp_rw [polyRestrict_eq_multilinearEval Q Z S hdisj]
  change bernoulliAverage p (fun x =>
      multilinearEval (restrictCoeffPoly Q Z S) (fun i => biasedChiSingle p (x i)) ^ 2) = _
  rw [biased_parseval hp0 hp1]
  simp_rw [biasedFourierCoeff_multilinearEval hp0 hp1, restrictCoeffPoly]
  have hterm (T : Finset (Fin n)) :
      (if T ⊆ Z then Q (S ∪ T) else 0) ^ 2 = if T ⊆ Z then Q (S ∪ T) ^ 2 else 0 := by
    by_cases h : T ⊆ Z <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; simp

private theorem sum_powerset_sq_eq_influence {n : ℕ} (Q : Finset (Fin n) → ℝ)
    (Z : Finset (Fin n)) {i : Fin n} (hi : i ∉ Z) :
    ∑ S with Disjoint S Z ∧ i ∈ S, ∑ T ∈ Z.powerset, Q (S ∪ T) ^ 2 =
      multilinearInfluence Q i := by
  rw [multilinearInfluence_def, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ hST
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hST ⊢
    exact Finset.mem_union_left T hST.1.2
  · rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at h1 h2
    have hT : T₁ = T₂ := by
      have h1' : (S₁ ∪ T₁) ∩ Z = T₁ := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 h1.1.1,
          Finset.empty_union, Finset.inter_eq_left.2 h1.2]
      have h2' : (S₂ ∪ T₂) ∩ Z = T₂ := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 h2.1.1,
          Finset.empty_union, Finset.inter_eq_left.2 h2.2]
      rw [← h1', ← h2', heq]
    have hS : S₁ = S₂ := by
      have h1' : (S₁ ∪ T₁) \ Z = S₁ := by
        rw [Finset.union_sdiff_distrib, h1.1.1.sdiff_eq_left,
          Finset.sdiff_eq_empty_iff_subset.2 h1.2, Finset.union_empty]
      have h2' : (S₂ ∪ T₂) \ Z = S₂ := by
        rw [Finset.union_sdiff_distrib, h2.1.1.sdiff_eq_left,
          Finset.sdiff_eq_empty_iff_subset.2 h2.2, Finset.union_empty]
      rw [← h1', ← h2', heq]
    exact Prod.ext hS hT
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    refine ⟨(U \ Z, U ∩ Z), ?_, Finset.sdiff_union_inter U Z⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    exact ⟨⟨Finset.sdiff_disjoint, Finset.mem_sdiff.2 ⟨hU, hi⟩⟩, Finset.inter_subset_right⟩
  · intro _ _; rfl

private theorem multilinearInfluence_polyRestrict_of_mem {n : ℕ} (Q : Finset (Fin n) → ℝ)
    (Z : Finset (Fin n)) (x : Fin n → ℝ) {i : Fin n} (hi : i ∈ Z) :
    multilinearInfluence (polyRestrict Q Z x) i = 0 := by
  rw [multilinearInfluence_def]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
  have hnd : ¬ Disjoint S Z := Finset.not_disjoint_iff.2 ⟨i, hiS, hi⟩
  simp [polyRestrict, hnd]

private theorem multilinearInfluence_polyRestrict_eq_sum {n : ℕ} (Q : Finset (Fin n) → ℝ)
    (Z : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    multilinearInfluence (polyRestrict Q Z x) i =
      ∑ S with Disjoint S Z ∧ i ∈ S, polyRestrict Q Z x S ^ 2 := by
  rw [multilinearInfluence_def, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h1 : Disjoint S Z <;> by_cases h2 : i ∈ S <;> simp [polyRestrict, h1, h2]

/-- Permutation of `Fin n` sorting coordinates by non-increasing `multilinearInfluence Q`. -/
noncomputable def influenceSortPerm {n : ℕ} (Q : Finset (Fin n) → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n => OrderDual.toDual (multilinearInfluence Q i))

theorem influenceSortPerm_antitone {n : ℕ} (Q : Finset (Fin n) → ℝ) {a b : Fin n} (hab : a ≤ b) :
    multilinearInfluence Q (influenceSortPerm Q b) ≤
      multilinearInfluence Q (influenceSortPerm Q a) :=
  Tuple.monotone_sort (fun i : Fin n => OrderDual.toDual (multilinearInfluence Q i)) hab

/-- Tail sum of influences `σ_{m+1}^2(Q) = ∑_{j ≥ m} w_{σ(j)}^2(Q)`. -/
@[expose] noncomputable def tailInfluenceSum {n : ℕ} (Q : Finset (Fin n) → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin n with m ≤ j.val, multilinearInfluence Q (influenceSortPerm Q j)

/-- Set of the top `m` coordinates of `Q` by influence. -/
@[expose] noncomputable def criticalPrefix {n : ℕ} (Q : Finset (Fin n) → ℝ) (m : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ((influenceSortPerm Q).symm i).val < m

theorem criticalPrefix_eq {n : ℕ} (Q : Finset (Fin n) → ℝ) (m : ℕ) :
    criticalPrefix Q m =
      Finset.univ.filter fun i : Fin n => ((influenceSortPerm Q).symm i).val < m := rfl

theorem card_criticalPrefix_le {n : ℕ} (Q : Finset (Fin n) → ℝ) (m : ℕ) :
    (criticalPrefix Q m).card ≤ m := by
  have hcard : (criticalPrefix Q m).card =
      (Finset.univ.filter fun j : Fin n => j.val < m).card := by
    refine Finset.card_bij (fun i _ => (influenceSortPerm Q).symm i) ?_ ?_ ?_
    · intro i hi; simp only [criticalPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact (influenceSortPerm Q).symm.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨influenceSortPerm Q j, by simp [criticalPrefix, hj], by simp⟩
  rw [hcard]
  calc (Finset.univ.filter fun j : Fin n => j.val < m).card
      ≤ (Finset.range m).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hj ⊢
          exact hj
        · intro a _ b _ h; exact Fin.ext h
    _ = m := Finset.card_range m

theorem sum_compl_criticalPrefix_eq_tail {n : ℕ} (Q : Finset (Fin n) → ℝ) (m : ℕ) :
    ∑ i with i ∉ criticalPrefix Q m, multilinearInfluence Q i = tailInfluenceSum Q m := by
  rw [tailInfluenceSum]
  refine Finset.sum_bij (fun i _ => (influenceSortPerm Q).symm i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [criticalPrefix, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; exact (influenceSortPerm Q).symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨influenceSortPerm Q j, by simp [criticalPrefix, hj], by simp⟩
  · intro i _; simp

/-- **Critical index** `K(Q, ε)` (`appendix/s.ptfs-low-degree-concentration.tex:199-204`):
smallest `m ≥ 0` such that `w_j^2(Q) ≤ ε^2 * σ_{m+1}^2(Q)` for all `j ≥ m` in the sorted order. -/
noncomputable def criticalIndex {n : ℕ} (Q : Finset (Fin n) → ℝ) (ε : ℝ) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, ∀ j : Fin n, m ≤ j.val →
      multilinearInfluence Q (influenceSortPerm Q j) ≤ ε ^ 2 * tailInfluenceSum Q m from
    ⟨n, fun j hj => absurd hj (not_le.2 j.isLt)⟩)

theorem criticalIndex_le {n : ℕ} (Q : Finset (Fin n) → ℝ) (ε : ℝ) :
    criticalIndex Q ε ≤ n := by
  classical
  exact Nat.find_min' _ fun j hj => absurd hj (not_le.2 j.isLt)

theorem exists_gt_of_lt_criticalIndex {n : ℕ} (Q : Finset (Fin n) → ℝ) (ε : ℝ) {m : ℕ}
    (hm : m < criticalIndex Q ε) :
    ∃ j : Fin n, m ≤ j.val ∧
      ε ^ 2 * tailInfluenceSum Q m < multilinearInfluence Q (influenceSortPerm Q j) := by
  classical
  have hfail := Nat.find_min (show ∃ r : ℕ, ∀ j : Fin n, r ≤ j.val →
      multilinearInfluence Q (influenceSortPerm Q j) ≤ ε ^ 2 * tailInfluenceSum Q r from
    ⟨n, fun j hj => absurd hj (not_le.2 j.isLt)⟩) hm
  push Not at hfail
  exact hfail

theorem criticalIndex_spec {n : ℕ} (Q : Finset (Fin n) → ℝ) (ε : ℝ) {i : Fin n}
    (hi : i ∉ criticalPrefix Q (criticalIndex Q ε)) :
    multilinearInfluence Q i ≤
      ε ^ 2 * ∑ j with j ∉ criticalPrefix Q (criticalIndex Q ε), multilinearInfluence Q j := by
  classical
  rw [sum_compl_criticalPrefix_eq_tail]
  have hspec := Nat.find_spec (show ∃ m : ℕ, ∀ j : Fin n, m ≤ j.val →
      multilinearInfluence Q (influenceSortPerm Q j) ≤ ε ^ 2 * tailInfluenceSum Q m from
    ⟨n, fun j hj => absurd hj (not_le.2 j.isLt)⟩)
  have hge : criticalIndex Q ε ≤ ((influenceSortPerm Q).symm i).val := by
    simp only [criticalPrefix, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hi
  have h1 := hspec ((influenceSortPerm Q).symm i) hge
  simpa [criticalIndex] using h1

theorem tailInfluenceSum_le_pow {n : ℕ} (Q : Finset (Fin n) → ℝ) {ε : ℝ}
    {m : ℕ} (hm : m ≤ criticalIndex Q ε) :
    tailInfluenceSum Q m ≤ (1 - ε ^ 2) ^ m * tailInfluenceSum Q 0 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < criticalIndex Q ε := Nat.lt_of_succ_le hm
    have hfail := Nat.find_min (show ∃ r : ℕ, ∀ j : Fin n, r ≤ j.val →
        multilinearInfluence Q (influenceSortPerm Q j) ≤ ε ^ 2 * tailInfluenceSum Q r from
      ⟨n, fun j hj => absurd hj (not_le.2 j.isLt)⟩) hm_lt
    push Not at hfail
    obtain ⟨j₀, hj0_ge, hj0_gt⟩ := hfail
    have hm_lt_n : m < n := lt_of_le_of_lt hj0_ge j₀.isLt
    let jm : Fin n := ⟨m, hm_lt_n⟩
    have hjm_ge : multilinearInfluence Q (influenceSortPerm Q j₀) ≤
        multilinearInfluence Q (influenceSortPerm Q jm) :=
      influenceSortPerm_antitone Q (Fin.mk_le_mk.2 hj0_ge)
    have hsplit : tailInfluenceSum Q m =
        multilinearInfluence Q (influenceSortPerm Q jm) + tailInfluenceSum Q (m + 1) := by
      simp only [tailInfluenceSum]
      have hset : (Finset.univ.filter fun j : Fin n => m ≤ j.val) =
          insert jm (Finset.univ.filter fun j : Fin n => m + 1 ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jm]
        omega
      have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin n => m + 1 ≤ j.val) := by
        simp [jm]
      rw [hset, Finset.sum_insert hnotmem]
    have hstep : tailInfluenceSum Q (m + 1) ≤ (1 - ε ^ 2) * tailInfluenceSum Q m := by
      linarith
    have h1 : 0 ≤ 1 - ε ^ 2 := by
      have htail_nn : 0 ≤ tailInfluenceSum Q m :=
        Finset.sum_nonneg fun j _ => multilinearInfluence_nonneg Q _
      have hnext_nn : 0 ≤ tailInfluenceSum Q (m + 1) :=
        Finset.sum_nonneg fun j _ => multilinearInfluence_nonneg Q _
      by_contra hneg; push Not at hneg
      have hpos : 0 < tailInfluenceSum Q m := by
        rcases eq_or_lt_of_le htail_nn with h0 | hp
        · rw [← h0, mul_zero] at hj0_gt
          have hjm_nn := multilinearInfluence_nonneg Q (influenceSortPerm Q j₀)
          have : multilinearInfluence Q (influenceSortPerm Q j₀) ≤ tailInfluenceSum Q m :=
            Finset.single_le_sum (fun _ _ => multilinearInfluence_nonneg Q _)
              (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj0_ge⟩)
          linarith
        · exact hp
      nlinarith
    calc tailInfluenceSum Q (m + 1)
        ≤ (1 - ε ^ 2) * tailInfluenceSum Q m := hstep
      _ ≤ (1 - ε ^ 2) * ((1 - ε ^ 2) ^ m * tailInfluenceSum Q 0) :=
          mul_le_mul_of_nonneg_left (ih hm_lt.le) h1
      _ = (1 - ε ^ 2) ^ (m + 1) * tailInfluenceSum Q 0 := by rw [pow_succ']; ring

/-- **Lemma B.8** (`appendix/s.ptfs-low-degree-concentration.tex:208-261`):
randomly fixing variables up to the `ε`-critical index produces an `(α * ε)`-regular polynomial
with probability at least `τ(λ, k) > 0`. -/
theorem random_restriction_regular {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (k : ℕ) :
    ∃ α τ : ℝ, 0 < α ∧ 0 < τ ∧
      ∀ {n : ℕ} {p ε : ℝ}, lam < p → p < 1 - lam → 0 < ε →
        ∀ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q →
          let Z := criticalPrefix Q (criticalIndex Q ε)
          τ ≤ bernoulliProb p fun x =>
            IsRegularPoly (α * ε) (polyRestrict Q Z (fun i => biasedChiSingle p (x i))) := by
  classical
  obtain ⟨C₂, hC2_pos, h2fn⟩ := biased_two_function_hypercontractivity hlam0 hlam1 k
  let τ : ℝ := 1 / (8 * C₂)
  let α : ℝ := Real.sqrt (4 * C₂ / τ)
  have hτ_pos : 0 < τ := by positivity
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα_sq : α ^ 2 = 4 * C₂ / τ := Real.sq_sqrt (by positivity)
  refine ⟨α, τ, hα_pos, hτ_pos, fun {n p ε} hlp hpl hε0 Q hdeg => ?_⟩
  intro Z
  rw [bernoulliProb_eq_sum]
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have hsum_w : ∑ x : Fin n → Bool, bernoulliWeight p x = 1 := by
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  set σ2 : ℝ := ∑ i with i ∉ Z, multilinearInfluence Q i
  have hσ2_nn : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => multilinearInfluence_nonneg Q i
  rcases eq_or_lt_of_le hσ2_nn with hσ0 | hσ_pos
  · -- Degenerate case `σ2 = 0`: every restriction is identically regular (`0 ≤ 0`).
    have hall : ∀ x : Fin n → Bool,
        IsRegularPoly (α * ε) (polyRestrict Q Z (fun i => biasedChiSingle p (x i))) := by
      intro x
      have hzero_i (i : Fin n) :
          multilinearInfluence (polyRestrict Q Z (fun j => biasedChiSingle p (x j))) i = 0 := by
        by_cases hi : i ∈ Z
        · exact multilinearInfluence_polyRestrict_of_mem Q Z _ hi
        · have hi0 : multilinearInfluence Q i = 0 := by
            have hle : multilinearInfluence Q i ≤ σ2 :=
              Finset.single_le_sum (f := fun j => multilinearInfluence Q j)
                (fun _ _ => multilinearInfluence_nonneg Q _)
                (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
            exact le_antisymm (hle.trans hσ0.symm.le) (multilinearInfluence_nonneg Q i)
          rw [multilinearInfluence_polyRestrict_eq_sum]
          refine Finset.sum_eq_zero fun S hS => ?_
          have hS1 := (Finset.mem_filter.1 hS).2
          have hS0 : polyRestrict Q Z (fun j => biasedChiSingle p (x j)) S = 0 := by
            simp only [polyRestrict, hS1.1, ↓reduceIte]
            refine Finset.sum_eq_zero fun T _ => ?_
            have hQ0 : Q (S ∪ T) = 0 := by
              have hle : Q (S ∪ T) ^ 2 ≤ multilinearInfluence Q i := by
                rw [multilinearInfluence_def]
                exact Finset.single_le_sum (fun _ _ => sq_nonneg _)
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_union_left T hS1.2⟩)
              exact sq_eq_zero_iff.1 (le_antisymm (hle.trans hi0.le) (sq_nonneg _))
            rw [hQ0, zero_mul]
          rw [hS0, zero_pow two_ne_zero]
      simp [IsRegularPoly, hzero_i]
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool =>
        IsRegularPoly (α * ε) (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))) =
        Finset.univ := by ext x; simp [hall x]
    rw [hfilt, hsum_w]
    have hC2_ge1 : 1 ≤ C₂ := by
      have h1 := h2fn (n := n) hlp hpl
        (fun S : Finset (Fin n) => if S = ∅ then 1 else 0)
        (fun S : Finset (Fin n) => if S = ∅ then 1 else 0)
        (fun S hS => by
          have hne : S ≠ ∅ := fun h => by rw [h] at hS; simp at hS
          simp [hne])
        (fun S hS => by
          have hne : S ≠ ∅ := fun h => by rw [h] at hS; simp at hS
          simp [hne])
      have hev (x : Fin n → Bool) :
          multilinearEval (fun S : Finset (Fin n) => if S = ∅ then (1 : ℝ) else 0)
            (fun i => biasedChiSingle p (x i)) = 1 := by
        rw [multilinearEval_def, Finset.sum_eq_single ∅]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hev] at h1
      simp only [distExpect_eq_sum, one_pow, mul_one, hsum_w] at h1
      linarith
    dsimp only [τ]
    rw [div_le_one (by positivity)]; linarith
  -- Non-degenerate case `σ2 > 0`.
  let R : (Fin n → Bool) → Finset (Fin n) → ℝ :=
    fun x => polyRestrict Q Z (fun i => biasedChiSingle p (x i))
  -- Key moment bounds for `w_i^2(R)` and `w_i^4(R)` for each `i ∉ Z`.
  have hEw2 (i : Fin n) (hi : i ∉ Z) :
      distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) i) =
        multilinearInfluence Q i := by
    simp only [R, distExpect_eq_sum]
    simp_rw [multilinearInfluence_polyRestrict_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Disjoint S Z ∧ i ∈ S),
        ∑ x : Fin n → Bool, bernoulliWeight p x * R x S ^ 2 =
          ∑ T ∈ Z.powerset, Q (S ∪ T) ^ 2 := fun S hS =>
      distExpect_polyRestrict_sq hp0 hp1 Q Z S (Finset.mem_filter.1 hS).2.1
    rw [Finset.sum_congr rfl hterm]
    exact sum_powerset_sq_eq_influence Q Z hi
  have hEw4 (i : Fin n) (hi : i ∉ Z) :
      distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) i ^ 2) ≤
        C₂ * multilinearInfluence Q i ^ 2 := by
    let F_i := Finset.univ.filter fun S : Finset (Fin n) => Disjoint S Z ∧ i ∈ S
    have hsq_exp (x : Fin n → Bool) :
        multilinearInfluence (R x) i ^ 2 =
          ∑ S ∈ F_i, ∑ T ∈ F_i, R x S ^ 2 * R x T ^ 2 := by
      rw [multilinearInfluence_polyRestrict_eq_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]
    simp_rw [hsq_exp, distExpect_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ S ∈ F_i, ∑ x : Fin n → Bool, ∑ T ∈ F_i,
            bernoulliWeight p x * (R x S ^ 2 * R x T ^ 2)
        = ∑ S ∈ F_i, ∑ T ∈ F_i,
            distExpect (bernoulliWeight p) (fun x => R x S ^ 2 * R x T ^ 2) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_comm]; rfl
      _ ≤ ∑ S ∈ F_i, ∑ T ∈ F_i,
            C₂ * distExpect (bernoulliWeight p) (fun x => R x S ^ 2) *
              distExpect (bernoulliWeight p) (fun x => R x T ^ 2) := by
          refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => ?_
          have hSd := (Finset.mem_filter.1 hS).2.1
          have hTd := (Finset.mem_filter.1 hT).2.1
          simp_rw [R, polyRestrict_eq_multilinearEval Q Z S hSd,
            polyRestrict_eq_multilinearEval Q Z T hTd]
          exact h2fn hlp hpl (restrictCoeffPoly Q Z S) (restrictCoeffPoly Q Z T)
            (restrictCoeffPoly_deg hdeg Z S) (restrictCoeffPoly_deg hdeg Z T)
      _ = C₂ * (∑ S ∈ F_i, distExpect (bernoulliWeight p) (fun x => R x S ^ 2)) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ = C₂ * multilinearInfluence Q i ^ 2 := by
          congr 2
          have hterm : ∀ S ∈ F_i,
              distExpect (bernoulliWeight p) (fun x => R x S ^ 2) =
                ∑ T ∈ Z.powerset, Q (S ∪ T) ^ 2 := fun S hS =>
            distExpect_polyRestrict_sq hp0 hp1 Q Z S (Finset.mem_filter.1 hS).2.1
          rw [Finset.sum_congr rfl hterm]
          exact sum_powerset_sq_eq_influence Q Z hi
  -- Define `X x = ∑_i w_i^4(R x)` and `Y x = ∑_i w_i^2(R x)`.
  let X : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, multilinearInfluence (R x) i ^ 2
  let Y : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, multilinearInfluence (R x) i
  have hX_eq (x : Fin n → Bool) :
      X x = ∑ i with i ∉ Z, multilinearInfluence (R x) i ^ 2 := by
    simp only [X, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Z
    · simp only [hi, not_true_eq_false, ↓reduceIte, R]
      rw [multilinearInfluence_polyRestrict_of_mem Q Z _ hi, zero_pow two_ne_zero]
    · simp [hi]
  have hY_eq (x : Fin n → Bool) :
      Y x = ∑ i with i ∉ Z, multilinearInfluence (R x) i := by
    simp only [Y, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Z
    · simp only [hi, not_true_eq_false, ↓reduceIte, R]
      exact multilinearInfluence_polyRestrict_of_mem Q Z _ hi
    · simp [hi]
  have hEX : distExpect (bernoulliWeight p) X ≤ C₂ * ε ^ 2 * σ2 ^ 2 := by
    simp only [distExpect_eq_sum]
    simp_rw [hX_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i with i ∉ Z, distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) i ^ 2)
        ≤ ∑ i with i ∉ Z, C₂ * multilinearInfluence Q i ^ 2 :=
          Finset.sum_le_sum fun i hi => hEw4 i (Finset.mem_filter.1 hi).2
      _ = C₂ * ∑ i with i ∉ Z, multilinearInfluence Q i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * ∑ i with i ∉ Z, (ε ^ 2 * σ2) * multilinearInfluence Q i := by
          gcongr with i hi
          rw [sq]
          exact mul_le_mul_of_nonneg_right (criticalIndex_spec Q ε (Finset.mem_filter.1 hi).2)
            (multilinearInfluence_nonneg Q i)
      _ = C₂ * ε ^ 2 * σ2 ^ 2 := by rw [← Finset.mul_sum]; ring
  have hEY : distExpect (bernoulliWeight p) Y = σ2 := by
    simp only [distExpect_eq_sum]
    simp_rw [hY_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => hEw2 i (Finset.mem_filter.1 hi).2
  have hEY2 : distExpect (bernoulliWeight p) (fun x => Y x ^ 2) ≤ C₂ * σ2 ^ 2 := by
    have hsq_Y (x : Fin n → Bool) :
        Y x ^ 2 = ∑ i with i ∉ Z, ∑ j with j ∉ Z,
          multilinearInfluence (R x) i * multilinearInfluence (R x) j := by
      rw [hY_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp_rw [hsq_Y, distExpect_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i with i ∉ Z, ∑ x : Fin n → Bool, ∑ j with j ∉ Z,
            bernoulliWeight p x * (multilinearInfluence (R x) i * multilinearInfluence (R x) j)
        = ∑ i with i ∉ Z, ∑ j with j ∉ Z,
            distExpect (bernoulliWeight p)
              (fun x => multilinearInfluence (R x) i * multilinearInfluence (R x) j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; rfl
      _ ≤ ∑ i with i ∉ Z, ∑ j with j ∉ Z,
            C₂ * multilinearInfluence Q i * multilinearInfluence Q j := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have hhi : i ∉ Z := (Finset.mem_filter.1 hi).2
          have hhj : j ∉ Z := (Finset.mem_filter.1 hj).2
          have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
            (fun x => Real.sqrt (bernoulliWeight p x) * multilinearInfluence (R x) i)
            (fun x => Real.sqrt (bernoulliWeight p x) * multilinearInfluence (R x) j)
          have hlhs : ∑ x : Fin n → Bool,
              (Real.sqrt (bernoulliWeight p x) * multilinearInfluence (R x) i) *
              (Real.sqrt (bernoulliWeight p x) * multilinearInfluence (R x) j) =
              distExpect (bernoulliWeight p)
                (fun x => multilinearInfluence (R x) i * multilinearInfluence (R x) j) := by
            simp only [distExpect_eq_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hnn := bernoulliWeight_nonneg hp0.le hp1.le x
            calc _ = (Real.sqrt (bernoulliWeight p x) * Real.sqrt (bernoulliWeight p x)) *
                    (multilinearInfluence (R x) i * multilinearInfluence (R x) j) := by ring
              _ = _ := by rw [Real.mul_self_sqrt hnn]
          have hr1 : ∑ x : Fin n → Bool,
              (Real.sqrt (bernoulliWeight p x) * multilinearInfluence (R x) i) ^ 2 =
              distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) i ^ 2) := by
            simp only [distExpect_eq_sum]
            refine Finset.sum_congr rfl fun x _ => by
              rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
          have hr2 : ∑ x : Fin n → Bool,
              (Real.sqrt (bernoulliWeight p x) * multilinearInfluence (R x) j) ^ 2 =
              distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) j ^ 2) := by
            simp only [distExpect_eq_sum]
            refine Finset.sum_congr rfl fun x _ => by
              rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
          rw [hlhs, hr1, hr2] at hCS
          have hnnL : 0 ≤ distExpect (bernoulliWeight p)
              (fun x => multilinearInfluence (R x) i * multilinearInfluence (R x) j) :=
            Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
              (mul_nonneg (multilinearInfluence_nonneg _ _) (multilinearInfluence_nonneg _ _))
          have hnnR : 0 ≤ C₂ * multilinearInfluence Q i * multilinearInfluence Q j :=
            mul_nonneg (mul_nonneg hC2_pos.le (multilinearInfluence_nonneg Q i))
              (multilinearInfluence_nonneg Q j)
          refine (pow_le_pow_iff_left₀ hnnL hnnR two_ne_zero).1 ?_
          calc _ ≤ distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) i ^ 2) *
                distExpect (bernoulliWeight p) (fun x => multilinearInfluence (R x) j ^ 2) := hCS
            _ ≤ (C₂ * multilinearInfluence Q i ^ 2) * (C₂ * multilinearInfluence Q j ^ 2) :=
                mul_le_mul (hEw4 i hhi) (hEw4 j hhj)
                  (Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
                    (sq_nonneg _)) (by positivity)
            _ = (C₂ * multilinearInfluence Q i * multilinearInfluence Q j) ^ 2 := by ring
      _ = C₂ * σ2 ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
  -- Paley–Zygmund gives `Pr[Y > σ2 / 2] ≥ 2 τ`.
  have hEY2_pos : 0 < ∑ x : Fin n → Bool, bernoulliWeight p x * Y x ^ 2 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x))
      (fun x => Real.sqrt (bernoulliWeight p x) * Y x)
    have hlhs : ∑ x : Fin n → Bool,
        Real.sqrt (bernoulliWeight p x) * (Real.sqrt (bernoulliWeight p x) * Y x) = σ2 := by
      rw [← hEY, distExpect_eq_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    have hr1 : ∑ x : Fin n → Bool, Real.sqrt (bernoulliWeight p x) ^ 2 = 1 := by
      rw [← hsum_w]
      exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)
    have hr2 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * Y x) ^ 2 =
        ∑ x : Fin n → Bool, bernoulliWeight p x * Y x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    rw [hlhs, hr1, hr2, one_mul] at hCS
    exact lt_of_lt_of_le (sq_pos_of_pos hσ_pos) hCS
  have hPZ := paley_zygmunt_fin (bernoulliWeight_nonneg hp0.le hp1.le) hsum_w
    (fun x => Finset.sum_nonneg fun i _ => multilinearInfluence_nonneg (R x) i)
    (t := 1 / 2) (by norm_num) (by norm_num) hEY2_pos
  have hY_prob : 2 * τ ≤ ∑ x with (1 / 2 : ℝ) * σ2 < Y x, bernoulliWeight p x := by
    have h1 : 2 * τ ≤ (1 - (1 / 2 : ℝ)) ^ 2 * σ2 ^ 2 /
        (∑ x : Fin n → Bool, bernoulliWeight p x * Y x ^ 2) := by
      rw [le_div_iff₀ hEY2_pos]
      calc 2 * τ * ∑ x : Fin n → Bool, bernoulliWeight p x * Y x ^ 2
          ≤ 2 * τ * (C₂ * σ2 ^ 2) := mul_le_mul_of_nonneg_left hEY2 (by positivity)
        _ = (1 - (1 / 2 : ℝ)) ^ 2 * σ2 ^ 2 := by dsimp only [τ]; field_simp [hC2_pos.ne']; ring
    rw [← hEY] at h1 ⊢
    exact h1.trans hPZ
  -- Markov gives `Pr[X > (α ε)^2 * σ2^2 / 4] ≤ τ`.
  have hX_prob : ∑ x with (α * ε) ^ 2 * (σ2 ^ 2 / 4) < X x, bernoulliWeight p x ≤ τ := by
    have hthresh : 0 < (α * ε) ^ 2 * (σ2 ^ 2 / 4) := by positivity
    have hmk : ((α * ε) ^ 2 * (σ2 ^ 2 / 4)) *
        (∑ x with (α * ε) ^ 2 * (σ2 ^ 2 / 4) < X x, bernoulliWeight p x) ≤
        distExpect (bernoulliWeight p) X := by
      rw [Finset.mul_sum]
      calc ∑ x with (α * ε) ^ 2 * (σ2 ^ 2 / 4) < X x,
              (α * ε) ^ 2 * (σ2 ^ 2 / 4) * bernoulliWeight p x
          ≤ ∑ x with (α * ε) ^ 2 * (σ2 ^ 2 / 4) < X x, bernoulliWeight p x * X x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt := (Finset.mem_filter.1 hx).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hlt.le (bernoulliWeight_nonneg hp0.le hp1.le x)
        _ ≤ ∑ x : Fin n → Bool, bernoulliWeight p x * X x :=
            Finset.sum_le_univ_sum_of_nonneg fun x =>
              mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : distExpect (bernoulliWeight p) X ≤ τ * ((α * ε) ^ 2 * (σ2 ^ 2 / 4)) := by
      refine hEX.trans_eq ?_
      rw [mul_pow, hα_sq]; field_simp [hτ_pos.ne']
    nlinarith
  -- `Y x > σ2 / 2 ∧ X x ≤ (α ε)^2 (σ2^2 / 4)` implies `IsRegularPoly (α ε) (R x)`.
  set Good := Finset.univ.filter fun x : Fin n → Bool => (1 / 2 : ℝ) * σ2 < Y x
  set Bad := Finset.univ.filter fun x : Fin n → Bool => (α * ε) ^ 2 * (σ2 ^ 2 / 4) < X x
  set Reg := Finset.univ.filter fun x : Fin n → Bool => IsRegularPoly (α * ε) (R x)
  have hsub : Good \ Bad ⊆ Reg := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hYgt : (1 / 2 : ℝ) * σ2 < Y x := (Finset.mem_filter.1 hx.1).2
    have hXle : X x ≤ (α * ε) ^ 2 * (σ2 ^ 2 / 4) := by
      by_contra hlt; push Not at hlt
      exact hx.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, hlt⟩)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    change X x ≤ (α * ε) ^ 2 * Y x ^ 2
    have hYsq : σ2 ^ 2 / 4 ≤ Y x ^ 2 := by nlinarith
    exact hXle.trans (mul_le_mul_of_nonneg_left hYsq (sq_nonneg _))
  have hdiff_ge : (∑ x ∈ Good, bernoulliWeight p x) - (∑ x ∈ Bad, bernoulliWeight p x) ≤
      ∑ x ∈ Good \ Bad, bernoulliWeight p x := by
    have h1 : ∑ x ∈ Good, bernoulliWeight p x =
        (∑ x ∈ Good \ Bad, bernoulliWeight p x) + ∑ x ∈ Good ∩ Bad, bernoulliWeight p x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Good Bad), Finset.sdiff_union_inter]
    have h2 : ∑ x ∈ Good ∩ Bad, bernoulliWeight p x ≤ ∑ x ∈ Bad, bernoulliWeight p x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun x _ _ => bernoulliWeight_nonneg hp0.le hp1.le x
    linarith
  have hmono : ∑ x ∈ Good \ Bad, bernoulliWeight p x ≤ ∑ x ∈ Reg, bernoulliWeight p x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => bernoulliWeight_nonneg hp0.le hp1.le x
  linarith

end Papers.arxiv_2604_22742
