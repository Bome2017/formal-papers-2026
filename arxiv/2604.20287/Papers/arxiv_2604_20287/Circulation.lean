module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20287.PiecewiseAffine

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concentric-Square Burgers Vector Circulations Around Single Cores

This module proves the explicit counterclockwise boundary circulations around single dislocation
cores in the two middle strips `\Sigma_1` and `\Sigma_2` (Scardia and Tolotti, `arXiv:2604.20287`,
Section 2.3, Eq. (14)):

- `squareLoopCirculation_left`: around the fundamental square boundary `\partial Q_{1,k}` of
  half-side `r_{\bar n_1} = r_1` surrounding `D_0 + t_{1,k}`, the counterclockwise tangent
  circulation of `\beta` equals `2 r_{\bar n_1} (\nabla I_{\Delta_1^{b,\bar n_1}} e_2 -
  R_{-\theta} e_2) = -\tau\varepsilon b_1`.
- `squareLoopCirculation_right`: around any concentric dyadic-shell square of half-side
  `r_n` (`1 \le n \le \bar n_2`) surrounding `D_0 + t_{2,k}`, the counterclockwise tangent
  circulation of `\beta` equals `2 r_n (R_\theta e_2 - \nabla I_{\Delta_2^{b,n}} e_2) =
  -\tau\varepsilon b_2`.
-/

open MeasureTheory Set

@[expose] public section

namespace Papers.arxiv_2604_20287

private lemma dyadicRadius_eq_pow (r₀ : ℝ) (m : ℕ) :
    dyadicRadius r₀ m = (2 : ℝ) ^ m * r₀ := by
  induction m with
  | zero => simp [dyadicRadius_zero]
  | succ n ih => rw [dyadicRadius_succ, ih, pow_succ']; ring

private lemma integral_Icc_eq_const_smul {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    (hf : EqOn f (fun _ ↦ c) (Ioo (-a) a)) :
    (∫ s in (-a)..a, f s) = (2 * a) • c := by
  have hioo : (∫ s in Ioc (-a) a, f s) = ∫ s in Ioo (-a) a, f s :=
    integral_Ioc_eq_integral_Ioo
  rw [intervalIntegral.integral_of_le (by linarith), hioo,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (by linarith : (0 : ℝ) ≤ a - -a)]
  congr 1
  ring

private lemma integral_Icc_eq_const_smul_neg {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    (hf : EqOn f (fun _ ↦ -c) (Ioo (-a) a)) :
    (∫ s in (-a)..a, f s) = -(2 * a) • c := by
  rw [integral_Icc_eq_const_smul ha hf, smul_neg, neg_smul]

private lemma integral_Iab_eq_const_smul_neg {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    (hf : EqOn f (fun _ ↦ -c) (Ioo a b)) :
    (∫ s in a..b, f s) = -(b - a) • c := by
  have hioo : (∫ s in Ioc a b, f s) = ∫ s in Ioo a b, f s :=
    integral_Ioc_eq_integral_Ioo
  rw [intervalIntegral.integral_of_le hab, hioo,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab), smul_neg, neg_smul]

private lemma mkVec_col1_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mkVec (M 0 1) (M 1 1) = matMulVec M e₂ := by
  ext <;> simp

private lemma mkVec_neg_col0_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mkVec (-M 0 0) (-M 1 0) = -matMulVec M e₁ := by
  ext <;> simp

private lemma mkVec_neg_col1_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mkVec (-M 0 1) (-M 1 1) = -matMulVec M e₂ := by
  ext <;> simp

private lemma mkVec_col0_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mkVec (M 0 0) (M 1 0) = matMulVec M e₁ := by
  ext <;> simp

private lemma strainSquare_left_off_right_wedge {θ τ eps r₀ : ℝ}
    {nBar k : ℕ} {b y : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ (-r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀))
    (hbranch : y 0 ≤ 0 ∨ y 0 ≤ y 1 ∨ y 1 ≤ -y 0) :
    strainSquare 0 θ τ eps r₀ nBar k b (y + transVec 0 (dyadicRadius r₀ nBar) k) =
      rotMat (-θ) := by
  rw [strainSquare_eval]
  dsimp only
  rw [add_sub_cancel_right]
  simp only [grainAngle_zero, sideSign_zero, one_mul, neg_mul, hnc, ↓reduceIte]
  rcases hbranch with h0 | htop | hbot
  · have hneg : 0 ≤ -y 0 := by linarith
    simp only [hneg, ↓reduceIte]
  · by_cases hneg : 0 ≤ -y 0
    · simp only [hneg, ↓reduceIte]
    · simp only [hneg, htop, ↓reduceIte]
  · by_cases hneg : 0 ≤ -y 0
    · simp only [hneg, ↓reduceIte]
    · by_cases htop : y 0 ≤ y 1
      · simp only [hneg, htop, ↓reduceIte]
      · simp only [hneg, htop, hbot, ↓reduceIte]

private lemma strainSquare_right_off_left_wedge {θ τ eps r₀ : ℝ}
    {nBar k : ℕ} {b y : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ (-r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀))
    (hbranch : 0 ≤ y 0 ∨ -y 0 ≤ y 1 ∨ y 1 ≤ y 0) :
    strainSquare 1 θ τ eps r₀ nBar k b (y + transVec 1 (dyadicRadius r₀ nBar) k) =
      rotMat θ := by
  rw [strainSquare_eval]
  dsimp only
  rw [add_sub_cancel_right]
  simp only [grainAngle_one, sideSign_one, neg_mul, one_mul, neg_neg, hnc, ↓reduceIte]
  rcases hbranch with h0 | htop | hbot
  · simp only [h0, ↓reduceIte]
  · by_cases h0 : 0 ≤ y 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, htop, ↓reduceIte]
  · by_cases h0 : 0 ≤ y 0
    · simp only [h0, ↓reduceIte]
    · by_cases htop : -y 0 ≤ y 1
      · simp only [h0, htop, ↓reduceIte]
      · simp only [h0, htop, hbot, ↓reduceIte]

/-- Left-strip fundamental square circulation (Section 2.3 of `arXiv:2604.20287`): around the
boundary `\partial Q_{1,k}` of half-side `r_{\bar n_1} = r_1` surrounding `D_0 + t_{1,k}`, the
counterclockwise boundary circulation of `\beta` equals
`2 r_{\bar n_1} (\nabla I_{\Delta_1^{b,\bar n_1}} e_2 - R_{-\theta} e_2) = -\tau\varepsilon b_1`. -/
theorem squareLoopCirculation_left {L τ lam eps θ r₁ r₂ : ℝ}
    (_hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (_hle₂ : 2 * lam * eps ≤ r₂)
    {k : ℕ} (hk : k < stripCount L r₁)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
    let t := transVec 0 r₁ k
    (∫ s in (-r₁)..r₁, mkVec (β (t + mkVec r₁ s) 0 1) (β (t + mkVec r₁ s) 1 1)) +
      (∫ s in (-r₁)..r₁, mkVec (-β (t + mkVec (-s) r₁) 0 0) (-β (t + mkVec (-s) r₁) 1 0)) +
      (∫ s in (-r₁)..r₁, mkVec (-β (t + mkVec (-r₁) (-s)) 0 1) (-β (t + mkVec (-r₁) (-s)) 1 1)) +
      (∫ s in (-r₁)..r₁, mkVec (β (t + mkVec s (-r₁)) 0 0) (β (t + mkVec s (-r₁)) 1 0)) =
      -(τ * eps) • b₁ := by
  intro β t
  obtain ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  have hr₁_pos : 0 < r₁ := by linarith
  let nBar := dyadicDepthOf r₁ lam eps
  have hnBar1 : 1 ≤ nBar := one_le_dyadicDepthOf hle₁ hcore
  have hr₁_eq : dyadicRadius (adjCoreRadiusOf r₁ lam eps) nBar = r₁ :=
    dyadicRadius_adjCoreRadiusOf_depth r₁ lam eps
  have hr₁_rel : r₁ = 2 * dyadicRadius (adjCoreRadiusOf r₁ lam eps) (nBar - 1) := by
    have h : nBar = (nBar - 1) + 1 := (Nat.sub_add_cancel hnBar1).symm
    conv_lhs => rw [← hr₁_eq, h, dyadicRadius_succ]
  have hy1_range : ∀ {s : ℝ}, -r₁ < s → s < r₁ →
      -(2 * (k : ℝ) + 2) * r₁ < -(2 * (k : ℝ) + 1) * r₁ + s ∧
        -(2 * (k : ℝ) + 1) * r₁ + s < -(2 * (k : ℝ)) * r₁ := by
    intro s hs1 hs2
    have hlo : -(2 * (k : ℝ) + 2) * r₁ = -(2 * (k : ℝ) + 1) * r₁ - r₁ := by ring
    have hhi : -(2 * (k : ℝ)) * r₁ = -(2 * (k : ℝ) + 1) * r₁ + r₁ := by ring
    rw [hlo, hhi]
    constructor <;> linarith
  have hright :
      (∫ s in (-r₁)..r₁, mkVec (β (t + mkVec r₁ s) 0 1) (β (t + mkVec r₁ s) 1 1)) =
        (2 * r₁) • matMulVec (gradDeltaB 0 θ τ eps
          (dyadicRadius (adjCoreRadiusOf r₁ lam eps) (nBar - 1)) r₁ b₁ t k) e₂ := by
    refine integral_Icc_eq_const_smul (le_of_lt hr₁_pos) fun s hs ↦ ?_
    have hy1 : -(2 * (k : ℝ) + 2) * r₁ < (t + mkVec r₁ s) 1 ∧
        (t + mkVec r₁ s) 1 < -(2 * (k : ℝ)) * r₁ := by
      simpa [t, PiLp.add_apply, transVec_apply_one, mkVec_apply_one] using
        hy1_range hs.1 hs.2
    have hx0_lt : ¬ (t + mkVec r₁ s) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hx0_le : (t + mkVec r₁ s) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hact : activeSquareIndex L r₁ (t + mkVec r₁ s) = k :=
      activeSquareIndex_eq_of_strict_y1 hr₁_pos hk hy1.1 hy1.2
    have hsub : (t + mkVec r₁ s) - transVec 0 r₁ k = mkVec r₁ s := by
      dsimp [t]; abel
    have hβ : β (t + mkVec r₁ s) =
        gradDeltaB 0 θ τ eps
          (dyadicRadius (adjCoreRadiusOf r₁ lam eps) (nBar - 1)) r₁ b₁ t k := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le, ↓reduceIte, hact]
      rw [strainSquare_eval]
      dsimp only
      rw [dyadicRadius_adjCoreRadiusOf_depth, hsub]
      have hnc : ¬ (-adjCoreRadiusOf r₁ lam eps ≤ mkVec r₁ s 0 ∧
          mkVec r₁ s 0 ≤ adjCoreRadiusOf r₁ lam eps ∧
          -adjCoreRadiusOf r₁ lam eps ≤ mkVec r₁ s 1 ∧
          mkVec r₁ s 1 ≤ adjCoreRadiusOf r₁ lam eps) := by
        simp only [mkVec_apply_zero]; intro h; linarith [h.2.1]
      have hnot_neg : ¬ 0 ≤ -sideSign 0 * mkVec r₁ s 0 := by
        simp only [sideSign_zero, mkVec_apply_zero]; linarith
      have hnot_top : ¬ sideSign 0 * mkVec r₁ s 0 ≤ mkVec r₁ s 1 := by
        simp only [sideSign_zero, mkVec_apply_zero, mkVec_apply_one]; linarith [hs.2]
      have hnot_bot : ¬ mkVec r₁ s 1 ≤ -sideSign 0 * mkVec r₁ s 0 := by
        simp only [sideSign_zero, mkVec_apply_zero, mkVec_apply_one]; linarith [hs.1]
      have hidx : dyadicShellIndex (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps)
          (sideSign 0 * mkVec r₁ s 0) = dyadicDepthOf r₁ lam eps := by
        simp only [sideSign_zero, mkVec_apply_zero, one_mul, dyadicShellIndex_eval]
        have hq : r₁ / adjCoreRadiusOf r₁ lam eps = (2 : ℝ) ^ (dyadicDepthOf r₁ lam eps) := by
          have hr₁_d := dyadicRadius_adjCoreRadiusOf_depth r₁ lam eps
          calc
            r₁ / adjCoreRadiusOf r₁ lam eps =
                dyadicRadius (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps) /
                  adjCoreRadiusOf r₁ lam eps := by rw [hr₁_d]
            _ = (2 : ℝ) ^ (dyadicDepthOf r₁ lam eps) := by
                rw [dyadicRadius_eq_pow]; field_simp [ne_of_gt hr01_pos]
        rw [hq, Real.logb, Real.log_pow,
          mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
        have hfl : Nat.floor ((dyadicDepthOf r₁ lam eps : ℕ) : ℝ) = dyadicDepthOf r₁ lam eps :=
          Nat.floor_natCast _
        rw [hfl]
        have hn1' : 1 ≤ dyadicDepthOf r₁ lam eps := one_le_dyadicDepthOf hle₁ hcore
        omega
      have hnot_diag : ¬ 3 * sideSign 0 * mkVec r₁ s 0 -
          4 * dyadicRadius (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps - 1) ≤
            mkVec r₁ s 1 := by
        simp only [sideSign_zero, mkVec_apply_zero, mkVec_apply_one]
        linarith [hs.2, hr₁_rel]
      simp only [hnc, hnot_neg, hnot_top, hnot_bot, hidx, hnot_diag, ↓reduceIte]
      change gradDeltaB 0 θ τ eps (dyadicRadius (adjCoreRadiusOf r₁ lam eps) (nBar - 1))
        (dyadicRadius (adjCoreRadiusOf r₁ lam eps) nBar) b₁ t k = _
      rw [hr₁_eq]
    exact (mkVec_col1_eq _).trans (congr_arg (fun M ↦ matMulVec M e₂) hβ)
  have htop :
      (∫ s in (-r₁)..r₁, mkVec (-β (t + mkVec (-s) r₁) 0 0) (-β (t + mkVec (-s) r₁) 1 0)) =
        -(2 * r₁) • matMulVec (rotMat (-θ)) e₁ := by
    refine integral_Icc_eq_const_smul_neg (le_of_lt hr₁_pos) fun s hs ↦ ?_
    rcases hs with ⟨hs1, hs2⟩
    have hx0_lt : ¬ (t + mkVec (-s) r₁) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hx0_le : (t + mkVec (-s) r₁) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hβ : β (t + mkVec (-s) r₁) = rotMat (-θ) := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le, ↓reduceIte]
      generalize hk' : activeSquareIndex L r₁ (t + mkVec (-s) r₁) = k'
      have heq : t + mkVec (-s) r₁ =
          ((t + mkVec (-s) r₁) - transVec 0 r₁ k') +
            transVec 0 (dyadicRadius (adjCoreRadiusOf r₁ lam eps)
              (dyadicDepthOf r₁ lam eps)) k' := by
        rw [dyadicRadius_adjCoreRadiusOf_depth]; abel
      rw [heq]
      have hy0_eq : ((t + mkVec (-s) r₁) - transVec 0 r₁ k') 0 = -s := by
        simp [t]
      have hy1_eq : ((t + mkVec (-s) r₁) - transVec 0 r₁ k') 1 =
          (2 * ((k' : ℝ) - (k : ℝ)) + 1) * r₁ := by
        simp only [t, PiLp.sub_apply, PiLp.add_apply, transVec_apply_one, mkVec_apply_one]
        ring
      by_cases hkk : k ≤ k'
      · have hk_real : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hkk
        have hy1_ge : r₁ ≤ ((t + mkVec (-s) r₁) - transVec 0 r₁ k') 1 := by
          rw [hy1_eq]; nlinarith
        refine strainSquare_left_off_right_wedge ?_ (Or.inr (Or.inl ?_))
        · intro h; linarith [h.2.2.2]
        · rw [hy0_eq]; linarith
      · have hk_real : (k' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hkk
        have hy1_le : ((t + mkVec (-s) r₁) - transVec 0 r₁ k') 1 ≤ -r₁ := by
          rw [hy1_eq]; nlinarith
        refine strainSquare_left_off_right_wedge ?_ (Or.inr (Or.inr ?_))
        · intro h; linarith [h.2.2.1]
        · rw [hy0_eq]; linarith
    exact (mkVec_neg_col0_eq _).trans (congr_arg (fun M ↦ -matMulVec M e₁) hβ)
  have hleft :
      (∫ s in (-r₁)..r₁, mkVec (-β (t + mkVec (-r₁) (-s)) 0 1) (-β (t + mkVec (-r₁) (-s)) 1 1)) =
        -(2 * r₁) • matMulVec (rotMat (-θ)) e₂ := by
    refine integral_Icc_eq_const_smul_neg (le_of_lt hr₁_pos) fun s hs ↦ ?_
    rcases hs with ⟨hs1, hs2⟩
    have hx0_lt : ¬ (t + mkVec (-r₁) (-s)) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hx0_le : (t + mkVec (-r₁) (-s)) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hy1 : -(2 * (k : ℝ) + 2) * r₁ < (t + mkVec (-r₁) (-s)) 1 ∧
        (t + mkVec (-r₁) (-s)) 1 < -(2 * (k : ℝ)) * r₁ := by
      simpa [t, PiLp.add_apply, transVec_apply_one, mkVec_apply_one] using
        hy1_range (by linarith : -r₁ < -s) (by linarith : -s < r₁)
    have hact : activeSquareIndex L r₁ (t + mkVec (-r₁) (-s)) = k :=
      activeSquareIndex_eq_of_strict_y1 hr₁_pos hk hy1.1 hy1.2
    have hβ : β (t + mkVec (-r₁) (-s)) = rotMat (-θ) := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le, ↓reduceIte, hact]
      have heq : t + mkVec (-r₁) (-s) =
          mkVec (-r₁) (-s) + transVec 0 (dyadicRadius (adjCoreRadiusOf r₁ lam eps)
            (dyadicDepthOf r₁ lam eps)) k := by
        rw [dyadicRadius_adjCoreRadiusOf_depth]; dsimp [t]; abel
      rw [heq]
      refine strainSquare_left_off_right_wedge ?_ (Or.inl ?_)
      · simp only [mkVec_apply_zero]; intro h; linarith [h.1]
      · simp only [mkVec_apply_zero]; linarith
    exact (mkVec_neg_col1_eq _).trans (congr_arg (fun M ↦ -matMulVec M e₂) hβ)
  have hbot :
      (∫ s in (-r₁)..r₁, mkVec (β (t + mkVec s (-r₁)) 0 0) (β (t + mkVec s (-r₁)) 1 0)) =
        (2 * r₁) • matMulVec (rotMat (-θ)) e₁ := by
    refine integral_Icc_eq_const_smul (le_of_lt hr₁_pos) fun s hs ↦ ?_
    rcases hs with ⟨hs1, hs2⟩
    have hx0_lt : ¬ (t + mkVec s (-r₁)) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hx0_le : (t + mkVec s (-r₁)) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_zero, mkVec_apply_zero]
      linarith
    have hβ : β (t + mkVec s (-r₁)) = rotMat (-θ) := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le, ↓reduceIte]
      generalize hk' : activeSquareIndex L r₁ (t + mkVec s (-r₁)) = k'
      have heq : t + mkVec s (-r₁) =
          ((t + mkVec s (-r₁)) - transVec 0 r₁ k') +
            transVec 0 (dyadicRadius (adjCoreRadiusOf r₁ lam eps)
              (dyadicDepthOf r₁ lam eps)) k' := by
        rw [dyadicRadius_adjCoreRadiusOf_depth]; abel
      rw [heq]
      have hy0_eq : ((t + mkVec s (-r₁)) - transVec 0 r₁ k') 0 = s := by
        simp [t]
      have hy1_eq : ((t + mkVec s (-r₁)) - transVec 0 r₁ k') 1 =
          (2 * ((k' : ℝ) - (k : ℝ)) - 1) * r₁ := by
        simp only [t, PiLp.sub_apply, PiLp.add_apply, transVec_apply_one, mkVec_apply_one]
        ring
      by_cases hkk : k < k'
      · have hk_real : (k : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast hkk
        have hy1_ge : r₁ ≤ ((t + mkVec s (-r₁)) - transVec 0 r₁ k') 1 := by
          rw [hy1_eq]; nlinarith
        refine strainSquare_left_off_right_wedge ?_ (Or.inr (Or.inl ?_))
        · intro h; linarith [h.2.2.2]
        · rw [hy0_eq]; linarith
      · have hk_real : (k' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.not_lt.mp hkk)
        have hy1_le : ((t + mkVec s (-r₁)) - transVec 0 r₁ k') 1 ≤ -r₁ := by
          rw [hy1_eq]; nlinarith
        refine strainSquare_left_off_right_wedge ?_ (Or.inr (Or.inr ?_))
        · intro h; linarith [h.2.2.1]
        · rw [hy0_eq]; linarith
    exact (mkVec_col0_eq _).trans (congr_arg (fun M ↦ matMulVec M e₁) hβ)
  rw [hright, htop, hleft, hbot,
    gradDeltaB_eq 0 θ τ eps
      (ne_of_gt (dyadicRadius_pos hr01_pos (nBar - 1))) hr₁_rel b₁ t k]
  ext
  · simp; field_simp [ne_of_gt hr₁_pos]; ring
  · simp; field_simp [ne_of_gt hr₁_pos]; ring

/-- Right-strip concentric dyadic square circulation (Section 2.3 of `arXiv:2604.20287`): around
the concentric square of half-side `\delta = (3/4) r_n \in (r_{n-1}, r_n)` (`1 \le n \le \bar n_2`)
surrounding `D_0 + t_{2,k}`, the counterclockwise boundary circulation of `\beta` equals
`-\tau\varepsilon b_2`. -/
theorem squareLoopCirculation_right {L τ lam eps θ r₁ r₂ : ℝ}
    (_hL : 0 < L) (hcore : 0 < lam * eps) (hr₁ : 0 ≤ r₁)
    (hle₂ : 2 * lam * eps ≤ r₂)
    {k n : ℕ} (hk : k < stripCount L r₂)
    (hn1 : 1 ≤ n) (hn : n ≤ dyadicDepthOf r₂ lam eps)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
    let t := transVec 1 r₂ k
    let rn := dyadicRadius (adjCoreRadiusOf r₂ lam eps) n
    let δ := (3 / 4 : ℝ) * rn
    (∫ s in (-δ)..δ, mkVec (β (t + mkVec δ s) 0 1) (β (t + mkVec δ s) 1 1)) +
      (∫ s in (-δ)..δ, mkVec (-β (t + mkVec (-s) δ) 0 0) (-β (t + mkVec (-s) δ) 1 0)) +
      (∫ s in (-δ)..δ, mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1)) +
      (∫ s in (-δ)..δ, mkVec (β (t + mkVec s (-δ)) 0 0) (β (t + mkVec s (-δ)) 1 0)) =
      -(τ * eps) • b₂ := by
  intro β t rn δ
  obtain ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  have hr₂_pos : 0 < r₂ := by linarith
  have hrn_pos : 0 < rn := dyadicRadius_pos hr02_pos n
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let rprev := dyadicRadius (adjCoreRadiusOf r₂ lam eps) (n - 1)
  have hrprev_pos : 0 < rprev := dyadicRadius_pos hr02_pos (n - 1)
  have hrn_rel : rn = 2 * rprev := by
    have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    dsimp [rn, rprev]; conv_lhs => rw [h, dyadicRadius_succ]
  have hδ_rprev : δ = (3 / 2 : ℝ) * rprev := by
    dsimp [δ]; rw [hrn_rel]; ring
  have hr0_le_rprev : adjCoreRadiusOf r₂ lam eps ≤ rprev := by
    simpa [rprev, dyadicRadius_zero] using
      dyadicRadius_mono (le_of_lt hr02_pos) (Nat.zero_le (n - 1))
  have hr0_lt_δ : adjCoreRadiusOf r₂ lam eps < δ := by linarith
  have hrn_le_r₂ : rn ≤ r₂ := by
    calc
      rn ≤ dyadicRadius (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps) :=
        dyadicRadius_mono (le_of_lt hr02_pos) hn
      _ = r₂ := dyadicRadius_adjCoreRadiusOf_depth r₂ lam eps
  have hδ_lt_r₂ : δ < r₂ := by dsimp [δ]; linarith
  have hy1_range : ∀ {s : ℝ}, -δ < s → s < δ →
      -(2 * (k : ℝ) + 2) * r₂ < -(2 * (k : ℝ) + 1) * r₂ + s ∧
        -(2 * (k : ℝ) + 1) * r₂ + s < -(2 * (k : ℝ)) * r₂ := by
    intro s hs1 hs2
    have hlo : -(2 * (k : ℝ) + 2) * r₂ = -(2 * (k : ℝ) + 1) * r₂ - r₂ := by ring
    have hhi : -(2 * (k : ℝ)) * r₂ = -(2 * (k : ℝ) + 1) * r₂ + r₂ := by ring
    rw [hlo, hhi]
    constructor <;> linarith
  have hright :
      (∫ s in (-δ)..δ, mkVec (β (t + mkVec δ s) 0 1) (β (t + mkVec δ s) 1 1)) =
        (2 * δ) • matMulVec (rotMat θ) e₂ := by
    refine integral_Icc_eq_const_smul (le_of_lt hδ_pos) fun s hs ↦ ?_
    rcases hs with ⟨hs1, hs2⟩
    have hx0_lt : ¬ (t + mkVec δ s) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le0 : ¬ (t + mkVec δ s) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le2 : (t + mkVec δ s) 0 ≤ 2 * r₂ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hy1 : -(2 * (k : ℝ) + 2) * r₂ < (t + mkVec δ s) 1 ∧
        (t + mkVec δ s) 1 < -(2 * (k : ℝ)) * r₂ := by
      simpa [t, PiLp.add_apply, transVec_apply_one, mkVec_apply_one] using
        hy1_range hs1 hs2
    have hact : activeSquareIndex L r₂ (t + mkVec δ s) = k :=
      activeSquareIndex_eq_of_strict_y1 hr₂_pos hk hy1.1 hy1.2
    have hβ : β (t + mkVec δ s) = rotMat θ := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le0, hx0_le2, ↓reduceIte, hact]
      have heq : t + mkVec δ s =
          mkVec δ s + transVec 1 (dyadicRadius (adjCoreRadiusOf r₂ lam eps)
            (dyadicDepthOf r₂ lam eps)) k := by
        rw [dyadicRadius_adjCoreRadiusOf_depth]; dsimp [t]; abel
      rw [heq]
      refine strainSquare_right_off_left_wedge ?_ (Or.inl ?_)
      · simp only [mkVec_apply_zero]; intro h; linarith [h.2.1]
      · simp only [mkVec_apply_zero]; linarith
    exact (mkVec_col1_eq _).trans (congr_arg (fun M ↦ matMulVec M e₂) hβ)
  have htop :
      (∫ s in (-δ)..δ, mkVec (-β (t + mkVec (-s) δ) 0 0) (-β (t + mkVec (-s) δ) 1 0)) =
        -(2 * δ) • matMulVec (rotMat θ) e₁ := by
    refine integral_Icc_eq_const_smul_neg (le_of_lt hδ_pos) fun s hs ↦ ?_
    rcases hs with ⟨hs1, hs2⟩
    have hx0_lt : ¬ (t + mkVec (-s) δ) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le0 : ¬ (t + mkVec (-s) δ) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le2 : (t + mkVec (-s) δ) 0 ≤ 2 * r₂ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hy1 : -(2 * (k : ℝ) + 2) * r₂ < (t + mkVec (-s) δ) 1 ∧
        (t + mkVec (-s) δ) 1 < -(2 * (k : ℝ)) * r₂ := by
      have hlo : -(2 * (k : ℝ) + 2) * r₂ = -(2 * (k : ℝ) + 1) * r₂ - r₂ := by ring
      have hhi : -(2 * (k : ℝ)) * r₂ = -(2 * (k : ℝ) + 1) * r₂ + r₂ := by ring
      simp only [t, PiLp.add_apply, transVec_apply_one, mkVec_apply_one]
      rw [hlo, hhi]
      constructor <;> linarith
    have hact : activeSquareIndex L r₂ (t + mkVec (-s) δ) = k :=
      activeSquareIndex_eq_of_strict_y1 hr₂_pos hk hy1.1 hy1.2
    have hβ : β (t + mkVec (-s) δ) = rotMat θ := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le0, hx0_le2, ↓reduceIte, hact]
      have heq : t + mkVec (-s) δ =
          mkVec (-s) δ + transVec 1 (dyadicRadius (adjCoreRadiusOf r₂ lam eps)
            (dyadicDepthOf r₂ lam eps)) k := by
        rw [dyadicRadius_adjCoreRadiusOf_depth]; dsimp [t]; abel
      rw [heq]
      refine strainSquare_right_off_left_wedge ?_ (Or.inr (Or.inl ?_))
      · simp only [mkVec_apply_one]; intro h; linarith [h.2.2.2]
      · simp only [mkVec_apply_zero, mkVec_apply_one]; linarith
    exact (mkVec_neg_col0_eq _).trans (congr_arg (fun M ↦ -matMulVec M e₁) hβ)
  have hleft_shell : ∀ {s : ℝ}, -δ < s → s < δ →
      β (t + mkVec (-δ) (-s)) =
        if 3 * sideSign 1 * mkVec (-δ) (-s) 0 -
            4 * dyadicRadius (adjCoreRadiusOf r₂ lam eps) (n - 1) ≤ mkVec (-δ) (-s) 1 then
          gradDeltaA 1 θ τ eps rprev rn b₂ t k
        else
          gradDeltaB 1 θ τ eps rprev rn b₂ t k := by
    intro s hs1 hs2
    have hx0_lt : ¬ (t + mkVec (-δ) (-s)) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le0 : ¬ (t + mkVec (-δ) (-s)) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le2 : (t + mkVec (-δ) (-s)) 0 ≤ 2 * r₂ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hy1 : -(2 * (k : ℝ) + 2) * r₂ < (t + mkVec (-δ) (-s)) 1 ∧
        (t + mkVec (-δ) (-s)) 1 < -(2 * (k : ℝ)) * r₂ := by
      simpa [t, PiLp.add_apply, transVec_apply_one, mkVec_apply_one] using
        hy1_range (by linarith : -δ < -s) (by linarith : -s < δ)
    have hact : activeSquareIndex L r₂ (t + mkVec (-δ) (-s)) = k :=
      activeSquareIndex_eq_of_strict_y1 hr₂_pos hk hy1.1 hy1.2
    have hsub : (t + mkVec (-δ) (-s)) - transVec 1 r₂ k = mkVec (-δ) (-s) := by
      dsimp [t]; abel
    have hnc : ¬ (-adjCoreRadiusOf r₂ lam eps ≤ mkVec (-δ) (-s) 0 ∧
        mkVec (-δ) (-s) 0 ≤ adjCoreRadiusOf r₂ lam eps ∧
        -adjCoreRadiusOf r₂ lam eps ≤ mkVec (-δ) (-s) 1 ∧
        mkVec (-δ) (-s) 1 ≤ adjCoreRadiusOf r₂ lam eps) := by
      simp only [mkVec_apply_zero]; intro h; linarith [h.1]
    have hnot_neg : ¬ 0 ≤ -sideSign 1 * mkVec (-δ) (-s) 0 := by
      simp only [sideSign_one, mkVec_apply_zero]; linarith
    have hnot_top : ¬ sideSign 1 * mkVec (-δ) (-s) 0 ≤ mkVec (-δ) (-s) 1 := by
      simp only [sideSign_one, mkVec_apply_zero, mkVec_apply_one]; linarith
    have hnot_bot : ¬ mkVec (-δ) (-s) 1 ≤ -sideSign 1 * mkVec (-δ) (-s) 0 := by
      simp only [sideSign_one, mkVec_apply_zero, mkVec_apply_one]; linarith
    have hidx : dyadicShellIndex (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps)
        (sideSign 1 * mkVec (-δ) (-s) 0) = n := by
      simp only [sideSign_one, mkVec_apply_zero, neg_mul, one_mul, neg_neg,
        dyadicShellIndex_eval]
      have hq : δ / adjCoreRadiusOf r₂ lam eps = (3 / 2 : ℝ) * (2 : ℝ) ^ (n - 1) := by
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
        dsimp [δ, rn]
        conv_lhs => rw [hn_eq, dyadicRadius_succ, dyadicRadius_eq_pow]
        field_simp [ne_of_gt hr02_pos]; ring
      have hlow_log : ((n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (δ / adjCoreRadiusOf r₂ lam eps) := by
        rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), hq, Real.rpow_natCast]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
        linarith
      have hhigh_log : Real.logb 2 (δ / adjCoreRadiusOf r₂ lam eps) < (n : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow one_lt_two (by positivity), hq, Real.rpow_natCast]
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
        calc
          (3 / 2 : ℝ) * (2 : ℝ) ^ (n - 1) < (2 : ℝ) * (2 : ℝ) ^ (n - 1) := by linarith
          _ = (2 : ℝ) ^ ((n - 1) + 1) := by ring
          _ = (2 : ℝ) ^ n := by rw [← hn_eq]
      have hfl : Nat.floor (Real.logb 2 (δ / adjCoreRadiusOf r₂ lam eps)) = n - 1 := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlow_log)]
        refine ⟨hlow_log, ?_⟩
        have hcast : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hn1
        push_cast at hcast
        linarith
      rw [hfl]; omega
    dsimp only [β]
    rw [dislocationStrainGen_eval]
    simp only [hx0_lt, hx0_le0, hx0_le2, ↓reduceIte, hact]
    rw [strainSquare_eval]
    dsimp only
    rw [dyadicRadius_adjCoreRadiusOf_depth, hsub]
    simp only [hnc, hnot_neg, hnot_top, hnot_bot, hidx, ↓reduceIte]
    rfl
  have hleft_A_pt : ∀ {s : ℝ}, -δ < s → s ≤ -rprev / 2 →
      mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1) =
        -(matMulVec (rotMat θ) e₂ + (τ * eps / rn) • b₂) := by
    intro s hs1 hs2
    have hdiag : 3 * sideSign 1 * (mkVec (-δ) (-s)).ofLp 0 -
        4 * dyadicRadius (adjCoreRadiusOf r₂ lam eps) (n - 1) ≤ (mkVec (-δ) (-s)).ofLp 1 := by
      simp only [sideSign_one, mkVec_apply_zero, mkVec_apply_one]
      change 3 * -1 * -δ - 4 * rprev ≤ -s
      linarith
    have hβ : β (t + mkVec (-δ) (-s)) = gradDeltaA 1 θ τ eps rprev rn b₂ t k := by
      rw [hleft_shell hs1 (by linarith)]
      simp only [hdiag, ↓reduceIte]
    refine (mkVec_neg_col1_eq _).trans ((congr_arg (fun M ↦ -matMulVec M e₂) hβ).trans ?_)
    rw [gradDeltaA_eq 1 θ τ eps (ne_of_gt hrprev_pos) hrn_rel b₂ t k]
    ext <;> simp
  have hleft_B_pt : ∀ {s : ℝ}, -rprev / 2 < s → s < δ →
      mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1) =
        -(matMulVec (rotMat θ) e₂ + (τ * eps / (2 * rn)) • b₂) := by
    intro s hs1 hs2
    have hdiag : ¬ 3 * sideSign 1 * (mkVec (-δ) (-s)).ofLp 0 -
        4 * dyadicRadius (adjCoreRadiusOf r₂ lam eps) (n - 1) ≤ (mkVec (-δ) (-s)).ofLp 1 := by
      simp only [sideSign_one, mkVec_apply_zero, mkVec_apply_one]
      change ¬ 3 * -1 * -δ - 4 * rprev ≤ -s
      linarith
    have hβ : β (t + mkVec (-δ) (-s)) = gradDeltaB 1 θ τ eps rprev rn b₂ t k := by
      rw [hleft_shell (by linarith) hs2]
      simp only [hdiag, ↓reduceIte]
    refine (mkVec_neg_col1_eq _).trans ((congr_arg (fun M ↦ -matMulVec M e₂) hβ).trans ?_)
    rw [gradDeltaB_eq 1 θ τ eps (ne_of_gt hrprev_pos) hrn_rel b₂ t k]
    ext <;> simp
  have hleft_A :
      (∫ s in (-δ)..(-rprev / 2),
        mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1)) =
        -(-rprev / 2 - -δ) • (matMulVec (rotMat θ) e₂ + (τ * eps / rn) • b₂) :=
    integral_Iab_eq_const_smul_neg (by linarith) fun _ hs ↦ hleft_A_pt hs.1 (le_of_lt hs.2)
  have hleft_B :
      (∫ s in (-rprev / 2)..δ,
        mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1)) =
        -(δ - -rprev / 2) • (matMulVec (rotMat θ) e₂ + (τ * eps / (2 * rn)) • b₂) :=
    integral_Iab_eq_const_smul_neg (by linarith) fun _ hs ↦ hleft_B_pt hs.1 hs.2
  have hleft :
      (∫ s in (-δ)..δ, mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1)) =
        -(-rprev / 2 - -δ) • (matMulVec (rotMat θ) e₂ + (τ * eps / rn) • b₂) +
          -(δ - -rprev / 2) • (matMulVec (rotMat θ) e₂ + (τ * eps / (2 * rn)) • b₂) := by
    have hae_B : ∀ᵐ s ∂volume.restrict (uIoc (-rprev / 2) δ),
        -(matMulVec (rotMat θ) e₂ + (τ * eps / (2 * rn)) • b₂) =
          mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1) := by
      have hne : ∀ᵐ s ∂volume.restrict (uIoc (-rprev / 2) δ), s ≠ δ :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with s hs hne_s
      rw [uIoc_of_le (by linarith)] at hs
      exact (hleft_B_pt hs.1 (lt_of_le_of_ne hs.2 hne_s)).symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s ↦ mkVec (-β (t + mkVec (-δ) (-s)) 0 1) (-β (t + mkVec (-δ) (-s)) 1 1))
      (a := -δ) (b := -rprev / 2) (c := δ)
      ((intervalIntegrable_const (c := -(matMulVec (rotMat θ) e₂ + (τ * eps / rn) • b₂))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          (Filter.Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le (by linarith)] at hs
            exact (hleft_A_pt hs.1 hs.2).symm)))
      ((intervalIntegrable_const
          (c := -(matMulVec (rotMat θ) e₂ + (τ * eps / (2 * rn)) • b₂))).congr_ae hae_B)
    exact hsplit.symm.trans (congr_arg₂ (· + ·) hleft_A hleft_B)
  have hbot :
      (∫ s in (-δ)..δ, mkVec (β (t + mkVec s (-δ)) 0 0) (β (t + mkVec s (-δ)) 1 0)) =
        (2 * δ) • matMulVec (rotMat θ) e₁ := by
    refine integral_Icc_eq_const_smul (le_of_lt hδ_pos) fun s hs ↦ ?_
    rcases hs with ⟨hs1, hs2⟩
    have hx0_lt : ¬ (t + mkVec s (-δ)) 0 < -2 * r₁ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le0 : ¬ (t + mkVec s (-δ)) 0 ≤ 0 := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hx0_le2 : (t + mkVec s (-δ)) 0 ≤ 2 * r₂ := by
      simp only [t, PiLp.add_apply, transVec_apply_zero, sideSign_one, mkVec_apply_zero]
      linarith
    have hy1 : -(2 * (k : ℝ) + 2) * r₂ < (t + mkVec s (-δ)) 1 ∧
        (t + mkVec s (-δ)) 1 < -(2 * (k : ℝ)) * r₂ := by
      have hlo : -(2 * (k : ℝ) + 2) * r₂ = -(2 * (k : ℝ) + 1) * r₂ - r₂ := by ring
      have hhi : -(2 * (k : ℝ)) * r₂ = -(2 * (k : ℝ) + 1) * r₂ + r₂ := by ring
      simp only [t, PiLp.add_apply, transVec_apply_one, mkVec_apply_one]
      rw [hlo, hhi]
      constructor <;> linarith
    have hact : activeSquareIndex L r₂ (t + mkVec s (-δ)) = k :=
      activeSquareIndex_eq_of_strict_y1 hr₂_pos hk hy1.1 hy1.2
    have hβ : β (t + mkVec s (-δ)) = rotMat θ := by
      dsimp only [β]
      rw [dislocationStrainGen_eval]
      simp only [hx0_lt, hx0_le0, hx0_le2, ↓reduceIte, hact]
      have heq : t + mkVec s (-δ) =
          mkVec s (-δ) + transVec 1 (dyadicRadius (adjCoreRadiusOf r₂ lam eps)
            (dyadicDepthOf r₂ lam eps)) k := by
        rw [dyadicRadius_adjCoreRadiusOf_depth]; dsimp [t]; abel
      rw [heq]
      refine strainSquare_right_off_left_wedge ?_ (Or.inr (Or.inr ?_))
      · simp only [mkVec_apply_one]; intro h; linarith [h.2.2.1]
      · simp only [mkVec_apply_zero, mkVec_apply_one]; linarith
    exact (mkVec_col0_eq _).trans (congr_arg (fun M ↦ matMulVec M e₁) hβ)
  rw [hright, htop, hleft, hbot]
  ext
  · simp [hδ_rprev, hrn_rel]; field_simp [ne_of_gt hrprev_pos]; ring
  · simp [hδ_rprev, hrn_rel]; field_simp [ne_of_gt hrprev_pos]; ring

end Papers.arxiv_2604_20287
