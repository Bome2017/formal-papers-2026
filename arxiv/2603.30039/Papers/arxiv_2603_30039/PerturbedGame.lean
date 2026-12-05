module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Giulio Malavolta, "The
   Grothendieck Constant is Strictly Larger than Davie-Reeds' Bound", arXiv:2603.30039v2,
   https://arxiv.org/abs/2603.30039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HermiteProjectionGames.SdpAsymptotic
public import Papers.arxiv_2603_30039.DrRobust

/-!
# Perturbed Davie–Reeds Game and Main Lower Bound on `K_G`

This file formalizes Section 2's preliminary lemmas and Section 4's main theorems from
`arXiv:2603.30039v2`:

* `Papers.arxiv_2603_30039.grothendieck_operator_ineq` and
  `Papers.arxiv_2603_30039.grothendieck_operator_sharp` (Theorem 2.1):
  `sdp(A) ≤ K_G val(A)` for every bounded `A : L^∞(μ) → L^1(μ)`, and `K_G` is optimal.
* `Papers.arxiv_2603_30039.sdp_value_hermite_game` (Proposition 2.2):
  `lim_{n → ∞} sdp(A) = sup_{k ∈ ℕ} |c_k|` for a Hermite projection game `A = ∑ c_k Π_k`.
* `Papers.arxiv_2603_30039.hermite_game_rotation_invariant` (Lemma 2.3):
  `val_A(f, g) = val_A(f ∘ T, g ∘ T)` for every `T ∈ O(n)`.
* `Papers.arxiv_2603_30039.hermite_game_value_stability` (Lemma 2.4):
  `|val_A(f, g) - val_A(f̃, g)| ≤ ‖A‖ · ‖f - f̃‖_2`.
* `Papers.arxiv_2603_30039.operatorVal_perturbedDrOp_le` (Theorem 4.1):
  `val(A_ε) ≤ val(A_{DR}) - ε (0.046 - 12 (2 ε)^{1/4})`.
* `Papers.arxiv_2603_30039.grothendieckConstant_ge_davieReedsBound_add` (Theorem 1.1):
  `K_G ≥ K_{DR} + 10^{-12}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2603_30039

section Preliminaries

/-- **Theorem 2.1 (upper bound)**:
For every measure space `(Ω, μ)` and bounded linear operator `A : L^∞(μ) → L^1(μ)`,
`sdp(A) ≤ K_G val(A)`. -/
theorem grothendieck_operator_ineq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ) :
    operatorSdp A ≤ Real.grothendieckConstant * operatorVal A :=
  operatorSdp_le_grothendieckConstant_mul_operatorVal A

/-- **Theorem 2.1 (sharpness)**:
If `sdp(A) ≤ K val(A)` holds for all bounded operators `A : L^∞(μ) → L^1(μ)` on finite
counting spaces, then `K_G ≤ K`. -/
theorem grothendieck_operator_sharp {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (n : ℕ) (A : Lp ℝ ⊤ (Measure.count : Measure (Fin n)) →L[ℝ]
      Lp ℝ 1 (Measure.count : Measure (Fin n))),
      operatorSdp A ≤ K * operatorVal A) :
    Real.grothendieckConstant ≤ K :=
  Real.grothendieckConstant_le_of_forall_operatorSdp_le hK h

/-- **Proposition 2.2**:
For any Hermite projection game `A = ∑_{k=0}^∞ c_k Π_k` with `sup_k |c_k| < ∞`,
`lim_{n → ∞} sdp(A) = sup_{k ∈ ℕ} |c_k|`. -/
theorem sdp_value_hermite_game (c : ℕ → ℝ) (hcb : BddAbove (Set.range fun k ↦ |c k|)) :
    Tendsto (fun n : ℕ ↦ operatorSdp (hermiteGameOp n c hcb))
      atTop (𝓝 (sSup (Set.range fun k : ℕ ↦ |c k|))) :=
  tendsto_operatorSdp_hermiteGame c hcb

/-- **Lemma 2.3**:
For any Hermite projection game `A`, orthogonal matrix `T ∈ O(n)`, and bounded measurable
`f, g : ℝ^n → ℝ`, `val_A(f ∘ T, g ∘ T) = val_A(f, g)`. -/
theorem hermite_game_rotation_invariant (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (T : Matrix.orthogonalGroup (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hgC : ∀ x, |g x| ≤ Cg) :
    hermiteGameVal n c hcb
        (boundedMeasurableToLpTwo n (f ∘ orthogonalToLinearIsometryEquiv T)
          (hf.comp (orthogonalToLinearIsometryEquiv T).continuous.measurable)
          (fun x ↦ hfC (orthogonalToLinearIsometryEquiv T x)))
        (boundedMeasurableToLpTwo n (g ∘ orthogonalToLinearIsometryEquiv T)
          (hg.comp (orthogonalToLinearIsometryEquiv T).continuous.measurable)
          (fun x ↦ hgC (orthogonalToLinearIsometryEquiv T x))) =
      hermiteGameVal n c hcb (boundedMeasurableToLpTwo n f hf hfC)
        (boundedMeasurableToLpTwo n g hg hgC) :=
  hermiteGameVal_comp_orthogonal_fn n c hcb T hf hfC hg hgC

/-- **Lemma 2.4**:
For any Hermite projection game `A` and `f, f̃, g ∈ L^2(γ^{(n)})` with `‖g‖_2 ≤ 1`,
`|val_A(f, g) - val_A(f̃, g)| ≤ ‖A‖ · ‖f - f̃‖_2`. -/
theorem hermite_game_value_stability (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    {f ftilde g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))} (hg : ‖g‖ ≤ 1) :
    |hermiteGameVal n c hcb f g - hermiteGameVal n c hcb ftilde g| ≤
      ‖hermiteGame n c hcb‖ * ‖f - ftilde‖ :=
  abs_hermiteGameVal_sub_le n c hcb hg

end Preliminaries

section MainTheorems

private theorem operatorBilin_perturbedDrOp_le_of_isSignFunction (n : ℕ) [NeZero n]
    {ε : ℝ} (hε0 : 0 ≤ ε)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSignFunction n f) (hg : IsSignFunction n g) :
    operatorBilin (perturbedDrOp n ε) f g hf.1 hf.abs_le_one ≤
      operatorVal (davieReedsOp n) - ε * (0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4)) := by
  let fLp := boundedMeasurableToLpTwo n f hf.1 hf.abs_le_one
  let gLp := boundedMeasurableToLpTwo n g hg.1 hg.abs_le_one
  have hf1 : ‖fLp‖ ≤ 1 := norm_boundedMeasurableToLpTwo_le_one n hf.1 hf.abs_le_one
  have hg1 : ‖gLp‖ ≤ 1 := norm_boundedMeasurableToLpTwo_le_one n hg.1 hg.abs_le_one
  have hsplit_val : operatorBilin (perturbedDrOp n ε) f g hf.1 hf.abs_le_one =
      operatorBilin (davieReedsOp n) f g hf.1 hf.abs_le_one -
        ε * ⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ := by
    rw [perturbedDrOp_def,
      operatorBilin_hermiteGameOp_eq_hermiteGameVal n (perturbedDrCoeffs ε)
        (bddAbove_abs_perturbedDrCoeffs ε) hf.1 hf.abs_le_one hg.1 hg.abs_le_one,
      davieReedsOp_def,
      operatorBilin_hermiteGameOp_eq_hermiteGameVal n drCoeffs bddAbove_abs_drCoeffs
        hf.1 hf.abs_le_one hg.1 hg.abs_le_one]
    exact hermiteGameVal_perturbedDrCoeffs n ε fLp gLp
  rw [hsplit_val]
  by_cases hcase :
      operatorVal (davieReedsOp n) - 2 * ε ≤
        operatorBilin (davieReedsOp n) f g hf.1 hf.abs_le_one
  · obtain ⟨fDR, gDR, hfDR, hgDR, hstrip, hdist_f, hdist_g⟩ :=
      dr_robust n hf hg (by linarith) hcase
    let fDRLp := boundedMeasurableToLpTwo n fDR hfDR.1 hfDR.abs_le_one
    let gDRLp := boundedMeasurableToLpTwo n gDR hgDR.1 hgDR.abs_le_one
    have hfDR1 : ‖fDRLp‖ ≤ 1 := norm_boundedMeasurableToLpTwo_le_one n hfDR.1 hfDR.abs_le_one
    have hdiff1 : |⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ -
        ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gLp⟫_ℝ| ≤ ‖fLp - fDRLp‖ := by
      have hg3 : ‖hermiteProj n 3 gLp‖ ≤ 1 := (norm_hermiteProj_le n 3 gLp).trans hg1
      exact abs_inner_hermiteProj_sub_le n 3 hg3
    have hdiff2 : |⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gLp⟫_ℝ -
        ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gDRLp⟫_ℝ| ≤ ‖gLp - gDRLp‖ := by
      have hfDR3 : ‖hermiteProj n 3 fDRLp‖ ≤ 1 := (norm_hermiteProj_le n 3 fDRLp).trans hfDR1
      have hlin : ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gLp⟫_ℝ -
          ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gDRLp⟫_ℝ =
          ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 (gLp - gDRLp)⟫_ℝ := by
        rw [← inner_sub_right, map_sub]
      rw [hlin]
      have hcs := abs_real_inner_le_norm (hermiteProj n 3 fDRLp) (hermiteProj n 3 (gLp - gDRLp))
      have h3 := norm_hermiteProj_le n 3 (gLp - gDRLp)
      nlinarith [norm_nonneg (hermiteProj n 3 (gLp - gDRLp))]
    have hdiff_tot : |⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ -
        ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gDRLp⟫_ℝ| ≤ 12 * (2 * ε) ^ ((1 : ℝ) / 4) := by
      have htri := abs_sub_le
        (⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ)
        (⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gLp⟫_ℝ)
        (⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gDRLp⟫_ℝ)
      linarith [hdiff1, hdiff2, hdist_f, hdist_g]
    have hhe3_dr : (0.046 : ℝ) ≤ ⟪hermiteProj n 3 fDRLp, hermiteProj n 3 gDRLp⟫_ℝ :=
      he3_inner_ge_of_isDrStripPair n hfDR.1 hfDR.abs_le_one hgDR.1 hgDR.abs_le_one hstrip
    have hhe3_fg : 0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4) ≤
        ⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ := by
      have h1 := (abs_le.1 hdiff_tot).1
      linarith
    have hdr_bdd : BddAbove { r : ℝ | ∃ (f' g' : EuclideanSpace ℝ (Fin n) → ℝ)
        (hf' : Measurable f') (_hg' : Measurable g')
        (hf'1 : ∀ x, f' x = 1 ∨ f' x = -1) (_hg'1 : ∀ x, g' x = 1 ∨ g' x = -1),
        operatorBilin (davieReedsOp n) f' g' hf' (abs_le_one_of_pm_one hf'1) = r } := by
      refine ⟨‖davieReedsOp n‖, ?_⟩
      rintro r ⟨f', g', hf', hg', hf'1, hg'1, rfl⟩
      have h1 := abs_operatorBilin_le (davieReedsOp n) f' g' hf' zero_le_one
        (abs_le_one_of_pm_one hf'1) hg' zero_le_one (abs_le_one_of_pm_one hg'1)
      simpa using (le_abs_self _).trans h1
    have hdr_le : operatorBilin (davieReedsOp n) f g hf.1 hf.abs_le_one ≤
        operatorVal (davieReedsOp n) :=
      le_csSup hdr_bdd ⟨f, g, hf.1, hg.1, hf.2, hg.2, rfl⟩
    have hmul : ε * (0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4)) ≤
        ε * ⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ :=
      mul_le_mul_of_nonneg_left hhe3_fg hε0
    linarith
  · have hlt : operatorBilin (davieReedsOp n) f g hf.1 hf.abs_le_one <
        operatorVal (davieReedsOp n) - 2 * ε := lt_of_not_ge hcase
    have hcs : |⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ| ≤ 1 := by
      have h1 : ‖hermiteProj n 3 fLp‖ ≤ 1 := (norm_hermiteProj_le n 3 fLp).trans hf1
      have h2 : ‖hermiteProj n 3 gLp‖ ≤ 1 := (norm_hermiteProj_le n 3 gLp).trans hg1
      have h3 := abs_real_inner_le_norm (hermiteProj n 3 fLp) (hermiteProj n 3 gLp)
      have h01 := norm_nonneg (hermiteProj n 3 fLp)
      have h02 := norm_nonneg (hermiteProj n 3 gLp)
      nlinarith
    have hge_neg1 : -1 ≤ ⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ := (abs_le.1 hcs).1
    have hmul1 : -ε ≤ ε * ⟪hermiteProj n 3 fLp, hermiteProj n 3 gLp⟫_ℝ := by
      have h := mul_le_mul_of_nonneg_left hge_neg1 hε0
      linarith
    have h4th_nonneg : 0 ≤ (2 * ε) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    have hmul2 : ε * (0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4)) ≤ ε := by
      nlinarith
    linarith

/-- **Theorem 4.1 (Improvement over Davie–Reeds)**:
For every dimension `n ≥ 1` and `ε ≥ 0`, the perturbed Davie–Reeds game
`A_ε = Π_1 - λ* I - ε Π_3` satisfies
`val(A_ε) ≤ val(A_{DR}) - ε (0.046 - 12 (2 ε)^{1/4})`. -/
theorem operatorVal_perturbedDrOp_le (n : ℕ) [NeZero n] {ε : ℝ} (hε0 : 0 ≤ ε) :
    operatorVal (perturbedDrOp n ε) ≤
      operatorVal (davieReedsOp n) - ε * (0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4)) := by
  refine csSup_le (operatorVal_set_nonempty (perturbedDrOp n ε)) ?_
  rintro r ⟨f, g, hf, hg, hf1, hg1, rfl⟩
  exact operatorBilin_perturbedDrOp_le_of_isSignFunction n hε0 ⟨hf, hf1⟩ ⟨hg, hg1⟩

/-- **Theorem 1.1**:
The real Grothendieck constant is strictly larger than the Davie–Reeds bound:
`K_G ≥ K_{DR} + 10^{-12}`. -/
theorem grothendieckConstant_ge_davieReedsBound_add :
    davieReedsBound + 1 / 10 ^ 12 ≤ Real.grothendieckConstant := by
  let ε : ℝ := 4 / 10 ^ 11
  have hε0 : 0 ≤ ε := by norm_num [ε]
  have hε_le : ε ≤ 1 - 2 * lambdaStar := by
    calc ε ≤ 1 / 10 := by norm_num [ε]
      _ ≤ 1 - 2 * (0.1976 : ℝ) := by norm_num
      _ ≤ 1 - 2 * lambdaStar := by gcongr; exact lambdaStar_le
  have h4th : (2 * ε) ^ ((1 : ℝ) / 4) ≤ 3 / 1000 := by
    have hpow : 2 * ε ≤ (3 / 1000 : ℝ) ^ (4 : ℝ) := by norm_num [ε]
    have h := Real.rpow_le_rpow (by linarith) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_mul (by norm_num),
      show (4 : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h
  let δ : ℝ := ε * (0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4))
  have hδ_ge : 4 / 10 ^ 13 ≤ δ := by
    have hdiff : 1 / 100 ≤ 0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4) := by linarith
    have hmul : ε * (1 / 100) ≤ δ := mul_le_mul_of_nonneg_left hdiff hε0
    have hval : ε * (1 / 100) = 4 / 10 ^ 13 := by norm_num [ε]
    linarith
  have hδ_lt : δ < davieReedsVal := by
    have h4th0 : 0 ≤ (2 * ε) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
    have hdiff_le : 0.046 - 12 * (2 * ε) ^ ((1 : ℝ) / 4) ≤ 0.046 := by linarith
    have hmul : δ ≤ ε * 0.046 := mul_le_mul_of_nonneg_left hdiff_le hε0
    have hnum : ε * 0.046 < 0.4782 := by norm_num [ε]
    linarith [davieReedsVal_ge]
  have hden_pos : 0 < davieReedsVal - δ := sub_pos.2 hδ_lt
  have hpt : ∀ n : ℕ, 1 ≤ n →
      operatorSdp (perturbedDrOp n ε) ≤
        Real.grothendieckConstant * (davieReedsVal - δ) := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    have hval_le : operatorVal (perturbedDrOp n ε) ≤ davieReedsVal - δ := by
      have h := operatorVal_perturbedDrOp_le n hε0
      rw [operatorVal_davieReedsOp_eq n] at h
      exact h
    have hsdp_le := operatorSdp_le_grothendieckConstant_mul_operatorVal (perturbedDrOp n ε)
    have hKG0 : 0 ≤ Real.grothendieckConstant := zero_le_one.trans Real.one_le_grothendieckConstant
    exact hsdp_le.trans (mul_le_mul_of_nonneg_left hval_le hKG0)
  have htend : Tendsto (fun n : ℕ ↦ operatorSdp (perturbedDrOp n ε))
      atTop (𝓝 (1 - lambdaStar)) := by
    have h := tendsto_operatorSdp_hermiteGame (perturbedDrCoeffs ε)
      (bddAbove_abs_perturbedDrCoeffs ε)
    rw [sSup_abs_perturbedDrCoeffs_of_small hε0 hε_le] at h
    exact h
  have hlim_le : 1 - lambdaStar ≤ Real.grothendieckConstant * (davieReedsVal - δ) :=
    le_of_tendsto' (htend.comp (tendsto_add_atTop_nat 1)) (fun n ↦ hpt (n + 1) (by omega))
  have hdiv_le : (1 - lambdaStar) / (davieReedsVal - δ) ≤ Real.grothendieckConstant := by
    rw [div_le_iff₀ hden_pos]
    exact hlim_le
  have hgap : davieReedsBound + 1 / 10 ^ 12 ≤ (1 - lambdaStar) / (davieReedsVal - δ) := by
    have hlam_le : lambdaStar ≤ 0.1976 := lambdaStar_le
    have hdv_ge : 0.4782 ≤ davieReedsVal := davieReedsVal_ge
    have hdv_le : davieReedsVal ≤ 0.4789 := davieReedsVal_le
    have hdv_pos : 0 < davieReedsVal := by linarith
    have hdiff_eq : (1 - lambdaStar) / (davieReedsVal - δ) -
        (1 - lambdaStar) / davieReedsVal =
        (1 - lambdaStar) * δ / (davieReedsVal * (davieReedsVal - δ)) := by
      field_simp [hden_pos.ne', hdv_pos.ne']
      ring
    have hnum_ge : (1 - 0.1976) * (4 / 10 ^ 13) ≤ (1 - lambdaStar) * δ := by
      have hδ0 : 0 ≤ δ := le_trans (by norm_num) hδ_ge
      nlinarith
    have hden_le : davieReedsVal * (davieReedsVal - δ) ≤ 0.4789 * 0.4789 := by
      have hδ0 : 0 ≤ δ := le_trans (by norm_num) hδ_ge
      nlinarith
    have hquot : 1 / 10 ^ 12 ≤
        (1 - lambdaStar) * δ / (davieReedsVal * (davieReedsVal - δ)) := by
      rw [le_div_iff₀ (mul_pos hdv_pos hden_pos)]
      nlinarith
    have hdr_eq : davieReedsBound = (1 - lambdaStar) / davieReedsVal := rfl
    linarith
  exact hgap.trans hdiv_le

end MainTheorems

end Papers.arxiv_2603_30039
