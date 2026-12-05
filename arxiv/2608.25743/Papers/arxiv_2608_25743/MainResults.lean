module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.UnifiedConvergenceRate

/-!
# Main Convergence Rate Theorems and Non-Degenerate Witnesses (`th3`, `th4`, Remark 1)

This module establishes the headline nonparametric regression convergence rate theorems and
computational complexity remarks from Section 3 of Kohler, Krzyżak, and Molinero Römer
(`arXiv:2608.25743v1`), together with unconditional joint-hypothesis witnesses:

- **Theorem 1 (, `neurogradprun6.tex:1064–1101`)**: `th3` proves that for
  `(p, C)`-smooth regression functions on `[-α, α]^d` under `(A1)`–`(A4)` and `2 ≤ n`, the
  pruned gradient descent estimator with Algorithm 2 adaptive Armijo step sizes achieves the
  minimax rate `c_6 * (log n)^{4 * d * L + 3} * n^{-2p/(2p+d)}`.
- **Theorem 2 (, `neurogradprun6.tex:1191–1219`)**: `th4` proves the dimension-reduced
  rate `c_6 * (log n)^{4 * d* * L + d + 3} * n^{-2p/(2p+d*)}` for all `2 ≤ n` under the exact
  unamended width condition `(\ref{th1eq3})` (`r_n / n^{8 * L * r^{L - 1} * (d + 1) + 10} → ∞`),
  uniform over all `n`-dependent approximate-manifold distributions satisfying
  `supp(P_X) ⊆ deltaNeighborhood M δ_n` and `E[exp(c_2 Y^2)] ≤ M_exp` (with repaired quantifier
  order placing `c_3, c_4` before `(L, r, r_n, m, M_exp)` and `c_6` after).
- **Remark 1 (`neurogradprun6.tex:1222–1227`)**: `remark1_poly_neurons_and_steps` proves both
  polynomial network width `r_n` and polynomial gradient-descent stopping time `alg2StopTime`.
- **Unconditional Non-Degenerate Witnesses**: `th3_nonDegenerate_witness` instantiates `th3` on
  `nonDegenerateRegressionWitness` supported on `squareBoundary ⊂ ℝ²`, and
  `th4_nonDegenerate_witness` instantiates `th4` on a genuinely off-manifold `δ_n`-shifted
  distribution satisfying `(μ.map X0) squareBoundary = 0` for all `2 ≤ n`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 3 ( lines 1064–1101): `th3`.
- Section 3 ( lines 1191–1219): `th4`.
- Section 3 (`Remark 1` lines 1222–1227): `remark1_poly_neurons_and_steps`.
-/

public section

namespace Papers.arxiv_2608_25743

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section MainTheorems

private lemma one_le_L_of_ceil_logb {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 0 < p)
    {L : ℕ} (hL : Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L) : 1 ≤ L := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogb : 0 < Real.logb 2 (p + (d : ℝ)) := Real.logb_pos one_lt_two (by linarith)
  exact Nat.succ_le_of_lt ((Nat.ceil_pos.mpr hlogb).trans_le hL)

private lemma one_le_r_of_four_mul {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 0 < p)
    {r : ℕ} (hr : 4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ)) : 1 ≤ r := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 : (1 : ℝ) < (r : ℝ) := by nlinarith
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp (zero_lt_one.trans hr1))

private lemma exists_poly_upper_of_tendsto_zero {c5 : ℝ} {r_n : ℕ → ℕ}
    (hrn_lim : Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ c5) atTop (𝓝 0)) :
    ∃ C_r : ℝ, 1 ≤ C_r ∧ ∀ n : ℕ, 2 ≤ n → (r_n n : ℝ) ≤ C_r * (n : ℝ) ^ c5 := by
  rw [Metric.tendsto_atTop] at hrn_lim
  obtain ⟨N₁, hN₁⟩ := hrn_lim 1 zero_lt_one
  let f : ℕ → ℝ := fun n ↦ (r_n n : ℝ) / (n : ℝ) ^ c5
  let C_pre : ℝ := ∑ k ∈ Finset.Ico 2 N₁, max (f k) 0
  have hC_pre_nn : 0 ≤ C_pre := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  refine ⟨1 + C_pre, by linarith, fun n hn2 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnr_pos : 0 < (n : ℝ) ^ c5 := Real.rpow_pos_of_pos hn_pos c5
  rcases lt_or_ge n N₁ with hn_lt | hn_ge
  · have hmem : n ∈ Finset.Ico 2 N₁ := Finset.mem_Ico.mpr ⟨hn2, hn_lt⟩
    have hle : f n ≤ 1 + C_pre := by
      linarith [le_max_left (f n) 0,
        Finset.single_le_sum (fun k _ ↦ le_max_right (f k) 0) hmem]
    exact (div_le_iff₀ hnr_pos).mp hle
  · have hdist := hN₁ n hn_ge
    rw [Real.dist_eq, sub_zero] at hdist
    have hle : (r_n n : ℝ) / (n : ℝ) ^ c5 ≤ 1 + C_pre := by
      linarith [(abs_lt.mp hdist).2]
    exact (div_le_iff₀ hnr_pos).mp hle

private lemma exists_nat_threshold_of_tendsto_atTop {E : ℕ} {r_n : ℕ → ℕ}
    (hrn_lim : Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ E) atTop atTop) :
    ∃ N_w : ℕ, ∀ n : ℕ, N_w ≤ n → (n : ℝ) ^ E ≤ (r_n n : ℝ) := by
  rw [Filter.tendsto_atTop_atTop] at hrn_lim
  obtain ⟨N₁, hN₁⟩ := hrn_lim 1
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 : 1 ≤ (r_n n : ℝ) / (n : ℝ) ^ E := hN₁ n ((le_max_left _ _).trans hn)
  exact (one_le_div (pow_pos hn_pos E)).mp h1

/-- **Theorem 1 (, `neurogradprun6.tex:1064–1101`)**: For any `(p, C)`-smooth
regression function `m` on `[-α, α]^d` satisfying `(A1)`–`(A4)` and any `2 ≤ n`, the randomly pruned
deep logistic network trained via Algorithm 2 Armijo gradient descent achieves expected `L²`
estimation error at most `c_6 * (log n)^{4 * d * L + 3} * n^{-2p/(2p+d)}`. -/
theorem th3 {d : ℕ} (hd : 1 ≤ d) {p C c2 α : ℝ}
    (hp : 0 < p) (hC : 0 < C) (hc2 : 0 < c2) (hα : 0 < α)
    {c1 : ℝ} (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2) :
    ∃ c3 c4 : ℝ, 1 ≤ c3 ∧ 0 < c4 ∧
      ∀ {L r : ℕ}, Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L →
        4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ) →
        ∀ {c5 : ℝ}, 0 < c5 →
          ∀ {r_n : ℕ → ℕ},
            Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ c5) atTop (𝓝 0) →
            Tendsto (fun n : ℕ ↦
              (r_n n : ℝ) / (n : ℝ) ^ (8 * L * r ^ (L - 1) * (d + 1) + 10))
              atTop atTop →
            ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
              {μ : ∀ n, Measure (Ω n)}
              {X0 : ∀ n, Ω n → EuclideanSpace ℝ (Fin d)} {Y0 : ∀ n, Ω n → ℝ}
              {X : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin d)}
              {Y : ∀ n, Fin n → Ω n → ℝ}
              {w0 : ∀ n, Ω n → WeightVec d L (r_n n)}
              {mask : ∀ n, Ω n → PruneMask L (r_n n)}
              {m : EuclideanSpace ℝ (Fin d) → ℝ},
              (∀ n, 2 ≤ n →
                IsRegressionSetting (μ n) p C c2 α
                  (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (d : ℝ))))
                  c3 r (X0 n) (Y0 n) (X n) (Y n) (w0 n) (mask n) m) →
              (∀ n, 2 ≤ n →
                (μ n).map (fun ω ↦ (X0 n ω, Y0 n ω)) =
                  (μ 2).map (fun ω ↦ (X0 2 ω, Y0 2 ω))) →
              ∃ c6 : ℝ, 0 < c6 ∧
                ∀ n : ℕ, 2 ≤ n →
                  ∫ ω, ∫ x,
                    (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask n ω)
                      (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x - m x) ^ 2
                    ∂((μ n).map (X0 n)) ∂(μ n) ≤
                    c6 * (Real.log (n : ℝ)) ^ (4 * d * L + 3) *
                      (n : ℝ) ^ (-(2 * p) / (2 * p + (d : ℝ))) := by
  have ha1 : 0 < max α 1 := by positivity
  obtain ⟨B₀, c4₀, c_fail, hB0, hc40, hcf, hle2⟩ := le2_approx_and_weight_bound.{0} hd hp ha1
  refine ⟨B₀, max c4₀ 1, hB0, by positivity,
    fun {L r} hL_log hr {c5} hc5 {r_n} hrn_up hrn_lo {Ω _ μ X0 Y0 X Y w0 mask m} hreg hlaw ↦ ?_⟩
  have hL : 1 ≤ L := one_le_L_of_ceil_logb hd hp hL_log
  have hr1 : 1 ≤ r := one_le_r_of_four_mul hd hp hr
  have hreg2 := hreg 2 le_rfl
  rcases hreg2 with ⟨_, _, _, hX_2, hY_2, _, _, _, _, hm_smooth, _, hw0_2, hmask_2, _, _⟩
  obtain ⟨c_err, c_w, N_le2, hc_err, hc_w, h2_N2, hle2_body⟩ :=
    hle2 B₀ (max c4₀ 1) le_rfl (le_max_left _ _) hC hL hL_log hr hm_smooth
  obtain ⟨C_r, _, hC_r_bd⟩ := exists_poly_upper_of_tendsto_zero hrn_up
  obtain ⟨N_w, hN_w_bd⟩ := exists_nat_threshold_of_tendsto_atTop hrn_lo
  let W_exp : ℕ := 4 * L * r ^ (L - 1) * (d + 1) + 4
  have hW_ge : 1 ≤ W_exp := by omega
  have hW_eq : 2 * W_exp + 2 = 8 * L * r ^ (L - 1) * (d + 1) + 10 := by
    dsimp only [W_exp]; ring
  have hW_thr_le : 4 * L * r ^ (L - 1) * (d + 1) + 1 ≤ W_exp := by
    dsimp only [W_exp]; omega
  obtain ⟨M_m, _, hm_bd⟩ := hm_smooth.exists_bound_on_closedCube α
  have hprefix3 : ∃ C_pre : ℝ, 0 ≤ C_pre ∧ ∀ n : ℕ, 2 ≤ n → n < 3 →
      ∫ ω, ∫ x,
        (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask n ω)
          (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x - m x) ^ 2
        ∂((μ n).map (X0 n)) ∂(μ n) ≤
        C_pre * (Real.log (n : ℝ)) ^ (4 * d * L + 3) *
          (n : ℝ) ^ (-(2 * p) / (2 * p + (d : ℝ))) := by
    let den2 : ℝ := (Real.log (2 : ℝ)) ^ (4 * d * L + 3) *
      (2 : ℝ) ^ (-(2 * p) / (2 * p + (d : ℝ)))
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hden2_pos : 0 < den2 := mul_pos (pow_pos hlog2_pos _) (Real.rpow_pos_of_pos two_pos _)
    let num2 : ℝ := 2 * (c1 * Real.log (2 : ℝ)) ^ 2 + 2 * M_m ^ 2
    refine ⟨num2 / den2, by positivity, fun n hn2 hn3 ↦ ?_⟩
    have hn_eq : n = 2 := by omega
    subst hn_eq
    have hβ2_nn : 0 ≤ c1 * Real.log (2 : ℝ) := mul_nonneg hc1_pos.le hlog2_pos.le
    have hmn2_meas := measurable_uncurry_truncatedEstimate (c1 * Real.log (2 : ℝ))
      hmask_2.1 hX_2 hY_2 hw0_2.1
    have hbd2 := finite_cube_l2_bound (hreg 2 le_rfl) hc2 hβ2_nn hm_bd
      (mn := fun ω x ↦ truncatedEstimate (c1 * Real.log (2 : ℝ)) (mask 2 ω)
        (fun i ↦ X 2 i ω) (fun i ↦ Y 2 i ω) (w0 2 ω) x)
      hmn2_meas (fun ω x ↦ abs_truncatedEstimate_le hβ2_nn _ _ _ _ _)
    exact hbd2.trans_eq (by dsimp only [num2, den2]; field_simp [hden2_pos.ne']; norm_num)
  have happrox' : ∀ (n r_n' : ℕ), N_le2 ≤ n → (n : ℝ) ^ W_exp ≤ (r_n' : ℝ) →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
        (w0' : Ω' → WeightVec d L r_n') (mask' : Ω' → PruneMask L r_n'),
        IsUniformWeightInit μ'
          (max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (d : ℝ)))) B₀ w0' →
        IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
        ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n' → ℝ), MeasurableSet goodEvent ∧
          μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
          Measurable wStar ∧
          (∀ ω, ∑ k : Fin r_n', (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n' : ℝ)) ∧
          (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n',
            wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
              c_err * (n : ℝ) ^ (-p / (2 * p + (d : ℝ)))) := by
    intro n r_n' hn_ge hrn' Ω' _ μ' w0' mask' hw0' hmask' hind'
    have hn1 : (1 : ℝ) ≤ n := by
      have : 2 ≤ n := h2_N2.trans hn_ge
      exact_mod_cast (by omega : 1 ≤ n)
    have hrn'_thr : (n : ℝ) ^ (4 * L * r ^ (L - 1) * (d + 1) + 1) ≤ (r_n' : ℝ) :=
      (pow_le_pow_right₀ hn1 hW_thr_le).trans hrn'
    exact hle2_body n r_n' hn_ge hrn'_thr μ' w0' mask' hw0' hmask' hind'
  have hrisk2 : ∃ C_2 : ℝ, 0 < C_2 ∧ ∃ N_2 : ℕ, 3 ≤ N_2 ∧
      ∀ (n : ℕ), 3 ≤ n → N_2 ≤ n → [IsProbabilityMeasure (μ n)] →
        let β := c1 * Real.log (n : ℝ)
        let A_bd := max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (d : ℝ))) + 2 * β
        let B_bd := B₀ + 2 * β
        let C_bd := 2 * β * (r_n n : ℝ)
        let mn : Ω n → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
          truncatedEstimate β (mask n ω) (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x
        1 ≤ A_bd →
        A_bd ≤ (max c4₀ 1 + 2 * c1) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (d : ℝ))) →
        1 ≤ B_bd → B_bd ≤ (B₀ + 2 * c1) * Real.log (n : ℝ) →
        1 ≤ C_bd → C_bd ≤ (2 * c1) * (r_n n : ℝ) * Real.log (n : ℝ) →
        Measurable (fun q : Ω n × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2) →
        (∀ ω x, |mn ω x| ≤ β) →
        (∀ᵐ ω ∂(μ n), ω ∈ goodSampleEvent (Y n) β →
          mn ω ∈ truncClass β (boundedSparseNetClass d L (r_n n) r A_bd B_bd C_bd)) →
        ∫ ω, riskTerm2 (μ n) (X0 n) (Y0 n) (X n) (Y n) β mn ω ∂(μ n) ≤
          C_2 * (Real.log (n : ℝ)) ^ (4 * d * L + 3) *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (d : ℝ))) := by
    refine ⟨cubeRiskTerm2Const d L r α c1 (max c4₀ 1 + 2 * c1) (B₀ + 2 * c1) c5,
      cubeRiskTerm2Const_pos d L r α c1 _ _ c5 hc1_pos hc5.le,
      cubeRiskTerm2N0 c1 (2 * c1) C_r, three_le_cubeRiskTerm2N0 _ _ _,
      fun n hn3 hn2_n _ hA1 hA_le hB1 hB_le hC1 hC_le hmn_meas hmn_bd hmem ↦ ?_⟩
    have hreg_n := hreg n (by omega)
    have : IsProbabilityMeasure (μ n) := hreg_n.1
    exact integral_riskTerm2_le_cube hreg_n hc2 hd hL hr1 hp hc1_pos hc5.le
      hA1 hA_le hB1 hB_le hC1 hC_le (hC_r_bd n (by omega)) hn2_n hmn_meas hmn_bd hmem
  exact expected_l2Error_le_of_cover hd hd le_rfl hL hr1 (by omega : 3 ≤ 4 * d * L + 3)
    hp hc2 hα hc1_pos hc1 hB0 (le_max_right c4₀ 1) hc5.le hcf hc_err hc_w
    W_exp hW_ge ⟨C_r, by positivity, hC_r_bd⟩ ⟨N_w, fun n hn ↦ hW_eq ▸ hN_w_bd n hn⟩
    3 le_rfl (fun n hn3 ↦ hreg n (by omega)) hlaw hprefix3 N_le2 happrox' hrisk2

private lemma manifold_riskTerm2_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {d dStar L r r_n s n : ℕ}
    {p C c2 α_M A_init B_init cLo cHi c1 C_A C_B C_r c5 : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg_n : IsRegressionSetting μ p C c2 α_M A_init B_init r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hp : 0 < p) (hc1_pos : 0 < c1) (hc5 : 0 ≤ c5)
    (hM_full : IsLipschitzManifold d dStar s cLo cHi M)
    (hsupp_n : (μ.map X0).support ⊆ deltaNeighborhood M
      ((n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) * ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹))
    (hrn_bd : (r_n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (hn2_n : manifoldRiskTerm2N0 d L r c1 C_A C_B (2 * c1) C_r c5 ≤ n)
    {A_bd B_bd C_bd : ℝ}
    (hA1 : 1 ≤ A_bd)
    (hA_le : A_bd ≤ C_A * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))))
    (hB1 : 1 ≤ B_bd) (hB_le : B_bd ≤ C_B * Real.log (n : ℝ))
    (hC1 : 1 ≤ C_bd) (hC_le : C_bd ≤ (2 * c1) * (r_n : ℝ) * Real.log (n : ℝ))
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ c1 * Real.log (n : ℝ))
    (hmem : ∀ᵐ ω ∂μ, ω ∈ goodSampleEvent Y (c1 * Real.log (n : ℝ)) →
      mn ω ∈ truncClass (c1 * Real.log (n : ℝ))
        (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)) :
    ∫ ω, riskTerm2 μ X0 Y0 X Y (c1 * Real.log (n : ℝ)) mn ω ∂μ ≤
      manifoldRiskTerm2Const d dStar L r s cHi c1 C_A C_B c5 *
        (Real.log (n : ℝ)) ^ (4 * dStar * L + d + 3) *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dStar : ℝ))) := by
  have hX0_n := hreg_n.2.1
  have hprob_map : IsProbabilityMeasure (μ.map X0) :=
    isProbabilityMeasure_map_of_aemeasurable hX0_n.aemeasurable
  let δ : ℝ := (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) * ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹
  have hae := ae_mem_deltaNeighborhood_of_support_subset hsupp_n
  have hcompl : (μ.map X0) (deltaNeighborhood M δ)ᶜ = 0 := ae_iff.mp hae
  have hmeas := measurableSet_deltaNeighborhood hM_full.2.2.2.1 hM_full.nonempty δ
  have hmap_supp_eq : (μ.map X0) (deltaNeighborhood M δ) = 1 := by
    have huniv : (μ.map X0) (deltaNeighborhood M δ) +
        (μ.map X0) (deltaNeighborhood M δ)ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas, measure_univ]
    rw [hcompl, add_zero] at huniv
    exact huniv
  exact integral_riskTerm2_le_manifold hreg_n hc2 hL hr1 hp hc1_pos hc5 hM_full
    le_rfl hmap_supp_eq hA1 hA_le hB1 hB_le hC1 hC_le hrn_bd hn2_n hmn_meas hmn_bd hmem

/-- **Theorem 2 (, `neurogradprun6.tex:1191–1219`)**: For any compact `d*`-dimensional
Lipschitz manifold `M ⊂ ℝ^d`, `(p, C)`-smooth regression function `m`, and exponential-moment bound
`M_exp`, under the exact unamended width condition `(\ref{th1eq3})`, the randomly pruned deep
logistic network trained via Algorithm 2 Armijo gradient descent achieves expected `L²` estimation
error at most `c_6 * (log n)^{4 * d* * L + d + 3} * n^{-2p/(2p+d*)}` uniformly over all `2 ≤ n`
and all `n`-dependent approximate-manifold distributions satisfying `(A1)`, `(A3)`, `(A4)`,
`supp(P_X) ⊆ deltaNeighborhood M δ_n` (`δ_n = n^{-1/(2p+d*)} * (log n)^{-4L-1}`), and
`E[exp(c_2 Y^2)] ≤ M_exp`. -/
theorem th4.{u} {d dStar s : ℕ} {cLo cHi : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : IsLipschitzManifold d dStar s cLo cHi M)
    {p C c2 : ℝ} (hp : 0 < p) (hC : 0 < C) (hc2 : 0 < c2)
    {c1 : ℝ} (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2) :
    ∃ c3 c4 : ℝ, 1 ≤ c3 ∧ 0 < c4 ∧
      ∀ {L r : ℕ}, Nat.ceil (Real.logb 2 (p + (d : ℝ))) ≤ L →
        4 * (p + (d : ℝ)) ^ 2 ≤ (r : ℝ) →
        ∀ {c5 : ℝ}, 0 < c5 →
          ∀ {r_n : ℕ → ℕ},
            Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ c5) atTop (𝓝 0) →
            Tendsto (fun n : ℕ ↦
              (r_n n : ℝ) / (n : ℝ) ^ (8 * L * r ^ (L - 1) * (d + 1) + 10))
              atTop atTop →
            ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
              ∀ (M_exp : ℝ),
                ∃ c6 : ℝ, 0 < c6 ∧
                  ∀ (n : ℕ), 2 ≤ n →
                    ∀ {Ω : Type u} [MeasurableSpace Ω]
                      {μ : Measure Ω}
                      {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
                      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
                      {Y : Fin n → Ω → ℝ}
                      {w0 : Ω → WeightVec d L (r_n n)}
                      {mask : Ω → PruneMask L (r_n n)},
                      IsManifoldRegressionSetting μ p C c2
                        (c4 * Real.log (n : ℝ) *
                          (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
                        c3 r M
                        ((n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) *
                          ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹)
                        X0 Y0 X Y w0 mask m →
                      ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ ≤ M_exp →
                      ∫ ω, ∫ x,
                        (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask ω)
                          (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
                        ∂(μ.map X0) ∂μ ≤
                        c6 * (Real.log (n : ℝ)) ^ (4 * dStar * L + d + 3) *
                          (n : ℝ) ^ (-(2 * p) / (2 * p + (dStar : ℝ))) := by
  have hdStar : 1 ≤ dStar := hM.1
  have hdStar_d : dStar ≤ d := hM.2.1
  have hMc : IsCompact M := hM.2.2.2.1
  have hd : 1 ≤ d := hdStar.trans hdStar_d
  obtain ⟨R_M, hRM_1, hM_sub⟩ := exists_closedCube_of_isCompact hMc
  set α_M : ℝ := R_M + 1
  have hαM_pos : 0 < α_M := by positivity
  obtain ⟨B₀, c4₀, c_fail, hB0, hc40, hcf, hle16⟩ :=
    le16_approx_and_weight_bound.{0} hd hp hαM_pos
  refine ⟨B₀, max c4₀ 1, hB0, by positivity,
    fun {L r} hL_log hr {c5} hc5 {r_n} hrn_up hrn_lo {m} hm_smooth M_exp ↦ ?_⟩
  have hL : 1 ≤ L := one_le_L_of_ceil_logb hd hp hL_log
  have hr1 : 1 ≤ r := one_le_r_of_four_mul hd hp hr
  obtain ⟨c_err, c_w, N_le16, hc_err, hc_w, h2_N16, hle16_body⟩ :=
    hle16 B₀ (max c4₀ 1) le_rfl (le_max_left _ _) hdStar hdStar_d hC hL hL_log hr hm_smooth
  obtain ⟨C_r, _, hC_r_bd⟩ := exists_poly_upper_of_tendsto_zero hrn_up
  obtain ⟨N_w, hN_w_bd⟩ := exists_nat_threshold_of_tendsto_atTop hrn_lo
  let W_exp : ℕ := 4 * L * r ^ (L - 1) * (d + 1) + 4
  have hW_ge : 1 ≤ W_exp := by omega
  have hW_eq : 2 * W_exp + 2 = 8 * L * r ^ (L - 1) * (d + 1) + 10 := by
    dsimp only [W_exp]; ring
  have hW_thr_le : 4 * L * r ^ (L - 1) * (d + 1) + 1 ≤ W_exp := by
    dsimp only [W_exp]; omega
  let δ_fn : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) * ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹
  have hδ_le_one : ∀ n : ℕ, 3 ≤ n → δ_fn n ≤ 1 := fun n hn3 ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le' hn3
    have h1 : (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (by positivity))
    have h2 : ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hlog1)
    dsimp only [δ_fn]
    simpa using mul_le_mul h1 h2 (by positivity) zero_le_one
  let δ_pad : ℝ := max (δ_fn 2) 1
  have hδ_le_pad : ∀ n : ℕ, 2 ≤ n → δ_fn n ≤ δ_pad := fun n hn2 ↦ by
    rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · exact le_max_left _ _
    · exact (hδ_le_one n hn3).trans (le_max_right _ _)
  obtain ⟨M_m_pad, _, hm_pad_bd⟩ := hm_smooth.exists_bound_on_closedCube (R_M + δ_pad)
  let P_data : ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω], Measure Ω →
      (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → ℝ) →
      (Fin n → Ω → EuclideanSpace ℝ (Fin d)) → (Fin n → Ω → ℝ) →
      (Ω → WeightVec d L (r_n n)) → (Ω → PruneMask L (r_n n)) → Prop :=
    fun n _ _ μ X0 Y0 X Y w0 mask ↦
      IsManifoldRegressionSetting μ p C c2
        (max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
        B₀ r M (δ_fn n) X0 Y0 X Y w0 mask m ∧
      ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ ≤ M_exp
  have hreg_ge3 : ∀ (n : ℕ), 3 ≤ n → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
      {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
      P_data n Ω μ X0 Y0 X Y w0 mask →
      IsRegressionSetting μ p C c2 α_M
        (max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
        B₀ r X0 Y0 X Y w0 mask m ∧
      ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ ≤ M_exp :=
    fun n hn3 _ _ _ _ _ _ _ _ _ hP ↦
      ⟨isManifoldRegressionSetting_toRegressionSetting hP.1 hM_sub (hδ_le_one n hn3), hP.2⟩
  let B_fin : ℕ → ℝ := fun n ↦ 2 * (c1 * Real.log (n : ℝ)) ^ 2 + 2 * M_m_pad ^ 2
  have hfin : ∀ (n : ℕ), 2 ≤ n → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
      {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
      P_data n Ω μ X0 Y0 X Y w0 mask →
      ∫ ω, ∫ x,
        (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask ω)
          (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
        ∂(μ.map X0) ∂μ ≤ B_fin n := by
    intro n hn2 Ω _ μ X0 Y0 X Y w0 mask hP
    rcases hP.1 with ⟨hprob, hX0, hY0, hX, hY, hind_s, hmap_s, hsupp, hexp,
      hm_sm, hm_cond, hw0, hmask, hind_wm, hind_ws⟩
    have hcube_pad : μ.map X0 (closedCube d (R_M + δ_pad)) = 1 := by
      have : IsProbabilityMeasure μ := hprob
      have hprob_map : IsProbabilityMeasure (μ.map X0) :=
        isProbabilityMeasure_map_of_aemeasurable hX0.aemeasurable
      have hae_delta := ae_mem_deltaNeighborhood_of_support_subset hsupp
      have hae_cube : ∀ᵐ x ∂(μ.map X0), x ∈ closedCube d (R_M + δ_pad) := by
        filter_upwards [hae_delta] with x ⟨y, hyM, hxy⟩
        rw [mem_closedCube_iff_abs_le]
        intro i
        have hyi : |y i| ≤ R_M := (mem_closedCube_iff_abs_le.mp (hM_sub hyM)) i
        have hxi : |x i - y i| ≤ δ_pad :=
          (PiLp.norm_apply_le (x - y) i).trans (hxy.trans (hδ_le_pad n hn2))
        have htri : |x i| ≤ |x i - y i| + |y i| := by
          simpa [sub_add_cancel] using abs_add_le (x i - y i) (y i)
        linarith
      have hcompl : μ.map X0 (closedCube d (R_M + δ_pad))ᶜ = 0 := ae_iff.mp hae_cube
      have hmeas := measurableSet_closedCube d (R_M + δ_pad)
      have huniv : μ.map X0 (closedCube d (R_M + δ_pad)) +
          μ.map X0 (closedCube d (R_M + δ_pad))ᶜ = 1 := by
        rw [measure_add_measure_compl hmeas, measure_univ]
      rw [hcompl, add_zero] at huniv
      exact huniv
    have hreg_pad : IsRegressionSetting μ p C c2 (R_M + δ_pad)
        (max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))))
        B₀ r X0 Y0 X Y w0 mask m :=
      ⟨hprob, hX0, hY0, hX, hY, hind_s, hmap_s, hcube_pad, hexp, hm_sm, hm_cond,
        hw0, hmask, hind_wm, hind_ws⟩
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hβ_nn : 0 ≤ c1 * Real.log (n : ℝ) := mul_nonneg hc1_pos.le hlog_pos.le
    have hmn_meas := measurable_uncurry_truncatedEstimate (c1 * Real.log (n : ℝ))
      hmask.1 hX hY hw0.1
    exact finite_cube_l2_bound hreg_pad hc2 hβ_nn hm_pad_bd
      (mn := fun ω x ↦ truncatedEstimate (c1 * Real.log (n : ℝ)) (mask ω)
        (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x)
      hmn_meas (fun ω x ↦ abs_truncatedEstimate_le hβ_nn _ _ _ _ _)
  have happrox' : ∀ (n r_n' : ℕ), N_le16 ≤ n → (n : ℝ) ^ W_exp ≤ (r_n' : ℝ) →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
        (w0' : Ω' → WeightVec d L r_n') (mask' : Ω' → PruneMask L r_n'),
        IsUniformWeightInit μ'
          (max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ)))) B₀ w0' →
        IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
        ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n' → ℝ), MeasurableSet goodEvent ∧
          μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
          Measurable wStar ∧
          (∀ ω, ∑ k : Fin r_n', (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n' : ℝ)) ∧
          (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α_M 1), |∑ k : Fin r_n',
            wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
              c_err * (n : ℝ) ^ (-p / (2 * p + (dStar : ℝ)))) := by
    intro n r_n' hn_ge hrn' Ω' _ μ' w0' mask' hw0' hmask' hind'
    have hn1 : (1 : ℝ) ≤ n := by
      have : 2 ≤ n := h2_N16.trans hn_ge
      exact_mod_cast (by omega : 1 ≤ n)
    have hrn'_thr : (n : ℝ) ^ (4 * L * r ^ (L - 1) * (d + 1) + 1) ≤ (r_n' : ℝ) :=
      (pow_le_pow_right₀ hn1 hW_thr_le).trans hrn'
    have hmax_eq : max α_M 1 = α_M := max_eq_left (by dsimp only [α_M]; linarith)
    rw [hmax_eq]
    exact hle16_body n r_n' hn_ge hrn'_thr μ' w0' mask' hw0' hmask' hind'
  have hrisk2 : ∃ C_2 : ℝ, 0 < C_2 ∧ ∃ N_2 : ℕ, 3 ≤ N_2 ∧
      ∀ (n : ℕ), 3 ≤ n → N_2 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
          {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
          P_data n Ω μ X0 Y0 X Y w0 mask →
          let β := c1 * Real.log (n : ℝ)
          let A_bd := max c4₀ 1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dStar : ℝ))) +
            2 * β
          let B_bd := B₀ + 2 * β
          let C_bd := 2 * β * (r_n n : ℝ)
          let mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
            truncatedEstimate β (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x
          1 ≤ A_bd →
          A_bd ≤ (max c4₀ 1 + 2 * c1) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))) →
          1 ≤ B_bd → B_bd ≤ (B₀ + 2 * c1) * Real.log (n : ℝ) →
          1 ≤ C_bd → C_bd ≤ (2 * c1) * (r_n n : ℝ) * Real.log (n : ℝ) →
          Measurable (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2) →
          (∀ ω x, |mn ω x| ≤ β) →
          (∀ᵐ ω ∂μ, ω ∈ goodSampleEvent Y β →
            mn ω ∈ truncClass β (boundedSparseNetClass d L (r_n n) r A_bd B_bd C_bd)) →
          ∫ ω, riskTerm2 μ X0 Y0 X Y β mn ω ∂μ ≤
            C_2 * (Real.log (n : ℝ)) ^ (4 * dStar * L + d + 3) *
              (n : ℝ) ^ (-(2 * p) / (2 * p + (dStar : ℝ))) :=
    ⟨manifoldRiskTerm2Const d dStar L r s cHi c1 (max c4₀ 1 + 2 * c1) (B₀ + 2 * c1) c5,
      manifoldRiskTerm2Const_pos d dStar L r s cHi c1 _ _ c5 hc1_pos hc5.le,
      manifoldRiskTerm2N0 d L r c1 (max c4₀ 1 + 2 * c1) (B₀ + 2 * c1) (2 * c1) C_r c5,
      three_le_manifoldRiskTerm2N0 _ _ _ _ _ _ _ _ _,
      fun n hn3 hn2_n _ _ _ _ _ _ _ _ _ _ hP hA1 hA_le hB1 hB_le hC1 hC_le hmn_meas hmn_bd hmem ↦
        manifold_riskTerm2_step (hreg_ge3 n hn3 hP).1 hc2 hL hr1 hp hc1_pos hc5.le hM
          hP.1.2.2.2.2.2.2.2.1 (hC_r_bd n (by omega)) hn2_n
          hA1 hA_le hB1 hB_le hC1 hC_le hmn_meas hmn_bd hmem⟩
  obtain ⟨c6, hc6, hbd⟩ := expected_l2Error_le_of_cover_uniform.{u} hd hdStar hdStar_d hL hr1
    (by omega : 3 ≤ 4 * dStar * L + d + 3)
    hp hc2 hαM_pos hc1_pos hc1 hB0 (le_max_right c4₀ 1) hc5.le hcf hc_err hc_w
    W_exp hW_ge ⟨C_r, by positivity, hC_r_bd⟩ ⟨N_w, fun n hn ↦ hW_eq ▸ hN_w_bd n hn⟩
    hm_smooth M_exp P_data 3 le_rfl hreg_ge3 B_fin hfin N_le16 happrox' hrisk2
  exact ⟨c6, hc6, fun n hn2 _ _ _ _ _ _ _ _ _ hman hexp ↦ hbd n hn2 ⟨hman, hexp⟩⟩

/-- **Remark 1 (`neurogradprun6.tex:1222–1227`)**: Under `r_n / n^{c_5} → 0`,
both the network width `r_n` and the data-dependent Algorithm 2 gradient descent stopping time
`alg2StopTime` are bounded above by explicit polynomials in `n` for all `2 ≤ n`. -/
theorem remark1_poly_neurons_and_steps {d L : ℕ} {c5 : ℝ} (hc5 : 0 < c5) {r_n : ℕ → ℕ}
    (hrn_pos : ∀ n : ℕ, 2 ≤ n → 1 ≤ r_n n)
    (hrn_lim : Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ c5) atTop (𝓝 0)) :
    ∃ (C_r C_steps : ℝ) (E_steps : ℝ),
      1 ≤ C_r ∧ 0 < C_steps ∧ 1 ≤ E_steps ∧
        ∀ (n : ℕ), 2 ≤ n →
          (r_n n : ℝ) ≤ C_r * (n : ℝ) ^ c5 ∧
          ∀ (mask : PruneMask L (r_n n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
            (Y : Fin n → ℝ) (w0 : WeightVec d L (r_n n)),
            (alg2StopTime mask X Y w0 : ℝ) ≤ C_steps * (n : ℝ) ^ E_steps := by
  obtain ⟨C_r, hCr1, hCr_bd⟩ := exists_poly_upper_of_tendsto_zero hrn_lim
  refine ⟨C_r, 2 * C_r ^ ((3 : ℝ) / 2) + 2, max 1 ((3 / 2 : ℝ) * c5 + (2 * L + 3 : ℝ)),
    hCr1, by positivity, le_max_left _ _, fun n hn2 ↦
    ⟨hCr_bd n hn2, fun mask X Y w0 ↦
      alg2StopTime_poly_bound (hrn_pos n hn2) hn2 hCr1 hc5.le (hCr_bd n hn2) mask X Y w0⟩⟩

/-! ### Unconditional Non-Degenerate Joint Witnesses for Theorems 1 and 2 -/

private lemma nonDegRegressionLaw_map_X0_Y0_eq (L r_n n r : ℕ) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n) :
    (nonDegRegressionLaw L r_n n r A B).map
      (fun ω : NonDegRegressionSpace L r_n n ↦ (segPoint2 (ω.1 0).1, (ω.1 0).1 + (ω.1 0).2)) =
      ((uniformIccMeasure 1).prod (uniformIccMeasure 1)).map
        (fun q : ℝ × ℝ ↦ (segPoint2 q.1, q.1 + q.2)) := by
  have : IsProbabilityMeasure (uniformIccMeasure 1) :=
    isProbabilityMeasure_uniformIccMeasure zero_lt_one
  have : IsProbabilityMeasure (weightMaskLaw 2 L r_n r A B) :=
    isProbabilityMeasure_weightMaskLaw hA hB hr
  have hseg_meas : Measurable segPoint2 :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · dsimp; exact continuous_id
      · dsimp; exact continuous_const)).measurable
  have hφ_meas : Measurable (fun q : ℝ × ℝ ↦ (segPoint2 q.1, q.1 + q.2)) :=
    (hseg_meas.comp measurable_fst).prodMk (measurable_fst.add measurable_snd)
  have hmp0 : MeasurePreserving (fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 0)
      (nonDegRegressionLaw L r_n n r A B)
      ((uniformIccMeasure 1).prod (uniformIccMeasure 1)) :=
    (measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ (uniformIccMeasure 1).prod (uniformIccMeasure 1)) 0).comp
      measurePreserving_fst
  have hcomp : (fun ω : NonDegRegressionSpace L r_n n ↦
      (segPoint2 (ω.1 0).1, (ω.1 0).1 + (ω.1 0).2)) =
      (fun q : ℝ × ℝ ↦ (segPoint2 q.1, q.1 + q.2)) ∘ (fun ω ↦ ω.1 0) := rfl
  rw [hcomp, ← Measure.map_map hφ_meas ((measurable_pi_apply 0).comp measurable_fst), hmp0.map_eq]

private lemma tendsto_pow_div_pow_succ_zero (E : ℕ) :
    Tendsto (fun n : ℕ ↦ ((max 64 (n ^ (E + 1)) : ℕ) : ℝ) / (n : ℝ) ^ ((E + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((max 64 (n ^ (E + 1)) : ℕ) : ℝ) / (n : ℝ) ^ ((E + 2 : ℕ) : ℝ) = (n : ℝ)⁻¹ := by
    rw [Filter.eventually_atTop]
    refine ⟨64, fun n hn ↦ ?_⟩
    have hpow : 64 ≤ n ^ (E + 1) :=
      hn.trans (Nat.le_self_pow (Nat.succ_ne_zero E) n)
    rw [max_eq_right hpow, Nat.cast_pow, Real.rpow_natCast,
      show (E + 2 : ℕ) = (E + 1) + 1 by omega, pow_succ (n : ℝ) (E + 1)]
    exact div_mul_cancel_left₀
      (pow_ne_zero (E + 1) ((Nat.cast_ne_zero (R := ℝ)).mpr (by omega : n ≠ 0))) (n : ℝ)
  exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
    (EventuallyEq.symm hev)

private lemma tendsto_pow_div_pow_le_atTop {E₀ E : ℕ} (hE : E₀ ≤ E) :
    Tendsto (fun n : ℕ ↦ ((max 64 (n ^ (E + 1)) : ℕ) : ℝ) / (n : ℝ) ^ E₀)
      atTop atTop := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ≤ ((max 64 (n ^ (E + 1)) : ℕ) : ℝ) / (n : ℝ) ^ E₀ := by
    rw [Filter.eventually_atTop]
    refine ⟨64, fun n hn ↦ ?_⟩
    have hpow : 64 ≤ n ^ (E + 1) :=
      hn.trans (Nat.le_self_pow (Nat.succ_ne_zero E) n)
    rw [max_eq_right hpow, Nat.cast_pow]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (pow_pos hn_pos E₀), ← pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
  exact tendsto_atTop_mono' atTop hev tendsto_natCast_atTop_atTop

/-- **Unconditional Joint Non-Vacuity Witness for Theorem 1 (`th3`)**:
Constructs an explicit non-degenerate regression problem in `ℝ²` (`m(x) = x 0` `(2, 1)`-smooth,
`X ~ Unif(squareBoundary)`, `Y = X_0 + ε` with `ε ~ Unif[-1, 1]`, depth `L = 2`, pruning degree
`r = 64`) satisfying all hypotheses of `th3` unconditionally for every `n ≥ 2`. -/
theorem th3_nonDegenerate_witness :
    ∃ (c3 c4 c6 : ℝ), 1 ≤ c3 ∧ 0 < c4 ∧ 0 < c6 ∧
      let r_n : ℕ → ℕ := fun n ↦ max 64 (n ^ (8 * 2 * 64 ^ (2 - 1) * (2 + 1) + 11))
      ∀ n : ℕ, 2 ≤ n →
        let A_n := c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))
        let μ := nonDegRegressionLaw 2 (r_n n) n 64 A_n c3
        let X0 : NonDegRegressionSpace 2 (r_n n) n → EuclideanSpace ℝ (Fin 2) :=
          fun ω ↦ segPoint2 (ω.1 0).1
        let Y0 : NonDegRegressionSpace 2 (r_n n) n → ℝ := fun ω ↦ (ω.1 0).1 + (ω.1 0).2
        let X : Fin n → NonDegRegressionSpace 2 (r_n n) n → EuclideanSpace ℝ (Fin 2) :=
          fun i ω ↦ segPoint2 (ω.1 i.succ).1
        let Y : Fin n → NonDegRegressionSpace 2 (r_n n) n → ℝ :=
          fun i ω ↦ (ω.1 i.succ).1 + (ω.1 i.succ).2
        let w0 : NonDegRegressionSpace 2 (r_n n) n → WeightVec 2 2 (r_n n) :=
          fun ω ↦ WithLp.toLp 2 ω.2.1
        let mask : NonDegRegressionSpace 2 (r_n n) n → PruneMask 2 (r_n n) :=
          fun ω l i ↦ ω.2.2 (l, i)
        let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
        IsRegressionSetting μ 2 1 1 1 A_n c3 64 X0 Y0 X Y w0 mask m ∧
          ∫ ω, ∫ x,
            (truncatedEstimate (2 * Real.log (n : ℝ)) (mask ω)
              (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
            ∂(μ.map X0) ∂μ ≤
            c6 * (Real.log (n : ℝ)) ^ (4 * 2 * 2 + 3) *
              (n : ℝ) ^ (-(2 * (2 : ℝ)) / (2 * (2 : ℝ) + (2 : ℕ))) := by
  obtain ⟨c3, c4, hc3, hc4, hth3⟩ :=
    th3 (d := 2) (by omega) (p := 2) (C := 1) (c2 := 1) (α := 1)
      zero_lt_two zero_lt_one zero_lt_one zero_lt_one (c1 := 2) zero_lt_two (by norm_num)
  let E : ℕ := 8 * 2 * 64 ^ (2 - 1) * (2 + 1) + 10
  let r_n : ℕ → ℕ := fun n ↦ max 64 (n ^ (E + 1))
  have hL_log : Nat.ceil (Real.logb 2 ((2 : ℝ) + (2 : ℕ))) ≤ 2 := by
    have h4 : (2 : ℝ) + (2 : ℕ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    simp
  have hr_ge : 4 * ((2 : ℝ) + (2 : ℕ)) ^ 2 ≤ ((64 : ℕ) : ℝ) := by norm_num
  have hc5_pos : (0 : ℝ) < ((E + 2 : ℕ) : ℝ) := by positivity
  have hrn_up : Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ ((E + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_pow_div_pow_succ_zero E
  have hrn_lo : Tendsto (fun n : ℕ ↦
      (r_n n : ℝ) / (n : ℝ) ^ (8 * 2 * 64 ^ (2 - 1) * (2 + 1) + 10)) atTop atTop :=
    tendsto_pow_div_pow_le_atTop (le_refl E)
  have hAn_pos : ∀ n : ℕ, 2 ≤ n →
      0 < c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ))) := fun n hn2 ↦
    mul_pos (mul_pos hc4 (Real.log_pos (by exact_mod_cast hn2)))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  have hreg_all : ∀ n : ℕ, 2 ≤ n →
      IsRegressionSetting
        (nonDegRegressionLaw 2 (r_n n) n 64
          (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))) c3)
        2 1 1 1
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ))))
        c3 64
        (fun ω ↦ segPoint2 (ω.1 0).1) (fun ω ↦ (ω.1 0).1 + (ω.1 0).2)
        (fun i ω ↦ segPoint2 (ω.1 i.succ).1) (fun i ω ↦ (ω.1 i.succ).1 + (ω.1 i.succ).2)
        (fun ω ↦ WithLp.toLp 2 ω.2.1) (fun ω l i ↦ ω.2.2 (l, i)) (fun x ↦ x 0) :=
    fun n hn2 ↦ (nonDegenerateRegressionWitness (r_n := r_n n) 1
      (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))) c3
      (hAn_pos n hn2) (by linarith) (le_max_left 64 _)).1
  have hlaw_all : ∀ n : ℕ, 2 ≤ n →
      (nonDegRegressionLaw 2 (r_n n) n 64
          (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))) c3).map
        (fun ω ↦ (segPoint2 (ω.1 0).1, (ω.1 0).1 + (ω.1 0).2)) =
      (nonDegRegressionLaw 2 (r_n 2) 2 64
          (c4 * Real.log (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))) c3).map
        (fun ω ↦ (segPoint2 (ω.1 0).1, (ω.1 0).1 + (ω.1 0).2)) := fun n hn2 ↦ by
    rw [nonDegRegressionLaw_map_X0_Y0_eq 2 (r_n n) n 64
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))) c3
        (hAn_pos n hn2) (by linarith) (le_max_left 64 _),
      nonDegRegressionLaw_map_X0_Y0_eq 2 (r_n 2) 2 64
        (c4 * Real.log (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (2 : ℕ)))) c3
        (by simpa using hAn_pos 2 le_rfl) (by linarith) (le_max_left 64 _)]
  obtain ⟨c6, hc6, hbd⟩ := hth3 hL_log hr_ge hc5_pos hrn_up hrn_lo hreg_all hlaw_all
  exact ⟨c3, c4, c6, hc3, hc4, hc6, fun n hn2 ↦ ⟨hreg_all n hn2, hbd n hn2⟩⟩

/-- Off-manifold shifted parameterization `t ↦ (t, 1 + δ)` parallel to the top edge of
`squareBoundary`, lying at Euclidean distance `|δ|` from `squareBoundary` for `t ∈ [-1, 1]`. -/
@[expose] noncomputable def offManifoldPoint2 (δ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t else 1 + δ

private lemma offManifoldPoint2_eq_add (δ t : ℝ) :
    offManifoldPoint2 δ t =
      segPoint2 t + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else δ) := by
  ext i
  fin_cases i
  · change t = t + 0
    ring
  · change 1 + δ = 1 + δ
    rfl

private lemma comap_addRight_eq (v : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSpace.comap (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + v)
      (inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 2)))) =
      inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 2))) := by
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + v) :=
    (continuous_id.add continuous_const).measurable
  have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - v) :=
    (continuous_id.sub continuous_const).measurable
  refine le_antisymm hm1.comap_le fun s hs ↦ ⟨(fun x ↦ x - v) ⁻¹' s, hm2 hs, ?_⟩
  ext x
  simp

private lemma offManifold_witness_step {L r_n n r : ℕ} {A B δ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : r ≤ r_n) (hδ : 0 < δ) :
    let μ := nonDegRegressionLaw L r_n n r A B
    let X0 : NonDegRegressionSpace L r_n n → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ offManifoldPoint2 δ (ω.1 0).1
    let Y0 : NonDegRegressionSpace L r_n n → ℝ := fun ω ↦ (ω.1 0).1 + (ω.1 0).2
    let X : Fin n → NonDegRegressionSpace L r_n n → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ offManifoldPoint2 δ (ω.1 i.succ).1
    let Y : Fin n → NonDegRegressionSpace L r_n n → ℝ :=
      fun i ω ↦ (ω.1 i.succ).1 + (ω.1 i.succ).2
    let w0 : NonDegRegressionSpace L r_n n → WeightVec 2 L r_n := fun ω ↦ WithLp.toLp 2 ω.2.1
    let mask : NonDegRegressionSpace L r_n n → PruneMask L r_n := fun ω l i ↦ ω.2.2 (l, i)
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    IsManifoldRegressionSetting μ 2 1 1 A B r squareBoundary δ X0 Y0 X Y w0 mask m ∧
      (μ.map X0) squareBoundary = 0 ∧
      ∫ ω, Real.exp (1 * Y0 ω ^ 2) ∂μ ≤ Real.exp 4 := by
  intro μ X0 Y0 X Y w0 mask m
  have hw := nonDegenerateRegressionWitness (L := L) (r_n := r_n) (n := n) (r := r)
    1 A B hA hB hr
  rcases hw with ⟨hreg0, hsupp0⟩
  rcases hreg0 with ⟨hprob, hX0_m0, hY0_m, hX_m0, hY_m, hind_s0, hmap_s0, _, hexp_int,
    hm_smooth, hcond0, hw_init, hmask_law, hind_wm, hind_ws0⟩
  have : IsProbabilityMeasure μ := hprob
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else δ
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + v
  have hT_cont : Continuous T := continuous_id.add continuous_const
  have hT_meas : Measurable T := hT_cont.measurable
  let X0_base : NonDegRegressionSpace L r_n n → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ segPoint2 (ω.1 0).1
  let X_base : Fin n → NonDegRegressionSpace L r_n n → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ segPoint2 (ω.1 i.succ).1
  have hX0_eq : X0 = T ∘ X0_base := funext fun ω ↦ offManifoldPoint2_eq_add δ (ω.1 0).1
  have hX_eq : ∀ i, X i = T ∘ X_base i := fun i ↦
    funext fun ω ↦ offManifoldPoint2_eq_add δ (ω.1 i.succ).1
  have hX0_m : Measurable X0 := hX0_eq ▸ hT_meas.comp hX0_m0
  have hX_m : ∀ i, Measurable (X i) := fun i ↦ hX_eq i ▸ hT_meas.comp (hX_m0 i)
  have hind_s : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ := by
    have hcomp : (fun i ω ↦ (X i ω, Y i ω)) =
        fun i ω ↦ Prod.map T id (X_base i ω, Y i ω) := by
      ext i ω <;> simp [hX_eq]
    rw [hcomp]
    exact hind_s0.comp (fun _ ↦ Prod.map T id) (fun _ ↦ hT_meas.prodMap measurable_id)
  have hmap_s : ∀ i : Fin n, μ.map (fun ω ↦ (X i ω, Y i ω)) =
      μ.map (fun ω ↦ (X0 ω, Y0 ω)) := fun i ↦ by
    have h1 : (fun ω ↦ (X i ω, Y i ω)) = Prod.map T id ∘ fun ω ↦ (X_base i ω, Y i ω) :=
      funext fun ω ↦ Prod.ext (congrFun (hX_eq i) ω) rfl
    have h0 : (fun ω ↦ (X0 ω, Y0 ω)) = Prod.map T id ∘ fun ω ↦ (X0_base ω, Y0 ω) :=
      funext fun ω ↦ Prod.ext (congrFun hX0_eq ω) rfl
    rw [h1, h0, ← Measure.map_map (hT_meas.prodMap measurable_id) ((hX_m0 i).prodMk (hY_m i)),
      ← Measure.map_map (hT_meas.prodMap measurable_id) (hX0_m0.prodMk hY0_m), hmap_s0 i]
  have hsupp : (μ.map X0).support ⊆ deltaNeighborhood squareBoundary δ := by
    intro x hx
    have hmap_T : μ.map X0 = (μ.map X0_base).map T := by
      rw [hX0_eq, Measure.map_map hT_meas hX0_m0]
    have hx_sub : x - v ∈ (μ.map X0_base).support := by
      by_contra hnot
      rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hnot
      obtain ⟨t, ht, ht_zero⟩ := hnot
      obtain ⟨U, hUt, hU_open, hxU⟩ := mem_nhds_iff.mp ht
      have hU_zero : (μ.map X0_base) U = 0 := ht_zero U hUt
      let V : Set (EuclideanSpace ℝ (Fin 2)) := (fun y ↦ y - v) ⁻¹' U
      have hV_open : IsOpen V := hU_open.preimage (continuous_id.sub continuous_const)
      have hxV : x ∈ V := hxU
      have hV_zero : (μ.map X0) V = 0 := by
        rw [hmap_T, Measure.map_apply hT_meas hV_open.measurableSet]
        have hpre : T ⁻¹' V = U := by ext y; simp [T, V]
        rw [hpre, hU_zero]
      have hx_not : x ∉ (μ.map X0).support := by
        rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
        exact ⟨V, hV_open.mem_nhds hxV, fun u hu ↦ measure_mono_null hu hV_zero⟩
      exact hx_not hx
    obtain ⟨z, hz_sq, hz_dist⟩ := hsupp0 0 le_rfl hx_sub
    have hxv_eq : x - v = z := sub_eq_zero.mp (norm_le_zero_iff.mp hz_dist)
    refine ⟨z, hz_sq, ?_⟩
    have hxz : x - z = v := by rw [← hxv_eq, sub_sub_cancel]
    rw [hxz, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hv0 : v 0 = 0 := rfl
    have hv1 : v 1 = δ := rfl
    rw [hv0, hv1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
  have hcond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω) := by
    have hcomap : MeasurableSpace.comap X0 inferInstance =
        MeasurableSpace.comap X0_base inferInstance := by
      rw [hX0_eq, ← MeasurableSpace.comap_comp]
      congr 1
      exact comap_addRight_eq v
    rw [hcomap]
    filter_upwards [hcond0] with ω hω
    exact hω
  have hind_ws : IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ := by
    have hcomp : (fun ω i ↦ (X i ω, Y i ω)) =
        (fun f : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ ↦ fun i ↦ Prod.map T id (f i)) ∘
          (fun ω i ↦ (X_base i ω, Y i ω)) := by
      ext ω i <;> simp [hX_eq]
    rw [hcomp]
    have hfm : Measurable (fun f : Fin n → EuclideanSpace ℝ (Fin 2) × ℝ ↦
        fun i ↦ Prod.map T id (f i)) :=
      measurable_pi_iff.mpr fun i ↦ (hT_meas.prodMap measurable_id).comp (measurable_pi_apply i)
    exact hind_ws0.comp measurable_id hfm
  have hoff_zero : (μ.map X0) squareBoundary = 0 := by
    rw [Measure.map_apply hX0_m isClosed_squareBoundary.measurableSet]
    have hempty : X0 ⁻¹' squareBoundary = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have h1 : |X0 ω 1| ≤ 1 := (mem_closedCube_iff_abs_le.mp
        (squareBoundary_subset_closedCube hmem)) 1
      have hX0_1 : X0 ω 1 = 1 + δ := rfl
      rw [hX0_1, abs_of_pos (by linarith)] at h1
      linarith
    rw [hempty, measure_empty]
  have hexp_bd : ∫ ω, Real.exp (1 * Y0 ω ^ 2) ∂μ ≤ Real.exp 4 := by
    have : IsProbabilityMeasure (uniformIccMeasure 1) :=
      isProbabilityMeasure_uniformIccMeasure zero_lt_one
    have : IsProbabilityMeasure (weightMaskLaw 2 L r_n r A B) :=
      isProbabilityMeasure_weightMaskLaw hA hB hr
    have hcompl_unif : uniformIccMeasure 1 (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      have h1 : uniformIccMeasure 1 (Set.Icc (-1 : ℝ) 1) = 1 := by
        rw [uniformIccMeasure_def, smul_apply, smul_eq_mul,
          Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc,
          show (1 : ℝ) - -1 = 2 * 1 by ring,
          ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), h1, measure_univ, tsub_self]
    have hmp0 : MeasurePreserving (fun ω : NonDegRegressionSpace L r_n n ↦ ω.1 0) μ
        ((uniformIccMeasure 1).prod (uniformIccMeasure 1)) :=
      (measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ (uniformIccMeasure 1).prod (uniformIccMeasure 1)) 0).comp
        measurePreserving_fst
    have hu_ae : ∀ᵐ ω ∂μ, (ω.1 0).1 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      have hm : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).1) :=
        measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)
      have hmap : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).1) =
          uniformIccMeasure 1 := by
        have hc : (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).1) =
            Prod.fst ∘ fun ω ↦ ω.1 0 := rfl
        rw [hc, ← Measure.map_map measurable_fst ((measurable_pi_apply 0).comp measurable_fst),
          hmp0.map_eq, measurePreserving_fst.map_eq]
      have hpre : {ω : NonDegRegressionSpace L r_n n | ¬ (ω.1 0).1 ∈ Set.Icc (-1 : ℝ) 1} =
          (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).1) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
      rw [hpre, ← Measure.map_apply hm measurableSet_Icc.compl, hmap]
      exact hcompl_unif
    have he_ae : ∀ᵐ ω ∂μ, (ω.1 0).2 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      have hm : Measurable (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).2) :=
        measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)
      have hmap : μ.map (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).2) =
          uniformIccMeasure 1 := by
        have hc : (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).2) =
            Prod.snd ∘ fun ω ↦ ω.1 0 := rfl
        rw [hc, ← Measure.map_map measurable_snd ((measurable_pi_apply 0).comp measurable_fst),
          hmp0.map_eq, measurePreserving_snd.map_eq]
      have hpre : {ω : NonDegRegressionSpace L r_n n | ¬ (ω.1 0).2 ∈ Set.Icc (-1 : ℝ) 1} =
          (fun ω : NonDegRegressionSpace L r_n n ↦ (ω.1 0).2) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
      rw [hpre, ← Measure.map_apply hm measurableSet_Icc.compl, hmap]
      exact hcompl_unif
    have hae_le : ∀ᵐ ω ∂μ, Real.exp (1 * Y0 ω ^ 2) ≤ Real.exp 4 := by
      filter_upwards [hu_ae, he_ae] with ω hu he
      have h1 : |(ω.1 0).1| ≤ 1 := abs_le.mpr hu
      have h2 : |(ω.1 0).2| ≤ 1 := abs_le.mpr he
      have hy : |Y0 ω| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      have hsq : Y0 ω ^ 2 ≤ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
        norm_num at h
        simpa [sq_abs] using h
      exact Real.exp_le_exp.mpr (by linarith)
    calc ∫ ω, Real.exp (1 * Y0 ω ^ 2) ∂μ
        ≤ ∫ _, Real.exp 4 ∂μ := integral_mono_ae hexp_int (integrable_const _) hae_le
      _ = Real.exp 4 := by simp [Measure.real_def, measure_univ]
  exact ⟨⟨hprob, hX0_m, hY0_m, hX_m, hY_m, hind_s, hmap_s, hsupp, hexp_int, hm_smooth,
    hcond, hw_init, hmask_law, hind_wm, hind_ws⟩, hoff_zero, hexp_bd⟩

/-- **Unconditional Joint Non-Vacuity Witness for Theorem 2 (`th4`)**:
Constructs an explicit non-degenerate `n`-dependent off-manifold regression sequence around
`squareBoundary ⊂ ℝ²` (`d = 2, d* = 1`, `m(x) = x 0` `(2, 1)`-smooth,
`X_0 = (U_0, 1 + δ_n)` with `U_0 ~ Unif[-1, 1]`, `Y_0 = U_0 + ε_0`, depth `L = 2`, pruning degree
`r = 64`) satisfying all hypotheses of `th4` unconditionally for every `n ≥ 2`, with strictly
off-manifold support `(μ.map X0) squareBoundary = 0`. -/
theorem th4_nonDegenerate_witness :
    ∃ (c3 c4 c6 : ℝ), 1 ≤ c3 ∧ 0 < c4 ∧ 0 < c6 ∧
      let r_n : ℕ → ℕ := fun n ↦ max 64 (n ^ (8 * 2 * 64 ^ (2 - 1) * (2 + 1) + 11))
      ∀ n : ℕ, 2 ≤ n →
        let A_n := c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (1 : ℕ)))
        let δ_n := (n : ℝ) ^ (-(1 / (2 * (2 : ℝ) + (1 : ℕ)))) *
          ((Real.log (n : ℝ)) ^ (4 * 2 + 1))⁻¹
        let μ := nonDegRegressionLaw 2 (r_n n) n 64 A_n c3
        let X0 : NonDegRegressionSpace 2 (r_n n) n → EuclideanSpace ℝ (Fin 2) :=
          fun ω ↦ offManifoldPoint2 δ_n (ω.1 0).1
        let Y0 : NonDegRegressionSpace 2 (r_n n) n → ℝ := fun ω ↦ (ω.1 0).1 + (ω.1 0).2
        let X : Fin n → NonDegRegressionSpace 2 (r_n n) n → EuclideanSpace ℝ (Fin 2) :=
          fun i ω ↦ offManifoldPoint2 δ_n (ω.1 i.succ).1
        let Y : Fin n → NonDegRegressionSpace 2 (r_n n) n → ℝ :=
          fun i ω ↦ (ω.1 i.succ).1 + (ω.1 i.succ).2
        let w0 : NonDegRegressionSpace 2 (r_n n) n → WeightVec 2 2 (r_n n) :=
          fun ω ↦ WithLp.toLp 2 ω.2.1
        let mask : NonDegRegressionSpace 2 (r_n n) n → PruneMask 2 (r_n n) :=
          fun ω l i ↦ ω.2.2 (l, i)
        let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
        IsManifoldRegressionSetting μ 2 1 1 A_n c3 64 squareBoundary δ_n X0 Y0 X Y w0 mask m ∧
          (μ.map X0) squareBoundary = 0 ∧
          ∫ ω, ∫ x,
            (truncatedEstimate (2 * Real.log (n : ℝ)) (mask ω)
              (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
            ∂(μ.map X0) ∂μ ≤
            c6 * (Real.log (n : ℝ)) ^ (4 * 1 * 2 + 2 + 3) *
              (n : ℝ) ^ (-(2 * (2 : ℝ)) / (2 * (2 : ℝ) + (1 : ℕ))) := by
  obtain ⟨c3, c4, hc3, hc4, hth4⟩ :=
    th4.{0} isLipschitzManifold_squareBoundary (p := 2) (C := 1) (c2 := 1)
      zero_lt_two zero_lt_one zero_lt_one (c1 := 2) zero_lt_two (by norm_num)
  let E : ℕ := 8 * 2 * 64 ^ (2 - 1) * (2 + 1) + 10
  let r_n : ℕ → ℕ := fun n ↦ max 64 (n ^ (E + 1))
  have hL_log : Nat.ceil (Real.logb 2 ((2 : ℝ) + (2 : ℕ))) ≤ 2 := by
    have h4 : (2 : ℝ) + (2 : ℕ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    simp
  have hr_ge : 4 * ((2 : ℝ) + (2 : ℕ)) ^ 2 ≤ ((64 : ℕ) : ℝ) := by norm_num
  have hc5_pos : (0 : ℝ) < ((E + 2 : ℕ) : ℝ) := by positivity
  have hrn_up : Tendsto (fun n : ℕ ↦ (r_n n : ℝ) / (n : ℝ) ^ ((E + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_pow_div_pow_succ_zero E
  have hrn_lo : Tendsto (fun n : ℕ ↦
      (r_n n : ℝ) / (n : ℝ) ^ (8 * 2 * 64 ^ (2 - 1) * (2 + 1) + 10)) atTop atTop :=
    tendsto_pow_div_pow_le_atTop (le_refl E)
  have hm_smooth : IsPSmooth 2 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (nonDegenerateRegressionWitness (L := 2) (r_n := 64) (n := 2) (r := 64)
      1 1 1 zero_lt_one zero_lt_one le_rfl).1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c6, hc6, hbd⟩ := hth4 hL_log hr_ge hc5_pos hrn_up hrn_lo hm_smooth (Real.exp 4)
  refine ⟨c3, c4, c6, hc3, hc4, hc6, fun n hn2 ↦ ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hAn_pos : 0 < c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * (2 : ℝ) + (1 : ℕ))) :=
    mul_pos (mul_pos hc4 hlog_pos) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  have hδn_pos : 0 < (n : ℝ) ^ (-(1 / (2 * (2 : ℝ) + (1 : ℕ)))) *
      ((Real.log (n : ℝ)) ^ (4 * 2 + 1))⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      (inv_pos.mpr (pow_pos hlog_pos _))
  obtain ⟨hman_n, hoff_n, hexp_n⟩ := offManifold_witness_step (L := 2) (r_n := r_n n) (n := n)
    (r := 64) (B := c3) hAn_pos (by linarith) (le_max_left 64 _) hδn_pos
  exact ⟨hman_n, hoff_n, hbd n hn2 hman_n hexp_n⟩

end MainTheorems

end Papers.arxiv_2608_25743
