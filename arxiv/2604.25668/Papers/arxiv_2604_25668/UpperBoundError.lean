module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs
public import Papers.arxiv_2604_25668.ModelLaw
public import Papers.arxiv_2604_25668.KernelAnalysis
public import Papers.arxiv_2604_25668.HolderBounds
public import Papers.arxiv_2604_25668.Calibration

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Upper-Bound Change of Measure and Stochastic Error Tightness

Establishes the change-of-measure rejection lower bound under the null law
`obsMeasure 0 (fun _ ↦ 1) n` (`upper_change_of_measure`), uniform supremum bounds on compact
Hölder rectangles (`holder_density_sup_le_rect`), and uniform `O(1 / n + 1 / K_bd^2)` tightness
of the stochastic remainder `upperErrTerm` (`upperErrTerm_tail_uniform`).

## Main declarations

* `Papers.«arxiv-2604.25668».upperSignalTerm`, `upperSignalTerm_def`: deterministic signal term
  `A_n^σ(t, h)` in the change-of-measure decomposition.
* `Papers.«arxiv-2604.25668».upperErrTerm`, `upperErrTerm_def`, `measurable_upperErrTerm`:
  stochastic error remainder `B_n^σ(t, h)` under `ℙ_{0, 1}`.
* `Papers.«arxiv-2604.25668».ae_pos_weightedEstConstVarSq_one`: almost-sure positivity of
  `weightedEstConstVarSq σ n` under `ℙ_{0, 1}`.
* `Papers.«arxiv-2604.25668».upper_change_of_measure_of_pos`, `upper_change_of_measure`:
  change-of-measure lower bound on test power.
* `Papers.«arxiv-2604.25668».holder_density_sup_le_rect`: uniform supremum bound on compact
  Hölder parameter boxes.
* `Papers.«arxiv-2604.25668».upperErrTerm_tail_uniform`: uniform tail bound on `upperErrTerm`.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Section 4.3 (`Proof of Theorem 3.4`,
  `\eqref{eq_proof:upper1}` and Item (2), L826–853 and L945–986; plus uniform constant bound
  in Theorem 3.5, L994–997).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Shared grid-cell utilities -/

private lemma gridCell_len {n : ℕ} (k : Fin n) :
    gridPoint n (k + 1) - gridPoint n k = 1 / (n : ℝ) := by
  rw [gridPoint_def, gridPoint_def]; push_cast; ring

private lemma gridCell_volume_real {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    volume.real (Ioc (gridPoint n k) (gridPoint n (k + 1))) = 1 / (n : ℝ) := by
  rw [Real.volume_real_Ioc_of_le (by rw [gridPoint_def, gridPoint_def]; gcongr; omega),
    gridCell_len]

private lemma gridCell_subset_Ioc {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Ioc (0 : ℝ) 1 := fun _ hs ↦
  ⟨lt_of_le_of_lt (by rw [gridPoint_def]; positivity) hs.1,
    hs.2.trans (by rw [gridPoint_def, div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast k.isLt)⟩

private lemma gridCell_subset_Icc {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
  (gridCell_subset_Ioc hn k).trans Ioc_subset_Icc_self

private lemma bigLambda_sq (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) :
    bigLambda ψ n t h ^ 2 = bigLambdaSq ψ n t h :=
  bigLambda_def ψ n t h ▸ Real.sq_sqrt (bigLambdaSq_nonneg _ _ _ _)

/-! ### Change-of-measure decomposition under `ℙ_{0, 1}` -/

/-- Deterministic signal term `A_n^σ(t, h)` in the change-of-measure decomposition. -/
def upperSignalTerm (ψ σ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - unitL2Sq σ)) /
    (unitL2Sq σ * bigLambda ψ n p.1 p.2)

/-- Definitional unfolding of `upperSignalTerm`. -/
lemma upperSignalTerm_def (ψ σ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    upperSignalTerm ψ σ n p =
      ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - unitL2Sq σ)) /
        (unitL2Sq σ * bigLambda ψ n p.1 p.2) := (rfl)

/-- Stochastic error term `B_n^σ(t, h)` in the change-of-measure decomposition under `ℙ_{0,1}`. -/
def upperErrTerm (ψ σ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  (((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - unitL2Sq σ)) /
      bigLambda ψ n p.1 p.2) *
    (1 / weightedEstConstVarSq σ n z - 1 / unitL2Sq σ) +
  ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
      (cellAvgSq σ n k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1) +
        unitL2Sq σ - weightedEstConstVarSq σ n z)) /
    (weightedEstConstVarSq σ n z * bigLambda ψ n p.1 p.2)

/-- Definitional unfolding of `upperErrTerm`. -/
lemma upperErrTerm_def (ψ σ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) (z : Fin (n + 1) → ℝ) :
    upperErrTerm ψ σ n p z =
      (((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - unitL2Sq σ)) /
          bigLambda ψ n p.1 p.2) *
        (1 / weightedEstConstVarSq σ n z - 1 / unitL2Sq σ) +
      ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
          (cellAvgSq σ n k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1) +
            unitL2Sq σ - weightedEstConstVarSq σ n z)) /
        (weightedEstConstVarSq σ n z * bigLambda ψ n p.1 p.2) := (rfl)

/-- Measurability of `upperErrTerm ψ σ n p` in the path sample `z`. -/
lemma measurable_upperErrTerm (ψ σ : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    Measurable (upperErrTerm ψ σ n p) := by
  rw [show upperErrTerm ψ σ n p = fun z ↦ _ from funext (upperErrTerm_def ψ σ n p)]
  have hW := measurable_weightedEstConstVarSq σ n
  have hD (k : Fin n) : Measurable (fun z : Fin (n + 1) → ℝ ↦ discreteIncrement z k) :=
    (measurable_pi_apply k).comp measurable_discreteIncrement
  fun_prop

/-- Under `obsMeasure 0 (fun _ ↦ 1) n` (`n ≥ 1`), `weightedEstConstVarSq σ n z` is strictly
positive almost surely for valid `σ`. -/
theorem ae_pos_weightedEstConstVarSq_one {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ z ∂obsMeasure 0 (fun _ ↦ 1) n, 0 < weightedEstConstVarSq σ n z := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hlaw := hasLaw_scaledSqIncrement_const 0 one_ne_zero n k₀
  filter_upwards [ae_of_ae_map hlaw.aemeasurable (hlaw.map_eq.symm ▸
    TauCeti.Probability.ae_pos_chiSquaredMeasure zero_lt_one)] with z hz
  rw [one_pow, div_one] at hz
  exact (mul_pos (hσ.cellAvgSq_pos k₀) ((mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hn)).mp
    hz)).trans_le (weightedEstConstVarSq_def σ n z ▸ Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (cellAvgSq_nonneg σ n k) (sq_nonneg _)) (Finset.mem_univ k₀))

/-- Change-of-measure rejection lower bound for general threshold `K` and positive
normalization `bigLambda ψ n p.1 p.2`. -/
theorem upper_change_of_measure_of_pos {ψ σ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ x, |ψ x| ≤ 1) (hσ : IsValidVolatility σ) {K : ℝ} {n : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ indexSet n K) (hLpos : 0 < bigLambda ψ n p.1 p.2) (α z₀ : ℝ) :
    (obsMeasure 0 (fun _ ↦ 1) n).real
        {z | critValue ψ K α n + |upperErrTerm ψ σ n p z| +
          corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2) <
          |upperSignalTerm ψ σ n p|} ≤
      testPower (multiscaleTest ψ K α n) (obsMeasure z₀ σ n) := by
  let Pσ := obsMeasure z₀ σ n; let P₁ := obsMeasure 0 (fun _ ↦ 1) n
  let κ := critValue ψ K α n
  let G := corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2)
  let F : (Fin n → ℝ) → ℝ := fun u ↦
    ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * u k - ∑ j : Fin n, u j)) /
      ((∑ j : Fin n, u j) * bigLambda ψ n p.1 p.2)
  let Sσ : Set (Fin (n + 1) → ℝ) := {z | κ + G < |localStat ψ n p.1 p.2 (estConstVarSq n z) z|}
  have hF_meas : Measurable F := by dsimp [F]; fun_prop
  have hSσ_meas : MeasurableSet Sσ := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_localStat_estConstVarSq ψ n p.1 p.2))
  have hpow_ge : Pσ.real Sσ ≤ testPower (multiscaleTest ψ K α n) Pσ := by
    rw [← testPower_indicator_one hSσ_meas Pσ, testPower_def, testPower_def]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hSσ_meas)
      ((isRandomizedTest_multiscaleTest ψ K α n).integrable Pσ) fun z ↦ ?_
    by_cases hz : z ∈ Sσ
    · have hsup_gt : κ < multiscaleStat ψ K n z := by
        refine lt_of_lt_of_le ?_ ((multiscaleStat_def ψ K n z).symm ▸ le_csSup
          (bddAbove_localCorrectedStat hψ_meas hψ_bd K n (estConstVarSq n z) z) ⟨p, hp, rfl⟩)
        dsimp only; rw [localCorrectedStat_def]; linarith [mem_ofPred_eq.mp hz]
      rw [Set.indicator_of_mem hz, Pi.one_apply, multiscaleTest_def]
      split_ifs <;> [rfl; contradiction]
    · simp only [Set.indicator_of_notMem hz]
      exact (isRandomizedTest_multiscaleTest ψ K α n).nonneg z
  let Φ₁ : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun z k ↦ (discreteIncrement z k) ^ 2
  let Φ₂ : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun z k ↦ cellAvgSq σ n k * (discreteIncrement z k) ^ 2
  let U : Set ℝ := {y | κ + G < |y|}
  have hU : MeasurableSet U := measurableSet_lt measurable_const continuous_abs.measurable
  have hinc (k : Fin n) : Measurable (fun z : Fin (n + 1) → ℝ ↦ (discreteIncrement z k) ^ 2) :=
    ((measurable_pi_apply k).comp measurable_discreteIncrement).pow_const 2
  have hmap_real : Pσ.real Sσ = P₁.real ((F ∘ Φ₂) ⁻¹' U) := by
    rw [show Sσ = (F ∘ Φ₁) ⁻¹' U from by
      ext z; simp only [Sσ, F, Φ₁, U, Function.comp_apply, mem_ofPred_eq, mem_preimage,
        localStat_def, estConstVarSq_def]]
    dsimp only [Pσ, P₁]
    rw [← map_measureReal_apply (hF_meas.comp (Measurable.of_eval hinc)) hU,
      show (F ∘ Φ₁) = fun z ↦ F (fun k ↦ (discreteIncrement z k) ^ 2) from rfl,
      obsMeasure_map_comp_sqIncrements z₀ σ n hF_meas]
    exact map_measureReal_apply
      (hF_meas.comp (Measurable.of_eval fun k ↦ measurable_const.mul (hinc k))) hU
  let A := {z | κ + |upperErrTerm ψ σ n p z| + G < |upperSignalTerm ψ σ n p|}
  let N := {z | ¬ 0 < weightedEstConstVarSq σ n z}
  have hsub : A ⊆ (F ∘ Φ₂) ⁻¹' U ∪ N := fun z hz ↦ by
    by_cases hpos : 0 < weightedEstConstVarSq σ n z
    · left; simp only [U, mem_preimage, mem_ofPred_eq]
      have hdec : (F ∘ Φ₂) z = upperSignalTerm ψ σ n p + upperErrTerm ψ σ n p z := by
        dsimp only [Function.comp_apply, F, Φ₂]
        rw [← weightedEstConstVarSq_def σ n z, upperSignalTerm_def, upperErrTerm_def]
        set S := unitL2Sq σ; set cHat := weightedEstConstVarSq σ n z
        rw [show ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
              ((n : ℝ) * (cellAvgSq σ n k * (discreteIncrement z k) ^ 2) - cHat) =
            (∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - S)) +
              ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
                (cellAvgSq σ n k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1) + S - cHat) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
        field_simp [hσ.unitL2Sq_pos.ne', hpos.ne', hLpos.ne']; ring
      have htri := abs_add_le (upperSignalTerm ψ σ n p + upperErrTerm ψ σ n p z)
        (-upperErrTerm ψ σ n p z)
      rw [add_neg_cancel_right, abs_neg] at htri
      rw [hdec]; linarith only [mem_ofPred_eq.mp hz, htri]
    · exact Or.inr hpos
  have hN0 : P₁ N = 0 := ae_iff.mp (ae_pos_weightedEstConstVarSq_one hσ (mem_indexSet_iff.mp hp).1)
  have hPN : P₁.real N = 0 := by rw [Measure.real_def, hN0, ENNReal.toReal_zero]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ N)).trans
    (by rw [hPN, add_zero]; exact hmap_real ▸ hpow_ge)

/-- Change-of-measure rejection lower bound on `indexSet n (kernelScaleConst ψ)`. -/
theorem upper_change_of_measure {ψ σ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (hσ : IsValidVolatility σ) {n : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ indexSet n (kernelScaleConst ψ)) (α z₀ : ℝ) :
    (obsMeasure 0 (fun _ ↦ 1) n).real
        {z | critValue ψ (kernelScaleConst ψ) α n + |upperErrTerm ψ σ n p z| +
          corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2) <
          |upperSignalTerm ψ σ n p|} ≤
      testPower (multiscaleTest ψ (kernelScaleConst ψ) α n) (obsMeasure z₀ σ n) :=
  upper_change_of_measure_of_pos hψ.continuous.measurable hψ.abs_le_one hσ hp
    (bigLambda_pos_of_mem_indexSet hψ hp) α z₀

/-! ### Uniform tightness of `upperErrTerm` -/

private lemma integrable_sq_sum_scaledSqIncrement_sub_one {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun z ↦ (∑ k : Fin n, a k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1)) ^ 2)
      (obsMeasure 0 (fun _ ↦ 1) n) ∧
    ∫ z, (∑ k : Fin n, a k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1)) ^ 2
      ∂obsMeasure 0 (fun _ ↦ 1) n = 2 * ∑ k : Fin n, (a k) ^ 2 := by
  let P₁ := obsMeasure 0 (fun _ ↦ 1) n
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let X : Fin n → (Fin (n + 1) → ℝ) → ℝ := fun k z ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 - 1
  have hX_meas (k : Fin n) : Measurable (X k) := (measurable_const.mul
    (((measurable_pi_apply k).comp measurable_discreteIncrement).pow_const 2)).sub_const 1
  have hd4 (k : Fin n) := integrable_pow_four_discreteIncrement_const 0 1 n k
  have hd2 (k : Fin n) : Integrable (fun z ↦ (discreteIncrement z k) ^ 2) P₁ :=
    ((hd4 k).add (integrable_const 1)).mono'
      (((measurable_pi_apply k).comp measurable_discreteIncrement).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
        linarith only [sq_nonneg ((discreteIncrement z k) ^ 2 - 1),
          sq_nonneg (discreteIncrement z k)])
  have hX_sq (k : Fin n) : Integrable (fun z ↦ (X k z) ^ 2) P₁ := by
    rw [show (fun z ↦ (X k z) ^ 2) = fun z ↦ (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4 -
        2 * (n : ℝ) * (discreteIncrement z k) ^ 2 + 1 from funext fun z ↦ by dsimp [X]; ring]
    exact (((hd4 k).const_mul _).sub ((hd2 k).const_mul _)).add (integrable_const 1)
  have hX_mean (k : Fin n) : ∫ z, X k z ∂P₁ = 0 := by
    dsimp [X]; rw [integral_sub ((hd2 k).const_mul _) (integrable_const 1), integral_const_mul,
      integral_sq_discreteIncrement_const, one_pow, integral_const, probReal_univ, one_smul]
    field_simp [hn_pos.ne']; norm_num
  have hX_var (k : Fin n) : ∫ z, (X k z) ^ 2 ∂P₁ = 2 := by
    have h1 := (hd4 k).const_mul ((n : ℝ) ^ 2); have h2 := (hd2 k).const_mul (2 * (n : ℝ))
    have hadd := integral_add (h1.sub h2) (integrable_const (μ := P₁) 1)
    have hsub := integral_sub h1 h2; dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [show (fun z ↦ (X k z) ^ 2) = fun z ↦ ((n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4 -
        2 * (n : ℝ) * (discreteIncrement z k) ^ 2) + 1 from funext fun z ↦ by dsimp [X]; ring,
      hadd, hsub, integral_const_mul, integral_const_mul, integral_pow_four_discreteIncrement_const,
      integral_sq_discreteIncrement_const, integral_const, probReal_univ, one_smul]
    field_simp [hn_pos.ne']; norm_num
  have hX_prod (i j : Fin n) : Integrable (fun z ↦ X i z * X j z) P₁ :=
    ((hX_sq i).add (hX_sq j)).mono' ((hX_meas i).mul (hX_meas j)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; exact abs_le.mpr
          ⟨by linarith [sq_nonneg (X i z + X j z), sq_nonneg (X i z), sq_nonneg (X j z)],
           by linarith [sq_nonneg (X i z - X j z), sq_nonneg (X i z), sq_nonneg (X j z)]⟩)
  have hX_cross {i j : Fin n} (hij : i ≠ j) : ∫ z, X i z * X j z ∂P₁ = 0 := by
    have hind : X i ⟂ᵢ[P₁] X j := by
      simpa [X, Function.comp_def, one_pow, div_one] using
        ((iIndepFun_scaledSqIncrement_const 0 one_ne_zero n).indepFun hij).comp
          (measurable_id.sub_const 1) (measurable_id.sub_const 1)
    change ∫ z, (X i * X j) z ∂P₁ = 0
    rw [hind.integral_mul_eq_mul_integral (hX_meas i).aestronglyMeasurable
      (hX_meas j).aestronglyMeasurable, hX_mean i, hX_mean j, mul_zero]
  rw [show (fun z ↦ (∑ k : Fin n, a k * X k z) ^ 2) = fun z ↦
      ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (X i z * X j z) from funext fun z ↦ by
    rw [sq, Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  refine ⟨integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hX_prod i j).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hX_prod i j).const_mul _]
  have hrow (i : Fin n) : ∫ z, ∑ j : Fin n, (a i * a j) * (X i z * X j z) ∂P₁ = 2 * (a i) ^ 2 := by
    rw [integral_finsetSum _ fun j _ ↦ (hX_prod i j).const_mul _]; simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hX_cross hji.symm, mul_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
      show ∫ z, X i z * X i z ∂P₁ = 2 by simpa [sq] using hX_var i]; ring
  simp_rw [hrow, ← Finset.mul_sum]

private lemma cellAvgSq_le_sq_mul_unitL2Sq {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {n : ℕ}
    (hn : 1 ≤ n) {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, |σ s| ≤ M * √(unitL2Sq σ)) (k : Fin n) :
    cellAvgSq σ n k ≤ M ^ 2 * unitL2Sq σ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint := setIntegral_mono_on ((isValidVolatility_iff.mp hσ).2.2.mono_set
      (gridCell_subset_Ioc hn k))
    (integrableOn_const (μ := volume) (C := M ^ 2 * unitL2Sq σ) measure_Ioc_lt_top.ne)
    measurableSet_Ioc fun s hs ↦ (sq_abs (σ s)).symm ▸ (pow_le_pow_left₀ (abs_nonneg _)
      (hM s (gridCell_subset_Icc hn k hs)) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hσ.unitL2Sq_pos.le])
  rw [setIntegral_const, smul_eq_mul, gridCell_volume_real hn k] at hint
  rw [cellAvgSq_def]
  exact (mul_le_mul_of_nonneg_left hint hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])

private lemma integral_sq_weightedEstConstVarSq_sub_unitL2Sq {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, |σ s| ≤ M * √(unitL2Sq σ)) :
    Integrable (fun z ↦ (weightedEstConstVarSq σ n z - unitL2Sq σ) ^ 2)
      (obsMeasure 0 (fun _ ↦ 1) n) ∧
    ∫ z, (weightedEstConstVarSq σ n z - unitL2Sq σ) ^ 2 ∂obsMeasure 0 (fun _ ↦ 1) n ≤
      2 * M ^ 2 * (unitL2Sq σ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hint, heq⟩ :=
    integrable_sq_sum_scaledSqIncrement_sub_one (fun k : Fin n ↦ cellAvgSq σ n k / n)
  rw [show (fun z ↦ (weightedEstConstVarSq σ n z - unitL2Sq σ) ^ 2) = fun z ↦
      (∑ k : Fin n, (cellAvgSq σ n k / (n : ℝ)) * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1)) ^ 2
      from funext fun z ↦ congrArg (· ^ 2) (by
    rw [weightedEstConstVarSq_def, show unitL2Sq σ = ∑ k : Fin n, cellAvgSq σ n k / (n : ℝ) by
        rw [← Finset.sum_div, hσ.sum_cellAvgSq hn, mul_div_cancel_left₀ _ hn_pos.ne'],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hn_pos.ne'])]
  refine ⟨hint, heq.trans_le ?_⟩
  have hsum_sq : ∑ k : Fin n, (cellAvgSq σ n k / (n : ℝ)) ^ 2 ≤
      (M ^ 2 * unitL2Sq σ / (n : ℝ) ^ 2) * ∑ k : Fin n, cellAvgSq σ n k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((sq (cellAvgSq σ n k)).symm ▸ mul_le_mul_of_nonneg_right
      (cellAvgSq_le_sq_mul_unitL2Sq hσ hn hM k) (cellAvgSq_nonneg σ n k)) (by positivity)
  rw [hσ.sum_cellAvgSq hn] at hsum_sq
  exact (mul_le_mul_of_nonneg_left hsum_sq zero_le_two).trans_eq (by field_simp [hn_pos.ne'])

private lemma abs_upperErrTerm_le_of_good {ψ σ : ℝ → ℝ} {n : ℕ} {p : ℝ × ℝ}
    (hσ : IsValidVolatility σ) (hLpos : 0 < bigLambda ψ n p.1 p.2)
    {M : ℝ} (hk_le : ∀ k : Fin n, cellAvgSq σ n k ≤ M ^ 2 * unitL2Sq σ)
    {z : Fin (n + 1) → ℝ} (hgood : unitL2Sq σ / 2 ≤ weightedEstConstVarSq σ n z) :
    |upperErrTerm ψ σ n p z| ≤
      √2 * (M ^ 2 + 2) * √(n : ℝ) * |weightedEstConstVarSq σ n z - unitL2Sq σ| / unitL2Sq σ +
      (√2 / (bigLambda ψ n p.1 p.2 * unitL2Sq σ)) *
        |∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * cellAvgSq σ n k *
          ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1)| := by
  set S := unitL2Sq σ; set cHat := weightedEstConstVarSq σ n z; set Λ := bigLambda ψ n p.1 p.2
  have hSpos : 0 < S := hσ.unitL2Sq_pos
  have hcHat_pos : 0 < cHat := lt_of_lt_of_le (by positivity) hgood
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hlam_sum : ∑ k : Fin n, |lambdaCoeff ψ n p.1 p.2 k| ≤ √(n : ℝ) * Λ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ↦ (1 : ℝ)) (fun k ↦ |lambdaCoeff ψ n p.1 p.2 k|)
    simp only [one_pow, one_mul, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← bigLambdaSq_def] at hcs
    exact (Real.le_sqrt_of_sq_le (by
      dsimp [Λ]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), bigLambda_sq]; exact hcs)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hT2 : |(((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - S)) / Λ) *
        (1 / cHat - 1 / S)| ≤ √2 * (M ^ 2 + 1) * √(n : ℝ) * |cHat - S| / S := by
    have hnum : |∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * (cellAvgSq σ n k - S)| ≤
        (√(n : ℝ) * Λ) * ((M ^ 2 + 1) * S) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
        ((Finset.sum_mul _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right hlam_sum (by positivity))))
      rw [abs_mul]; gcongr
      exact abs_le.mpr
        ⟨by linarith [cellAvgSq_nonneg σ n k, hSpos, mul_nonneg (sq_nonneg M) hSpos.le],
         by linarith [hk_le k, hSpos]⟩
    have hinv : |1 / cHat - 1 / S| ≤ 2 * |cHat - S| / S ^ 2 := by
      rw [show 1 / cHat - 1 / S = (S - cHat) / (cHat * S) by
          field_simp [hcHat_pos.ne', hSpos.ne'], abs_div, abs_of_pos (mul_pos hcHat_pos hSpos),
        abs_sub_comm]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right hgood hSpos.le)).trans_eq (by field_simp [hSpos.ne'])
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / √2),
      abs_of_pos hLpos]
    refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
      hLpos.le) hinv (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp [hLpos.ne', hSpos.ne', hsq2]; rw [Real.sq_sqrt zero_le_two]; ring
  set W : ℝ := ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k * cellAvgSq σ n k *
    ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1)
  have hT34 : |((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
        (cellAvgSq σ n k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1) + S - cHat)) / (cHat * Λ)| ≤
      (√2 / (Λ * S)) * |W| + √2 * √(n : ℝ) * |cHat - S| / S := by
    rw [show ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
        (cellAvgSq σ n k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1) + S - cHat) =
        W + (S - cHat) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k by
      dsimp [W]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring,
      abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / √2),
      abs_of_pos (mul_pos hcHat_pos hLpos), div_eq_mul_one_div]
    have htri : |W + (S - cHat) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k| ≤
        |W| + |cHat - S| * (√(n : ℝ) * Λ) := (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_sub_comm S cHat]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans hlam_sum) (abs_nonneg _))
    have hinv_le : 1 / (cHat * Λ) ≤ 2 / (S * Λ) :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right hgood hLpos.le)).trans_eq (by field_simp [hSpos.ne', hLpos.ne'])
    refine (mul_le_mul (mul_le_mul_of_nonneg_left htri (by positivity)) hinv_le (by positivity)
      (by positivity)).trans_eq ?_
    field_simp [hSpos.ne', hLpos.ne', hsq2]; rw [Real.sq_sqrt zero_le_two]; ring
  rw [upperErrTerm_def]; exact (abs_add_le _ _).trans ((add_le_add hT2 hT34).trans_eq (by ring))

private lemma markov_sq_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {S : Ω → ℝ} (hS : Integrable (fun z ↦ (S z) ^ 2) P) {V c τ : ℝ}
    (hc : 0 ≤ c) (hτ : 0 < τ) (hV : ∫ z, (S z) ^ 2 ∂P ≤ V) :
    P.real {z | τ < c * |S z|} ≤ c ^ 2 * V / τ ^ 2 := by
  have hV_nn : 0 ≤ V := (integral_nonneg fun _ ↦ sq_nonneg _).trans hV
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [show {z : Ω | τ < 0 * |S z|} = ∅ from eq_empty_of_forall_notMem fun _ hz ↦
      not_lt.mpr (by simpa using hτ.le) (by simpa using hz), measureReal_empty]; positivity
  have hsub : {z | τ < c * |S z|} ⊆ {z | (τ / c) ^ 2 ≤ (S z) ^ 2} := fun z hz ↦
    (pow_le_pow_left₀ (by positivity) (((div_lt_iff₀' hc_pos).mpr
      (mem_ofPred_eq.mp hz)).le) 2).trans_eq (sq_abs _)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hS ((τ / c) ^ 2)
  exact (measureReal_mono hsub).trans (((le_div_iff₀' (by positivity)).mpr (hmk.trans hV)).trans_eq
    (by field_simp [hc_pos.ne', hτ.ne']))

/-- Uniform supremum bound `|σ s| ≤ M₀ * √(unitL2Sq σ)` over any compact parameter rectangle
`Icc β₁ β₂ ×ˢ Icc L₁ L₂ ⊂ (0, ∞)^2`. -/
lemma holder_density_sup_le_rect {β₁ β₂ L₁ L₂ : ℝ} (hβ₁ : 0 < β₁) (hL₁ : 0 < L₁) :
    ∃ M₀ ≥ 1, ∀ (β L : ℝ), β ∈ Icc β₁ β₂ → L ∈ Icc L₁ L₂ →
      ∀ (σ : ℝ → ℝ), IsValidVolatility σ →
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
      ∀ s ∈ Icc (0 : ℝ) 1, |σ s| ≤ M₀ * √(unitL2Sq σ) := by
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_holderDensitySupConst.mono fun q hq ↦ ⟨hβ₁.trans_le hq.1.1, hL₁.trans_le hq.2.1⟩)
  refine ⟨max M_raw 1, le_max_right _ _, fun β L hβ hL σ hσ h_hold s hs ↦ ?_⟩
  have hbd := hM_raw (β, L) ⟨hβ, hL⟩
  rw [Real.norm_eq_abs, abs_of_pos (holderDensitySupConst_pos (hβ₁.trans_le hβ.1))] at hbd
  exact (holder_density_sup_le_of_isValidVolatility (hβ₁.trans_le hβ.1) (hL₁.trans_le hL.1) hσ
    h_hold s hs).trans (mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _))
      (Real.sqrt_nonneg _))

/-- Uniform tightness tail bound for the stochastic remainder `upperErrTerm` over every compact
Hölder parameter rectangle `Icc β₁ β₂ ×ˢ Icc L₁ L₂ ⊂ (0, ∞)^2`. -/
theorem upperErrTerm_tail_uniform {β₁ β₂ L₁ L₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂) :
    ∃ C_B > 0, ∀ (β L : ℝ), β ∈ Icc β₁ β₂ → L ∈ Icc L₁ L₂ →
      ∀ (ψ : ℝ → ℝ), IsAdmissibleKernel ψ →
      ∀ (σ : ℝ → ℝ), IsValidVolatility σ →
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
      ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ indexSet n (kernelScaleConst ψ) →
      ∀ (K_bd : ℝ), 0 < K_bd →
        (obsMeasure 0 (fun _ ↦ 1) n).real {z | K_bd < |upperErrTerm ψ σ n p z|} ≤
          C_B * (1 / (n : ℝ) + 1 / K_bd ^ 2) := by
  have hβ_le : β₁ ≤ β₂ := hβ₁₂; have hL_le : L₁ ≤ L₂ := hL₁₂
  obtain ⟨M₀, _, hM₀_bd⟩ := holder_density_sup_le_rect (β₂ := β₂) (L₂ := L₂) hβ₁ hL₁
  let C_B : ℝ := 8 * M₀ ^ 2 + 16 * (M₀ ^ 2 + 2) ^ 2 * M₀ ^ 2 + 16 * M₀ ^ 4
  refine ⟨C_B, by positivity, fun β L hβ hL ψ hψ σ hσ h_hold n p hp K_bd hK_bd ↦ ?_⟩
  have hn : 1 ≤ n := (mem_indexSet_iff.mp hp).1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLpos : 0 < bigLambda ψ n p.1 p.2 := bigLambda_pos_of_mem_indexSet hψ hp
  have hSpos : 0 < unitL2Sq σ := hσ.unitL2Sq_pos; have hσ_bd := hM₀_bd β L hβ hL σ hσ h_hold
  have hk_le : ∀ k : Fin n, cellAvgSq σ n k ≤ M₀ ^ 2 * unitL2Sq σ :=
    fun k ↦ cellAvgSq_le_sq_mul_unitL2Sq hσ hn hσ_bd k
  obtain ⟨hΔ_int, hΔ_var⟩ := integral_sq_weightedEstConstVarSq_sub_unitL2Sq hσ hn hσ_bd
  let P₁ := obsMeasure 0 (fun _ ↦ 1) n
  let E1 : Set (Fin (n + 1) → ℝ) := {z | weightedEstConstVarSq σ n z < unitL2Sq σ / 2}
  let E24 : Set (Fin (n + 1) → ℝ) := {z | K_bd / 2 < (√2 * (M₀ ^ 2 + 2) * √(n : ℝ) / unitL2Sq σ) *
    |weightedEstConstVarSq σ n z - unitL2Sq σ|}
  let W : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ ∑ k : Fin n,
    lambdaCoeff ψ n p.1 p.2 k * cellAvgSq σ n k * ((n : ℝ) * (discreteIncrement z k) ^ 2 - 1)
  let E3 : Set (Fin (n + 1) → ℝ) :=
    {z | K_bd / 2 < (√2 / (bigLambda ψ n p.1 p.2 * unitL2Sq σ)) * |W z|}
  have hsub : {z | K_bd < |upperErrTerm ψ σ n p z|} ⊆ E1 ∪ E24 ∪ E3 := fun z hz ↦ by
    by_cases hbad : weightedEstConstVarSq σ n z < unitL2Sq σ / 2
    · exact Or.inl (Or.inl hbad)
    · have herr := abs_upperErrTerm_le_of_good hσ hLpos hk_le (not_lt.mp hbad)
      by_cases h24 : K_bd / 2 < (√2 * (M₀ ^ 2 + 2) * √(n : ℝ) / unitL2Sq σ) *
          |weightedEstConstVarSq σ n z - unitL2Sq σ|
      · exact Or.inl (Or.inr h24)
      · right; simp only [E3, mem_ofPred_eq, W]
        linarith only [mem_ofPred_eq.mp hz, herr, not_lt.mp h24,
          (by ring : √2 * (M₀ ^ 2 + 2) * √(n : ℝ) * |weightedEstConstVarSq σ n z - unitL2Sq σ| /
            unitL2Sq σ = (√2 * (M₀ ^ 2 + 2) * √(n : ℝ) / unitL2Sq σ) *
              |weightedEstConstVarSq σ n z - unitL2Sq σ|)]
  have hP1 : P₁.real E1 ≤ 8 * M₀ ^ 2 / (n : ℝ) := by
    have hE1 : E1 ⊆ {z | (unitL2Sq σ / 2) ^ 2 ≤ (weightedEstConstVarSq σ n z - unitL2Sq σ) ^ 2} :=
      fun z hz ↦ (pow_le_pow_left₀ (by positivity)
        (by linarith only [mem_ofPred_eq.mp hz, hSpos] :
          unitL2Sq σ / 2 ≤ unitL2Sq σ - weightedEstConstVarSq σ n z) 2).trans_eq (by ring)
    exact (measureReal_mono hE1).trans (((le_div_iff₀' (by positivity)).mpr
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all P₁ fun _ ↦ sq_nonneg _)
        hΔ_int ((unitL2Sq σ / 2) ^ 2)).trans hΔ_var)).trans_eq
        (by field_simp [hSpos.ne', hn_pos.ne']; ring))
  have hP24 : P₁.real E24 ≤ 16 * (M₀ ^ 2 + 2) ^ 2 * M₀ ^ 2 / K_bd ^ 2 := by
    refine (markov_sq_tail hΔ_int (by positivity : 0 ≤ √2 * (M₀ ^ 2 + 2) * √(n : ℝ) / unitL2Sq σ)
      (half_pos hK_bd) hΔ_var).trans_eq ?_
    simp_rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hSpos.ne', hn_pos.ne', hK_bd.ne']; ring
  have hP3 : P₁.real E3 ≤ 16 * M₀ ^ 4 / K_bd ^ 2 := by
    obtain ⟨hW_int, hW_var⟩ := integrable_sq_sum_scaledSqIncrement_sub_one
      (fun k : Fin n ↦ lambdaCoeff ψ n p.1 p.2 k * cellAvgSq σ n k)
    have hW_bd : ∫ z, (W z) ^ 2 ∂P₁ ≤
        2 * (bigLambda ψ n p.1 p.2) ^ 2 * M₀ ^ 4 * (unitL2Sq σ) ^ 2 := by
      dsimp only [W, P₁]; rw [hW_var]
      have hsum : ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k * cellAvgSq σ n k) ^ 2 ≤
          (bigLambda ψ n p.1 p.2) ^ 2 * (M₀ ^ 2 * unitL2Sq σ) ^ 2 := calc
        ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k * cellAvgSq σ n k) ^ 2
            ≤ ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k) ^ 2 * (M₀ ^ 2 * unitL2Sq σ) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦
                (mul_pow (lambdaCoeff ψ n p.1 p.2 k) (cellAvgSq σ n k) 2).symm ▸
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cellAvgSq_nonneg σ n k) (hk_le k) 2)
                    (sq_nonneg _)
        _ = (bigLambda ψ n p.1 p.2) ^ 2 * (M₀ ^ 2 * unitL2Sq σ) ^ 2 := by
            rw [← Finset.sum_mul, ← bigLambdaSq_def, bigLambda_sq]
      exact (mul_le_mul_of_nonneg_left hsum zero_le_two).trans_eq (by ring)
    refine (markov_sq_tail hW_int (by positivity : 0 ≤ √2 / (bigLambda ψ n p.1 p.2 * unitL2Sq σ))
      (half_pos hK_bd) hW_bd).trans_eq ?_
    rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp [hLpos.ne', hSpos.ne', hK_bd.ne']; ring
  have hmono : P₁.real {z | K_bd < |upperErrTerm ψ σ n p z|} ≤
      P₁.real E1 + P₁.real E24 + P₁.real E3 :=
    (measureReal_mono (μ := P₁) hsub).trans ((measureReal_union_le (μ := P₁) _ _).trans
      (add_le_add (measureReal_union_le (μ := P₁) _ _) le_rfl))
  linarith only [hmono, hP1, hP24, hP3,
    (by positivity : 0 ≤ (16 * (M₀ ^ 2 + 2) ^ 2 * M₀ ^ 2 + 16 * M₀ ^ 4) / (n : ℝ)),
    (by positivity : 0 ≤ 8 * M₀ ^ 2 / K_bd ^ 2),
    (by dsimp [C_B]; ring : C_B * (1 / (n : ℝ) + 1 / K_bd ^ 2) =
      (8 * M₀ ^ 2 / (n : ℝ) + 16 * (M₀ ^ 2 + 2) ^ 2 * M₀ ^ 2 / K_bd ^ 2 + 16 * M₀ ^ 4 / K_bd ^ 2) +
      ((16 * (M₀ ^ 2 + 2) ^ 2 * M₀ ^ 2 + 16 * M₀ ^ 4) / (n : ℝ) + 8 * M₀ ^ 2 / K_bd ^ 2))]

end Papers.arxiv_2604_25668

end
end
