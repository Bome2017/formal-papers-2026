module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import Papers.arxiv_2610_04069.BirthDeath.ModelAndVariance

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Birth-and-Death Process: Parameter Estimator and Central Limit Theorem

Formalizes the interior jump-proportion estimator `bdThetaHat` (`\hat{\theta}_n`) and
Proposition 4.4 (`prop:birth-death-MSE-parameter`, `sec-application-birth-death.tex:101-122`,
`appendix3.tex:507-555`) for the lazy birth-and-death chain on `Fin (L + 1)` in
`arXiv:2610.04069v1`:

* `bdJumpCount`, `bdUpJumpCount`, and `bdThetaHat`: counts of interior non-self jumps `N_n`,
  interior upward jumps `U_n`, and ratio estimator `\hat{\theta}_n = U_n / N_n`.
* `prop_4_4_birth_death_parameter_exact`: finite-`L` central limit theorem
  `√n (\hat{\theta}_n - θ) →_d 𝓝(0, θ (1 - θ) / ((1 - ε)(1 - π(0) - π(L))))`
  via the consecutive-pair Markov chain `(X_{m+1}, X_{m+2})`, Doeblin CLT, `L¹` LLN for `N_n / n`,
  and Slutsky's ratio theorem.
* `prop_4_4_asymptotic_var_tendsto` and `prop_4_4_birth_death_parameter`: large-`L` limit
  `s^2(L) → 2 ρ / ((1 - ε)(1 + ρ)^3)` (`L → ∞`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Parameter Estimator Definitions -/

section Definitions

/-- Number `N_n` of interior non-self transitions `{1 ≤ i ≤ n - 1 : X_i ∉ {0, L}, X_{i+1} ≠ X_i}`
(`appendix3.tex:513`). -/
def bdJumpCount (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.Ico 1 n).filter fun i ↦
    (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ X (i + 1) ω ≠ X i ω).card

theorem bdJumpCount_def (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ) (ω : Ω) :
    bdJumpCount L X n ω = ((Finset.Ico 1 n).filter fun i ↦
      (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ X (i + 1) ω ≠ X i ω).card := by rfl

/-- Number `U_n` of interior upward transitions `{1 ≤ i ≤ n - 1 : X_i ∉ {0, L}, X_{i+1} = X_i + 1}`
(`sec-application-birth-death.tex:105-106`). -/
def bdUpJumpCount (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.Ico 1 n).filter fun i ↦
    (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ (X (i + 1) ω).val = (X i ω).val + 1).card

theorem bdUpJumpCount_def (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ) (ω : Ω) :
    bdUpJumpCount L X n ω = ((Finset.Ico 1 n).filter fun i ↦
      (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ (X (i + 1) ω).val = (X i ω).val + 1).card := by rfl

/-- Empirical jump-proportion estimator `\hat{\theta}_n = U_n / N_n`
(`sec-application-birth-death.tex:104-109`). -/
def bdThetaHat (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ) (ω : Ω) : ℝ :=
  (bdUpJumpCount L X n ω : ℝ) / (bdJumpCount L X n ω : ℝ)

theorem bdThetaHat_def (L : ℕ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ) (ω : Ω) :
    bdThetaHat L X n ω = (bdUpJumpCount L X n ω : ℝ) / (bdJumpCount L X n ω : ℝ) := by rfl

end Definitions

/-! ### 2. Exact Variance Positivity and Large-`L` Limit -/

section VarianceLimit

lemma one_sub_bdPi_boundary_eq {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L} =
      (1 + bdRho θ) * (1 - bdRho θ ^ (L - 1)) / (2 * (1 - bdRho θ ^ L)) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  have hρ1 : bdRho θ < 1 := bdRho_lt_one hθ1
  have h1ρL : 1 - bdRho θ ^ L ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))).ne'
  rw [bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1,
    show Fin.last L = ⟨L, Nat.lt_succ_self L⟩ from rfl,
    bdPi_real_apply_last (by omega : 1 ≤ L) hθ0.le hθ1,
    bdPi_real_apply_zero (by omega : 1 ≤ L) hθ0.le hθ1]
  have hpow : bdRho θ * bdRho θ ^ (L - 1) = bdRho θ ^ L := by
    rw [← pow_succ', show L - 1 + 1 = L by omega]
  field_simp [h1ρL]; rw [← hpow]; ring

lemma one_sub_bdPi_boundary_pos {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    0 < 1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L} := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  have hρ1 : bdRho θ < 1 := bdRho_lt_one hθ1
  rw [one_sub_bdPi_boundary_eq hL hθ0 hθ1]
  exact div_pos (mul_pos (by linarith) (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))))
    (mul_pos zero_lt_two (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega))))

theorem bdParamAsympVar_nonneg {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε1 : ε < 1) :
    0 ≤ θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})) :=
  div_nonneg (mul_nonneg hθ0.le (by linarith))
    (mul_nonneg (sub_pos.mpr hε1).le (one_sub_bdPi_boundary_pos hL hθ0 hθ1).le)

/-- Large-`L` limit of the exact asymptotic variance `s^2(L)` in Proposition 4.4
(`prop:birth-death-MSE-parameter`, `appendix3.tex:551-554`). -/
theorem prop_4_4_asymptotic_var_tendsto {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε1 : ε < 1) :
    Tendsto (fun L : ℕ ↦
      θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})))
      atTop (𝓝 (2 * bdRho θ / ((1 - ε) * (1 + bdRho θ) ^ 3))) := by
  have hρ0 : 0 ≤ bdRho θ := bdRho_nonneg hθ0.le (by linarith)
  have hρ1 : bdRho θ < 1 := bdRho_lt_one hθ1
  have hρL : Tendsto (fun L : ℕ ↦ bdRho θ ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hρL1 : Tendsto (fun L : ℕ ↦ bdRho θ ^ (L - 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa using hρL)
  have hlim_sub : Tendsto (fun L : ℕ ↦
      (1 + bdRho θ) * (1 - bdRho θ ^ (L - 1)) / (2 * (1 - bdRho θ ^ L)))
      atTop (𝓝 ((1 + bdRho θ) / 2)) := by
    have h : Tendsto (fun L : ℕ ↦
        (1 + bdRho θ) * (1 - bdRho θ ^ (L - 1)) / (2 * (1 - bdRho θ ^ L))) atTop
        (𝓝 ((1 + bdRho θ) * (1 - 0) / (2 * (1 - 0)))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hρL1).const_mul (1 + bdRho θ)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hρL).const_mul 2) (by norm_num)
    simpa only [sub_zero, mul_one] using h
  have hbd_lim : Tendsto (fun L : ℕ ↦
      1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
      atTop (𝓝 ((1 + bdRho θ) / 2)) :=
    hlim_sub.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦
      (one_sub_bdPi_boundary_eq hL hθ0 hθ1).symm⟩)
  have h1ρpos : 0 < 1 + bdRho θ := by linarith
  have hquot := (tendsto_const_nhds (x := θ * (1 - θ))).div (hbd_lim.const_mul (1 - ε))
    (mul_ne_zero (sub_pos.mpr hε1).ne' (by linarith))
  have hval : θ * (1 - θ) / ((1 - ε) * ((1 + bdRho θ) / 2)) =
      2 * bdRho θ / ((1 - ε) * (1 + bdRho θ) ^ 3) := by
    rw [bdRho_def]; field_simp [(sub_pos.mpr hε1).ne', (by linarith : 1 - θ ≠ 0)]; ring
  rwa [hval] at hquot

end VarianceLimit

/-! ### 3. Consecutive-Pair Markov Chain, Doeblin Minorization, and Poisson Calculation -/

section PairChain

private lemma dirac_singleton_eq_zero {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : α} (h : a ≠ b) : (Measure.dirac a : Measure α) {b} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator_of_notMem]
  simpa [eq_comm] using h

/-- Consecutive-pair Markov kernel `(a, b) ↦ δ_b ⊗ bdKernel L θ ε b` on `(Fin (L + 1))²`. -/
def bdPairKernel (L : ℕ) (θ ε : ℝ) :
    Kernel (Fin (L + 1) × Fin (L + 1)) (Fin (L + 1) × Fin (L + 1)) where
  toFun p := (Measure.dirac p.2).prod (bdKernel L θ ε p.2)
  measurable' := measurable_of_countable _

theorem bdPairKernel_def (L : ℕ) (θ ε : ℝ) (p : Fin (L + 1) × Fin (L + 1)) :
    bdPairKernel L θ ε p = (Measure.dirac p.2).prod (bdKernel L θ ε p.2) := by rfl

theorem isMarkovKernel_bdPairKernel {L : ℕ} {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsMarkovKernel (bdPairKernel L θ ε) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1 hε0 hε1
  refine ⟨fun p ↦ ?_⟩; rw [bdPairKernel_def]; infer_instance

private lemma bdPairKernel_apply_singleton (L : ℕ) (θ ε : ℝ) (a b c d : Fin (L + 1)) :
    bdPairKernel L θ ε (a, b) {(c, d)} = Measure.dirac b {c} * bdKernel L θ ε b {d} := by
  have hset : ({(c, d)} : Set (Fin (L + 1) × Fin (L + 1))) = {c} ×ˢ {d} := by ext ⟨u, v⟩; simp
  rw [bdPairKernel_def, hset, Measure.prod_prod]

private lemma compProd_apply_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  have hset : ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} := by ext ⟨u, v⟩; simp
  rw [hset, Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (κ.measurable_coe (measurableSet_singleton b)), smul_eq_mul]

theorem invariant_bdPairKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bdPairKernel L θ ε).Invariant (bdPi L θ ⊗ₘ bdKernel L θ ε) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 (by linarith) hε0 hε1
  have := isProbabilityMeasure_bdPi hL hθ0 hθ1
  have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← bdPiGeneral_eq_bdPi hL hθ0 (by linarith) hθ1.ne]
    exact invariant_bdKernel_bdPiGeneral hL hθ0 (by linarith) hε0 hε1
  rw [Kernel.invariant_iff_singleton]; rintro ⟨c, d⟩
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [compProd_apply_singleton, bdPairKernel_apply_singleton]
  have hinner (a : Fin (L + 1)) :
      ∑ b : Fin (L + 1), (bdPi L θ) {a} * bdKernel L θ ε a {b} *
          (Measure.dirac b {c} * bdKernel L θ ε b {d}) =
        (bdPi L θ) {a} * bdKernel L θ ε a {c} * bdKernel L θ ε c {d} := by
    rw [Finset.sum_eq_single c (fun b _ hbc ↦ by simp [dirac_singleton_eq_zero hbc])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    simp
  simp_rw [hinner, ← Finset.sum_mul]
  have hc := Kernel.invariant_iff_singleton.mp hinv c
  rw [tsum_fintype] at hc
  rw [hc]

private lemma bdPairKernel_pow_succ_apply_singleton {L : ℕ} {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (a b c d : Fin (L + 1)) :
    ((bdPairKernel L θ ε) ^ (k + 1)) (a, b) {(c, d)} =
      ((bdKernel L θ ε ^ k) b {c}) * bdKernel L θ ε c {d} := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1 hε0 hε1
  have := isMarkovKernel_bdPairKernel (L := L) hθ0 hθ1 hε0 hε1
  induction k generalizing c d with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Kernel.one_def, Kernel.id_apply,
      bdPairKernel_apply_singleton]
    by_cases hbc : b = c
    · subst hbc; simp
    · simp [dirac_singleton_eq_zero hbc]
  | succ k ih =>
    have hpow : (bdPairKernel L θ ε ^ (k + 2) :
        Kernel (Fin (L + 1) × Fin (L + 1)) (Fin (L + 1) × Fin (L + 1))) =
        bdPairKernel L θ ε ∘ₖ (bdPairKernel L θ ε ^ (k + 1)) := by
      rw [show k + 2 = 1 + (k + 1) by omega, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_apply' _ _ _ (measurableSet_singleton (c, d)),
      lintegral_countable', tsum_fintype, Fintype.sum_prod_type]
    have hinner (u : Fin (L + 1)) :
        ∑ v : Fin (L + 1), bdPairKernel L θ ε (u, v) {(c, d)} *
            ((bdPairKernel L θ ε ^ (k + 1)) (a, b) {(u, v)}) =
          (bdKernel L θ ε ^ k) b {u} * bdKernel L θ ε u {c} * bdKernel L θ ε c {d} := by
      rw [Finset.sum_eq_single c
        (fun v _ hvc ↦ by simp [bdPairKernel_apply_singleton, dirac_singleton_eq_zero hvc])
        (fun hc ↦ absurd (Finset.mem_univ c) hc),
        bdPairKernel_apply_singleton, ih u c]
      simp; ac_rfl
    simp_rw [hinner, ← Finset.sum_mul]
    congr 1
    have hpow1 : (bdKernel L θ ε ^ (k + 1) : Kernel (Fin (L + 1)) (Fin (L + 1))) =
        bdKernel L θ ε ∘ₖ (bdKernel L θ ε ^ k) := by
      rw [show k + 1 = 1 + k by omega, Kernel.pow_add, pow_one]
    rw [hpow1, Kernel.comp_apply' _ _ _ (measurableSet_singleton c), lintegral_countable',
      tsum_fintype]
    exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

theorem exists_isDoeblinMinorized_bdPairKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n₁ : ℕ), 0 < n₁ ∧ ∃ (δ : ℝ), 0 < δ ∧
      ∃ (ν : Measure (Fin (L + 1) × Fin (L + 1))),
        IsProbabilityMeasure ν ∧ IsDoeblinMinorized ((bdPairKernel L θ ε) ^ n₁) δ ν := by
  classical
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  obtain ⟨n₀, hn₀, δ, hδ, ν₀, hν₀, hD⟩ :=
    exists_isDoeblinMinorized_bdKernel hL hθ0 (by linarith) hε0 hε1
  refine ⟨n₀ + 1, Nat.succ_pos n₀, δ, hδ, ν₀ ⊗ₘ bdKernel L θ ε, inferInstance, ?_⟩
  refine isDoeblinMinorized_iff.mpr ⟨hδ.le, inferInstance, fun ⟨a, b⟩ S _ ↦ ?_⟩
  have hsum (μ : Measure (Fin (L + 1) × Fin (L + 1))) :
      μ S = ∑ q ∈ Finset.univ.filter (· ∈ S), μ {q} := by
    have hU : S = ⋃ q ∈ Finset.univ.filter (· ∈ S), {q} := by ext q; simp
    conv_lhs => rw [hU]
    exact measure_biUnion_finset (fun q₁ _ q₂ _ h ↦ Set.disjoint_singleton.mpr h)
      fun q _ ↦ measurableSet_singleton q
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨c, d⟩ _ ↦ ?_
  rw [compProd_apply_singleton, bdPairKernel_pow_succ_apply_singleton hθ0.le (by linarith) hε0.le
    hε1.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hD.le_apply b (measurableSet_singleton c)) bot_le

theorem hasLaw_bdPair_of_isMarkovScheme {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    [IsMarkovKernel (bdPairKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q) :
    HasLaw (fun ω m ↦ (X (m + 1) ω, X (m + 2) ω))
      (markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε)) Q := by
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have := hX.isProbabilityMeasure
  let Y : ℕ → Ω → Fin (L + 1) × Fin (L + 1) := fun m ω ↦ (X (m + 1) ω, X (m + 2) ω)
  have hY_meas : ∀ m, AEMeasurable (Y m) Q := fun m ↦
    (hX.hasLaw_succ m).aemeasurable.prodMk (hX.hasLaw_succ (m + 1)).aemeasurable
  have hX_meas : ∀ m, AEMeasurable (fun ω ↦ X (m + 1) ω) Q := fun m ↦
    (hX.hasLaw_succ m).aemeasurable
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hY_meas]
  intro n w
  by_cases hmatch : ∀ i : Fin n, (w i.castSucc).2 = (w i.succ).1
  · let u : Fin (n + 2) → Fin (L + 1) :=
      Fin.snoc (fun i : Fin (n + 1) ↦ (w i).1) (w (Fin.last n)).2
    have hu_cast (i : Fin (n + 1)) : u i.castSucc = (w i).1 := Fin.snoc_castSucc _ _ i
    have hu_succ (i : Fin (n + 1)) : u i.succ = (w i).2 := by
      refine Fin.lastCases (by rw [Fin.succ_last]; exact Fin.snoc_last _ _) (fun k ↦ ?_) i
      rw [Fin.succ_castSucc, hu_cast k.succ, hmatch k]
    have hev : {ω | ∀ i : Fin (n + 1), Y i.val ω = w i} =
        {ω | ∀ j : Fin (n + 2), X (j.val + 1) ω = u j} := by
      ext ω; simp only [Set.mem_ofPred_eq]; constructor
      · intro h j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa only [Fin.val_last, u, Fin.snoc_last] using congrArg Prod.snd (h (Fin.last n))
        · simpa only [Fin.val_castSucc, hu_cast i] using congrArg Prod.fst (h i)
      · intro h i
        exact Prod.ext
          (by simpa only [Y, Fin.val_castSucc, hu_cast i] using h i.castSucc)
          (by simpa only [Y, Fin.val_succ, hu_succ i] using h i.succ)
    have hX_pref := (hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hX_meas).mp
      (isMarkovScheme_iff.mp hX) (n + 1) u
    rw [prefixLaw_singleton_eq_measure hY_meas, hev,
      ← prefixLaw_singleton_eq_measure hX_meas u, hX_pref,
      show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, hu_cast 0,
      Fin.prod_univ_succ, hu_cast 0, hu_succ 0, ← mul_assoc, ← compProd_apply_singleton]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hu_cast i.succ, hu_succ i.succ, bdPairKernel_apply_singleton, ← hmatch i]; simp
  · push Not at hmatch; obtain ⟨i, hi⟩ := hmatch
    have hempty : {ω | ∀ j : Fin (n + 1), Y j.val ω = w j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        hi ((congrArg Prod.snd (hω i.castSucc)).symm.trans (congrArg Prod.fst (hω i.succ)))
    rw [prefixLaw_singleton_eq_measure hY_meas, hempty, measure_empty]
    exact (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [bdPairKernel_apply_singleton, dirac_singleton_eq_zero hi, zero_mul]))).symm

/-- Centered interior jump score `1_{up} - θ 1_{jump}` on consecutive pairs `(X_i, X_{i+1})`. -/
def bdParamScore (L : ℕ) (θ : ℝ) (p : Fin (L + 1) × Fin (L + 1)) : ℝ :=
  if p.1.val ≠ 0 ∧ p.1.val ≠ L then
    (if p.2.val = p.1.val + 1 then 1 else 0) - θ * (if p.2 ≠ p.1 then 1 else 0)
  else 0

theorem bdParamScore_def (L : ℕ) (θ : ℝ) (p : Fin (L + 1) × Fin (L + 1)) :
    bdParamScore L θ p =
      if p.1.val ≠ 0 ∧ p.1.val ≠ L then
        (if p.2.val = p.1.val + 1 then 1 else 0) - θ * (if p.2 ≠ p.1 then 1 else 0)
      else 0 := by rfl

/-- Indicator of an interior non-self jump `p.1 ∉ {0, L} ∧ p.2 ≠ p.1` on consecutive pairs. -/
def bdJumpInd (L : ℕ) (p : Fin (L + 1) × Fin (L + 1)) : ℝ :=
  if p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2 ≠ p.1 then 1 else 0

theorem bdJumpInd_def (L : ℕ) (p : Fin (L + 1) × Fin (L + 1)) :
    bdJumpInd L p = if p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2 ≠ p.1 then 1 else 0 := by rfl

theorem abs_bdParamScore_le (L : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (p : Fin (L + 1) × Fin (L + 1)) : |bdParamScore L θ p| ≤ 2 := by
  dsimp only [bdParamScore]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem abs_bdJumpInd_le (L : ℕ) (p : Fin (L + 1) × Fin (L + 1)) : |bdJumpInd L p| ≤ 1 := by
  dsimp only [bdJumpInd]; split_ifs <;> norm_num

private lemma integralOp_bdPairKernel_eq {L : ℕ} {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : Fin (L + 1) × Fin (L + 1) → ℝ)
    (a b : Fin (L + 1)) :
    (bdPairKernel L θ ε).integralOp f (a, b) =
      (bdKernel L θ ε).integralOp (fun d ↦ f (b, d)) b := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1 hε0 hε1
  have := isMarkovKernel_bdPairKernel (L := L) hθ0 hθ1 hε0 hε1
  rw [Kernel.integralOp_apply, Kernel.integralOp_apply, integral_fintype .of_finite,
    integral_fintype .of_finite, Fintype.sum_prod_type]
  simp_rw [smul_eq_mul, Measure.real, bdPairKernel_apply_singleton]
  rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [dirac_singleton_eq_zero hcb.symm])
    (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

private lemma integral_bdPairMeasure_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : Fin (L + 1) × Fin (L + 1) → ℝ) :
    ∫ p, f p ∂(bdPi L θ ⊗ₘ bdKernel L θ ε) =
      ∑ b : Fin (L + 1), (bdPi L θ).real {b} *
        (bdKernel L θ ε).integralOp (fun d ↦ f (b, d)) b := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 (by linarith) hε0 hε1
  have := isProbabilityMeasure_bdPi hL hθ0 hθ1
  rw [integral_fintype .of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Kernel.integralOp_apply, integral_fintype .of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [smul_eq_mul, Measure.real, compProd_apply_singleton, ENNReal.toReal_mul]; ring

theorem integralOp_bdPairKernel_bdParamScore {L : ℕ} {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (p : Fin (L + 1) × Fin (L + 1)) :
    (bdPairKernel L θ ε).integralOp (bdParamScore L θ) p = 0 := by
  rcases p with ⟨a, b⟩
  rw [integralOp_bdPairKernel_eq hθ0 hθ1 hε0 hε1]
  by_cases hb : b.val ≠ 0 ∧ b.val ≠ L
  · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb.1
    have hbL : b.val ≤ L - 1 := by have := b.isLt; omega
    rw [bdKernel_integralOp_interior hθ0 hθ1 hε0 hε1 _ hb1 hbL]
    dsimp only [bdParamScore]
    have hdn : (⟨b.val - 1, by omega⟩ : Fin (L + 1)) ≠ b :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hup : (⟨b.val + 1, by omega⟩ : Fin (L + 1)) ≠ b :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [hb.1, hb.2, hdn, hup]
    ring
  · have hzero : (fun d ↦ bdParamScore L θ (b, d)) = 0 := by
      ext d; dsimp only [bdParamScore, Pi.zero_apply]; exact ite_eq_right hb
    rw [hzero, Kernel.integralOp_zero, Pi.zero_apply]

theorem integral_bdParamScore_eq_zero {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∫ p, bdParamScore L θ p ∂(bdPi L θ ⊗ₘ bdKernel L θ ε) = 0 := by
  rw [integral_bdPairMeasure_eq hL hθ0 hθ1 hε0 hε1]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [← integralOp_bdPairKernel_eq hθ0 (by linarith) hε0 hε1 (bdParamScore L θ) b b,
    integralOp_bdPairKernel_bdParamScore hθ0 (by linarith) hε0 hε1 (b, b), mul_zero]

private lemma sum_interior_bdPi_real {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) :
    ∑ b : Fin (L + 1), (if b.val ≠ 0 ∧ b.val ≠ L then (bdPi L θ).real {b} else 0) =
      1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L} := by
  have := isProbabilityMeasure_bdPi hL hθ0 hθ1
  have htot : ∑ b : Fin (L + 1), (bdPi L θ).real {b} = 1 := by
    calc ∑ b : Fin (L + 1), (bdPi L θ).real {b}
        = ∑ b : Fin (L + 1), (bdPi L θ).real {b} * 1 := by simp
      _ = ∫ _ : Fin (L + 1), (1 : ℝ) ∂(bdPi L θ) :=
          (integral_fintype (μ := bdPi L θ) .of_finite).symm
      _ = 1 := by simp [probReal_univ]
  have hne : (0 : Fin (L + 1)) ≠ Fin.last L :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have heq (b : Fin (L + 1)) : (bdPi L θ).real {b} =
      (if b = 0 then (bdPi L θ).real {0} else 0) +
        (if b = Fin.last L then (bdPi L θ).real {Fin.last L} else 0) +
        (if b.val ≠ 0 ∧ b.val ≠ L then (bdPi L θ).real {b} else 0) := by
    by_cases h0 : b = 0
    · subst h0; simp [hne]
    · by_cases hLa : b = Fin.last L
      · subst hLa; simp [hne.symm]
      · have hb0 : b.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
        have hbL : b.val ≠ L := fun hv ↦ hLa (Fin.ext (by simpa using hv))
        simp [h0, hLa, hb0, hbL]
  have hsplit : ∑ b : Fin (L + 1), (bdPi L θ).real {b} =
      (bdPi L θ).real {0} + (bdPi L θ).real {Fin.last L} +
        ∑ b : Fin (L + 1), (if b.val ≠ 0 ∧ b.val ≠ L then (bdPi L θ).real {b} else 0) := by
    rw [Finset.sum_congr rfl fun b _ ↦ heq b, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

theorem integral_bdParamScore_sq_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∫ p, bdParamScore L θ p ^ 2 ∂(bdPi L θ ⊗ₘ bdKernel L θ ε) =
      (1 - ε) * θ * (1 - θ) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 (by linarith) hε0 hε1
  rw [integral_bdPairMeasure_eq hL hθ0 hθ1 hε0 hε1]
  have hterm (b : Fin (L + 1)) :
      (bdPi L θ).real {b} * (bdKernel L θ ε).integralOp (fun d ↦ bdParamScore L θ (b, d) ^ 2) b =
        (1 - ε) * θ * (1 - θ) *
          (if b.val ≠ 0 ∧ b.val ≠ L then (bdPi L θ).real {b} else 0) := by
    by_cases hb : b.val ≠ 0 ∧ b.val ≠ L
    · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb.1
      have hbL : b.val ≤ L - 1 := by have := b.isLt; omega
      rw [ite_eq_left hb, bdKernel_integralOp_interior hθ0 (by linarith) hε0 hε1
        (fun d ↦ bdParamScore L θ (b, d) ^ 2) hb1 hbL]
      dsimp only [bdParamScore]
      have hdn : (⟨b.val - 1, by omega⟩ : Fin (L + 1)) ≠ b :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hup : (⟨b.val + 1, by omega⟩ : Fin (L + 1)) ≠ b :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [hb.1, hb.2, hdn, hup]; ring
    · rw [ite_eq_right hb, mul_zero]
      have h0 : (fun d ↦ bdParamScore L θ (b, d) ^ 2) = 0 := by
        ext d; dsimp only [bdParamScore, Pi.zero_apply]; rw [ite_eq_right hb, zero_pow two_ne_zero]
      rw [h0, Kernel.integralOp_zero, Pi.zero_apply, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum, sum_interior_bdPi_real hL hθ0 hθ1]

private lemma asymptoticVariance_bdPairKernel_bdParamScore {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (bdPairKernel L θ ε).asymptoticVariance (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdParamScore L θ) =
      (1 - ε) * θ * (1 - θ) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isMarkovKernel_bdPairKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  obtain ⟨n₁, hn₁, δ, hδ, ν, hν, hD⟩ :=
    exists_isDoeblinMinorized_bdPairKernel hL hθ0 hθ1 hε0 hε1
  have hinv := invariant_bdPairKernel hL hθ0.le hθ1 hε0.le hε1.le
  have hmeas : Measurable (bdParamScore L θ) := measurable_of_countable _
  have hbdd := abs_bdParamScore_le L hθ0.le (by linarith)
  have hmean := integral_bdParamScore_eq_zero hL hθ0.le hθ1 hε0.le hε1.le
  have hpow_zero (m : ℕ) (p : Fin (L + 1) × Fin (L + 1)) :
      ((bdPairKernel L θ ε) ^ (m + 1)).integralOp (bdParamScore L θ) p = 0 := by
    induction m generalizing p with
    | zero =>
      rw [pow_one]
      exact integralOp_bdPairKernel_bdParamScore hθ0.le (by linarith) hε0.le hε1.le p
    | succ m ih =>
      rw [Kernel.integralOp_pow_succ (bdPairKernel L θ ε) hmeas hbdd (m + 1) p,
        show ((bdPairKernel L θ ε) ^ (m + 1)).integralOp (bdParamScore L θ) = 0 from funext ih,
        Kernel.integralOp_zero, Pi.zero_apply]
  have hpois_fun : (bdPairKernel L θ ε).poissonSolution (bdPi L θ ⊗ₘ bdKernel L θ ε)
      (bdParamScore L θ) = bdParamScore L θ := funext fun p ↦ by
    rw [Kernel.poissonSolution_apply,
      (Kernel.summable_integralOp_pow_sub_integral hD hn₁ hδ hinv hmeas hbdd p).tsum_eq_zero_add]
    simp_rw [hmean, sub_zero]
    rw [Kernel.integralOp_pow_zero _ hmeas p]
    simp_rw [hpow_zero _ p, tsum_zero, add_zero]
  rw [Kernel.asymptoticVariance_eq_sub hD hn₁ hδ hinv hmeas hbdd, hpois_fun]
  have hPg : ∀ p, (bdPairKernel L θ ε).integralOp (bdParamScore L θ) p = 0 :=
    integralOp_bdPairKernel_bdParamScore hθ0.le (by linarith) hε0.le hε1.le
  simp_rw [hPg, zero_pow two_ne_zero, integral_zero, sub_zero]
  exact integral_bdParamScore_sq_eq hL hθ0.le hθ1 hε0.le hε1.le

theorem integral_bdJumpInd_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∫ p, bdJumpInd L p ∂(bdPi L θ ⊗ₘ bdKernel L θ ε) =
      (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 (by linarith) hε0 hε1
  rw [integral_bdPairMeasure_eq hL hθ0 hθ1 hε0 hε1]
  have hterm (b : Fin (L + 1)) :
      (bdPi L θ).real {b} * (bdKernel L θ ε).integralOp (fun d ↦ bdJumpInd L (b, d)) b =
        (1 - ε) * (if b.val ≠ 0 ∧ b.val ≠ L then (bdPi L θ).real {b} else 0) := by
    by_cases hb : b.val ≠ 0 ∧ b.val ≠ L
    · have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb.1
      have hbL : b.val ≤ L - 1 := by have := b.isLt; omega
      rw [ite_eq_left hb, bdKernel_integralOp_interior hθ0 (by linarith) hε0 hε1
        (fun d ↦ bdJumpInd L (b, d)) hb1 hbL]
      dsimp only [bdJumpInd]
      have hdn : (⟨b.val - 1, by omega⟩ : Fin (L + 1)) ≠ b :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hup : (⟨b.val + 1, by omega⟩ : Fin (L + 1)) ≠ b :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [hb.1, hb.2, hdn, hup]; ring
    · rw [ite_eq_right hb, mul_zero]
      have h0 : (fun d ↦ bdJumpInd L (b, d)) = 0 := by
        ext d; dsimp only [bdJumpInd, Pi.zero_apply]; exact ite_eq_right fun h ↦ hb ⟨h.1, h.2.1⟩
      rw [h0, Kernel.integralOp_zero, Pi.zero_apply, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum, sum_interior_bdPi_real hL hθ0 hθ1]

end PairChain

/-! ### 4. Proposition 4.4 (`prop:birth-death-MSE-parameter`) -/

section Proposition4_4

private lemma sum_Ico_one_eq_sum_range_pred {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 n, f i = ∑ m ∈ Finset.range (n - 1), f (m + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hi; omega))
    (fun a ha b hb hab ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by
      have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
    (fun i hi ↦ by simp only [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel hi.1])

theorem bdJumpCount_cast_eq_sum {L : ℕ} {Ω : Type*} (X : ℕ → Ω → Fin (L + 1)) (n : ℕ)
    (ω : Ω) :
    (bdJumpCount L X n ω : ℝ) =
      ∑ m ∈ Finset.range (n - 1), bdJumpInd L (X (m + 1) ω, X (m + 2) ω) := by
  rw [bdJumpCount_def, Finset.card_filter, Nat.cast_sum, sum_Ico_one_eq_sum_range_pred]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [bdJumpInd]; split_ifs <;> simp

theorem sum_bdParamScore_eq {L : ℕ} (θ : ℝ) {Ω : Type*} (X : ℕ → Ω → Fin (L + 1))
    (n : ℕ) (ω : Ω) :
    ∑ m ∈ Finset.range (n - 1), bdParamScore L θ (X (m + 1) ω, X (m + 2) ω) =
      (bdUpJumpCount L X n ω : ℝ) - θ * (bdJumpCount L X n ω : ℝ) := by
  rw [bdUpJumpCount_def, bdJumpCount_def, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
    Nat.cast_sum, sum_Ico_one_eq_sum_range_pred, sum_Ico_one_eq_sum_range_pred, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [bdParamScore]
  by_cases hm : (X (m + 1) ω).val ≠ 0 ∧ (X (m + 1) ω).val ≠ L
  · rw [ite_eq_left hm]
    by_cases hup : (X (m + 2) ω).val = (X (m + 1) ω).val + 1
    · have hne : X (m + 2) ω ≠ X (m + 1) ω := fun h ↦ by have := congrArg Fin.val h; omega
      simp [hm.1, hm.2, hup, hne]
    · by_cases hne : X (m + 2) ω ≠ X (m + 1) ω <;> simp [hm.1, hm.2, hup, hne]
  · rcases not_and_or.mp hm with h0 | hL
    · have h0' : (X (m + 1) ω).val = 0 := not_ne_iff.mp h0
      simp [Fin.val_eq_zero_iff.mp h0']
    · have hL' : (X (m + 1) ω).val = L := not_ne_iff.mp hL
      simp [hL']

private lemma tendsto_measureReal_s_den_sub_ge {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) [IsMarkovKernel (bdKernel L θ ε)]
    [IsMarkovKernel (bdPairKernel L θ ε)] [IsProbabilityMeasure (bdPi L θ)]
    {η : ℝ} (hη : 0 < η) :
    let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
    let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
    let c := (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
    Tendsto (fun n : ℕ ↦ Q_pair.real
      {y | η ≤ |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c|})
      atTop (𝓝 0) := by
  intro μ_pair Q_pair c
  obtain ⟨n₁, hn₁, δ, hδ, ν, hν, hD⟩ :=
    exists_isDoeblinMinorized_bdPairKernel hL hθ0 hθ1 hε0 hε1
  have hinv := invariant_bdPairKernel hL hθ0.le hθ1 hε0.le hε1.le
  have hlln := Kernel.tendsto_integral_abs_cesaro_of_isDoeblinMinorized (μ₀ := μ_pair) hD hn₁ hδ
    hinv (measurable_of_countable (bdJumpInd L)) (abs_bdJumpInd_le L)
  rw [integral_bdJumpInd_eq hL hθ0.le hθ1 hε0.le hε1.le] at hlln
  have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop, Q_pair.real
      {y | η ≤ |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c|} ≤
      (η / 2)⁻¹ * ∫ y, |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c| ∂Q_pair := by
    filter_upwards [(tendsto_order.mp hinv0).2 (η / 2) (half_pos hη), eventually_ge_atTop 1]
      with n hn_inv hn1
    let g : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦
      |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c|
    have hg_meas : Measurable g :=
      ((measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        (measurable_of_countable (bdJumpInd L)).comp (measurable_pi_apply m))).sub
        measurable_const).norm
    have hg_int : Integrable g Q_pair := Integrable.of_bound hg_meas.aestronglyMeasurable
      (1 + |c|) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hsum : |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
          calc (n : ℝ)⁻¹ * |∑ m ∈ Finset.range n, bdJumpInd L (y m)|
              ≤ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, |bdJumpInd L (y m)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnR.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun _ _ ↦ abs_bdJumpInd_le L _) (inv_nonneg.mpr hnR.le)
            _ = 1 := by simp [hnR.ne']
        exact (abs_sub _ _).trans (add_le_add hsum le_rfl))
    have hsub : {y | η ≤ |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c|} ⊆
        {y | η / 2 ≤ g y} := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have hdiff : |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c -
          ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c)| ≤ (n : ℝ)⁻¹ := by
        have hstep : ∑ m ∈ Finset.range n, bdJumpInd L (y m) =
            (∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m)) + bdJumpInd L (y (n - 1)) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp [Finset.sum_range_succ]
        rw [hstep, show (n : ℝ)⁻¹ * ((∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m)) +
            bdJumpInd L (y (n - 1))) - c -
            ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c) =
            (n : ℝ)⁻¹ * bdJumpInd L (y (n - 1)) by ring,
          abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg n)) (abs_bdJumpInd_le L _)
      have hle : |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c| -
          |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c| ≤
          |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c -
            ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) - c)| :=
        (abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _)
      dsimp only [g]; linarith
    have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) hg_int (η / 2)
    have hmk' : Q_pair.real {y | η / 2 ≤ g y} ≤ (η / 2)⁻¹ * ∫ y, g y ∂Q_pair := by
      rw [inv_mul_eq_div, le_div_iff₀' (half_pos hη)]; exact hmk
    exact (measureReal_mono hsub).trans hmk'
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (by simpa only [mul_zero] using hlln.const_mul (η / 2)⁻¹)

private lemma tendstoInDistribution_sqrt_inv_mul_bdParamScore_div {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    [IsMarkovKernel (bdKernel L θ ε)] [IsMarkovKernel (bdPairKernel L θ ε)]
    [IsProbabilityMeasure (bdPi L θ)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ⟨θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})),
        bdParamAsympVar_nonneg hL hθ0 hθ1 hε1⟩) P') :
    let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
    let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
    let X_num : ℕ → (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun n y ↦
      ((n : ℝ)⁻¹).sqrt * ∑ m ∈ Finset.range (n - 1), bdParamScore L θ (y m)
    let s_den : ℕ → (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun n y ↦
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m)
    TendstoInDistribution (fun n y ↦ X_num n y / s_den n y) atTop Z (fun _ ↦ Q_pair) P' := by
  intro μ_pair Q_pair X_num s_den
  obtain ⟨n₁, hn₁, δ, hδ, ν, hν, hD⟩ :=
    exists_isDoeblinMinorized_bdPairKernel hL hθ0 hθ1 hε0 hε1
  have hinv := invariant_bdPairKernel hL hθ0.le hθ1 hε0.le hε1.le
  have hmean := integral_bdParamScore_eq_zero hL hθ0.le hθ1 hε0.le hε1.le
  have hvar := asymptoticVariance_bdPairKernel_bdParamScore hL hθ0 hθ1 hε0 hε1
  set v_num : ℝ := (bdPairKernel L θ ε).asymptoticVariance μ_pair (bdParamScore L θ)
  have hv_num_nn : 0 ≤ v_num :=
    (bdPairKernel L θ ε).asymptoticVariance_nonneg μ_pair (bdParamScore L θ)
  let v_nn : ℝ≥0 := ⟨v_num, hv_num_nn⟩
  have hclt0 := Kernel.tendstoInDistribution_cesaro_of_isDoeblinMinorized (μ₀ := μ_pair) hD hn₁ hδ
    hinv (measurable_of_countable (bdParamScore L θ)) (abs_bdParamScore_le L hθ0.le (by linarith))
    (Ω' := ℝ) (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 v_nn) ProbabilityTheory.HasLaw.id
  have hX_meas (n : ℕ) : Measurable (X_num n) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      (measurable_of_countable (bdParamScore L θ)).comp (measurable_pi_apply m))
  have hs_meas (n : ℕ) : Measurable (s_den n) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      (measurable_of_countable (bdJumpInd L)).comp (measurable_pi_apply m))
  have hsqrt0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹).sqrt * 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const (2 : ℝ)
  have hclt_num : TendstoInDistribution X_num atTop (id : ℝ → ℝ)
      (fun _ ↦ Q_pair) (gaussianReal 0 v_nn) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt0
      (fun n ↦ (hX_meas n).aemeasurable) fun η hη ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hsqrt0).2 η hη, eventually_ge_atTop 1] with n hn_lt hn1
    have hempty : {y : ℕ → Fin (L + 1) × Fin (L + 1) | η ≤ dist (X_num n y)
        (((n : ℝ)⁻¹).sqrt * ∑ m ∈ Finset.range n,
          (bdParamScore L θ (y m) - ∫ z, bdParamScore L θ z ∂μ_pair))} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
      simp only [Set.mem_ofPred_eq, μ_pair, hmean, sub_zero, X_num, Real.dist_eq, ← mul_sub] at hy
      have hstep : ∑ m ∈ Finset.range n, bdParamScore L θ (y m) =
          (∑ m ∈ Finset.range (n - 1), bdParamScore L θ (y m)) +
            bdParamScore L θ (y (n - 1)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [Finset.sum_range_succ]
      rw [hstep, show (∑ m ∈ Finset.range (n - 1), bdParamScore L θ (y m)) -
          ((∑ m ∈ Finset.range (n - 1), bdParamScore L θ (y m)) +
            bdParamScore L θ (y (n - 1))) = -bdParamScore L θ (y (n - 1)) by ring,
        abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at hy
      exact not_lt_of_ge hy ((mul_le_mul_of_nonneg_left
        (abs_bdParamScore_le L hθ0.le (by linarith) _) (Real.sqrt_nonneg _)).trans_lt hn_lt)
    rw [hempty, measureReal_empty]
  set c : ℝ := (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (one_sub_bdPi_boundary_pos hL hθ0 hθ1)
  have hdiv := hclt_num.div_of_tendsto_measure_abs_sub_ge hc_pos.ne'
    (fun n ↦ (hs_meas n).aemeasurable)
    (fun _ hη ↦ tendsto_measureReal_s_den_sub_ge hL hθ0 hθ1 hε0 hε1 hη)
  have hZc_law : HasLaw (fun z : ℝ ↦ z / c)
      (gaussianReal 0 ⟨θ * (1 - θ) /
        ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})),
        bdParamAsympVar_nonneg hL hθ0 hθ1 hε1⟩)
      (gaussianReal 0 v_nn) := by
    have h0 := ProbabilityTheory.gaussianReal_div_const
      (HasLaw.id (μ := gaussianReal 0 v_nn)) c
    have hv_eq : v_nn / NNReal.mk (c ^ 2) (sq_nonneg c) =
        ⟨θ * (1 - θ) /
          ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})),
          bdParamAsympVar_nonneg hL hθ0 hθ1 hε1⟩ := by
      apply NNReal.coe_injective
      rw [NNReal.coe_div, NNReal.coe_mk]
      change v_num / c ^ 2 =
        θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}))
      rw [hvar]; dsimp only [c]
      field_simp [(sub_pos.mpr hε1).ne', (one_sub_bdPi_boundary_pos hL hθ0 hθ1).ne']
    rw [zero_div, hv_eq] at h0
    exact h0
  refine ⟨hdiv.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hlim_eq : (⟨(gaussianReal 0 v_nn).map (fun z : ℝ ↦ z / c),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZc_law.map_eq.trans hZ.map_eq.symm)
  exact hlim_eq ▸ hdiv.tendsto

/-- **Proposition 4.4 (`prop:birth-death-MSE-parameter`, exact finite-`L` CLT)**: under
stationary `IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q` (`2 ≤ L`, `0 < θ < 1 / 2`,
`0 < ε < 1`), `√n (\hat{\theta}_n - θ)` converges in distribution to
`𝓝(0, θ(1 - θ) / ((1 - ε)(1 - π(0) - π(L))))`. -/
theorem prop_4_4_birth_death_parameter_exact {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ⟨θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})),
        bdParamAsympVar_nonneg hL hθ0 hθ1 hε1⟩) P') :
    @TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ Ω) (fun _ ↦ inferInstance) inferInstance inferInstance
      inferInstance inferInstance
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ))
      atTop Z (fun _ ↦ Q) (fun _ ↦ @IsMarkovScheme.isProbabilityMeasure _ _ _ _ _ _ _ _ _
        (isProbabilityMeasure_bdPi hL hθ0.le hθ1) hX) P' inferInstance := by
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have := isMarkovKernel_bdPairKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have hQ : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  let μ_pair := bdPi L θ ⊗ₘ bdKernel L θ ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ ε)
  let X_num : ℕ → (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun n y ↦
    ((n : ℝ)⁻¹).sqrt * ∑ m ∈ Finset.range (n - 1), bdParamScore L θ (y m)
  let s_den : ℕ → (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun n y ↦
    (n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m)
  have hpair_div := tendstoInDistribution_sqrt_inv_mul_bdParamScore_div hL hθ0 hθ1 hε0 hε1 hZ
  let Y : Ω → ℕ → Fin (L + 1) × Fin (L + 1) := fun ω m ↦ (X (m + 1) ω, X (m + 2) ω)
  have hY : HasLaw Y Q_pair Q := hasLaw_bdPair_of_isMarkovScheme hL hθ0 hθ1 hX
  have hX_meas (n : ℕ) : Measurable (X_num n) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      (measurable_of_countable (bdParamScore L θ)).comp (measurable_pi_apply m))
  have hs_meas (n : ℕ) : Measurable (s_den n) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
      (measurable_of_countable (bdJumpInd L)).comp (measurable_pi_apply m))
  have hQ_div : TendstoInDistribution (fun n ω ↦ X_num n (Y ω) / s_den n (Y ω)) atTop Z
      (fun _ ↦ Q) P' := by
    refine ⟨fun n ↦ ((hX_meas n).div (hs_meas n)).aemeasurable.comp_aemeasurable hY.aemeasurable,
      hZ.aemeasurable, ?_⟩
    have hcongr (n : ℕ) : (⟨Q.map (fun ω ↦ X_num n (Y ω) / s_den n (Y ω)), inferInstance⟩ :
        ProbabilityMeasure ℝ) =
        ⟨Q_pair.map (fun y ↦ X_num n y / s_den n y), inferInstance⟩ := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      simp only [ProbabilityMeasure.coe_mk]
      rw [← hY.map_eq]
      exact (AEMeasurable.map_map_of_aemeasurable
        ((hX_meas n).div (hs_meas n)).aemeasurable hY.aemeasurable).symm
    exact hpair_div.tendsto.congr fun n ↦ (hcongr n).symm
  have h_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ)) Q := by
    have hU : AEMeasurable (fun ω ↦ (bdUpJumpCount L X n ω : ℝ)) Q := by
      have heq : (fun ω ↦ (bdUpJumpCount L X n ω : ℝ)) = ∑ i ∈ Finset.Ico 1 n, fun ω ↦
          if (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ (X (i + 1) ω).val = (X i ω).val + 1 then
            (1 : ℝ) else 0 := by
        ext ω
        simp only [bdUpJumpCount_def, Finset.card_filter, Nat.cast_sum, Finset.sum_apply,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [heq]; refine Finset.aemeasurable_sum _ fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hXi : AEMeasurable (X i) Q := by
        simpa only [Nat.sub_add_cancel hi1] using (hX.hasLaw_succ (i - 1)).aemeasurable
      exact (measurable_of_countable (fun p : Fin (L + 1) × Fin (L + 1) ↦
          if p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2.val = p.1.val + 1 then (1 : ℝ) else 0
        )).comp_aemeasurable (hXi.prodMk (hX.hasLaw_succ i).aemeasurable)
    have hN : AEMeasurable (fun ω ↦ (bdJumpCount L X n ω : ℝ)) Q := by
      rw [show (fun ω ↦ (bdJumpCount L X n ω : ℝ)) = ∑ m ∈ Finset.range (n - 1), fun ω ↦
          bdJumpInd L (Y ω m) by
        ext ω; simp only [Finset.sum_apply]; exact bdJumpCount_cast_eq_sum X n ω]
      exact Finset.aemeasurable_sum _ fun m _ ↦
        ((measurable_of_countable (bdJumpInd L)).comp
          (measurable_pi_apply m :
            Measurable (fun y : ℕ → Fin (L + 1) × Fin (L + 1) ↦ y m))).comp_aemeasurable
          hY.aemeasurable
    exact aemeasurable_const.mul ((hU.div hN).sub aemeasurable_const)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ_div h_aem fun η hη ↦ ?_
  set c : ℝ := (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (one_sub_bdPi_boundary_pos hL hθ0 hθ1)
  have hden0 : Tendsto (fun n : ℕ ↦ Q.real {ω | c / 2 ≤ |s_den n (Y ω) - c|}) atTop (𝓝 0) := by
    refine (tendsto_measureReal_s_den_sub_ge hL hθ0 hθ1 hε0 hε1 (half_pos hc_pos)).congr
      fun n ↦ ?_
    have hS : MeasurableSet {x : ℝ | c / 2 ≤ |x - c|} :=
      measurableSet_le measurable_const (measurable_id.sub measurable_const).norm
    have hev : {y : ℕ → Fin (L + 1) × Fin (L + 1) |
        c / 2 ≤ |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range (n - 1), bdJumpInd L (y m) -
          (1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})|} =
        s_den n ⁻¹' {x : ℝ | c / 2 ≤ |x - c|} := rfl
    have hQpair : Q.map Y = markovChainLaw (bdPi L θ ⊗ₘ bdKernel L θ ε) (bdPairKernel L θ ε) :=
      hY.map_eq
    rw [hev, ← hQpair, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hY.aemeasurable ((hs_meas n) hS)]
    rfl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hden0
  filter_upwards [eventually_ge_atTop 1] with n hn1
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hs_ne : s_den n (Y ω) ≠ 0 := by
    intro h0; rw [h0, zero_sub, abs_neg, abs_of_pos hc_pos] at hlt; linarith
  have hN_ne : (bdJumpCount L X n ω : ℝ) ≠ 0 := by
    intro h0; apply hs_ne; dsimp only [s_den, Y]
    rw [← bdJumpCount_cast_eq_sum X n ω, h0, mul_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have heq : Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ) =
      X_num n (Y ω) / s_den n (Y ω) := by
    dsimp only [X_num, s_den, Y]
    rw [sum_bdParamScore_eq θ X n ω, ← bdJumpCount_cast_eq_sum X n ω, bdThetaHat_def,
      Real.sqrt_inv]
    field_simp [hN_ne, hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  rw [heq, dist_self] at hω; exact not_le_of_gt hη hω

/-- **Proposition 4.4 (`prop:birth-death-MSE-parameter`)**: for `0 < θ < 1 / 2` and `0 < ε < 1`,
there exists `sSq : ℕ → ℝ` such that for every `L ≥ 2` and stationary Markov scheme
`IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q`, `√n (\hat{\theta}_n - θ) →_d 𝓝(0, sSq L)`, and
`sSq L → 2 ρ / ((1 - ε)(1 + ρ)^3)` as `L → ∞`. -/
theorem prop_4_4_birth_death_parameter {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ sSq : ℕ → ℝ,
      (∀ (L : ℕ) (hL : 2 ≤ L), ∃ hs : 0 ≤ sSq L,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω}
          [IsMarkovKernel (bdKernel L θ ε)]
          (hX : IsMarkovScheme X (bdPi L θ) (bdKernel L θ ε) Q),
          ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
            {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0 ⟨sSq L, hs⟩) P' →
            @TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ Ω) (fun _ ↦ inferInstance) inferInstance
              inferInstance inferInstance inferInstance
              (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ))
              atTop Z (fun _ ↦ Q) (fun _ ↦ @IsMarkovScheme.isProbabilityMeasure _ _ _ _ _ _ _ _ _
                (isProbabilityMeasure_bdPi hL hθ0.le hθ1) hX)
              P' inferInstance) ∧
      Tendsto sSq atTop (𝓝 (2 * bdRho θ / ((1 - ε) * (1 + bdRho θ) ^ 3))) := by
  refine ⟨fun L ↦ θ * (1 - θ) /
      ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})), ?_,
    prop_4_4_asymptotic_var_tendsto hθ0 hθ1 hε1⟩
  intro L hL
  refine ⟨bdParamAsympVar_nonneg hL hθ0 hθ1 hε1, ?_⟩
  intro Ω _ X Q _ hX Ω' _ P' _ Z hZ
  exact prop_4_4_birth_death_parameter_exact hL hθ0 hθ1 hε0 hε1 hX hZ

end Proposition4_4

end Papers.arxiv_2610_04069

end
end
