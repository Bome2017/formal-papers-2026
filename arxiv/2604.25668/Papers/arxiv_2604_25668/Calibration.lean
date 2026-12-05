module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2604_25668.Defs
public import Papers.arxiv_2604_25668.ModelLaw
public import Papers.arxiv_2604_25668.KernelAnalysis
public import Mathlib.MeasureTheory.Measure.TightNormed
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Calibration, Tightness, and Level Control of the Multiscale Volatility Test

Establishes the Bernstein-type tail bound for weighted chi-squared sums (Laurent–Massart),
the centered weighted chi-squared process `centeredWeightedStat` together with its local and
increment sub-gamma tail bounds, tightness of `multiscaleDriftDiff` (`Ψ_n^1`) and
`multiscaleStatKnown` (`Ψ_n^2`) via explicit dyadic finite-net chaining, tightness of the
plug-in multiscale statistic `multiscaleStat`, uniform boundedness of critical values
`critValue`, and non-asymptotic level control of `multiscaleTest`.

## Main declarations

* `Papers.«arxiv-2604.25668».bernstein_chi_squared`,
  `Papers.«arxiv-2604.25668».bernstein_chi_squared_of_pos`: two-sided Bernstein tail bound for
  weighted sums of centered squared standard Gaussians.
* `Papers.«arxiv-2604.25668».centeredWeightedStat`,
  `Papers.«arxiv-2604.25668».tail_centeredWeightedStat_of_le`,
  `Papers.«arxiv-2604.25668».tail_centeredWeightedStat_sub`,
  `Papers.«arxiv-2604.25668».tail_centeredWeightedStat_sub_of_pos`: centered weighted process
  and tail bounds `(i)` and `(ii)`.
* `Papers.«arxiv-2604.25668».isTightMeasureSet_multiscaleDriftDiff`,
  `Papers.«arxiv-2604.25668».isTightMeasureSet_multiscaleStatKnown`: tightness of `Ψ_n^1` and
  `Ψ_n^2`.
* `Papers.«arxiv-2604.25668».thm_tightness`, `Papers.«arxiv-2604.25668».thm_tightness_paper`,
  `Papers.«arxiv-2604.25668».critValue_bdd`,
  `Papers.«arxiv-2604.25668».isRandomizedTest_multiscaleTest`,
  `Papers.«arxiv-2604.25668».multiscaleTest_level_le`: calibration tightness, critical-value
  boundedness, and uniform non-asymptotic level control.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Theorem 2.1 (`\label{thm:tightness}`, L270–279;
  `thm_tightness_paper` discharges the literal `x ≠ 1` hypothesis via continuity and compact
  support in `[-1, 1]`), quantile calibration and non-asymptotic level bound (L295–307),
  Remark 2.2 (L310–314), Lemma 4.4 (`lemma:Bernstein_chi_squared`, L491–500), and Calibration
  proofs (L506–622).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Lemma 4.4: Bernstein inequality for weighted chi-squared sums -/

private lemma hasTwoSidedSubGammaMGF_weighted_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ} (h_indep : iIndepFun Y P)
    (h_law : ∀ k, HasLaw (Y k) (chiSquaredMeasure 1) P) (a : Fin n → ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ k : Fin n, a k * (Y k ω - 1))
      (∑ k : Fin n, ‖a k‖₊ ^ 2 * 2) (Finset.univ.sup fun k : Fin n ↦ ‖a k‖₊ * 2) P := by
  have _ := h_indep.isProbabilityMeasure
  have hbase : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - (1 : ℝ)) 2 2 (chiSquaredMeasure 1) := by
    simpa using hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasTwoSidedSubGammaMGF (fun ω ↦ a k * (Y k ω - 1)) (‖a k‖₊ ^ 2 * 2) (‖a k‖₊ * 2) P := by
    intro k _
    have hk : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - (1 : ℝ)) 2 2 (P.map (Y k)) := by
      rwa [(h_law k).map_eq]
    exact (HasTwoSidedSubGammaMGF.of_map (h_law k).aemeasurable hk).const_mul (a k)
  have h_indep' : iIndepFun (fun k ω ↦ a k * (Y k ω - 1)) P :=
    h_indep.comp (fun k y ↦ a k * (y - 1)) fun _ ↦ by fun_prop
  exact HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep' hterm

/-- **Bernstein-type tail bound for weighted chi-squared sums** (Laurent–Massart): for
independent standard Gaussian variables `X_1, ..., X_n` (`n ≥ 1`) and nonzero weights
`a_1, ..., a_n`, setting `V = ∑ k, (a k)^2` and `M = max_k |a k|`, we have
`P(|∑ k, a k * (X_k^2 - 1)| ≥ 2 √(V x) + 2 M x) ≤ 2 exp (-x)` for all `x ≥ 0`. -/
theorem bernstein_chi_squared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (a : Fin n → ℝ) (ha : ∀ k, a k ≠ 0)
    (h_indep : iIndepFun X P) (h_law : ∀ k, HasLaw (X k) (gaussianReal 0 1) P)
    {x : ℝ} (hx : 0 ≤ x) :
    let V : ℝ := ∑ k : Fin n, (a k) ^ 2
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |a k|
    P.real {ω | 2 * √(V * x) + 2 * M * x ≤ |∑ k : Fin n, a k * ((X k ω) ^ 2 - 1)|} ≤
      2 * Real.exp (-x) := by
  intro V M; have _ := h_indep.isProbabilityMeasure
  let Y : Fin n → Ω → ℝ := fun k ω ↦ (X k ω) ^ 2
  have hsq_law : HasLaw (fun u : ℝ ↦ u ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_map_sq⟩
  have hsg := hasTwoSidedSubGammaMGF_weighted_chiSquared
    (h_indep.comp (fun _ (u : ℝ) ↦ u ^ 2) fun _ ↦ by fun_prop)
    (fun k ↦ hsq_law.comp (h_law k)) a
  let v : ℝ≥0 := ∑ k : Fin n, ‖a k‖₊ ^ 2 * 2
  let c : ℝ≥0 := Finset.univ.sup fun k : Fin n ↦ ‖a k‖₊ * 2
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity [nnNorm_pos.mpr (ha 0)])
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin n)))
  have hv_coe : (v : ℝ) = 2 * V := by
    dsimp [v, V]; push_cast; simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]; ring
  have hM_nn : 0 ≤ M := Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin n)) (abs_nonneg _)
  have hc_coe : (c : ℝ) = 2 * M := by
    refine le_antisymm ?_ ?_
    · rw [← Real.coe_toNNReal (2 * M) (mul_nonneg zero_le_two hM_nn), NNReal.coe_le_coe]
      refine Finset.sup_le fun k _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg zero_le_two hM_nn)]
      push_cast; rw [Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_univ k))
        zero_le_two
    · have hM : M ≤ (c : ℝ) / 2 := Finset.sup'_le _ _ fun k hk ↦ by
        rw [le_div_iff₀ zero_lt_two, ← Real.norm_eq_abs, ← coe_nnNorm]
        exact_mod_cast Finset.le_sup (f := fun k ↦ ‖a k‖₊ * 2) hk
      linarith
  have hq_eq : √(2 * (v : ℝ) * x) + (c : ℝ) * x = 2 * √(V * x) + 2 * M * x := by
    rw [hv_coe, hc_coe, show 2 * (2 * V) * x = 2 ^ 2 * (V * x) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have htail := hsg.measureReal_abs_ge_quantile_le (Or.inl hv_pos) hx
  change P.real {ω | √(2 * (v : ℝ) * x) + (c : ℝ) * x ≤ |∑ k : Fin n, a k * (Y k ω - 1)|} ≤
    2 * Real.exp (-x) at htail
  rwa [hq_eq] at htail

/-- Specialization of `bernstein_chi_squared` to strictly positive weights `a_1, ..., a_n > 0`. -/
theorem bernstein_chi_squared_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (h_indep : iIndepFun X P) (h_law : ∀ k, HasLaw (X k) (gaussianReal 0 1) P)
    {x : ℝ} (hx : 0 ≤ x) :
    let V : ℝ := ∑ k : Fin n, (a k) ^ 2
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |a k|
    P.real {ω | 2 * √(V * x) + 2 * M * x ≤ |∑ k : Fin n, a k * ((X k ω) ^ 2 - 1)|} ≤
      2 * Real.exp (-x) :=
  bernstein_chi_squared a (fun k ↦ (ha k).ne') h_indep h_law hx

/-! ### Centered weighted process `Y_n(t, h)` and properties `(i)` and `(ii)` -/

/-- Centered weighted chi-squared statistic
`Y_n(t, h) = (1 / √2) ∑_k λ_k(t, h) (n (ΔZ_k)^2 / cSq - 1)`. -/
def centeredWeightedStat (ψ : ℝ → ℝ) (n : ℕ) (cSq : ℝ) (p : ℝ × ℝ)
    (z : Fin (n + 1) → ℝ) : ℝ :=
  (1 / √2) * ∑ k : Fin n,
    lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * (discreteIncrement z k) ^ 2 / cSq - 1)

/-- Definitional unfolding of `centeredWeightedStat`. -/
lemma centeredWeightedStat_def (ψ : ℝ → ℝ) (n : ℕ) (cSq : ℝ) (p : ℝ × ℝ)
    (z : Fin (n + 1) → ℝ) :
    centeredWeightedStat ψ n cSq p z =
      (1 / √2) * ∑ k : Fin n,
        lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * (discreteIncrement z k) ^ 2 / cSq - 1) := (rfl)

private lemma localStat_eq_centeredWeightedStat_div (ψ : ℝ → ℝ) (n : ℕ) {cSq : ℝ}
    (hcSq : cSq ≠ 0) (p : ℝ × ℝ) (z : Fin (n + 1) → ℝ) :
    localStat ψ n p.1 p.2 cSq z = centeredWeightedStat ψ n cSq p z / bigLambda ψ n p.1 p.2 := by
  rw [localStat_def, centeredWeightedStat_def]
  by_cases hL : bigLambda ψ n p.1 p.2 = 0
  · simp [hL]
  · have hsum : ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
        ((n : ℝ) * (discreteIncrement z k) ^ 2 - cSq) =
        cSq * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
          ((n : ℝ) * (discreteIncrement z k) ^ 2 / cSq - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hcSq]
    rw [hsum]; field_simp [hcSq, hL]

private lemma hasTwoSidedSubGammaMGF_centeredWeightedStat_sum {n : ℕ} (z₀ : ℝ) {c : ℝ}
    (hc : c ≠ 0) (w : Fin n → ℝ) :
    HasTwoSidedSubGammaMGF
      (fun z ↦ ∑ k : Fin n, (w k / √2) * ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1))
      (∑ k : Fin n, ‖w k / √2‖₊ ^ 2 * 2)
      (Finset.univ.sup fun k : Fin n ↦ ‖w k / √2‖₊ * 2)
      (obsMeasure z₀ (fun _ ↦ c) n) :=
  hasTwoSidedSubGammaMGF_weighted_chiSquared
    (iIndepFun_scaledSqIncrement_const z₀ hc n) (hasLaw_scaledSqIncrement_const z₀ hc n)
    (fun k ↦ w k / √2)

/-- Property `(i)`: Bernstein tail bound for `centeredWeightedStat` at a single index
`p ∈ indexSet n (kernelScaleConst ψ)` with `0 < δ ≤ bigLambda ψ n p.1 p.2`. -/
theorem tail_centeredWeightedStat_of_le {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {z₀ c δ η : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hη : 0 ≤ η) {n : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ indexSet n (kernelScaleConst ψ)) (hpδ : δ ≤ bigLambda ψ n p.1 p.2) :
    (obsMeasure z₀ (fun _ ↦ c) n).real
        {z | bigLambda ψ n p.1 p.2 * corrTermAlt n η δ ≤ |centeredWeightedStat ψ n (c ^ 2) p z|} ≤
      2 * Real.exp (-η) := by
  have hLpos : 0 < bigLambda ψ n p.1 p.2 := bigLambda_pos_of_mem_indexSet hψ hp
  have hn : 1 ≤ n := (mem_indexSet_iff.mp hp).1
  let L := bigLambda ψ n p.1 p.2
  let w : Fin n → ℝ := fun k ↦ lambdaCoeff ψ n p.1 p.2 k / L
  have hsg := hasTwoSidedSubGammaMGF_centeredWeightedStat_sum z₀ hc.ne' w
  have hL2 : bigLambdaSq ψ n p.1 p.2 = L ^ 2 := by
    dsimp [L]; rw [bigLambda_def, Real.sq_sqrt (bigLambdaSq_nonneg _ _ _ _)]
  have hv_eq : ∑ k : Fin n, ‖w k / √2‖₊ ^ 2 * 2 = (1 : ℝ≥0) := by
    ext; push_cast; simp_rw [Real.norm_eq_abs, sq_abs, w, div_pow, Real.sq_sqrt zero_le_two]
    calc ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k) ^ 2 / L ^ 2 / 2 * 2
        = (∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k) ^ 2) / L ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 1 := by rw [← bigLambdaSq_def, hL2, div_self (pow_ne_zero 2 hLpos.ne')]
  have hden_pos : 0 < max (1 : ℝ) (√(n : ℝ) * δ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_bd : ℝ≥0 := (√2 / max 1 (√(n : ℝ) * δ)).toNNReal
  have hc_le : (Finset.univ.sup fun k : Fin n ↦ ‖w k / √2‖₊ * 2) ≤ c_bd := by
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
    have hlam_abs : |lambdaCoeff ψ n p.1 p.2 k| ≤ L := by
      dsimp [L]; rw [← Real.sqrt_sq_eq_abs, bigLambda_def, bigLambdaSq_def]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
    have hnd_pos : 0 < √(n : ℝ) * δ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hδ
    have hratio2 : |lambdaCoeff ψ n p.1 p.2 k| / L ≤ 1 / (√(n : ℝ) * δ) := by
      rw [div_le_div_iff₀ hLpos hnd_pos, one_mul]
      calc |lambdaCoeff ψ n p.1 p.2 k| * (√(n : ℝ) * δ)
          ≤ (1 / √(n : ℝ)) * (√(n : ℝ) * δ) := mul_le_mul_of_nonneg_right
            (abs_lambdaCoeff_le hψ.continuous.measurable hψ.abs_le_one hn p.1 p.2 k) hnd_pos.le
        _ ≤ L := by field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']; exact hpδ
    have hratio : |lambdaCoeff ψ n p.1 p.2 k| / L ≤ 1 / max 1 (√(n : ℝ) * δ) := by
      rw [le_div_iff₀ hden_pos, mul_max_of_nonneg _ _ (by positivity)]
      exact max_le (by simpa using (div_le_one hLpos).mpr hlam_abs)
        ((le_div_iff₀ hnd_pos).mp hratio2)
    have hwk : |w k / √2| * 2 = √2 * (|lambdaCoeff ψ n p.1 p.2 k| / L) := by
      dsimp [w, L]; rw [abs_div, abs_div, abs_of_pos hLpos,
        abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
      field_simp [hLpos.ne']; rw [Real.sq_sqrt zero_le_two]
    exact hwk.trans_le
      ((mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg 2)).trans_eq (mul_one_div _ _))
  have htail := (hsg.mono (le_of_eq hv_eq) hc_le).measureReal_abs_ge_quantile_le (Or.inl one_pos) hη
  have hset_eq : {z | L * corrTermAlt n η δ ≤ |centeredWeightedStat ψ n (c ^ 2) p z|} =
      {z | √(2 * ((1 : ℝ≥0) : ℝ) * η) + (c_bd : ℝ) * η ≤
        |∑ k : Fin n, (w k / √2) * ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1)|} := by
    ext z; simp only [Set.mem_ofPred_eq]
    have hsum_eq : ∑ k : Fin n, (w k / √2) * ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1) =
        centeredWeightedStat ψ n (c ^ 2) p z / L := by
      rw [centeredWeightedStat_def, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
    have hq_eq : √(2 * ((1 : ℝ≥0) : ℝ) * η) + (c_bd : ℝ) * η = corrTermAlt n η δ := by
      rw [NNReal.coe_one, mul_one, Real.coe_toNNReal _ (by positivity), corrTermAlt_def]
      congr 1; ring
    rw [hsum_eq, hq_eq, abs_div, abs_of_pos hLpos, le_div_iff₀ hLpos, mul_comm L]
  rwa [hset_eq]

private lemma hasTwoSidedSubGammaMGF_centeredWeightedStat_sub (ψ : ℝ → ℝ) (z₀ : ℝ) {c : ℝ}
    (hc : c ≠ 0) (n : ℕ) (p q : ℝ × ℝ) :
    HasTwoSidedSubGammaMGF
      (fun z ↦ centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q z)
      (‖semimetric ψ n p q‖₊ ^ 2) ((√2 * semimetric ψ n p q).toNNReal)
      (obsMeasure z₀ (fun _ ↦ c) n) := by
  let d := semimetric ψ n p q
  let w : Fin n → ℝ := fun k ↦ lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k
  have hsg := hasTwoSidedSubGammaMGF_centeredWeightedStat_sum z₀ hc w
  have hd2 : d ^ 2 = semimetricSq ψ n p q := by
    dsimp [d]; rw [semimetric_def, Real.sq_sqrt (by rw [semimetricSq_def]; positivity)]
  have hv_eq : (∑ k : Fin n, ‖w k / √2‖₊ ^ 2 * 2) = ‖d‖₊ ^ 2 := by
    ext; push_cast; simp_rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
    rw [show (∑ k : Fin n, (w k) ^ 2 / 2 * 2) = ∑ k : Fin n, (w k) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by ring, ← semimetricSq_def, hd2]
  have hc_le : (Finset.univ.sup fun k : Fin n ↦ ‖w k / √2‖₊ * 2) ≤ (√2 * d).toNNReal := by
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg 2) (semimetric_nonneg _ _ _ _)),
      Real.norm_eq_abs]
    have hwk : |w k| ≤ d := by
      dsimp [d]; rw [← Real.sqrt_sq_eq_abs, semimetric_def, semimetricSq_def]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
    have heq : |w k / √2| * 2 = √2 * |w k| := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]; field_simp
      rw [Real.sq_sqrt zero_le_two]
    exact heq.trans_le (mul_le_mul_of_nonneg_left hwk (Real.sqrt_nonneg 2))
  refine (hsg.mono (le_of_eq hv_eq) hc_le).congr (.of_forall fun z ↦ ?_)
  simp only [centeredWeightedStat_def, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul, w]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma subGammaQuantile_sub_le {d η : ℝ} (hd : 0 ≤ d) (hη : 1 ≤ η) :
    √(2 * ((‖d‖₊ ^ 2 : ℝ≥0) : ℝ) * η) + ((√2 * d).toNNReal : ℝ) * η ≤ 4 * d * η := by
  push_cast; rw [Real.norm_eq_abs, abs_of_nonneg hd, Real.coe_toNNReal _ (by positivity)]
  have h1 : √(2 * d ^ 2 * η) ≤ 2 * d * η :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg d]⟩
  have h2 : √2 * d * η ≤ 2 * d * η := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    nlinarith [mul_nonneg hd (zero_le_one.trans hη)]
  linarith

private lemma one_le_two_exp_one_sub {η : ℝ} (hη : η < 1) :
    (1 : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-η) :=
  (by linarith [Real.one_le_exp (by linarith : 0 ≤ 1 - η)] :
    (1 : ℝ) ≤ 2 * Real.exp (1 - η)).trans_eq (by rw [sub_eq_add_neg, Real.exp_add, mul_assoc])

private lemma two_exp_neg_le {η : ℝ} : 2 * Real.exp (-η) ≤ 2 * Real.exp 1 * Real.exp (-η) :=
  mul_le_mul_of_nonneg_right (by linarith [Real.one_le_exp zero_le_one]) (Real.exp_pos _).le

/-- Property `(ii)` (strict tail form): Bernstein increment tail bound for `centeredWeightedStat`
holding for all parameter pairs `p q : ℝ × ℝ` and all `η ≥ 0`. -/
theorem tail_centeredWeightedStat_sub (ψ : ℝ → ℝ) {z₀ c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (n : ℕ) (p q : ℝ × ℝ) :
    (obsMeasure z₀ (fun _ ↦ c) n).real
        {z | 4 * semimetric ψ n p q * η <
          |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q z|} ≤
      2 * Real.exp 1 * Real.exp (-η) := by
  rcases lt_or_ge η 1 with hη1 | hη1
  · exact measureReal_le_one.trans (one_le_two_exp_one_sub hη1)
  · have hsg := hasTwoSidedSubGammaMGF_centeredWeightedStat_sub ψ z₀ hc.ne' n p q
    have hq := subGammaQuantile_sub_le (semimetric_nonneg ψ n p q) hη1
    refine (measureReal_mono (fun _ hz ↦ lt_of_le_of_lt hq hz)).trans
      ((hsg.measureReal_abs_gt_quantile_le hη).trans two_exp_neg_le)

/-- Weak-inequality counterpart of `tail_centeredWeightedStat_sub` when `0 < semimetric ψ n p q`. -/
theorem tail_centeredWeightedStat_sub_of_pos (ψ : ℝ → ℝ) {z₀ c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (n : ℕ) {p q : ℝ × ℝ} (hd_pos : 0 < semimetric ψ n p q) :
    (obsMeasure z₀ (fun _ ↦ c) n).real
        {z | 4 * semimetric ψ n p q * η ≤
          |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q z|} ≤
      2 * Real.exp 1 * Real.exp (-η) := by
  rcases lt_or_ge η 1 with hη1 | hη1
  · exact measureReal_le_one.trans (one_le_two_exp_one_sub hη1)
  · have hsg := hasTwoSidedSubGammaMGF_centeredWeightedStat_sub ψ z₀ hc.ne' n p q
    have hq := subGammaQuantile_sub_le hd_pos.le hη1
    have hv_pos : (0 : ℝ≥0) < ‖semimetric ψ n p q‖₊ ^ 2 := pow_pos (nnNorm_pos.mpr hd_pos.ne') 2
    refine (measureReal_mono (fun _ hz ↦ hq.trans hz)).trans
      ((hsg.measureReal_abs_ge_quantile_le (Or.inl hv_pos) hη).trans two_exp_neg_le)

/-! ### Tightness from eventual tail bounds and `Ψ_n^1` (`multiscaleDriftDiff`) -/

private lemma isTightMeasureSet_of_eventual_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)] (T : ∀ n, Ω n → ℝ)
    (hT : ∀ n, Measurable (T n))
    (h_unif : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∃ R : ℝ, ∀ n ≥ N₀, (P n).real {z | R < |T n z|} ≤ ε) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ (P n).map (T n)) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := if htop : ε = ⊤ then
    ⟨1, zero_lt_one, htop ▸ le_top⟩ else
    ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨N₀, R, htail⟩ := h_unif δ hδ0
  refine ⟨R, fun r hr ↦ (limsup_le_of_le (h := eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)).trans hδε⟩
  rw [Measure.map_apply (hT n) (measurableSet_lt measurable_const continuous_norm.measurable)]
  have hsub : T n ⁻¹' {y | r < ‖y‖} ⊆ {z | R < |T n z|} :=
    fun z hz ↦ hr.trans_lt (by simpa [Real.norm_eq_abs] using hz)
  exact ((measure_mono hsub).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm).trans
    (ENNReal.ofReal_le_ofReal (htail n hn))

private lemma integrable_estConstVarSq_sub_sq_const (z₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    Integrable (fun z ↦ (estConstVarSq n z - c ^ 2) ^ 2) (obsMeasure z₀ (fun _ ↦ c) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [estConstVarSq_def, Finset.univ_eq_empty, Finset.sum_empty, zero_sub]
    exact integrable_const _
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmem : MemLp (fun x : ℝ ↦ x - (n : ℝ)) 2 (chiSquaredMeasure n) :=
      (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure n).memLp 2
    have hint := (hasLaw_estConstVarSq_const z₀ hc n).integrable_comp hmem.integrable_sq
    rw [show (fun z ↦ (estConstVarSq n z - c ^ 2) ^ 2) = fun z ↦ (c ^ 4 / (n : ℝ) ^ 2) *
        (((n : ℝ) / c ^ 2) * estConstVarSq n z - n) ^ 2 from by ext z; field_simp]
    exact hint.const_mul _

private lemma multiscaleDriftDiff_nonneg (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (cSq : ℝ)
    (z : Fin (n + 1) → ℝ) : 0 ≤ multiscaleDriftDiff ψ K n cSq z :=
  multiscaleDriftDiff_def ψ K n cSq z ▸
    Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _)

private lemma multiscaleDriftDiff_tail_P1 (z₀ : ℝ) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) :
    (obsMeasure z₀ (fun _ ↦ c) n).real
        {z | κ * c ^ 2 / √(n : ℝ) < |estConstVarSq n z - c ^ 2|} ≤ 2 / κ ^ 2 := by
  let P := obsMeasure z₀ (fun _ ↦ c) n; let ε : ℝ := (κ * c ^ 2 / √(n : ℝ)) ^ 2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : {z | κ * c ^ 2 / √(n : ℝ) < |estConstVarSq n z - c ^ 2|} ⊆
      {z | ε ≤ (estConstVarSq n z - c ^ 2) ^ 2} := fun z hz ↦
    (pow_le_pow_left₀ (by positivity) (Set.mem_ofPred_eq.mp hz).le 2).trans_eq (sq_abs _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
    (integrable_estConstVarSq_sub_sq_const z₀ hc.ne' n) ε
  rw [integral_estConstVarSq_sub_sq_const z₀ c hn] at hmarkov
  have heq : (2 * c ^ 4 / (n : ℝ)) / ε = 2 / κ ^ 2 := by
    dsimp [ε]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hn0, hc.ne', hκ.ne']
  exact (measureReal_mono hsub).trans
    (((le_div_iff₀' (by dsimp [ε]; positivity : 0 < ε)).mpr hmarkov).trans_eq heq)

private lemma multiscaleDriftDiff_tail_P2 (z₀ : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (obsMeasure z₀ (fun _ ↦ c) n).real {z | estConstVarSq n z < δ * c ^ 2} ≤
      Real.exp (1 / 2) * √δ := by
  let P := obsMeasure z₀ (fun _ ↦ c) n
  let Y : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ ((n : ℝ) / c ^ 2) * estConstVarSq n z
  have hY_meas : Measurable Y := by
    simp only [Y, estConstVarSq_def, discreteIncrement_def]; fun_prop
  have _ : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hl := hasLaw_estConstVarSq_const z₀ hc.ne' n
  have hsub : {z | estConstVarSq n z < δ * c ^ 2} ⊆ {z | Y z ≤ (n : ℝ) * δ} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, Y] at hz ⊢
    rw [show (n : ℝ) * δ = ((n : ℝ) / c ^ 2) * (δ * c ^ 2) by field_simp [hc.ne']]
    exact mul_le_mul_of_nonneg_left hz.le (by positivity)
  have hm_set : MeasurableSet {y : ℝ | -((n : ℝ) * δ) ≤ (-id) y} :=
    measurableSet_le measurable_const measurable_neg
  have hmap : P.real {z | Y z ≤ (n : ℝ) * δ} =
      (chiSquaredMeasure n).real {y : ℝ | -((n : ℝ) * δ) ≤ (-id) y} := by
    have hpre : {z | Y z ≤ (n : ℝ) * δ} = Y ⁻¹' {y : ℝ | -((n : ℝ) * δ) ≤ (-id) y} := by
      ext z; simp [neg_le_neg_iff]
    rw [hpre, ← map_measureReal_apply hY_meas hm_set, hl.map_eq]
  let a : ℝ := (1 - δ) / (2 * δ)
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hδ1) (mul_pos zero_lt_two hδ0)
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (a * (-id y))) (chiSquaredMeasure n) := by
    have hmem : -a ∈ integrableExpSet id (chiSquaredMeasure n) := by
      rw [integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hn), mem_Iio]; linarith
    simpa [mul_comm, neg_mul] using integrable_of_mem_integrableExpSet hmem
  have hch := measure_ge_le_exp_mul_mgf (μ := chiSquaredMeasure n) (X := -id)
    (-((n : ℝ) * δ)) ha_pos.le hint_exp
  have hmgf : mgf (-id) (chiSquaredMeasure n) a = δ ^ ((n : ℝ) / 2) := by
    rw [mgf_neg, mgf_id_chiSquaredMeasure (Nat.cast_nonneg n) (by linarith : -a < 2⁻¹),
      show 1 - 2 * (-a) = δ⁻¹ by dsimp [a]; field_simp [hδ0.ne']; ring,
      Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le, inv_inv]
  have hexp_eq : Real.exp (-a * -((n : ℝ) * δ)) * δ ^ ((n : ℝ) / 2) =
      (Real.exp ((1 - δ) / 2) * √δ) ^ n := by
    rw [show Real.exp (-a * -((n : ℝ) * δ)) = Real.exp ((1 - δ) / 2) ^ n from by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [a]; field_simp [hδ0.ne'],
      show δ ^ ((n : ℝ) / 2) = (√δ) ^ n from by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; congr 1; ring,
      mul_pow]
  have hbase_le : Real.exp ((1 - δ) / 2) * √δ ≤ 1 := by
    have hle_exp : δ ≤ Real.exp (δ - 1) := by linarith [Real.add_one_le_exp (δ - 1)]
    have hsqrt_exp : √δ ≤ Real.exp ((δ - 1) / 2) := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, by
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((δ - 1) / 2) = δ - 1 by ring]⟩
    exact (mul_le_mul_of_nonneg_left hsqrt_exp (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, show (1 - δ) / 2 + (δ - 1) / 2 = 0 by ring, Real.exp_zero])
  have hpow_le : (Real.exp ((1 - δ) / 2) * √δ) ^ n ≤ Real.exp (1 / 2) * √δ :=
    (pow_le_of_le_one (by positivity) hbase_le (by omega)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _))
  rw [← hmap, hmgf, hexp_eq] at hch; exact (measureReal_mono hsub).trans (hch.trans hpow_le)

private lemma multiscaleDriftDiff_le_of_good {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    {n : ℕ} {c κ δ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hδ : 0 < δ) {z : Fin (n + 1) → ℝ}
    (h1 : |estConstVarSq n z - c ^ 2| ≤ κ * c ^ 2 / √(n : ℝ))
    (h2 : δ * c ^ 2 ≤ estConstVarSq n z) :
    multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2) z ≤
      (κ / (√(2 * (n : ℝ)) * δ * c ^ 2)) *
        √(∑ k : Fin n, (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4) := by
  by_cases hne : (indexSet n (kernelScaleConst ψ)).Nonempty
  · rw [multiscaleDriftDiff_def]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩; dsimp only
    have hn : 1 ≤ n := (mem_indexSet_iff.mp hp).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hL_pos : 0 < bigLambda ψ n p.1 p.2 := bigLambda_pos_of_mem_indexSet hψ hp
    have hchat_pos : 0 < estConstVarSq n z := lt_of_lt_of_le (by positivity) h2
    have hdiff_id : localStat ψ n p.1 p.2 (c ^ 2) z -
        localStat ψ n p.1 p.2 (estConstVarSq n z) z = (1 / c ^ 2 - 1 / estConstVarSq n z) *
          ((1 / √2) * ((∑ k : Fin n,
            lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * (discreteIncrement z k) ^ 2)) /
              bigLambda ψ n p.1 p.2)) := by
      rw [localStat_def, localStat_def]
      have hsplit (v : ℝ) (hv : v ≠ 0) :
          ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
            ((n : ℝ) * (discreteIncrement z k) ^ 2 - v)) / (v * bigLambda ψ n p.1 p.2) =
          (1 / v) * ((1 / √2) * ((∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
            ((n : ℝ) * (discreteIncrement z k) ^ 2)) / bigLambda ψ n p.1 p.2)) -
          ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k) / bigLambda ψ n p.1 p.2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        set S1 := ∑ k : Fin n,
          lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * (discreteIncrement z k) ^ 2)
        set S2 := ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k
        have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hv, hL_pos.ne', hsq2]
      rw [hsplit (c ^ 2) (pow_ne_zero 2 hc.ne'), hsplit (estConstVarSq n z) hchat_pos.ne']; ring
    have hinv_le : |1 / c ^ 2 - 1 / estConstVarSq n z| ≤ κ / (√(n : ℝ) * δ * c ^ 2) := by
      rw [show 1 / c ^ 2 - 1 / estConstVarSq n z =
          (estConstVarSq n z - c ^ 2) / (c ^ 2 * estConstVarSq n z) by
        field_simp [hc.ne', hchat_pos.ne'], abs_div, abs_of_pos (mul_pos (pow_pos hc 2) hchat_pos)]
      exact (div_le_div₀ (by positivity) h1 (by positivity)
        (mul_le_mul_of_nonneg_left h2 (sq_nonneg c))).trans_eq
        (by field_simp [hc.ne', hδ.ne', hn_pos.ne'])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ lambdaCoeff ψ n p.1 p.2 k)
      (fun k ↦ (n : ℝ) * (discreteIncrement z k) ^ 2)
    rw [← bigLambdaSq_def] at hcs
    have hsum_le : |∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
        ((n : ℝ) * (discreteIncrement z k) ^ 2)| ≤
        bigLambda ψ n p.1 p.2 * √(∑ k : Fin n, (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4) := by
      rw [← Real.sqrt_sq_eq_abs, bigLambda_def, ← Real.sqrt_mul (bigLambdaSq_nonneg _ _ _ _)]
      exact Real.sqrt_le_sqrt
        (hcs.trans_eq (by congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
    have hstat_le : |(1 / √2) * ((∑ k : Fin n,
        lambdaCoeff ψ n p.1 p.2 k * ((n : ℝ) * (discreteIncrement z k) ^ 2)) /
          bigLambda ψ n p.1 p.2)| ≤
        (1 / √2) * √(∑ k : Fin n, (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2), abs_div, abs_of_pos hL_pos]
      exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hL_pos).mpr (by linarith))
        (by positivity)).trans_eq (by ring)
    rw [hdiff_id, abs_mul]
    exact (mul_le_mul hinv_le hstat_le (abs_nonneg _) (by positivity)).trans_eq
      (by rw [Real.sqrt_mul zero_le_two]; ring)
  · rw [multiscaleDriftDiff_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
      Real.sSup_empty]; positivity

private lemma multiscaleDriftDiff_tail_P3 (z₀ : ℝ) {c κ δ C : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hδ : 0 < δ) (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) :
    (obsMeasure z₀ (fun _ ↦ c) n).real {z | C < (κ / (√(2 * (n : ℝ)) * δ * c ^ 2)) *
        √(∑ k : Fin n, (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4)} ≤
      3 * κ ^ 2 / (2 * δ ^ 2 * C ^ 2) := by
  let P := obsMeasure z₀ (fun _ ↦ c) n
  let S : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ ∑ k : Fin n, (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : ℝ := 2 * (n : ℝ) * δ ^ 2 * c ^ 4 * C ^ 2 / κ ^ 2
  have hsub : {z | C < (κ / (√(2 * (n : ℝ)) * δ * c ^ 2)) * √(S z)} ⊆ {z | t ≤ S z} := by
    intro z hz; simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hz
    have hsq := pow_le_pow_left₀ (by positivity) ((div_lt_iff₀' hκ).mpr hz).le 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ by positivity), div_pow, mul_pow, mul_pow,
      mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq.trans_eq' (by dsimp [t]; ring)
  have hint_S : Integrable S P := integrable_finsetSum _ fun k _ ↦
    (integrable_pow_four_discreteIncrement_const z₀ c n k).const_mul _
  have hint_val : ∫ z, S z ∂P = 3 * (n : ℝ) * c ^ 4 := by
    dsimp [S]
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_pow_four_discreteIncrement_const z₀ c n k).const_mul _]
    simp_rw [integral_const_mul, integral_pow_four_discreteIncrement_const, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun z ↦ Finset.sum_nonneg fun k _ ↦ by positivity) hint_S t
  rw [hint_val] at hmarkov
  refine (measureReal_mono hsub).trans
    (((le_div_iff₀' (by dsimp [t]; positivity : 0 < t)).mpr hmarkov).trans_eq ?_)
  dsimp [t]; field_simp [hn_pos.ne', hc.ne', hκ.ne', hδ.ne', hC.ne']

private lemma multiscaleDriftDiff_tail_uniform {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (z₀ : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, (obsMeasure z₀ (fun _ ↦ c) n).real
        {z | C < |multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2) z|} ≤ ε := by
  let κ : ℝ := √(6 / ε) + 1; have hκ : 0 < κ := by positivity
  have hP1 : 2 / κ ^ 2 ≤ ε / 3 := by
    have h1 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [κ]; linarith : √(6 / ε) ≤ κ) 2)
    rw [div_le_div_iff₀ (by positivity) zero_lt_three]; linarith [(div_le_iff₀ hε).mp h1]
  let δ : ℝ := min (1 / 2) ((ε / (3 * Real.exp (1 / 2))) ^ 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hP2 : Real.exp (1 / 2) * √δ ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩)
      (Real.exp_pos _).le).trans_eq (by field_simp [(Real.exp_pos (1 / 2)).ne'])
  let C : ℝ := √(9 * κ ^ 2 / (2 * δ ^ 2 * ε)) + 1; have hC : 0 < C := by positivity
  have hP3 : 3 * κ ^ 2 / (2 * δ ^ 2 * C ^ 2) ≤ ε / 3 := by
    have h1 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (by dsimp [C]; linarith : √(9 * κ ^ 2 / (2 * δ ^ 2 * ε)) ≤ C) 2)
    rw [div_le_div_iff₀ (by positivity) zero_lt_three]
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * δ ^ 2 * ε)).mp h1]
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : indexSet 0 (kernelScaleConst ψ) = ∅ :=
      eq_empty_of_forall_notMem fun _ hp ↦ by linarith [(mem_indexSet_iff.mp hp).1]
    rw [show {z : Fin 1 → ℝ | C < |multiscaleDriftDiff ψ (kernelScaleConst ψ) 0 (c ^ 2) z|} = ∅
      from eq_empty_of_forall_notMem fun z hz ↦ by
        simp [multiscaleDriftDiff_def, h0] at hz; linarith, measureReal_empty]
    exact hε.le
  · let P := obsMeasure z₀ (fun _ ↦ c) n
    let E1 := {z : Fin (n + 1) → ℝ | κ * c ^ 2 / √(n : ℝ) < |estConstVarSq n z - c ^ 2|}
    let E2 := {z : Fin (n + 1) → ℝ | estConstVarSq n z < δ * c ^ 2}
    let E3 := {z : Fin (n + 1) → ℝ | C < (κ / (√(2 * (n : ℝ)) * δ * c ^ 2)) *
      √(∑ k : Fin n, (n : ℝ) ^ 2 * (discreteIncrement z k) ^ 4)}
    have hsub : {z | C < |multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2) z|} ⊆
        E1 ∪ E2 ∪ E3 := fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, mem_union, E1, E2, E3] at hz ⊢
      by_contra hnot; push Not at hnot
      rw [abs_of_nonneg (multiscaleDriftDiff_nonneg _ _ _ _ _)] at hz
      exact (lt_of_lt_of_le hz
        (multiscaleDriftDiff_le_of_good hψ hc hκ hδ0 hnot.1.1 hnot.1.2)).not_ge hnot.2
    calc P.real {z | C < |multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2) z|}
        ≤ P.real E1 + P.real E2 + P.real E3 :=
          (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
            (add_le_add (measureReal_union_le _ _) le_rfl))
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add
          ((multiscaleDriftDiff_tail_P1 z₀ hc hκ hn).trans hP1)
          ((multiscaleDriftDiff_tail_P2 z₀ hc hδ0 hδ1 hn).trans hP2))
          ((multiscaleDriftDiff_tail_P3 z₀ hc hκ hδ0 hC hn).trans hP3)
      _ = ε := by ring

/-- Tightness of `Ψ_n^1` (`multiscaleDriftDiff`) under `obsMeasure z₀ (fun _ ↦ c) n`. -/
theorem isTightMeasureSet_multiscaleDriftDiff {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (z₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (obsMeasure z₀ (fun _ ↦ c) n).map (multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2))) :=
  isTightMeasureSet_of_eventual_tail (fun n ↦ obsMeasure z₀ (fun _ ↦ c) n)
    (fun n ↦ multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2))
    (fun n ↦ measurable_multiscaleDriftDiff hψ.continuous (kernelScaleConst_pos hψ) n (c ^ 2)
      fun _ hp ↦ bigLambda_pos_of_mem_indexSet hψ hp)
    fun _ hε ↦ let ⟨C, _, hC⟩ := multiscaleDriftDiff_tail_uniform hψ z₀ hc hε
      ⟨0, C, fun n _ ↦ hC n⟩

/-! ### Tightness of `Ψ_n^2` (`multiscaleStatKnown`) via explicit dyadic chaining -/

private def dyadicScale (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m
private def netStep (m j : ℕ) : ℝ := (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ j / ((m : ℝ) + 1)
private def baseEta (m : ℕ) (x : ℝ) : ℝ :=
  2 * (m : ℝ) * Real.log 2 + 6 * Real.log ((m : ℝ) + 2) + x
private def chainEta (m j : ℕ) (x : ℝ) : ℝ :=
  4 * (m : ℝ) * Real.log 2 + 10 * (j : ℝ) * Real.log 2 + 10 * Real.log ((m : ℝ) + 2) + x

private lemma baseEta_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ baseEta m x := by
  have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 2)
  dsimp [baseEta]; positivity

private lemma chainEta_nonneg (m j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ chainEta m j x := by
  have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 2)
  dsimp [chainEta]; positivity

private lemma half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have hexp : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
  have hle2 : Real.exp (1 / 2) ≤ 2 :=
    ((inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp).trans_eq (by norm_num)).trans'
      (by rw [inv_inv])
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle2

private lemma sqrt_add_le_self (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

private lemma sqrt_add_le_sqrt_add_div {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    √(u + v) ≤ √u + v / (2 * √u) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (√u + v / (2 * √u)) ^ 2 = u + v + (v / (2 * √u)) ^ 2 := by
    field_simp [(Real.sqrt_pos.mpr hu).ne']; rw [Real.sq_sqrt hu.le]; ring
  linarith [sq_nonneg (v / (2 * √u))]

private lemma log_nat_add_two_le_sqrt (m : ℕ) :
    Real.log ((m : ℝ) + 2) ≤ 2 * √((m : ℝ) + 2) := by
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  conv_lhs => rw [show (m : ℝ) + 2 = √((m : ℝ) + 2) ^ 2 from (Real.sq_sqrt hm.le).symm,
    Real.log_pow]
  push_cast; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm)]

private lemma exists_dyadic_shell {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < t ∧ t ≤ (1 / 2 : ℝ) ^ m := by
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < t :=
    let ⟨m, hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (eventually_lt_nhds ht0) |>.exists
    ⟨m, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)).trans_lt hm⟩
  classical
  let m := Nat.find hex
  refine ⟨m, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simpa [hm0] using ht1
  · have hk := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    rwa [Nat.sub_add_cancel hm_pos, not_lt] at hk

private lemma summable_inv_add_two_sq : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 2) ^ 2 := by
  simpa [Nat.cast_add] using
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow (p := 2) |>.mpr one_lt_two)

private lemma nat_mul_half_pow_le (j : ℕ) : (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * (3 / 4 : ℝ) ^ j := by
  have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) j
  have hj : (j : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := by
    rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at hbern; linarith
  exact (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq
    (by rw [mul_assoc, ← mul_pow]; norm_num)

private lemma summable_nat_mul_half_pow : Summable fun j : ℕ ↦ (j : ℝ) * (1 / 2 : ℝ) ^ j :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) nat_mul_half_pow_le
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left 2)

private lemma tsum_nat_mul_half_pow_le : (∑' j : ℕ, (j : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 8 := by
  have hsum := summable_nat_mul_half_pow.tsum_le_tsum nat_mul_half_pow_le
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left 2)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum; linarith

private lemma summable_chainTerm (m : ℕ) (x : ℝ) :
    Summable fun j : ℕ ↦ 6 * netStep m j * dyadicScale m * chainEta m j x := by
  have heq : (fun j : ℕ ↦ 6 * netStep m j * dyadicScale m * chainEta m j x) = fun j : ℕ ↦
      (6 * (1 / 100 : ℝ) * dyadicScale m / ((m : ℝ) + 1)) *
        ((4 * (m : ℝ) * Real.log 2 + 10 * Real.log ((m : ℝ) + 2) + x) * (1 / 2 : ℝ) ^ j +
          (10 * Real.log 2) * ((j : ℝ) * (1 / 2 : ℝ) ^ j)) := by
    ext j; dsimp [netStep, chainEta]; ring
  rw [heq]
  exact (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
    (summable_nat_mul_half_pow.mul_left _)).mul_left _

private lemma abs_centeredWeightedStat_sub_le (ψ : ℝ → ℝ) {n : ℕ} (c : ℝ)
    (p q : ℝ × ℝ) (z : Fin (n + 1) → ℝ) :
    |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q z| ≤
      (1 / √2) * √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1) ^ 2) *
        semimetric ψ n p q := by
  have hdiff : centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q z =
      (1 / √2) * ∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k) *
        ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1) := by
    simp only [centeredWeightedStat_def, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k ↦ lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k)
    (fun k ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1)
  rw [← semimetricSq_def, mul_comm (semimetricSq ψ n p q)] at hcs
  have hsq_le : |∑ k : Fin n, (lambdaCoeff ψ n p.1 p.2 k - lambdaCoeff ψ n q.1 q.2 k) *
      ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1)| ≤
      √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1) ^ 2) *
        semimetric ψ n p q := by
    rw [← Real.sqrt_sq_eq_abs, semimetric_def,
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2)]
  exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)

private noncomputable def chainConst0 : ℝ :=
  √(4 * Real.log 2) / 50 + (51 / 50) * (√(12 * Real.log 2) + 1 + 6 * √3 / √(Real.log 2)) +
    9 * Real.log 18 + (12 / 100) * (2 * (4 * Real.log 2 + 10) + 8 * (10 * Real.log 2))

private lemma chainConst0_pos : 0 < chainConst0 := by
  have h2 := Real.log_pos one_lt_two; dsimp [chainConst0]; positivity

private noncomputable def chainConst1 : ℝ := 51 / 50 + 3 / 2 + 24 / 100

private lemma chainUpper_piece1 {x Lp Lq A : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (hA_lo : 2 * (m : ℝ) * Real.log 2 ≤ A) (hA_hi : A ≤ 2 * ((m : ℝ) + 1) * Real.log 2)
    (hLp : 0 < Lp) (hLq_nn : 0 ≤ Lq) (hLq_hi : Lq ≤ (1 + 1 / (50 * ((m : ℝ) + 1))) * Lp)
    (hLq_hi50 : Lq ≤ (51 / 50) * Lp) :
    (Lq / Lp) * √(2 * baseEta m x) - √(2 * A) ≤
      √(4 * Real.log 2) / 50 + (51 / 50) * (√(12 * Real.log 2) + 1 + 6 * √3 / √(Real.log 2)) +
        (51 / 50) * x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_nn : 0 ≤ A := le_trans (by positivity) hA_lo
  have h1 : √(2 * baseEta m x) ≤ √(2 * A + (12 * Real.log ((m : ℝ) + 2) + 2 * x)) :=
    Real.sqrt_le_sqrt (by dsimp [baseEta]; linarith)
  have hsqrt_eta : √(2 * baseEta m x) ≤
      √(2 * A) + (√(12 * Real.log 2) + 1 + 6 * √3 / √(Real.log 2)) + x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have ha := sqrt_add_le_self (2 * A) (12 * Real.log 2 + 2 * x) (by positivity) (by positivity)
      have hb := sqrt_add_le_self (12 * Real.log 2) (2 * x) (by positivity) (by positivity)
      have h3 : √(2 * x) ≤ 1 + x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      rw [Nat.cast_zero, zero_add] at h1
      linarith [show 0 ≤ 6 * √3 / √(Real.log 2) by positivity]
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
      have hm_log : 1 / 2 ≤ (m : ℝ) * Real.log 2 := by nlinarith [half_le_log_two]
      have hA_pos : 0 < 2 * A := by linarith
      have h2 := sqrt_add_le_sqrt_add_div hA_pos
        (show 0 ≤ 12 * Real.log ((m : ℝ) + 2) + 2 * x by
          have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2); positivity)
      have hA_lb : 2 * √((m : ℝ) * Real.log 2) ≤ √(2 * A) :=
        Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
      have hlog_bd : 12 * Real.log ((m : ℝ) + 2) / (2 * √(2 * A)) ≤ 6 * √3 / √(Real.log 2) := by
        have hlog_m : Real.log ((m : ℝ) + 2) ≤ 2 * √3 * √(m : ℝ) := by
          have h3m : √((m : ℝ) + 2) ≤ √3 * √(m : ℝ) :=
            (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_mul zero_le_three _)
          linarith [log_nat_add_two_le_sqrt m]
        refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_m (by norm_num))
          (by positivity)
          (by linarith : 2 * (2 * √((m : ℝ) * Real.log 2)) ≤ 2 * √(2 * A))).trans_eq ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg m)]
        field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m)).ne',
          (Real.sqrt_pos.mpr hlog2).ne']; ring
      have hx_bd : 2 * x / (2 * √(2 * A)) ≤ x :=
        (show 2 * x / (2 * √(2 * A)) = x / √(2 * A) by ring).trans_le
          ((div_le_div_of_nonneg_left hx zero_lt_one
            (Real.le_sqrt zero_le_one hA_pos.le |>.mpr (by linarith))).trans_eq (div_one x))
      have hnn : 0 ≤ √(12 * Real.log 2) + 1 := by positivity
      rw [add_div] at h2; linarith [h1.trans h2]
  have hrm_sqrt : (1 / (50 * ((m : ℝ) + 1))) * √(2 * A) ≤ √(4 * Real.log 2) / 50 := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hA_rt : √(2 * A) ≤ √(4 * Real.log 2) * √((m : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
    have hm_le : √((m : ℝ) + 1) ≤ (m : ℝ) + 1 := Real.sqrt_le_iff.mpr ⟨hm1_pos.le, by nlinarith⟩
    exact (mul_le_mul_of_nonneg_left (hA_rt.trans (mul_le_mul_of_nonneg_left hm_le (by positivity)))
      (by positivity)).trans_eq (by field_simp [hm1_pos.ne'])
  have hratio_le : Lq / Lp ≤ 1 + 1 / (50 * ((m : ℝ) + 1)) := (div_le_iff₀ hLp).mpr hLq_hi
  have hratio_50 : Lq / Lp ≤ 51 / 50 := (div_le_iff₀ hLp).mpr hLq_hi50
  have hmul1 := mul_le_mul_of_nonneg_left hsqrt_eta (div_nonneg hLq_nn hLp.le)
  have hmul2 := mul_le_mul_of_nonneg_right (by linarith : Lq / Lp - 1 ≤ 1 / (50 * ((m : ℝ) + 1)))
    (Real.sqrt_nonneg (2 * A))
  have hmul3 := mul_le_mul_of_nonneg_right hratio_50
    (by positivity : 0 ≤ √(12 * Real.log 2) + 1 + 6 * √3 / √(Real.log 2) + x)
  linarith

private lemma chainUpper_piece2 {n : ℕ} {x Lp Lq A : ℝ} {m : ℕ} (hx : 0 ≤ x)
    (hA_lo : 2 * (m : ℝ) * Real.log 2 ≤ A) (hLp : 0 < Lp) (hLq_lo50 : (49 / 50) * Lp ≤ Lq)
    (hLq_hi50 : Lq ≤ (51 / 50) * Lp) :
    (Lq / Lp) * (√2 * baseEta m x) / max 1 (√(n : ℝ) * Lq) -
      (2 * A) / max 1 (√(n : ℝ) * Lp) ≤ 9 * Real.log 18 + (3 / 2) * x := by
  have hbase_nn : 0 ≤ baseEta m x := baseEta_nonneg m hx
  have hden_q : (49 / 50) * max 1 (√(n : ℝ) * Lp) ≤ max 1 (√(n : ℝ) * Lq) := by
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_one]
    exact max_le ((by norm_num : (49 / 50 : ℝ) ≤ 1).trans (le_max_left _ _))
      ((le_max_right _ _).trans' (by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hLq_lo50 (Real.sqrt_nonneg _)))
  have hconst_le : (51 / 49 : ℝ) * √2 ≤ 3 / 2 := by
    have : √2 ≤ 3 / 2 * 49 / 51 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; linarith
  have hlog18 : 9 * Real.log ((m : ℝ) + 2) ≤ (1 / 2) * A + 9 * Real.log 18 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 2) / 18)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hmA : (m : ℝ) ≤ A :=
      ((mul_le_mul_of_nonneg_left half_le_log_two (by positivity)).trans_eq' (by ring)).trans hA_lo
    linarith
  have hlog18_nn : 0 ≤ 9 * Real.log 18 + (3 / 2) * x := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 18); positivity
  calc (Lq / Lp) * (√2 * baseEta m x) / max 1 (√(n : ℝ) * Lq) - (2 * A) / max 1 (√(n : ℝ) * Lp)
      ≤ ((51 / 50) * √2 * baseEta m x) / ((49 / 50) * max 1 (√(n : ℝ) * Lp)) -
          (2 * A) / max 1 (√(n : ℝ) * Lp) := by
        refine sub_le_sub_right (div_le_div₀ (by positivity) ?_ (by positivity) hden_q) _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hLp).mpr hLq_hi50)
          (mul_nonneg (Real.sqrt_nonneg 2) hbase_nn)
    _ = (((51 / 49 : ℝ) * √2) * baseEta m x - 2 * A) / max 1 (√(n : ℝ) * Lp) := by ring
    _ ≤ (-(1 / 2) * A + 9 * Real.log ((m : ℝ) + 2) + (3 / 2) * x) / max 1 (√(n : ℝ) * Lp) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have heta : baseEta m x ≤ A + 6 * Real.log ((m : ℝ) + 2) + x := by dsimp [baseEta]; linarith
        linarith [mul_le_mul hconst_le heta hbase_nn (by norm_num)]
    _ ≤ 9 * Real.log 18 + (3 / 2) * x :=
        (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          ((div_le_div_of_nonneg_left hlog18_nn zero_lt_one (le_max_left _ _)).trans_eq (div_one _))

private lemma chainUpper_piece3 {x Lp : ℝ} {m : ℕ} (hx : 0 ≤ x) (hLp : 0 < Lp)
    (hpm_lo : (1 / 2 : ℝ) ^ (m + 1) < Lp) :
    (∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x) / Lp ≤
      (12 / 100) * (2 * (4 * Real.log 2 + 10) + 8 * (10 * Real.log 2)) + (24 / 100) * x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdm : dyadicScale m / Lp ≤ 2 := by
    dsimp [dyadicScale]; rw [div_le_iff₀ hLp]; rw [pow_succ] at hpm_lo; linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hl_r : Real.log ((m : ℝ) + 2) ≤ (m : ℝ) + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  let g : ℕ → ℝ := fun j ↦ (12 / 100 : ℝ) *
    ((4 * Real.log 2 + 10 + x) * (1 / 2 : ℝ) ^ j + (10 * Real.log 2) * ((j : ℝ) * (1 / 2 : ℝ) ^ j))
  have hg_sum : Summable g :=
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      (summable_nat_mul_half_pow.mul_left _)).mul_left _
  have hterm (j : ℕ) : 6 * netStep m j * dyadicScale m * chainEta m j x / Lp ≤ g j := by
    have heta_ratio : chainEta m j x / ((m : ℝ) + 1) ≤
        4 * Real.log 2 + 10 * (j : ℝ) * Real.log 2 + 10 + x := by
      have ha : 4 * (m : ℝ) * Real.log 2 ≤ ((m : ℝ) + 1) * (4 * Real.log 2) := by
        rw [add_mul, one_mul]; linarith
      have hb := le_mul_of_one_le_left (by positivity : 0 ≤ 10 * (j : ℝ) * Real.log 2) hm1_ge
      have hc' := le_mul_of_one_le_left hx hm1_ge
      rw [div_le_iff₀ hm1, add_mul, add_mul, add_mul]; dsimp [chainEta]; linarith
    have h1 : 6 * netStep m j * dyadicScale m / Lp ≤
        (12 / 100 : ℝ) * (1 / 2 : ℝ) ^ j / ((m : ℝ) + 1) :=
      ((show _ = (6 * netStep m j) * (dyadicScale m / Lp) by ring).trans_le
        (mul_le_mul_of_nonneg_left hdm (by dsimp [netStep]; positivity))).trans_eq
        (by dsimp [netStep]; ring)
    calc 6 * netStep m j * dyadicScale m * chainEta m j x / Lp
        = (6 * netStep m j * dyadicScale m / Lp) * chainEta m j x := by ring
      _ ≤ ((12 / 100 : ℝ) * (1 / 2 : ℝ) ^ j / ((m : ℝ) + 1)) * chainEta m j x :=
          mul_le_mul_of_nonneg_right h1 (chainEta_nonneg m j hx)
      _ = (12 / 100 : ℝ) * (1 / 2 : ℝ) ^ j * (chainEta m j x / ((m : ℝ) + 1)) := by ring
      _ ≤ g j := by
          dsimp [g]; exact (mul_le_mul_of_nonneg_left heta_ratio (by positivity)).trans_eq (by ring)
  have htsum_g : ∑' j : ℕ, g j ≤
      (12 / 100 : ℝ) * (2 * (4 * Real.log 2 + 10) + 8 * (10 * Real.log 2)) + (24 / 100) * x := by
    dsimp [g]; rw [tsum_mul_left, Summable.tsum_add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (summable_nat_mul_half_pow.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]
    have h10 : 10 * Real.log 2 * ∑' j : ℕ, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 8 * (10 * Real.log 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right tsum_nat_mul_half_pow_le (by positivity)
    linarith
  rw [div_eq_mul_inv, ← tsum_mul_right]; simp_rw [← div_eq_mul_inv]
  exact (((summable_chainTerm m x).div_const Lp).tsum_le_tsum hterm hg_sum).trans htsum_g

private lemma chainUpper_deterministic {ψ : ℝ → ℝ} {n : ℕ}
    {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) {p q0 : ℝ × ℝ} {m : ℕ}
    (hpm_lo : (1 / 2 : ℝ) ^ (m + 1) < bigLambda ψ n p.1 p.2)
    (hpm_hi : bigLambda ψ n p.1 p.2 ≤ (1 / 2 : ℝ) ^ m)
    (hq0_dist : semimetric ψ n p q0 ≤ netStep m 0 * dyadicScale m)
    {z : Fin (n + 1) → ℝ}
    (hbase : |centeredWeightedStat ψ n (c ^ 2) q0 z| ≤
      bigLambda ψ n q0.1 q0.2 * corrTermAlt n (baseEta m x) (bigLambda ψ n q0.1 q0.2))
    (hrem : |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q0 z| ≤
      ∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x) :
    localCorrectedStat ψ n p.1 p.2 (c ^ 2) z ≤ chainConst0 + chainConst1 * x := by
  have hLp : 0 < bigLambda ψ n p.1 p.2 :=
    lt_trans (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1)) hpm_lo
  let Lp := bigLambda ψ n p.1 p.2; let Lq := bigLambda ψ n q0.1 q0.2
  let A := 2 * Real.log (1 / Lp)
  have hA_lo : 2 * (m : ℝ) * Real.log 2 ≤ A := by
    have h1 : (2 : ℝ) ^ m ≤ 1 / Lp := (le_div_iff₀ hLp).mpr
      ((mul_le_mul_of_nonneg_left hpm_hi (by positivity)).trans_eq (by rw [← mul_pow]; norm_num))
    have h2 := Real.log_le_log (by positivity) h1; rw [Real.log_pow] at h2; dsimp [A]; linarith
  have hA_hi : A ≤ 2 * ((m : ℝ) + 1) * Real.log 2 := by
    have h1 : 1 / Lp < (2 : ℝ) ^ (m + 1) := (div_lt_iff₀ hLp).mpr
      ((by rw [← mul_pow]; norm_num : (1 : ℝ) = (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1)).trans_lt
        (mul_lt_mul_of_pos_left hpm_lo (by positivity)))
    have h2 := Real.log_le_log (by positivity) h1.le
    rw [Real.log_pow] at h2; push_cast at h2; dsimp [A]; linarith
  have hdiff_L : |Lp - Lq| ≤ (1 / (50 * ((m : ℝ) + 1))) * Lp := by
    have hdm : (1 / 2 : ℝ) ^ m < 2 * Lp := by rw [pow_succ] at hpm_lo; linarith
    have h2 : netStep m 0 * dyadicScale m ≤ (1 / (50 * ((m : ℝ) + 1))) * Lp := by
      simp only [netStep, dyadicScale, pow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left hdm.le (by positivity)).trans_eq (by field_simp; ring)
    exact ((abs_sub_bigLambda_le_semimetric ψ n p q0).trans hq0_dist).trans h2
  have hrm_le : (1 : ℝ) / (50 * ((m : ℝ) + 1)) ≤ 1 / 50 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hLq_hi : Lq ≤ (1 + 1 / (50 * ((m : ℝ) + 1))) * Lp := by linarith [(abs_le.mp hdiff_L).1]
  have hLq_hi50 : Lq ≤ (51 / 50) * Lp :=
    hLq_hi.trans (mul_le_mul_of_nonneg_right (by linarith) hLp.le)
  have hLq_lo50 : (49 / 50) * Lp ≤ Lq := by
    linarith [(abs_le.mp hdiff_L).2, mul_le_mul_of_nonneg_right hrm_le hLp.le]
  have hstat_split : |localStat ψ n p.1 p.2 (c ^ 2) z| ≤
      (Lq / Lp) * corrTermAlt n (baseEta m x) Lq +
        (∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x) / Lp := by
    rw [localStat_eq_centeredWeightedStat_div ψ n (pow_ne_zero 2 hc.ne') p z, abs_div,
      abs_of_pos hLp]
    have htri : |centeredWeightedStat ψ n (c ^ 2) p z| ≤ |centeredWeightedStat ψ n (c ^ 2) q0 z| +
        |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) q0 z| :=
      (abs_add_le _ _).trans_eq' (by ring_nf)
    exact (div_le_div_of_nonneg_right (htri.trans (add_le_add hbase hrem)) hLp.le).trans_eq
      (by ring)
  have hp1 := chainUpper_piece1 hx hA_lo hA_hi hLp (bigLambda_nonneg ψ n q0.1 q0.2) hLq_hi hLq_hi50
  have hp2 := chainUpper_piece2 (n := n) hx hA_lo hLp hLq_lo50 hLq_hi50
  have hp3 := chainUpper_piece3 hx hLp hpm_lo
  rw [localCorrectedStat_def, corrTerm_def]
  have hcomb : (Lq / Lp) * corrTermAlt n (baseEta m x) Lq -
      (√(2 * A) + (2 * A) / max 1 (√(n : ℝ) * Lp)) =
      ((Lq / Lp) * √(2 * baseEta m x) - √(2 * A)) +
        ((Lq / Lp) * (√2 * baseEta m x) / max 1 (√(n : ℝ) * Lq) -
          (2 * A) / max 1 (√(n : ℝ) * Lp)) := by rw [corrTermAlt_def]; ring
  dsimp [chainConst0, chainConst1]; linarith

private lemma card_net_bound {C_cap : ℝ} {N : Finset (ℝ × ℝ)} {m j : ℕ}
    (h : (N.card : ℝ) ≤ C_cap * (netStep m j) ^ (-4 : ℝ) * (dyadicScale m) ^ (-2 : ℝ)) :
    (N.card : ℝ) ≤ C_cap * (100 : ℝ) ^ 4 * ((m : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * m + 4 * j) := by
  refine h.trans_eq ?_
  have hnet_inv : (netStep m j)⁻¹ = (100 : ℝ) * ((m : ℝ) + 1) * (2 : ℝ) ^ j := by
    dsimp [netStep]; rw [div_pow, one_pow, inv_div]; field_simp
  have hdyad_inv : (dyadicScale m)⁻¹ = (2 : ℝ) ^ m := by
    dsimp [dyadicScale]; rw [div_pow, one_pow, inv_div]; field_simp
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by dsimp [netStep]; positivity),
    Real.rpow_natCast, ← inv_pow, hnet_inv,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by dsimp [dyadicScale]; positivity),
    Real.rpow_natCast, ← inv_pow, hdyad_inv, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm j 4, mul_comm m 2, pow_add]; ring

private lemma nat_add_one_pow_div_le (k m : ℕ) :
    ((m : ℝ) + 1) ^ k / ((m : ℝ) + 2) ^ (k + 2) ≤ 1 / ((m : ℝ) + 2) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : (m : ℝ) + 1 ≤ (m : ℝ) + 2) k)
    (by positivity)).trans_eq (by rw [pow_add]; ring)

private lemma exp_neg_baseEta_eq (m : ℕ) (x : ℝ) :
    Real.exp (-baseEta m x) = ((2 : ℝ) ^ (2 * m))⁻¹ * (((m : ℝ) + 2) ^ 6)⁻¹ * Real.exp (-x) := by
  dsimp [baseEta]; rw [neg_add, neg_add, Real.exp_add, Real.exp_add,
    show -(2 * (m : ℝ) * Real.log 2) = -(((2 * m : ℕ) : ℝ) * Real.log 2) by push_cast; ring,
    show -(6 * Real.log ((m : ℝ) + 2)) = -(((6 : ℕ) : ℝ) * Real.log ((m : ℝ) + 2)) by norm_num,
    Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log zero_lt_two, Real.exp_log (by positivity)]

private lemma exp_neg_chainEta_eq (m j : ℕ) (x : ℝ) :
    Real.exp (-chainEta m j x) =
      ((2 : ℝ) ^ (4 * m))⁻¹ * ((2 : ℝ) ^ (10 * j))⁻¹ * (((m : ℝ) + 2) ^ 10)⁻¹ * Real.exp (-x) := by
  dsimp [chainEta]; rw [neg_add, neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_add,
    show -(4 * (m : ℝ) * Real.log 2) = -(((4 * m : ℕ) : ℝ) * Real.log 2) by push_cast; ring,
    show -(10 * (j : ℝ) * Real.log 2) = -(((10 * j : ℕ) : ℝ) * Real.log 2) by push_cast; ring,
    show -(10 * Real.log ((m : ℝ) + 2)) = -(((10 : ℕ) : ℝ) * Real.log ((m : ℝ) + 2)) by norm_num,
    Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log zero_lt_two, Real.exp_log (by positivity)]

private lemma pointwise_chaining_bound {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {n : ℕ}
    {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (N : ℕ → ℕ → Finset (ℝ × ℝ))
    (hN_cov : ∀ m j : ℕ, ∀ p ∈ {p ∈ indexSet n (kernelScaleConst ψ) |
        bigLambda ψ n p.1 p.2 ≤ dyadicScale m},
      ∃ q ∈ N m j, semimetric ψ n p q ≤ netStep m j * dyadicScale m)
    {z : Fin (n + 1) → ℝ}
    (hgood_base : ∀ (m : ℕ) (q : ℝ × ℝ), q ∈ N m 0 →
      |centeredWeightedStat ψ n (c ^ 2) q z| ≤
        bigLambda ψ n q.1 q.2 * corrTermAlt n (baseEta m x) (bigLambda ψ n q.1 q.2))
    (hgood_chain : ∀ (m j : ℕ) (q' q : ℝ × ℝ), q' ∈ N m (j + 1) → q ∈ N m j →
      |centeredWeightedStat ψ n (c ^ 2) q' z - centeredWeightedStat ψ n (c ^ 2) q z| ≤
        4 * semimetric ψ n q' q * chainEta m j x)
    {p : ℝ × ℝ} (hp : p ∈ indexSet n (kernelScaleConst ψ)) :
    localCorrectedStat ψ n p.1 p.2 (c ^ 2) z ≤ chainConst0 + chainConst1 * x := by
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_dyadic_shell (bigLambda_pos_of_mem_indexSet hψ hp)
    (bigLambda_le_one hψ.continuous.measurable hψ.abs_le_one n p.1 p.2)
  let q : ℕ → ℝ × ℝ := fun j ↦ Classical.choose (hN_cov m j p ⟨hp, hm_hi⟩)
  have hq_mem (j : ℕ) := (Classical.choose_spec (hN_cov m j p ⟨hp, hm_hi⟩)).1
  have hq_dist (j : ℕ) := (Classical.choose_spec (hN_cov m j p ⟨hp, hm_hi⟩)).2
  have hstep_le (j : ℕ) : |centeredWeightedStat ψ n (c ^ 2) (q (j + 1)) z -
      centeredWeightedStat ψ n (c ^ 2) (q j) z| ≤
        6 * netStep m j * dyadicScale m * chainEta m j x := by
    have htri : semimetric ψ n (q (j + 1)) (q j) ≤ (3 / 2 : ℝ) * netStep m j * dyadicScale m :=
      ((semimetric_triangle ψ n _ p _).trans_eq (by rw [semimetric_symm])).trans
        ((add_le_add (hq_dist (j + 1)) (hq_dist j)).trans_eq
          (by dsimp [netStep]; rw [pow_succ]; ring))
    exact (hgood_chain m j _ _ (hq_mem (j + 1)) (hq_mem j)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri zero_le_four)
        (chainEta_nonneg m j hx)).trans_eq (by ring))
  let R_z : ℝ := (1 / √2) * √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 / c ^ 2 - 1) ^ 2)
  have hrem_J (J : ℕ) :
      |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) (q 0) z| ≤
        (∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x) +
          R_z * (netStep m J * dyadicScale m) := by
    have htel : centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) (q 0) z =
        (∑ j ∈ Finset.range J, (centeredWeightedStat ψ n (c ^ 2) (q (j + 1)) z -
          centeredWeightedStat ψ n (c ^ 2) (q j) z)) +
        (centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) (q J) z) := by
      rw [Finset.sum_range_sub (fun j ↦ centeredWeightedStat ψ n (c ^ 2) (q j) z) J]; ring
    have h1 : |∑ j ∈ Finset.range J, (centeredWeightedStat ψ n (c ^ 2) (q (j + 1)) z -
        centeredWeightedStat ψ n (c ^ 2) (q j) z)| ≤
        ∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hstep_le j).trans
        ((summable_chainTerm m x).sum_le_tsum _ fun j _ ↦ by
          have := chainEta_nonneg m j hx; dsimp [netStep, dyadicScale]; positivity))
    have h2 : |centeredWeightedStat ψ n (c ^ 2) p z - centeredWeightedStat ψ n (c ^ 2) (q J) z| ≤
        R_z * (netStep m J * dyadicScale m) := (abs_centeredWeightedStat_sub_le ψ c p (q J) z).trans
      (mul_le_mul_of_nonneg_left (hq_dist J) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
    rw [htel]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have htend : Tendsto (fun J : ℕ ↦
      (∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x) +
        R_z * (netStep m J * dyadicScale m)) atTop
      (𝓝 (∑' j : ℕ, 6 * netStep m j * dyadicScale m * chainEta m j x)) := by
    have h0 : Tendsto (fun J : ℕ ↦ R_z * (netStep m J * dyadicScale m)) atTop (𝓝 0) := by
      simpa [netStep] using tendsto_const_nhds.mul (((tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num))).div_const _).mul_const _)
    simpa using tendsto_const_nhds.add h0
  exact chainUpper_deterministic hc hx hm_lo hm_hi (hq_dist 0)
    (hgood_base m (q 0) (hq_mem 0)) (ge_of_tendsto htend (Eventually.of_forall hrem_J))

private lemma multiscaleStatKnown_tail_uniform {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    ∃ C_tail > 0, ∀ (z₀ c : ℝ), 0 < c → ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
      (obsMeasure z₀ (fun _ ↦ c) n).real
          {z | chainConst0 + chainConst1 * x <
            multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2) z} ≤
        C_tail * Real.exp (-x) := by
  obtain ⟨C_cap, hC_cap, hnet⟩ := exists_finite_net_sublevel hψ
  let S_m : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 2) ^ 2; let S_j : ℝ := ∑' j : ℕ, (1 / 4 : ℝ) ^ j
  let C_tail : ℝ := 2 * C_cap * (100 : ℝ) ^ 4 * S_m +
    32 * Real.exp 1 * C_cap ^ 2 * (100 : ℝ) ^ 8 * S_m * S_j + 1
  have hS_m : 0 ≤ S_m := tsum_nonneg fun _ ↦ by positivity
  have hS_j : 0 ≤ S_j := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C_tail, by dsimp [C_tail]; positivity, fun z₀ c hc n x hx ↦ ?_⟩
  by_cases hne : (indexSet n (kernelScaleConst ψ)).Nonempty
  · let P := obsMeasure z₀ (fun _ ↦ c) n; let K := kernelScaleConst ψ
    have hnet_exists (m j : ℕ) : ∃ N : Finset (ℝ × ℝ),
        (↑N : Set (ℝ × ℝ)) ⊆ {p ∈ indexSet n K | bigLambda ψ n p.1 p.2 ≤ dyadicScale m} ∧
        (∀ p ∈ {p ∈ indexSet n K | bigLambda ψ n p.1 p.2 ≤ dyadicScale m},
          ∃ q ∈ N, semimetric ψ n p q ≤ netStep m j * dyadicScale m) ∧
        (N.card : ℝ) ≤ C_cap * (netStep m j) ^ (-4 : ℝ) * (dyadicScale m) ^ (-2 : ℝ) :=
      hnet n (netStep m j) (dyadicScale m) (by dsimp [netStep]; positivity)
        (by dsimp [netStep]; exact (div_le_one (by positivity)).mpr (by
          have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith [Nat.cast_nonneg (α := ℝ) m]))
        (by dsimp [dyadicScale]; positivity)
        (by dsimp [dyadicScale]; exact pow_le_one₀ (by norm_num) (by norm_num))
    let N : ℕ → ℕ → Finset (ℝ × ℝ) := fun m j ↦ Classical.choose (hnet_exists m j)
    have hN_sub (m j : ℕ) := (Classical.choose_spec (hnet_exists m j)).1
    have hN_cov (m j : ℕ) := (Classical.choose_spec (hnet_exists m j)).2.1
    have hN_card (m j : ℕ) := card_net_bound (Classical.choose_spec (hnet_exists m j)).2.2
    let E_base (m : ℕ) : Set (Fin (n + 1) → ℝ) := ⋃ q ∈ N m 0,
      {z | bigLambda ψ n q.1 q.2 * corrTermAlt n (baseEta m x) (bigLambda ψ n q.1 q.2) ≤
        |centeredWeightedStat ψ n (c ^ 2) q z|}
    let E_chain (m j : ℕ) : Set (Fin (n + 1) → ℝ) := ⋃ pq ∈ N m (j + 1) ×ˢ N m j,
      {z | 4 * semimetric ψ n pq.1 pq.2 * chainEta m j x <
        |centeredWeightedStat ψ n (c ^ 2) pq.1 z - centeredWeightedStat ψ n (c ^ 2) pq.2 z|}
    have hE_base_le (m : ℕ) : P (E_base m) ≤
        ENNReal.ofReal (2 * C_cap * (100 : ℝ) ^ 4 * Real.exp (-x) * (1 / ((m : ℝ) + 2) ^ 2)) := by
      refine ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun q hq ↦
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal
          (tail_centeredWeightedStat_of_le hψ (z₀ := z₀) hc
            (bigLambda_pos_of_mem_indexSet hψ (hN_sub m 0 hq).1) (baseEta_nonneg m hx)
            (hN_sub m 0 hq).1 le_rfl))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((N m 0).card : ℝ) * (2 * Real.exp (-baseEta m x)) ≤
          (2 * C_cap * (100 : ℝ) ^ 4 * Real.exp (-x)) *
            (((m : ℝ) + 1) ^ 4 / ((m : ℝ) + 2) ^ (4 + 2)) := by
        rw [exp_neg_baseEta_eq]
        refine (mul_le_mul (hN_card m 0) le_rfl (by positivity) (by positivity)).trans_eq ?_
        simp only [mul_zero, add_zero]
        field_simp [pow_ne_zero (2 * m) (by norm_num : (2 : ℝ) ≠ 0)]
      exact h1.trans ((mul_le_mul_of_nonneg_left (nat_add_one_pow_div_le 4 m)
        (by positivity)).trans_eq (by ring))
    have hE_chain_le (m j : ℕ) : P (E_chain m j) ≤ ENNReal.ofReal (32 * Real.exp 1 * C_cap ^ 2 *
        (100 : ℝ) ^ 8 * Real.exp (-x) * (1 / ((m : ℝ) + 2) ^ 2) * (1 / 4 : ℝ) ^ j) := by
      refine ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun pq _ ↦
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal
          (tail_centeredWeightedStat_sub ψ hc (chainEta_nonneg m j hx) n pq.1 pq.2))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard_mul : ((N m (j + 1) ×ˢ N m j).card : ℝ) ≤ 16 * C_cap ^ 2 *
          (100 : ℝ) ^ 8 * ((m : ℝ) + 1) ^ 8 * (2 : ℝ) ^ (4 * m + 8 * j) := by
        rw [Finset.card_product]; push_cast
        refine (mul_le_mul (hN_card m (j + 1)) (hN_card m j) (Nat.cast_nonneg _)
          (by positivity)).trans_eq ?_
        rw [show 2 * m + 4 * (j + 1) = (2 * m + 4 * j) + 4 by ring, pow_add,
          show (2 : ℝ) ^ 4 = 16 by norm_num,
          show 4 * m + 8 * j = (2 * m + 4 * j) + (2 * m + 4 * j) by ring, pow_add]; ring
      have h2pow : (2 : ℝ) ^ (4 * m + 8 * j) *
          (((2 : ℝ) ^ (4 * m))⁻¹ * ((2 : ℝ) ^ (10 * j))⁻¹) = (1 / 4 : ℝ) ^ j := by
        rw [pow_add, show 10 * j = 8 * j + 2 * j by ring, pow_add, pow_mul (2 : ℝ) 2 j]
        field_simp [pow_ne_zero (4 * m) (by norm_num : (2 : ℝ) ≠ 0),
          pow_ne_zero (8 * j) (by norm_num : (2 : ℝ) ≠ 0)]
        rw [← mul_pow]; norm_num
      have h1 : ((N m (j + 1) ×ˢ N m j).card : ℝ) *
          (2 * Real.exp 1 * Real.exp (-chainEta m j x)) ≤
          (32 * Real.exp 1 * C_cap ^ 2 * (100 : ℝ) ^ 8 * Real.exp (-x)) *
            (((m : ℝ) + 1) ^ 8 / ((m : ℝ) + 2) ^ (8 + 2)) * (1 / 4 : ℝ) ^ j := by
        rw [exp_neg_chainEta_eq]
        refine (mul_le_mul hcard_mul le_rfl (by positivity) (by positivity)).trans_eq ?_
        rw [← h2pow]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (nat_add_one_pow_div_le 8 m) (by positivity)) (by positivity))
    let E_all : Set (Fin (n + 1) → ℝ) := (⋃ m : ℕ, E_base m) ∪ (⋃ m : ℕ, ⋃ j : ℕ, E_chain m j)
    have hP_all : P E_all ≤ ENNReal.ofReal (C_tail * Real.exp (-x)) := by
      have h1 : P (⋃ m : ℕ, E_base m) ≤
          ENNReal.ofReal (2 * C_cap * (100 : ℝ) ^ 4 * Real.exp (-x) * S_m) :=
        (measure_iUnion_le E_base).trans ((tsum_le_tsum hE_base_le).trans_eq (by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_inv_add_two_sq.mul_left _), tsum_mul_left]))
      let A : ℝ := 32 * Real.exp 1 * C_cap ^ 2 * (100 : ℝ) ^ 8 * Real.exp (-x)
      have hm_bd (m : ℕ) : P (⋃ j : ℕ, E_chain m j) ≤
          ENNReal.ofReal ((A * S_j) * (1 / ((m : ℝ) + 2) ^ 2)) :=
        (measure_iUnion_le _).trans ((tsum_le_tsum (hE_chain_le m)).trans_eq (by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
            tsum_mul_left]; congr 1; dsimp [A, S_j]; ring))
      have h2 : P (⋃ m : ℕ, ⋃ j : ℕ, E_chain m j) ≤ ENNReal.ofReal (A * S_m * S_j) :=
        (measure_iUnion_le _).trans ((tsum_le_tsum hm_bd).trans_eq (by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_inv_add_two_sq.mul_left _), tsum_mul_left]; congr 1; dsimp [S_m]; ring))
      refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [A, C_tail]; linarith [Real.exp_pos (-x)])
    have hsub_bad : {z | chainConst0 + chainConst1 * x <
        multiscaleStatKnown ψ K n (c ^ 2) z} ⊆ E_all := by
      intro z hz; by_contra hz_not; simp only [Set.mem_ofPred_eq] at hz
      have hgood_base (m : ℕ) (q : ℝ × ℝ) (hq : q ∈ N m 0) :
          |centeredWeightedStat ψ n (c ^ 2) q z| ≤
            bigLambda ψ n q.1 q.2 * corrTermAlt n (baseEta m x) (bigLambda ψ n q.1 q.2) := by
        by_contra hlt; push Not at hlt
        exact hz_not (Or.inl (mem_iUnion.mpr ⟨m, mem_biUnion hq hlt.le⟩))
      have hgood_chain (m j : ℕ) (q' q : ℝ × ℝ) (hq' : q' ∈ N m (j + 1)) (hq : q ∈ N m j) :
          |centeredWeightedStat ψ n (c ^ 2) q' z - centeredWeightedStat ψ n (c ^ 2) q z| ≤
            4 * semimetric ψ n q' q * chainEta m j x := by
        by_contra hlt; push Not at hlt
        exact hz_not (Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨j,
          mem_biUnion (x := (q', q)) (Finset.mem_product.mpr ⟨hq', hq⟩) hlt⟩⟩))
      rw [multiscaleStatKnown_def] at hz
      exact hz.not_ge (csSup_le (hne.image _) <| by
        rintro _ ⟨p, hp, rfl⟩
        exact pointwise_chaining_bound hψ hc hx N hN_cov hgood_base hgood_chain hp)
    exact ((measureReal_mono hsub_bad).trans
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_all)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
  · have hemp : {z : Fin (n + 1) → ℝ | chainConst0 + chainConst1 * x <
        multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2) z} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, multiscaleStatKnown_def,
          Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty] at hz
        have h0 : 0 ≤ chainConst1 * x := by dsimp [chainConst1]; positivity
        linarith [chainConst0_pos]
    rw [hemp, measureReal_empty]; positivity

private lemma indexSet_half_quarter_mem {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 4 * K < (n : ℝ)) :
    ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ indexSet n K := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hn; linarith
  exact mem_indexSet_iff.mpr
    ⟨hn1, ⟨(div_le_iff₀ (Nat.cast_pos.mpr hn1)).mpr (by linarith), by norm_num⟩, by norm_num,
      by norm_num⟩

private lemma exists_multiscaleStatKnown_lower_bound {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    ∃ C_low > 0, ∀ (n : ℕ), 4 * kernelScaleConst ψ < (n : ℝ) → ∀ cSq z,
      -C_low ≤ multiscaleStatKnown ψ (kernelScaleConst ψ) n cSq z := by
  let L₀ : ℝ := √(kernelLowerConst ψ / 4)
  have hL₀_pos : 0 < L₀ := Real.sqrt_pos.mpr (div_pos (kernelLowerConst_pos hψ) (by norm_num))
  let C_low : ℝ := √(4 * Real.log (1 / L₀)) + 4 * Real.log (1 / L₀) + 1
  have hL₀_le1 : L₀ ≤ 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * kernelScaleConst ψ)
    have hsq := bigLambdaSq_ge_mul_h hψ (indexSet_half_quarter_mem (kernelScaleConst_pos hψ).le hN)
    have h1 := bigLambdaSq_le_one hψ.continuous.measurable hψ.abs_le_one N (1 / 2) (1 / 4)
    dsimp [L₀]; rw [Real.sqrt_le_one]; linarith
  have hlog_nn : 0 ≤ Real.log (1 / L₀) := Real.log_nonneg ((one_le_div hL₀_pos).mpr hL₀_le1)
  refine ⟨C_low, by dsimp [C_low]; positivity, fun n hn cSq z ↦ ?_⟩
  have hmem := indexSet_half_quarter_mem (kernelScaleConst_pos hψ).le hn
  have hL_ge : L₀ ≤ bigLambda ψ n (1 / 2) (1 / 4) := by
    rw [bigLambda_def]; exact Real.sqrt_le_sqrt ((bigLambdaSq_ge_mul_h hψ hmem).trans_eq' (by ring))
  have hcorr_le : corrTerm n (2 * Real.log (1 / bigLambda ψ n (1 / 2) (1 / 4)))
      (bigLambda ψ n (1 / 2) (1 / 4)) ≤ C_low := by
    rw [corrTerm_def]
    have hL_pos := bigLambda_pos_of_mem_indexSet hψ hmem
    have hlog_nn' := Real.log_nonneg
      ((one_le_div hL_pos).mpr (bigLambda_le_one hψ.continuous.measurable hψ.abs_le_one n _ _))
    have hlog_le : 2 * Real.log (1 / bigLambda ψ n (1 / 2) (1 / 4)) ≤ 2 * Real.log (1 / L₀) :=
      by gcongr
    have h1 := Real.sqrt_le_sqrt (by linarith :
      2 * (2 * Real.log (1 / bigLambda ψ n (1 / 2) (1 / 4))) ≤ 4 * Real.log (1 / L₀))
    have h2 : 2 * (2 * Real.log (1 / bigLambda ψ n (1 / 2) (1 / 4))) /
        max 1 (√(n : ℝ) * bigLambda ψ n (1 / 2) (1 / 4)) ≤ 4 * Real.log (1 / L₀) :=
      (div_le_self (by positivity) (le_max_left _ _)).trans (by linarith)
    dsimp [C_low]; linarith
  have hpt : -C_low ≤ localCorrectedStat ψ n (1 / 2) (1 / 4) cSq z := by
    rw [localCorrectedStat_def]; linarith [abs_nonneg (localStat ψ n (1 / 2) (1 / 4) cSq z)]
  rw [multiscaleStatKnown_def]
  exact hpt.trans (le_csSup (bddAbove_localCorrectedStat hψ.continuous.measurable hψ.abs_le_one
    (kernelScaleConst ψ) n cSq z) ⟨(1 / 2, 1 / 4), hmem, rfl⟩)

/-- Tightness of `Ψ_n^2` (`multiscaleStatKnown`) under `obsMeasure z₀ (fun _ ↦ c) n`. -/
theorem isTightMeasureSet_multiscaleStatKnown {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (z₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ (obsMeasure z₀ (fun _ ↦ c) n).map
      (multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2))) := by
  refine isTightMeasureSet_of_eventual_tail (fun n ↦ obsMeasure z₀ (fun _ ↦ c) n)
    (fun n ↦ multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2))
    (fun n ↦ measurable_multiscaleStatKnown hψ.continuous hψ.abs_le_one (kernelScaleConst_pos hψ)
      n (c ^ 2) fun _ hp ↦ bigLambda_pos_of_mem_indexSet hψ hp) fun ε hε ↦ ?_
  obtain ⟨C_tail, hC_tail, htail⟩ := multiscaleStatKnown_tail_uniform hψ
  obtain ⟨C_low, _, hlow⟩ := exists_multiscaleStatKnown_lower_bound hψ
  let x : ℝ := max 0 (Real.log (C_tail / ε))
  have htail_le : C_tail * Real.exp (-x) ≤ ε := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    have hexp : C_tail / ε ≤ Real.exp x :=
      (Real.exp_log (div_pos hC_tail hε)).symm.trans_le (Real.exp_le_exp.mpr (le_max_right _ _))
    exact ((div_le_iff₀ hε).mp hexp).trans_eq (mul_comm _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * kernelScaleConst ψ)
  refine ⟨N₀, max C_low (chainConst0 + chainConst1 * x), fun n hn ↦ ?_⟩
  have hn_gt : 4 * kernelScaleConst ψ < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
  have hsub : {z | max C_low (chainConst0 + chainConst1 * x) <
      |multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2) z|} ⊆
      {z | chainConst0 + chainConst1 * x <
        multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2) z} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hlow_z := hlow n hn_gt (c ^ 2) z
    rcases le_or_gt 0 (multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2) z) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hz; linarith [le_max_right C_low (chainConst0 + chainConst1 * x)]
    · rw [abs_of_neg hneg] at hz; linarith [le_max_left C_low (chainConst0 + chainConst1 * x)]
  exact (measureReal_mono hsub).trans ((htail z₀ c hc n (le_max_left _ _)).trans htail_le)

/-! ### Theorem 2.1, boundedness of critical values, and non-asymptotic level -/

private lemma bddAbove_driftDiff (ψ : ℝ → ℝ) (K : ℝ) (n : ℕ) (cSq : ℝ) (z : Fin (n + 1) → ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦
      |localStat ψ n p.1 p.2 cSq z - localStat ψ n p.1 p.2 (estConstVarSq n z) z|) ''
        indexSet n K) := by
  let B (v : ℝ) : ℝ := if v = 0 then 0 else
    (1 / √2) * √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 - v) ^ 2) / |v|
  have hbd (v : ℝ) (p : ℝ × ℝ) : |localStat ψ n p.1 p.2 v z| ≤ B v := by
    rw [localStat_def]
    by_cases hv : v = 0
    · simp only [B, hv, zero_mul, div_zero, abs_zero, ↓reduceIte, le_refl]
    · by_cases hL : bigLambda ψ n p.1 p.2 = 0
      · rw [hL, mul_zero, div_zero, abs_zero]; dsimp [B]; split_ifs; positivity
      · have hLpos : 0 < bigLambda ψ n p.1 p.2 :=
          lt_of_le_of_ne (bigLambda_nonneg _ _ _ _) (Ne.symm hL)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun k ↦ lambdaCoeff ψ n p.1 p.2 k) (fun k ↦ (n : ℝ) * (discreteIncrement z k) ^ 2 - v)
        have hsum : |∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
            ((n : ℝ) * (discreteIncrement z k) ^ 2 - v)| ≤ bigLambda ψ n p.1 p.2 *
              √(∑ k : Fin n, ((n : ℝ) * (discreteIncrement z k) ^ 2 - v) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs, bigLambda_def, ← Real.sqrt_mul (bigLambdaSq_nonneg _ _ _ _)]
          exact Real.sqrt_le_sqrt (by rw [← bigLambdaSq_def] at hcs; exact hcs)
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2), abs_mul,
          abs_of_pos hLpos]; dsimp [B]; split_ifs
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
          (by positivity)).trans_eq (by field_simp [hLpos.ne', abs_ne_zero.mpr hv])
  refine ⟨B cSq + B (estConstVarSq n z), ?_⟩; rintro _ ⟨p, _, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hbd cSq p) (hbd (estConstVarSq n z) p))

private lemma multiscaleStat_le_driftDiff_add_known {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ x, |ψ x| ≤ 1) {K : ℝ} {n : ℕ} (hne : (indexSet n K).Nonempty) (cSq : ℝ)
    (z : Fin (n + 1) → ℝ) :
    multiscaleStat ψ K n z ≤ multiscaleDriftDiff ψ K n cSq z + multiscaleStatKnown ψ K n cSq z := by
  rw [multiscaleStat_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨p, hp, rfl⟩; dsimp only
  have h1 : localCorrectedStat ψ n p.1 p.2 (estConstVarSq n z) z ≤
      |localStat ψ n p.1 p.2 cSq z - localStat ψ n p.1 p.2 (estConstVarSq n z) z| +
        localCorrectedStat ψ n p.1 p.2 cSq z := by
    rw [localCorrectedStat_def, localCorrectedStat_def]
    linarith [abs_sub_abs_le_abs_sub (localStat ψ n p.1 p.2 (estConstVarSq n z) z)
      (localStat ψ n p.1 p.2 cSq z), abs_sub_comm (localStat ψ n p.1 p.2 cSq z)
      (localStat ψ n p.1 p.2 (estConstVarSq n z) z)]
  have h2 := multiscaleDriftDiff_def ψ K n cSq z ▸
    le_csSup (bddAbove_driftDiff ψ K n cSq z) ⟨p, hp, rfl⟩
  have h3 := multiscaleStatKnown_def ψ K n cSq z ▸
    le_csSup (bddAbove_localCorrectedStat hψ_meas hψ_bd K n cSq z) ⟨p, hp, rfl⟩
  linarith

private lemma isTightMeasureSet_multiscaleStat {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ)
    (z₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (obsMeasure z₀ (fun _ ↦ c) n).map (multiscaleStat ψ (kernelScaleConst ψ) n)) := by
  refine isTightMeasureSet_of_eventual_tail (fun n ↦ obsMeasure z₀ (fun _ ↦ c) n)
    (fun n ↦ multiscaleStat ψ (kernelScaleConst ψ) n)
    (fun n ↦ measurable_multiscaleStat_uncond ψ _ n) fun ε hε ↦ ?_
  obtain ⟨C_drift, _, hdrift⟩ := multiscaleDriftDiff_tail_uniform hψ z₀ hc (half_pos hε)
  obtain ⟨C_tail, hC_tail, hknown⟩ := multiscaleStatKnown_tail_uniform hψ
  obtain ⟨C_low, _, hlow⟩ := exists_multiscaleStatKnown_lower_bound hψ
  let x : ℝ := max 0 (Real.log (2 * C_tail / ε))
  have htail_le : C_tail * Real.exp (-x) ≤ ε / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    have hexp : 2 * C_tail / ε ≤ Real.exp x :=
      (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (le_max_right _ _))
    linarith [(div_le_iff₀ hε).mp hexp]
  let R : ℝ := max C_low (C_drift + (chainConst0 + chainConst1 * x))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * kernelScaleConst ψ)
  refine ⟨N₀, R, fun n hn ↦ ?_⟩
  have hn_gt : 4 * kernelScaleConst ψ < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
  have hne : (indexSet n (kernelScaleConst ψ)).Nonempty :=
    ⟨(1 / 2, 1 / 4), indexSet_half_quarter_mem (kernelScaleConst_pos hψ).le hn_gt⟩
  let E1 := {z : Fin (n + 1) → ℝ |
    C_drift < |multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2) z|}
  let E2 := {z : Fin (n + 1) → ℝ |
    chainConst0 + chainConst1 * x < multiscaleStatKnown ψ (kernelScaleConst ψ) n (c ^ 2) z}
  have hsub : {z | R < |multiscaleStat ψ (kernelScaleConst ψ) n z|} ⊆ E1 ∪ E2 := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, mem_union, E1, E2] at hz ⊢
    have hlow_z : -C_low ≤ multiscaleStat ψ (kernelScaleConst ψ) n z := by
      simpa [multiscaleStat_def, multiscaleStatKnown_def] using hlow n hn_gt (estConstVarSq n z) z
    have hstat_gt : R < multiscaleStat ψ (kernelScaleConst ψ) n z := by
      rcases le_or_gt 0 (multiscaleStat ψ (kernelScaleConst ψ) n z) with hnn | hneg
      · rwa [abs_of_nonneg hnn] at hz
      · rw [abs_of_neg hneg] at hz
        linarith [le_max_left C_low (C_drift + (chainConst0 + chainConst1 * x))]
    have hsplit := multiscaleStat_le_driftDiff_add_known hψ.continuous.measurable hψ.abs_le_one
      hne (c ^ 2) z
    by_contra hnot; push Not at hnot
    have hdd : multiscaleDriftDiff ψ (kernelScaleConst ψ) n (c ^ 2) z ≤ C_drift :=
      (le_abs_self _).trans hnot.1
    linarith [le_max_right C_low (C_drift + (chainConst0 + chainConst1 * x))]
  exact (measureReal_mono hsub).trans ((measureReal_union_le E1 E2).trans
    ((add_le_add (hdrift n) ((hknown z₀ c hc n (le_max_left _ _)).trans htail_le)).trans_eq
      (add_halves ε)))

/-- **Calibration and tightness of the multiscale test statistic** (Theorem 2.1): for any
admissible kernel `ψ`, there exists `K > 0` (given by `kernelScaleConst ψ`) such that
`1 / n ≤ Λ_n(t, h)^2` for all `(t, h) ∈ 𝒯_n(K)` and, for every initial value `z₀` and constant
volatility `c > 0`, the pushforward laws of `multiscaleStat ψ K n` under
`obsMeasure z₀ (fun _ ↦ c) n` are tight. -/
theorem thm_tightness {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    ∃ K > 0, (∀ (n : ℕ) (p : ℝ × ℝ), p ∈ indexSet n K → 1 / (n : ℝ) ≤ bigLambdaSq ψ n p.1 p.2) ∧
      ∀ (z₀ c : ℝ), 0 < c →
        IsTightMeasureSet (Set.range fun n : ℕ ↦
          (obsMeasure z₀ (fun _ ↦ c) n).map (multiscaleStat ψ K n)) :=
  ⟨kernelScaleConst ψ, kernelScaleConst_pos hψ, fun _ _ hp ↦ bigLambdaSq_ge_inv_n hψ hp,
    fun z₀ _ hc ↦ isTightMeasureSet_multiscaleStat hψ z₀ hc⟩

/-- Corollary matching the literal paper formulation of Theorem 2.1 (`ψ x ≤ 1` for all `x ≠ 1`):
continuity and support in `[-1, 1]` imply `ψ 1 = 0 ≤ 1`, yielding admissibility and tightness. -/
theorem thm_tightness_paper {ψ : ℝ → ℝ} (h_nonneg : ∀ x, 0 ≤ ψ x) (h_zero : ψ 0 = 1)
    (h_le_one : ∀ x ≠ 1, ψ x ≤ 1) (h_supp : Function.support ψ ⊆ Icc (-1 : ℝ) 1)
    (h_bv : BoundedVariationOn ψ univ)
    (h_hold : ∃ β : ℝ≥0, 0 < β ∧ β ≤ 1 ∧ HolderWith 1 β ψ) :
    ∃ K > 0, (∀ (n : ℕ) (p : ℝ × ℝ), p ∈ indexSet n K → 1 / (n : ℝ) ≤ bigLambdaSq ψ n p.1 p.2) ∧
      ∀ (z₀ c : ℝ), 0 < c →
        IsTightMeasureSet (Set.range fun n : ℕ ↦
          (obsMeasure z₀ (fun _ ↦ c) n).map (multiscaleStat ψ K n)) := by
  obtain ⟨β, hβ0, hβ1, hβhold⟩ := h_hold
  have hψ1 : ψ 1 = 0 := tendsto_nhds_unique
    (((hβhold.continuous hβ0).continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 1)))
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
      by_contra fun hne ↦ (hy : 1 < y).not_ge (h_supp (Function.mem_support.mpr (Ne.symm hne))).2))
  have h_all_le : ∀ x, ψ x ≤ 1 :=
    fun x ↦ if hx1 : x = 1 then by linarith [hx1 ▸ hψ1] else h_le_one x hx1
  exact thm_tightness (isAdmissibleKernel_iff.mpr
    ⟨h_nonneg, h_zero, h_all_le, h_supp, h_bv, ⟨β, hβ0, hβ1, hβhold⟩⟩)

/-- Uniform boundedness of the critical values `critValue ψ (kernelScaleConst ψ) α n` for any
admissible kernel `ψ` and significance level `α ∈ (0, 1)`. -/
theorem critValue_bdd {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M > 0, ∀ n : ℕ, |critValue ψ (kernelScaleConst ψ) α n| ≤ M := by
  let μ : ℕ → Measure ℝ := fun n ↦
    (obsMeasure 0 (fun _ ↦ 1) n).map (multiscaleStat ψ (kernelScaleConst ψ) n)
  have htight := isTightMeasureSet_multiscaleStat hψ 0 zero_lt_one
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt] at htight
  let ε : ℝ := min α (1 - α) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity [sub_pos.mpr hα1]
  have hε_lt_α : ε ≤ α := by dsimp [ε]; linarith [min_le_left α (1 - α)]
  have hε_lt_one_sub : ε < 1 - α := by
    have hmin : 0 < min α (1 - α) := lt_min hα0 (sub_pos.mpr hα1)
    dsimp [ε]; linarith [min_le_right α (1 - α)]
  obtain ⟨M₀, hM₀⟩ :=
    ENNReal.tendsto_atTop_zero.mp htight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε_pos)
  let M : ℝ := max M₀ 0 + 1; refine ⟨M, by positivity, fun n ↦ ?_⟩
  have hm_meas : Measurable (multiscaleStat ψ (kernelScaleConst ψ) n) :=
    measurable_multiscaleStat_uncond ψ _ n
  let ν := μ n
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance
  have htail : ν.real {x | max M₀ 0 < |x|} ≤ ε := by
    have hν_le : ν {x | max M₀ 0 < ‖x‖} ≤ ENNReal.ofReal ε :=
      (le_iSup₂ (f := fun (ρ : Measure ℝ) (_ : ρ ∈ Set.range μ) ↦ ρ {x | max M₀ 0 < ‖x‖})
        (μ n) ⟨n, rfl⟩).trans (hM₀ (max M₀ 0) (le_max_left _ _))
    simpa only [measureReal_def, Real.norm_eq_abs, ENNReal.toReal_ofReal hε_pos.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hν_le
  have hup : ν.quantile (1 - α) ≤ M := by
    rw [Measure.quantile_le_iff ν (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
    have hIoi : ν.real (Ioi M) ≤ ε := (measureReal_mono fun x hx ↦ by
      rw [mem_Ioi] at hx; change max M₀ 0 < |x|; dsimp [M] at hx
      linarith [le_abs_self x]).trans htail
    rw [← sub_le_sub_iff_left 1, ← Measure.measureReal_Ioi_eq_one_sub_cdf] at *; linarith
  have hlo : -M ≤ ν.quantile (1 - α) := by
    refine ((Measure.lt_quantile_iff ν (sub_pos.mpr hα1) (sub_lt_self 1 hα0)).mpr ?_).le
    rw [cdf_eq_real]
    have hIic : ν.real (Iic (-M)) ≤ ε := (measureReal_mono fun x hx ↦ by
      rw [mem_Iic] at hx; change max M₀ 0 < |x|; dsimp [M] at hx
      linarith [neg_le_abs x]).trans htail
    linarith
  rw [critValue_def]; exact abs_le.mpr ⟨hlo, hup⟩

/-- Every multiscale test `multiscaleTest ψ K α n` is a valid `[0, 1]`-valued measurable
randomized test. -/
theorem isRandomizedTest_multiscaleTest (ψ : ℝ → ℝ) (K α : ℝ) (n : ℕ) :
    IsRandomizedTest (multiscaleTest ψ K α n) := by
  rw [isRandomizedTest_iff]; refine ⟨?_, fun z ↦ ?_⟩
  · rw [show multiscaleTest ψ K α n = fun z ↦
        if critValue ψ K α n < multiscaleStat ψ K n z then 1 else 0 from
      funext (multiscaleTest_def ψ K α n)]
    exact Measurable.ite
      (measurableSet_lt measurable_const (measurable_multiscaleStat_uncond ψ K n))
      measurable_const measurable_const
  · rw [multiscaleTest_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- **Non-asymptotic uniform level bound**: for every sample size `n`, every significance level
`α > 0`, and every constant volatility `c > 0`, the rejection probability of
`multiscaleTest ψ K α n` under `obsMeasure z₀ (fun _ ↦ c) n` is at most `α`. -/
theorem multiscaleTest_level_le (ψ : ℝ → ℝ) (K α : ℝ) (hα : 0 < α) (n : ℕ)
    (z₀ c : ℝ) (hc : 0 < c) :
    testPower (multiscaleTest ψ K α n) (obsMeasure z₀ (fun _ ↦ c) n) ≤ α := by
  classical
  let P := obsMeasure z₀ (fun _ ↦ c) n; let P₁ := obsMeasure 0 (fun _ ↦ 1) n
  let T := multiscaleStat ψ K n; let κ := critValue ψ K α n
  have hT : Measurable T := measurable_multiscaleStat_uncond ψ K n
  have hfun : multiscaleTest ψ K α n = (T ⁻¹' Ioi κ).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) := by
    ext z; rw [multiscaleTest_def, Set.indicator_apply]; by_cases h : κ < T z <;> simp [h, T, κ]
  rw [testPower_def, hfun, integral_indicator_one (measurableSet_Ioi.preimage hT),
    ← map_measureReal_apply hT measurableSet_Ioi,
    show P.map T = P₁.map T from obsMeasure_map_multiscaleStat_const ψ K n z₀ hc]
  have _ : IsProbabilityMeasure (P₁.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hq : 1 - α ≤ cdf (P₁.map T) κ := by
    dsimp [κ]; rw [critValue_def]; exact Measure.le_cdf_quantile (P₁.map T) (sub_lt_self 1 hα)
  linarith

end Papers.arxiv_2604_25668

end
end
