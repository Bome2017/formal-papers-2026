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
public import Papers.arxiv_2604_25668.HolderBounds
public import Papers.arxiv_2604_25668.KernelAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Source Statement Discrepancies and Counterexamples

Provides explicit Lean-verified counterexamples documenting four statement and proof discrepancies
in the source preprint (`arXiv:2604.25668`):

1. **Unguarded Rohde interval lemma (`\label{lem:rohde1}`, L444–448)**: without an explicit
   supremum bound `M` on `|f(x^*)|` and `a`-dependence of the constant `c`, the literal
   conclusion `λ(I(f)) ≥ c |f(x^*)|^{1/β}` cannot hold on `[-a, a]`, because any subinterval of
   `[-a, a]` has length at most `2 * a`, whereas a constant function `f ≡ M` belongs to
   `HolderClass β L` with `c * M^{1/β} > 2 * a` for large `M`, and even when `|f(x^*)| ≤ 1`,
   taking `a = min 1 (c / 4)` with `f ≡ 1` violates the length bound unless `c` depends on `a`.
2. **Domain half-width `a`-dependence in Lemma 4.2 (`\label{lem:rohde2}`, L452–458)**: Lemma 4.2
   states `c = c(β, L)` independent of `a` under `|f(x^*)| ≤ 1`, which fails when `β > 1` on the
   linear function `f(x) = x / a` with `a = min 1 (c / 4)`.
3. **Missing positive lower bound on `b_n` in Lemma 3.2 (`\label{lemma:hypotheses_Hölder}`,
   L386–388)**: assuming only that `(b_n)` is a bounded sequence (without `0 < b_min ≤ b_n`)
   allows `b_n → 0` at rate `log n / n` so that the bandwidth `h_n^{b_n} = 1 / 10` stays bounded
   away from zero and `(σ_{n,j}^{b_n})^2 / ‖σ_{n,j}^{b_n}‖_{L^2}^2 ∉ HolderClass 1 1`.
4. **Non-differentiability of `F(x, y, z)` in Lemma 3.3 proof (`\label{lemma:hypotheses_solution}`,
   L665–669)**: when `0 < β < 1` and `0 < L`, the paper's `F(x, y, z)` contains the fractional
   power `x ^ β`, so `x ↦ F(x, 0, 1)` has right difference quotient tending to `+∞` as `x → 0⁺`
   and is not differentiable at `0`.

## Main declarations

* `Papers.«arxiv-2604.25668».erratum_rohde1_unguarded`: counterexample to the unguarded statement
  of Lemma 4.1 for arbitrary `(β, L, a, c)` with `β, a, c > 0`.
* `Papers.«arxiv-2604.25668».erratum_rohde1_a_dependence`: counterexample showing that even under
  `|f(x^*)| ≤ 1`, the constant `c` in Lemma 4.1 must depend on `a`.
* `Papers.«arxiv-2604.25668».erratum_rohde2_a_dependence`: counterexample showing that for
  `β > 1`, the constant `c` in Lemma 4.2 must also depend on `a`.
* `Papers.«arxiv-2604.25668».erratum_rohde1_repaired_on_const`: verification that
  `rohde1_of_holderClass` from `HolderBounds` holds on the constant witness using
  `rohdeIntervalConst a M β L`.
* `Papers.«arxiv-2604.25668».erratum_hypotheses_holder_without_lower_bound`,
  `Papers.«arxiv-2604.25668».erratum_hypotheses_holder_center_without_lower_bound`:
  counterexamples showing Lemma 3.2 fails for positive bounded sequences `b_n → 0` without a
  uniform positive lower bound `0 < b_min ≤ b_n`.
* `Papers.«arxiv-2604.25668».paperImplicitF`,
  `Papers.«arxiv-2604.25668».paperImplicitF_def`,
  `Papers.«arxiv-2604.25668».paperImplicitF_zero_zero_one`,
  `Papers.«arxiv-2604.25668».erratum_paperImplicitF_not_differentiableAt`: verbatim formula for
  `F(x, y, z)` from L665–667 and proof that `x ↦ F(x, 0, 1)` is not differentiable at `0` for
  `0 < β < 1` and `0 < L`.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Lemma 3.2 (`\label{lemma:hypotheses_Hölder}`,
  L386–388), Lemma 3.3 (`\label{lemma:hypotheses_solution}`) proof (`F(x, y, z)`, L665–669),
  Lemma 4.1 (`\label{lem:rohde1}`, L444–448), and Lemma 4.2 (`\label{lem:rohde2}`, L452–458).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Counterexamples to unguarded Lemmas 4.1–4.2 (`\label{lem:rohde1}`, `\label{lem:rohde2}`) -/

private lemma const_mem_holderClass {β L M : ℝ} :
    (fun _ : ℝ ↦ M) ∈ HolderClass β L := by
  rw [mem_holderClass_iff]
  refine ⟨contDiff_const, fun x y ↦ ?_⟩
  simp only [iteratedDeriv_const, edist_self, zero_le]

private lemma interval_length_le_two_mul {a u v : ℝ} (ha : 0 < a)
    (huv : Icc u v ⊆ Icc (-a) a) : v - u ≤ 2 * a := by
  rcases le_or_gt u v with hle | hlt
  · have hu : u ∈ Icc (-a) a := huv (left_mem_Icc.mpr hle)
    have hv : v ∈ Icc (-a) a := huv (right_mem_Icc.mpr hle)
    linarith [hu.1, hv.2]
  · linarith

/-- Counterexample showing that without an upper bound `M` on `|f(x^*)|` (or `a`-dependence in
`c`), the unguarded statement of Lemma 4.1 (`\label{lem:rohde1}`) fails for all `β, a, c > 0`
(and all `L : ℝ`, in particular `L > 0`): taking `f ≡ M` with `M > (2 * a / c) ^ β` yields
`f ∈ HolderClass β L` with maximizer `0 ∈ [-a, a]` and `0 < |f(0)|`, while every closed
subinterval `[u, v] ⊆ [-a, a]` has length `v - u ≤ 2 * a < c * |f(0)| ^ (1 / β)`. -/
theorem erratum_rohde1_unguarded (β L a c : ℝ) (hβ : 0 < β) (ha : 0 < a) (hc : 0 < c) :
    ∃ (f : ℝ → ℝ) (xStar : ℝ),
      f ∈ HolderClass β L ∧ xStar ∈ Icc (-a) a ∧
      (∀ x ∈ Icc (-a) a, |f x| ≤ |f xStar|) ∧ 0 < |f xStar| ∧
      ∀ u v : ℝ, Icc u v ⊆ Icc (-a) a →
        (∀ x ∈ Icc u v, (1 / 2 : ℝ) * |f xStar| ≤ |f x|) →
        v - u < c * |f xStar| ^ (1 / β) := by
  let M : ℝ := (2 * a / c) ^ β + 1
  have hbase_nn : 0 ≤ 2 * a / c := by positivity
  have hM_gt : (2 * a / c) ^ β < M := lt_add_one _
  have hM_pos : 0 < M := lt_of_le_of_lt (Real.rpow_nonneg hbase_nn β) hM_gt
  refine ⟨fun _ ↦ M, 0, const_mem_holderClass, ⟨by linarith, ha.le⟩, fun _ _ ↦ le_rfl,
    by rwa [abs_of_pos hM_pos], fun u v huv _ ↦ ?_⟩
  have hlen : v - u ≤ 2 * a := interval_length_le_two_mul ha huv
  have hrpow : 2 * a / c < M ^ (1 / β) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn β) hM_gt (one_div_pos.mpr hβ)
    rwa [← Real.rpow_mul hbase_nn, mul_one_div_cancel hβ.ne', Real.rpow_one] at hlt
  have hmul : 2 * a < c * M ^ (1 / β) := by
    rw [div_lt_iff₀ hc] at hrpow
    linarith
  simpa only [abs_of_pos hM_pos] using hlen.trans_lt hmul

/-- Counterexample showing that even when restricted to functions satisfying `|f(x^*)| ≤ 1`, the
width constant `c` in Lemma 4.1 (`\label{lem:rohde1}`) must depend on the interval half-width `a`:
for every `c > 0` (and arbitrary `β, L : ℝ`, in particular `β, L > 0`), taking `a = min 1 (c / 4)`
and `f ≡ 1` gives `0 < |f(0)| ≤ 1`, yet every `[u, v] ⊆ [-a, a]` has
`v - u ≤ 2 * a < c * |f(0)| ^ (1 / β)`. -/
theorem erratum_rohde1_a_dependence (β L c : ℝ) (hc : 0 < c) :
    ∃ a > 0, ∃ (f : ℝ → ℝ) (xStar : ℝ),
      f ∈ HolderClass β L ∧ xStar ∈ Icc (-a) a ∧
      (∀ x ∈ Icc (-a) a, |f x| ≤ |f xStar|) ∧ 0 < |f xStar| ∧ |f xStar| ≤ 1 ∧
      ∀ u v : ℝ, Icc u v ⊆ Icc (-a) a →
        (∀ x ∈ Icc u v, (1 / 2 : ℝ) * |f xStar| ≤ |f x|) →
        v - u < c * |f xStar| ^ (1 / β) := by
  let a : ℝ := min 1 (c / 4)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha_le : a ≤ c / 4 := min_le_right _ _
  refine ⟨a, ha, fun _ ↦ 1, 0, const_mem_holderClass, ⟨by linarith, ha.le⟩,
    fun _ _ ↦ le_rfl, by norm_num, by norm_num, fun u v huv _ ↦ ?_⟩
  have hlen : v - u ≤ 2 * a := interval_length_le_two_mul ha huv
  have hlt : 2 * a < c := by linarith
  simpa only [abs_one, Real.one_rpow, mul_one] using hlen.trans_lt hlt

/-- Counterexample showing that for `β > 1`, the width constant `c` in Lemma 4.2
(`\label{lem:rohde2}`) must also depend on the interval half-width `a`: for every `β > 1`,
`L : ℝ`, and `c > 0`, taking `a = min 1 (c / 4)`, `f x = x / a`, and `xStar = a` gives
`f ∈ HolderClass β L` (and `HolderClassOn β L (Icc (-a) a)`),
`|f xStar| = sup_{t ∈ [-a, a]} |f t| = 1 ≤ 1`, and
`0 ∈ [-a, a] ∩ [xStar - c * |f xStar| ^ (1 / β), xStar + c * |f xStar| ^ (1 / β)]` with
`|f 0| = 0 < (1 / 2) * |f xStar|`. -/
theorem erratum_rohde2_a_dependence (β L c : ℝ) (hβ : 1 < β) (hc : 0 < c) :
    ∃ a > 0, ∃ (f : ℝ → ℝ) (xStar : ℝ),
      f ∈ HolderClass β L ∧ f ∈ HolderClassOn β L (Icc (-a) a) ∧ xStar ∈ Icc (-a) a ∧
      (∀ t ∈ Icc (-a) a, |f t| ≤ |f xStar|) ∧ |f xStar| = 1 ∧
      ∃ x ∈ Icc (-a) a ∩
          Icc (xStar - c * |f xStar| ^ (1 / β)) (xStar + c * |f xStar| ^ (1 / β)),
        |f x| < (1 / 2 : ℝ) * |f xStar| := by
  let a : ℝ := min 1 (c / 4)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha_le : a ≤ c / 4 := min_le_right _ _
  let f : ℝ → ℝ := fun x ↦ x / a
  have hceil : 1 < Nat.ceil β := by
    have h1 : (1 : ℝ) < (Nat.ceil β : ℝ) := hβ.trans_le (Nat.le_ceil β)
    exact_mod_cast h1
  have hfloor_pos : 1 ≤ strictFloor β := by
    rw [strictFloor_def]
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : strictFloor β ≠ 0)
  have hderiv : deriv f = fun _ ↦ 1 / a := funext fun x ↦ by
    simpa only [one_div] using ((hasDerivAt_id' x).div_const a).deriv
  have hf_hold : f ∈ HolderClass β L := by
    rw [mem_holderClass_iff]
    refine ⟨contDiff_id.div_const a, fun x y ↦ ?_⟩
    rw [hk, iteratedDeriv_succ', hderiv]
    simp only [iteratedDeriv_const, edist_self, zero_le]
  have hf_holdOn : f ∈ HolderClassOn β L (Icc (-a) a) :=
    holderClass_subset_holderClassOn_Icc (by linarith) hf_hold
  have hfa : |f a| = 1 := by
    dsimp only [f]
    rw [div_self ha.ne', abs_one]
  refine ⟨a, ha, f, a, hf_hold, hf_holdOn, ⟨by linarith, le_rfl⟩, fun t ht ↦ ?_, hfa, 0, ?_, ?_⟩
  · rw [hfa]
    dsimp only [f]
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact abs_le.mpr ht
  · rw [hfa, Real.one_rpow, mul_one]
    exact ⟨⟨by linarith, ha.le⟩, ⟨by linarith, by linarith⟩⟩
  · dsimp only [f]
    rw [hfa, zero_div, abs_zero]
    norm_num

/-- Repaired companion check: when the supremum bound `|f(0)| ≤ M` and `a`-dependent constant
`rohdeIntervalConst a M β L` from `HolderBounds` are included, `rohde1_of_holderClass` applies
directly to the constant counterexample `f ≡ M`. -/
theorem erratum_rohde1_repaired_on_const {a M β L : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hβ : 0 < β) (hL : 0 < L) :
    ∃ u v : ℝ, -a ≤ u ∧ u ≤ v ∧ v ≤ a ∧
      rohdeIntervalConst a M β L * |(fun _ : ℝ ↦ M) 0| ^ (1 / β) ≤ v - u ∧
      ∀ x ∈ Icc u v, (1 / 2 : ℝ) * |(fun _ : ℝ ↦ M) 0| ≤ |(fun _ : ℝ ↦ M) x| :=
  rohde1_of_holderClass ha hM hβ hL const_mem_holderClass ⟨by linarith, ha.le⟩
    (fun _ _ ↦ le_rfl) (by simpa only [abs_of_pos hM] using le_rfl)

/-! ### Counterexamples to Lemma 3.2 without `0 < b_min ≤ b_n` -/

private lemma lowerHypSigma_const_bw_invalid {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (ht : t ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    let σ := lowerHypSigma 1 1 ε (1 / 10) t
    IsValidVolatility σ ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClassOn 1 1 (Icc (0 : ℝ) 1) ∧
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClass 1 1 := by
  let h₀ : ℝ := 1 / 10
  let σ : ℝ → ℝ := lowerHypSigma 1 1 ε h₀ t
  let a : ℝ := (1 / 2 : ℝ) * (1 - ε) * h₀
  have hh₀ : 0 < h₀ := by norm_num
  have ha_ge : (999 / 20000 : ℝ) ≤ a := by dsimp [a, h₀]; linarith
  have ha_le : a ≤ (1 / 20 : ℝ) := by dsimp [a, h₀]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha_ge
  have hσ_eq (s : ℝ) : σ s = 1 + a * optKernel 1 ((s - t) / h₀) := by
    dsimp only [σ, a]; rw [lowerHypSigma_def, Real.rpow_one]
  have hσ_cont : Continuous σ := (funext hσ_eq : σ = _).symm ▸
    continuous_const.add (continuous_const.mul ((continuous_optKernel zero_lt_one).comp
      ((continuous_id.sub continuous_const).div_const h₀)))
  have hσ_ge_one (s : ℝ) : 1 ≤ σ s := by
    rw [hσ_eq]; linarith [mul_nonneg ha_pos.le (optKernel_nonneg (x := (s - t) / h₀) zero_le_one)]
  have hvalid : IsValidVolatility σ := isValidVolatility_iff.mpr ⟨hσ_cont.measurable,
    fun s _ ↦ lt_of_lt_of_le zero_lt_one (hσ_ge_one s),
    (hσ_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩
  have hU_ge_one : 1 ≤ unitL2Sq σ := by
    rw [unitL2Sq_def]
    simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one] using
      setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
        (isValidVolatility_iff.mp hvalid).2.2 measurableSet_Ioc fun s _ ↦
        one_le_pow₀ (hσ_ge_one s)
  have hU_pos : 0 < unitL2Sq σ := by linarith
  have hI_sub : Icc (t - h₀) (t + h₀) ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦
    ⟨lt_of_lt_of_le (by dsimp [h₀]; linarith [ht.1]) hs.1,
      hs.2.trans (by dsimp [h₀]; linarith [ht.2])⟩
  have hsq_le (s : ℝ) :
      (σ s) ^ 2 ≤ 1 + (Icc (t - h₀) (t + h₀)).indicator (fun _ ↦ 2 * a + a ^ 2) s := by
    by_cases hs : s ∈ Icc (t - h₀) (t + h₀)
    · rw [Set.indicator_of_mem hs]
      have hσ_le : σ s ≤ 1 + a := by
        rw [hσ_eq]; linarith [mul_le_of_le_one_right ha_pos.le (optKernel_le_one 1 ((s - t) / h₀))]
      nlinarith [hσ_ge_one s]
    · rw [Set.indicator_of_notMem hs, add_zero]
      have hgt : 1 < |(s - t) / h₀| := by
        rw [abs_div, abs_of_pos hh₀, one_lt_div hh₀, lt_abs]
        rcases not_and_or.mp hs with hlt | hgt'
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      have h0 : optKernel 1 ((s - t) / h₀) = 0 := optKernel_eq_zero_of_one_lt hgt
      rw [hσ_eq, h0, mul_zero, add_zero, one_pow]
  have hU_le : unitL2Sq σ ≤ 2041 / 2000 := by
    let ind : ℝ → ℝ := (Icc (t - h₀) (t + h₀)).indicator (fun _ ↦ 2 * a + a ^ 2)
    have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) 1) :=
      integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne
    have hind_int : IntegrableOn ind (Ioc (0 : ℝ) 1) :=
      (integrableOn_const (C := 2 * a + a ^ 2) measure_Ioc_lt_top.ne).indicator
        measurableSet_Icc
    have hsum_int : IntegrableOn (fun s ↦ 1 + ind s) (Ioc (0 : ℝ) 1) := h1_int.add hind_int
    have hmono := setIntegral_mono_on (isValidVolatility_iff.mp hvalid).2.2 hsum_int
      measurableSet_Ioc fun s _ ↦ hsq_le s
    have hind_eq : ∫ s in Ioc (0 : ℝ) 1, ind s = (1 / 5 : ℝ) * (2 * a + a ^ 2) := by
      dsimp only [ind]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hI_sub,
        setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      have hlen : t + h₀ - (t - h₀) = 1 / 5 := by dsimp [h₀]; ring
      rw [hlen]
    rw [unitL2Sq_def]
    calc
      ∫ s in Ioc (0 : ℝ) 1, (σ s) ^ 2
          ≤ ∫ s in Ioc (0 : ℝ) 1, 1 + ind s := hmono
      _ = (∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ)) + ∫ s in Ioc (0 : ℝ) 1, ind s :=
            integral_add h1_int hind_int
      _ = 1 + (1 / 5 : ℝ) * (2 * a + a ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
              sub_zero, mul_one, hind_eq]
      _ ≤ 1 + (1 / 5 : ℝ) * (2 * (1 / 20 : ℝ) + (1 / 20 : ℝ) ^ 2) := by nlinarith
      _ = 2041 / 2000 := by norm_num
  have hnot_on : (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClassOn 1 1 (Icc (0 : ℝ) 1) := by
    intro hmem
    rw [mem_holderClassOn_iff, strictFloor_eq_zero zero_lt_one le_rfl] at hmem
    have hhold := hmem.2
    simp only [Nat.cast_zero, sub_zero, Real.toNNReal_one, iteratedDerivWithin_zero] at hhold
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hth01 : t - h₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [h₀]; linarith [ht.1], by dsimp [h₀]; linarith [ht.2]⟩
    have hdist := hhold.dist_le ht01 hth01
    rw [NNReal.coe_one, one_mul, Real.rpow_one, Real.dist_eq, Real.dist_eq,
      show t - (t - h₀) = h₀ by ring, abs_of_pos hh₀] at hdist
    have hσ_t : σ t = 1 + a := by
      rw [hσ_eq, sub_self, zero_div, optKernel_zero zero_lt_one, mul_one]
    have hσ_th : σ (t - h₀) = 1 := by
      rw [hσ_eq, show t - h₀ - t = -h₀ by ring, neg_div, div_self hh₀.ne',
        optKernel_def]
      norm_num
    rw [← sub_div, hσ_t, hσ_th, one_pow, show (1 + a) ^ 2 - 1 = 2 * a + a ^ 2 by ring,
      abs_div, abs_of_pos (by nlinarith : 0 < 2 * a + a ^ 2), abs_of_pos hU_pos,
      div_le_iff₀ hU_pos] at hdist
    have hupp : h₀ * unitL2Sq σ ≤ (2041 / 20000 : ℝ) := by dsimp [h₀]; linarith
    have hlow : (2041 / 20000 : ℝ) < 2 * a + a ^ 2 := by nlinarith
    exact (hlow.trans_le (hdist.trans hupp)).false
  exact ⟨hvalid, hnot_on, fun hfull ↦
    hnot_on (holderClass_subset_holderClassOn_Icc zero_lt_one hfull)⟩

private lemma bSeq_properties :
    let b : ℕ → ℝ := fun n ↦
      if n < 2 then 1 else (optConst 1 1) ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / (1 / 10 : ℝ) ^ 3
    (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧ (∃ B : ℝ, ∀ n, |b n| ≤ B) ∧
      ∀ n, 2 ≤ n → lowerBandwidth 1 1 (b n) n = 1 / 10 := by
  let h₀ : ℝ := 1 / 10
  let C : ℝ := optConst 1 1
  let b : ℕ → ℝ := fun n ↦
    if n < 2 then 1 else C ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / h₀ ^ 3
  have hC : 0 < C := optConst_pos zero_lt_one zero_lt_one
  have hh₀ : 0 < h₀ := by norm_num
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by
    dsimp only [b]
    split_ifs with hn
    · exact zero_lt_one
    · have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h0 := ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_one] using h0
    have hmul : Tendsto (fun n : ℕ ↦ (C ^ 3 / h₀ ^ 3) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_div.const_mul (C ^ 3 / h₀ ^ 3)
    refine hmul.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    dsimp only [b]
    simp only [Nat.not_lt.mpr hn, ↓reduceIte]
    ring
  have hb_bdd : ∃ B : ℝ, ∀ n, |b n| ≤ B := by
    refine ⟨max 1 (C ^ 3 / h₀ ^ 3), fun n ↦ ?_⟩
    rw [abs_of_pos (hb_pos n)]
    dsimp only [b]
    split_ifs with hn
    · exact le_max_left _ _
    · have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hlog_le
      calc
        C ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / h₀ ^ 3
            = (C ^ 3 / h₀ ^ 3) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
        _ ≤ (C ^ 3 / h₀ ^ 3) * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = C ^ 3 / h₀ ^ 3 := mul_one _
        _ ≤ max 1 (C ^ 3 / h₀ ^ 3) := le_max_right _ _
  have hbw : ∀ n, 2 ≤ n → lowerBandwidth 1 1 (b n) n = h₀ := fun n hn ↦ by
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [b]
    rw [lowerBandwidth_def]
    simp only [Nat.not_lt.mpr hn, ↓reduceIte]
    have hbase1 : (C / 1) ^ (1 / (1 : ℝ)) = C := by norm_num
    have hfrac : Real.log (n : ℝ) /
        (C ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / h₀ ^ 3 * (n : ℝ)) = (h₀ / C) ^ 3 := by
      field_simp [hlog.ne', hC.ne', hh₀.ne', hn_pos.ne']
    have hrpow : ((h₀ / C) ^ 3) ^ (1 / (2 * (1 : ℝ) + 1)) = h₀ / C := by
      rw [show (2 * (1 : ℝ) + 1) = (3 : ℝ) by norm_num, ← Real.rpow_natCast (h₀ / C) 3,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_one_div_cancel (by norm_num),
        Real.rpow_one]
    change (C / 1) ^ (1 / (1 : ℝ)) *
      (Real.log (n : ℝ) /
        (C ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / h₀ ^ 3 * (n : ℝ))) ^ (1 / (2 * (1 : ℝ) + 1)) = h₀
    rw [hbase1, hfrac, hrpow]
    field_simp [hC.ne']
  exact ⟨hb_pos, hb_lim, hb_bdd, hbw⟩

private lemma epsSeq_properties :
    let ε : ℕ → ℝ := fun n ↦ (Real.log ((n : ℝ) + 2)) ^ (-(1 / 4 : ℝ))
    (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop := by
  let ε : ℕ → ℝ := fun n ↦ (Real.log ((n : ℝ) + 2)) ^ (-(1 / 4 : ℝ))
  have hlog2 (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hlog_add2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_add2
  have hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_add2).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2))
    have hlog_le : (1 / 2 : ℝ) * Real.log ((n : ℝ) + 2) ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity)
        (show (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])
      rw [Real.log_pow, Nat.cast_ofNat] at h
      linarith
    have he2 : (ε n) ^ 2 = (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [ε]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hlog2 n).le, Nat.cast_ofNat]
      norm_num
    exact calc
      (1 / 2 : ℝ) * (Real.log ((n : ℝ) + 2) ^ (1 / 2 : ℝ))
          = (1 / 2 : ℝ) * (Real.log ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ) + 1)) := by norm_num
      _ = (ε n) ^ 2 * ((1 / 2 : ℝ) * Real.log ((n : ℝ) + 2)) := by
          rw [Real.rpow_add (hlog2 n), Real.rpow_one, ← he2]; ring
      _ ≤ (ε n) ^ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
  exact ⟨fun n ↦ Real.rpow_pos_of_pos (hlog2 n) _, hε_lim, hε_log⟩

/-- Counterexample showing that Lemma 3.2 (`\label{lemma:hypotheses_Hölder}`) fails if `(b_n)` is
assumed only to be a bounded sequence without a uniform positive lower bound `0 < b_min ≤ b_n`:
taking `β = 1`, `L = 1`, `ε n = (log (n + 2)) ^ (-1 / 4)`, `t = 1 / 2 ∈ (0, 1)`, and
`b n = (optConst 1 1) ^ 3 * (log n / n) / (1 / 10) ^ 3` (`n ≥ 2`, `b 0 = b 1 = 1`) yields a
positive bounded sequence `b n → 0` for which `lowerBandwidth 1 1 (b n) n = 1 / 10` for all
`n ≥ 2`, `σ = lowerHypSigma 1 1 (ε n) (lowerBandwidth 1 1 (b n) n) t` is valid, yet
`(fun s ↦ (σ s) ^ 2 / unitL2Sq σ)` eventually fails both `HolderClassOn 1 1 (Icc 0 1)` and
`HolderClass 1 1`. -/
theorem erratum_hypotheses_holder_without_lower_bound :
    ∃ (b ε : ℕ → ℝ) (t : ℝ),
      (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧ (∃ B : ℝ, ∀ n, |b n| ≤ B) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop ∧
      t ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ n : ℕ in atTop,
        let σ := lowerHypSigma 1 1 (ε n) (lowerBandwidth 1 1 (b n) n) t
        IsValidVolatility σ ∧
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClassOn 1 1 (Icc (0 : ℝ) 1) ∧
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClass 1 1 := by
  let b : ℕ → ℝ := fun n ↦
    if n < 2 then 1 else (optConst 1 1) ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / (1 / 10 : ℝ) ^ 3
  let ε : ℕ → ℝ := fun n ↦ (Real.log ((n : ℝ) + 2)) ^ (-(1 / 4 : ℝ))
  obtain ⟨hb_pos, hb_lim, hb_bdd, hbw⟩ := bSeq_properties
  obtain ⟨hε_pos, hε_lim, hε_log⟩ := epsSeq_properties
  refine ⟨b, ε, 1 / 2, hb_pos, hb_lim, hb_bdd, hε_pos, hε_lim, hε_log, by norm_num, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ε n ≤ (1 / 1000 : ℝ) :=
    (eventually_ge_atTop 2).and (hε_lim.eventually (Iic_mem_nhds (by norm_num)))
  filter_upwards [hev] with n ⟨hn2, hε1⟩
  dsimp only
  rw [hbw n hn2]
  exact lowerHypSigma_const_bw_invalid (hε_pos n) hε1 (by norm_num)

/-- Packed-center variant of `erratum_hypotheses_holder_without_lower_bound`: even for the first
packed alternative center `t = lowerCenter (1 / 4) (lowerBandwidth 1 1 (b n) n) n 0` inside
`[1 / 4, 3 / 4] ⊂ (0, 1)`, Lemma 3.2 fails without `0 < b_min ≤ b_n`. -/
theorem erratum_hypotheses_holder_center_without_lower_bound :
    ∃ (b ε : ℕ → ℝ),
      (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧ (∃ B : ℝ, ∀ n, |b n| ≤ B) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop,
        let h := lowerBandwidth 1 1 (b n) n
        let t := lowerCenter (1 / 4) h n 0
        0 < lowerCount (1 / 4) (3 / 4) h n ∧ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          let σ := lowerHypSigma 1 1 (ε n) h t
          IsValidVolatility σ ∧
            (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClassOn 1 1 (Icc (0 : ℝ) 1) ∧
            (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∉ HolderClass 1 1 := by
  let b : ℕ → ℝ := fun n ↦
    if n < 2 then 1 else (optConst 1 1) ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) / (1 / 10 : ℝ) ^ 3
  let ε : ℕ → ℝ := fun n ↦ (Real.log ((n : ℝ) + 2)) ^ (-(1 / 4 : ℝ))
  obtain ⟨hb_pos, hb_lim, hb_bdd, hbw⟩ := bSeq_properties
  obtain ⟨hε_pos, hε_lim, hε_log⟩ := epsSeq_properties
  refine ⟨b, ε, hb_pos, hb_lim, hb_bdd, hε_pos, hε_lim, hε_log, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 7 ≤ n ∧ ε n ≤ (1 / 1000 : ℝ) :=
    (eventually_ge_atTop 7).and (hε_lim.eventually (Iic_mem_nhds (by norm_num)))
  filter_upwards [hev] with n ⟨hn7, hε1⟩
  have hn2 : 2 ≤ n := by omega
  have hbw_eq : lowerBandwidth 1 1 (b n) n = (1 / 10 : ℝ) := hbw n hn2
  dsimp only
  rw [hbw_eq]
  have hn_ge : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
  have h1n_pos : 0 < (1 / (n : ℝ)) := by positivity
  have h1n_le : (1 / (n : ℝ)) ≤ (1 / 7 : ℝ) := by rw [div_le_div_iff₀] <;> linarith
  have hcnt : 0 < lowerCount (1 / 4) (3 / 4) (1 / 10) n := by
    rw [lowerCount_def, Nat.floor_pos, le_div_iff₀ (by positivity)]
    linarith
  have ht_mem : lowerCenter (1 / 4) (1 / 10) n 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    rw [lowerCenter_def]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have ht_sub : lowerCenter (1 / 4) (1 / 10) n 0 ∈ Icc (1 / 5 : ℝ) (4 / 5) :=
    ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  exact ⟨hcnt, ht_mem, lowerHypSigma_const_bw_invalid (hε_pos n) hε1 ht_sub⟩

/-! ### Non-differentiability of `F(x, y, z)` in the proof of Lemma 3.3 -/

/-- The implicit function `F(x, y, z)` stated in the proof of Lemma 3.3
(`\label{lemma:hypotheses_solution}`, `Volatility_testing.tex`, L665–667), parameterized by
`intPsi = ∫ x, ψ_β(x) dx` and `normSqPsi = ‖ψ_β‖_{L^2}^2`. -/
def paperImplicitF (β L intPsi normSqPsi x y z : ℝ) : ℝ :=
  z ^ (-β / (2 * β + 1)) - 1 +
    (-x * z ^ (-(β + 1) / (2 * β + 1)) +
      L * z ^ (-(β + 1) / (2 * β + 1)) * (x * y - x ^ (1 + β))) * intPsi +
    (L / 4) * (1 - x * z ^ (-1 / (2 * β + 1)) * normSqPsi) *
      (x ^ β * z ^ (-(2 * β) / (2 * β + 1)) - y * z ^ (-(2 * β) / (2 * β + 1))) -
    (L ^ 2 / 4) * normSqPsi *
      (x ^ (2 * β + 1) * z ^ (-1 : ℝ) - 2 * y * x ^ (1 + β) * z ^ (-1 : ℝ) +
        x * y ^ 2 * z ^ (-1 : ℝ))

lemma paperImplicitF_def (β L intPsi normSqPsi x y z : ℝ) :
    paperImplicitF β L intPsi normSqPsi x y z =
      z ^ (-β / (2 * β + 1)) - 1 +
        (-x * z ^ (-(β + 1) / (2 * β + 1)) +
          L * z ^ (-(β + 1) / (2 * β + 1)) * (x * y - x ^ (1 + β))) * intPsi +
        (L / 4) * (1 - x * z ^ (-1 / (2 * β + 1)) * normSqPsi) *
          (x ^ β * z ^ (-(2 * β) / (2 * β + 1)) - y * z ^ (-(2 * β) / (2 * β + 1))) -
        (L ^ 2 / 4) * normSqPsi *
          (x ^ (2 * β + 1) * z ^ (-1 : ℝ) - 2 * y * x ^ (1 + β) * z ^ (-1 : ℝ) +
            x * y ^ 2 * z ^ (-1 : ℝ)) := (rfl)

private lemma paperImplicitF_eval_zero_one (β L intPsi normSqPsi x : ℝ) :
    paperImplicitF β L intPsi normSqPsi x 0 1 =
      (-x - L * x ^ (1 + β)) * intPsi + (L / 4) * (1 - x * normSqPsi) * x ^ β -
        (L ^ 2 / 4) * normSqPsi * x ^ (2 * β + 1) := by
  rw [paperImplicitF_def]
  simp only [Real.one_rpow, mul_one, mul_zero, zero_mul, sub_zero, add_zero,
    zero_pow (by norm_num : 2 ≠ 0)]
  ring

/-- Evaluation `paperImplicitF β L intPsi normSqPsi 0 0 1 = 0` for `β > 0`. -/
theorem paperImplicitF_zero_zero_one {β : ℝ} (hβ : 0 < β) (L intPsi normSqPsi : ℝ) :
    paperImplicitF β L intPsi normSqPsi 0 0 1 = 0 := by
  rw [paperImplicitF_eval_zero_one]
  have h1 : 1 + β ≠ 0 := by linarith
  have h2 : 2 * β + 1 ≠ 0 := by linarith
  simp [Real.zero_rpow hβ.ne', Real.zero_rpow h1, Real.zero_rpow h2]

private lemma slope_paperImplicitF_eq {β L intPsi normSqPsi x : ℝ}
    (hβ : 0 < β) (hx : 0 < x) :
    slope (fun t ↦ paperImplicitF β L intPsi normSqPsi t 0 1) 0 x =
      ((-1 - L * x ^ β) * intPsi - (L ^ 2 / 4) * normSqPsi * x ^ (2 * β)) +
        (L / 4) * (1 - x * normSqPsi) * (x ^ (1 - β))⁻¹ := by
  rw [slope_def_field, sub_zero, paperImplicitF_zero_zero_one hβ, sub_zero,
    paperImplicitF_eval_zero_one]
  have h1b : x ^ (1 + β) = x * x ^ β := by
    rw [Real.rpow_add hx, Real.rpow_one]
  have h2b : x ^ (2 * β + 1) = x ^ (2 * β) * x := by
    rw [Real.rpow_add hx, Real.rpow_one]
  have hxb : x ^ β / x = (x ^ (1 - β))⁻¹ := by
    rw [show x ^ β / x = x ^ β / x ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub hx,
      show β - 1 = -(1 - β) by ring, Real.rpow_neg hx.le]
  rw [h1b, h2b]
  calc
    ((-x - L * (x * x ^ β)) * intPsi + (L / 4) * (1 - x * normSqPsi) * x ^ β -
        (L ^ 2 / 4) * normSqPsi * (x ^ (2 * β) * x)) / x
        = ((-1 - L * x ^ β) * intPsi - (L ^ 2 / 4) * normSqPsi * x ^ (2 * β)) +
            (L / 4) * (1 - x * normSqPsi) * (x ^ β / x) := by
          field_simp [hx.ne']
          ring
    _ = ((-1 - L * x ^ β) * intPsi - (L ^ 2 / 4) * normSqPsi * x ^ (2 * β)) +
          (L / 4) * (1 - x * normSqPsi) * (x ^ (1 - β))⁻¹ := by
          rw [hxb]

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ r) := Real.continuous_rpow_const hr.le
  simpa only [Real.zero_rpow hr.ne'] using
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Counterexample showing that for `0 < β < 1` and `0 < L`, the function `paperImplicitF`
from the proof of Lemma 3.3 (`Volatility_testing.tex`, L665–669) is not differentiable in `x`
at `(0, 0, 1)`: as `x → 0⁺`, `(F(x, 0, 1) - F(0, 0, 1)) / x → +∞` due to the leading
`(L / 4) * x ^ (β - 1)` term. -/
theorem erratum_paperImplicitF_not_differentiableAt {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hL : 0 < L) (intPsi normSqPsi : ℝ) :
    ¬ DifferentiableAt ℝ (fun x ↦ paperImplicitF β L intPsi normSqPsi x 0 1) 0 := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hrpow_gt : Tendsto (fun x : ℝ ↦ x ^ (1 - β)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero h1mβ)
      (eventually_mem_nhdsWithin.mono fun x hx ↦ Real.rpow_pos_of_pos hx (1 - β))
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ (1 - β))⁻¹) (𝓝[>] 0) atTop :=
    hrpow_gt.inv_tendsto_nhdsGT_zero
  have hcoeff : Tendsto (fun x : ℝ ↦ (L / 4) * (1 - x * normSqPsi)) (𝓝[>] 0) (𝓝 (L / 4)) := by
    have hcont : Continuous (fun x : ℝ ↦ (L / 4) * (1 - x * normSqPsi)) :=
      continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_const))
    simpa only [zero_mul, sub_zero, mul_one] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hmain : Tendsto (fun x : ℝ ↦ (L / 4) * (1 - x * normSqPsi) * (x ^ (1 - β))⁻¹)
      (𝓝[>] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop (div_pos hL (by norm_num)) hcoeff hinv
  have hrem : Tendsto
      (fun x : ℝ ↦ (-1 - L * x ^ β) * intPsi - (L ^ 2 / 4) * normSqPsi * x ^ (2 * β))
      (𝓝[>] 0) (𝓝 (-intPsi)) := by
    rw [show (-intPsi : ℝ) = (-1 - L * 0) * intPsi - (L ^ 2 / 4) * normSqPsi * 0 by ring]
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (tendsto_rpow_nhdsGT_zero hβ0))).mul tendsto_const_nhds).sub
      (tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero (by linarith)))
  have hsum : Tendsto (fun x : ℝ ↦
      ((-1 - L * x ^ β) * intPsi - (L ^ 2 / 4) * normSqPsi * x ^ (2 * β)) +
        (L / 4) * (1 - x * normSqPsi) * (x ^ (1 - β))⁻¹) (𝓝[>] 0) atTop :=
    hrem.add_atTop hmain
  have hslope : Tendsto (slope (fun t ↦ paperImplicitF β L intPsi normSqPsi t 0 1) 0)
      (𝓝[>] 0) atTop :=
    hsum.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (slope_paperImplicitF_eq hβ0 hx).symm)
  intro hdiff
  have hlim : Tendsto (slope (fun t ↦ paperImplicitF β L intPsi normSqPsi t 0 1) 0)
      (𝓝[>] 0) (𝓝 (deriv (fun t ↦ paperImplicitF β L intPsi normSqPsi t 0 1) 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
  exact not_tendsto_nhds_of_tendsto_atTop hslope _ hlim

end Papers.arxiv_2604_25668

end
end
