module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.AsymptoticOptimality
public import Papers.arxiv_2608_18391.PoissonAndRemarks
public import Papers.arxiv_2608_18391.PoissonConsistency

import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Asymptotic Optimality of AQuTe-CUSUM for the Poisson Model (`sec:Poisson`)

This module extends the asymptotic optimality analysis of `AQuTe-CUSUM` to the discrete-threshold
Poisson family `poissonRealFamily` (`exp:poisson` / `sec:Poisson`, `ITW_Final_Final.tex:599-601`,
`807-843`), building on the `O(1 / w)` conditional MSE established in `PoissonConsistency.lean`
to prove the `w`-lagged LLR drift bounds and first-order optimality under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_18391.poisson_condExp_aquteLLR_eq_oneBitKL_sub_klDistance`: one-step
  `ℱ_s`-conditional expectation identity `P[ℓ_{s+1} | ℱ_s] = KL(θ₁, τ_s) - D(θ₁, θ̂_s; τ_s)`.
- `Papers.arxiv_2608_18391.poisson_klDistance_le_const_mul_sq`: quadratic KL bound
  `D(θ₁, θ; τ) ≤ C₁ * (θ - θ₁)^2` uniformly over `θ ∈ Θ₁` and `τ ∈ [τ_min, τ_max]`.
- `Papers.arxiv_2608_18391.poisson_maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq`: quadratic
  regret bound for the discrete Poisson KL-optimal cutoff.
- `Papers.arxiv_2608_18391.poisson_condExp_aquteLLR_lag_bounds`: `w`-lagged conditional LLR
  bounds `KL_M - C' / w ≤ᵐ P[ℓ_{s+1} | ℱ_{s-w}] ≤ᵐ KL_M`.
- `Papers.arxiv_2608_18391.poisson_maxOneBitKL_pos`: strict positivity `0 < maxOneBitKL` when
  `0 < θ₀`, `0 < θ₁`, `θ₁ ≠ θ₀`, and `0 ≤ τ_min ≤ τ_max`.
- `Papers.arxiv_2608_18391.poisson_wadd_upper_bound_asymptotic` and
  `Papers.arxiv_2608_18391.poisson_first_order_asymptotic_optimality`: asymptotic `WADD` upper
  bound and full combined optimality (`lem:arl` + `thm:lower` + `thm:wadd`) for Poisson.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult` (`ITW_Final_Final.tex:599-601`) and Section `sec:Poisson`
  (`ITW_Final_Final.tex:807-843`).

## Formalization notes

None; all statements hold under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### Step 2a–2b Bridges and Poisson Asymptotic Optimality -/

private lemma aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteLLR P_X Θ₁ θ₀ w hle init n ω =
      Real.log (bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)
          (aquteEst P_X Θ₁ θ₀ w hle init n ω)
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
        bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) θ₀
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) := rfl

private lemma aquteEst_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteMLE P_X Θ₁ w
        (fun i ↦ threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω)
        (fun i ↦ bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω) := rfl

private lemma exists_mem_Icc_floor_eq {τ_min τ_max : ℝ} (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    {k : ℕ} (hk : k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊) :
    ∃ τ ∈ Set.Icc τ_min τ_max, ⌊τ⌋₊ = k := by
  simp only [Finset.mem_Icc] at hk
  rcases eq_or_lt_of_le hk.1 with rfl | hlt
  · exact ⟨τ_min, ⟨le_rfl, hle⟩, rfl⟩
  · refine ⟨(k : ℝ), ⟨?_, (show (k : ℝ) ≤ (⌊τ_max⌋₊ : ℝ) by exact_mod_cast hk.2).trans
        (Nat.floor_le (hτ₀.trans hle))⟩, Nat.floor_natCast k⟩
    linarith [Nat.lt_floor_add_one τ_min, (by exact_mod_cast hlt : (⌊τ_min⌋₊ : ℝ) + 1 ≤ k)]

private lemma poisson_oneBitKL_bddAbove_local (θ₀ θ₁ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    BddAbove (oneBitKL poissonRealFamily θ₀ θ₁ '' Set.Icc τ_min τ_max) := by
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  refine ⟨S_idx.sup' hS_ne (fun j ↦ oneBitKL poissonRealFamily θ₀ θ₁ (j : ℝ)), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩; rw [poisson_oneBitKL_eq_floor θ₀ θ₁ (hτ₀.trans hτ.1)]
  exact Finset.le_sup' (s := S_idx) (fun j ↦ oneBitKL poissonRealFamily θ₀ θ₁ (j : ℝ))
    (Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩)

private noncomputable def poissonEstPrefixFun (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (_hn : w ≤ n) (hist : Fin n → ℤ) : ℝ :=
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  aquteMLE poissonRealFamily Θ₁ w
    (fun i ↦ pol.step (n - w + i.1) (fun j ↦ hist ⟨j.1, by omega⟩))
    (fun i ↦ hist ⟨n - w + i.1, by omega⟩)

private lemma poisson_aquteEst_eq_comp_bitPrefix (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (hn : w ≤ n) :
    aquteEst poissonRealFamily Θ₁ θ₀ w hle init n = fun ω ↦
      poissonEstPrefixFun Θ₁ θ₀ w hle init hn
        (bitPrefix (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init) ω n) := by
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  ext ω; rw [aquteEst_eq, poissonEstPrefixFun]
  refine congrArg₂ (aquteMLE poissonRealFamily Θ₁ w) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [threshSeq_def]
    exact congrArg (pol.step (n - w + i.1)) <| funext fun j ↦
      (bitPrefix_apply pol ω (n - w + i.1) j).trans (bitPrefix_apply pol ω n ⟨j.1, by omega⟩).symm
  · exact (bitPrefix_apply pol ω n ⟨n - w + i.1, by omega⟩).symm

/-- Step 2a conditional expectation identity for the Poisson family:
`P[aquteLLR ... s | ℱ_s] =ᵐ oneBitKL ... (threshSeq pol s) - klDistance ... (aquteEst ... s)`. -/
theorem poisson_condExp_aquteLLR_eq_oneBitKL_sub_klDistance
    (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (hθ₀ : 0 < θ₀) (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁)
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    {w : ℕ} (init : QuantizationPolicy τ_min τ_max) {s : ℕ} (hs : w ≤ s) :
    let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
    let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
    P[aquteLLR poissonRealFamily Θ₁ θ₀ w hle init s | bitFiltration pol s] =ᵐ[P] fun ω ↦
      oneBitKL poissonRealFamily θ₀ θ₁ (threshSeq pol s ω) -
        klDistance poissonRealFamily θ₁
          (aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω) (threshSeq pol s ω) := by
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int
  obtain ⟨δ, hδ, hbounds⟩ := poisson_satisfies_A3 hΘ₁ hΘ₁_pos hτ₀ hle
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  let g₀ : ℕ → ℝ := fun k ↦ min (poissonCdfPoly k θ₀) (1 - poissonCdfPoly k θ₀)
  let δ₀ : ℝ := S_idx.inf' hS_ne g₀
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦
    lt_min (poissonCdfPoly_mem_Ioo hθ₀).1 (sub_pos.mpr (poissonCdfPoly_mem_Ioo hθ₀).2)
  let M : ℝ := max |Real.log δ| |Real.log δ₀| + 1
  let logRatio : ℤ → (ℕ → ℝ) → ℝ := fun b ω ↦ Real.log
    (bitProb poissonRealFamily b (aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω)
        (threshSeq pol s ω) /
      bitProb poissonRealFamily b θ₀ (threshSeq pol s ω))
  let indBit : ℤ → (ℕ → ℝ) → ℝ := fun b ω ↦ if bitSeq pol s ω = b then 1 else 0
  have hM_bd : ∀ b : ℤ, b = 1 ∨ b = -1 → ∀ ω, |logRatio b ω| ≤ M := fun b hb ω ↦ by
    let θh := aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω; let τ := threshSeq pol s ω
    have hθh := poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init s ω
    have hτ := threshSeq_mem_Icc pol s ω
    have hp_lo : δ ≤ bitProb poissonRealFamily b θh τ := by
      rcases hbounds θh hθh τ hτ with ⟨h1, h2⟩
      rcases hb with rfl | rfl <;> [simpa using h1; simpa using le_sub_comm.mpr h2]
    have hq_eq : cdf (poissonRealFamily θ₀) τ = poissonCdfPoly ⌊τ⌋₊ θ₀ :=
      (poissonCdfPoly_eq_cdf_of_floor hθ₀.le (hτ₀.trans hτ.1)).symm
    have hq_lo : δ₀ ≤ bitProb poissonRealFamily b θ₀ τ := by
      have hinf := Finset.inf'_le g₀
        (Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩ : ⌊τ⌋₊ ∈ S_idx)
      rcases hb with rfl | rfl <;> [rw [bitProb_one, hq_eq]; rw [bitProb_neg_one, hq_eq]]
      · exact hinf.trans (min_le_left _ _)
      · exact hinf.trans (min_le_right _ _)
    have hq_pos : 0 < bitProb poissonRealFamily b θ₀ τ := lt_of_lt_of_le hδ₀_pos hq_lo
    have hdiv_lo : δ ≤ bitProb poissonRealFamily b θh τ / bitProb poissonRealFamily b θ₀ τ :=
      (le_div_iff₀ hq_pos).mpr <| (mul_le_mul_of_nonneg_left
        (bitProb_le_one poissonRealFamily b θ₀ τ) hδ.1.le).trans (by simpa using hp_lo)
    have hlog_hi : logRatio b ω ≤ -Real.log δ₀ := by
      dsimp only [logRatio]; rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (div_pos (lt_of_lt_of_le hδ.1 hp_lo) hq_pos)
        (div_le_div₀ zero_le_one (bitProb_le_one poissonRealFamily b θh τ) hδ₀_pos hq_lo)
    exact abs_le.mpr
      ⟨by linarith [Real.log_le_log hδ.1 hdiv_lo,
            le_max_left (|Real.log δ|) (|Real.log δ₀|), neg_abs_le (Real.log δ)],
       by linarith [le_max_right (|Real.log δ|) (|Real.log δ₀|), neg_le_abs (Real.log δ₀)]⟩
  have heq : aquteLLR poissonRealFamily Θ₁ θ₀ w hle init s =
      fun ω ↦ logRatio 1 ω * indBit 1 ω + logRatio (-1) ω * indBit (-1) ω := funext fun ω ↦ by
    rcases bitSeq_eq_one_or_neg_one pol s ω with hb | hb <;>
      simp [aquteLLR_eq, pol, logRatio, indBit, hb]
  have hlog_sm : ∀ b : ℤ, StronglyMeasurable[bitFiltration pol s] (logRatio b) := fun b ↦ by
    let g : (Fin s → ℤ) → ℝ := fun hist ↦ Real.log
      (bitProb poissonRealFamily b (poissonEstPrefixFun Θ₁ θ₀ w hle init hs hist)
          (pol.step s hist) / bitProb poissonRealFamily b θ₀ (pol.step s hist))
    have hcomp : logRatio b = g ∘ (bitPrefix pol · s) := funext fun ω ↦ by
      have hest := congrFun (poisson_aquteEst_eq_comp_bitPrefix Θ₁ θ₀ w hle init hs) ω
      dsimp only [logRatio, Function.comp_apply, g]; rw [threshSeq_def, hest]
    rw [hcomp]
    exact ((measurable_of_countable g).comp
      (measurable_bitPrefix_filtration pol s)).stronglyMeasurable
  have hind_meas : ∀ b : ℤ, Measurable (indBit b) := fun b ↦
    Measurable.ite ((measurable_bitSeq pol s) (measurableSet_singleton b))
      measurable_const measurable_const
  have hind_int : ∀ b : ℤ, Integrable (indBit b) P := fun b ↦ Integrable.of_bound
    (hind_meas b).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [indBit]; split_ifs <;> norm_num)
  have hterm_int : ∀ {b : ℤ}, b = 1 ∨ b = -1 →
      Integrable (fun ω ↦ logRatio b ω * indBit b ω) P := fun {b} hb ↦ by
    have hl_int : Integrable (logRatio b) P := Integrable.of_bound
      ((hlog_sm b).mono ((bitFiltration pol).le s)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hM_bd b hb ω)
    simpa only [mul_comm] using hl_int.bdd_mul (hind_meas b).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun ω ↦ by dsimp [indBit]; split_ifs <;> norm_num)
  have hcond_ind : ∀ {b : ℤ}, b = 1 ∨ b = -1 → P[indBit b | bitFiltration pol s] =ᵐ[P] fun ω ↦
      if b = 1 then cdf (poissonRealFamily θ₁) (threshSeq pol s ω)
      else 1 - cdf (poissonRealFamily θ₁) (threshSeq pol s ω) := fun {b} hb ↦ by
    have hmcdf : Measurable (fun ω ↦ cdf (poissonRealFamily θ₁) (threshSeq pol s ω)) :=
      (monotone_cdf (poissonRealFamily θ₁)).measurable.comp (measurable_threshSeq pol s)
    have hce := condExp_bitSeq_fn_infinitePi (fun _ : ℕ ↦ poissonRealFamily θ₁) pol s
      (fun _ x ↦ if x = b then (1 : ℝ) else 0) measurable_const measurable_const
      (changeMeasure_zero poissonRealFamily θ₀ θ₁ ▸ hind_int b)
      (Integrable.of_bound (((hmcdf.mul measurable_const).add
        ((measurable_const.sub hmcdf).mul measurable_const))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          have := cdf_nonneg (poissonRealFamily θ₁) (threshSeq pol s ω)
          have := cdf_le_one (poissonRealFamily θ₁) (threshSeq pol s ω)
          rw [Real.norm_eq_abs, abs_le]; split_ifs <;> constructor <;> linarith))
    dsimp only [P]; rw [changeMeasure_zero]
    refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
    rcases hb with rfl | rfl <;>
      simp [show (-1 : ℤ) ≠ 1 by norm_num, show (1 : ℤ) ≠ -1 by norm_num]
  have hl1 := hterm_int (Or.inl rfl); have hl2 := hterm_int (Or.inr rfl); rw [heq]
  refine (condExp_add hl1 hl2 (bitFiltration pol s)).trans ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hlog_sm 1) hl1 (hind_int 1),
    condExp_mul_of_stronglyMeasurable_left (hlog_sm (-1)) hl2 (hind_int (-1)),
    hcond_ind (Or.inl rfl), hcond_ind (Or.inr rfl)] with ω h1ω h2ω hi1ω hi2ω
  change P[logRatio 1 * indBit 1 | bitFiltration pol s] ω +
      P[logRatio (-1) * indBit (-1) | bitFiltration pol s] ω = _
  rw [h1ω, h2ω, Pi.mul_apply, Pi.mul_apply, hi1ω, hi2ω]
  simp only [ite_true, show (-1 : ℤ) ≠ 1 by norm_num, ite_false]
  set τ := threshSeq pol s ω; set θh := aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω
  have hτ := threshSeq_mem_Icc pol s ω
  have hθh := poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init s ω
  have hp₁ : cdf (poissonRealFamily θ₁) τ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hδ.1 (hbounds θ₁ hθ₁_mem τ hτ).1,
      lt_of_le_of_lt (hbounds θ₁ hθ₁_mem τ hτ).2 (by linarith [hδ.1])⟩
  have hph : cdf (poissonRealFamily θh) τ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le hδ.1 (hbounds θh hθh τ hτ).1,
      lt_of_le_of_lt (hbounds θh hθh τ hτ).2 (by linarith [hδ.1])⟩
  have hq : cdf (poissonRealFamily θ₀) τ ∈ Set.Ioo 0 1 := by
    rw [← poissonCdfPoly_eq_cdf_of_floor hθ₀.le (hτ₀.trans hτ.1)]
    exact poissonCdfPoly_mem_Ioo hθ₀
  dsimp only [logRatio]; simp only [bitProb_one, bitProb_neg_one]
  rw [oneBitKL_def, klDistance_def, klDistance_def, binaryKLDiv_def, binaryKLDiv_def,
    Real.log_div hph.1.ne' hq.1.ne', Real.log_div hp₁.1.ne' hq.1.ne',
    Real.log_div hp₁.1.ne' hph.1.ne',
    Real.log_div (sub_pos.mpr hph.2).ne' (sub_pos.mpr hq.2).ne',
    Real.log_div (sub_pos.mpr hp₁.2).ne' (sub_pos.mpr hq.2).ne',
    Real.log_div (sub_pos.mpr hp₁.2).ne' (sub_pos.mpr hph.2).ne']
  ring

private lemma binaryKLDiv_le_neg_log_of_mem_Icc {p q δ : ℝ} (hδ_pos : 0 < δ)
    (hp : p ∈ Set.Icc δ (1 - δ)) (hq : q ∈ Set.Icc δ (1 - δ)) :
    binaryKLDiv p q ≤ -Real.log δ := by
  have hp0 : 0 < p := hδ_pos.trans_le hp.1; have hq0 : 0 < q := hδ_pos.trans_le hq.1
  have h1q : δ ≤ 1 - q := le_sub_comm.mpr hq.2
  have h1p_pos : 0 < 1 - p := hδ_pos.trans_le (le_sub_comm.mpr hp.2)
  have hlog1 : Real.log (p / q) ≤ -Real.log δ := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos hp0 hq0)
      (div_le_div₀ zero_le_one (hp.2.trans (sub_le_self 1 hδ_pos.le)) hδ_pos hq.1)
  have hlog2 : Real.log ((1 - p) / (1 - q)) ≤ -Real.log δ := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos h1p_pos (hδ_pos.trans_le h1q))
      (div_le_div₀ zero_le_one (sub_le_self 1 hp0.le) hδ_pos h1q)
  rw [binaryKLDiv_def]
  linarith [mul_le_mul_of_nonneg_left hlog1 hp0.le, mul_le_mul_of_nonneg_left hlog2 h1p_pos.le]

private lemma taylor_second_order_bound_Ioi {a b x₀ M : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hx₀ : x₀ ∈ Set.Icc a b) (hd0 : deriv f x₀ = 0)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv 2 f y| ≤ M) :
    ∀ x ∈ Set.Icc a b, |f x - f x₀| ≤ (M / 2) * (x - x₀) ^ 2 := by
  intro x hx
  rcases eq_or_ne x₀ x with rfl | hne
  · simp
  have huIcc : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hx
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun y hy ↦ lt_of_lt_of_le ha hy.1
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (hf.mono (huIcc.trans hsub) : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f (Set.uIcc x₀ x))
  have hdw : derivWithin f (Set.uIcc x₀ x) x₀ = deriv f x₀ :=
    (((hf x₀ (hsub hx₀)).contDiffAt (isOpen_Ioi.mem_nhds (hsub hx₀))).differentiableAt
      (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hne x₀ Set.left_mem_uIcc)
  have htay : taylorWithinEval f 1 (Set.uIcc x₀ x) x₀ x = f x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDerivWithin_zero, iteratedDerivWithin_one, hdw, hd0]
  rw [htay] at hrem
  have hfact : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hrem, hfact, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [hM ξ (huIcc (Set.Ioo_subset_Icc_self hξ)), sq_nonneg (x - x₀)]

/-- Quadratic upper bound on `klDistance` for the Poisson family: uniformly over `θ ∈ Θ₁` and
`τ ∈ [τ_min, τ_max]`, `klDistance poissonRealFamily θ₁ θ τ ≤ C₁ * (θ - θ₁)^2`. -/
theorem poisson_klDistance_le_const_mul_sq (Θ₁ : Set ℝ) (θ₁ τ_min τ_max : ℝ)
    (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max,
      klDistance poissonRealFamily θ₁ θ τ ≤ C₁ * (θ - θ₁) ^ 2 := by
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int; have hθ₁_pos : 0 < θ₁ := hΘ₁_pos hθ₁_mem
  obtain ⟨δ, hδ, hbounds⟩ := poisson_satisfies_A3 hΘ₁ hΘ₁_pos hτ₀ hle
  let r₀ : ℝ := θ₁ / 2; have hr₀_pos : 0 < r₀ := half_pos hθ₁_pos
  have ha_pos : 0 < θ₁ - r₀ := by dsimp [r₀]; linarith
  have hIcc_pos : Set.Icc (θ₁ - r₀) (θ₁ + r₀) ⊆ Set.Ioi 0 := fun y hy ↦ lt_of_lt_of_le ha_pos hy.1
  have hlogδ_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ.1 (lt_trans hδ.2 (by norm_num)))
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  let Ψ : ℕ → ℝ → ℝ := fun k θ ↦ binaryKLDiv (poissonCdfPoly k θ₁) (poissonCdfPoly k θ)
  have hΨ_bound_k : ∀ k : {x // x ∈ S_idx}, ∃ Ck > 0, ∀ θ ∈ Θ₁, Ψ k.1 θ ≤ Ck * (θ - θ₁) ^ 2 :=
    fun k ↦ by
    obtain ⟨τ_k, hτ_k, hfl_k⟩ := exists_mem_Icc_floor_eq hτ₀ hle k.2
    have hΨ_cd : ContDiffOn ℝ 2 (Ψ k.1) (Set.Ioi 0) := by
      have hp1 : ContDiffOn ℝ 2 (fun _ : ℝ ↦ poissonCdfPoly k.1 θ₁) (Set.Ioi 0) := contDiffOn_const
      have hp2 : ContDiffOn ℝ 2 (poissonCdfPoly k.1) (Set.Ioi 0) :=
        ((poissonCdfPoly_contDiff k.1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      have hp1_mem := poissonCdfPoly_mem_Ioo (k := k.1) hθ₁_pos
      rw [show Ψ k.1 = fun θ ↦ poissonCdfPoly k.1 θ₁ * Real.log (poissonCdfPoly k.1 θ₁ /
          poissonCdfPoly k.1 θ) + (1 - poissonCdfPoly k.1 θ₁) *
            Real.log ((1 - poissonCdfPoly k.1 θ₁) / (1 - poissonCdfPoly k.1 θ)) from
        funext fun θ ↦ binaryKLDiv_def _ _]
      exact (hp1.mul ((hp1.div hp2 fun θ hθ ↦ (poissonCdfPoly_mem_Ioo hθ).1.ne').log
          fun θ hθ ↦ (div_pos hp1_mem.1 (poissonCdfPoly_mem_Ioo hθ).1).ne')).add
        ((contDiffOn_const.sub hp1).mul (((contDiffOn_const.sub hp1).div (contDiffOn_const.sub hp2)
          fun θ hθ ↦ (sub_pos.mpr (poissonCdfPoly_mem_Ioo hθ).2).ne').log
          fun θ hθ ↦ (div_pos (sub_pos.mpr hp1_mem.2)
            (sub_pos.mpr (poissonCdfPoly_mem_Ioo hθ).2)).ne'))
    have hd2_cont : ContinuousOn (iteratedDeriv 2 (Ψ k.1)) (Set.Ioi 0) := by
      rw [show iteratedDeriv 2 (Ψ k.1) = deriv (deriv (Ψ k.1)) from
        by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hΨ_cd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen
        isOpen_Ioi (by norm_num)
    obtain ⟨θ_max, _, hθ_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨θ₁, by linarith, by linarith⟩ (hd2_cont.abs.mono hIcc_pos)
    let M : ℝ := |iteratedDeriv 2 (Ψ k.1) θ_max|
    have hd0 : deriv (Ψ k.1) θ₁ = 0 := by
      have hmin : IsLocalMin (Ψ k.1) θ₁ := by
        refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hθ₁_pos) fun θ' hθ' ↦ ?_
        have hself : Ψ k.1 θ₁ = 0 := binaryKLDiv_self _
        have hp1_oo := poissonCdfPoly_mem_Ioo (k := k.1) hθ₁_pos
        have hnn : 0 ≤ Ψ k.1 θ' :=
          binaryKLDiv_nonneg ⟨hp1_oo.1.le, hp1_oo.2.le⟩ (poissonCdfPoly_mem_Ioo hθ')
        linarith
      exact hmin.hasDerivAt_eq_zero (((hΨ_cd _ hθ₁_pos).contDiffAt
        (isOpen_Ioi.mem_nhds hθ₁_pos)).differentiableAt (by norm_num)).hasDerivAt
    let Ck : ℝ := max (M / 2) (max (-Real.log δ / r₀ ^ 2) 1)
    have hCk_pos : 0 < Ck :=
      lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨Ck, hCk_pos, fun θ hθ ↦ ?_⟩
    by_cases hnear : θ ∈ Set.Icc (θ₁ - r₀) (θ₁ + r₀)
    · have htay := taylor_second_order_bound_Ioi ha_pos hΨ_cd ⟨by linarith, by linarith⟩ hd0
        (fun y hy ↦ hθ_max hy) θ hnear
      have hle_M : Ψ k.1 θ ≤ (M / 2) * (θ - θ₁) ^ 2 := by
        have habs := le_trans (le_abs_self _) htay
        simpa [show Ψ k.1 θ₁ = 0 from binaryKLDiv_self _] using habs
      exact hle_M.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · have hdist : r₀ < |θ - θ₁| := by
        by_contra hle_abs; push Not at hle_abs
        have h12 := abs_sub_le_iff.mp hle_abs
        exact hnear ⟨by linarith [h12.2], by linarith [h12.1]⟩
      have hmem_k : ∀ u ∈ Θ₁, poissonCdfPoly k.1 u ∈ Set.Icc δ (1 - δ) := fun u hu ↦ by
        rw [← hfl_k, poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hu).le (hτ₀.trans hτ_k.1)]
        exact hbounds u hu τ_k hτ_k
      have hkl_le := binaryKLDiv_le_neg_log_of_mem_Icc hδ.1 (hmem_k θ₁ hθ₁_mem) (hmem_k θ hθ)
      have hsq : r₀ ^ 2 ≤ (θ - θ₁) ^ 2 := by
        rw [← sq_abs (θ - θ₁)]; exact pow_le_pow_left₀ hr₀_pos.le hdist.le 2
      have hbound : -Real.log δ ≤ (-Real.log δ / r₀ ^ 2) * (θ - θ₁) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr₀_pos)]
        exact mul_le_mul_of_nonneg_left hsq hlogδ_pos.le
      exact hkl_le.trans (hbound.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)))
  choose Ck hCk_pos hCk_bd using hΨ_bound_k
  obtain ⟨k₀, _, hk₀_max⟩ :=
    S_idx.attach.exists_max_image Ck (Finset.attach_nonempty_iff.mpr hS_ne)
  refine ⟨Ck k₀, hCk_pos k₀, fun θ hθ τ hτ ↦ ?_⟩
  have hk_mem : ⌊τ⌋₊ ∈ S_idx := Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩
  have hτ_nn := hτ₀.trans hτ.1
  rw [klDistance_def, ← poissonCdfPoly_eq_cdf_of_floor hθ₁_pos.le hτ_nn,
    ← poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn]
  exact (hCk_bd ⟨⌊τ⌋₊, hk_mem⟩ θ hθ).trans
    (mul_le_mul_of_nonneg_right (hk₀_max ⟨⌊τ⌋₊, hk_mem⟩ (Finset.mem_attach _ _)) (sq_nonneg _))

/-- Quadratic KL regret bound for the discrete-threshold Poisson family: if `k_star` uniquely
maximizes `k ↦ oneBitKL poissonRealFamily θ₀ θ₁ k` over `Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊`, then
for all `θ ∈ Θ₁ ⊆ (0, ∞)`, `maxOneBitKL - oneBitKL ... (aquteOptThresh ... θ) ≤ C₄ * (θ - θ₁)^2`.
-/
theorem poisson_maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq
    (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) {k_star : ℕ}
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (hk_mem : k_star ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)
    (hk_strict : ∀ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊, k ≠ k_star →
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) <
        oneBitKL poissonRealFamily θ₀ θ₁ (k_star : ℝ)) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ θ ∈ Θ₁,
      maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max -
        oneBitKL poissonRealFamily θ₀ θ₁
          (aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ) ≤ C₄ * (θ - θ₁) ^ 2 := by
  obtain ⟨r, hr_pos, hr_stable⟩ :=
    poisson_opt_cutoff_stable_near hθ₀ hθ₁ hτ₀ hle hk_mem hk_strict
  let KL_M : ℝ := maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max
  have hKL_nn : 0 ≤ KL_M := by
    have hbdd := poisson_oneBitKL_bddAbove_local θ₀ θ₁ hτ₀ hle
    have h0 : cdf (poissonRealFamily θ₀) τ_min ∈ Set.Ioo 0 1 := by
      rw [← poissonCdfPoly_eq_cdf_of_floor hθ₀.le hτ₀]; exact poissonCdfPoly_mem_Ioo hθ₀
    exact (oneBitKL_nonneg h0).trans (oneBitKL_le_maxOneBitKL hbdd ⟨le_rfl, hle⟩)
  let C₄ : ℝ := max (KL_M / r ^ 2) 1
  have hC₄_pos : 0 < C₄ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₄, hC₄_pos, fun θ hθ ↦ ?_⟩
  by_cases hball : θ ∈ Metric.ball θ₁ r
  · rw [(hr_stable θ hball (hΘ₁_pos hθ)).2, sub_self]; exact mul_nonneg hC₄_pos.le (sq_nonneg _)
  · have hdist : r ≤ |θ - θ₁| := by simpa [Metric.mem_ball, Real.dist_eq] using hball
    have hτ_mem := aquteOptThresh_mem (P_X := poissonRealFamily) (θ₀ := θ₀) (θ := θ) hle
    have h0_opt : cdf (poissonRealFamily θ₀)
        (aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ) ∈ Set.Ioo 0 1 := by
      rw [← poissonCdfPoly_eq_cdf_of_floor hθ₀.le (hτ₀.trans hτ_mem.1)]
      exact poissonCdfPoly_mem_Ioo hθ₀
    have hkl_nn := oneBitKL_nonneg (P_X := poissonRealFamily) (θ := θ₁) h0_opt
    have hsq : r ^ 2 ≤ (θ - θ₁) ^ 2 := by
      rw [← sq_abs (θ - θ₁)]; exact pow_le_pow_left₀ hr_pos.le hdist 2
    have hbound : KL_M ≤ (KL_M / r ^ 2) * (θ - θ₁) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr_pos)]
      exact mul_le_mul_of_nonneg_left hsq hKL_nn
    linarith [hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _ : KL_M / r ^ 2 ≤ C₄)
      (sq_nonneg _))]

/-- Step 2a `w`-lagged conditional expectation bounds for the Poisson family:
there exists `C' > 0` such that `KL_M - C' / w ≤ᵐ P[aquteLLR ... s | ℱ_{s-w}] ≤ᵐ KL_M`. -/
theorem poisson_condExp_aquteLLR_lag_bounds
    (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) {k_star : ℕ}
    (hθ₀ : 0 < θ₀) (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁)
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (hk_mem : k_star ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)
    (hk_strict : ∀ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊, k ≠ k_star →
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) <
        oneBitKL poissonRealFamily θ₀ θ₁ (k_star : ℝ)) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (s : ℕ), w ≤ s →
        let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
        let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
        (∀ᵐ ω ∂P, maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max - C' / (w : ℝ) ≤
          P[aquteLLR poissonRealFamily Θ₁ θ₀ w hle init s | bitFiltration pol (s - w)] ω) ∧
        (∀ᵐ ω ∂P, P[aquteLLR poissonRealFamily Θ₁ θ₀ w hle init s | bitFiltration pol (s - w)] ω ≤
          maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max) := by
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int; have hθ₁_pos : 0 < θ₁ := hΘ₁_pos hθ₁_mem
  obtain ⟨δ, hδ, hbounds⟩ := poisson_satisfies_A3 hΘ₁ hΘ₁_pos hτ₀ hle
  obtain ⟨C₁, _, hkl_bd⟩ := poisson_klDistance_le_const_mul_sq Θ₁ θ₁ τ_min τ_max
    hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle
  obtain ⟨C₄, _, hreg_bd⟩ := poisson_maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq
    Θ₁ θ₀ θ₁ τ_min τ_max hθ₀ hθ₁_pos hΘ₁_pos hτ₀ hle hk_mem hk_strict
  obtain ⟨C, _, hmse⟩ := poisson_condExp_aquteEst_sq_sub_le Θ₁ θ₀ θ₁ τ_min τ_max
    hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle
  have hbdd := poisson_oneBitKL_bddAbove_local θ₀ θ₁ hτ₀ hle
  refine ⟨(C₁ + C₄) * C, by positivity, fun w hw init s hs ↦ ?_⟩
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
  let f : (ℕ → ℝ) → ℝ := fun ω ↦ oneBitKL poissonRealFamily θ₀ θ₁ (threshSeq pol s ω) -
    klDistance poissonRealFamily θ₁ (aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω)
      (threshSeq pol s ω)
  let sq_sub : (ℕ → ℝ) → ℝ := fun ω ↦ (aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω - θ₁) ^ 2
  have hce_step := poisson_condExp_aquteLLR_eq_oneBitKL_sub_klDistance Θ₁ θ₀ θ₁ τ_min τ_max
    hθ₀ hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle init hs
  have htower : P[aquteLLR poissonRealFamily Θ₁ θ₀ w hle init s | bitFiltration pol (s - w)] =ᵐ[P]
      P[f | bitFiltration pol (s - w)] :=
    (condExp_condExp_of_le ((bitFiltration pol).mono (Nat.sub_le s w))
      ((bitFiltration pol).le s)).symm.trans (condExp_congr_ae hce_step)
  have hf_int : Integrable f P := integrable_condExp.congr hce_step
  have hsq_int : Integrable sq_sub P := integrable_poisson_aquteEst_sq_sub Θ₁ θ₀ θ₁ τ_min τ_max
    hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle init hs
  have hce_hi : P[f | bitFiltration pol (s - w)] ≤ᵐ[P]
      fun _ ↦ maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max := by
    have hm := condExp_mono (m := bitFiltration pol (s - w)) hf_int
      (integrable_const (maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max))
      (Eventually.of_forall fun ω ↦ by
        have hθ := poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init s ω
        have hτ := threshSeq_mem_Icc pol s ω
        have hkl_nn := klDistance_nonneg (P_X := poissonRealFamily) (θ := θ₁)
          (u := aquteEst poissonRealFamily Θ₁ θ₀ w hle init s ω) (τ := threshSeq pol s ω)
          ⟨lt_of_lt_of_le hδ.1 (hbounds _ hθ _ hτ).1,
            lt_of_le_of_lt (hbounds _ hθ _ hτ).2 (by linarith [hδ.1])⟩
        linarith [oneBitKL_le_maxOneBitKL hbdd hτ])
    rwa [condExp_const ((bitFiltration pol).le (s - w))] at hm
  have hce_lo : (fun _ ↦ maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max -
      (C₁ + C₄) * C / (w : ℝ)) ≤ᵐ[P] P[f | bitFiltration pol (s - w)] := by
    have hm := condExp_mono (m := bitFiltration pol (s - w))
      ((integrable_const (maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max)).sub
        (hsq_int.const_mul (C₁ + C₄))) hf_int
      (Eventually.of_forall fun ω ↦ by
        have hθ := poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init s ω
        have h1 := hkl_bd _ hθ _ (threshSeq_mem_Icc pol s ω); have h2 := hreg_bd _ hθ
        rw [← aqutePolicy_threshSeq_of_ge poissonRealFamily Θ₁ θ₀ hw hle init hs ω] at h2
        dsimp only [Pi.sub_apply, f, sq_sub]; linarith)
    have hsub := condExp_sub (integrable_const (maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max))
      (hsq_int.const_mul (C₁ + C₄)) (bitFiltration pol (s - w))
    have hsmul := condExp_smul (μ := P) (C₁ + C₄) sq_sub (bitFiltration pol (s - w))
    have hconst := condExp_const (μ := P) ((bitFiltration pol).le (s - w))
      (maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max)
    filter_upwards [hm, hsub, hsmul, hmse w hw init s hs] with ω h1ω h2ω h3ω h4ω
    rw [h2ω, Pi.sub_apply, hconst] at h1ω
    have h3ω' : P[fun ω' ↦ (C₁ + C₄) * sq_sub ω' | bitFiltration pol (s - w)] ω =
        (C₁ + C₄) * P[sq_sub | bitFiltration pol (s - w)] ω := h3ω
    rw [h3ω'] at h1ω
    linarith [mul_le_mul_of_nonneg_left h4ω (by positivity : 0 ≤ C₁ + C₄),
      show (C₁ + C₄) * C / (w : ℝ) = (C₁ + C₄) * (C / (w : ℝ)) by ring]
  exact ⟨(hce_lo.trans htower.symm.le).mono fun _ h ↦ h,
    (htower.le.trans hce_hi).mono fun _ h ↦ h⟩

/-- Strict positivity of the maximal 1-bit KL information `maxOneBitKL` for the Poisson family
whenever `0 < θ₀`, `0 < θ₁`, `θ₁ ≠ θ₀`, and `0 ≤ τ_min ≤ τ_max`. -/
theorem poisson_maxOneBitKL_pos {θ₀ θ₁ τ_min τ_max : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hne : θ₁ ≠ θ₀) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    0 < maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max := by
  have hcdf_ne : cdf (poissonRealFamily θ₁) τ_min ≠ cdf (poissonRealFamily θ₀) τ_min := fun heq ↦
    hne ((poisson_strictAntiOn_cdf_theta hτ₀).injOn hθ₁.le hθ₀.le heq)
  have h0_oo : cdf (poissonRealFamily θ₀) τ_min ∈ Set.Ioo 0 1 := by
    rw [← poissonCdfPoly_eq_cdf_of_floor hθ₀.le hτ₀]; exact poissonCdfPoly_mem_Ioo hθ₀
  have hkl_pos : 0 < oneBitKL poissonRealFamily θ₀ θ₁ τ_min := by
    rw [oneBitKL_def, klDistance_def]
    exact (binaryKLDiv_pos_iff ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ h0_oo).mpr hcdf_ne
  exact hkl_pos.trans_le (oneBitKL_le_maxOneBitKL
    (poisson_oneBitKL_bddAbove_local θ₀ θ₁ hτ₀ hle) ⟨le_rfl, hle⟩)

/-- **Theorem `thm:wadd` for the Poisson family (`sec:Poisson`).**
On compact `Θ₁ ⊆ (0, ∞)` with `θ₁ ∈ interior Θ₁`, `θ₁ ≠ θ₀`, `0 < θ₀`, `0 ≤ τ_min ≤ τ_max`,
and a unique KL-maximizing integer cutoff `k_star ∈ [⌊τ_min⌋, ⌊τ_max⌋]`, if `w(γ) → ∞` and
`w(γ) / log γ → 0`, then `WADD(pol, T) ≤ ((1 + ε) * log γ) / KL_M` for all large `γ`. -/
theorem poisson_wadd_upper_bound_asymptotic
    (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) {k_star : ℕ}
    (hθ₀ : 0 < θ₀) (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁)
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (hne : θ₁ ≠ θ₀) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (hk_mem : k_star ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)
    (hk_strict : ∀ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊, k ≠ k_star →
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) <
        oneBitKL poissonRealFamily θ₀ θ₁ (k_star : ℝ))
    {w : ℝ → ℕ} (hw_top : Tendsto w atTop atTop)
    (hw_littleo : Tendsto (fun γ ↦ (w γ : ℝ) / Real.log γ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ init : QuantizationPolicy τ_min τ_max,
        wadd poissonRealFamily θ₀ θ₁
            (aqutePolicy poissonRealFamily Θ₁ θ₀ (w γ) hle init)
            (aquteStop poissonRealFamily Θ₁ θ₀ (w γ) hle init (Real.log γ)) ≤
          ENNReal.ofReal ((1 + ε) * Real.log γ /
            maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max) := by
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int; have hθ₁_pos : 0 < θ₁ := hΘ₁_pos hθ₁_mem
  obtain ⟨M₀, hM₀_pos, hM₀_bd⟩ :=
    poisson_abs_aquteLLR_le θ₀ hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hθ₀ hτ₀ hle
  obtain ⟨C', hC', hlag⟩ := poisson_condExp_aquteLLR_lag_bounds Θ₁ θ₀ θ₁ τ_min τ_max
    hθ₀ hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle hk_mem hk_strict
  exact aqute_wadd_upper_bound_of_llr_lag_bounds poissonRealFamily Θ₁ θ₀ θ₁ τ_min τ_max hle
    (poisson_maxOneBitKL_pos hθ₀ hθ₁_pos hne hτ₀ hle) hM₀_pos hM₀_bd hC'
    (fun w hw init s hs ↦ (hlag w hw init s hs).1) hw_top hw_littleo hε

/-- **Combined first-order asymptotic optimality of `AQuTe-CUSUM` for the Poisson family**
uniting `lem:arl`, `thm:lower`, and `thm:wadd`. -/
theorem poisson_first_order_asymptotic_optimality
    (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ) {k_star : ℕ}
    (hθ₀ : 0 < θ₀) (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁)
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (hne : θ₁ ≠ θ₀) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (hk_mem : k_star ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)
    (hk_strict : ∀ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊, k ≠ k_star →
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) <
        oneBitKL poissonRealFamily θ₀ θ₁ (k_star : ℝ))
    {w : ℝ → ℕ} (hw_top : Tendsto w atTop atTop)
    (hw_littleo : Tendsto (fun γ ↦ (w γ : ℝ) / Real.log γ) atTop (𝓝 0))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ init : QuantizationPolicy τ_min τ_max,
        let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ (w γ) hle init
        let T := aquteStop poissonRealFamily Θ₁ θ₀ (w γ) hle init (Real.log γ)
        let KL_M := maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max
        ENNReal.ofReal γ < arl poissonRealFamily θ₀ T ∧
          wadd poissonRealFamily θ₀ θ₁ pol T ≠ ⊤ ∧
          ENNReal.ofReal ((1 - ε) * Real.log γ / KL_M) ≤ wadd poissonRealFamily θ₀ θ₁ pol T ∧
          wadd poissonRealFamily θ₀ θ₁ pol T ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / KL_M) := by
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int; have hθ₁_pos : 0 < θ₁ := hΘ₁_pos hθ₁_mem
  have h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (poissonRealFamily θ₀) τ ∈ Set.Ioo 0 1 := fun τ hτ ↦ by
    rw [← poissonCdfPoly_eq_cdf_of_floor hθ₀.le (hτ₀.trans hτ.1)]; exact poissonCdfPoly_mem_Ioo hθ₀
  obtain ⟨Γ_up, _, h_up⟩ := poisson_wadd_upper_bound_asymptotic Θ₁ θ₀ θ₁ τ_min τ_max
    hθ₀ hΘ₁ hθ₁_int hΘ₁_pos hne hτ₀ hle hk_mem hk_strict hw_top hw_littleo hε0
  obtain ⟨Γ_lo, _, h_lo⟩ := wadd_lower_bound_asymptotic poissonRealFamily θ₀ θ₁ τ_min τ_max h0
    (poisson_oneBitKL_bddAbove_local θ₀ θ₁ hτ₀ hle)
    (poisson_maxOneBitKL_pos hθ₀ hθ₁_pos hne hτ₀ hle) hε0 hε1
  obtain ⟨Γ_w, hΓ_w⟩ := Filter.eventually_atTop.mp (hw_top.eventually (eventually_ge_atTop 1))
  refine ⟨max (max Γ_up Γ_lo) (max Γ_w 2), by norm_num, fun γ hγ init ↦ ?_⟩
  have hγ1 : 1 < γ := lt_of_lt_of_le (by norm_num)
    ((le_max_right Γ_w 2).trans ((le_max_right _ _).trans hγ))
  have hw_pos : 0 < w γ := hΓ_w γ (((le_max_left _ _).trans (le_max_right _ _)).trans hγ)
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ (w γ) hle init
  let T := aquteStop poissonRealFamily Θ₁ θ₀ (w γ) hle init (Real.log γ)
  have harl := poisson_aquteStop_arl_gt (θ₀ := θ₀) hw_pos hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init
    hγ1
  have hupp := h_up γ (((le_max_left _ _).trans (le_max_left _ _)).trans hγ) init
  exact ⟨harl, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupp,
    h_lo γ (((le_max_right _ _).trans (le_max_left _ _)).trans hγ) pol T
      (isStoppingTime_aquteStop poissonRealFamily Θ₁ θ₀ (w γ) hle init (Real.log γ)) harl.le,
    hupp⟩

end Papers.arxiv_2608_18391
