module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.SpectralLebesgue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Difference Variation and Monotone-Spectrum Lebesgue Bounds

Abel finite-difference Lebesgue constant bound, monotone trace decay, and logarithmic Lebesgue
bound for monotone spectra in `arXiv:2605.05967v1`, under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_05967

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Finite-Difference Variation, Monotone Trace Decay, and Logarithmic Lebesgue Bound -/
section FiniteDifferenceBounds

/-- Forward first finite difference `finiteDiff a i = a (i + 1) - a i`. -/
def finiteDiff (a : ℕ → ℝ) (i : ℕ) : ℝ := a (i + 1) - a i
/-- Definitional expansion of `finiteDiff`. -/
lemma finiteDiff_def (a : ℕ → ℝ) (i : ℕ) : finiteDiff a i = a (i + 1) - a i := by rfl
/-- Evaluation of `finiteDiff`. -/
@[simp, grind =] lemma finiteDiff_apply (a : ℕ → ℝ) (i : ℕ) :
    finiteDiff a i = a (i + 1) - a i := by rfl

section FilterWeightAPI
variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}

/-- Spectral filter weight `h_i = μ_i / (τ + μ_i)` of regularized population KRR. -/
def krrFilterWeight (M : MercerDecomposition k D) (tau : ℝ) (i : ℕ) : ℝ :=
  M.eigenval i / (tau + M.eigenval i)
/-- Definitional expansion of `krrFilterWeight`. -/
lemma krrFilterWeight_def (M : MercerDecomposition k D) (tau : ℝ) (i : ℕ) :
    krrFilterWeight M tau i = M.eigenval i / (tau + M.eigenval i) := by rfl
/-- Evaluation of `krrFilterWeight`. -/
@[simp, grind =] lemma krrFilterWeight_apply (M : MercerDecomposition k D) (tau : ℝ) (i : ℕ) :
    krrFilterWeight M tau i = M.eigenval i / (tau + M.eigenval i) := by rfl
/-- Filter weights are nonnegative for `tau ≥ 0`. -/
theorem krrFilterWeight_nonneg (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 ≤ tau) (i : ℕ) :
    0 ≤ krrFilterWeight M tau i :=
  div_nonneg (M.eigenval_nonneg i) (add_nonneg htau (M.eigenval_nonneg i))
/-- Filter weights are at most `1` for `tau ≥ 0`. -/
theorem krrFilterWeight_le_one (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 ≤ tau) (i : ℕ) :
    krrFilterWeight M tau i ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_left htau) (add_nonneg htau (M.eigenval_nonneg i))
/-- For `tau > 0`, `krrFilterWeight M tau` is summable with sum `effectiveDim M tau`. -/
theorem summable_krrFilterWeight (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau) :
    Summable (krrFilterWeight M tau) := summable_effectiveDim_term M htau
/-- The series sum of `krrFilterWeight M tau` equals `effectiveDim M tau`. -/
theorem tsum_krrFilterWeight (M : MercerDecomposition k D) (tau : ℝ) :
    ∑' i, krrFilterWeight M tau i = effectiveDim M tau := by rfl
/-- For `tau > 0`, `krrFilterWeight M tau i → 0` as `i → ∞`. -/
theorem tendsto_krrFilterWeight_atTop (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau) :
    Tendsto (krrFilterWeight M tau) atTop (𝓝 0) :=
  (summable_krrFilterWeight M htau).tendsto_atTop_zero
/-- If `M.eigenval` is antitone and `tau > 0`, then `krrFilterWeight M tau` is antitone. -/
theorem antitone_krrFilterWeight (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hAnti : Antitone M.eigenval) : Antitone (krrFilterWeight M tau) := fun i j hij ↦ by
  have hi := M.eigenval_nonneg i; have hj := M.eigenval_nonneg j; have hle := hAnti hij
  rw [krrFilterWeight_apply, krrFilterWeight_apply, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
end FilterWeightAPI

private lemma exists_strictMono_tendsto_mul_zero {h B : ℕ → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hB : ∀ i, 0 ≤ B i) (h0 : Tendsto h atTop (𝓝 0))
    (hSum : Summable (fun i ↦ |finiteDiff h i| * B i)) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (fun m ↦ h (l m) * B (l m)) atTop (𝓝 0) := by
  have hinf : ∀ ε > 0, ∀ N : ℕ, ∃ j ≥ N, h j * B j < ε := by
    by_contra hnot; push Not at hnot; obtain ⟨ε, hε, N₀, hge⟩ := hnot
    have hp (k : ℕ) : 0 < h (k + N₀) := lt_of_le_of_ne (hh _) fun he ↦ by
      have := hge (k + N₀) (Nat.le_add_left _ _); rw [← he, zero_mul] at this; linarith
    let d (k : ℕ) : ℝ := |finiteDiff h (k + N₀)| / h (k + N₀)
    have hd_nn (k : ℕ) : 0 ≤ d k := div_nonneg (abs_nonneg _) (hp k).le
    have hd_sum : Summable d := Summable.of_nonneg_of_le hd_nn (fun k ↦ by
      have hBk := (div_le_iff₀' (hp k)).mpr (hge (k + N₀) (Nat.le_add_left _ _))
      have hdm : d k = (1 / ε) * (|finiteDiff h (k + N₀)| * (ε / h (k + N₀))) := by
        dsimp [d]; field_simp
      exact hdm ▸ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBk (abs_nonneg _))
        (by positivity)) (((summable_nat_add_iff N₀).mpr hSum).mul_left (1 / ε))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      ((tendsto_order.mp hd_sum.tendsto_atTop_zero).2 (1 / 2) (by norm_num))
    have hstep (k : ℕ) (hk : K₁ ≤ k) :
        Real.log (h (k + N₀)) - Real.log (h (k + 1 + N₀)) ≤ 2 * d k := by
      have hnum : h (k + N₀) - h (k + 1 + N₀) ≤ |finiteDiff h (k + N₀)| := by
        rw [finiteDiff_apply, show k + N₀ + 1 = k + 1 + N₀ by omega, abs_sub_comm]
        exact le_abs_self _
      have hhalf : h (k + N₀) / 2 ≤ h (k + 1 + N₀) := by
        linarith [(div_le_iff₀' (hp k)).mp
          ((div_le_div_of_nonneg_right hnum (hp k).le).trans (hK₁ k hk).le), hp k]
      rw [← Real.log_div (hp k).ne' (hp (k + 1)).ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (hp k) (hp (k + 1)))).trans ?_
      rw [div_sub_one (hp (k + 1)).ne',
        show 2 * d k = |finiteDiff h (k + N₀)| / (h (k + N₀) / 2) by dsimp [d]; ring]
      exact (div_le_div_of_nonneg_right hnum (hp (k + 1)).le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (div_pos (hp k) zero_lt_two) hhalf)
    have htel (m : ℕ) :
        Real.log (h (K₁ + N₀)) - Real.log (h (K₁ + m + N₀)) ≤ 2 * ∑' k : ℕ, d k := by
      have hsub := Finset.sum_range_sub' (fun r ↦ Real.log (h (K₁ + r + N₀))) m
      simp only [add_zero] at hsub
      have h1 : Real.log (h (K₁ + N₀)) - Real.log (h (K₁ + m + N₀)) ≤
          2 * ∑ r ∈ Finset.range m, d (K₁ + r) := by
        rw [Finset.mul_sum, ← hsub]; exact Finset.sum_le_sum fun r _ ↦ by
          simpa [Nat.add_assoc, Nat.add_left_comm] using hstep (K₁ + r) (Nat.le_add_right _ _)
      have h2 : ∑ r ∈ Finset.range m, d (K₁ + r) ≤ ∑ i ∈ Finset.range (K₁ + m), d i := by
        rw [Finset.sum_range_add]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ hd_nn _)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (hd_sum.sum_le_tsum _ fun _ _ ↦ hd_nn _)) zero_le_two)
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp h0).2
      (Real.exp (Real.log (h (K₁ + N₀)) - 2 * (∑' k : ℕ, d k) - 1)) (Real.exp_pos _))
    have hlt := Real.log_lt_log (hp (K₁ + M₂)) (hM₂ (K₁ + M₂ + N₀) (by omega))
    rw [Real.log_exp] at hlt; linarith [htel M₂]
  let l : ℕ → ℕ := Nat.rec (hinf 1 zero_lt_one 0).choose fun m prev ↦
    (hinf (1 / (m + 2 : ℝ)) (by positivity) (prev + 1)).choose
  refine ⟨l, strictMono_nat_of_lt_succ fun m ↦
    (hinf (1 / (m + 2 : ℝ)) (by positivity) (l m + 1)).choose_spec.1,
    (tendsto_add_atTop_iff_nat 1).mp <| Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε); refine ⟨M₀, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hh _) (hB _))]
  exact ((hinf (1 / (m + 2 : ℝ)) (by positivity) (l m + 1)).choose_spec.2).trans
    ((div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ hε).mp
      (hM₀.trans_le (by exact_mod_cast (by omega : M₀ ≤ m + 2)))))

private lemma sum_by_parts_eigenfun {X : Type*} {φ : ℕ → X → ℝ} (h : ℕ → ℝ) (x y : X) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), h j * (φ j x * φ j y)) = h N * (∑ j ∈ Finset.range (N + 1),
      φ j x * φ j y) - ∑ i ∈ Finset.range N, finiteDiff h i * (∑ j ∈ Finset.range (i + 1),
      φ j x * φ j y) := by
  induction N with | zero => simp | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun i ↦ finiteDiff h i * _),
      Finset.sum_range_succ (n := N + 1), finiteDiff_apply]; ring

section AbelAndMonotoneBounds
variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X} [IsProbabilityMeasure D]

/-- Finite-difference Abel-summation bound on the population KRR Lebesgue constant:
`lebesgueConst M tau ≤ ∑' i, |finiteDiff (krrFilterWeight M tau) i| * spectralLebesgueSeq M i`. -/
theorem lebesgueConst_le_tsum_abs_finiteDiff (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau) (hBdd : ∀ i : ℕ, BddAbove (Set.range fun x : X ↦
      ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D))
    (hSum : Summable (fun i : ℕ ↦
      |finiteDiff (krrFilterWeight M tau) i| * spectralLebesgueSeq M i)) :
    lebesgueConst M tau ≤
      ∑' i : ℕ, |finiteDiff (krrFilterWeight M tau) i| * spectralLebesgueSeq M i := by
  set h := krrFilterWeight M tau; set B := spectralLebesgueSeq M
  obtain ⟨l, hl_mono, hl_zero⟩ := exists_strictMono_tendsto_mul_zero
    (krrFilterWeight_nonneg M htau.le) (spectralLebesgueSeq_nonneg M)
    (tendsto_krrFilterWeight_atTop M htau) hSum
  refine lebesgueConst_le_of_l1Norm_le M htau fun x ↦ ?_
  let c (j : ℕ) : ℝ := M.eigenval j * M.eigenfun j x / (tau + M.eigenval j)
  let U (N : ℕ) : Lp ℝ 2 D := ∑ j ∈ Finset.range (N + 1), c j • mercerEigenfunLp M j
  have hU_t := (hasSum_popKRRKernelLp M htau x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hl1_t : Tendsto (fun N : ℕ ↦ ∫ y, |U N y| ∂D) atTop
      (𝓝 (∫ y, |popKRRKernelLp M tau x y| ∂D)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hU_t))
    have h1 := ((Lp.memLp (U N)).integrable one_le_two).abs
    have h2 := ((Lp.memLp (popKRRKernelLp M tau x)).integrable one_le_two).abs
    rw [Real.norm_eq_abs, ← integral_sub h1 h2]
    refine (abs_integral_le_integral_abs.trans (integral_mono_ae
      (by simpa [Real.norm_eq_abs] using (h1.sub h2).abs)
      ((Lp.memLp (U N - popKRRKernelLp M tau x)).integrable one_le_two).abs ?_)).trans
      (integral_abs_le_l2Norm _)
    filter_upwards [Lp.coeFn_sub (U N) (popKRRKernelLp M tau x)] with y hy
    rw [hy, Pi.sub_apply]; exact abs_abs_sub_abs_le_abs_sub _ _
  have hU_b (N : ℕ) : (∫ y, |U N y| ∂D) ≤ h N * B N + ∑' i : ℕ, |finiteDiff h i| * B i := by
    have hae_j (j : ℕ) : (⇑(c j • mercerEigenfunLp M j) : X → ℝ) =ᵐ[D]
        fun y ↦ h j * (M.eigenfun j x * M.eigenfun j y) := by
      filter_upwards [Lp.coeFn_smul (c j) (mercerEigenfunLp M j), coeFn_mercerEigenfunLp M j]
        with y hsm hjy
      rw [hsm, Pi.smul_apply, hjy, smul_eq_mul]; dsimp [c, h, krrFilterWeight]; ring
    have hae_sum : (⇑(U N) : X → ℝ) =ᵐ[D]
        fun y ↦ ∑ j ∈ Finset.range (N + 1), h j * (M.eigenfun j x * M.eigenfun j y) := by
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (N + 1))
        (fun j ↦ c j • mercerEigenfunLp M j),
        (eventually_all_finset (Finset.range (N + 1))).mpr fun j _ ↦ hae_j j] with y hy hj
      rw [hy]; exact Finset.sum_congr rfl hj
    rw [integral_congr_ae (hae_sum.mono fun _ hy ↦ congrArg abs hy)]
    let S (i : ℕ) (y : X) : ℝ := ∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y
    have hS (i : ℕ) : Integrable (fun y ↦ |S i y|) D := ((memLp_finsetSum _ fun j _ ↦
      (memLp_mercerEigenfun M j).const_mul (M.eigenfun j x)).integrable one_le_two).norm
    have hpt (y : X) : |∑ j ∈ Finset.range (N + 1), h j * (M.eigenfun j x * M.eigenfun j y)| ≤
        h N * |S N y| + ∑ i ∈ Finset.range N, |finiteDiff h i| * |S i y| := by
      rw [sum_by_parts_eigenfun h x y N]
      exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg
        (krrFilterWeight_nonneg M htau.le N)])
        ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)))
    have hint : Integrable (fun y ↦
        |∑ j ∈ Finset.range (N + 1), h j * (M.eigenfun j x * M.eigenfun j y)|) D :=
      ((memLp_finsetSum _ fun j _ ↦ ((memLp_mercerEigenfun M j).const_mul
        (M.eigenfun j x)).const_mul (h j)).integrable one_le_two).norm
    have hsum := integrable_finsetSum (Finset.range N) fun i _ ↦ (hS i).const_mul |finiteDiff h i|
    refine (integral_mono hint (((hS N).const_mul (h N)).add hsum) hpt).trans ?_
    dsimp only [Pi.add_apply]; rw [integral_add ((hS N).const_mul _) hsum,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ (hS i).const_mul _]
    simp_rw [integral_const_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (integral_abs_sum_eigenfun_le_spectralLebesgueSeq M (hBdd N) x)
        (krrFilterWeight_nonneg M htau.le N))
      ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (integral_abs_sum_eigenfun_le_spectralLebesgueSeq M (hBdd i) x) (abs_nonneg _)).trans
        (hSum.sum_le_tsum (Finset.range N) fun i _ ↦
          mul_nonneg (abs_nonneg _) (spectralLebesgueSeq_nonneg M i)))
  exact le_of_tendsto_of_tendsto (hl1_t.comp hl_mono.tendsto_atTop)
    (by simpa only [zero_add] using
      hl_zero.add (tendsto_const_nhds (x := ∑' i : ℕ, |finiteDiff h i| * B i)))
    (.of_forall fun m ↦ hU_b _)

/-- Weakened display form of the finite-difference Lebesgue constant bound including
`krrFilterWeight M tau 0 * spectralLebesgueSeq M 0`. -/
theorem lebesgueConst_le_add_tsum_abs_finiteDiff (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau) (hBdd : ∀ i : ℕ, BddAbove (Set.range fun x : X ↦
      ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D))
    (hSum : Summable (fun i : ℕ ↦
      |finiteDiff (krrFilterWeight M tau) i| * spectralLebesgueSeq M i)) :
    lebesgueConst M tau ≤ krrFilterWeight M tau 0 * spectralLebesgueSeq M 0 +
      ∑' i : ℕ, |finiteDiff (krrFilterWeight M tau) i| * spectralLebesgueSeq M i :=
  (lebesgueConst_le_tsum_abs_finiteDiff M htau hBdd hSum).trans (le_add_of_nonneg_left
    (mul_nonneg (krrFilterWeight_nonneg M htau.le 0) (spectralLebesgueSeq_nonneg M 0)))

/-- Under `HasLogSpectralLebesgueGrowth M C_B`, the Lebesgue constant is bounded by
`C_B * ∑' i, |finiteDiff (krrFilterWeight M tau) i| * log (e + i + 1)`. -/
theorem lebesgueConst_le_tsum_log_of_hasLogSpectralLebesgueGrowth (M : MercerDecomposition k D)
    {tau C_B : ℝ} (htau : 0 < tau) (hGrowth : HasLogSpectralLebesgueGrowth M C_B)
    (hSum : Summable (fun i : ℕ ↦
      |finiteDiff (krrFilterWeight M tau) i| * Real.log (Real.exp 1 + (i + 1 : ℝ)))) :
    lebesgueConst M tau ≤ C_B * ∑' i : ℕ,
      |finiteDiff (krrFilterWeight M tau) i| * Real.log (Real.exp 1 + (i + 1 : ℝ)) := by
  obtain ⟨_, hBdd, hB_le⟩ := (hasLogSpectralLebesgueGrowth_iff M C_B).mp hGrowth
  have hterm (i : ℕ) : |finiteDiff (krrFilterWeight M tau) i| * spectralLebesgueSeq M i ≤
      C_B * (|finiteDiff (krrFilterWeight M tau) i| * Real.log (Real.exp 1 + (i + 1 : ℝ))) :=
    (mul_le_mul_of_nonneg_left (hB_le i) (abs_nonneg _)).trans_eq (by ring)
  have hSumB := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (abs_nonneg _) (spectralLebesgueSeq_nonneg M i)) hterm (hSum.mul_left C_B)
  exact (lebesgueConst_le_tsum_abs_finiteDiff M htau hBdd hSumB).trans
    ((hSumB.tsum_le_tsum hterm (hSum.mul_left C_B)).trans_eq tsum_mul_left)
end AbelAndMonotoneBounds

/-- Trace identity `∑' j, M.eigenval j = ∫ x, k x x ∂D` on any measure space. -/
theorem tsum_eigenval_eq_integral_diag {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    {D : Measure X} (M : MercerDecomposition k D) : ∑' j : ℕ, M.eigenval j = ∫ x, k x x ∂D := by
  let f (j : ℕ) (x : X) : ℝ := M.eigenval j * M.eigenfun j x * M.eigenfun j x
  have hf_int (j : ℕ) : Integrable (f j) D := by
    simpa [f, sq, mul_assoc] using ((memLp_two_iff_integrable_sq
      (M.measurable_eigenfun j).aestronglyMeasurable).mp (memLp_mercerEigenfun M j)).const_mul _
  have hf_i (j : ℕ) : ∫ x, f j x ∂D = M.eigenval j := by
    rw [show f j = fun x ↦ M.eigenval j * (M.eigenfun j x * M.eigenfun j x) by
      ext; simp only [f]; ring, integral_const_mul, M.orthonormal_eigenfun j j]; simp
  have hf_s : Summable (fun j : ℕ ↦ ∫ x, ‖f j x‖ ∂D) := by
    convert M.summable_eigenval using 1; ext j
    rw [integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (by
      dsimp [f]; rw [mul_assoc, ← sq]; exact mul_nonneg (M.eigenval_nonneg j) (sq_nonneg _))),
      hf_i j]
  simp_rw [show ∀ x : X, k x x = ∑' j : ℕ, f j x from fun x ↦ (M.hasSum_kernel x x).tsum_eq.symm,
    ← integral_tsum_of_summable_integral_norm hf_int hf_s, hf_i]

/-- Trace bound `∑' j, M.eigenval j ≤ κ` for a stationary bounded kernel. -/
theorem tsum_eigenval_le_of_stationaryBounded {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} {D : Measure X} [IsProbabilityMeasure D]
    (hk : IsStationaryBoundedKernel k κ) (M : MercerDecomposition k D) :
    ∑' j : ℕ, M.eigenval j ≤ κ := by
  rw [tsum_eigenval_eq_integral_diag M]
  by_cases hint : Integrable (fun x : X ↦ k x x) D
  · exact (integral_mono hint (integrable_const κ) hk.diag_le).trans_eq (by simp)
  · rw [integral_undef hint]; exact hk.pos_kappa.le

/-- Any stationary bounded kernel with non-increasing Mercer eigenvalues satisfies polynomial
eigendecay `HasPolyEigendecay M 1 κ` of degree `s = 1` with constant `C₁ = κ`. -/
theorem hasPolyEigendecay_one_of_antitone {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} {D : Measure X} [IsProbabilityMeasure D]
    (hk : IsStationaryBoundedKernel k κ) (M : MercerDecomposition k D)
    (hAnti : Antitone M.eigenval) : HasPolyEigendecay M 1 κ := by
  refine ⟨zero_lt_one, hk.pos_kappa, fun i ↦ ?_⟩
  have h1 : ((i + 1 : ℕ) : ℝ) * M.eigenval i ≤ ∑ j ∈ Finset.range (i + 1), M.eigenval j :=
    (Finset.sum_le_sum fun j hj ↦ hAnti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_eq'
      (by simp)
  have h2 := (M.summable_eigenval.sum_le_tsum (Finset.range (i + 1))
    fun j _ ↦ M.eigenval_nonneg j).trans (tsum_eigenval_le_of_stationaryBounded hk M)
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm,
    ← show ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 by push_cast; ring]
  exact h1.trans h2

private lemma sum_antitone_diff_mul_le (h L : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) (hL : ∀ i, 0 ≤ L i)
    (N : ℕ) : ∑ i ∈ Finset.range N, (h i - h (i + 1)) * L i ≤
      h 0 * L 0 + ∑ i ∈ Finset.range N, h (i + 1) * (L (i + 1) - L i) := by
  have hid : ∑ i ∈ Finset.range N, (h i - h (i + 1)) * L i + h N * L N =
      h 0 * L 0 + ∑ i ∈ Finset.range N, h (i + 1) * (L (i + 1) - L i) := by
    induction N with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n)]; linarith
  linarith [mul_nonneg (hh N) (hL N)]

private lemma log_exp_one_diff_le (i : ℕ) :
    Real.log (Real.exp 1 + ((i + 1 : ℕ) + 1 : ℝ)) - Real.log (Real.exp 1 + (i + 1 : ℝ)) ≤
      1 / (i + 2 : ℝ) := by
  set a : ℝ := Real.exp 1 + (i + 1 : ℝ); have ha : 0 < a := by dsimp [a]; positivity
  rw [show Real.exp 1 + ((i + 1 : ℕ) + 1 : ℝ) = a + 1 by dsimp [a]; push_cast; ring,
    ← Real.log_div (by positivity) ha.ne', show (a + 1) / a = 1 + 1 / a by field_simp]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_; rw [add_sub_cancel_left]
  exact one_div_le_one_div_of_le (by positivity) (by dsimp [a]; linarith [Real.exp_one_gt_d9])

private lemma inv_le_log_succ_sub_log (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by linarith : 0 < x + 1))
  rw [Real.log_div hx.ne' (by linarith),
    show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring] at h1; linarith

/-- Logarithmic Lebesgue constant bound under `HasLogSpectralLebesgueGrowth`,
`Antitone M.eigenval`, and `HasPolyEigendecay M 1 C₁`:
`lebesgueConst M tau ≤ 4 * C_B * log (e + C₁ / tau)`. -/
theorem lebesgueConst_le_mul_log_of_antitone_of_hasPolyEigendecay_one {X : Type*}
    [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X} [IsProbabilityMeasure D]
    (M : MercerDecomposition k D) {C_B C1 tau : ℝ} (htau : 0 < tau)
    (hGrowth : HasLogSpectralLebesgueGrowth M C_B) (hAnti : Antitone M.eigenval)
    (hDecay : HasPolyEigendecay M 1 C1) :
    lebesgueConst M tau ≤ 4 * C_B * Real.log (Real.exp 1 + C1 / tau) := by
  obtain ⟨_, hC1, hmu⟩ := hDecay; set h := krrFilterWeight M tau
  let L (i : ℕ) : ℝ := Real.log (Real.exp 1 + (i + 1 : ℝ))
  have hdeq (i : ℕ) : |finiteDiff h i| = h i - h (i + 1) := by
    rw [finiteDiff_apply, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (antitone_krrFilterWeight M htau hAnti (Nat.le_succ i)))]
  have hL0 : h 0 * L 0 ≤ 2 := by
    have hlt : L 0 ≤ 2 := by
      dsimp [L]; rw [Nat.cast_zero, zero_add]
      exact (Real.log_le_log (by positivity) (by
        rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_one_gt_d9])).trans_eq
        (Real.log_exp 2)
    nlinarith [krrFilterWeight_le_one M htau.le 0, one_le_log_exp_one_add_nat 0]
  set M_cut : ℕ := Nat.ceil (C1 / tau); have hr : 0 < C1 / tau := div_pos hC1 htau
  have hMp : 0 < M_cut := Nat.ceil_pos.mpr hr
  have hhead : ∑ i ∈ Finset.range M_cut, h (i + 1) / (i + 2 : ℝ) ≤
      Real.log (Real.exp 1 + C1 / tau) := by
    have htel : ∑ i ∈ Finset.range M_cut,
        (Real.log ((i + 1 : ℝ) + 1) - Real.log ((i : ℝ) + 1)) = Real.log ((M_cut : ℝ) + 1) := by
      simpa [Nat.cast_add, add_assoc] using
        Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i : ℝ) + 1)) M_cut
    exact (Finset.sum_le_sum fun i _ ↦ (div_le_div_of_nonneg_right
      (krrFilterWeight_le_one M htau.le _) (by positivity)).trans (by
      simpa [add_assoc, one_add_one_eq_two] using
        inv_le_log_succ_sub_log (i + 1 : ℝ) (by positivity))).trans (htel.trans_le
      (Real.log_le_log (by positivity : (0 : ℝ) < (M_cut : ℝ) + 1)
        (by linarith [Nat.ceil_lt_add_one hr.le, Real.exp_one_gt_d9])))
  have htail (K : ℕ) : ∑ r ∈ Finset.range K, h (M_cut + r + 1) / (M_cut + r + 2 : ℝ) ≤ 1 := by
    have hterm (r : ℕ) : h (M_cut + r + 1) / (M_cut + r + 2 : ℝ) ≤
        (C1 / tau) * (1 / (M_cut + r + 1 : ℝ) - 1 / (M_cut + r + 2 : ℝ)) := by
      set j : ℕ := M_cut + r + 1
      have hhj : h j ≤ (C1 / tau) / (j + 1 : ℝ) := (div_le_div_of_nonneg_left
        (M.eigenval_nonneg j) htau (le_add_of_nonneg_right (M.eigenval_nonneg j))).trans
        ((div_le_div_of_nonneg_right (by simpa [Real.rpow_neg_one, div_eq_mul_inv] using hmu j)
          htau.le).trans_eq (by ring))
      rw [show (M_cut + r + 2 : ℝ) = (j + 1 : ℝ) by dsimp [j]; push_cast; ring,
        show (M_cut + r + 1 : ℝ) = (j : ℝ) by dsimp [j]; push_cast; ring]
      have hj : (0 : ℝ) < j := by dsimp [j]; positivity
      calc h j / (j + 1 : ℝ) ≤ ((C1 / tau) / (j + 1 : ℝ)) / (j + 1 : ℝ) :=
            div_le_div_of_nonneg_right hhj (by positivity)
        _ ≤ (C1 / tau) / ((j : ℝ) * (j + 1 : ℝ)) := by
            rw [div_div, ← sq]; exact div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith)
        _ = (C1 / tau) * (1 / (j : ℝ) - 1 / (j + 1 : ℝ)) := by field_simp; ring
    have htel : ∑ r ∈ Finset.range K,
        (1 / (M_cut + r + 1 : ℝ) - 1 / (M_cut + r + 2 : ℝ)) ≤ 1 / (M_cut : ℝ) := by
      have hid := Finset.sum_range_sub' (fun r : ℕ ↦ (1 : ℝ) / (M_cut + r + 1 : ℝ)) K
      simp only [Nat.cast_add, Nat.cast_zero, add_zero] at hid
      rw [show (∑ r ∈ Finset.range K, (1 / (M_cut + r + 1 : ℝ) - 1 / (M_cut + r + 2 : ℝ))) =
          1 / (M_cut + 1 : ℝ) - 1 / (M_cut + K + 1 : ℝ) from by
        convert hid using 2 with r; push_cast; ring_nf]
      exact (sub_le_self _ (by positivity)).trans
        (one_div_le_one_div_of_le (Nat.cast_pos.mpr hMp) (by linarith))
    exact ((Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (htel.trans (one_div_le_one_div_of_le hr (Nat.le_ceil _)))
        hr.le).trans_eq (mul_one_div_cancel hr.ne'))
  have hpart (N : ℕ) : ∑ i ∈ Finset.range N, |finiteDiff h i| * L i ≤
      4 * Real.log (Real.exp 1 + C1 / tau) := by
    have h1 : ∑ i ∈ Finset.range N, h (i + 1) * (L (i + 1) - L i) ≤
        ∑ i ∈ Finset.range (M_cut + N), h (i + 1) / (i + 2 : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (log_exp_one_diff_le i)
        (krrFilterWeight_nonneg M htau.le _)).trans_eq (mul_one_div _ _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left N M_cut))
          fun _ _ _ ↦ div_nonneg (krrFilterWeight_nonneg M htau.le _) (by positivity))
    rw [Finset.sum_range_add, show (∑ x ∈ Finset.range N, h (M_cut + x + 1) /
        ((M_cut + x : ℕ) + 2 : ℝ)) = ∑ r ∈ Finset.range N, h (M_cut + r + 1) /
      (M_cut + r + 2 : ℝ) from Finset.sum_congr rfl fun r _ ↦ by push_cast; ring_nf] at h1
    have hbp := sum_antitone_diff_mul_le h L (krrFilterWeight_nonneg M htau.le)
      (fun i ↦ zero_le_one.trans (one_le_log_exp_one_add_nat i)) N
    simp_rw [← hdeq] at hbp
    have hlog1 : 1 ≤ Real.log (Real.exp 1 + C1 / tau) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hr.le))
    linarith [htail N]
  have hnn (i : ℕ) : 0 ≤ |finiteDiff h i| * L i :=
    mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_log_exp_one_add_nat i))
  exact (lebesgueConst_le_tsum_log_of_hasLogSpectralLebesgueGrowth M htau hGrowth
    (summable_of_sum_range_le hnn hpart)).trans ((mul_le_mul_of_nonneg_left
      (Real.tsum_le_of_sum_range_le hnn hpart)
      ((hasLogSpectralLebesgueGrowth_iff M C_B).mp hGrowth).1.le).trans_eq (by ring))

/-- Logarithmic Lebesgue constant bound for stationary bounded kernels with logarithmic spectral
Lebesgue growth and non-increasing Mercer eigenvalues:
`lebesgueConst M tau ≤ 4 * C_B * log (e + κ / tau)`. -/
theorem lebesgueConst_le_mul_log_of_antitone {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ C_B tau : ℝ} {D : Measure X} [IsProbabilityMeasure D]
    (hk : IsStationaryBoundedKernel k κ) (M : MercerDecomposition k D)
    (hGrowth : HasLogSpectralLebesgueGrowth M C_B) (hAnti : Antitone M.eigenval)
    (htau : 0 < tau) : lebesgueConst M tau ≤ 4 * C_B * Real.log (Real.exp 1 + κ / tau) :=
  lebesgueConst_le_mul_log_of_antitone_of_hasPolyEigendecay_one M htau hGrowth hAnti
    (hasPolyEigendecay_one_of_antitone hk M hAnti)

end FiniteDifferenceBounds
end Papers.arxiv_2605_05967
end
