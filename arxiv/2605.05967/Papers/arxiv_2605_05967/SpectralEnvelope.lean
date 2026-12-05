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

public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.MonotoneLebesgue
public import Papers.arxiv_2605_05967.SpectralLebesgue

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# Monotone Spectral Envelopes and Intrinsic Lebesgue–Dimension Tradeoffs

Formalizes the monotone-envelope reduction, its `s = 1` sparse-spectrum
counterexample, and the deterministic `4^r` lacunary Fourier-diagonal Lebesgue lower bound and
no-same-basis tradeoff in `arXiv:2605.05967v1`, using standard Lean
axioms.

## Main declarations

- **Mercer RKHS & monotone envelope**: `InMercerRKHS` (`_def`, `_iff`, `_eigenfun`),
  `mercerRKHSNormSq` (`_def`, `_apply`, `_nonneg`, `_eigenfun`), `monotoneEigenvalEnvelope` (`_def`,
  `_apply`, `_nonneg`, `le_`, `_antitone`, `_le_of_rpow`, `summable_`),
  `exists_monotoneEnvelope_mercer` (`1 < s` repair + logarithmic Lebesgue bound),
  `not_expzero_at_one` (`s = 1` counterexample), `not_expzero_unbounded_eigenfun` (`s > 1`
  unbounded-eigenfunction counterexample).
- **Lacunary `4^r` obstruction**: `lacunaryEigenval`, `lacunaryKernel`, `lacunaryMercer`,
  `lacunaryKernel_isStationaryBounded`, `lacunaryMercer_hasPolyEffectiveDim`,
  `integral_lacunaryCosSum_pow_four_le`, `integral_abs_lacunaryCosSum_ge` (Zygmund `L¹`-`L²`),
  `lebesgueConst_lacunaryMercer_ge`, `no_same_basis_tradeoff_lacunaryMercer`,
  `exists_kernel_lowerbound_tradeoff`.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_05967

open Filter Finset Matrix MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Mercer RKHS Norm and Monotone Eigenvalue Envelope -/
section MonotoneEnvelope

section RKHSNorm
variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}

/-- Membership in the Mercer RKHS associated with `M`: zero projection onto null modes and
square-summable weighted Fourier coefficients. -/
def InMercerRKHS (M : MercerDecomposition k D) (f : X → ℝ) : Prop :=
  (∀ i : ℕ, M.eigenval i = 0 → ∫ x, M.eigenfun i x * f x ∂D = 0) ∧
    Summable fun i : ℕ ↦ (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i
/-- Definitional characterization of `InMercerRKHS`. -/
lemma inMercerRKHS_def (M : MercerDecomposition k D) (f : X → ℝ) : InMercerRKHS M f ↔
    (∀ i : ℕ, M.eigenval i = 0 → ∫ x, M.eigenfun i x * f x ∂D = 0) ∧
      Summable fun i : ℕ ↦ (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i := by rfl
/-- Simp characterization of `InMercerRKHS`. -/
@[simp, grind =] lemma inMercerRKHS_iff (M : MercerDecomposition k D) (f : X → ℝ) :
    InMercerRKHS M f ↔ (∀ i : ℕ, M.eigenval i = 0 → ∫ x, M.eigenfun i x * f x ∂D = 0) ∧
      Summable fun i : ℕ ↦ (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i := by rfl

/-- Squared Mercer RKHS norm `‖f‖_H^2 = ∑' i, (∫ φ_i f dD)^2 / μ_i`. -/
def mercerRKHSNormSq (M : MercerDecomposition k D) (f : X → ℝ) : ℝ :=
  ∑' i : ℕ, (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i
/-- Definitional equality for `mercerRKHSNormSq`. -/
lemma mercerRKHSNormSq_def (M : MercerDecomposition k D) (f : X → ℝ) : mercerRKHSNormSq M f =
    ∑' i : ℕ, (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i := by rfl
/-- Evaluation of `mercerRKHSNormSq`. -/
@[simp, grind =] lemma mercerRKHSNormSq_apply (M : MercerDecomposition k D) (f : X → ℝ) :
    mercerRKHSNormSq M f = ∑' i : ℕ, (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i := by rfl

/-- The squared Mercer RKHS norm is always nonnegative. -/
theorem mercerRKHSNormSq_nonneg (M : MercerDecomposition k D) (f : X → ℝ) :
    0 ≤ mercerRKHSNormSq M f := tsum_nonneg fun i ↦ div_nonneg (sq_nonneg _) (M.eigenval_nonneg i)

private lemma rkhs_eigenfun_term_eq (M : MercerDecomposition k D) (i : ℕ) :
    (fun j : ℕ ↦ (∫ x, M.eigenfun j x * M.eigenfun i x ∂D) ^ 2 / M.eigenval j) =
      fun j : ℕ ↦ if j = i then 1 / M.eigenval i else 0 := by
  ext j; rw [M.orthonormal_eigenfun j i]; split_ifs with hji <;> [subst hji; skip] <;> simp

/-- Every Mercer eigenfunction with strictly positive eigenvalue belongs to `InMercerRKHS M`. -/
theorem inMercerRKHS_eigenfun (M : MercerDecomposition k D) {i : ℕ} (hi : 0 < M.eigenval i) :
    InMercerRKHS M (M.eigenfun i) := ⟨fun j hj ↦ by rw [M.orthonormal_eigenfun j i,
      ite_eq_right_iff.mpr fun hji ↦ by subst hji; exact (hi.ne' hj).elim],
  by rw [rkhs_eigenfun_term_eq M i]; exact (hasSum_ite_eq i (1 / M.eigenval i)).summable⟩

/-- The squared Mercer RKHS norm of `M.eigenfun i` equals `1 / M.eigenval i`. -/
theorem mercerRKHSNormSq_eigenfun (M : MercerDecomposition k D) (i : ℕ) :
    mercerRKHSNormSq M (M.eigenfun i) = 1 / M.eigenval i := by
  rw [mercerRKHSNormSq_apply, rkhs_eigenfun_term_eq M i, tsum_ite_eq]
end RKHSNorm

/-- Non-increasing tail supremum envelope `μBar_i = ⨆ j, μ_{i + j}` of a sequence `μ`. -/
def monotoneEigenvalEnvelope (μ : ℕ → ℝ) (i : ℕ) : ℝ := ⨆ j : ℕ, μ (i + j)
/-- Definitional equality for `monotoneEigenvalEnvelope`. -/
lemma monotoneEigenvalEnvelope_def (μ : ℕ → ℝ) (i : ℕ) :
    monotoneEigenvalEnvelope μ i = ⨆ j : ℕ, μ (i + j) := by rfl
/-- Evaluation of `monotoneEigenvalEnvelope`. -/
@[simp, grind =] lemma monotoneEigenvalEnvelope_apply (μ : ℕ → ℝ) (i : ℕ) :
    monotoneEigenvalEnvelope μ i = ⨆ j : ℕ, μ (i + j) := by rfl

/-- `monotoneEigenvalEnvelope μ` is nonnegative whenever `μ` is pointwise nonnegative. -/
theorem monotoneEigenvalEnvelope_nonneg {μ : ℕ → ℝ} (hnn : ∀ i, 0 ≤ μ i) (i : ℕ) :
    0 ≤ monotoneEigenvalEnvelope μ i := Real.iSup_nonneg fun j ↦ hnn (i + j)

/-- Every entry `μ i` is dominated by `monotoneEigenvalEnvelope μ i` when `μ` is bounded above. -/
theorem le_monotoneEigenvalEnvelope {μ : ℕ → ℝ} (hbdd : BddAbove (Set.range μ)) (i : ℕ) :
    μ i ≤ monotoneEigenvalEnvelope μ i :=
  le_ciSup (hbdd.mono (Set.range_comp_subset_range (fun j ↦ i + j) μ)) 0

/-- `monotoneEigenvalEnvelope μ` is antitone when `μ` is bounded above. -/
theorem monotoneEigenvalEnvelope_antitone {μ : ℕ → ℝ} (hbdd : BddAbove (Set.range μ)) :
    Antitone (monotoneEigenvalEnvelope μ) := fun a b hab ↦ by
  rw [monotoneEigenvalEnvelope_apply, monotoneEigenvalEnvelope_apply]; refine ciSup_le fun j ↦ ?_
  convert le_ciSup (f := fun k ↦ μ (a + k)) (hbdd.mono
    (Set.range_comp_subset_range (fun k ↦ a + k) μ)) ((b - a) + j) using 1; congr 1; omega

/-- Power-law upper bounds `μ i ≤ C1 * (i + 1)^{-s}` (`s > 0`, `C1 ≥ 0`) pass unchanged to
`monotoneEigenvalEnvelope μ`. -/
theorem monotoneEigenvalEnvelope_le_of_rpow {μ : ℕ → ℝ} {s C1 : ℝ} (hs : 0 < s) (hC1 : 0 ≤ C1)
    (hμ : ∀ i : ℕ, μ i ≤ C1 * ((i + 1 : ℝ) ^ (-s))) (i : ℕ) :
    monotoneEigenvalEnvelope μ i ≤ C1 * ((i + 1 : ℝ) ^ (-s)) :=
  Real.iSup_le (fun j ↦ (hμ (i + j)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)) hC1))
    (mul_nonneg hC1 (Real.rpow_nonneg (by positivity) _))

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 1) ^ (-s) := by
  convert (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective
    Nat.succ_injective using 2; simp [Function.comp_apply]
private lemma rpow_neg_intervalIntegrable' {s : ℝ} (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-s)) volume (a : ℝ) (b : ℝ) :=
  (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl <| by
    rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)] at hx
    exact (lt_of_lt_of_le (Nat.cast_pos.mpr ha) hx.1).ne').intervalIntegrable
private lemma sum_add_one_rpow_neg_tail_le {s : ℝ} (hs : 1 < s) (N K : ℕ) (hN : 0 < N) :
    ∑ i ∈ Finset.range K, ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤ (N : ℝ) ^ (1 - s) / (s - 1) := by
  have h_step (i : ℕ) : ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤
      ∫ x in ((i + N : ℕ) : ℝ)..((i + 1 + N : ℕ) : ℝ), x ^ (-s) := by
    have hm := intervalIntegral.integral_mono_on
      (by exact_mod_cast Nat.le_succ (i + N) : ((i + N : ℕ) : ℝ) ≤ ((i + N + 1 : ℕ) : ℝ))
      intervalIntegrable_const (rpow_neg_intervalIntegrable' (i + N) (i + N + 1) (by omega)
        (Nat.le_succ _)) fun x hx ↦ Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le (by positivity) hx.1) hx.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, show ((i + N + 1 : ℕ) : ℝ) -
      ((i + N : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hm; rwa [Nat.add_right_comm i 1 N]
  have hsum := (Finset.sum_le_sum fun i _ ↦ h_step i).trans_eq (by
    simpa using intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x : ℝ ↦ x ^ (-s)) (a := fun i : ℕ ↦ ((i + N : ℕ) : ℝ)) (n := K)
      fun i _ ↦ rpow_neg_intervalIntegrable' (i + N) (i + 1 + N) (by omega) (by omega))
  have h0 : (0 : ℝ) ∉ Set.uIcc (N : ℝ) ((K : ℝ) + (N : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])]
    exact fun h ↦ by linarith [h.1, (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)] at hsum
  have hid : (((K : ℝ) + (N : ℝ)) ^ (-s + 1) - (N : ℝ) ^ (-s + 1)) / (-s + 1) =
      ((N : ℝ) ^ (1 - s) - ((K : ℝ) + (N : ℝ)) ^ (1 - s)) / (s - 1) := by
    rw [show (-s + 1 : ℝ) = 1 - s by ring]
    field_simp [show (1 - s : ℝ) ≠ 0 by linarith, show (s - 1 : ℝ) ≠ 0 by linarith]; ring
  exact hsum.trans (hid ▸ div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤
      (K : ℝ) + (N : ℝ)) _)) (by linarith))

/-- Summability of `monotoneEigenvalEnvelope μ` under polynomial decay with exponent `s > 1`. -/
theorem summable_monotoneEigenvalEnvelope {μ : ℕ → ℝ} {s C1 : ℝ} (hnn : ∀ i, 0 ≤ μ i)
    (hs : 1 < s) (hC1 : 0 ≤ C1) (hμ : ∀ i : ℕ, μ i ≤ C1 * ((i + 1 : ℝ) ^ (-s))) :
    Summable (monotoneEigenvalEnvelope μ) :=
  Summable.of_nonneg_of_le (monotoneEigenvalEnvelope_nonneg hnn)
    (monotoneEigenvalEnvelope_le_of_rpow (zero_lt_one.trans hs) hC1 hμ)
    ((summable_nat_add_one_rpow_neg hs).mul_left C1)

/-- **Theorem (`\label{theorem:expzero}`, repaired for `1 < s`)**: For any Mercer decomposition
`M` with bounded eigenfunctions and polynomial eigendecay of exponent `s > 1`, the monotone
envelope kernel `kBar(x, y) = ∑' i, (⨆ j ≥ i, μ_j) φ_i(x) φ_i(y)` defines a valid Mercer
decomposition `MBar` preserving eigenfunctions, polynomial eigendecay, polynomial effective
dimension, and RKHS domination `‖f‖_{H̄}^2 ≤ ‖f‖_H^2`, and inherits the logarithmic Lebesgue
constant bound whenever `M` has logarithmic spectral Lebesgue growth. -/
theorem exists_monotoneEnvelope_mercer {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} {D : Measure X} [IsProbabilityMeasure D] (M : MercerDecomposition k D)
    {s C1 Cφ : ℝ} (hDecay : HasPolyEigendecay M s C1) (hs : 1 < s)
    (hφ : ∀ i x, |M.eigenfun i x| ≤ Cφ) :
    ∃ (kBar : X → X → ℝ) (MBar : MercerDecomposition kBar D),
      MBar.eigenfun = M.eigenfun ∧ Antitone MBar.eigenval ∧ HasPolyEigendecay MBar s C1 ∧
      (∃ C2 > 0, HasPolyEffectiveDim MBar s C2) ∧
      (∀ f, InMercerRKHS M f →
        InMercerRKHS MBar f ∧ mercerRKHSNormSq MBar f ≤ mercerRKHSNormSq M f) ∧
      (∀ C_B, HasLogSpectralLebesgueGrowth M C_B → ∀ tau > 0,
        lebesgueConst MBar tau ≤ 4 * C_B * Real.log (Real.exp 1 + C1 / tau)) := by
  obtain ⟨hs0, hC1, hμ⟩ := (hasPolyEigendecay_def M s C1).mp hDecay
  have hμ' : ∀ i : ℕ, M.eigenval i ≤ C1 * ((i : ℝ) + 1) ^ (-s) := fun i ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using hμ i
  set μBar := monotoneEigenvalEnvelope M.eigenval
  have hsum := summable_monotoneEigenvalEnvelope M.eigenval_nonneg hs hC1.le hμ'
  have hbdd : BddAbove (Set.range M.eigenval) := ⟨∑' i, M.eigenval i, by
    rintro _ ⟨i, rfl⟩; exact M.summable_eigenval.le_tsum i fun j _ ↦ M.eigenval_nonneg j⟩
  have hk_sum (x y : X) : Summable fun i : ℕ ↦ μBar i * M.eigenfun i x * M.eigenfun i y := by
    have hCφ : 0 ≤ Cφ := (abs_nonneg _).trans (hφ 0 x)
    refine Summable.of_norm_bounded (g := fun i : ℕ ↦ μBar i * (Cφ * Cφ))
      (hsum.mul_right _) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (monotoneEigenvalEnvelope_nonneg M.eigenval_nonneg i), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hφ i x) (hφ i y) (abs_nonneg _) hCφ)
      (monotoneEigenvalEnvelope_nonneg M.eigenval_nonneg i)
  let MBar : MercerDecomposition (fun x y ↦ ∑' i : ℕ, μBar i * M.eigenfun i x * M.eigenfun i y)
      D :=
    { eigenval := μBar, eigenfun := M.eigenfun
      eigenval_nonneg := monotoneEigenvalEnvelope_nonneg M.eigenval_nonneg
      summable_eigenval := hsum, measurable_eigenfun := M.measurable_eigenfun
      orthonormal_eigenfun := M.orthonormal_eigenfun
      hasSum_kernel := fun x y ↦ (hk_sum x y).hasSum }
  have hBarDecay : HasPolyEigendecay MBar s C1 := (hasPolyEigendecay_def MBar s C1).mpr ⟨hs0, hC1,
    fun i ↦ (monotoneEigenvalEnvelope_le_of_rpow hs0 hC1.le hμ' i).trans_eq (by ring_nf)⟩
  have hBarDecay1 : HasPolyEigendecay MBar 1 C1 := (hasPolyEigendecay_def MBar 1 C1).mpr
    ⟨zero_lt_one, hC1, fun i ↦ ((hasPolyEigendecay_def MBar s C1).mp hBarDecay).2.2 i |>.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by linarith)) hC1.le)⟩
  have hAnti : Antitone MBar.eigenval := monotoneEigenvalEnvelope_antitone hbdd
  refine ⟨_, MBar, rfl, hAnti, hBarDecay, hBarDecay.hasPolyEffectiveDim, fun f hf ↦ ?_,
    fun C_B hG tau htau ↦ lebesgueConst_le_mul_log_of_antitone_of_hasPolyEigendecay_one
      MBar htau (hG.of_eigenfun_eq rfl) hAnti hBarDecay1⟩
  obtain ⟨hf0, hfSum⟩ := (inMercerRKHS_iff M f).mp hf
  have hle_term (i : ℕ) : (∫ x, MBar.eigenfun i x * f x ∂D) ^ 2 / MBar.eigenval i ≤
      (∫ x, M.eigenfun i x * f x ∂D) ^ 2 / M.eigenval i := by
    rcases eq_or_lt_of_le (M.eigenval_nonneg i) with h0 | hpos
    · have hci := hf0 i h0.symm; simp [MBar, hci]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) hpos (le_monotoneEigenvalEnvelope hbdd i)
  have hBarSum : Summable fun i : ℕ ↦ (∫ x, MBar.eigenfun i x * f x ∂D) ^ 2 / MBar.eigenval i :=
    Summable.of_nonneg_of_le (fun i ↦ div_nonneg (sq_nonneg _) (MBar.eigenval_nonneg i))
      hle_term hfSum
  exact ⟨(inMercerRKHS_iff MBar f).mpr ⟨fun i hi ↦ hf0 i (le_antisymm
    ((le_monotoneEigenvalEnvelope hbdd i).trans hi.le) (M.eigenval_nonneg i)), hBarSum⟩,
    hBarSum.tsum_le_tsum hle_term hfSum⟩

end MonotoneEnvelope

/-! ### 2. Pair-Symmetric Fourier-Diagonal Kernels and the `s = 1` Counterexample -/
section FourierDiagonalAndCounterexample

private lemma tsum_pair_eq {g : ℕ → ℝ} (hg : Summable g) :
    ∑' i : ℕ, g i = g 0 + ∑' m : ℕ, (g (2 * m + 1) + g (2 * m + 2)) := by
  have h1 : Summable fun m : ℕ ↦ g (2 * m + 1) := hg.comp_injective fun a b h ↦ by omega
  have h2 : Summable fun m : ℕ ↦ g (2 * m + 2) := hg.comp_injective fun a b h ↦ by omega
  rw [hg.tsum_eq_zero_add, ← tsum_even_add_odd (f := fun n ↦ g (n + 1))
    (by simpa [Nat.add_comm] using h1) (by simpa [Nat.add_assoc] using h2), h1.tsum_add h2]
private lemma fourierPair_prod_add (m : ℕ) (x y : unitCube 1) :
    realFourierBasis1D (2 * m + 1) x * realFourierBasis1D (2 * m + 1) y +
      realFourierBasis1D (2 * m + 2) x * realFourierBasis1D (2 * m + 2) y =
      2 * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x.1 0 - y.1 0)) := by
  rw [show 2 * m + 1 = 2 * (m + 1) - 1 by omega, show 2 * m + 2 = 2 * (m + 1) by omega,
    realFourierBasis1D_two_mul_sub_one (by omega), realFourierBasis1D_two_mul_sub_one (by omega),
    realFourierBasis1D_two_mul (by omega), realFourierBasis1D_two_mul (by omega), mul_sub,
    Real.cos_sub, show ∀ a b c d : ℝ, Real.sqrt 2 * a * (Real.sqrt 2 * b) +
      Real.sqrt 2 * c * (Real.sqrt 2 * d) = Real.sqrt 2 ^ 2 * (a * b + c * d) from
      fun _ _ _ _ ↦ by ring, Real.sq_sqrt zero_le_two]
private lemma summable_fourierDiagonalTerm {μ : ℕ → ℝ} (hnn : ∀ i, 0 ≤ μ i)
    (hsum : Summable μ) (x y : unitCube 1) :
    Summable fun i : ℕ ↦ μ i * realFourierBasis1D i x * realFourierBasis1D i y := by
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ 2 * μ i) (hsum.mul_left 2) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnn i), mul_assoc]
  have hb := mul_le_mul (abs_realFourierBasis1D_le i x) (abs_realFourierBasis1D_le i y)
    (abs_nonneg _) (Real.sqrt_nonneg 2)
  rw [Real.mul_self_sqrt zero_le_two] at hb
  exact (mul_le_mul_of_nonneg_left hb (hnn i)).trans_eq (by ring)
private def fourierDiagonalKernel (μ : ℕ → ℝ) (x y : unitCube 1) : ℝ :=
  ∑' i : ℕ, μ i * realFourierBasis1D i x * realFourierBasis1D i y
private def fourierDiagonalMercer {μ : ℕ → ℝ} (hnn : ∀ i, 0 ≤ μ i) (hsum : Summable μ) :
    MercerDecomposition (fourierDiagonalKernel μ) witnessMeasure where
  eigenval := μ; eigenfun := realFourierBasis1D; eigenval_nonneg := hnn
  summable_eigenval := hsum; measurable_eigenfun := measurable_realFourierBasis1D
  orthonormal_eigenfun := orthonormal_realFourierBasis1D
  hasSum_kernel x y := (summable_fourierDiagonalTerm hnn hsum x y).hasSum
private lemma fourierDiagonalKernel_isStationaryBounded {μ : ℕ → ℝ} (hnn : ∀ i, 0 ≤ μ i)
    (hsum : Summable μ) (hsym : ∀ m : ℕ, μ (2 * m + 1) = μ (2 * m + 2))
    {κ : ℝ} (hκ1 : 1 ≤ κ) (hκ : ∑' i : ℕ, μ i ≤ κ) :
    IsStationaryBoundedKernel (fourierDiagonalKernel μ) κ := by
  let K0 (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    μ 0 + ∑' m : ℕ, 2 * μ (2 * m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * u 0)
  have hμ1 : Summable fun m : ℕ ↦ 2 * μ (2 * m + 1) :=
    (hsum.comp_injective fun a b h ↦ by omega).mul_left 2
  have htsum_eq : ∑' i : ℕ, μ i = μ 0 + ∑' m : ℕ, 2 * μ (2 * m + 1) := by
    rw [tsum_pair_eq hsum]; congr 1; exact tsum_congr fun m ↦ by rw [hsym m]; ring
  refine ⟨fun n xs ↦ ?_, ⟨K0, fun x y ↦ ?_, fun x y ↦ ?_⟩, hκ1⟩
  · have hH : (Matrix.of fun i j : Fin n ↦
        fourierDiagonalKernel μ (xs i) (xs j)).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, fourierDiagonalKernel]
      exact tsum_congr fun m ↦ by ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
    have hs (i j : Fin n) : Summable fun m : ℕ ↦
        μ m * (z i * realFourierBasis1D m (xs i)) * (z j * realFourierBasis1D m (xs j)) := by
      convert ((summable_fourierDiagonalTerm hnn hsum (xs i) (xs j)).mul_left (z i)).mul_right
        (z j) using 1; ext m; ring
    have hq : star z ⬝ᵥ ((Matrix.of fun i j : Fin n ↦
        fourierDiagonalKernel μ (xs i) (xs j)) *ᵥ z) =
        ∑' m : ℕ, μ m * (∑ i : Fin n, z i * realFourierBasis1D m (xs i)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, fourierDiagonalKernel]
      simp_rw [Finset.mul_sum, show ∀ i j : Fin n, z i * ((∑' m : ℕ,
          μ m * realFourierBasis1D m (xs i) * realFourierBasis1D m (xs j)) * z j) = ∑' m : ℕ,
          μ m * (z i * realFourierBasis1D m (xs i)) * (z j * realFourierBasis1D m (xs j))
        from fun i j ↦ by rw [← tsum_mul_right, ← tsum_mul_left]; exact tsum_congr fun m ↦ by ring]
      trans ∑ i : Fin n, ∑' m : ℕ, ∑ j : Fin n,
          μ m * (z i * realFourierBasis1D m (xs i)) * (z j * realFourierBasis1D m (xs j))
      · exact Finset.sum_congr rfl fun i _ ↦ (Summable.tsum_finsetSum fun j _ ↦ hs i j).symm
      rw [← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hs i j]
      refine tsum_congr fun m ↦ ?_; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq]; exact tsum_nonneg fun m ↦ mul_nonneg (hnn m) (sq_nonneg _)
  · rw [fourierDiagonalKernel, tsum_pair_eq (summable_fourierDiagonalTerm hnn hsum x y)]
    dsimp only [K0]; congr 1
    · simp
    · refine tsum_congr fun m ↦ ?_
      rw [← hsym m, show μ (2 * m + 1) * realFourierBasis1D (2 * m + 1) x *
          realFourierBasis1D (2 * m + 1) y + μ (2 * m + 1) * realFourierBasis1D (2 * m + 2) x *
          realFourierBasis1D (2 * m + 2) y = μ (2 * m + 1) * (realFourierBasis1D (2 * m + 1) x *
          realFourierBasis1D (2 * m + 1) y + realFourierBasis1D (2 * m + 2) x *
          realFourierBasis1D (2 * m + 2) y) by ring, fourierPair_prod_add, PiLp.sub_apply]; ring
  · have hcos_sum : Summable fun m : ℕ ↦
        ‖2 * μ (2 * m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x.1 - y.1) 0)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hnn _))]
        exact mul_le_of_le_one_right (mul_nonneg zero_le_two (hnn _)) (Real.abs_cos_le_one _)) hμ1
    have hnorm := (norm_tsum_le_tsum_norm hcos_sum).trans (hcos_sum.tsum_le_tsum (fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hnn _))]
      exact mul_le_of_le_one_right (mul_nonneg zero_le_two (hnn _)) (Real.abs_cos_le_one _)) hμ1)
    rw [Real.norm_eq_abs] at hnorm
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (hnn 0)]; linarith [htsum_eq]

private def sparseExpZeroEigenval (i : ℕ) : ℝ := let k := (i + 1) / 2
  if i ≠ 0 ∧ 2 ≤ k ∧ 2 ^ Nat.log 2 k = k then 1 / ((2 * k + 1 : ℕ) : ℝ) else 0

private lemma eigenval_le_of_rkhsNorm_le {X : Type*} [MeasurableSpace X] {k kBar : X → X → ℝ}
    {D : Measure X} {M : MercerDecomposition k D} {MBar : MercerDecomposition kBar D}
    (hφ : MBar.eigenfun = M.eigenfun) (hNorm : ∀ f, InMercerRKHS M f →
      InMercerRKHS MBar f ∧ mercerRKHSNormSq MBar f ≤ mercerRKHSNormSq M f) (i : ℕ) :
    M.eigenval i ≤ MBar.eigenval i := by
  rcases eq_or_lt_of_le (M.eigenval_nonneg i) with h0 | hpos
  · exact h0 ▸ MBar.eigenval_nonneg i
  · obtain ⟨hBar0, hBarNorm⟩ := hNorm (M.eigenfun i) (inMercerRKHS_eigenfun M hpos)
    have hBarPos : 0 < MBar.eigenval i := lt_of_le_of_ne (MBar.eigenval_nonneg i) fun h0 ↦ by
      have h00 := hBar0.1 i h0.symm
      rw [hφ, M.orthonormal_eigenfun i i, ite_eq_left_iff.mpr (by simp)] at h00; norm_num at h00
    rw [mercerRKHSNormSq_eigenfun M i, show mercerRKHSNormSq MBar (M.eigenfun i) =
      1 / MBar.eigenval i from by rw [← hφ]; exact mercerRKHSNormSq_eigenfun MBar i] at hBarNorm
    exact (one_div_le_one_div hBarPos hpos).mp hBarNorm

/-- **Counterexample for `\label{theorem:expzero}` at `s = 1`**: There exists a
stationary bounded Fourier-diagonal kernel `k` on `unitCube 1` under `witnessMeasure` satisfying
`HasPolyEigendecay M 1 1`, yet no summable non-increasing sequence (and hence no same-basis Mercer
decomposition `MBar`) can dominate `M.eigenval` or satisfy `‖f‖_{H̄}^2 ≤ ‖f‖_H^2` on
`InMercerRKHS M`. -/
theorem not_expzero_at_one :
    ∃ (k : unitCube 1 → unitCube 1 → ℝ) (M : MercerDecomposition k witnessMeasure),
      IsStationaryBoundedKernel k 1 ∧ M.eigenfun = realFourierBasis1D ∧
      HasPolyEigendecay M 1 1 ∧
      (¬ ∃ μBar : ℕ → ℝ, Summable μBar ∧ Antitone μBar ∧ ∀ i, M.eigenval i ≤ μBar i) ∧
      (¬ ∃ (kBar : unitCube 1 → unitCube 1 → ℝ)
          (MBar : MercerDecomposition kBar witnessMeasure),
        MBar.eigenfun = M.eigenfun ∧ Antitone MBar.eigenval ∧ ∀ f, InMercerRKHS M f →
          InMercerRKHS MBar f ∧ mercerRKHSNormSq MBar f ≤ mercerRKHSNormSq M f) := by
  have hnn : ∀ i, 0 ≤ sparseExpZeroEigenval i := fun i ↦ by
    dsimp only [sparseExpZeroEigenval]; split_ifs <;> positivity
  have hsym (m : ℕ) : sparseExpZeroEigenval (2 * m + 1) = sparseExpZeroEigenval (2 * m + 2) := by
    dsimp only [sparseExpZeroEigenval]
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 2 + 1) / 2 = m + 1 by omega]
    exact if_congr (by omega) rfl rfl
  have hsum_pair (N : ℕ) : ∑ i ∈ Finset.range (2 * N + 1), sparseExpZeroEigenval i =
      ∑ m ∈ Finset.range N, 2 * sparseExpZeroEigenval (2 * m + 1) := by induction N with
    | zero => simp [sparseExpZeroEigenval]
    | succ N ih => rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, show 2 * N + 1 + 1 = 2 * N + 2 by omega,
        ← hsym N]; ring
  have hpart (N : ℕ) : ∑ i ∈ Finset.range N, sparseExpZeroEigenval i ≤ 1 := by
    let S := (Finset.range N).filter fun m ↦ 2 ≤ m + 1 ∧ 2 ^ Nat.log 2 (m + 1) = m + 1
    have hsub : S ⊆ (Finset.Ico 1 (N + 1)).image (fun r ↦ 2 ^ r - 1) := fun m hm ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hm
      refine Finset.mem_image.mpr ⟨Nat.log 2 (m + 1), Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra hlt; push Not at hlt; have hz : Nat.log 2 (m + 1) = 0 := by omega
        have := hm.2.2; rw [hz, pow_zero] at this; omega
      · have hlt : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self; omega
      · rw [hm.2.2]; omega
    have hgeom (K : ℕ) : ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ (r + 1) = 1 - (1 / 2 : ℝ) ^ K := by
      induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ i ∈ Finset.range N, sparseExpZeroEigenval i
        ≤ ∑ i ∈ Finset.range (2 * N + 1), sparseExpZeroEigenval i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hnn _
      _ = ∑ m ∈ Finset.range N, 2 * sparseExpZeroEigenval (2 * m + 1) := hsum_pair N
      _ = ∑ m ∈ S, 2 * sparseExpZeroEigenval (2 * m + 1) := (Finset.sum_filter_of_ne fun m _ hm ↦ by
          dsimp only [sparseExpZeroEigenval] at hm
          rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega] at hm; by_contra hnot; apply hm
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot h.2).elim, mul_zero]).symm
      _ ≤ ∑ m ∈ S, (1 / 2 : ℝ) ^ Nat.log 2 (m + 1) := Finset.sum_le_sum fun m hm ↦ by
          rw [Finset.mem_filter] at hm; dsimp only [sparseExpZeroEigenval]
          rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hm.2⟩).elim,
            one_div, one_div, ← div_eq_mul_inv, inv_pow, ← one_div]
          push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (2 : ℝ) ^ Nat.log 2 (m + 1) = (m + 1 : ℝ) by exact_mod_cast hm.2.2]
      _ ≤ ∑ m ∈ (Finset.Ico 1 (N + 1)).image (fun r ↦ 2 ^ r - 1),
            (1 / 2 : ℝ) ^ Nat.log 2 (m + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ r ∈ Finset.Ico 1 (N + 1), (1 / 2 : ℝ) ^ r := by
          rw [Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective (by norm_num : 1 < 2)
            (by have h2a := Nat.one_le_pow a 2 zero_lt_two
                have h2b := Nat.one_le_pow b 2 zero_lt_two
                change 2 ^ a - 1 = 2 ^ b - 1 at hab; change 2 ^ a = 2 ^ b; omega)]
          refine Finset.sum_congr rfl fun r hr ↦ ?_; have h1 : 1 ≤ 2 ^ r :=
            Nat.one_le_pow r 2 zero_lt_two
          rw [show 2 ^ r - 1 + 1 = 2 ^ r by omega, Nat.log_pow (by norm_num) r]
      _ = ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) := by
          rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
      _ ≤ 1 := by rw [hgeom N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  have hsum : Summable sparseExpZeroEigenval := summable_of_sum_range_le hnn hpart
  have htsum1 : ∑' i : ℕ, sparseExpZeroEigenval i ≤ 1 := Real.tsum_le_of_sum_range_le hnn hpart
  let k := fourierDiagonalKernel sparseExpZeroEigenval
  let M : MercerDecomposition k witnessMeasure := fourierDiagonalMercer hnn hsum
  have hDecay : HasPolyEigendecay M 1 1 := by
    refine (hasPolyEigendecay_def M 1 1).mpr ⟨zero_lt_one, zero_lt_one, fun i ↦ ?_⟩
    change sparseExpZeroEigenval i ≤ 1 * ((i + 1 : ℝ) ^ (-1 : ℝ))
    rw [one_mul, Real.rpow_neg_one, ← one_div]; dsimp only [sparseExpZeroEigenval]; split_ifs
    · exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : i + 1 ≤ 2 * ((i + 1) / 2) + 1))
    · positivity
  have hno_seq :
      ¬ ∃ μBar : ℕ → ℝ, Summable μBar ∧ Antitone μBar ∧ ∀ i, M.eigenval i ≤ μBar i := by
    rintro ⟨μBar, hμBar_sum, hμBar_anti, hμBar_ge⟩
    have hμBar_nn (i : ℕ) : 0 ≤ μBar i := (M.eigenval_nonneg i).trans (hμBar_ge i)
    have hblock (r : ℕ) (hr : 1 ≤ r) :
        (1 / 3 : ℝ) ≤ ∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), μBar i := by
      have hval : (M.eigenval (2 * 2 ^ r) : ℝ) = 1 / ((2 * 2 ^ r + 1 : ℕ) : ℝ) := by
        change sparseExpZeroEigenval (2 * 2 ^ r) = _
        have h2 : 2 ≤ 2 ^ r := (Nat.pow_le_pow_right zero_lt_two hr).trans_eq' (by norm_num)
        simp [sparseExpZeroEigenval, show (2 * 2 ^ r + 1) / 2 = 2 ^ r by omega, h2,
          Nat.ne_of_gt (by positivity : 0 < 2 * 2 ^ r), Nat.log_pow (by norm_num : 1 < 2) r]
      have hcard : (Finset.Ico (2 ^ r) (2 ^ (r + 1))).card = 2 ^ r := by
        rw [Nat.card_Ico, pow_succ']; omega
      calc (1 / 3 : ℝ) ≤ (2 ^ r : ℝ) * (1 / ((2 * 2 ^ r + 1 : ℕ) : ℝ)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]
            have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
              exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) 2
            push_cast; linarith
        _ ≤ ∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), μBar i :=
            (Finset.sum_le_sum fun i hi ↦ hval ▸ (hμBar_ge (2 * 2 ^ r)).trans (hμBar_anti
              (by rw [Finset.mem_Ico, pow_succ'] at hi; omega))).trans_eq' (by simp [hcard])
    obtain ⟨B, hB⟩ := exists_nat_gt (3 * ∑' i : ℕ, μBar i)
    have hsum_B : (B : ℝ) * (1 / 3 : ℝ) ≤ ∑ i ∈ Finset.range (2 ^ (B + 1)), μBar i :=
      calc (B : ℝ) * (1 / 3 : ℝ) = ∑ _r ∈ Finset.Icc 1 B, (1 / 3 : ℝ) := by simp
        _ ≤ ∑ r ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), μBar i :=
            Finset.sum_le_sum fun r hr ↦ hblock r (Finset.mem_Icc.mp hr).1
        _ = ∑ i ∈ (Finset.Icc 1 B).biUnion (fun r ↦ Finset.Ico (2 ^ r) (2 ^ (r + 1))), μBar i :=
            (Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ by
              rw [Finset.mem_Ico] at h1 h2; rcases lt_or_gt_of_ne hne with hlt | hlt
              · have := Nat.pow_le_pow_right zero_lt_two (by omega : r₁ + 1 ≤ r₂); omega
              · have := Nat.pow_le_pow_right zero_lt_two (by omega : r₂ + 1 ≤ r₁); omega).symm
        _ ≤ ∑ i ∈ Finset.range (2 ^ (B + 1)), μBar i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun r hr i hi ↦ by
              rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]
              exact hi.2.trans_le (Nat.pow_le_pow_right zero_lt_two (by omega)))
              fun _ _ _ ↦ hμBar_nn _
    have := hμBar_sum.sum_le_tsum (Finset.range (2 ^ (B + 1))) fun _ _ ↦ hμBar_nn _; linarith
  refine ⟨k, M, fourierDiagonalKernel_isStationaryBounded hnn hsum hsym le_rfl htsum1, rfl, hDecay,
    hno_seq, fun ⟨_, MBar, hφ, hAnti, hNorm⟩ ↦
      hno_seq ⟨MBar.eigenval, MBar.summable_eigenval, hAnti, eigenval_le_of_rkhsNorm_le hφ hNorm⟩⟩

/-- **Counterexample for `\label{theorem:expzero}` (`s > 1` without bounded eigenfunctions)**:
There exists a stationary bounded kernel `k` (`IsStationaryBoundedKernel k 1`) on `unitCube 1`
under `witnessMeasure` with a Mercer decomposition `M` satisfying `HasPolyEigendecay M 2 1`
(`s = 2 > 1`), yet no same-basis Mercer decomposition `MBar` has non-increasing eigenvalues
and RKHS norm domination `‖f‖_{H̄}^2 ≤ ‖f‖_H^2` on `InMercerRKHS M`. -/
theorem not_expzero_unbounded_eigenfun :
    ∃ (k : unitCube 1 → unitCube 1 → ℝ) (M : MercerDecomposition k witnessMeasure),
      IsStationaryBoundedKernel k 1 ∧ HasPolyEigendecay M 2 1 ∧
      ¬ ∃ (kBar : unitCube 1 → unitCube 1 → ℝ)
          (MBar : MercerDecomposition kBar witnessMeasure),
        MBar.eigenfun = M.eigenfun ∧ Antitone MBar.eigenval ∧ ∀ f, InMercerRKHS M f →
          InMercerRKHS MBar f ∧ mercerRKHSNormSq MBar f ≤ mercerRKHSNormSq M f := by
  let x0 : unitCube 1 := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hcont_proj : Continuous projToUnitCube := Continuous.subtype_mk
    (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)).comp
      (continuous_subtype_val.comp continuous_projIcc)) _
  have hproj (t : ℝ) :
      (projToUnitCube t).1 0 = (Set.projIcc (-1 : ℝ) 1 (by norm_num) t).1 := rfl
  have hpre : projToUnitCube ⁻¹' {x0} ⊆ {0} := fun t ht ↦ by
    have h0 : (Set.projIcc (-1 : ℝ) 1 (by norm_num) t).1 = 0 := by
      simpa [hproj, x0] using congrArg (fun x : unitCube 1 ↦ x.1 0) (Set.mem_singleton_iff.mp ht)
    rcases le_total t (-1) with hle | hge
    · rw [Set.projIcc_of_le_left (by norm_num) hle] at h0; norm_num at h0
    · rcases le_total 1 t with hge1 | hle1
      · rw [Set.projIcc_of_right_le (by norm_num) hge1] at h0; norm_num at h0
      · rwa [Set.projIcc_of_mem (by norm_num) ⟨hge, hle1⟩] at h0
  have hwit : witnessMeasure =
      Measure.map projToUnitCube ((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) := rfl
  have hae : ∀ᵐ x ∂witnessMeasure, x ≠ x0 := ae_iff.mpr <| by
    rw [show {x : unitCube 1 | ¬x ≠ x0} = {x0} by ext; simp, hwit,
      Measure.map_apply hcont_proj.measurable (MeasurableSet.singleton x0), smul_apply, smul_eq_mul,
      bot_unique ((measure_mono hpre).trans
        ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton))]; simp
  let μ : ℕ → ℝ := fun i ↦ if i ≠ 0 ∧ ((i - 1) / 2) % 2 = 0 then
    (1 / 32 : ℝ) * ((((i - 1) / 4 + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) else 0
  have hnn : ∀ i, 0 ≤ μ i := fun i ↦ by dsimp only [μ]; split_ifs <;> positivity
  have hsym (m : ℕ) : μ (2 * m + 1) = μ (2 * m + 2) := by
    dsimp only [μ]
    rw [show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 2 - 1) / 2 = m by omega,
      show (2 * m + 1 - 1) / 4 = m / 2 by omega, show (2 * m + 2 - 1) / 4 = m / 2 by omega]
    exact if_congr (by omega) rfl rfl
  have hrp (a : ℝ) (ha : 0 < a) : a ^ (-2 : ℝ) = 1 / a ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast, one_div]
  have hμ_le (i : ℕ) : μ i ≤ (1 / 2 : ℝ) * (((i : ℝ) + 1) ^ (-2 : ℝ)) := by
    dsimp only [μ]; split_ifs with h
    · set q := (i - 1) / 4
      rw [hrp _ (by positivity), hrp _ (by positivity), Nat.cast_add, Nat.cast_one]
      calc (1 / 32 : ℝ) * (1 / ((q : ℝ) + 1) ^ 2) = 1 / (32 * ((q : ℝ) + 1) ^ 2) := by field_simp
        _ ≤ 1 / (2 * ((i : ℝ) + 1) ^ 2) := by
            have h4 : (i : ℝ) + 1 ≤ 4 * ((q : ℝ) + 1) := by
              exact_mod_cast (by omega : i + 1 ≤ 4 * (q + 1))
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) := by field_simp
    · positivity
  have hp_sum := summable_nat_add_one_rpow_neg (by norm_num : (1 : ℝ) < 2)
  have hp_le : ∑' i : ℕ, ((i : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ by
      rcases N with _ | K
      · norm_num
      · have ht := sum_add_one_rpow_neg_tail_le (s := 2) (by norm_num) 1 K zero_lt_one
        simp only [Nat.cast_add, Nat.cast_one, Real.one_rpow, add_assoc] at ht
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, Real.one_rpow]
        simp only [Nat.cast_add, Nat.cast_one, add_assoc]
        rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at ht; linarith
  have hsum : Summable μ := Summable.of_nonneg_of_le hnn hμ_le (hp_sum.mul_left _)
  have htsum1 : ∑' i : ℕ, μ i ≤ 1 :=
    (hsum.tsum_le_tsum hμ_le (hp_sum.mul_left _)).trans (by rw [tsum_mul_left]; linarith)
  let k := fourierDiagonalKernel μ; let φ : ℕ → unitCube 1 → ℝ := fun i x ↦
    if i % 4 = 3 ∧ x = x0 then (2 : ℝ) ^ (i / 4) else realFourierBasis1D i x
  have hterm_eq (i : ℕ) (x y : unitCube 1) :
      μ i * φ i x * φ i y = μ i * realFourierBasis1D i x * realFourierBasis1D i y := by
    by_cases hi : i % 4 = 3
    · have hμ0 : μ i = 0 := by dsimp only [μ]; rw [ite_eq_right_iff]; rintro ⟨_, h⟩; omega
      simp [hμ0]
    · simp [φ, hi]
  let M : MercerDecomposition k witnessMeasure :=
    { eigenval := μ, eigenfun := φ, eigenval_nonneg := hnn, summable_eigenval := hsum
      measurable_eigenfun := fun i ↦ by
        by_cases hi : i % 4 = 3
        · simpa [φ, hi] using Measurable.ite (MeasurableSet.singleton x0) measurable_const
            (measurable_realFourierBasis1D i)
        · simpa [φ, hi] using measurable_realFourierBasis1D i
      orthonormal_eigenfun := fun i j ↦ by
        rw [← orthonormal_realFourierBasis1D i j]
        exact integral_congr_ae (hae.mono fun x hx ↦ by simp [φ, hx])
      hasSum_kernel := fun x y ↦ by
        dsimp only [k, fourierDiagonalKernel]
        simpa only [hterm_eq] using (summable_fourierDiagonalTerm hnn hsum x y).hasSum }
  have hDecay : HasPolyEigendecay M 2 1 := (hasPolyEigendecay_def M 2 1).mpr
    ⟨zero_lt_two, zero_lt_one, fun i ↦ (hμ_le i).trans (by
      rw [one_mul]; linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) (-2 : ℝ)])⟩
  refine ⟨k, M, fourierDiagonalKernel_isStationaryBounded hnn hsum hsym le_rfl htsum1, hDecay, ?_⟩
  rintro ⟨kBar, MBar, hφ, hAnti, hNorm⟩; have hge := eigenval_le_of_rkhsNorm_le hφ hNorm
  have hpow4 (q : ℕ) (hq : 2 ≤ q) : (q + 2) ^ 2 ≤ 4 ^ q := by
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih =>
      exact (by nlinarith : (q + 3) ^ 2 ≤ 4 * (q + 2) ^ 2).trans
        ((Nat.mul_le_mul_left 4 ih).trans_eq (pow_succ' 4 q).symm)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((MBar.hasSum_kernel x0 x0).summable.tendsto_atTop_zero
    |>.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 32)))
  let q := max 2 N
  have hj_le : (1 / 32 : ℝ) * (((q + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) ≤ MBar.eigenval (4 * q + 3) := by
    have hμ5 : μ (4 * q + 5) = (1 / 32 : ℝ) * (((q + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      dsimp only [μ]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, by omega⟩).elim),
        show (4 * q + 5 - 1) / 4 + 1 = q + 2 by omega]
    exact hμ5 ▸ (hge (4 * q + 5)).trans (hAnti (by omega : 4 * q + 3 ≤ 4 * q + 5))
  have hφ3 : MBar.eigenfun (4 * q + 3) x0 = (2 : ℝ) ^ q := by
    rw [hφ]; change φ (4 * q + 3) x0 = _; dsimp only [φ]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, rfl⟩).elim),
      show (4 * q + 3) / 4 = q by omega]
  have hterm_ge : (1 / 32 : ℝ) ≤
      MBar.eigenval (4 * q + 3) * MBar.eigenfun (4 * q + 3) x0 * MBar.eigenfun (4 * q + 3) x0 := by
    rw [hφ3, mul_assoc, show (2 : ℝ) ^ q * (2 : ℝ) ^ q = (4 : ℝ) ^ q by rw [← mul_pow]; norm_num]
    have hq2 : (((q + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) = 1 / ((q + 2 : ℝ) ^ 2) := by
      rw [hrp _ (by positivity)]; push_cast; rfl
    calc (1 / 32 : ℝ) = (1 / 32 : ℝ) * (1 / (q + 2 : ℝ) ^ 2) * (q + 2 : ℝ) ^ 2 := by field_simp
      _ ≤ MBar.eigenval (4 * q + 3) * (4 : ℝ) ^ q := mul_le_mul (hq2 ▸ hj_le)
          (by exact_mod_cast hpow4 q (le_max_left 2 N)) (by positivity) (MBar.eigenval_nonneg _)
  linarith [hN (4 * q + 3) (by omega)]

end FourierDiagonalAndCounterexample

/-! ### 3. Deterministic `4^r` Lacunary Kernel and Effective Dimension -/
section LacunaryKernel

/-- Lacunary eigenvalue sequence: `((r : ℝ) + 1) ^ (-s)` on pairs `(2 * 4^r - 1, 2 * 4^r)` and
`0` elsewhere. -/
def lacunaryEigenval (s : ℝ) (i : ℕ) : ℝ := let k := (i + 1) / 2
  if i ≠ 0 ∧ 4 ^ Nat.log 4 k = k then ((Nat.log 4 k : ℝ) + 1) ^ (-s) else 0
/-- Definitional equality for `lacunaryEigenval`. -/
lemma lacunaryEigenval_def (s : ℝ) (i : ℕ) : lacunaryEigenval s i =
    let k := (i + 1) / 2
    if i ≠ 0 ∧ 4 ^ Nat.log 4 k = k then ((Nat.log 4 k : ℝ) + 1) ^ (-s) else 0 := by rfl
/-- Explicit evaluation formula for `lacunaryEigenval`. -/
lemma lacunaryEigenval_apply (s : ℝ) (i : ℕ) : lacunaryEigenval s i =
    if i ≠ 0 ∧ 4 ^ Nat.log 4 ((i + 1) / 2) = (i + 1) / 2 then
      ((Nat.log 4 ((i + 1) / 2) : ℝ) + 1) ^ (-s)
    else 0 := by rfl
/-- Evaluation of `lacunaryEigenval` at `0`. -/
@[simp, grind =] lemma lacunaryEigenval_zero (s : ℝ) : lacunaryEigenval s 0 = 0 := by
  simp [lacunaryEigenval_apply]
/-- Value of `lacunaryEigenval` at the cosine mode `2 * 4^r - 1`. -/
@[simp, grind =] lemma lacunaryEigenval_two_mul_four_pow_sub_one (s : ℝ) (r : ℕ) :
    lacunaryEigenval s (2 * 4 ^ r - 1) = ((r : ℝ) + 1) ^ (-s) := by
  have h1 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
  rw [lacunaryEigenval_apply, show (2 * 4 ^ r - 1 + 1) / 2 = 4 ^ r by omega,
    Nat.log_pow (by norm_num : 1 < 4) r]; simp [show 2 * 4 ^ r - 1 ≠ 0 by omega]
/-- Value of `lacunaryEigenval` at the sine mode `2 * 4^r`. -/
@[simp, grind =] lemma lacunaryEigenval_two_mul_four_pow (s : ℝ) (r : ℕ) :
    lacunaryEigenval s (2 * 4 ^ r) = ((r : ℝ) + 1) ^ (-s) := by
  rw [lacunaryEigenval_apply, show (2 * 4 ^ r + 1) / 2 = 4 ^ r by omega,
    Nat.log_pow (by norm_num : 1 < 4) r]; simp [show 2 * 4 ^ r ≠ 0 by positivity]

/-- Every entry of `lacunaryEigenval s` is nonnegative. -/
theorem lacunaryEigenval_nonneg (s : ℝ) (i : ℕ) : 0 ≤ lacunaryEigenval s i := by
  rw [lacunaryEigenval_apply]; split_ifs <;> positivity

private lemma lacunaryEigenval_pair_symm (s : ℝ) (m : ℕ) :
    lacunaryEigenval s (2 * m + 1) = lacunaryEigenval s (2 * m + 2) := by
  rw [lacunaryEigenval_apply, lacunaryEigenval_apply,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 2 + 1) / 2 = m + 1 by omega]
  exact if_congr (by omega) rfl rfl

private lemma tsum_lacunaryEigenval_comp {s : ℝ} {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hF_sum : Summable fun r : ℕ ↦ F (((r : ℝ) + 1) ^ (-s))) :
    Summable (fun i : ℕ ↦ F (lacunaryEigenval s i)) ∧
      ∑' i : ℕ, F (lacunaryEigenval s i) = 2 * ∑' r : ℕ, F (((r : ℝ) + 1) ^ (-s)) := by
  let φ₁ : ℕ → ℕ := fun r ↦ 2 * 4 ^ r - 1; let φ₂ : ℕ → ℕ := fun r ↦ 2 * 4 ^ r
  have hφ₁ : Function.Injective φ₁ := fun a b h ↦ Nat.pow_right_injective (by norm_num : 1 < 4)
    (by have h1 := Nat.one_le_pow a 4 (by norm_num); have h2 := Nat.one_le_pow b 4 (by norm_num)
        change 2 * 4 ^ a - 1 = 2 * 4 ^ b - 1 at h; change 4 ^ a = 4 ^ b; omega)
  have hφ₂ : Function.Injective φ₂ := fun a b h ↦ Nat.pow_right_injective (by norm_num : 1 < 4)
    (by change 2 * 4 ^ a = 2 * 4 ^ b at h; change 4 ^ a = 4 ^ b; omega)
  let g₁ (i : ℕ) : ℝ := if Odd i then F (lacunaryEigenval s i) else 0
  let g₂ (i : ℕ) : ℝ := if i ≠ 0 ∧ Even i then F (lacunaryEigenval s i) else 0
  have hg₁ : HasSum g₁ (∑' r : ℕ, F (((r : ℝ) + 1) ^ (-s))) := by
    rw [← hφ₁.hasSum_iff fun i hi ↦ by
      dsimp only [g₁]; rw [ite_eq_right_iff]; intro hodd
      rw [lacunaryEigenval_apply, ite_eq_right_iff.mpr fun h ↦ (hi ⟨Nat.log 4 ((i + 1) / 2), by
        dsimp [φ₁]; rcases Nat.odd_iff.mp hodd with hmod; omega⟩).elim, hF0]]
    convert hF_sum.hasSum using 1; ext r; have h1 := Nat.one_le_pow r 4 (by norm_num)
    have hodd : Odd (φ₁ r) := ⟨4 ^ r - 1, by dsimp [φ₁]; omega⟩
    dsimp only [Function.comp_apply, g₁]; rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]
    dsimp only [φ₁]; rw [lacunaryEigenval_two_mul_four_pow_sub_one]
  have hg₂ : HasSum g₂ (∑' r : ℕ, F (((r : ℝ) + 1) ^ (-s))) := by
    rw [← hφ₂.hasSum_iff fun i hi ↦ by
      dsimp only [g₂]; rw [ite_eq_right_iff]; rintro ⟨hne, heven⟩
      rw [lacunaryEigenval_apply, ite_eq_right_iff.mpr fun h ↦ (hi ⟨Nat.log 4 ((i + 1) / 2), by
        dsimp [φ₂]; obtain ⟨k, hk⟩ := heven; omega⟩).elim, hF0]]
    convert hF_sum.hasSum using 1; ext r; have hev : Even (φ₂ r) := ⟨4 ^ r, by dsimp [φ₂]; ring⟩
    dsimp only [Function.comp_apply, g₂]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by dsimp [φ₂]; positivity, hev⟩).elim]
    dsimp only [φ₂]; rw [lacunaryEigenval_two_mul_four_pow]
  have heq (i : ℕ) : F (lacunaryEigenval s i) = g₁ i + g₂ i := by
    rcases eq_or_ne i 0 with rfl | hne
    · simp [g₁, g₂, hF0]
    · rcases Nat.even_or_odd i with hev | hod
      · simp [g₁, g₂, hne, hev, Nat.not_odd_iff_even.mpr hev]
      · simp [g₁, g₂, hod, Nat.not_even_iff_odd.mpr hod]
  have hsum_all := hg₁.add hg₂; simp_rw [← heq] at hsum_all
  exact ⟨hsum_all.summable, hsum_all.tsum_eq.trans (by ring)⟩

/-- For `1 < s`, the lacunary eigenvalue sequence `lacunaryEigenval s` is summable. -/
theorem summable_lacunaryEigenval {s : ℝ} (hs : 1 < s) : Summable (lacunaryEigenval s) :=
  (tsum_lacunaryEigenval_comp (F := id) rfl (summable_nat_add_one_rpow_neg hs)).1

/-- Stationary `4^r` lacunary Fourier-diagonal kernel on `unitCube 1`. -/
def lacunaryKernel (s : ℝ) (x y : unitCube 1) : ℝ :=
  fourierDiagonalKernel (lacunaryEigenval s) x y
/-- Definitional equality for `lacunaryKernel`. -/
lemma lacunaryKernel_def (s : ℝ) (x y : unitCube 1) : lacunaryKernel s x y =
    ∑' i : ℕ, lacunaryEigenval s i * realFourierBasis1D i x * realFourierBasis1D i y := by rfl
/-- Evaluation of `lacunaryKernel`. -/
@[simp, grind =] lemma lacunaryKernel_apply (s : ℝ) (x y : unitCube 1) : lacunaryKernel s x y =
    ∑' i : ℕ, lacunaryEigenval s i * realFourierBasis1D i x * realFourierBasis1D i y := by rfl

/-- Explicit Mercer decomposition of `lacunaryKernel s` under `witnessMeasure` for `1 < s`. -/
def lacunaryMercer {s : ℝ} (hs : 1 < s) : MercerDecomposition (lacunaryKernel s) witnessMeasure :=
  fourierDiagonalMercer (lacunaryEigenval_nonneg s) (summable_lacunaryEigenval hs)
/-- Eigenvalue sequence of `lacunaryMercer hs`. -/
lemma lacunaryMercer_eigenval_eq {s : ℝ} (hs : 1 < s) :
    (lacunaryMercer hs).eigenval = lacunaryEigenval s := by rfl
/-- Pointwise eigenvalues of `lacunaryMercer hs`. -/
@[simp, grind =] lemma lacunaryMercer_eigenval {s : ℝ} (hs : 1 < s) (i : ℕ) :
    (lacunaryMercer hs).eigenval i = lacunaryEigenval s i := by rfl
/-- Eigenfunction family of `lacunaryMercer hs`. -/
lemma lacunaryMercer_eigenfun_eq {s : ℝ} (hs : 1 < s) :
    (lacunaryMercer hs).eigenfun = realFourierBasis1D := by rfl
/-- Pointwise eigenfunctions of `lacunaryMercer hs`. -/
@[simp, grind =] lemma lacunaryMercer_eigenfun {s : ℝ} (hs : 1 < s) (i : ℕ) (x : unitCube 1) :
    (lacunaryMercer hs).eigenfun i x = realFourierBasis1D i x := by rfl

/-- For `1 < s`, `lacunaryKernel s` is a stationary bounded kernel with trace bound
`κ = 2 * ∑' r, ((r : ℝ) + 1) ^ (-s)`. -/
theorem lacunaryKernel_isStationaryBounded {s : ℝ} (hs : 1 < s) :
    IsStationaryBoundedKernel (lacunaryKernel s) (2 * ∑' r : ℕ, ((r : ℝ) + 1) ^ (-s)) :=
  have hr := summable_nat_add_one_rpow_neg hs
  have h1 : (1 : ℝ) ≤ ∑' r : ℕ, ((r : ℝ) + 1) ^ (-s) := by
    simpa using hr.le_tsum 0 fun r _ ↦ Real.rpow_nonneg (by positivity) (-s)
  fourierDiagonalKernel_isStationaryBounded (lacunaryEigenval_nonneg s)
    (summable_lacunaryEigenval hs) (lacunaryEigenval_pair_symm s) (by linarith)
    (tsum_lacunaryEigenval_comp (F := id) rfl hr).2.le

/-- For `1 < s`, `lacunaryMercer hs` has polynomial effective dimension of degree `s` with explicit
constant `4 + 2 / (s - 1)`. -/
theorem lacunaryMercer_hasPolyEffectiveDim {s : ℝ} (hs : 1 < s) :
    HasPolyEffectiveDim (lacunaryMercer hs) s (4 + 2 / (s - 1)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine (hasPolyEffectiveDim_def (lacunaryMercer hs) s (4 + 2 / (s - 1))).mpr
    ⟨hs0, by positivity, fun tau ⟨htau0, htau1⟩ ↦ ?_⟩
  let g (r : ℕ) : ℝ := (((r : ℝ) + 1) ^ (-s)) / (tau + ((r : ℝ) + 1) ^ (-s))
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun r ↦ div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
    (fun r ↦ div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) htau0
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)))
    ((summable_nat_add_one_rpow_neg hs).div_const tau)
  have heff : effectiveDim (lacunaryMercer hs) tau = 2 * ∑' r : ℕ, g r := by
    rw [effectiveDim_def]
    exact (tsum_lacunaryEigenval_comp (F := fun x ↦ x / (tau + x)) (by simp) hg_sum).2
  set u : ℝ := tau ^ (-1 / s)
  have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos htau0 htau1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs0.le)
  set N : ℕ := Nat.ceil u; have hN_pos : 0 < N := Nat.ceil_pos.mpr (by linarith)
  have hhead : ∑ r ∈ Finset.range N, g r ≤ 2 * u :=
    (Finset.sum_le_sum fun r _ ↦
      div_le_one_of_le₀ (le_add_of_nonneg_left htau0.le) (by positivity)).trans
      (by simpa using (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith))
  have htail : ∑' r : ℕ, g (r + N) ≤ u / (s - 1) := Real.tsum_le_of_sum_range_le
    (fun r ↦ div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) fun K ↦ by
    have hu_eq : (1 / tau) * u ^ (1 - s) = u := by dsimp only [u]; rw [← Real.rpow_mul htau0.le,
      one_div, ← Real.rpow_neg_one tau, ← Real.rpow_add htau0]; congr 1; field_simp [hs0.ne']; ring
    calc ∑ r ∈ Finset.range K, g (r + N)
        ≤ (1 / tau) * ∑ r ∈ Finset.range K, ((r + N + 1 : ℕ) : ℝ) ^ (-s) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_; dsimp only [g]
          refine (div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) htau0
            (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))).trans_eq ?_
          push_cast; ring
      _ ≤ (1 / tau) * ((N : ℝ) ^ (1 - s) / (s - 1)) :=
          mul_le_mul_of_nonneg_left (sum_add_one_rpow_neg_tail_le hs N K hN_pos) (by positivity)
      _ ≤ (1 / tau) * (u ^ (1 - s) / (s - 1)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) (Nat.le_ceil u)
            (by linarith)) (by linarith)) (by positivity)
      _ = u / (s - 1) := by rw [← mul_div_assoc, hu_eq]
  rw [heff, ← hg_sum.sum_add_tsum_nat_add N]
  linarith [show 2 * (2 * u + u / (s - 1)) = (4 + 2 / (s - 1)) * u by ring]

end LacunaryKernel

/-! ### 4. Zygmund `L¹`-`L²` Inequality, Lebesgue Lower Bound, and No-Same-Basis Tradeoff -/
section LacunaryLowerBound

private lemma four_pow_add_four_pow_add_four_pow_ne_four_pow (a b c d : ℕ) :
    4 ^ a + 4 ^ b + 4 ^ c ≠ 4 ^ d := fun h ↦ by
  have ha := Nat.one_le_pow a 4 (by norm_num); have hb := Nat.one_le_pow b 4 (by norm_num)
  have hc := Nat.one_le_pow c 4 (by norm_num)
  by_cases h1 : d ≤ a ∨ d ≤ b ∨ d ≤ c
  · rcases h1 with h' | h' | h' <;>
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 4) h' <;> omega
  · have had : 4 ^ a ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbd : 4 ^ b ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcd : 4 ^ c ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hd : 4 ^ d = 4 * 4 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    have h4 := Nat.one_le_pow (d - 1) 4 (by norm_num); omega

private lemma four_pow_add_four_pow_eq_iff (a b c d : ℕ) :
    4 ^ a + 4 ^ b = 4 ^ c + 4 ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
  have hlt {x y u v : ℕ} (hxy : 4 ^ x + 4 ^ y = 4 ^ u + 4 ^ v) (hlt : max x y < max u v) :
      False := by
    have hx : 4 ^ x ≤ 4 ^ (max u v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hy : 4 ^ y ≤ 4 ^ (max u v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have huv : 4 ^ (max u v) ≤ 4 ^ u + 4 ^ v := by
      rcases le_total u v with h' | h' <;> simp [h']
    have hm : 4 ^ (max u v) = 4 * 4 ^ (max u v - 1) := by
      rw [← pow_succ', show max u v - 1 + 1 = max u v by omega]
    have h1 := Nat.one_le_pow (max u v - 1) 4 (by norm_num); omega
  have hmax : max a b = max c d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1 <;> [exact hlt h h1; exact hlt h.symm h1]
  have hinj {x y : ℕ} (hxy : 4 ^ x = 4 ^ y) : x = y :=
    Nat.pow_right_injective (by norm_num : 1 < 4) hxy
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [max_eq_right hab, max_eq_right hcd] at hmax; subst hmax; exact Or.inl ⟨hinj (by omega), rfl⟩
  · rw [max_eq_right hab, max_eq_left hdc] at hmax; subst hmax; exact Or.inr ⟨hinj (by omega), rfl⟩
  · rw [max_eq_left hba, max_eq_right hcd] at hmax; subst hmax; exact Or.inr ⟨rfl, hinj (by omega)⟩
  · rw [max_eq_left hba, max_eq_left hdc] at hmax; subst hmax; exact Or.inl ⟨rfl, hinj (by omega)⟩

private lemma integral_witnessMeasure_cos_int_mul_pi (m : ℤ) :
    ∫ y : unitCube 1, Real.cos ((m : ℝ) * Real.pi * y.1 0) ∂witnessMeasure =
      if m = 0 then 1 else 0 := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    set k : ℕ := m.natAbs; have hk : 1 ≤ k := Int.natAbs_pos.mpr hm
    have hcos (y : unitCube 1) : Real.cos ((m : ℝ) * Real.pi * y.1 0) =
        (1 / Real.sqrt 2) * (realFourierBasis1D (2 * k - 1) y * realFourierBasis1D 0 y) := by
      rw [realFourierBasis1D_two_mul_sub_one hk y, realFourierBasis1D_zero, mul_one]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hmk : Real.cos ((m : ℝ) * Real.pi * y.1 0) = Real.cos ((k : ℝ) * Real.pi * y.1 0) := by
        rcases Int.natAbs_eq m with h | h
        · rw [h]; simp [k]
        · rw [show (m : ℝ) = -(k : ℝ) by exact_mod_cast (by omega : m = -(k : ℤ)),
            neg_mul, neg_mul, Real.cos_neg]
      rw [hmk]; field_simp [hsq]
    simp_rw [hcos]; rw [integral_const_mul, orthonormal_realFourierBasis1D (2 * k - 1) 0,
      ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma integrable_of_continuous_cube {f : unitCube 1 → ℝ} (hf : Continuous f) :
    Integrable f witnessMeasure :=
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have : CompactSpace (unitCube 1) := isCompact_iff_compactSpace.mp (isCompact_unitCube 1)
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma continuous_cos_int_cube (m : ℤ) :
    Continuous fun y : unitCube 1 ↦ Real.cos ((m : ℝ) * Real.pi * y.1 0) :=
  Real.continuous_cos.comp (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val))
private lemma continuous_cos_lacunary_cube (k : ℕ) :
    Continuous fun y : unitCube 1 ↦ Real.cos ((4 ^ k : ℝ) * Real.pi * y.1 0) :=
  Real.continuous_cos.comp (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val))
private lemma two_mul_cos_mul_cos_int (m n : ℤ) (y : unitCube 1) :
    2 * (Real.cos ((m : ℝ) * Real.pi * y.1 0) * Real.cos ((n : ℝ) * Real.pi * y.1 0)) =
      Real.cos (((m - n : ℤ) : ℝ) * Real.pi * y.1 0) +
        Real.cos (((m + n : ℤ) : ℝ) * Real.pi * y.1 0) := by
  push_cast; simp only [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
private lemma four_pow_sub3_ne_zero (x y z w : ℕ) :
    (4 : ℤ) ^ x - (4 : ℤ) ^ y - (4 : ℤ) ^ z - (4 : ℤ) ^ w ≠ 0 := fun h ↦
  four_pow_add_four_pow_add_four_pow_ne_four_pow y z w x <| by zify; linarith
private lemma four_pow_pm_eq_zero_iff (a b c d : ℕ) :
    (4 : ℤ) ^ a - (4 : ℤ) ^ b - (4 : ℤ) ^ c + (4 : ℤ) ^ d = 0 ↔
      (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  have h4 : (4 : ℤ) ^ a - (4 : ℤ) ^ b - (4 : ℤ) ^ c + (4 : ℤ) ^ d = 0 ↔
      4 ^ a + 4 ^ d = 4 ^ b + 4 ^ c := by constructor <;> intro h <;> zify at * <;> linarith
  rw [h4, four_pow_add_four_pow_eq_iff]; tauto
private lemma integral_cos_four_prod_eval (A B C D : ℤ) :
    ∫ y : unitCube 1, Real.cos ((A : ℝ) * Real.pi * y.1 0) *
      Real.cos ((B : ℝ) * Real.pi * y.1 0) * Real.cos ((C : ℝ) * Real.pi * y.1 0) *
      Real.cos ((D : ℝ) * Real.pi * y.1 0) ∂witnessMeasure =
      (1 / 8 : ℝ) *
        ((if A - B - C + D = 0 then 1 else 0) + (if A - B + C - D = 0 then 1 else 0) +
         (if A - B - C - D = 0 then 1 else 0) + (if A - B + C + D = 0 then 1 else 0) +
         (if A + B - C + D = 0 then 1 else 0) + (if A + B + C - D = 0 then 1 else 0) +
         (if A + B - C - D = 0 then 1 else 0) + (if A + B + C + D = 0 then 1 else 0)) := by
  let cs (m : ℤ) (y : unitCube 1) : ℝ := Real.cos ((m : ℝ) * Real.pi * y.1 0)
  have hc (m : ℤ) : Integrable (cs m) witnessMeasure :=
    integrable_of_continuous_cube (continuous_cos_int_cube m)
  have hprod (y : unitCube 1) : cs A y * cs B y * cs C y * cs D y =
      (1 / 8 : ℝ) * (cs (A - B - C + D) y + cs (A - B + C - D) y +
        cs (A - B - C - D) y + cs (A - B + C + D) y + cs (A + B - C + D) y +
        cs (A + B + C - D) y + cs (A + B - C - D) y + cs (A + B + C + D) y) := by
    have h1 := two_mul_cos_mul_cos_int A B y; have h2 := two_mul_cos_mul_cos_int C D y
    have h3 := two_mul_cos_mul_cos_int (A - B) (C - D) y
    have h4 := two_mul_cos_mul_cos_int (A - B) (C + D) y
    have h5 := two_mul_cos_mul_cos_int (A + B) (C - D) y
    have h6 := two_mul_cos_mul_cos_int (A + B) (C + D) y
    rw [show (A - B) - (C - D) = A - B - C + D by ring,
      show (A - B) + (C - D) = A - B + C - D by ring] at h3
    rw [show (A - B) - (C + D) = A - B - C - D by ring,
      show (A - B) + (C + D) = A - B + C + D by ring] at h4
    rw [show (A + B) - (C - D) = A + B - C + D by ring,
      show (A + B) + (C - D) = A + B + C - D by ring] at h5
    rw [show (A + B) - (C + D) = A + B - C - D by ring,
      show (A + B) + (C + D) = A + B + C + D by ring] at h6
    have h8 : 8 * (cs A y * cs B y * cs C y * cs D y) =
        2 * ((2 * (cs A y * cs B y)) * (2 * (cs C y * cs D y))) := by ring
    change _ = _ at h1 h2 h3 h4 h5 h6; rw [h1, h2] at h8
    have h9 : 2 * ((cs (A - B) y + cs (A + B) y) * (cs (C - D) y + cs (C + D) y)) =
        2 * (cs (A - B) y * cs (C - D) y) + 2 * (cs (A - B) y * cs (C + D) y) +
        2 * (cs (A + B) y * cs (C - D) y) + 2 * (cs (A + B) y * cs (C + D) y) := by ring
    rw [h3, h4, h5, h6] at h9; linarith
  change ∫ y, cs A y * cs B y * cs C y * cs D y ∂witnessMeasure = _
  rw [show (fun y : unitCube 1 ↦ cs A y * cs B y * cs C y * cs D y) = _ from funext hprod,
    integral_const_mul]
  have hadd {f g : unitCube 1 → ℝ} (hf : Integrable f witnessMeasure)
      (hg : Integrable g witnessMeasure) : Integrable (fun y ↦ f y + g y) witnessMeasure :=
        hf.add hg
  have hi2 := hadd (hc (A - B - C + D)) (hc (A - B + C - D))
  have hi3 := hadd hi2 (hc (A - B - C - D)); have hi4 := hadd hi3 (hc (A - B + C + D))
  have hi5 := hadd hi4 (hc (A + B - C + D)); have hi6 := hadd hi5 (hc (A + B + C - D))
  have hi7 := hadd hi6 (hc (A + B - C - D))
  rw [integral_add hi7 (hc _), integral_add hi6 (hc _), integral_add hi5 (hc _),
    integral_add hi4 (hc _), integral_add hi3 (hc _), integral_add hi2 (hc _),
    integral_add (hc _) (hc _)]
  simp_rw [cs, integral_witnessMeasure_cos_int_mul_pi]
private lemma integral_witness_cos_four_mul_bound (a b c d : ℕ) :
    let I := ∫ y : unitCube 1, Real.cos ((4 ^ a : ℝ) * Real.pi * y.1 0) *
      Real.cos ((4 ^ b : ℝ) * Real.pi * y.1 0) * Real.cos ((4 ^ c : ℝ) * Real.pi * y.1 0) *
      Real.cos ((4 ^ d : ℝ) * Real.pi * y.1 0) ∂witnessMeasure
    (¬ ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) → I = 0) ∧
      I ≤ (1 / 4 : ℝ) * ((if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0)) := by
  have hev := integral_cos_four_prod_eval ((4 : ℤ) ^ a) ((4 : ℤ) ^ b) ((4 : ℤ) ^ c) ((4 : ℤ) ^ d)
  have hcast (n : ℕ) : (((4 : ℤ) ^ n : ℤ) : ℝ) = (4 ^ n : ℝ) := by push_cast; rfl
  simp_rw [hcast] at hev
  have hs3 : (4 : ℤ) ^ a - (4 : ℤ) ^ b - (4 : ℤ) ^ c - (4 : ℤ) ^ d ≠ 0 :=
    four_pow_sub3_ne_zero a b c d
  have hs4 : (4 : ℤ) ^ a - (4 : ℤ) ^ b + (4 : ℤ) ^ c + (4 : ℤ) ^ d ≠ 0 := fun h ↦
    four_pow_sub3_ne_zero b a c d (by linarith)
  have hs5 : (4 : ℤ) ^ a + (4 : ℤ) ^ b - (4 : ℤ) ^ c + (4 : ℤ) ^ d ≠ 0 := fun h ↦
    four_pow_sub3_ne_zero c a b d (by linarith)
  have hs6 : (4 : ℤ) ^ a + (4 : ℤ) ^ b + (4 : ℤ) ^ c - (4 : ℤ) ^ d ≠ 0 := fun h ↦
    four_pow_sub3_ne_zero d a b c (by linarith)
  have hs8 : (4 : ℤ) ^ a + (4 : ℤ) ^ b + (4 : ℤ) ^ c + (4 : ℤ) ^ d ≠ 0 := by positivity
  simp only [hs3, hs4, hs5, hs6, hs8, ↓reduceIte, add_zero] at hev
  have hs1_iff : (4 : ℤ) ^ a - (4 : ℤ) ^ b - (4 : ℤ) ^ c + (4 : ℤ) ^ d = 0 ↔
      (a = b ∧ c = d) ∨ (a = c ∧ b = d) := four_pow_pm_eq_zero_iff a b c d
  have hs2_iff : (4 : ℤ) ^ a - (4 : ℤ) ^ b + (4 : ℤ) ^ c - (4 : ℤ) ^ d = 0 ↔
      (a = b ∧ c = d) ∨ (a = d ∧ b = c) := by
    rw [show (4 : ℤ) ^ a - (4 : ℤ) ^ b + (4 : ℤ) ^ c - (4 : ℤ) ^ d =
      (4 : ℤ) ^ a - (4 : ℤ) ^ b - (4 : ℤ) ^ d + (4 : ℤ) ^ c by ring, four_pow_pm_eq_zero_iff]
    simp only [eq_comm]
  have hs7_iff : (4 : ℤ) ^ a + (4 : ℤ) ^ b - (4 : ℤ) ^ c - (4 : ℤ) ^ d = 0 ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    rw [show (4 : ℤ) ^ a + (4 : ℤ) ^ b - (4 : ℤ) ^ c - (4 : ℤ) ^ d =
      (4 : ℤ) ^ a - (4 : ℤ) ^ c - (4 : ℤ) ^ d + (4 : ℤ) ^ b by ring, four_pow_pm_eq_zero_iff]
    simp only [eq_comm]
  refine ⟨fun hnone ↦ ?_, ?_⟩
  · have hn1 : (4 : ℤ) ^ a - (4 : ℤ) ^ b - (4 : ℤ) ^ c + (4 : ℤ) ^ d ≠ 0 := fun h ↦
      hnone (by rcases hs1_iff.mp h with h' | h' <;> [exact Or.inl h'; exact Or.inr (Or.inl h')])
    have hn2 : (4 : ℤ) ^ a - (4 : ℤ) ^ b + (4 : ℤ) ^ c - (4 : ℤ) ^ d ≠ 0 := fun h ↦
      hnone (by rcases hs2_iff.mp h with h' | h' <;> [exact Or.inl h'; exact Or.inr (Or.inr h')])
    have hn7 : (4 : ℤ) ^ a + (4 : ℤ) ^ b - (4 : ℤ) ^ c - (4 : ℤ) ^ d ≠ 0 := fun h ↦
      hnone (by
        rcases hs7_iff.mp h with h' | h' <;> [exact Or.inr (Or.inl h'); exact Or.inr (Or.inr h')])
    rw [hev]; simp only [hn1, hn2, hn7, ↓reduceIte, add_zero, mul_zero]
  · rw [hev]
    have h_ite {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (himp : P → Q ∨ R) :
        (if P then (1 : ℝ) else 0) ≤ (if Q then 1 else 0) + (if R then 1 else 0) := by
      by_cases hP : P
      · rcases himp hP with hQ | hR <;> [simp [hP, hQ]; simp [hP, hR]] <;> split_ifs <;> norm_num
      · simp [hP]; split_ifs <;> norm_num
    linarith [h_ite hs1_iff.mp, h_ite hs2_iff.mp, h_ite hs7_iff.mp]

/-- Second-moment identity for finite lacunary `4^r` cosine sums under `witnessMeasure`. -/
theorem integral_lacunaryCosSum_sq (a : ℕ → ℝ) (N : ℕ) :
    ∫ y : unitCube 1, (∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 2
      ∂witnessMeasure = (1 / 2 : ℝ) * ∑ r ∈ Finset.range N, a r ^ 2 := by
  have hcos_sq (r₁ r₂ : ℕ) : ∫ y : unitCube 1,
      Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) * Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0)
      ∂witnessMeasure = if r₁ = r₂ then (1 / 2 : ℝ) else 0 := by
    have h1 := Nat.one_le_pow r₁ 4 (by norm_num); have h2 := Nat.one_le_pow r₂ 4 (by norm_num)
    have hfn (y : unitCube 1) : Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0) = (1 / 2 : ℝ) *
        (realFourierBasis1D (2 * 4 ^ r₁ - 1) y * realFourierBasis1D (2 * 4 ^ r₂ - 1) y) := by
      rw [realFourierBasis1D_two_mul_sub_one h1 y, realFourierBasis1D_two_mul_sub_one h2 y]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      push_cast; linear_combination -(1 / 2 : ℝ) * Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0) * hsq
    simp_rw [hfn]; rw [integral_const_mul, orthonormal_realFourierBasis1D]
    have hinj : 2 * 4 ^ r₁ - 1 = 2 * 4 ^ r₂ - 1 ↔ r₁ = r₂ :=
      ⟨fun h ↦ Nat.pow_right_injective (by norm_num : 1 < 4) (by change 4 ^ r₁ = 4 ^ r₂; omega),
        fun h ↦ by subst h; rfl⟩
    by_cases hr : r₁ = r₂ <;> simp [hr, hinj]
  have hcc (r₁ r₂ : ℕ) : Continuous fun y : unitCube 1 ↦
      a r₁ * a r₂ * (Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0)) :=
    continuous_const.mul ((continuous_cos_lacunary_cube r₁).mul (continuous_cos_lacunary_cube r₂))
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, mul_mul_mul_comm]
  rw [integral_finsetSum _ fun r₁ _ ↦
    integrable_of_continuous_cube (continuous_finsetSum _ fun r₂ _ ↦ hcc r₁ r₂)]
  simp_rw [integral_finsetSum _ fun r₂ _ ↦ integrable_of_continuous_cube (hcc _ r₂),
    integral_const_mul, hcos_sq]
  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
  rw [Finset.sum_eq_single r₁ (fun r₂ _ hne ↦ by simp [hne.symm]) (fun h ↦ (h hr₁).elim)]
  simp only [↓reduceIte]; ring

/-- Zygmund fourth-moment inequality `∫ S_N^4 dD ≤ 3 * (∫ S_N^2 dD)^2` for lacunary `4^r`
cosine sums on `unitCube 1`. -/
theorem integral_lacunaryCosSum_pow_four_le (a : ℕ → ℝ) (N : ℕ) :
    ∫ y : unitCube 1, (∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 4
      ∂witnessMeasure ≤
      3 * (∫ y : unitCube 1,
        (∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 2
        ∂witnessMeasure) ^ 2 := by
  rw [integral_lacunaryCosSum_sq]; set S2 := ∑ r ∈ Finset.range N, a r ^ 2
  have hexp (y : unitCube 1) :
      (∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 4 =
        ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, ∑ r₃ ∈ Finset.range N,
          ∑ r₄ ∈ Finset.range N, (a r₁ * a r₂ * a r₃ * a r₄) *
            (Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) *
             Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0) *
             Real.cos ((4 ^ r₃ : ℝ) * Real.pi * y.1 0) *
             Real.cos ((4 ^ r₄ : ℝ) * Real.pi * y.1 0)) := by
    have hsq_e : (∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 2 =
        ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N,
          (a r₁ * Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0)) *
            (a r₂ * Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0)) := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_e, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcc4 (r₁ r₂ r₃ r₄ : ℕ) : Continuous fun y : unitCube 1 ↦ a r₁ * a r₂ * a r₃ * a r₄ *
      (Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) * Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₃ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₄ : ℝ) * Real.pi * y.1 0)) :=
    continuous_const.mul ((((continuous_cos_lacunary_cube r₁).mul
      (continuous_cos_lacunary_cube r₂)).mul (continuous_cos_lacunary_cube r₃)).mul
      (continuous_cos_lacunary_cube r₄))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_of_continuous_cube (continuous_finsetSum _
    fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ hcc4 _ _ _ _)]
  simp_rw [integral_finsetSum _ fun _ _ ↦ integrable_of_continuous_cube (continuous_finsetSum _
      fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ hcc4 _ _ _ _),
    integral_finsetSum _ fun _ _ ↦ integrable_of_continuous_cube (continuous_finsetSum _
      fun _ _ ↦ hcc4 _ _ _ _),
    integral_finsetSum _ fun _ _ ↦ integrable_of_continuous_cube (hcc4 _ _ _ _),
    integral_const_mul]
  have hterm (r₁ r₂ r₃ r₄ : ℕ) : (a r₁ * a r₂ * a r₃ * a r₄) *
      (∫ y : unitCube 1, Real.cos ((4 ^ r₁ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₂ : ℝ) * Real.pi * y.1 0) * Real.cos ((4 ^ r₃ : ℝ) * Real.pi * y.1 0) *
        Real.cos ((4 ^ r₄ : ℝ) * Real.pi * y.1 0) ∂witnessMeasure) ≤
      (1 / 4 : ℝ) * ((if r₁ = r₂ ∧ r₃ = r₄ then a r₁ ^ 2 * a r₃ ^ 2 else 0) +
        (if r₁ = r₃ ∧ r₂ = r₄ then a r₁ ^ 2 * a r₂ ^ 2 else 0) +
        (if r₁ = r₄ ∧ r₂ = r₃ then a r₁ ^ 2 * a r₂ ^ 2 else 0)) := by
    obtain ⟨hzero, hle⟩ := integral_witness_cos_four_mul_bound r₁ r₂ r₃ r₄
    by_cases hp : (r₁ = r₂ ∧ r₃ = r₄) ∨ (r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)
    · have hnn : 0 ≤ a r₁ * a r₂ * a r₃ * a r₄ := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [nlinarith [sq_nonneg (a r₁ * a r₃)];
            nlinarith [sq_nonneg (a r₁ * a r₂)]; nlinarith [sq_nonneg (a r₁ * a r₂)]]
      refine (mul_le_mul_of_nonneg_left hle hnn).trans_eq ?_
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h13 : r₁ = r₃ <;> simp [h13] <;> ring
      · by_cases h12 : r₁ = r₂ <;> simp [h12] <;> ring
      · by_cases h12 : r₁ = r₂ <;> simp [h12] <;> ring
    · rw [hzero hp, mul_zero]
      rcases not_or.mp hp with ⟨h1, h23⟩; rcases not_or.mp h23 with ⟨h2, h3⟩; simp [h1, h2, h3]
  refine (Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦
    Finset.sum_le_sum fun r₃ _ ↦ Finset.sum_le_sum fun r₄ _ ↦ hterm r₁ r₂ r₃ r₄).trans_eq ?_
  have hsq_s : S2 ^ 2 = ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, a x ^ 2 * a y ^ 2 := by
    dsimp [S2]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hsum1 : ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, ∑ r₃ ∈ Finset.range N,
      ∑ r₄ ∈ Finset.range N, (if r₁ = r₂ ∧ r₃ = r₄ then a r₁ ^ 2 * a r₃ ^ 2 else 0) = S2 ^ 2 := by
    rw [hsq_s]; refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    rw [Finset.sum_eq_single r₁ (fun r₂ _ h ↦ by simp [h.symm]) (fun h ↦ (h hr₁).elim)]
    refine Finset.sum_congr rfl fun r₃ hr₃ ↦ ?_
    rw [Finset.sum_eq_single r₃ (fun r₄ _ h ↦ by simp [h.symm]) (fun h ↦ (h hr₃).elim)]; simp
  have hsum2 : ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, ∑ r₃ ∈ Finset.range N,
      ∑ r₄ ∈ Finset.range N, (if r₁ = r₃ ∧ r₂ = r₄ then a r₁ ^ 2 * a r₂ ^ 2 else 0) = S2 ^ 2 := by
    rw [hsq_s]; refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
    rw [Finset.sum_eq_single r₁ (fun r₃ _ h ↦ by simp [h.symm]) (fun h ↦ (h hr₁).elim),
      Finset.sum_eq_single r₂ (fun r₄ _ h ↦ by simp [h.symm]) (fun h ↦ (h hr₂).elim)]; simp
  have hsum3 : ∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, ∑ r₃ ∈ Finset.range N,
      ∑ r₄ ∈ Finset.range N, (if r₁ = r₄ ∧ r₂ = r₃ then a r₁ ^ 2 * a r₂ ^ 2 else 0) = S2 ^ 2 := by
    rw [hsq_s]; refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
    rw [Finset.sum_eq_single r₂ (fun r₃ _ h ↦ by simp [h.symm]) (fun h ↦ (h hr₂).elim),
      Finset.sum_eq_single r₁ (fun r₄ _ h ↦ by simp [h.symm]) (fun h ↦ (h hr₁).elim)]; simp
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]; rw [hsum1, hsum2, hsum3]; ring

/-- **Zygmund `L¹`-`L²` inequality** for finite lacunary `4^r` cosine sums:
`∫ |S_N| ≥ (3 / (4 * √2)) * √(∫ S_N^2)`. -/
theorem integral_abs_lacunaryCosSum_ge (a : ℕ → ℝ) (N : ℕ) :
    (3 / (4 * Real.sqrt 2)) * Real.sqrt (∫ y : unitCube 1,
      (∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 2
      ∂witnessMeasure) ≤
      ∫ y : unitCube 1,
        |∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)| ∂witnessMeasure := by
  let S (y : unitCube 1) : ℝ :=
    ∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)
  have hSc : Continuous S :=
    continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_cos_lacunary_cube r)
  set I₂ : ℝ := ∫ y : unitCube 1, S y ^ 2 ∂witnessMeasure
  set I₁ : ℝ := ∫ y : unitCube 1, |S y| ∂witnessMeasure
  set I₄ : ℝ := ∫ y : unitCube 1, S y ^ 4 ∂witnessMeasure
  have hI2_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hI2_nn with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero]; exact integral_nonneg fun _ ↦ abs_nonneg _
  · set α : ℝ := Real.sqrt (2 * I₂); have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
    have hα2 : α ^ 2 = 2 * I₂ := Real.sq_sqrt (by linarith)
    have hα4 : α ^ 4 = 4 * I₂ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hα2]; ring
    have hpt (y : unitCube 1) : S y ^ 2 / α ^ 2 ≤
        (2 / 3 : ℝ) * (|S y| / α) + (1 / 3 : ℝ) * (S y ^ 4 / α ^ 4) := by
      have hpoly : 0 ≤ (|S y| / α - 1) ^ 2 * (|S y| / α + 2) * (|S y| / α) := by positivity
      rw [show S y ^ 2 / α ^ 2 = (|S y| / α) ^ 2 by rw [div_pow, sq_abs],
        show S y ^ 4 / α ^ 4 = (|S y| / α) ^ 4 by
          rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, ← sq_abs (S y), ← pow_mul]]
      linarith
    have hint1 : Integrable (fun y : unitCube 1 ↦ S y ^ 2 / α ^ 2) witnessMeasure :=
      integrable_of_continuous_cube ((hSc.pow 2).div_const _)
    have hintA : Integrable (fun y : unitCube 1 ↦ (2 / 3 : ℝ) * (|S y| / α)) witnessMeasure :=
      integrable_of_continuous_cube (continuous_const.mul (hSc.abs.div_const _))
    have hintB : Integrable (fun y : unitCube 1 ↦ (1 / 3 : ℝ) * (S y ^ 4 / α ^ 4))
        witnessMeasure :=
      integrable_of_continuous_cube (continuous_const.mul ((hSc.pow 4).div_const _))
    have hint := (integral_mono hint1 (hintA.add hintB) hpt).trans_eq (by
        change ∫ y, (2 / 3 : ℝ) * (|S y| / α) + (1 / 3 : ℝ) * (S y ^ 4 / α ^ 4) ∂witnessMeasure = _
        rw [integral_add hintA hintB, integral_const_mul, integral_const_mul,
          integral_div, integral_div])
    rw [integral_div, hα2, hα4, div_mul_cancel_right₀ hpos.ne'] at hint
    have h14 : (1 / 3 : ℝ) * (I₄ / (4 * I₂ ^ 2)) ≤ 1 / 4 := by
      nlinarith [div_le_div_of_nonneg_right (integral_lacunaryCosSum_pow_four_le a N)
        (by positivity : (0 : ℝ) ≤ 4 * I₂ ^ 2),
        show 3 * I₂ ^ 2 / (4 * I₂ ^ 2) = 3 / 4 by field_simp]
    have hI1 : (3 / 8 : ℝ) * α ≤ I₁ := by
      calc (3 / 8 : ℝ) * α = ((3 / 2 : ℝ) * α) * (1 / 4) := by ring
        _ ≤ ((3 / 2 : ℝ) * α) * ((2 / 3 : ℝ) * (I₁ / α)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = I₁ := by field_simp [hα.ne']
    have hsq : (3 / (4 * Real.sqrt 2)) * Real.sqrt I₂ = (3 / 8 : ℝ) * α := by
      have hinv : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero, one_mul,
          Real.mul_self_sqrt zero_le_two]
      calc (3 / (4 * Real.sqrt 2)) * Real.sqrt I₂
          = (3 / 4 : ℝ) * (Real.sqrt 2 / 2) * Real.sqrt I₂ := by rw [← hinv]; ring
        _ = (3 / 8 : ℝ) * α := by dsimp [α]; rw [Real.sqrt_mul zero_le_two]; ring
    exact hsq ▸ hI1

/-- **Lower bound on the Lebesgue constant of `lacunaryMercer hs`**: for every `s > 1`, there
exists `c_lo > 0` such that `c_lo * √(effectiveDim (lacunaryMercer hs) tau) ≤ lebesgueConst M tau`
for all `tau ∈ (0, 1]`. -/
theorem lebesgueConst_lacunaryMercer_ge {s : ℝ} (hs : 1 < s) :
    ∃ c_lo > 0, ∀ tau ∈ Set.Ioc (0 : ℝ) 1,
      c_lo * Real.sqrt (effectiveDim (lacunaryMercer hs) tau) ≤
        lebesgueConst (lacunaryMercer hs) tau := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  set M := lacunaryMercer hs; set C2 : ℝ := 4 + 2 / (s - 1); have hC2 : 0 < C2 := by positivity
  refine ⟨3 / (8 * Real.sqrt (2 * C2)), by positivity, fun tau ⟨htau0, htau1⟩ ↦ ?_⟩
  let x₀ : unitCube 1 := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hφ_odd (k : ℕ) (hk : 1 ≤ k) : M.eigenfun (2 * k - 1) x₀ = Real.sqrt 2 := by
    rw [lacunaryMercer_eigenfun, realFourierBasis1D_two_mul_sub_one hk]; simp [x₀]
  let g (i : ℕ) : Lp ℝ 2 witnessMeasure :=
    (M.eigenval i * M.eigenfun i x₀ / (tau + M.eigenval i)) • mercerEigenfunLp M i
  let φ₁ : ℕ → ℕ := fun r ↦ 2 * 4 ^ r - 1
  have hφ₁ : Function.Injective φ₁ := fun r₁ r₂ h ↦ Nat.pow_right_injective (by norm_num : 1 < 4)
    (by have h1 := Nat.one_le_pow r₁ 4 (by norm_num); have h2 := Nat.one_le_pow r₂ 4 (by norm_num)
        change 2 * 4 ^ r₁ - 1 = 2 * 4 ^ r₂ - 1 at h; change 4 ^ r₁ = 4 ^ r₂; omega)
  have hg_out (i : ℕ) (hi : i ∉ Set.range φ₁) : g i = 0 := by
    dsimp only [g]
    rcases eq_or_ne i 0 with rfl | hne
    · rw [lacunaryMercer_eigenval, lacunaryEigenval_zero, zero_mul, zero_div, zero_smul]
    · rcases Nat.even_or_odd i with ⟨k, hk⟩ | hod
      · have heq : i = 2 * k := by omega
        rw [heq, lacunaryMercer_eigenfun, realFourierBasis1D_two_mul (by omega)]; simp [x₀]
      · have hμ0 : M.eigenval i = 0 := by
          rw [lacunaryMercer_eigenval, lacunaryEigenval_apply, ite_eq_right_iff]
          intro ⟨_, hpow⟩; exfalso; apply hi; refine ⟨Nat.log 4 ((i + 1) / 2), ?_⟩
          dsimp [φ₁]; rcases Nat.odd_iff.mp hod with hmod; omega
        rw [hμ0]; simp
  let a (r : ℕ) : ℝ := 2 * krrFilterWeight M tau (φ₁ r)
  let U (N : ℕ) : Lp ℝ 2 witnessMeasure := ∑ r ∈ Finset.range N, g (φ₁ r)
  have hU_tend : Tendsto U atTop (𝓝 (popKRRKernelLp M tau x₀)) :=
    ((hφ₁.hasSum_iff hg_out).mpr (hasSum_popKRRKernelLp M htau0 x₀)).tendsto_sum_nat
  have hae (N : ℕ) : (⇑(U N) : unitCube 1 → ℝ) =ᵐ[witnessMeasure]
      fun y ↦ ∑ r ∈ Finset.range N, a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0) := by
    have hterm (r : ℕ) : (⇑(g (φ₁ r)) : unitCube 1 → ℝ) =ᵐ[witnessMeasure]
        fun y ↦ a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0) := by
      filter_upwards [Lp.coeFn_smul
          (M.eigenval (φ₁ r) * M.eigenfun (φ₁ r) x₀ / (tau + M.eigenval (φ₁ r)))
          (mercerEigenfunLp M (φ₁ r)), coeFn_mercerEigenfunLp M (φ₁ r)] with y hsm hj
      have h1 := Nat.one_le_pow r 4 (by norm_num)
      rw [hsm, Pi.smul_apply, smul_eq_mul, hj, show φ₁ r = 2 * 4 ^ r - 1 by rfl,
        hφ_odd (4 ^ r) h1, lacunaryMercer_eigenfun, realFourierBasis1D_two_mul_sub_one h1 y]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      dsimp only [a]; rw [krrFilterWeight_apply]; push_cast
      linear_combination (M.eigenval (2 * 4 ^ r - 1) / (tau + M.eigenval (2 * 4 ^ r - 1)) *
        Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) * hsq
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun r ↦ g (φ₁ r)),
      (eventually_all_finset (Finset.range N)).mpr fun r _ ↦ hterm r] with y hy hr
    rw [hy]; exact Finset.sum_congr rfl hr
  have hzyg (N : ℕ) : (3 / (4 * Real.sqrt 2)) * ‖U N‖ ≤ ∫ y, |U N y| ∂witnessMeasure := by
    have hnorm_sq : ‖U N‖ ^ 2 = ∫ y, (∑ r ∈ Finset.range N,
        a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 2 ∂witnessMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((hae N).mono fun y hy ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, sq]
    have hsqrt : ‖U N‖ = Real.sqrt (∫ y, (∑ r ∈ Finset.range N,
        a r * Real.cos ((4 ^ r : ℝ) * Real.pi * y.1 0)) ^ 2 ∂witnessMeasure) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt, integral_congr_ae ((hae N).mono fun y hy ↦ congrArg abs hy)]
    exact integral_abs_lacunaryCosSum_ge a N
  have hl1_tend : Tendsto (fun N : ℕ ↦ ∫ y, |U N y| ∂witnessMeasure) atTop
      (𝓝 (∫ y, |popKRRKernelLp M tau x₀ y| ∂witnessMeasure)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hU_tend))
    have h1 := ((Lp.memLp (U N)).integrable one_le_two).abs
    have h2 := ((Lp.memLp (popKRRKernelLp M tau x₀)).integrable one_le_two).abs
    rw [Real.norm_eq_abs, ← integral_sub h1 h2]
    refine (abs_integral_le_integral_abs.trans (integral_mono_ae
      (by simpa [Real.norm_eq_abs] using (h1.sub h2).abs)
      ((Lp.memLp (U N - popKRRKernelLp M tau x₀)).integrable one_le_two).abs ?_)).trans
      (integral_abs_le_l2Norm _)
    filter_upwards [Lp.coeFn_sub (U N) (popKRRKernelLp M tau x₀)] with y hy
    rw [hy, Pi.sub_apply]; exact abs_abs_sub_abs_le_abs_sub _ _
  have hker_l1 := le_of_tendsto_of_tendsto (hU_tend.norm.const_mul _) hl1_tend (.of_forall hzyg)
  have hker_l2 : (1 / (4 * C2)) * effectiveDim M tau ≤ ‖popKRRKernelLp M tau x₀‖ ^ 2 := by
    rw [norm_popKRRKernelLp_sq_eq M htau0 x₀]; set u : ℝ := tau ^ (-1 / s)
    have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos htau0 htau1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (zero_lt_one.trans hs).le)
    set K : ℕ := Nat.floor u; have hK_ge_u : u / 2 ≤ K := by
      have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hu1
      linarith [Nat.lt_floor_add_one u]
    have hterm_ge (r : ℕ) (hr : r ∈ Finset.range K) :
        (1 / 2 : ℝ) ≤ (M.eigenval (φ₁ r) * M.eigenfun (φ₁ r) x₀ /
          (tau + M.eigenval (φ₁ r))) ^ 2 := by
      have hrK : ((r : ℝ) + 1) ≤ u := (by exact_mod_cast Finset.mem_range.mp hr :
        (r : ℝ) + 1 ≤ (K : ℝ)).trans (Nat.floor_le (by linarith))
      have hμ_ge : tau ≤ M.eigenval (φ₁ r) := by
        rw [lacunaryMercer_eigenval, lacunaryEigenval_two_mul_four_pow_sub_one]
        have hu_s : u ^ (-s) = tau := by dsimp only [u]; rw [← Real.rpow_mul htau0.le,
          show (-1 / s) * (-s) = 1 by field_simp, Real.rpow_one]
        exact hu_s ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hrK (by linarith)
      rw [show φ₁ r = 2 * 4 ^ r - 1 by rfl, hφ_odd (4 ^ r) (Nat.one_le_pow r 4 (by norm_num)),
        mul_div_right_comm, mul_pow, Real.sq_sqrt zero_le_two]
      have hd : 0 < tau + M.eigenval (2 * 4 ^ r - 1) := by linarith
      have hw : (1 / 2 : ℝ) ≤ M.eigenval (2 * 4 ^ r - 1) / (tau + M.eigenval (2 * 4 ^ r - 1)) := by
        rw [div_le_div_iff₀ two_pos hd]; linarith
      nlinarith
    have hs_t : Summable fun i : ℕ ↦
        (M.eigenval i * M.eigenfun i x₀ / (tau + M.eigenval i)) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
        ((summable_effectiveDim_term M htau0).mul_left 2)
      have hd : 0 < tau + M.eigenval i := by linarith [M.eigenval_nonneg i]
      have hdn := div_nonneg (M.eigenval_nonneg i) hd.le; have hb : M.eigenfun i x₀ ^ 2 ≤ 2 := by
        rw [← Real.sq_sqrt zero_le_two, ← sq_abs, lacunaryMercer_eigenfun]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_realFourierBasis1D_le i x₀) 2
      rw [show (M.eigenval i * M.eigenfun i x₀ / (tau + M.eigenval i)) ^ 2 = M.eigenfun i x₀ ^ 2 *
          ((M.eigenval i / (tau + M.eigenval i)) * (M.eigenval i / (tau + M.eigenval i))) by ring]
      calc M.eigenfun i x₀ ^ 2 * ((M.eigenval i / (tau + M.eigenval i)) *
            (M.eigenval i / (tau + M.eigenval i)))
          ≤ 2 * ((M.eigenval i / (tau + M.eigenval i)) * 1) := mul_le_mul hb
              (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (le_add_of_nonneg_left htau0.le)
                hd.le) hdn) (mul_nonneg hdn hdn) zero_le_two
        _ = 2 * (M.eigenval i / (tau + M.eigenval i)) := by ring
    have heff := (lacunaryMercer_hasPolyEffectiveDim hs).2.2 tau ⟨htau0, htau1⟩
    calc (1 / (4 * C2)) * effectiveDim M tau
        ≤ (1 / (4 * C2)) * (C2 * u) := mul_le_mul_of_nonneg_left heff (by positivity)
      _ ≤ (K : ℝ) * (1 / 2 : ℝ) := by
          rw [show (1 / (4 * C2)) * (C2 * u) = (1 / 4 : ℝ) * u by field_simp [hC2.ne']]; linarith
      _ ≤ ∑ r ∈ Finset.range K, (M.eigenval (φ₁ r) * M.eigenfun (φ₁ r) x₀ /
            (tau + M.eigenval (φ₁ r))) ^ 2 :=
          (Finset.sum_le_sum hterm_ge).trans_eq' (by simp)
      _ = ∑ i ∈ (Finset.range K).image φ₁, (M.eigenval i * M.eigenfun i x₀ /
            (tau + M.eigenval i)) ^ 2 := (Finset.sum_image (f := fun i ↦
            (M.eigenval i * M.eigenfun i x₀ / (tau + M.eigenval i)) ^ 2)
            fun a _ b _ hab ↦ hφ₁ hab).symm
      _ ≤ ∑' i : ℕ, (M.eigenval i * M.eigenfun i x₀ / (tau + M.eigenval i)) ^ 2 :=
          hs_t.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hleb : ∫ y, |popKRRKernelLp M tau x₀ y| ∂witnessMeasure ≤ lebesgueConst M tau := by
    have hk_sb := lacunaryKernel_isStationaryBounded hs
    rw [lebesgueConst_eq_sSup_l1Norm_of_stationaryBounded hk_sb M htau0]
    exact le_csSup (bddAbove_l1Norm_popKRRKernelLp_of_bddAbove_diag M htau0
      ⟨2 * ∑' r : ℕ, ((r : ℝ) + 1) ^ (-s), fun _ ⟨x, hx⟩ ↦ hx ▸ hk_sb.diag_le x⟩) ⟨x₀, rfl⟩
  have hsqrt_le := Real.sqrt_le_sqrt hker_l2
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt_le
  have hconst : 3 / (8 * Real.sqrt (2 * C2)) =
      (3 / (4 * Real.sqrt 2)) * Real.sqrt (1 / (4 * C2)) := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_mul zero_le_two]; ring
  calc 3 / (8 * Real.sqrt (2 * C2)) * Real.sqrt (effectiveDim M tau)
      = (3 / (4 * Real.sqrt 2)) * (Real.sqrt (1 / (4 * C2)) *
          Real.sqrt (effectiveDim M tau)) := by rw [hconst, mul_assoc]
    _ ≤ (3 / (4 * Real.sqrt 2)) * ‖popKRRKernelLp M tau x₀‖ :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ ≤ ∫ y, |popKRRKernelLp M tau x₀ y| ∂witnessMeasure := hker_l1
    _ ≤ lebesgueConst M tau := hleb

private lemma sum_Ico_finiteDiff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, finiteDiff f j = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih, finiteDiff_apply]; ring

/-- **No-same-basis tradeoff**: No Mercer decomposition `MBar` on
`witnessMeasure` sharing the eigenfunctions of `lacunaryMercer hs` can simultaneously satisfy
RKHS norm domination, sub-`τ^{-1/s}` total filter-weight variation, and polynomial effective
dimension. -/
theorem no_same_basis_tradeoff_lacunaryMercer {s : ℝ} (hs : 1 < s)
    {kBar : unitCube 1 → unitCube 1 → ℝ} (MBar : MercerDecomposition kBar witnessMeasure)
    (hφ : MBar.eigenfun = (lacunaryMercer hs).eigenfun)
    (hNorm : ∃ C > 0, ∀ f, InMercerRKHS (lacunaryMercer hs) f →
      InMercerRKHS MBar f ∧
        mercerRKHSNormSq MBar f ≤ C ^ 2 * mercerRKHSNormSq (lacunaryMercer hs) f)
    (hDiff : ∃ s' > s, ∃ C' > 0, ∀ tau ∈ Set.Ioc (0 : ℝ) 1,
      ∑' i : ℕ, |finiteDiff (krrFilterWeight MBar tau) i| ≤ C' * tau ^ (-1 / s')) :
    ¬ ∃ s'' > 0, ∃ C2' > 0, HasPolyEffectiveDim MBar s'' C2' := by
  rintro ⟨s'', hs'', C2', hC2', hEff⟩
  obtain ⟨C, hC, hNorm_le⟩ := hNorm; obtain ⟨s', hs', C', hC', hDiff_le⟩ := hDiff
  obtain ⟨_, _, hEff_le⟩ := (hasPolyEffectiveDim_def MBar s'' C2').mp hEff
  set M := lacunaryMercer hs
  have hμ_ge (r : ℕ) : ((r : ℝ) + 1) ^ (-s) / C ^ 2 ≤ MBar.eigenval (2 * 4 ^ r) := by
    have hpos : 0 < M.eigenval (2 * 4 ^ r) := by
      rw [lacunaryMercer_eigenval, lacunaryEigenval_two_mul_four_pow]; positivity
    obtain ⟨hBar0, hBarNorm⟩ := hNorm_le (M.eigenfun (2 * 4 ^ r)) (inMercerRKHS_eigenfun M hpos)
    have hBarPos : 0 < MBar.eigenval (2 * 4 ^ r) := lt_of_le_of_ne (MBar.eigenval_nonneg _)
      fun h0 ↦ by have h00 := hBar0.1 (2 * 4 ^ r) h0.symm; rw [hφ, M.orthonormal_eigenfun _ _,
        ite_eq_left_iff.mpr (by simp)] at h00; norm_num at h00
    rw [show mercerRKHSNormSq MBar (M.eigenfun (2 * 4 ^ r)) = 1 / MBar.eigenval (2 * 4 ^ r) from
        by rw [← hφ]; exact mercerRKHSNormSq_eigenfun MBar _,
      mercerRKHSNormSq_eigenfun M _, mul_one_div, div_le_div_iff₀ hBarPos hpos] at hBarNorm
    rw [div_le_iff₀ (sq_pos_of_pos hC), mul_comm]; simpa [M] using hBarNorm
  set c_gap : ℝ := C ^ 2 / ((C ^ 2 + 1) * (2 * C ^ 2 + 1)); have hc_gap : 0 < c_gap := by positivity
  have hs0 : 0 < s := zero_lt_one.trans hs; have hs'0 : 0 < s' := hs0.trans hs'
  have hA_ev : ∀ᶠ K : ℕ in atTop, C' * ((2 * (K : ℝ) + 1) ^ (s / s')) < (K : ℝ) * c_gap := by
    have hlim : Tendsto (fun K : ℕ ↦ ((K : ℝ) ^ (1 - s / s'))) atTop atTop :=
      (tendsto_rpow_atTop (by rw [sub_pos, div_lt_one hs'0]; exact hs')).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_atTop.mp hlim) ((C' * (3 : ℝ) ^ (s / s')) / c_gap + 1)] with K hK1 hKlim
    have h1K : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1; have hK_pos : (0 : ℝ) < K := by positivity
    have hpow_le : (2 * (K : ℝ) + 1) ^ (s / s') ≤ (3 : ℝ) ^ (s / s') * (K : ℝ) ^ (s / s') := by
      rw [← Real.mul_rpow (by positivity) hK_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (div_pos hs0 hs'0).le
    have hlt : C' * ((3 : ℝ) ^ (s / s')) < (K : ℝ) ^ (1 - s / s') * c_gap :=
      (div_lt_iff₀ hc_gap).mp (by linarith)
    calc C' * (2 * (K : ℝ) + 1) ^ (s / s')
        ≤ (C' * (3 : ℝ) ^ (s / s')) * (K : ℝ) ^ (s / s') := by nlinarith
      _ < ((K : ℝ) ^ (1 - s / s') * c_gap) * (K : ℝ) ^ (s / s') :=
          mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hK_pos _)
      _ = (K : ℝ) * c_gap := by rw [mul_assoc, mul_comm c_gap, ← mul_assoc,
          ← Real.rpow_add hK_pos, sub_add_cancel, Real.rpow_one, mul_comm]
  have hB_ev : ∀ᶠ K : ℕ in atTop,
      C2' * ((2 * (K : ℝ) + 1) ^ (s / s'')) < ((4 ^ (K - 1) : ℕ) : ℝ) / (2 * C ^ 2 + 1) := by
    set M₀ : ℕ := Nat.ceil (s / s'')
    have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one M₀ (r := (1 / 4 : ℝ))
      (by positivity) (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2
      (1 / (4 * (2 * C ^ 2 + 1) * C2' * (3 : ℝ) ^ M₀ + 1)) (by positivity)] with K hK1 hKlim
    have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hpow_le : (2 * (K : ℝ) + 1) ^ (s / s'') ≤ (3 : ℝ) ^ M₀ * (K : ℝ) ^ M₀ := by
      calc (2 * (K : ℝ) + 1) ^ (s / s'') ≤ (2 * (K : ℝ) + 1) ^ (M₀ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
        _ = (2 * (K : ℝ) + 1) ^ M₀ := Real.rpow_natCast _ M₀
        _ ≤ (3 * (K : ℝ)) ^ M₀ := pow_le_pow_left₀ (by positivity) (by linarith) M₀
        _ = (3 : ℝ) ^ M₀ * (K : ℝ) ^ M₀ := by rw [mul_pow]
    have hprod : (K : ℝ) ^ M₀ * (1 / 4 : ℝ) ^ K < 1 / (4 * (2 * C ^ 2 + 1) * C2' * (3 : ℝ) ^ M₀) :=
      hKlim.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    have h4K_id : ((4 ^ (K - 1) : ℕ) : ℝ) * (4 * (1 / 4 : ℝ) ^ K) = 1 := by
      have hK_eq : (4 : ℝ) ^ K = 4 * (4 : ℝ) ^ (K - 1) := by
        rw [← pow_succ', show K - 1 + 1 = K by omega]
      push_cast; rw [one_div, inv_pow, hK_eq]; field_simp
    have h4K_mul : C2' * (3 : ℝ) ^ M₀ * (K : ℝ) ^ M₀ * (2 * C ^ 2 + 1) * (4 * (1 / 4 : ℝ) ^ K) <
        ((4 ^ (K - 1) : ℕ) : ℝ) * (4 * (1 / 4 : ℝ) ^ K) := by
      rw [h4K_id]; nlinarith [mul_lt_mul_of_pos_right hprod
        (by positivity : 0 < 4 * (2 * C ^ 2 + 1) * C2' * (3 : ℝ) ^ M₀),
        one_div_mul_cancel (by positivity : 4 * (2 * C ^ 2 + 1) * C2' * (3 : ℝ) ^ M₀ ≠ 0)]
    have h4K_gt : C2' * (3 : ℝ) ^ M₀ * (K : ℝ) ^ M₀ < ((4 ^ (K - 1) : ℕ) : ℝ) / (2 * C ^ 2 + 1) :=
      (lt_div_iff₀ (by positivity)).mpr (lt_of_mul_lt_mul_right h4K_mul (by positivity))
    exact (mul_le_mul_of_nonneg_left hpow_le hC2'.le).trans_lt (by linarith)
  obtain ⟨K, hKA, hKB⟩ := (hA_ev.and hB_ev).exists
  have hK1 : 1 ≤ K := by
    by_contra hlt; push Not at hlt; have hK0 : K = 0 := by omega
    subst hK0; simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow, mul_one] at hKA
    linarith [hDiff_le 1 ⟨zero_lt_one, le_rfl⟩ |>.trans' (tsum_nonneg fun _ ↦ abs_nonneg _)]
  set tau : ℝ := ((2 * K + 1 : ℕ) : ℝ) ^ (-s); have htau0 : 0 < tau := by positivity
  have htau1 : tau ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (by omega : 1 ≤ 2 * K + 1)) (by linarith)
  have htau_pow (t : ℝ) : tau ^ (-1 / t) = (2 * (K : ℝ) + 1) ^ (s / t) := by
    dsimp only [tau]; push_cast
    rw [← Real.rpow_mul (by positivity), show (-s) * (-1 / t) = s / t by ring]
  let B (r : ℕ) : Finset ℕ := Finset.Ico (2 * 4 ^ r) (2 * 4 ^ (r + 1) - 1)
  let I (r : ℕ) : Finset ℕ := Finset.Ico (2 * 4 ^ r + 1) (2 * 4 ^ (r + 1) - 1)
  let S_A := (Finset.range (2 * K)).filter fun r ↦ ∃ i ∈ I r, MBar.eigenval i ≤ tau / (2 * C ^ 2)
  let S_B := (Finset.range (2 * K)).filter fun r ↦ ∀ i ∈ I r, tau / (2 * C ^ 2) < MBar.eigenval i
  have hcard_split : S_A.card + S_B.card = 2 * K := by
    have hcomp : S_B = (Finset.range (2 * K)).filter
        fun r ↦ ¬ ∃ i ∈ I r, MBar.eigenval i ≤ tau / (2 * C ^ 2) := by
      ext r; simp only [S_B, Finset.mem_filter, not_exists, not_and, not_le]
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_range]
  rcases le_or_gt K S_A.card with hSA | hSB
  · have hsum_diff : Summable fun j : ℕ ↦ |finiteDiff (krrFilterWeight MBar tau) j| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ by
        rw [finiteDiff_apply]; exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (krrFilterWeight_nonneg MBar htau0.le (j + 1)),
            abs_of_nonneg (krrFilterWeight_nonneg MBar htau0.le j)]))
        (((summable_nat_add_iff 1).mpr (summable_krrFilterWeight MBar htau0)).add
          (summable_krrFilterWeight MBar htau0))
    have hblockA (r : ℕ) (hr : r ∈ S_A) :
        c_gap ≤ ∑ j ∈ B r, |finiteDiff (krrFilterWeight MBar tau) j| := by
      obtain ⟨hr_lt, ⟨i, hi, hi_le⟩⟩ := Finset.mem_filter.mp hr
      have hr2K := Finset.mem_range.mp hr_lt
      have hμ_tau : tau / C ^ 2 ≤ MBar.eigenval (2 * 4 ^ r) := (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (by omega : r + 1 ≤ 2 * K + 1)) (by linarith))
        (sq_nonneg C)).trans (hμ_ge r)
      have hh_lo : 1 / (C ^ 2 + 1) ≤ krrFilterWeight MBar tau (2 * 4 ^ r) := by
        rw [krrFilterWeight_apply, le_div_iff₀ (by linarith [MBar.eigenval_nonneg (2 * 4 ^ r)]),
          one_div, inv_mul_le_iff₀ (by positivity)]
        linarith [(div_le_iff₀' (sq_pos_of_pos hC)).mp hμ_tau]
      have hh_hi : krrFilterWeight MBar tau i ≤ 1 / (2 * C ^ 2 + 1) := by
        rw [krrFilterWeight_apply, div_le_iff₀ (by linarith [MBar.eigenval_nonneg i]),
          one_div, le_inv_mul_iff₀ (by positivity)]
        linarith [(le_div_iff₀' (by positivity : 0 < 2 * C ^ 2)).mp hi_le]
      rw [Finset.mem_Ico] at hi
      calc c_gap = 1 / (C ^ 2 + 1) - 1 / (2 * C ^ 2 + 1) := by dsimp [c_gap]; field_simp; ring
        _ ≤ krrFilterWeight MBar tau (2 * 4 ^ r) - krrFilterWeight MBar tau i := by linarith
        _ ≤ |∑ j ∈ Finset.Ico (2 * 4 ^ r) i, finiteDiff (krrFilterWeight MBar tau) j| := by
            rw [sum_Ico_finiteDiff (krrFilterWeight MBar tau) (by omega), abs_sub_comm]
            exact le_abs_self _
        _ ≤ ∑ j ∈ Finset.Ico (2 * 4 ^ r) i, |finiteDiff (krrFilterWeight MBar tau) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ B r, |finiteDiff (krrFilterWeight MBar tau) j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hi.2.le)
              fun _ _ _ ↦ abs_nonneg _
    have hdisj : (S_A : Set ℕ).PairwiseDisjoint B := fun r₁ _ r₂ _ hne ↦
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [B, Finset.mem_Ico] at h1 h2; rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : 4 ^ (r₁ + 1) ≤ 4 ^ r₂ := Nat.pow_le_pow_right (by norm_num) (by omega); omega
        · have : 4 ^ (r₂ + 1) ≤ 4 ^ r₁ := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have htot : (K : ℝ) * c_gap ≤ ∑' j : ℕ, |finiteDiff (krrFilterWeight MBar tau) j| := calc
        (K : ℝ) * c_gap ≤ (S_A.card : ℝ) * c_gap := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hSA) hc_gap.le
        _ ≤ ∑ r ∈ S_A, ∑ j ∈ B r, |finiteDiff (krrFilterWeight MBar tau) j| :=
            (Finset.sum_le_sum hblockA).trans_eq' (by simp)
        _ = ∑ j ∈ S_A.biUnion B, |finiteDiff (krrFilterWeight MBar tau) j| :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑' j : ℕ, |finiteDiff (krrFilterWeight MBar tau) j| :=
            hsum_diff.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    have hup := hDiff_le tau ⟨htau0, htau1⟩
    rw [htau_pow s'] at hup
    linarith
  · have hSB_ne : S_B.Nonempty := Finset.card_pos.mp (by omega); set rStar := S_B.max' hSB_ne
    have hrStar_ge : K - 1 ≤ rStar := by
      have hle : S_B.card ≤ (Finset.range (rStar + 1)).card := Finset.card_le_card fun r hr ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_B r hr))
      rw [Finset.card_range] at hle; omega
    have hi_le (i : ℕ) (hi : i ∈ I rStar) : 1 / (2 * C ^ 2 + 1) ≤ krrFilterWeight MBar tau i := by
      have hgt := (Finset.mem_filter.mp (Finset.max'_mem S_B hSB_ne)).2 i hi
      rw [krrFilterWeight_apply, le_div_iff₀ (by linarith [MBar.eigenval_nonneg i]),
        one_div, inv_mul_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀' (by positivity : 0 < 2 * C ^ 2)).mp hgt.le]
    have hcard_I : 4 ^ rStar ≤ (I rStar).card := by
      have h1 := Nat.one_le_pow rStar 4 (by norm_num); dsimp only [I]; rw [Nat.card_Ico, pow_succ']
      omega
    have heff_lo : ((4 ^ (K - 1) : ℕ) : ℝ) / (2 * C ^ 2 + 1) ≤ effectiveDim MBar tau := calc
        ((4 ^ (K - 1) : ℕ) : ℝ) / (2 * C ^ 2 + 1) ≤ ((4 ^ rStar : ℕ) : ℝ) / (2 * C ^ 2 + 1) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num)
              hrStar_ge)) (by positivity)
        _ ≤ ((I rStar).card : ℝ) * (1 / (2 * C ^ 2 + 1)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_I) (by positivity)
        _ ≤ ∑ i ∈ I rStar, krrFilterWeight MBar tau i :=
            (Finset.sum_le_sum hi_le).trans_eq' (by simp)
        _ ≤ effectiveDim MBar tau := by
            rw [← tsum_krrFilterWeight MBar tau]
            exact (summable_krrFilterWeight MBar htau0).sum_le_tsum _
              fun _ _ ↦ krrFilterWeight_nonneg MBar htau0.le _
    have hup := hEff_le tau ⟨htau0, htau1⟩
    rw [htau_pow s''] at hup
    linarith

/-- **Theorem**: For every `s > 1`, there exists a stationary bounded
Fourier-diagonal kernel `k` on `unitCube 1` under `witnessMeasure` with polynomial effective
dimension of degree `s`, whose Lebesgue constant grows at least as `√(effectiveDim M tau)` as
`tau → 0⁺`, and which admits no same-basis modification `MBar` simultaneously preserving RKHS
norm domination, sub-`τ^{-1/s}` total filter-weight variation,
  and polynomial effective dimension. -/
theorem exists_kernel_lowerbound_tradeoff {s : ℝ} (hs : 1 < s) :
    ∃ (k : unitCube 1 → unitCube 1 → ℝ) (κ : ℝ) (M : MercerDecomposition k witnessMeasure),
      IsStationaryBoundedKernel k κ ∧ (∃ C2 > 0, HasPolyEffectiveDim M s C2) ∧
      (∃ c_lo > 0, ∀ tau ∈ Set.Ioc (0 : ℝ) 1,
        c_lo * Real.sqrt (effectiveDim M tau) ≤ lebesgueConst M tau) ∧
      (∀ (kBar : unitCube 1 → unitCube 1 → ℝ) (MBar : MercerDecomposition kBar witnessMeasure),
        MBar.eigenfun = M.eigenfun →
        (∃ C > 0, ∀ f, InMercerRKHS M f →
          InMercerRKHS MBar f ∧ mercerRKHSNormSq MBar f ≤ C ^ 2 * mercerRKHSNormSq M f) →
        (∃ s' > s, ∃ C' > 0, ∀ tau ∈ Set.Ioc (0 : ℝ) 1,
          ∑' i : ℕ, |finiteDiff (krrFilterWeight MBar tau) i| ≤ C' * tau ^ (-1 / s')) →
        ¬ ∃ s'' > 0, ∃ C2' > 0, HasPolyEffectiveDim MBar s'' C2') :=
  ⟨lacunaryKernel s, _, lacunaryMercer hs, lacunaryKernel_isStationaryBounded hs,
    ⟨4 + 2 / (s - 1), by positivity, lacunaryMercer_hasPolyEffectiveDim hs⟩,
    lebesgueConst_lacunaryMercer_ge hs,
    fun _ MBar hφ hNorm hDiff ↦ no_same_basis_tradeoff_lacunaryMercer hs MBar hφ hNorm hDiff⟩

end LacunaryLowerBound
end Papers.arxiv_2605_05967
end
