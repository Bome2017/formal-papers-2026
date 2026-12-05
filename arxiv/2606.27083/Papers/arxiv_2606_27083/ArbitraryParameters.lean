module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, and
   Zenan Šabanac, "Discrete space-time wave kernels on regular trees", arXiv:2606.27083 (v1),
   https://arxiv.org/abs/2606.27083. Original paper copyright (c) 2026 Amar Bašić, Lejla
   Smajlović, and Zenan Šabanac, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section
   5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_27083/README.md.
-/

public import Papers.arxiv_2606_27083.Defs
import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Integral

/-!
# Fundamental Solutions for Arbitrary Parameters and Non-Semipositive Growth

Discrete space-time wave kernels on $(q + 1)$-regular trees when $\Delta_{q+1}^{a,b}$ is not
necessarily positive semidefinite, and strictly positive exponential growth when its $\ell^2$
spectrum lies below zero (`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations
* `isRadialWaveSolution_sum_range`, `spatialBesselFactor`, `spatialBesselFactor_eq_telescoping`,
  `spatialBesselFactor_succ_zero`, `spatialBesselFactor_succ_of_pos`.
* `isRadialWaveSolution_treeWaveKernelW`, `isRadialWaveSolution_treeWaveKernelV`,
  `isDiscreteWaveSolution_treeWaveKernelW_of_paramD_ne_zero`,
  `isDiscreteWaveSolution_treeWaveKernelV_of_paramD_ne_zero`,
  `waveOpW_single_eq_treeWaveKernelW_of_paramD_ne_zero`,
  `waveOpV_single_eq_treeWaveKernelV_of_paramD_ne_zero`.
* `genCombLaplacianCLM_adj_eq`, `ballotDiffCoeff`, `adjWaveKernelW`, `adjWaveKernelV`,
  `adjWaveKernelV_eq_sum_range`, `isRadialWaveSolution_adjWaveKernelW`,
  `isRadialWaveSolution_adjWaveKernelV`, `isDiscreteWaveSolution_adjWaveKernelW`,
  `isDiscreteWaveSolution_adjWaveKernelV`, `adjWaveKernelW_eq_fourier_sum`,
  `adjWaveKernelV_eq_fourier_sum`.
* `inner_neg_genCombLaplacianCLM_pow_ge`, `inner_waveOpW_ge_of_neg_spectrum`,
  `treeWaveKernelW_pos_growth_of_neg_spectrum`, `treeWaveKernelW_cubic_example_pos_growth`.

## Source correspondence
`arXiv_Wave_Kernels_on_Trees.tex` (`arXiv:2606.27083v1`), Section 7:
Proposition 7.1 and Remark 7.2 (`\label{rem. why semipos}`, Figure 9).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2606_27083
open Filter Finset SimpleGraph
open scoped ENNReal InnerProductSpace

/-! ### 1. Weighted Telescoping and Spatial Discrete $I$-Bessel Recurrences -/
/-- Discrete time-summation carries an even-type radial wave solution to an odd-type solution. -/
theorem isRadialWaveSolution_sum_range {q : ℕ} {a b : ℝ} {U : ℕ → ℕ → ℝ}
    (hU : IsRadialWaveSolution q a b U) (h₀' : ∀ r, fwdDiff 1 (U r) 0 = 0) :
    IsRadialWaveSolution q a b (fun r t ↦ ∑ s ∈ Finset.range t, U r s) := by
  have ⟨hU0, hUr⟩ := (isRadialWaveSolution_iff q a b U).mp hU
  have htel (r : ℕ) (F : ℕ → ℝ) (hF : ∀ s, U r (s + 2) - 2 * U r (s + 1) + U r s = F s) (t : ℕ) :
      (∑ s ∈ range (t + 2), U r s) - 2 * (∑ s ∈ range (t + 1), U r s) + ∑ s ∈ range t, U r s =
        ∑ s ∈ range t, F s := by
    rw [sum_range_succ, sum_range_succ]; induction t with
    | zero => have h := h₀' r; simp only [fwdDiff_one_apply, zero_add] at h; simp; linarith
    | succ t ih => simp only [sum_range_succ] at ih ⊢; linarith [hF t]
  exact (isRadialWaveSolution_iff _ _ _ _).mpr ⟨fun t ↦ by
    simpa [mul_sum, sum_add_distrib] using htel 0 _ hU0 t, fun r t hr ↦ by
    simpa [mul_sum, sum_add_distrib] using htel r _ (fun s ↦ hUr r s hr) t⟩
/-- Spatial discrete $I$-Bessel factor appearing in `treeWaveKernelW` and `treeWaveKernelV`. -/
noncomputable def spatialBesselFactor (q : ℕ) (c : ℝ) (r k : ℕ) : ℝ :=
  (q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k - ((q : ℝ) - 1) *
    ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
      (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI c (r + 2 * ℓ) k
/-- Definitional formula for `spatialBesselFactor`. -/
theorem spatialBesselFactor_def (q : ℕ) (c : ℝ) (r k : ℕ) : spatialBesselFactor q c r k =
    (q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselI c r k - ((q : ℝ) - 1) *
      ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI c (r + 2 * ℓ) k := by rfl
private lemma weighted_telescoping_zpow {q : ℝ} (hq : q ≠ 0) (A : ℕ → ℝ) (N : ℕ) :
    ∑ ℓ ∈ range (N + 1), q ^ (-(ℓ : ℤ)) * (A ℓ - A (ℓ + 1)) =
      A 0 - (q - 1) * (∑ ℓ ∈ Icc 1 N, q ^ (-(ℓ : ℤ)) * A ℓ) - q ^ (-(N : ℤ)) * A (N + 1) := by
  induction N with | zero => simp | succ N ih =>
    rw [sum_range_succ, ih, show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
      ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp only [mem_Icc]; omega)]
    linear_combination A (N + 1) * (by
      rw [show -((N + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 by omega, zpow_sub_one₀ hq, mul_comm,
        inv_mul_cancel_right₀ hq] : q * q ^ (-((N + 1 : ℕ) : ℤ)) = q ^ (-(N : ℤ)))
/-- Weighted telescoping representation of `spatialBesselFactor` for $q \ge 1$. -/
theorem spatialBesselFactor_eq_telescoping {q : ℕ} (hq : 1 ≤ q) (c : ℝ) (r k : ℕ) :
    spatialBesselFactor q c r k = (q : ℝ) ^ (-(r : ℝ) / 2) *
      ∑ ℓ ∈ Finset.range ((k - r) / 2 + 1), (q : ℝ) ^ (-(ℓ : ℤ)) *
        (Real.discreteBesselI c (r + 2 * ℓ) k - Real.discreteBesselI c (r + 2 * ℓ + 2) k) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htel := weighted_telescoping_zpow hq0.ne'
    (fun ℓ ↦ Real.discreteBesselI c (r + 2 * ℓ) k) ((k - r) / 2)
  simp only [mul_zero, add_zero, show ∀ ℓ, r + 2 * (ℓ + 1) = r + 2 * ℓ + 2 from fun _ ↦ by omega,
    Real.discreteBesselI_of_lt c (by omega : k < r + 2 * ((k - r) / 2) + 2), sub_zero] at htel
  rw [htel, mul_sub, spatialBesselFactor_def, mul_left_comm ((q : ℝ) ^ (-(r : ℝ) / 2))]
  congr 2; rw [mul_sum]; exact sum_congr rfl fun ℓ _ ↦ by
    rw [show -((r + 2 * ℓ : ℕ) : ℝ) / 2 = -(r : ℝ) / 2 + -(ℓ : ℝ) by push_cast; ring,
      Real.rpow_add hq0, Real.rpow_neg hq0.le, Real.rpow_natCast, zpow_neg, zpow_natCast, mul_assoc]
private noncomputable def besselPairDiff (c : ℝ) (n k : ℕ) : ℝ :=
  Real.discreteBesselI c n k - Real.discreteBesselI c (n + 2) k
private lemma besselPairDiff_of_lt (c : ℝ) {n k : ℕ} (h : k < n) : besselPairDiff c n k = 0 := by
  rw [besselPairDiff, Real.discreteBesselI_of_lt c h, Real.discreteBesselI_of_lt c (by omega),
    sub_self]
private lemma besselPairDiff_succ_of_pos (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    besselPairDiff c n (k + 1) - besselPairDiff c n k =
      (c / 2) * (besselPairDiff c (n - 1) k + besselPairDiff c (n + 1) k) := by
  dsimp only [besselPairDiff]; rw [Real.discreteBesselI_succ_of_pos c hn k,
    Real.discreteBesselI_succ_of_pos c (by omega : 1 ≤ n + 2) k, show n + 2 - 1 = n + 1 by omega,
    show n - 1 + 2 = n + 1 by omega, show n + 2 + 1 = n + 1 + 2 by omega]; ring
private lemma q_rpow_neg_half (q r : ℕ) : (q : ℝ) ^ (-(r : ℝ) / 2) = ((Real.sqrt q)⁻¹) ^ r := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_neg hq]
  congr 1; ring
private lemma spatialBesselFactor_eq_sum_of_lt {q : ℕ} (hq : 1 ≤ q) (c : ℝ) (r k M : ℕ)
    (hM : k < r + 2 * (M + 1)) : spatialBesselFactor q c r k = (q : ℝ) ^ (-(r : ℝ) / 2) *
      ∑ ℓ ∈ range (M + 1), (q : ℝ) ^ (-(ℓ : ℤ)) * besselPairDiff c (r + 2 * ℓ) k := by
  rw [spatialBesselFactor_eq_telescoping hq]; congr 1
  exact sum_subset (range_mono (by omega)) fun ℓ _ hℓ ↦
    mul_eq_zero_of_right _ (besselPairDiff_of_lt c (by rw [mem_range] at hℓ; omega))
/-- Forward time-step identity for `spatialBesselFactor` at the root distance $r = 0$. -/
theorem spatialBesselFactor_succ_zero {q : ℕ} (hq : 1 ≤ q) (c : ℝ) (k : ℕ) :
    spatialBesselFactor q c 0 (k + 1) - spatialBesselFactor q c 0 k =
      (c * ((q : ℝ) + 1) / (2 * Real.sqrt q)) * spatialBesselFactor q c 1 k := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  let M := k + 2; let T (m : ℕ) : ℝ := (q : ℝ) ^ (-(m : ℤ)) * besselPairDiff c (1 + 2 * m) k
  rw [spatialBesselFactor_eq_sum_of_lt hq c 0 (k + 1) M (by omega),
    spatialBesselFactor_eq_sum_of_lt hq c 0 k M (by omega),
    spatialBesselFactor_eq_sum_of_lt hq c 1 k M (by omega), q_rpow_neg_half q 0, pow_zero,
    q_rpow_neg_half q 1, pow_one, one_mul, one_mul, ← sum_sub_distrib, sum_range_succ']
  have h0 : besselPairDiff c 0 (k + 1) - besselPairDiff c 0 k = (c / 2) * T 0 := by
    dsimp only [besselPairDiff, T]; rw [Real.discreteBesselI_succ_zero c k,
      Real.discreteBesselI_succ_of_pos c (by omega : 1 ≤ 2) k]; norm_num; ring
  have hm (m : ℕ) : (q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * besselPairDiff c (2 * (m + 1)) (k + 1) -
      (q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * besselPairDiff c (2 * (m + 1)) k =
      (c / 2) * ((q : ℝ)⁻¹ * T m + T (m + 1)) := by
    rw [← mul_sub, besselPairDiff_succ_of_pos c (by omega) k,
      show 2 * (m + 1) - 1 = 1 + 2 * m by omega, show 2 * (m + 1) + 1 = 1 + 2 * (m + 1) by omega]
    dsimp only [T]; linear_combination (c / 2) * besselPairDiff c (1 + 2 * m) k * (by
      rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, zpow_sub_one₀ hq0.ne', mul_comm] :
      (q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (q : ℝ)⁻¹ * (q : ℝ) ^ (-(m : ℤ)))
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, mul_zero, zero_add]
  rw [h0, sum_congr rfl fun m _ ↦ hm m, ← mul_sum, sum_add_distrib, ← mul_sum]
  have hs1 : ∑ m ∈ range M, T m = ∑ m ∈ range (M + 1), T m := by
    symm; rw [sum_range_succ T M]; simp [T, besselPairDiff_of_lt c (by omega : k < 1 + 2 * M)]
  have hs2 := sum_range_succ' T M
  rw [hs1, ← mul_assoc (c * ((q : ℝ) + 1) / (2 * Real.sqrt q)), ← show (c / 2) * ((q : ℝ)⁻¹ + 1) =
    (c * ((q : ℝ) + 1) / (2 * Real.sqrt q)) * (Real.sqrt q)⁻¹ by
      field_simp [hq0.ne', hsq.ne']; linear_combination c * (q + 1) * Real.mul_self_sqrt hq0.le]
  dsimp only [T] at hs1 hs2 ⊢; linear_combination -(c / 2) * hs2
/-- Forward time-step identity for `spatialBesselFactor` at positive distance $r \ge 1$. -/
theorem spatialBesselFactor_succ_of_pos {q : ℕ} (hq : 1 ≤ q) (c : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) : spatialBesselFactor q c r (k + 1) - spatialBesselFactor q c r k =
      (c / (2 * Real.sqrt q)) * spatialBesselFactor q c (r - 1) k +
        (c * Real.sqrt q / 2) * spatialBesselFactor q c (r + 1) k := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq); let M := k + 1
  rw [spatialBesselFactor_eq_sum_of_lt hq c r (k + 1) M (by omega),
    spatialBesselFactor_eq_sum_of_lt hq c r k M (by omega),
    spatialBesselFactor_eq_sum_of_lt hq c (r - 1) k M (by omega),
    spatialBesselFactor_eq_sum_of_lt hq c (r + 1) k M (by omega), ← mul_sub, ← sum_sub_distrib,
    sum_congr rfl fun (ℓ : ℕ) _ ↦ show
      (q : ℝ) ^ (-(ℓ : ℤ)) * besselPairDiff c (r + 2 * ℓ) (k + 1) -
        (q : ℝ) ^ (-(ℓ : ℤ)) * besselPairDiff c (r + 2 * ℓ) k =
      (c / 2) * ((q : ℝ) ^ (-(ℓ : ℤ)) * besselPairDiff c (r - 1 + 2 * ℓ) k +
        (q : ℝ) ^ (-(ℓ : ℤ)) * besselPairDiff c (r + 1 + 2 * ℓ) k) by
      rw [← mul_sub, besselPairDiff_succ_of_pos c (by omega) k,
        show r + 2 * ℓ - 1 = r - 1 + 2 * ℓ by omega,
        show r + 2 * ℓ + 1 = r + 1 + 2 * ℓ by omega]; ring, ← mul_sum, sum_add_distrib,
    q_rpow_neg_half q r, q_rpow_neg_half q (r - 1), q_rpow_neg_half q (r + 1),
    pow_succ ((Real.sqrt q)⁻¹) r,
    show ((Real.sqrt q)⁻¹) ^ r = (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹) ^ (r - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hr]]; field_simp [hsq.ne']

/-! ### 2. Fundamental Solutions for Arbitrary Parameters with $d_{a,b} \neq 0$ -/
/-- Initial forward difference of `treeWaveKernelW` at $t = 0$. -/
@[simp] theorem fwdDiff_treeWaveKernelW_zero (q : ℕ) (a b : ℝ) (r : ℕ) :
    fwdDiff 1 (treeWaveKernelW q a b r) 0 = 0 := by simp [fwdDiff_one_apply]
/-- Initial forward difference of `treeWaveKernelV` at $t = 0$. -/
@[simp] theorem fwdDiff_treeWaveKernelV_zero (q : ℕ) (a b : ℝ) (r : ℕ) :
    fwdDiff 1 (treeWaveKernelV q a b r) 0 = if r = 0 then 1 else 0 := by simp [fwdDiff_one_apply]
/-- `treeWaveKernelW q a b` solves `IsRadialWaveSolution` whenever $b(q + 1) - a \neq 0$. -/
theorem isRadialWaveSolution_treeWaveKernelW {q : ℕ} (hq : 1 ≤ q) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) : IsRadialWaveSolution q a b (treeWaveKernelW q a b) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  let d := b * ((q : ℝ) + 1) - a; let c := 2 * b * Real.sqrt q / d
  let S := spatialBesselFactor q c; let F (r k : ℕ) : ℝ := (-1 : ℝ) ^ (k + r) * d ^ k * S r k
  have hexp (r m K : ℕ) (hm : m ≤ 2 * K + 1) :
      treeWaveKernelW q a b r m = ∑ k ∈ range (K + 1), (m.choose (2 * k) : ℝ) * F r k := by
    rw [treeWaveKernelW_def, sum_congr rfl fun k _ ↦ (by
      dsimp only [F, S, d, c]; rw [← spatialBesselFactor_def]; ring :
      _ = (m.choose (2 * k) : ℝ) * F r k)]
    exact sum_subset (range_mono (by omega)) fun k _ hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega), Nat.cast_zero, zero_mul]
  have hsec (r t : ℕ) : treeWaveKernelW q a b r (t + 2) - 2 * treeWaveKernelW q a b r (t + 1) +
      treeWaveKernelW q a b r t =
      ∑ k ∈ range (t / 2 + 1), (t.choose (2 * k) : ℝ) * F r (k + 1) := by
    let K := t / 2 + 1; rw [hexp r (t + 2) K (by omega), hexp r (t + 1) K (by omega),
      hexp r t K (by omega), mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ']
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [show 1 * F r 0 - 2 * (1 * F r 0) + 1 * F r 0 = 0 by ring, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    have hch := fwdDiff_one_sq_choose_add_two (2 * k) t; simp only [fwdDiff_one_sq_apply] at hch
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]; linear_combination F r (k + 1) * hch
  rw [isRadialWaveSolution_iff]; refine ⟨fun t ↦ ?_, fun r t hr ↦ ?_⟩
  · rw [hsec 0 t, hexp 0 t (t / 2) (by omega), hexp 1 t (t / 2) (by omega),
      mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
    have hs : S 0 (k + 1) = S 0 k + (c * ((q : ℝ) + 1) / (2 * Real.sqrt q)) * S 1 k := by
      linarith [spatialBesselFactor_succ_zero hq c k]
    dsimp only [F]; rw [add_zero, add_zero, pow_succ (-1 : ℝ) k, pow_succ d k, hs]
    linear_combination (t.choose (2 * k) : ℝ) * (-1 : ℝ) ^ k * (-1 : ℝ) * d ^ k * S 1 k *
      (by dsimp only [c, d]; field_simp [hd, hsq.ne'] :
        d * (c * ((q : ℝ) + 1) / (2 * Real.sqrt q)) = b * ((q : ℝ) + 1))
  · rw [hsec r t, hexp r t (t / 2) (by omega), hexp (r + 1) t (t / 2) (by omega),
      hexp (r - 1) t (t / 2) (by omega), mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
    have hs : S r (k + 1) = S r k + (c / (2 * Real.sqrt q)) * S (r - 1) k +
        (c * Real.sqrt q / 2) * S (r + 1) k := by
      linarith [spatialBesselFactor_succ_of_pos hq c hr k]
    have hcd1 : d * (c / (2 * Real.sqrt q)) = b := by dsimp only [c, d]; field_simp [hd, hsq.ne']
    have hcd2 : d * (c * Real.sqrt q / 2) = b * (q : ℝ) := by
      dsimp only [c, d]; field_simp [hd]; linear_combination b * Real.sq_sqrt hq0.le
    dsimp only [F]; rw [hs, pow_succ d k, show k + 1 + r = (k + r) + 1 by omega,
      show k + (r + 1) = (k + r) + 1 by omega, pow_succ (-1 : ℝ) (k + r),
      show (-1 : ℝ) ^ (k + r) = (-1 : ℝ) ^ (k + (r - 1)) * (-1 : ℝ) by
        rw [← pow_succ, show k + (r - 1) + 1 = k + r by omega]]
    linear_combination (t.choose (2 * k) : ℝ) * d ^ k * (-1 : ℝ) ^ (k + (r - 1)) *
      (S (r - 1) k * hcd1 + S (r + 1) k * hcd2)
/-- `treeWaveKernelV q a b` solves `IsRadialWaveSolution` whenever $b(q + 1) - a \neq 0$. -/
theorem isRadialWaveSolution_treeWaveKernelV {q : ℕ} (hq : 1 ≤ q) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) : IsRadialWaveSolution q a b (treeWaveKernelV q a b) := by
  rw [show treeWaveKernelV q a b = fun r t ↦ ∑ s ∈ range t, treeWaveKernelW q a b r s from
    funext fun r ↦ funext (treeWaveKernelV_eq_sum_range q a b r)]
  exact isRadialWaveSolution_sum_range (isRadialWaveSolution_treeWaveKernelW hq hd)
    (fwdDiff_treeWaveKernelW_zero q a b)
section TreeWaveLifts
variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
private def IsWaveIVP (a b : ℝ) (w v : V → ℝ) (u : V → ℕ → ℝ) : Prop :=
  IsDiscreteWaveSolution G a b u ∧ (∀ x, u x 0 = w x) ∧ (∀ x, fwdDiff 1 (u x) 0 = v x) ∧
    ∀ u', IsDiscreteWaveSolution G a b u' →
      (∀ x, u' x 0 = w x) → (∀ x, fwdDiff 1 (u' x) 0 = v x) → u' = u
private lemma radial_lift_aux (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) {U : ℕ → ℕ → ℝ}
    (hU : IsRadialWaveSolution q a b U) (w v : lp (fun _ : V ↦ ℝ) 2)
    (hw : ∀ x, U (G.dist x₀ x) 0 = w x) (hv : ∀ x, fwdDiff 1 (U (G.dist x₀ x)) 0 = v x) :
    IsWaveIVP G a b w v (fun x t ↦ U (G.dist x₀ x) t) ∧ ∀ x t,
      ((waveOpW G hreg a b t w + waveOpV G hreg a b t v) : V → ℝ) x = U (G.dist x₀ x) t := by
  have h1 := isDiscreteWaveSolution_waveOp_add G hreg a b w v
  have hsol :=
    (isDiscreteWaveSolution_comp_dist_iff_isRadialWaveSolution G hG hq hreg x₀ a b U).mpr hU
  have huniq (u') (hu' : IsDiscreteWaveSolution G a b u') (h0 : ∀ x, u' x 0 = w x)
      (h0' : ∀ x, fwdDiff 1 (u' x) 0 = v x) :=
    eq_of_isDiscreteWaveSolution hu' hsol (fun x ↦ (h0 x).trans (hw x).symm)
      fun x ↦ (h0' x).trans (hv x).symm
  exact ⟨⟨hsol, hw, hv, huniq⟩, fun x t ↦ congrFun (congrFun (huniq _ h1.1 h1.2.1 h1.2.2.1) x) t⟩
private lemma even_radial_lift [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) {U : ℕ → ℕ → ℝ}
    (hU : IsRadialWaveSolution q a b U) (h0 : ∀ r, U r 0 = if r = 0 then 1 else 0)
    (h0' : ∀ r, fwdDiff 1 (U r) 0 = 0) :
    IsWaveIVP G a b (fun x ↦ if x = x₀ then 1 else 0) 0 (fun x t ↦ U (G.dist x₀ x) t) ∧
      ∀ x t, (waveOpW G hreg a b t (lp.single 2 x₀ 1) : V → ℝ) x = U (G.dist x₀ x) t := by
  have h := radial_lift_aux G hG hq hreg x₀ a b hU (lp.single 2 x₀ 1) 0 (fun x ↦ by
    simp [h0, ← G.vertexLength_def, hG.vertexLength_eq_zero_iff, Pi.single_apply, eq_comm])
    fun _ ↦ h0' _
  simp only [map_zero, add_zero, lp.coeFn_zero] at h
  simpa [IsWaveIVP, Pi.single_apply, eq_comm] using h
private lemma odd_radial_lift [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) {U : ℕ → ℕ → ℝ}
    (hU : IsRadialWaveSolution q a b U) (h0 : ∀ r, U r 0 = 0)
    (h0' : ∀ r, fwdDiff 1 (U r) 0 = if r = 0 then 1 else 0) :
    IsWaveIVP G a b 0 (fun x ↦ if x = x₀ then 1 else 0) (fun x t ↦ U (G.dist x₀ x) t) ∧
      ∀ x t, (waveOpV G hreg a b t (lp.single 2 x₀ 1) : V → ℝ) x = U (G.dist x₀ x) t := by
  have h := radial_lift_aux G hG hq hreg x₀ a b hU 0 (lp.single 2 x₀ 1) (fun _ ↦ h0 _) fun x ↦ by
    simp [h0', ← G.vertexLength_def, hG.vertexLength_eq_zero_iff, Pi.single_apply, eq_comm]
  simp only [map_zero, zero_add, lp.coeFn_zero] at h
  simpa [IsWaveIVP, Pi.single_apply, eq_comm] using h
/-- Unique solution property of `treeWaveKernelW` on $(q + 1)$-regular trees. -/
theorem isDiscreteWaveSolution_treeWaveKernelW_of_paramD_ne_zero (hG : G.IsTree) {q : ℕ}
    (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) :
    let u : V → ℕ → ℝ := fun x t ↦ treeWaveKernelW q a b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b u ∧
      (∀ x, u x 0 = by classical exact if x = x₀ then 1 else 0) ∧
      (∀ x, fwdDiff 1 (u x) 0 = 0) ∧ ∀ u', IsDiscreteWaveSolution G a b u' →
        (∀ x, u' x 0 = by classical exact if x = x₀ then 1 else 0) →
        (∀ x, fwdDiff 1 (u' x) 0 = 0) → u' = u := by
  classical
  exact (even_radial_lift G hG hq hreg x₀ a b (isRadialWaveSolution_treeWaveKernelW hq hd)
    (treeWaveKernelW_zero_right q a b) (fwdDiff_treeWaveKernelW_zero q a b)).1
/-- Unique solution property of `treeWaveKernelV` on $(q + 1)$-regular trees. -/
theorem isDiscreteWaveSolution_treeWaveKernelV_of_paramD_ne_zero (hG : G.IsTree) {q : ℕ}
    (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) :
    let v : V → ℕ → ℝ := fun x t ↦ treeWaveKernelV q a b (G.dist x₀ x) t
    IsDiscreteWaveSolution G a b v ∧ (∀ x, v x 0 = 0) ∧
      (∀ x, fwdDiff 1 (v x) 0 = by classical exact if x = x₀ then 1 else 0) ∧
      ∀ v', IsDiscreteWaveSolution G a b v' → (∀ x, v' x 0 = 0) →
        (∀ x, fwdDiff 1 (v' x) 0 = by classical exact if x = x₀ then 1 else 0) → v' = v := by
  classical
  exact (odd_radial_lift G hG hq hreg x₀ a b (isRadialWaveSolution_treeWaveKernelV hq hd)
    (treeWaveKernelV_zero_right q a b) (fwdDiff_treeWaveKernelV_zero q a b)).1
/-- Pointwise identification of `waveOpW` on `lp.single 2 x₀ 1` with `treeWaveKernelW`. -/
theorem waveOpW_single_eq_treeWaveKernelW_of_paramD_ne_zero [DecidableEq V] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) (x : V) (t : ℕ) :
    (waveOpW G hreg a b t (lp.single 2 x₀ 1) : V → ℝ) x =
      treeWaveKernelW q a b (G.dist x₀ x) t :=
  (even_radial_lift G hG hq hreg x₀ a b (isRadialWaveSolution_treeWaveKernelW hq hd)
    (treeWaveKernelW_zero_right q a b) (fwdDiff_treeWaveKernelW_zero q a b)).2 x t
/-- Pointwise identification of `waveOpV` on `lp.single 2 x₀ 1` with `treeWaveKernelV`. -/
theorem waveOpV_single_eq_treeWaveKernelV_of_paramD_ne_zero [DecidableEq V] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) (x : V) (t : ℕ) :
    (waveOpV G hreg a b t (lp.single 2 x₀ 1) : V → ℝ) x =
      treeWaveKernelV q a b (G.dist x₀ x) t :=
  (odd_radial_lift G hG hq hreg x₀ a b (isRadialWaveSolution_treeWaveKernelV hq hd)
    (treeWaveKernelV_zero_right q a b) (fwdDiff_treeWaveKernelV_zero q a b)).2 x t
end TreeWaveLifts

/-! ### 3. Adjacency Wave Kernels for $a = b(q + 1)$ ($d_{a,b} = 0$) -/
/-- At $a = b(q + 1)$ on a $(q + 1)$-regular graph, `genCombLaplacianCLM` is `-b • G.adjOpCLM`. -/
theorem genCombLaplacianCLM_adj_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (b : ℝ) :
    G.genCombLaplacianCLM hreg (b * ((q : ℝ) + 1)) b = -b • G.adjOpCLM hreg := by
  ext f x; rw [G.genCombLaplacianCLM_apply, G.genCombLaplacian_of_isRegularOfDegree hreg, neg_smul,
    neg_apply, smul_apply, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    G.adjOpCLM_apply]; push_cast; ring
/-- Ballot binomial difference $\binom{r + 2m}{j} - \binom{r + 2m}{j - 1}$ guarded at $j = 0$. -/
noncomputable def ballotDiffCoeff (r m j : ℕ) : ℝ :=
  ((r + 2 * m).choose j : ℝ) - if j = 0 then 0 else ((r + 2 * m).choose (j - 1) : ℝ)
/-- Definitional formula for `ballotDiffCoeff`. -/
theorem ballotDiffCoeff_def (r m j : ℕ) : ballotDiffCoeff r m j =
    ((r + 2 * m).choose j : ℝ) - if j = 0 then 0 else ((r + 2 * m).choose (j - 1) : ℝ) := by rfl
/-- Evaluation of `ballotDiffCoeff` at $j = 0$. -/
@[simp] theorem ballotDiffCoeff_zero (r m : ℕ) : ballotDiffCoeff r m 0 = 1 := by
  simp [ballotDiffCoeff_def]
/-- Evaluation of `ballotDiffCoeff` at $j + 1$. -/
@[simp] theorem ballotDiffCoeff_succ (r m j : ℕ) : ballotDiffCoeff r m (j + 1) =
    ((r + 2 * m).choose (j + 1) : ℝ) - ((r + 2 * m).choose j : ℝ) := by simp [ballotDiffCoeff_def]
/-- Even discrete wave kernel $W_{q+1}^{b(q+1), b}(r; t)$ for $a = b(q + 1)$. -/
noncomputable def adjWaveKernelW (q : ℕ) (b : ℝ) (r t : ℕ) : ℝ :=
  if 2 * r ≤ t then b ^ r * ∑ m ∈ Finset.range ((t - 2 * r) / 4 + 1),
    (t.choose (2 * r + 4 * m) : ℝ) * b ^ (2 * m) *
      ∑ j ∈ Finset.range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j else 0
/-- Definitional formula for `adjWaveKernelW`. -/
theorem adjWaveKernelW_def (q : ℕ) (b : ℝ) (r t : ℕ) : adjWaveKernelW q b r t =
    if 2 * r ≤ t then b ^ r * ∑ m ∈ Finset.range ((t - 2 * r) / 4 + 1),
      (t.choose (2 * r + 4 * m) : ℝ) * b ^ (2 * m) *
        ∑ j ∈ Finset.range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j else 0 := by rfl
/-- Unguarded finite-sum formula for `adjWaveKernelW`. -/
theorem adjWaveKernelW_eq_sum_unguarded (q : ℕ) (b : ℝ) (r t : ℕ) :
    adjWaveKernelW q b r t = b ^ r * ∑ m ∈ Finset.range ((t - 2 * r) / 4 + 1),
      (t.choose (2 * r + 4 * m) : ℝ) * b ^ (2 * m) *
        ∑ j ∈ Finset.range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j := by
  rw [adjWaveKernelW_def]; split_ifs with h; · rfl
  symm; rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div, zero_add, range_one, sum_singleton,
    mul_zero, add_zero, Nat.choose_eq_zero_of_lt (by omega)]; simp
/-- Odd discrete wave kernel $V_{q+1}^{b(q+1), b}(r; t)$ for $a = b(q + 1)$. -/
noncomputable def adjWaveKernelV (q : ℕ) (b : ℝ) (r t : ℕ) : ℝ :=
  if 2 * r + 1 ≤ t then b ^ r * ∑ m ∈ Finset.range ((t - 2 * r - 1) / 4 + 1),
    (t.choose (2 * r + 4 * m + 1) : ℝ) * b ^ (2 * m) *
      ∑ j ∈ Finset.range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j else 0
/-- Definitional formula for `adjWaveKernelV`. -/
theorem adjWaveKernelV_def (q : ℕ) (b : ℝ) (r t : ℕ) : adjWaveKernelV q b r t =
    if 2 * r + 1 ≤ t then b ^ r * ∑ m ∈ Finset.range ((t - 2 * r - 1) / 4 + 1),
      (t.choose (2 * r + 4 * m + 1) : ℝ) * b ^ (2 * m) *
        ∑ j ∈ Finset.range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j else 0 := by rfl
/-- Unguarded finite-sum formula for `adjWaveKernelV`. -/
theorem adjWaveKernelV_eq_sum_unguarded (q : ℕ) (b : ℝ) (r t : ℕ) :
    adjWaveKernelV q b r t = b ^ r * ∑ m ∈ Finset.range ((t - 2 * r - 1) / 4 + 1),
      (t.choose (2 * r + 4 * m + 1) : ℝ) * b ^ (2 * m) *
        ∑ j ∈ Finset.range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j := by
  rw [adjWaveKernelV_def]; split_ifs with h; · rfl
  symm; rw [show t - 2 * r - 1 = 0 by omega, Nat.zero_div, zero_add, range_one, sum_singleton,
    mul_zero, add_zero, Nat.choose_eq_zero_of_lt (by omega)]; simp
private noncomputable def adjBallotPoly (q r m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j
@[simp] private lemma adjBallotPoly_zero_right (q r : ℕ) : adjBallotPoly q r 0 = 1 := by
  simp [adjBallotPoly]
private lemma adjWaveKernelW_eq_sum_of_lt (q : ℕ) (b : ℝ) (r t M : ℕ) (hM : (t - 2 * r) / 4 < M) :
    adjWaveKernelW q b r t = ∑ m ∈ range M,
      (t.choose (2 * r + 4 * m) : ℝ) * (b ^ (r + 2 * m) * adjBallotPoly q r m) := by
  rw [adjWaveKernelW_eq_sum_unguarded, mul_sum, sum_congr rfl fun m _ ↦ show
    b ^ r * ((t.choose (2 * r + 4 * m) : ℝ) * b ^ (2 * m) * _) =
      (t.choose (2 * r + 4 * m) : ℝ) * (b ^ (r + 2 * m) * adjBallotPoly q r m) by
        rw [adjBallotPoly, pow_add]; ring]
  exact sum_subset (range_mono (by omega)) fun m _ hm ↦ by
    rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hm; omega), Nat.cast_zero, zero_mul]
/-- Time-summation identity relating `adjWaveKernelV` and `adjWaveKernelW`. -/
theorem adjWaveKernelV_eq_sum_range (q : ℕ) (b : ℝ) (r t : ℕ) :
    adjWaveKernelV q b r t = ∑ s ∈ Finset.range t, adjWaveKernelW q b r s := by
  rw [adjWaveKernelV_eq_sum_unguarded, mul_sum, sum_congr rfl fun m _ ↦ show
      b ^ r * ((t.choose (2 * r + 4 * m + 1) : ℝ) * b ^ (2 * m) * _) =
        (t.choose (2 * r + 4 * m + 1) : ℝ) * (b ^ (r + 2 * m) * adjBallotPoly q r m) by
          rw [adjBallotPoly, pow_add]; ring,
    sum_subset (range_mono (by omega : (t - 2 * r - 1) / 4 + 1 ≤ t + 1)) fun m _ hm ↦ by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hm; omega), Nat.cast_zero, zero_mul],
    sum_congr rfl fun s hs ↦ adjWaveKernelW_eq_sum_of_lt q b r s (t + 1)
      (by have := mem_range.mp hs; omega), sum_comm]
  exact sum_congr rfl fun m _ ↦ by rw [← sum_mul, sum_range_choose_eq_real]
/-- Initial value of `adjWaveKernelW` at $t = 0$. -/
@[simp] theorem adjWaveKernelW_zero_right (q : ℕ) (b : ℝ) (r : ℕ) :
    adjWaveKernelW q b r 0 = if r = 0 then 1 else 0 := by rcases r <;> simp [adjWaveKernelW_def]
/-- Evaluation of `adjWaveKernelW` at $t = 1$. -/
@[simp] theorem adjWaveKernelW_one_right (q : ℕ) (b : ℝ) (r : ℕ) :
    adjWaveKernelW q b r 1 = if r = 0 then 1 else 0 := by
  rcases r with _ | r; · simp [adjWaveKernelW_def]
  rw [adjWaveKernelW_def, ite_eq_right_iff.mpr fun _ ↦ by omega,
    ite_eq_right_iff.mpr fun _ ↦ by omega]
/-- Initial forward difference of `adjWaveKernelW` at $t = 0$. -/
@[simp] theorem fwdDiff_adjWaveKernelW_zero (q : ℕ) (b : ℝ) (r : ℕ) :
    fwdDiff 1 (adjWaveKernelW q b r) 0 = 0 := by simp [fwdDiff_one_apply]
/-- Initial value of `adjWaveKernelV` at $t = 0$. -/
@[simp] theorem adjWaveKernelV_zero_right (q : ℕ) (b : ℝ) (r : ℕ) :
    adjWaveKernelV q b r 0 = 0 := by simp [adjWaveKernelV_def]
/-- Evaluation of `adjWaveKernelV` at $t = 1$. -/
@[simp] theorem adjWaveKernelV_one_right (q : ℕ) (b : ℝ) (r : ℕ) :
    adjWaveKernelV q b r 1 = if r = 0 then 1 else 0 := by
  rcases r with _ | r; · simp [adjWaveKernelV_def]
  rw [adjWaveKernelV_def, ite_eq_right_iff.mpr fun _ ↦ by omega,
    ite_eq_right_iff.mpr fun _ ↦ by omega]
/-- Initial forward difference of `adjWaveKernelV` at $t = 0$. -/
@[simp] theorem fwdDiff_adjWaveKernelV_zero (q : ℕ) (b : ℝ) (r : ℕ) :
    fwdDiff 1 (adjWaveKernelV q b r) 0 = if r = 0 then 1 else 0 := by simp [fwdDiff_one_apply]
private noncomputable def chooseDiff (M j : ℕ) : ℝ :=
  (M.choose j : ℝ) - if j = 0 then 0 else (M.choose (j - 1) : ℝ)
private lemma sum_q_pow_ballotDiff (q N m : ℕ) :
    ∑ j ∈ range (m + 2), (q : ℝ) ^ j * chooseDiff (N + 1) j =
      (q : ℝ) * (∑ j ∈ range (m + 1), (q : ℝ) ^ j * chooseDiff N j) +
        ∑ j ∈ range (m + 2), (q : ℝ) ^ j * chooseDiff N j := by
  rw [sum_range_succ' (fun j ↦ (q : ℝ) ^ j * chooseDiff (N + 1) j) (m + 1),
    sum_range_succ' (fun j ↦ (q : ℝ) ^ j * chooseDiff N j) (m + 1), mul_sum, ← add_assoc,
    ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ ↦ ?_) (by simp [chooseDiff])
  have hD : chooseDiff (N + 1) (j + 1) = chooseDiff N j + chooseDiff N (j + 1) := by
    rcases j with _ | k <;> simp only [chooseDiff, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, Nat.choose_succ_succ,
      Nat.cast_add] <;> ring
  rw [hD, pow_succ]; ring
private lemma adjBallotPoly_zero_succ (q m : ℕ) :
    adjBallotPoly q 0 (m + 1) = ((q : ℝ) + 1) * adjBallotPoly q 1 m := by
  have h := sum_q_pow_ballotDiff q (1 + 2 * m) m
  simp only [chooseDiff, show 1 + 2 * m + 1 = 0 + 2 * (m + 1) by omega, ← ballotDiffCoeff_def] at h
  dsimp only [adjBallotPoly]; rw [h, sum_range_succ _ (m + 1), ballotDiffCoeff_succ,
    show (1 + 2 * m).choose (m + 1) = (1 + 2 * m).choose m by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ 1 + 2 * m)]; congr 1; omega, sub_self, mul_zero,
    add_zero]; ring
private lemma adjBallotPoly_succ_of_pos (q : ℕ) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    adjBallotPoly q r (m + 1) =
      (q : ℝ) * adjBallotPoly q (r + 1) m + adjBallotPoly q (r - 1) (m + 1) := by
  simpa only [adjBallotPoly, ballotDiffCoeff_def, chooseDiff,
    show r + 2 * (m + 1) = r + 2 * m + 1 + 1 by omega, show r + 1 + 2 * m = r + 2 * m + 1 by omega,
    show r - 1 + 2 * (m + 1) = r + 2 * m + 1 by omega] using sum_q_pow_ballotDiff q _ m
/-- `adjWaveKernelW q b` solves `IsRadialWaveSolution` at $a = b(q + 1)$ for all $q, b$. -/
theorem isRadialWaveSolution_adjWaveKernelW (q : ℕ) (b : ℝ) :
    IsRadialWaveSolution q (b * ((q : ℝ) + 1)) b (adjWaveKernelW q b) := by
  have hch_id (k t : ℕ) : ((t + 2).choose (k + 2) : ℝ) - 2 * ((t + 1).choose (k + 2) : ℝ) +
      (t.choose (k + 2) : ℝ) = (t.choose k : ℝ) := by
    simpa only [fwdDiff_one_sq_apply] using fwdDiff_one_sq_choose_add_two k t
  have hsec (r t : ℕ) : adjWaveKernelW q b r (t + 2) - 2 * adjWaveKernelW q b r (t + 1) +
      adjWaveKernelW q b r t = (if r = 0 then 0 else (t.choose (2 * (r - 1)) : ℝ) * b ^ r) +
        ∑ m ∈ range (t + 2), (t.choose (2 * r + 4 * m + 2) : ℝ) *
          (b ^ (r + 2 * (m + 1)) * adjBallotPoly q r (m + 1)) := by
    let M := t + 2; rw [adjWaveKernelW_eq_sum_of_lt q b r (t + 2) (M + 1) (by omega),
      adjWaveKernelW_eq_sum_of_lt q b r (t + 1) (M + 1) (by omega),
      adjWaveKernelW_eq_sum_of_lt q b r t (M + 1) (by omega),
      mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun m _ ↦ ?_)
    · rcases r with _ | r; · simp [Nat.choose_zero_right]; ring
      simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, add_zero, adjBallotPoly_zero_right,
        mul_one, Nat.add_sub_cancel, show 2 * (r + 1) = 2 * r + 2 by omega]
      linear_combination b ^ (r + 1) * hch_id (2 * r) t
    · rw [show 2 * r + 4 * (m + 1) = (2 * r + 4 * m + 2) + 2 by omega]
      linear_combination (b ^ (r + 2 * (m + 1)) * adjBallotPoly q r (m + 1)) *
        hch_id (2 * r + 4 * m + 2) t
  rw [isRadialWaveSolution_iff]; refine ⟨fun t ↦ ?_, fun r t hr ↦ ?_⟩
  · rw [hsec 0 t]; simp only [↓reduceIte, zero_add]
    rw [adjWaveKernelW_eq_sum_of_lt q b 1 t (t + 2) (by omega), sub_self, neg_zero, zero_mul,
      zero_add, mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    rw [adjBallotPoly_zero_succ q m, show 2 * (m + 1) = 1 + (1 + 2 * m) by omega,
      pow_add b 1 (1 + 2 * m), pow_one, show 2 * 0 + 4 * m + 2 = 2 * 1 + 4 * m by omega]; ring
  · rw [hsec r t, ite_eq_right_iff.mpr fun _ ↦ by omega,
      adjWaveKernelW_eq_sum_of_lt q b (r + 1) t (t + 2) (by omega),
      adjWaveKernelW_eq_sum_of_lt q b (r - 1) t (t + 2 + 1) (by omega), sub_self, neg_zero,
      zero_mul, zero_add, sum_range_succ' (fun m ↦ (t.choose (2 * (r - 1) + 4 * m) : ℝ) *
        (b ^ (r - 1 + 2 * m) * adjBallotPoly q (r - 1) m)), mul_add b, mul_sum, mul_sum,
      add_comm ((t.choose (2 * (r - 1)) : ℝ) * b ^ r), ← add_assoc, ← sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun m _ ↦ ?_) ?_
    · rw [show 2 * (r + 1) + 4 * m = 2 * r + 4 * m + 2 by omega,
        show 2 * (r - 1) + 4 * (m + 1) = 2 * r + 4 * m + 2 by omega,
        show r - 1 + 2 * (m + 1) = r + 1 + 2 * m by omega, adjBallotPoly_succ_of_pos q hr m,
        show r + 2 * (m + 1) = 1 + (r + 1 + 2 * m) by omega, pow_add b 1, pow_one]; ring
    · simp only [show b ^ r = b * b ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr],
        mul_zero, add_zero, adjBallotPoly_zero_right, mul_one]; ring
/-- `adjWaveKernelV q b` solves `IsRadialWaveSolution` at $a = b(q + 1)$ for all $q, b$. -/
theorem isRadialWaveSolution_adjWaveKernelV (q : ℕ) (b : ℝ) :
    IsRadialWaveSolution q (b * ((q : ℝ) + 1)) b (adjWaveKernelV q b) := by
  rw [show adjWaveKernelV q b = fun r t ↦ ∑ s ∈ range t, adjWaveKernelW q b r s from
    funext fun r ↦ funext (adjWaveKernelV_eq_sum_range q b r)]
  exact isRadialWaveSolution_sum_range (isRadialWaveSolution_adjWaveKernelW q b)
    (fwdDiff_adjWaveKernelW_zero q b)
section AdjTreeWaveLifts
variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
/-- Unique solution property of `adjWaveKernelW` on $(q + 1)$-regular trees ($a = b(q + 1)$). -/
theorem isDiscreteWaveSolution_adjWaveKernelW (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (b : ℝ) :
    let u : V → ℕ → ℝ := fun x t ↦ adjWaveKernelW q b (G.dist x₀ x) t
    IsDiscreteWaveSolution G (b * ((q : ℝ) + 1)) b u ∧
      (∀ x, u x 0 = by classical exact if x = x₀ then 1 else 0) ∧
      (∀ x, fwdDiff 1 (u x) 0 = 0) ∧ ∀ u', IsDiscreteWaveSolution G (b * ((q : ℝ) + 1)) b u' →
        (∀ x, u' x 0 = by classical exact if x = x₀ then 1 else 0) →
        (∀ x, fwdDiff 1 (u' x) 0 = 0) → u' = u := by
  classical
  exact (even_radial_lift G hG hq hreg x₀ (b * ((q : ℝ) + 1)) b
    (isRadialWaveSolution_adjWaveKernelW q b) (adjWaveKernelW_zero_right q b)
    (fwdDiff_adjWaveKernelW_zero q b)).1
/-- Unique solution property of `adjWaveKernelV` on $(q + 1)$-regular trees ($a = b(q + 1)$). -/
theorem isDiscreteWaveSolution_adjWaveKernelV (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (b : ℝ) :
    let v : V → ℕ → ℝ := fun x t ↦ adjWaveKernelV q b (G.dist x₀ x) t
    IsDiscreteWaveSolution G (b * ((q : ℝ) + 1)) b v ∧ (∀ x, v x 0 = 0) ∧
      (∀ x, fwdDiff 1 (v x) 0 = by classical exact if x = x₀ then 1 else 0) ∧
      ∀ v', IsDiscreteWaveSolution G (b * ((q : ℝ) + 1)) b v' → (∀ x, v' x 0 = 0) →
        (∀ x, fwdDiff 1 (v' x) 0 = by classical exact if x = x₀ then 1 else 0) → v' = v := by
  classical
  exact (odd_radial_lift G hG hq hreg x₀ (b * ((q : ℝ) + 1)) b
    (isRadialWaveSolution_adjWaveKernelV q b) (adjWaveKernelV_zero_right q b)
    (fwdDiff_adjWaveKernelV_zero q b)).1
/-- Pointwise identification of `waveOpW` on `lp.single 2 x₀ 1` with `adjWaveKernelW`. -/
theorem waveOpW_single_eq_adjWaveKernelW [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (b : ℝ) (x : V) (t : ℕ) :
    (waveOpW G hreg (b * ((q : ℝ) + 1)) b t (lp.single 2 x₀ 1) : V → ℝ) x =
      adjWaveKernelW q b (G.dist x₀ x) t :=
  (even_radial_lift G hG hq hreg x₀ (b * ((q : ℝ) + 1)) b (isRadialWaveSolution_adjWaveKernelW q b)
    (adjWaveKernelW_zero_right q b) (fwdDiff_adjWaveKernelW_zero q b)).2 x t
/-- Pointwise identification of `waveOpV` on `lp.single 2 x₀ 1` with `adjWaveKernelV`. -/
theorem waveOpV_single_eq_adjWaveKernelV [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (b : ℝ) (x : V) (t : ℕ) :
    (waveOpV G hreg (b * ((q : ℝ) + 1)) b t (lp.single 2 x₀ 1) : V → ℝ) x =
      adjWaveKernelV q b (G.dist x₀ x) t :=
  (odd_radial_lift G hG hq hreg x₀ (b * ((q : ℝ) + 1)) b (isRadialWaveSolution_adjWaveKernelV q b)
    (adjWaveKernelV_zero_right q b) (fwdDiff_adjWaveKernelV_zero q b)).2 x t
end AdjTreeWaveLifts
private lemma q_rpow_ballot_reindex {q : ℕ} (hq : 1 ≤ q) (b : ℝ) (r m : ℕ) :
    (q : ℝ) ^ (-(r : ℝ) / 2) * ((b * Real.sqrt q) ^ (r + 2 * m) *
        ∑ ℓ ∈ range (m + 1), (q : ℝ) ^ (-(ℓ : ℤ)) * ballotDiffCoeff r m (m - ℓ)) =
      b ^ r * (b ^ (2 * m) * ∑ j ∈ range (m + 1), (q : ℝ) ^ j * ballotDiffCoeff r m j) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [mul_pow, pow_add b r (2 * m), pow_add (Real.sqrt q) r (2 * m),
    show (Real.sqrt q) ^ (2 * m) = (q : ℝ) ^ m by rw [pow_mul, Real.sq_sqrt hq0.le],
    show (q : ℝ) ^ (-(r : ℝ) / 2) * (b ^ r * b ^ (2 * m) * ((Real.sqrt q) ^ r * (q : ℝ) ^ m) *
      ∑ ℓ ∈ range (m + 1), (q : ℝ) ^ (-(ℓ : ℤ)) * ballotDiffCoeff r m (m - ℓ)) =
      ((q : ℝ) ^ (-(r : ℝ) / 2) * (Real.sqrt q) ^ r) * b ^ r * (b ^ (2 * m) *
        ((q : ℝ) ^ m * ∑ ℓ ∈ range (m + 1), (q : ℝ) ^ (-(ℓ : ℤ)) *
          ballotDiffCoeff r m (m - ℓ))) by ring,
    show (q : ℝ) ^ (-(r : ℝ) / 2) * (Real.sqrt q) ^ r = 1 by
      rw [q_rpow_neg_half, ← mul_pow, inv_mul_cancel₀ (Real.sqrt_pos.mpr hq0).ne', one_pow],
    one_mul]; congr 2
  rw [← sum_range_reflect (fun ℓ ↦ (q : ℝ) ^ (-(ℓ : ℤ)) * ballotDiffCoeff r m (m - ℓ)) (m + 1),
    mul_sum]; refine sum_congr rfl fun j hj ↦ ?_; have := mem_range_succ_iff.mp hj
  rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega, ← mul_assoc,
    ← zpow_natCast (q : ℝ) m, ← zpow_add₀ hq0.ne',
    show (m : ℤ) + -((m - j : ℕ) : ℤ) = (j : ℤ) by omega, zpow_natCast]
private noncomputable def fourierBallotTerm (q r k : ℕ) : ℝ :=
  if r ≤ k ∧ Even (k - r) then ∑ ℓ ∈ range ((k - r) / 2 + 1),
    (q : ℝ) ^ (-(ℓ : ℤ)) * ballotDiffCoeff r ((k - r) / 2) ((k - r) / 2 - ℓ) else 0
private lemma fourier_sum_reindex_aux {q : ℕ} (hq : 1 ≤ q) (b : ℝ) (r t p K : ℕ)
    (hK : ∀ k, k < K ↔ 2 * k + p ≤ t) :
    (q : ℝ) ^ (-(r : ℝ) / 2) * ∑ k ∈ range K,
        (t.choose (2 * k + p) : ℝ) * (b * Real.sqrt q) ^ k * fourierBallotTerm q r k =
      if 2 * r + p ≤ t then b ^ r * ∑ m ∈ range ((t - (2 * r + p)) / 4 + 1),
        (t.choose (2 * r + 4 * m + p) : ℝ) * b ^ (2 * m) * adjBallotPoly q r m else 0 := by
  dsimp only [fourierBallotTerm, adjBallotPoly]; split_ifs with hrt
  · rw [mul_sum, mul_sum]; simp_rw [mul_ite, mul_zero, ← sum_filter]; symm
    refine sum_nbij (r + 2 * ·) (fun m hm ↦ mem_filter.mpr ⟨mem_range.mpr ((hK _).mpr
        (by rw [mem_range] at hm; omega)), ⟨by omega, m, by omega⟩⟩)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun k hk ↦ ?_) (fun m _ ↦ ?_)
    · obtain ⟨hkr, hr_le, m, hm⟩ := mem_filter.mp hk; have := (hK k).mp (mem_range.mp hkr)
      exact ⟨m, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
    · rw [show (r + 2 * m - r) / 2 = m by omega,
        show 2 * (r + 2 * m) + p = 2 * r + 4 * m + p by omega]
      linear_combination -(t.choose (2 * r + 4 * m + p) : ℝ) * q_rpow_ballot_reindex hq b r m
  · convert mul_zero ((q : ℝ) ^ (-(r : ℝ) / 2)); refine sum_eq_zero fun k hk ↦ ?_
    have := (hK k).mp (mem_range.mp hk)
    rw [ite_eq_right_iff.mpr fun h ↦ (hrt (by omega)).elim, mul_zero]
/-- Reindexing identity ($k = r + 2m$, $j = m - \ell$) for `adjWaveKernelW` ($q \ge 1$). -/
theorem adjWaveKernelW_eq_fourier_sum {q : ℕ} (hq : 1 ≤ q) (b : ℝ) (r t : ℕ) :
    (q : ℝ) ^ (-(r : ℝ) / 2) * ∑ k ∈ Finset.range (t / 2 + 1), (t.choose (2 * k) : ℝ) *
      (b * Real.sqrt q) ^ k * (if r ≤ k ∧ Even (k - r) then ∑ ℓ ∈ Finset.range ((k - r) / 2 + 1),
        (q : ℝ) ^ (-(ℓ : ℤ)) * ballotDiffCoeff r ((k - r) / 2) ((k - r) / 2 - ℓ) else 0) =
      adjWaveKernelW q b r t := by
  simpa only [adjWaveKernelW_def, fourierBallotTerm, adjBallotPoly, add_zero, tsub_zero] using
    fourier_sum_reindex_aux hq b r t 0 (t / 2 + 1) fun k ↦ by omega
/-- Reindexing identity ($k = r + 2m$, $j = m - \ell$) for `adjWaveKernelV` ($q \ge 1$). -/
theorem adjWaveKernelV_eq_fourier_sum {q : ℕ} (hq : 1 ≤ q) (b : ℝ) (r t : ℕ) :
    (q : ℝ) ^ (-(r : ℝ) / 2) * ∑ k ∈ Finset.range ((t + 1) / 2), (t.choose (2 * k + 1) : ℝ) *
      (b * Real.sqrt q) ^ k * (if r ≤ k ∧ Even (k - r) then ∑ ℓ ∈ Finset.range ((k - r) / 2 + 1),
        (q : ℝ) ^ (-(ℓ : ℤ)) * ballotDiffCoeff r ((k - r) / 2) ((k - r) / 2 - ℓ) else 0) =
      adjWaveKernelV q b r t := by
  simpa only [adjWaveKernelV_def, fourierBallotTerm, adjBallotPoly, Nat.sub_sub] using
    fourier_sum_reindex_aux hq b r t 1 ((t + 1) / 2) fun k ↦ by omega

/-! ### 4. Non-Semipositive Exponential Growth Without Sign Oscillations -/
/-- Coercive lower bound on $(-\Delta_G^{a,b})^k$ when $b > 0$ and $b(q + 1 + 2\sqrt{q}) < a$. -/
theorem inner_neg_genCombLaplacianCLM_pow_ge {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {a b : ℝ}
    (hb : 0 < b) (hab : b * ((q : ℝ) + 1 + 2 * Real.sqrt q) - a < 0) (k : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    (a - b * ((q : ℝ) + 1 + 2 * Real.sqrt q)) ^ k * ‖f‖ ^ 2 ≤
      ⟪((-G.genCombLaplacianCLM hreg a b) ^ k) f, f⟫_ℝ := by
  let μ : ℝ := a - b * ((q : ℝ) + 1 + 2 * Real.sqrt q); let S := -G.genCombLaplacianCLM hreg a b
  have hμ : 0 < μ := by dsimp only [μ]; linarith
  have hSpow_sym (m : ℕ) (u v : lp (fun _ : V ↦ ℝ) 2) : ⟪(S ^ m) u, v⟫_ℝ = ⟪u, (S ^ m) v⟫_ℝ := by
    induction m generalizing u v with | zero => simp | succ m ih =>
      nth_rw 1 [pow_succ]; nth_rw 1 [pow_succ']
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, S, neg_apply,
        inner_neg_left, inner_neg_right, G.inner_genCombLaplacianCLM_eq]
  have hS_coercive (u : lp (fun _ : V ↦ ℝ) 2) : μ * ‖u‖ ^ 2 ≤ ⟪S u, u⟫_ℝ := by
    have hform := congrArg (⟪· u, u⟫_ℝ)
      (G.genCombLaplacianCLM_eq_algebraMap_sub_smul_adjOpCLM hreg a b)
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, Nat.cast_add,
      Nat.cast_one] at hform
    simp only [S, μ, neg_apply, inner_neg_left]
    nlinarith [(abs_le.mp (G.abs_inner_adjOpCLM_le hG hq hreg u)).1]
  have hS_norm (u : lp (fun _ : V ↦ ℝ) 2) : μ * ‖u‖ ≤ ‖S u‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos; · simp [← hu0]
    nlinarith [hS_coercive u, real_inner_le_norm (S u) u]
  have hSpow_norm (m : ℕ) (u : lp (fun _ : V ↦ ℝ) 2) : μ ^ m * ‖u‖ ≤ ‖(S ^ m) u‖ := by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hμ.le).trans (hS_norm ((S ^ m) u))
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, show S ^ (2 * m) = S ^ m * S ^ m by rw [← pow_add, two_mul],
      mul_apply_eq_comp, hSpow_sym m ((S ^ m) f) f, real_inner_self_eq_norm_sq]
    simpa [mul_pow, ← pow_mul, mul_comm m 2] using
      pow_le_pow_left₀ (by positivity) (hSpow_norm m f) 2
  · rw [show S ^ (2 * m + 1) = S ^ m * (S * S ^ m) by
        rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega,
      mul_apply_eq_comp, mul_apply_eq_comp, hSpow_sym m (S ((S ^ m) f)) f,
      show μ ^ (2 * m + 1) * ‖f‖ ^ 2 = μ * (μ ^ m * ‖f‖) ^ 2 by
        rw [mul_pow, ← pow_mul, mul_comm m 2, ← mul_assoc, ← pow_succ']]
    nlinarith [pow_le_pow_left₀ (by positivity) (hSpow_norm m f) 2, hS_coercive ((S ^ m) f)]
private lemma two_mul_sum_even_choose (z : ℝ) (t : ℕ) :
    2 * ∑ k ∈ range (t / 2 + 1), (t.choose (2 * k) : ℝ) * z ^ (2 * k) =
      (1 + z) ^ t + (1 - z) ^ t := by
  have h1 : (1 + z) ^ t = ∑ j ∈ range (t + 1), (t.choose j : ℝ) * z ^ j := by
    rw [add_comm 1 z, add_pow]; exact sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have h2 : (1 - z) ^ t = ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) * z ^ j := by
    rw [sub_eq_add_neg, add_comm 1 (-z), add_pow]
    exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  rw [h1, h2, ← sum_add_distrib, show ∑ j ∈ range (t + 1),
    ((t.choose j : ℝ) * z ^ j + (-1 : ℝ) ^ j * (t.choose j : ℝ) * z ^ j) =
    ∑ j ∈ (range (t + 1)).filter Even, 2 * ((t.choose j : ℝ) * z ^ j) by
      rw [sum_filter]; refine sum_congr rfl fun j _ ↦ ?_; split_ifs with hev
      · rw [hev.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring, ← mul_sum]
  congr 1; refine sum_nbij (2 * ·)
    (fun k hk ↦ mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hk; omega), even_two_mul k⟩)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hjt, k, rfl⟩ := mem_filter.mp hj
  exact ⟨k, mem_coe.mpr (mem_range.mpr (by rw [mem_range] at hjt; omega)), by ring⟩
/-- Coercive lower bound on $\langle \mathcal{W}_t^{a,b} f, f \rangle_{\ell^2}$. -/
theorem inner_waveOpW_ge_of_neg_spectrum {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {a b : ℝ}
    (hb : 0 < b) (hab : b * ((q : ℝ) + 1 + 2 * Real.sqrt q) - a < 0) (t : ℕ)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    let μ : ℝ := a - b * ((q : ℝ) + 1 + 2 * Real.sqrt q)
    (((1 + Real.sqrt μ) ^ t + (1 - Real.sqrt μ) ^ t) / 2) * ‖f‖ ^ 2 ≤
      ⟪waveOpW G hreg a b t f, f⟫_ℝ := by
  intro μ; have hμ : 0 < μ := by dsimp only [μ]; linarith
  let T := G.genCombLaplacianCLM hreg a b; rw [waveOpW_def]
  simp_rw [show ∀ k, ((-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ)) •
    (G.genCombLaplacianCLM hreg a b) ^ k = (t.choose (2 * k) : ℝ) • (-T) ^ k from
    fun k ↦ by rw [mul_comm, mul_smul, ← smul_pow, neg_one_smul]]
  rw [sum_apply, sum_inner]
  have hle : (∑ k ∈ range (t / 2 + 1), (t.choose (2 * k) : ℝ) * (Real.sqrt μ) ^ (2 * k)) *
      ‖f‖ ^ 2 ≤ ∑ k ∈ range (t / 2 + 1), ⟪((t.choose (2 * k) : ℝ) • (-T) ^ k) f, f⟫_ℝ := by
    rw [sum_mul]; refine sum_le_sum fun k _ ↦ ?_
    rw [smul_apply, real_inner_smul_left, mul_assoc, pow_mul, Real.sq_sqrt hμ.le]
    exact mul_le_mul_of_nonneg_left
      (inner_neg_genCombLaplacianCLM_pow_ge G hG hq hreg hb hab k f) (Nat.cast_nonneg _)
  linarith [congrArg (· * ‖f‖ ^ 2) (two_mul_sum_even_choose (Real.sqrt μ) t)]
/-- Positivity and exponential growth of `treeWaveKernelW q a b 0 t` for negative spectrum. -/
theorem treeWaveKernelW_pos_growth_of_neg_spectrum {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hb : 0 < b)
    (hab : b * ((q : ℝ) + 1 + 2 * Real.sqrt q) - a < 0) :
    let μ : ℝ := a - b * ((q : ℝ) + 1 + 2 * Real.sqrt q)
    (∀ t : ℕ, ((1 + Real.sqrt μ) ^ t + (1 - Real.sqrt μ) ^ t) / 2 ≤ treeWaveKernelW q a b 0 t) ∧
      (∀ t : ℕ, (1 + Real.sqrt μ) ^ (2 * (t / 2)) / 2 ≤ treeWaveKernelW q a b 0 t) ∧
      (∀ t : ℕ, 0 < treeWaveKernelW q a b 0 t) ∧
      Tendsto (fun t : ℕ ↦ treeWaveKernelW q a b 0 t) atTop atTop := by
  intro μ; have hμ : 0 < μ := by dsimp only [μ]; linarith
  have hd : b * ((q : ℝ) + 1) - a ≠ 0 := by nlinarith [Real.sqrt_nonneg q]
  let G := regularTreeGraph (q + 1); let hG := isTree_regularTreeGraph (q + 1)
  let hreg := isRegularOfDegree_regularTreeGraph (q + 1); let x₀ := regularTreeRoot (q + 1)
  let δ : lp (fun _ : RegularTreeVertex (q + 1) ↦ ℝ) 2 := lp.single 2 x₀ 1
  have hsym (t : ℕ) :
      ((1 + Real.sqrt μ) ^ t + (1 - Real.sqrt μ) ^ t) / 2 ≤ treeWaveKernelW q a b 0 t := by
    have h := inner_waveOpW_ge_of_neg_spectrum G hG hq hreg hb hab t δ; dsimp only at h
    rwa [show ‖δ‖ ^ 2 = 1 by dsimp only [δ]; rw [lp.norm_single
        (E := fun _ : RegularTreeVertex (q + 1) ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) x₀ (1 : ℝ),
        norm_one, one_pow], mul_one, lp.inner_single_right, RCLike.inner_apply, conj_trivial,
      one_mul, waveOpW_single_eq_treeWaveKernelW_of_paramD_ne_zero G hG hq hreg x₀ hd x₀ t,
      G.dist_self] at h
  have hexp_lb (t : ℕ) : (1 + Real.sqrt μ) ^ (2 * (t / 2)) / 2 ≤ treeWaveKernelW q a b 0 t := by
    refine le_trans ?_ (hsym t); let m := t / 2
    have hmon : ∑ k ∈ range ((2 * m) / 2 + 1), ((2 * m).choose (2 * k) : ℝ) *
        (Real.sqrt μ) ^ (2 * k) ≤
        ∑ k ∈ range (t / 2 + 1), (t.choose (2 * k) : ℝ) * (Real.sqrt μ) ^ (2 * k) :=
      (by rw [show (2 * m) / 2 = t / 2 by omega] : range ((2 * m) / 2 + 1) = _) ▸
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.choose_le_choose (2 * k) (Nat.mul_div_le t 2))) (by positivity)
    linarith [show 0 ≤ (1 - Real.sqrt μ) ^ (2 * m) by rw [pow_mul]; positivity,
      two_mul_sum_even_choose (Real.sqrt μ) (2 * m), two_mul_sum_even_choose (Real.sqrt μ) t]
  have hdiv : Tendsto (fun t : ℕ ↦ 2 * (t / 2)) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨2 * N, fun t ht ↦ by omega⟩
  exact ⟨hsym, hexp_lb, fun t ↦ lt_of_lt_of_le (by positivity) (hexp_lb t),
    tendsto_atTop_mono hexp_lb (((tendsto_pow_atTop_atTop_of_one_lt
      (by linarith [Real.sqrt_pos.mpr hμ] : 1 < 1 + Real.sqrt μ)).comp hdiv).atTop_div_const
      zero_lt_two)⟩
/-- Cubic-tree ($q = 2, a = 2, b = 1/3$) positivity and exponential growth at every distance $r$. -/
theorem treeWaveKernelW_cubic_example_pos_growth :
    (∀ (r t : ℕ), 2 * r ≤ t → 0 < treeWaveKernelW 2 2 (1 / 3) r t) ∧
      (∀ r : ℕ, Tendsto (fun t : ℕ ↦ treeWaveKernelW 2 2 (1 / 3) r t) atTop atTop) := by
  let W := treeWaveKernelW 2 2 (1 / 3)
  have hab : (1 / 3 : ℝ) * ((2 : ℕ) + 1 + 2 * Real.sqrt (2 : ℕ)) - 2 < 0 := by
    push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h0 := treeWaveKernelW_pos_growth_of_neg_spectrum (q := 2) (by omega) (by norm_num) hab
  have hsol := (isRadialWaveSolution_iff 2 2 (1 / 3) W).mp
    (isRadialWaveSolution_treeWaveKernelW (by omega) (by norm_num))
  have hnn (t r : ℕ) : 0 ≤ W r t := by
    induction t using Nat.strong_induction_on generalizing r with | ind t ih =>
      match t with
      | 0 => dsimp only [W]; rw [treeWaveKernelW_zero_right]; split_ifs <;> norm_num
      | 1 => dsimp only [W]; rw [treeWaveKernelW_one_right]; split_ifs <;> norm_num
      | m + 2 =>
        rcases r with _ | r
        · have h := hsol.1 m; push_cast at h; linarith [ih (m + 1) (by omega) 0, ih m (by omega) 1]
        · have h := hsol.2 (r + 1) m (by omega); push_cast at h
          linarith [ih (m + 1) (by omega) (r + 1), ih m (by omega) (r + 2), ih m (by omega) r]
  have hstep (r t : ℕ) : (1 / 3 : ℝ) ^ r * W 0 t ≤ W r (t + 2 * r) := by
    induction r with | zero => simp | succ r ih =>
      have h := hsol.2 (r + 1) (t + 2 * r) (by omega); push_cast at h
      rw [show t + 2 * (r + 1) = (t + 2 * r) + 2 by omega, pow_succ']
      linarith [hnn (t + 2 * r + 1) (r + 1), hnn (t + 2 * r) (r + 2),
        mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  refine ⟨fun r t hrt ↦ ?_, fun r ↦ ?_⟩
  · have hle := hstep r (t - 2 * r); rw [Nat.sub_add_cancel hrt] at hle
    exact lt_of_lt_of_le (mul_pos (by positivity) (h0.2.2.1 (t - 2 * r))) hle
  · have hsub : Tendsto (· - 2 * r) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + 2 * r, fun t ht ↦ by omega⟩
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2 * r, fun t ht ↦ by
      simpa only [Function.comp_apply, Nat.sub_add_cancel ht] using hstep r (t - 2 * r)⟩)
      ((h0.2.2.2.comp hsub).const_mul_atTop (by positivity : (0 : ℝ) < (1 / 3) ^ r))
end Papers.arxiv_2606_27083
