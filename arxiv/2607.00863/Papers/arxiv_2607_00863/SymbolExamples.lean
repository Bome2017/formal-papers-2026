module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Lee, "A generalized Liouville theorem via
division", arXiv:2607.00863 (v1), https://arxiv.org/abs/2607.00863v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_00863.Defs

import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

/-!
# Generalized Liouville Theorem via Division: Concrete Admissible Symbol Families

This module formalizes the concrete nonlocal symbol and operator families discussed in Section 1
and Remark 4 of David Lee, *"A generalized Liouville theorem via division"* (`arXiv:2607.00863v1`),
establishing Kurokawa symbol admissibility, exact unit-sphere zero sets, finite-order radial
flatness (both uniform and literal maximum order), and Lizorkin operator power compatibility:

1. **Fractional power poly-Helmholtz symbols** `ξ ↦ (1 - ‖ξ‖ ^ (2 * σ)) ^ m` corresponding to
   `(1 - (-Δ)^σ)^m` (`σ > 0`, `m ≥ 1`).
2. **Higher-order logarithmic Laplacian symbols** `(log(-Δ))^m` (`ξ ↦ (log (‖ξ‖ ^ 2)) ^ m` away
   from `0`, guarded to `1` at `ξ = 0`), together with the inductive Lizorkin operator identity
   `P_m(i∇) = (log(-Δ))^m` on `𝒵'(E, ℂ)`.
3. **Non-constant Bernstein functions of the Laplacian** `(f(-Δ) - f(1))^m` and normalized
   `(f(-Δ) - 1)^m` (`f 1 = 1`), proving directly from the Hausdorff–Bernstein–Widder Laplace
   representation of `deriv f` that every non-constant Bernstein function satisfies
   `0 < deriv f t` for all `t > 0` and is strictly increasing on `[0, ∞)`, alongside the concrete
   normalized witness `t ↦ (1 - exp(-1))⁻¹ * (1 - exp(-t))`.

## Main declarations

* `Papers.arxiv_2607_00863.fractionalHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.isAdmissibleSymbol_fractionalHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.hasSphereZeroSet_fractionalHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_fractionalHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_fractionalHelmholtzSymbol`:
  admissibility, sphere zero set, and flatness order `N` for `(1 - ‖ξ‖ ^ (2 * σ)) ^ (N + 1)`.
* `Papers.arxiv_2607_00863.logLaplacianSymbol`,
  `Papers.arxiv_2607_00863.logLaplacianSymbol_eq_pow`,
  `Papers.arxiv_2607_00863.isAdmissibleSymbol_logLaplacianSymbol`,
  `Papers.arxiv_2607_00863.admissibleOpLizorkin_logLaplacianSymbol_eq_pow`,
  `Papers.arxiv_2607_00863.hasSphereZeroSet_logLaplacianSymbol`,
  `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_logLaplacianSymbol`,
  `Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_logLaplacianSymbol`:
  origin-guarded `m`-th logarithmic Laplacian symbol, operator power identity on `𝒵'(E, ℂ)`,
  sphere zero set, and flatness order `N` for `m = N + 1`.
* `Papers.arxiv_2607_00863.deriv_pos_of_isBernsteinFunction_of_exists_ne`,
  `Papers.arxiv_2607_00863.strictMonoOn_of_isBernsteinFunction_of_exists_ne`:
  strict positivity of `deriv f` on `(0, ∞)` and strict monotonicity on `[0, ∞)` for non-constant
  Bernstein functions.
* `Papers.arxiv_2607_00863.bernsteinHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.bernsteinHelmholtzSymbol_eq_sub_one_pow`,
  `Papers.arxiv_2607_00863.isAdmissibleSymbol_bernsteinHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.hasSphereZeroSet_bernsteinHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_bernsteinHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_bernsteinHelmholtzSymbol`,
  `Papers.arxiv_2607_00863.normalizedExpBernstein`,
  `Papers.arxiv_2607_00863.isBernsteinFunction_normalizedExpBernstein`:
  Bernstein poly-Helmholtz symbols and normalized concrete witness.

## Source correspondence

* `main.tex` (`arXiv:2607.00863v1`):
  * Section 1 (`main.tex:56–60, 79–84`), `(1 - (-Δ)^σ)^2 u = 0` and higher-order powers:
    `fractionalHelmholtzSymbol`, `isAdmissibleSymbol_fractionalHelmholtzSymbol`,
    `hasSphereZeroSet_fractionalHelmholtzSymbol`,
    `hasUniformFlatnessOrder_fractionalHelmholtzSymbol`,
    `hasLiteralMaxFlatnessOrder_fractionalHelmholtzSymbol`.
  * Section 1 (`main.tex:170–178`) and Remark 4 (`main.tex:248–250`), `m`-th logarithmic Laplacian
    `(log(-Δ))^m`: `logLaplacianSymbol`, `isAdmissibleSymbol_logLaplacianSymbol`,
    `admissibleOpLizorkin_logLaplacianSymbol_eq_pow`, `hasSphereZeroSet_logLaplacianSymbol`,
    `hasUniformFlatnessOrder_logLaplacianSymbol`, `hasLiteralMaxFlatnessOrder_logLaplacianSymbol`.
  * Section 1 (`main.tex:64–70`) and Remark 4 (`main.tex:249–250`), Bernstein functions of the
    Laplacian `(f(-Δ) - f(1))^m` and `(f(-Δ) - 1)^m`:
    `deriv_pos_of_isBernsteinFunction_of_exists_ne`,
    `strictMonoOn_of_isBernsteinFunction_of_exists_ne`, `bernsteinHelmholtzSymbol`,
    `bernsteinHelmholtzSymbol_eq_sub_one_pow`, `isAdmissibleSymbol_bernsteinHelmholtzSymbol`,
    `hasSphereZeroSet_bernsteinHelmholtzSymbol`,
    `hasUniformFlatnessOrder_bernsteinHelmholtzSymbol`,
    `hasLiteralMaxFlatnessOrder_bernsteinHelmholtzSymbol`, `normalizedExpBernstein`.
    Here vanishing multiplicity `m ≥ 1` on `S^{d-1}` corresponds to flatness parameter
    `N = m - 1` (`m = N + 1`), and `(f(-Δ) - 1)^m` coincides with `(f(-Δ) - f(1))^m` under the
    normalization `f 1 = 1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2607_00863

/-! ### Dimension-free radial symbol admissibility helpers -/

section RadialAdmissibilityHelpers

private theorem isAdmissibleSymbol_comp_norm_sq_of_iteratedDeriv_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hbd : ∀ j : ℕ, ∃ (k : ℕ) (B : ℝ), 0 < B ∧
      ∀ t : ℝ, 0 < t → |iteratedDeriv j g t| ≤ B * (t ^ k + 1 + t⁻¹ ^ k)) :
    SchwartzMap.IsAdmissibleSymbol (fun ξ : E ↦ ((g (‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  choose kg Bg hBg_pos hBg using hbd
  let gC : ℝ → ℂ := Complex.ofRealCLM ∘ g
  let q : E → ℝ := fun ξ ↦ ‖ξ‖ ^ 2
  have hmaps : MapsTo q ({0}ᶜ) (Ioi 0) := fun ξ hξ ↦ sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hcd : ContDiffOn ℝ ∞ (gC ∘ q) ({0}ᶜ) :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp hg (mapsTo_univ _ _)).comp
      (contDiff_norm_sq ℝ).contDiffOn hmaps
  rw [SchwartzMap.isAdmissibleSymbol_iff]
  refine ⟨hcd, fun n ↦ ?_⟩
  have hq_tg : q.HasTemperateGrowth := by fun_prop
  obtain ⟨kq, Cq, hCq0, hCq⟩ := hq_tg.norm_iteratedFDeriv_le_uniform n
  let Km : ℕ := Finset.univ.sup fun c : OrderedFinpartition n ↦ kg c.length
  let S_part : ℝ := ∑ c : OrderedFinpartition n, Bg c.length
  have hSp_nn : 0 ≤ S_part := Finset.sum_nonneg fun c _ ↦ (hBg_pos c.length).le
  let C_tot : ℝ := ((Cq + 1) * 2 ^ kq) ^ n * (3 * S_part + 1)
  have hCtot_pos : 0 < C_tot := by positivity
  let L : ℕ := n * kq + 2 * Km
  have hgC_bound (j : ℕ) {t : ℝ} (ht : 0 < t) :
      ‖iteratedFDeriv ℝ j gC t‖ ≤ Bg j * (t ^ kg j + 1 + t⁻¹ ^ kg j) := by
    have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
      (hg.contDiffAt (isOpen_Ioi.mem_nhds ht)) (mod_cast le_top)]
    refine ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans ?_
    rw [one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hBg j t ht
  have hcomp_le (ξ : E) (hξ : ξ ≠ 0) :
      ‖iteratedFDeriv ℝ n (gC ∘ q) ξ‖ ≤
        ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n *
          ∑ c : OrderedFinpartition n, Bg c.length *
            ((‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length) := by
    have ht : 0 < q ξ := hmaps hξ
    have hgC_at : ContDiffAt ℝ n gC (q ξ) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (q ξ)
        (hg.contDiffAt (isOpen_Ioi.mem_nhds ht))).of_le (mod_cast le_top)
    have hq_at : ContDiffAt ℝ n q ξ := ((contDiff_norm_sq ℝ).of_le (mod_cast le_top)).contDiffAt
    let Bξ : ℝ := (Cq + 1) * (1 + ‖ξ‖) ^ kq
    have h1B : 1 ≤ Bξ := calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Bξ := mul_le_mul (by linarith) (one_le_pow₀ (by linarith [norm_nonneg ξ])) zero_le_one
          (by positivity)
    have hfaa := hgC_at.norm_iteratedFDeriv_comp_le_sum hq_at (B := Bξ) fun k _ hk ↦
      (hCq k hk ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [max_eq_right h1B] at hfaa
    exact hfaa.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun c _ ↦ hgC_bound c.length ht) (by positivity))
  have hsum_nn (ξ : E) : 0 ≤ ∑ c : OrderedFinpartition n,
      Bg c.length * ((‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hBg_pos c.length).le (by positivity)
  refine ⟨L, C_tot, hCtot_pos, fun ξ hξ ↦ ?_, fun ξ hξ0 hξ1 ↦ ?_⟩
  · refine (hcomp_le ξ (norm_ne_zero_iff.mp (by linarith))).trans ?_
    have hpref : ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤
        ((Cq + 1) * 2 ^ kq) ^ n * ‖ξ‖ ^ (n * kq) := calc
      ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤ ((Cq + 1) * (2 * ‖ξ‖) ^ kq) ^ n :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) kq) (by positivity)) n
      _ = ((Cq + 1) * 2 ^ kq) ^ n * ‖ξ‖ ^ (n * kq) := by
        rw [mul_pow 2 ‖ξ‖, ← mul_assoc, mul_pow, ← pow_mul, mul_comm kq n]
    have hsum : (∑ c : OrderedFinpartition n, Bg c.length *
        ((‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length)) ≤
        (3 * S_part + 1) * ‖ξ‖ ^ (2 * Km) := by
      have hsq1 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ hξ
      have hterm (c : OrderedFinpartition n) :
          (‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length ≤ 3 * ‖ξ‖ ^ (2 * Km) := by
        have hle_km : kg c.length ≤ Km :=
          Finset.le_sup (f := fun s : OrderedFinpartition n ↦ kg s.length) (Finset.mem_univ c)
        have hp1 : (‖ξ‖ ^ 2) ^ kg c.length ≤ ‖ξ‖ ^ (2 * Km) := by
          rw [pow_mul]
          exact pow_le_pow_right₀ hsq1 hle_km
        have hp2 : 1 ≤ ‖ξ‖ ^ (2 * Km) := one_le_pow₀ hξ
        have hp3 : (‖ξ‖ ^ 2)⁻¹ ^ kg c.length ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hsq1)
        linarith
      calc ∑ c : OrderedFinpartition n,
            Bg c.length * ((‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length)
          ≤ ∑ c : OrderedFinpartition n, Bg c.length * (3 * ‖ξ‖ ^ (2 * Km)) :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hterm c) (hBg_pos _).le
        _ = 3 * S_part * ‖ξ‖ ^ (2 * Km) := by rw [← Finset.sum_mul]; ring
        _ ≤ (3 * S_part + 1) * ‖ξ‖ ^ (2 * Km) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul hpref hsum (hsum_nn ξ) (by positivity)).trans_eq (by rw [pow_add]; ring)
  · refine (hcomp_le ξ (norm_ne_zero_iff.mp hξ0.ne')).trans ?_
    have hinv1 : 1 ≤ ‖ξ‖⁻¹ := (one_le_inv₀ hξ0).mpr hξ1.le
    have hpref : ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤
        ((Cq + 1) * 2 ^ kq) ^ n * ‖ξ‖⁻¹ ^ (n * kq) := calc
      ((Cq + 1) * (1 + ‖ξ‖) ^ kq) ^ n ≤ ((Cq + 1) * 2 ^ kq) ^ n :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) kq) (by positivity)) n
      _ = ((Cq + 1) * 2 ^ kq) ^ n * 1 := (mul_one _).symm
      _ ≤ ((Cq + 1) * 2 ^ kq) ^ n * ‖ξ‖⁻¹ ^ (n * kq) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hinv1) (by positivity)
    have hsum : (∑ c : OrderedFinpartition n, Bg c.length *
        ((‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length)) ≤
        (3 * S_part + 1) * ‖ξ‖⁻¹ ^ (2 * Km) := by
      have hterm (c : OrderedFinpartition n) :
          (‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length ≤ 3 * ‖ξ‖⁻¹ ^ (2 * Km) := by
        have hle_km : kg c.length ≤ Km :=
          Finset.le_sup (f := fun s : OrderedFinpartition n ↦ kg s.length) (Finset.mem_univ c)
        have hp1 : (‖ξ‖ ^ 2) ^ kg c.length ≤ 1 :=
          pow_le_one₀ (by positivity) (pow_le_one₀ hξ0.le hξ1.le)
        have hp2 : 1 ≤ ‖ξ‖⁻¹ ^ (2 * Km) := one_le_pow₀ hinv1
        have hp3 : (‖ξ‖ ^ 2)⁻¹ ^ kg c.length ≤ ‖ξ‖⁻¹ ^ (2 * Km) := by
          rw [← inv_pow, ← pow_mul]
          exact pow_le_pow_right₀ hinv1 (Nat.mul_le_mul_left 2 hle_km)
        linarith
      calc ∑ c : OrderedFinpartition n,
            Bg c.length * ((‖ξ‖ ^ 2) ^ kg c.length + 1 + (‖ξ‖ ^ 2)⁻¹ ^ kg c.length)
          ≤ ∑ c : OrderedFinpartition n, Bg c.length * (3 * ‖ξ‖⁻¹ ^ (2 * Km)) :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hterm c) (hBg_pos _).le
        _ = 3 * S_part * ‖ξ‖⁻¹ ^ (2 * Km) := by rw [← Finset.sum_mul]; ring
        _ ≤ (3 * S_part + 1) * ‖ξ‖⁻¹ ^ (2 * Km) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul hpref hsum (hsum_nn ξ) (by positivity)).trans_eq (by rw [pow_add]; ring)

private theorem exists_iteratedDeriv_rpow_eq (p : ℝ) :
    ∀ j : ℕ, ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      iteratedDeriv j (fun s : ℝ ↦ s ^ p) t = c * t ^ (p - j)
  | 0 => ⟨1, fun t _ ↦ by simp⟩
  | j + 1 => by
    obtain ⟨c, hc⟩ := exists_iteratedDeriv_rpow_eq p j
    refine ⟨c * (p - j), fun t ht ↦ ?_⟩
    have hev : iteratedDeriv j (fun s : ℝ ↦ s ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ c * s ^ (p - j) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hc s hs
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := p - j) (Or.inl ht.ne')).const_mul c).deriv]
    push_cast
    rw [show p - (j : ℝ) - 1 = p - ((j : ℝ) + 1) by ring]
    ring

private theorem isAdmissibleSymbol_rpow_norm_two_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) :
    SchwartzMap.IsAdmissibleSymbol (fun ξ : E ↦ ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ)) := by
  have hg_cd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ σ) (Ioi 0) := fun t ht ↦
    (Real.contDiffAt_rpow_const_of_ne ht.ne').contDiffWithinAt
  have hadm := isAdmissibleSymbol_comp_norm_sq_of_iteratedDeriv_bound (E := E) hg_cd fun j ↦ by
    obtain ⟨c, hc⟩ := exists_iteratedDeriv_rpow_eq σ j
    let k : ℕ := Nat.ceil |σ - j|
    have hk : |σ - j| ≤ (k : ℝ) := Nat.le_ceil _
    refine ⟨k, |c| + 1, by positivity, fun t ht ↦ ?_⟩
    rw [hc t ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    have hrpow : t ^ (σ - j) ≤ t ^ k + 1 + t⁻¹ ^ k := by
      by_cases ht1 : 1 ≤ t
      · have h1 : t ^ (σ - j) ≤ t ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 ((le_abs_self _).trans hk)
        rw [Real.rpow_natCast] at h1
        linarith [pow_nonneg (inv_nonneg.mpr ht.le) k]
      · have h1 : t ^ (σ - j) ≤ t ^ (-(k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge ht (le_of_not_ge ht1) (by linarith [neg_abs_le (σ - j)])
        rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← inv_pow] at h1
        linarith [pow_nonneg ht.le k]
    exact (mul_le_mul_of_nonneg_right (by linarith : |c| ≤ |c| + 1)
      (Real.rpow_nonneg ht.le _)).trans
      (mul_le_mul_of_nonneg_left hrpow (by positivity))
  refine hadm.congr_compl_zero fun ξ _ ↦ ?_
  dsimp only
  rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
  ring_nf

private theorem exists_iteratedDeriv_succ_log_eq :
    ∀ k : ℕ, ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      iteratedDeriv (k + 1) Real.log t = c * t⁻¹ ^ (k + 1)
  | 0 => ⟨1, fun t _ ↦ by rw [iteratedDeriv_one, Real.deriv_log, pow_one, one_mul]⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := exists_iteratedDeriv_succ_log_eq k
    refine ⟨-(c * (k + 1 : ℝ)), fun t ht ↦ ?_⟩
    have hev : iteratedDeriv (k + 1) Real.log =ᶠ[𝓝 t] fun s : ℝ ↦ c * s⁻¹ ^ (k + 1) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hc s hs
    have hd : HasDerivAt (fun s : ℝ ↦ c * s⁻¹ ^ (k + 1))
        (c * (((k + 1 : ℕ) : ℝ) * t⁻¹ ^ (k + 1 - 1) * (-(t ^ 2)⁻¹))) t :=
      ((hasDerivAt_inv ht.ne').pow (k + 1)).const_mul c
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, Nat.add_sub_cancel, inv_pow, inv_pow]
    push_cast
    field_simp [ht.ne']
    ring

private theorem isAdmissibleSymbol_logNormSq_of_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SchwartzMap.IsAdmissibleSymbol (fun ξ : E ↦ ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  have hg_cd : ContDiffOn ℝ ∞ Real.log (Ioi 0) := fun t ht ↦
    (Real.contDiffAt_log.mpr ht.ne').contDiffWithinAt
  refine isAdmissibleSymbol_comp_norm_sq_of_iteratedDeriv_bound (E := E) hg_cd fun j ↦ ?_
  cases j with
  | zero =>
    refine ⟨1, 1, one_pos, fun t ht ↦ ?_⟩
    rw [iteratedDeriv_zero, one_mul, pow_one, pow_one]
    by_cases ht1 : 1 ≤ t
    · rw [abs_of_nonneg (Real.log_nonneg ht1)]
      linarith [Real.log_le_sub_one_of_pos ht, inv_nonneg.mpr ht.le]
    · rw [abs_of_neg (Real.log_neg ht (lt_of_not_ge ht1)), ← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht)]
  | succ k =>
    obtain ⟨c, hc⟩ := exists_iteratedDeriv_succ_log_eq k
    refine ⟨k + 1, |c| + 1, by positivity, fun t ht ↦ ?_⟩
    rw [hc t ht, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ht) _)]
    have h1 : t⁻¹ ^ (k + 1) ≤ t ^ (k + 1) + 1 + t⁻¹ ^ (k + 1) := by
      linarith [pow_nonneg ht.le (k + 1)]
    exact (mul_le_mul_of_nonneg_right (by linarith : |c| ≤ |c| + 1) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))

end RadialAdmissibilityHelpers

/-! ### Fractional power poly-Helmholtz symbols `(1 - ‖ξ‖ ^ (2 * σ)) ^ m` -/

section FractionalHelmholtz

/-- The fractional power poly-Helmholtz symbol `ξ ↦ (1 - ‖ξ‖ ^ (2 * σ)) ^ m` associated with the
nonlocal operator `(1 - (-Δ)^σ)^m`. -/
def fractionalHelmholtzSymbol {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (m : ℕ) (ξ : E) : ℂ :=
  ((1 - ‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) ^ m

/-- Definitional unfolding of `fractionalHelmholtzSymbol`. -/
theorem fractionalHelmholtzSymbol_def {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (m : ℕ) :
    fractionalHelmholtzSymbol (E := E) σ m = fun ξ ↦ ((1 - ‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) ^ m := rfl

@[simp, grind =]
theorem fractionalHelmholtzSymbol_apply {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (m : ℕ)
    (ξ : E) :
    fractionalHelmholtzSymbol σ m ξ = ((1 - ‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) ^ m := rfl

/-- At `σ = 1`, `fractionalHelmholtzSymbol 1 m` agrees up to `(-1) ^ m` with the classical
poly-Helmholtz symbol `(‖ξ‖ ^ 2 - 1) ^ m`. -/
theorem fractionalHelmholtzSymbol_one_eq {E : Type*} [NormedAddCommGroup E] (m : ℕ) (ξ : E) :
    fractionalHelmholtzSymbol (E := E) 1 m ξ =
      (-1 : ℂ) ^ m * ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ m := by
  rw [fractionalHelmholtzSymbol_apply, mul_one, Real.rpow_two, ← mul_pow]
  congr 1
  push_cast
  ring

/-- For every `σ : ℝ` and `m : ℕ`, `fractionalHelmholtzSymbol σ m` is an admissible symbol on any
real inner product space `E`. -/
theorem isAdmissibleSymbol_fractionalHelmholtzSymbol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) (m : ℕ) :
    SchwartzMap.IsAdmissibleSymbol (fractionalHelmholtzSymbol (E := E) σ m) := by
  have hbase : SchwartzMap.IsAdmissibleSymbol
      (((fun _ : E ↦ (1 : ℂ)) - fun ξ : E ↦ ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ)) ^ m) :=
    ((SchwartzMap.isAdmissibleSymbol_const 1).sub (isAdmissibleSymbol_rpow_norm_two_mul σ)).pow m
  refine hbase.congr_compl_zero fun ξ _ ↦ ?_
  simp [Pi.pow_apply]

/-- For `σ > 0` and `m ≠ 0`, the zero set of `fractionalHelmholtzSymbol σ m` is the unit sphere
`Metric.sphere (0 : E) 1`. -/
theorem hasSphereZeroSet_fractionalHelmholtzSymbol {E : Type*} [NormedAddCommGroup E]
    {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : m ≠ 0) :
    HasSphereZeroSet (fractionalHelmholtzSymbol (E := E) σ m) := by
  have h2σ : 0 < 2 * σ := by positivity
  rw [hasSphereZeroSet_iff]
  ext ξ
  simp only [Set.mem_ofPred_eq, fractionalHelmholtzSymbol_apply, mem_sphere_zero_iff_norm,
    pow_eq_zero_iff hm, Complex.ofReal_eq_zero, sub_eq_zero]
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · rw [← h0, Real.zero_rpow h2σ.ne']
    exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ (zero_ne_one h).elim⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.one_rpow]⟩
    rcases lt_trichotomy ‖ξ‖ 1 with hlt | heq | hgt
    · exact absurd h.symm (Real.rpow_lt_one hpos.le hlt h2σ).ne
    · exact heq
    · exact absurd h (Real.one_lt_rpow hgt h2σ).ne

/-- Sharpness of `0 < σ` in `hasSphereZeroSet_fractionalHelmholtzSymbol`: at `σ = 0`, for `m ≠ 0`,
`fractionalHelmholtzSymbol 0 m` vanishes identically and therefore does not have zero set equal to
`Metric.sphere (0 : E) 1`. -/
theorem not_hasSphereZeroSet_fractionalHelmholtzSymbol_zero {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : m ≠ 0) :
    ¬ HasSphereZeroSet (fractionalHelmholtzSymbol (E := E) 0 m) := by
  intro h
  have h0 : (0 : E) ∈ Metric.sphere (0 : E) 1 :=
    h.eq_zero_iff.mp (by simp [pow_eq_zero_iff hm])
  simp at h0

/-- For `σ > 0` and `N : ℕ`, `fractionalHelmholtzSymbol σ (N + 1)` has uniform radial flatness
order `N` on `Metric.sphere (0 : E) 1`. -/
theorem hasUniformFlatnessOrder_fractionalHelmholtzSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    HasUniformFlatnessOrder (fractionalHelmholtzSymbol (E := E) σ (N + 1)) N := by
  let φ : ℝ → ℂ := fun r ↦ ((1 - r ^ (2 * σ) : ℝ) : ℂ)
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hd_real : HasDerivAt (fun r : ℝ ↦ 1 - r ^ (2 * σ)) (-(2 * σ)) 1 := by
    have hr := (Real.hasDerivAt_rpow_const (p := 2 * σ) (x := 1) (Or.inl one_ne_zero)).const_sub 1
    exact hr.congr_deriv (by simp)
  have hd : HasDerivAt φ ((-(2 * σ) : ℝ) : ℂ) 1 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 hd_real).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  have hc : ((-(2 * σ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
  refine hasUniformFlatnessOrder_radial_pow_of_hasDerivAt hφ1 hd hc N fun r hr u hu ↦ ?_
  simp [φ, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu]

/-- On any nontrivial real normed space `E`, for `σ > 0` and `N : ℕ`,
`fractionalHelmholtzSymbol σ (N + 1)` has literal maximum flatness order `N` on
`Metric.sphere (0 : E) 1`. -/
theorem hasLiteralMaxFlatnessOrder_fractionalHelmholtzSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    HasLiteralMaxFlatnessOrder (fractionalHelmholtzSymbol (E := E) σ (N + 1)) N :=
  (hasUniformFlatnessOrder_fractionalHelmholtzSymbol hσ N).hasLiteralMaxFlatnessOrder

end FractionalHelmholtz

/-! ### Higher-order logarithmic Laplacian symbols `(log(-Δ)) ^ m` -/

section LogLaplacian

/-- The symbol of the `m`-th logarithmic Laplacian `(log(-Δ))^m` on `E`, equal to
`(Real.log (‖ξ‖ ^ 2)) ^ m` for `ξ ≠ 0` and normalized to `1` at `ξ = 0` so that Mathlib's totalized
value `Real.log 0 = 0` does not create a spurious zero at the origin. -/
def logLaplacianSymbol (E : Type*) [NormedAddCommGroup E] (m : ℕ) (ξ : E) : ℂ :=
  @ite _ (ξ = 0) (Classical.propDecidable (ξ = 0)) 1 (((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ) ^ m)

/-- Definitional unfolding of `logLaplacianSymbol`. -/
theorem logLaplacianSymbol_def (E : Type*) [NormedAddCommGroup E] (m : ℕ) (ξ : E) :
    logLaplacianSymbol E m ξ =
      @ite _ (ξ = 0) (Classical.propDecidable (ξ = 0)) 1
        (((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ) ^ m) := rfl

@[simp, grind =]
theorem logLaplacianSymbol_zero (E : Type*) [NormedAddCommGroup E] (m : ℕ) :
    logLaplacianSymbol E m 0 = 1 := by simp [logLaplacianSymbol_def]

/-- Evaluation of `logLaplacianSymbol E m` away from `0`. -/
theorem logLaplacianSymbol_of_ne_zero {E : Type*} [NormedAddCommGroup E] (m : ℕ) {ξ : E}
    (hξ : ξ ≠ 0) :
    logLaplacianSymbol E m ξ = ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ) ^ m := by
  simp [logLaplacianSymbol_def, hξ]

/-- Pointwise power factorization `logLaplacianSymbol E m ξ = (logLaplacianSymbol E 1 ξ) ^ m` for
every `m : ℕ` and `ξ : E`. -/
theorem logLaplacianSymbol_eq_pow (E : Type*) [NormedAddCommGroup E] (m : ℕ) (ξ : E) :
    logLaplacianSymbol E m ξ = (logLaplacianSymbol E 1 ξ) ^ m := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [logLaplacianSymbol_of_ne_zero m hξ, logLaplacianSymbol_of_ne_zero 1 hξ, pow_one]

/-- For every `m : ℕ`, `logLaplacianSymbol E m` is an admissible symbol on any real inner product
space `E`. -/
theorem isAdmissibleSymbol_logLaplacianSymbol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) :
    SchwartzMap.IsAdmissibleSymbol (logLaplacianSymbol E m) :=
  ((isAdmissibleSymbol_logNormSq_of_inner (E := E)).pow m).congr_compl_zero fun _ hξ ↦
    (logLaplacianSymbol_of_ne_zero m hξ).symm

/-- For `m = 1`, the Lizorkin operator associated with `logLaplacianSymbol E 1` coincides with
`TemperedDistribution.logLaplacianLizorkin E`. -/
theorem admissibleOpLizorkin_logLaplacianSymbol_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    TemperedDistribution.admissibleOpLizorkin (isAdmissibleSymbol_logLaplacianSymbol (E := E) 1) =
      TemperedDistribution.logLaplacianLizorkin E :=
  TemperedDistribution.admissibleOpLizorkin_eq_logLaplacianLizorkin_of_eqOn _ fun _ hξ ↦ by
    rw [logLaplacianSymbol_of_ne_zero 1 hξ, pow_one]

/-- **Inductive Lizorkin operator identity for `(log(-Δ)) ^ m`**: on any finite-dimensional real
inner product space `E`, the admissible pseudodifferential operator with symbol
`logLaplacianSymbol E m` equals the `m`-th iterate `(TemperedDistribution.logLaplacianLizorkin E)^m`
on `𝒵'(E, ℂ)`. -/
theorem admissibleOpLizorkin_logLaplacianSymbol_eq_pow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : ℕ) :
    TemperedDistribution.admissibleOpLizorkin (isAdmissibleSymbol_logLaplacianSymbol (E := E) m) =
      TemperedDistribution.logLaplacianLizorkin E ^ m := by
  have hfun : logLaplacianSymbol E m = logLaplacianSymbol E 1 ^ m :=
    funext (logLaplacianSymbol_eq_pow E m)
  have hop :
      ∀ {P Q : E → ℂ} (_ : P = Q) (hP : SchwartzMap.IsAdmissibleSymbol P)
        (hQ : SchwartzMap.IsAdmissibleSymbol Q),
        TemperedDistribution.admissibleOpLizorkin hP =
          TemperedDistribution.admissibleOpLizorkin hQ := by
    rintro P _ rfl _ _; rfl
  calc TemperedDistribution.admissibleOpLizorkin
        (isAdmissibleSymbol_logLaplacianSymbol (E := E) m)
      = TemperedDistribution.admissibleOpLizorkin
          ((isAdmissibleSymbol_logLaplacianSymbol (E := E) 1).pow m) := hop hfun _ _
    _ = TemperedDistribution.admissibleOpLizorkin
          (isAdmissibleSymbol_logLaplacianSymbol (E := E) 1) ^ m :=
        TemperedDistribution.admissibleOpLizorkin_pow _ m
    _ = TemperedDistribution.logLaplacianLizorkin E ^ m := by
        rw [admissibleOpLizorkin_logLaplacianSymbol_one]

/-- For `m ≠ 0`, the zero set of `logLaplacianSymbol E m` is `Metric.sphere (0 : E) 1`. -/
theorem hasSphereZeroSet_logLaplacianSymbol {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : m ≠ 0) :
    HasSphereZeroSet (logLaplacianSymbol E m) := by
  rw [hasSphereZeroSet_iff]
  ext ξ
  simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · rw [logLaplacianSymbol_of_ne_zero m hξ, pow_eq_zero_iff hm, Complex.ofReal_eq_zero,
      Real.log_eq_zero]
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl (by rw [h, one_pow]))⟩
    rcases h with h0 | h1 | hneg
    · exfalso; exact (sq_pos_of_pos hpos).ne' h0
    · nlinarith
    · exfalso; linarith [sq_pos_of_pos hpos]

/-- For every `N : ℕ`, `logLaplacianSymbol E (N + 1)` has uniform radial flatness order `N` on
`Metric.sphere (0 : E) 1`. -/
theorem hasUniformFlatnessOrder_logLaplacianSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :
    HasUniformFlatnessOrder (logLaplacianSymbol E (N + 1)) N := by
  let φ : ℝ → ℂ := fun r ↦ ((Real.log (r ^ 2) : ℝ) : ℂ)
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hd_real : HasDerivAt (fun r : ℝ ↦ Real.log (r ^ 2)) 2 1 := by
    have hlog := (Real.hasDerivAt_log one_ne_zero).comp_of_eq (1 : ℝ) (hasDerivAt_pow 2 (1 : ℝ))
      (by norm_num)
    exact (hlog.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hd : HasDerivAt φ (2 : ℂ) 1 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 hd_real).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  refine hasUniformFlatnessOrder_radial_pow_of_hasDerivAt hφ1 hd (by norm_num) N fun r hr u hu ↦ ?_
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
  rw [logLaplacianSymbol_of_ne_zero (N + 1) (smul_ne_zero hr.ne' hu_ne), norm_smul,
    Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu, mul_one]

/-- On any nontrivial real normed space `E`, for every `N : ℕ`, `logLaplacianSymbol E (N + 1)` has
literal maximum flatness order `N` on `Metric.sphere (0 : E) 1`. -/
theorem hasLiteralMaxFlatnessOrder_logLaplacianSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (N : ℕ) :
    HasLiteralMaxFlatnessOrder (logLaplacianSymbol E (N + 1)) N :=
  (hasUniformFlatnessOrder_logLaplacianSymbol N).hasLiteralMaxFlatnessOrder

end LogLaplacian

/-! ### Non-constant Bernstein functions of the Laplacian `(f(-Δ) - f 1) ^ m` -/

section BernsteinHelmholtz

/-- **Strict derivative positivity for non-constant Bernstein functions**: if `f : ℝ → ℝ` is a
Bernstein function that is non-constant on `[0, ∞)` (`∃ t ≥ 0, f t ≠ f 0`), then `0 < deriv f t`
for every `t > 0`. -/
theorem deriv_pos_of_isBernsteinFunction_of_exists_ne {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) {t : ℝ} (ht : 0 < t) :
    0 < deriv f t := by
  refine lt_of_le_of_ne (hf.deriv_nonneg ht) fun h0 ↦ ?_
  obtain ⟨μ, hμ⟩ :=
    TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi
      hf.deriv_isCompletelyMonotoneOnIoi
  have hint_zero : ∫ p : ℝ≥0, Real.exp (-(t * (p : ℝ))) ∂μ = 0 := by
    rw [← TauCeti.laplaceTransform_apply, ← hμ.eq_laplaceTransform ht, ← h0]
  have hae : (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p ↦ (Real.exp_pos _).le) (hμ.integrable ht)).mp hint_zero
  have hμ_univ : μ Set.univ = 0 := by
    have hcompl : μ {p : ℝ≥0 | ¬ Real.exp (-(t * (p : ℝ))) = 0} = 0 := ae_iff.mp hae
    have huniv : {p : ℝ≥0 | ¬ Real.exp (-(t * (p : ℝ))) = 0} = Set.univ :=
      Set.eq_univ_of_forall fun p ↦ (Real.exp_pos _).ne'
    rwa [huniv] at hcompl
  have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hμ_univ
  have hderiv_zero : ∀ s : ℝ, 0 < s → deriv f s = 0 := fun s hs ↦ by
    rw [hμ.eq_laplaceTransform hs, hμ0, TauCeti.laplaceTransform_zero_measure]
  obtain ⟨t₁, ht₁, hne⟩ := hnc
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun heq ↦ hne (by rw [← heq])
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f ht₁_pos
    (hf.continuousOn.mono Icc_subset_Ici_self)
    (hf.differentiableOn.mono fun _ hx ↦ hx.1)
  rw [hderiv_zero c hc_mem.1, sub_zero] at hc_eq
  have hsub0 : f t₁ - f 0 = 0 := (div_eq_zero_iff.mp hc_eq.symm).resolve_right ht₁_pos.ne'
  exact hne (sub_eq_zero.mp hsub0)

/-- Every Bernstein function `f : ℝ → ℝ` that is non-constant on `[0, ∞)` is strictly increasing
on `[0, ∞)`. -/
theorem strictMonoOn_of_isBernsteinFunction_of_exists_ne {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) :
    StrictMonoOn f (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_pos_of_isBernsteinFunction_of_exists_ne hf hnc hx

/-- The radial Bernstein poly-Helmholtz symbol `ξ ↦ (f (‖ξ‖ ^ 2) - f 1) ^ m` associated with the
nonlocal operator `(f(-Δ) - f(1))^m` for a Bernstein function `f : ℝ → ℝ`. -/
def bernsteinHelmholtzSymbol {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (m : ℕ) (ξ : E) : ℂ :=
  ((f (‖ξ‖ ^ 2) - f 1 : ℝ) : ℂ) ^ m

/-- Definitional unfolding of `bernsteinHelmholtzSymbol`. -/
theorem bernsteinHelmholtzSymbol_def {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (m : ℕ)
    (ξ : E) :
    bernsteinHelmholtzSymbol f m ξ = ((f (‖ξ‖ ^ 2) - f 1 : ℝ) : ℂ) ^ m := rfl

@[simp, grind =]
theorem bernsteinHelmholtzSymbol_apply {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (m : ℕ)
    (ξ : E) :
    bernsteinHelmholtzSymbol f m ξ = ((f (‖ξ‖ ^ 2) - f 1 : ℝ) : ℂ) ^ m := rfl

/-- When `f 1 = 1`, `bernsteinHelmholtzSymbol f m ξ` coincides verbatim with
`((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ m`, the symbol of `(f(-Δ) - 1)^m`. -/
theorem bernsteinHelmholtzSymbol_eq_sub_one_pow {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ}
    (hf1 : f 1 = 1) (m : ℕ) (ξ : E) :
    bernsteinHelmholtzSymbol f m ξ = ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ m := by
  rw [bernsteinHelmholtzSymbol_apply, hf1]

/-- For every Bernstein function `f : ℝ → ℝ` and `m : ℕ`, `bernsteinHelmholtzSymbol f m` is an
admissible symbol on any real inner product space `E`. -/
theorem isAdmissibleSymbol_bernsteinHelmholtzSymbol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (m : ℕ) :
    SchwartzMap.IsAdmissibleSymbol (bernsteinHelmholtzSymbol (E := E) f m) := by
  have hbase : SchwartzMap.IsAdmissibleSymbol
      (((fun ξ : E ↦ ((f (‖ξ‖ ^ 2) : ℝ) : ℂ)) - fun _ : E ↦ ((f 1 : ℝ) : ℂ)) ^ m) :=
    (hf.isAdmissibleSymbol_comp_norm_sq.sub (SchwartzMap.isAdmissibleSymbol_const _)).pow m
  refine hbase.congr_compl_zero fun ξ _ ↦ ?_
  simp [Pi.pow_apply]

/-- For every Bernstein function `f : ℝ → ℝ` and `m : ℕ`, the shifted symbol
`ξ ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ m` is an admissible symbol on any real inner product space
`E`. -/
theorem isAdmissibleSymbol_bernstein_sub_one_pow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (m : ℕ) :
    SchwartzMap.IsAdmissibleSymbol (fun ξ : E ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ m) := by
  have hbase : SchwartzMap.IsAdmissibleSymbol
      (((fun ξ : E ↦ ((f (‖ξ‖ ^ 2) : ℝ) : ℂ)) - fun _ : E ↦ (1 : ℂ)) ^ m) :=
    (hf.isAdmissibleSymbol_comp_norm_sq.sub (SchwartzMap.isAdmissibleSymbol_const 1)).pow m
  refine hbase.congr_compl_zero fun ξ _ ↦ ?_
  simp [Pi.pow_apply]

/-- For any non-constant Bernstein function `f : ℝ → ℝ` and `m ≠ 0`, the zero set of
`bernsteinHelmholtzSymbol f m` is `Metric.sphere (0 : E) 1`. -/
theorem hasSphereZeroSet_bernsteinHelmholtzSymbol {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0)
    {m : ℕ} (hm : m ≠ 0) :
    HasSphereZeroSet (bernsteinHelmholtzSymbol (E := E) f m) := by
  have hsm := strictMonoOn_of_isBernsteinFunction_of_exists_ne hf hnc
  rw [hasSphereZeroSet_iff]
  ext ξ
  simp only [Set.mem_ofPred_eq, bernsteinHelmholtzSymbol_apply, mem_sphere_zero_iff_norm,
    pow_eq_zero_iff hm, Complex.ofReal_eq_zero, sub_eq_zero]
  rw [hsm.injOn.eq_iff (mem_Ici.mpr (sq_nonneg ‖ξ‖)) (mem_Ici.mpr zero_le_one)]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ξ], fun h ↦ by rw [h, one_pow]⟩

/-- Sharpness of the non-constancy hypothesis on `f`: for any constant `c : ℝ` and `m ≠ 0`,
`bernsteinHelmholtzSymbol (fun _ ↦ c) m` vanishes identically and does not have zero set equal to
`Metric.sphere (0 : E) 1`. -/
theorem not_hasSphereZeroSet_bernsteinHelmholtzSymbol_const {E : Type*} [NormedAddCommGroup E]
    (c : ℝ) {m : ℕ} (hm : m ≠ 0) :
    ¬ HasSphereZeroSet (bernsteinHelmholtzSymbol (E := E) (fun _ ↦ c) m) := by
  intro h
  have h0 : (0 : E) ∈ Metric.sphere (0 : E) 1 :=
    h.eq_zero_iff.mp (by simp [pow_eq_zero_iff hm])
  simp at h0

/-- For any non-constant Bernstein function `f : ℝ → ℝ` and `N : ℕ`,
`bernsteinHelmholtzSymbol f (N + 1)` has uniform radial flatness order `N` on
`Metric.sphere (0 : E) 1`. -/
theorem hasUniformFlatnessOrder_bernsteinHelmholtzSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (N : ℕ) :
    HasUniformFlatnessOrder (bernsteinHelmholtzSymbol (E := E) f (N + 1)) N := by
  let φ : ℝ → ℂ := fun r ↦ ((f (r ^ 2) - f 1 : ℝ) : ℂ)
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hf_diff1 : HasDerivAt f (deriv f 1) 1 :=
    (hf.differentiableOn.differentiableAt (isOpen_Ioi.mem_nhds one_pos)).hasDerivAt
  have hd_real : HasDerivAt (fun r : ℝ ↦ f (r ^ 2) - f 1) (2 * deriv f 1) 1 := by
    have hcomp := ((hf_diff1.comp_of_eq (1 : ℝ) (hasDerivAt_pow 2 (1 : ℝ)) (by norm_num)
      ).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).sub_const (f 1)
    exact hcomp.congr_deriv (by push_cast; ring)
  have hd : HasDerivAt φ ((2 * deriv f 1 : ℝ) : ℂ) 1 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 hd_real).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
  have hpos : 0 < deriv f 1 := deriv_pos_of_isBernsteinFunction_of_exists_ne hf hnc one_pos
  have hc : ((2 * deriv f 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine hasUniformFlatnessOrder_radial_pow_of_hasDerivAt hφ1 hd hc N fun r hr u hu ↦ ?_
  simp [φ, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu]

/-- On any nontrivial real normed space `E`, for any non-constant Bernstein function `f : ℝ → ℝ`
and `N : ℕ`, `bernsteinHelmholtzSymbol f (N + 1)` has literal maximum flatness order `N` on
`Metric.sphere (0 : E) 1`. -/
theorem hasLiteralMaxFlatnessOrder_bernsteinHelmholtzSymbol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0) (N : ℕ) :
    HasLiteralMaxFlatnessOrder (bernsteinHelmholtzSymbol (E := E) f (N + 1)) N :=
  (hasUniformFlatnessOrder_bernsteinHelmholtzSymbol hf hnc N).hasLiteralMaxFlatnessOrder

/-- Under the normalization `f 1 = 1`, for any non-constant Bernstein function `f : ℝ → ℝ` and
`m ≠ 0`, `ξ ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ m` has zero set `Metric.sphere (0 : E) 1`. -/
theorem hasSphereZeroSet_bernstein_sub_one_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0)
    (hf1 : f 1 = 1) {m : ℕ} (hm : m ≠ 0) :
    HasSphereZeroSet (fun ξ : E ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ m) := by
  simpa only [← bernsteinHelmholtzSymbol_eq_sub_one_pow hf1 m] using
    hasSphereZeroSet_bernsteinHelmholtzSymbol (E := E) hf hnc hm

/-- Under the normalization `f 1 = 1`, for any non-constant Bernstein function `f : ℝ → ℝ` and
`N : ℕ`, `ξ ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ (N + 1)` has uniform radial flatness order `N` on
`Metric.sphere (0 : E) 1`. -/
theorem hasUniformFlatnessOrder_bernstein_sub_one_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0)
    (hf1 : f 1 = 1) (N : ℕ) :
    HasUniformFlatnessOrder (fun ξ : E ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ (N + 1)) N := by
  simpa only [← bernsteinHelmholtzSymbol_eq_sub_one_pow hf1 (N + 1)] using
    hasUniformFlatnessOrder_bernsteinHelmholtzSymbol (E := E) hf hnc N

/-- Under the normalization `f 1 = 1`, on any nontrivial real normed space `E`, for any
non-constant Bernstein function `f : ℝ → ℝ` and `N : ℕ`,
`ξ ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ (N + 1)` has literal maximum flatness order `N` on
`Metric.sphere (0 : E) 1`. -/
theorem hasLiteralMaxFlatnessOrder_bernstein_sub_one_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (hnc : ∃ t ≥ 0, f t ≠ f 0)
    (hf1 : f 1 = 1) (N : ℕ) :
    HasLiteralMaxFlatnessOrder (fun ξ : E ↦ ((f (‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) ^ (N + 1)) N :=
  (hasUniformFlatnessOrder_bernstein_sub_one_pow hf hnc hf1 N).hasLiteralMaxFlatnessOrder

/-! ### Concrete normalized non-constant Bernstein witness -/

/-- Concrete normalized non-constant Bernstein function
`t ↦ (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-t))`, satisfying `normalizedExpBernstein 0 = 0` and
`normalizedExpBernstein 1 = 1`. -/
def normalizedExpBernstein (t : ℝ) : ℝ :=
  (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-t))

/-- Definitional unfolding of `normalizedExpBernstein`. -/
theorem normalizedExpBernstein_def (t : ℝ) :
    normalizedExpBernstein t = (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-t)) := rfl

@[simp, grind =]
theorem normalizedExpBernstein_apply (t : ℝ) :
    normalizedExpBernstein t = (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-t)) := rfl

/-- `normalizedExpBernstein` vanishes at `0`. -/
theorem normalizedExpBernstein_zero : normalizedExpBernstein 0 = 0 := by simp

/-- `normalizedExpBernstein` evaluates to `1` at `1`. -/
theorem normalizedExpBernstein_one : normalizedExpBernstein 1 = 1 := by
  rw [normalizedExpBernstein_apply]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hlt.ne')

/-- `normalizedExpBernstein` is a Bernstein function on `[0, ∞)`. -/
theorem isBernsteinFunction_normalizedExpBernstein :
    TauCeti.IsBernsteinFunction normalizedExpBernstein := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc : 0 ≤ (1 - Real.exp (-1))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  have hbase :=
    (TauCeti.isBernsteinFunction_one_sub_exp_neg_mul (zero_le_one : (0 : ℝ) ≤ 1)).smul hc
  refine hbase.congr fun t _ ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul]

/-- `normalizedExpBernstein` is non-constant on `[0, ∞)`. -/
theorem exists_ne_normalizedExpBernstein :
    ∃ t ≥ 0, normalizedExpBernstein t ≠ normalizedExpBernstein 0 :=
  ⟨1, zero_le_one, by
    rw [normalizedExpBernstein_one, normalizedExpBernstein_zero]
    exact one_ne_zero⟩

end BernsteinHelmholtz

end Papers.arxiv_2607_00863
