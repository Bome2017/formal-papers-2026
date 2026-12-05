module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola and Oscar Peralta,
   "Optimization-Free Concentrated Matrix-Exponentials", arXiv:2604.26304 (v1),
   https://arxiv.org/abs/2604.26304. Original paper copyright (c) 2026 Maria Laura Battagliola
   and Oscar Peralta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.Distributions.MatrixExponential
public import Papers.arxiv_2604_26304.Params

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Common-Damping Framework, Fourier Convolution, Order, and Exact Moments of PF-CME

This module formalizes the common-damping matrix-exponential framework, the discrete convolution
expansion of the powered Fejér kernel and PF-CME density, the exact minimal matrix-exponential
order `n_m = 2 r_m (m - 1) + 1`, and the exact closed-form moments and squared coefficient of
variation of `pfMeasure m`.

## Main declarations

* `trigPoly`, `commonDampingDensity`, `commonDampingDensity_eq_oscillatoryDamped`,
  `minimalMEOrder_commonDampingDensity_le`, `minimalMEOrder_commonDampingDensity_eq`:
  common-damping trigonometric density family `f(t) = C exp(-t) G(ω t + φ)` on `[0, ∞)` and its
  minimal matrix-exponential order `2 L + 1`.
* `fejerFourierCoeff`, `discreteConv`, `iterConv`, `pfConvCoeff`,
  `poweredFejerKernel_eq_cosine_sum`, `pfDensity_eq_oscillatoryDamped`:
  two-sided Fourier coefficients of the Fejér kernel, iterative discrete convolution coefficients
  `B_{k,m}`, support and strict positivity on `[-L_m, L_m]`, and cosine-sine expansion of `W_m`
  and `f_m`.
* `isMatrixExpDensity_pfDensity`, `isMatrixExp_pfDensity`, `minimalMEOrder_pfDensity`:
  exact minimal matrix-exponential order `pfOrder m = 2 r_m (m - 1) + 1` of `pfDensity m` for
  every `m ≥ 2`.
* `pfBasisJ`, `pfBasisS`, `pfMomentSum`, `pfMomentSum_zero_pos`,
  `pfNormConst_eq_inv_pfMomentSum`, `integral_id_pfMeasure_eq_momentSum`,
  `integral_sq_pfMeasure_eq_momentSum`, `pfMomentSum_one_pos`, `scv_pfMeasure_eq_momentSum`:
  damped trigonometric basis integrals `J_k(a)`, `S_k(a)`, exact normalizing constant `C_m`,
  first and second moments, and squared coefficient of variation of `pfMeasure m`.

## Source correspondence

`arXiv:2604.26304v1` (`CME_arxiv_FINAL.tex`):

* `\label{ass:commondamping}`, `\label{eq:cdform}` — `trigPoly`, `commonDampingDensity`,
  `commonDampingDensity_eq_oscillatoryDamped`, `minimalMEOrder_commonDampingDensity_le`,
  `minimalMEOrder_commonDampingDensity_eq`.
* `\label{eq:Wexpansion}`, `\label{eq:fexpanded}` — `fejerFourierCoeff`, `discreteConv`,
  `iterConv`, `pfConvCoeff`, `poweredFejerKernel_eq_cosine_sum`,
  `pfDensity_eq_oscillatoryDamped`.
* `\label{prop:order}` — `isMatrixExpDensity_pfDensity`, `isMatrixExp_pfDensity`,
  `minimalMEOrder_pfDensity`.
* `\label{eq:JS0}`, `\label{eq:JS1}`, `\label{eq:JS2}` — `pfBasisJ`, `pfBasisS`,
  `pfBasisJ_eq_integral`, `pfBasisS_eq_integral`.
* `\label{thm:moments}` — `pfMomentSum`, `pfMomentSum_zero_pos`,
  `pfNormConst_eq_inv_pfMomentSum`, `integral_id_pfMeasure_eq_momentSum`,
  `integral_sq_pfMeasure_eq_momentSum`, `pfMomentSum_one_pos`, `scv_pfMeasure_eq_momentSum`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2604_26304

/-! ### 1. Common-Damping Framework -/

/-- Real trigonometric polynomial of degree `L`:
`G(θ) = a 0 + ∑ l ∈ Icc 1 L, (a l * cos (l * θ) + b l * sin (l * θ))`. -/
noncomputable def trigPoly (L : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + ∑ l ∈ Finset.Icc 1 L, (a l * Real.cos ((l : ℝ) * θ) + b l * Real.sin ((l : ℝ) * θ))

/-- Definitional unfolding of `trigPoly`. -/
theorem trigPoly_def (L : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly L a b θ =
      a 0 + ∑ l ∈ Finset.Icc 1 L, (a l * Real.cos ((l : ℝ) * θ) + b l * Real.sin ((l : ℝ) * θ)) :=
  rfl

/-- Common-damping oscillatory density candidate
`f(t) = 1_{t ≥ 0} * C * exp(-t) * G(ω * t + φ)` of trigonometric degree `L`. -/
noncomputable def commonDampingDensity (L : ℕ) (ω φ C : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then C * Real.exp (-t) * trigPoly L a b (ω * t + φ) else 0

/-- Definitional unfolding of `commonDampingDensity`. -/
theorem commonDampingDensity_def (L : ℕ) (ω φ C : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    commonDampingDensity L ω φ C a b t =
      if 0 ≤ t then C * Real.exp (-t) * trigPoly L a b (ω * t + φ) else 0 := rfl

/-- Evaluation of `commonDampingDensity` at nonnegative times. -/
@[simp] theorem commonDampingDensity_of_nonneg (L : ℕ) (ω φ C : ℝ) (a b : ℕ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    commonDampingDensity L ω φ C a b t = C * Real.exp (-t) * trigPoly L a b (ω * t + φ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `commonDampingDensity` at negative times. -/
@[simp] theorem commonDampingDensity_of_neg (L : ℕ) (ω φ C : ℝ) (a b : ℕ → ℝ) {t : ℝ}
    (ht : t < 0) :
    commonDampingDensity L ω φ C a b t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

/-- Phase-shift expansion identifying `commonDampingDensity L ω φ C a b` with
`ProbabilityTheory.oscillatoryDamped L ω c₀ c d` under rotated Fourier coefficients. -/
theorem commonDampingDensity_eq_oscillatoryDamped (L : ℕ) (ω φ C : ℝ) (a b : ℕ → ℝ) :
    commonDampingDensity L ω φ C a b =
      ProbabilityTheory.oscillatoryDamped L ω (C * a 0)
        (fun l ↦ C * (a l * Real.cos ((l : ℝ) * φ) + b l * Real.sin ((l : ℝ) * φ)))
        (fun l ↦ C * (-a l * Real.sin ((l : ℝ) * φ) + b l * Real.cos ((l : ℝ) * φ))) := by
  ext t
  rw [commonDampingDensity_def, ProbabilityTheory.oscillatoryDamped_def]
  split_ifs with ht
  · rw [trigPoly_def]
    have hterm : ∀ l : ℕ,
        C * (a l * Real.cos ((l : ℝ) * (ω * t + φ)) + b l * Real.sin ((l : ℝ) * (ω * t + φ))) =
          C * (a l * Real.cos ((l : ℝ) * φ) + b l * Real.sin ((l : ℝ) * φ)) *
            Real.cos ((l : ℝ) * ω * t) +
          C * (-a l * Real.sin ((l : ℝ) * φ) + b l * Real.cos ((l : ℝ) * φ)) *
            Real.sin ((l : ℝ) * ω * t) := by
      intro l
      have harg : (l : ℝ) * (ω * t + φ) = (l : ℝ) * ω * t + (l : ℝ) * φ := by ring
      rw [harg, Real.cos_add, Real.sin_add]
      ring
    calc
      C * Real.exp (-t) *
          (a 0 + ∑ l ∈ Finset.Icc 1 L,
            (a l * Real.cos ((l : ℝ) * (ω * t + φ)) + b l * Real.sin ((l : ℝ) * (ω * t + φ))))
        = Real.exp (-t) *
            (C * a 0 + ∑ l ∈ Finset.Icc 1 L,
              C * (a l * Real.cos ((l : ℝ) * (ω * t + φ)) +
                b l * Real.sin ((l : ℝ) * (ω * t + φ)))) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
      _ = Real.exp (-t) *
            (C * a 0 + ∑ l ∈ Finset.Icc 1 L,
              (C * (a l * Real.cos ((l : ℝ) * φ) + b l * Real.sin ((l : ℝ) * φ)) *
                Real.cos ((l : ℝ) * ω * t) +
              C * (-a l * Real.sin ((l : ℝ) * φ) + b l * Real.cos ((l : ℝ) * φ)) *
                Real.sin ((l : ℝ) * ω * t))) := by
          simp_rw [hterm]
  · rfl

/-- Any valid probability density in the common-damping framework of trigonometric degree `L` has
minimal matrix-exponential order at most `2 * L + 1`. -/
theorem minimalMEOrder_commonDampingDensity_le (L : ℕ) (ω φ C : ℝ) (a b : ℕ → ℝ)
    (h_nonneg : ∀ t ≥ 0, 0 ≤ commonDampingDensity L ω φ C a b t)
    (h_int : (∫ t in Ioi (0 : ℝ), commonDampingDensity L ω φ C a b t) = 1) :
    ProbabilityTheory.minimalMEOrder (commonDampingDensity L ω φ C a b) ≤ 2 * L + 1 := by
  rw [commonDampingDensity_eq_oscillatoryDamped] at h_nonneg h_int ⊢
  exact ProbabilityTheory.minimalMEOrder_oscillatoryDamped_le L ω _ _ _ h_nonneg h_int

/-- Exact minimal matrix-exponential order `2 * L + 1` for a non-degenerate common-damping
probability density with `ω > 0`, `C > 0`, `a 0 ≠ 0`, and `(a l, b l) ≠ (0, 0)` for all
`1 ≤ l ≤ L`. -/
theorem minimalMEOrder_commonDampingDensity_eq (L : ℕ) {ω φ C : ℝ} {a b : ℕ → ℝ}
    (hω : 0 < ω) (hC : 0 < C) (ha₀ : a 0 ≠ 0)
    (hab : ∀ l ∈ Finset.Icc 1 L, a l ≠ 0 ∨ b l ≠ 0)
    (h_nonneg : ∀ t ≥ 0, 0 ≤ commonDampingDensity L ω φ C a b t)
    (h_int : (∫ t in Ioi (0 : ℝ), commonDampingDensity L ω φ C a b t) = 1) :
    ProbabilityTheory.minimalMEOrder (commonDampingDensity L ω φ C a b) = 2 * L + 1 := by
  rw [commonDampingDensity_eq_oscillatoryDamped] at h_nonneg h_int ⊢
  refine ProbabilityTheory.minimalMEOrder_oscillatoryDamped_eq L hω
    (mul_ne_zero hC.ne' ha₀) (fun l hl ↦ ?_) h_nonneg h_int
  by_contra hboth
  push Not at hboth
  obtain ⟨hc0, hd0⟩ := hboth
  have hu : a l * Real.cos ((l : ℝ) * φ) + b l * Real.sin ((l : ℝ) * φ) = 0 :=
    (mul_eq_zero.mp hc0).resolve_left hC.ne'
  have hv : -a l * Real.sin ((l : ℝ) * φ) + b l * Real.cos ((l : ℝ) * φ) = 0 :=
    (mul_eq_zero.mp hd0).resolve_left hC.ne'
  have hcos_sin := Real.cos_sq_add_sin_sq ((l : ℝ) * φ)
  have ha0 : a l = 0 := by
    linear_combination Real.cos ((l : ℝ) * φ) * hu -
      Real.sin ((l : ℝ) * φ) * hv - a l * hcos_sin
  have hb0 : b l = 0 := by
    linear_combination Real.sin ((l : ℝ) * φ) * hu +
      Real.cos ((l : ℝ) * φ) * hv - b l * hcos_sin
  rcases hab l hl with ha | hb
  · exact ha ha0
  · exact hb hb0

/-! ### 2. Fourier Coefficients and Iterative Discrete Convolution -/

/-- Two-sided Fourier coefficient `γ_{k,m} = max(0, 1 - |k| / m)` of the order-`m` Fejér
kernel for `k ∈ ℤ`. -/
noncomputable def fejerFourierCoeff (m : ℕ) (k : ℤ) : ℝ :=
  if |k| < (m : ℤ) then 1 - (|k| : ℝ) / (m : ℝ) else 0

/-- Definitional unfolding of `fejerFourierCoeff`. -/
theorem fejerFourierCoeff_def (m : ℕ) (k : ℤ) :
    fejerFourierCoeff m k = if |k| < (m : ℤ) then 1 - (|k| : ℝ) / (m : ℝ) else 0 := rfl

/-- Evenness `fejerFourierCoeff m (-k) = fejerFourierCoeff m k`. -/
@[simp, grind =] theorem fejerFourierCoeff_neg (m : ℕ) (k : ℤ) :
    fejerFourierCoeff m (-k) = fejerFourierCoeff m k := by
  simp [fejerFourierCoeff]

/-- Value `fejerFourierCoeff m 0 = 1` for `1 ≤ m`. -/
@[simp] theorem fejerFourierCoeff_zero {m : ℕ} (hm : 1 ≤ m) :
    fejerFourierCoeff m 0 = 1 := by
  have hm_ne : m ≠ 0 := by omega
  simp [fejerFourierCoeff, hm_ne]

/-- Strict positivity `0 < fejerFourierCoeff m k` for `|k| < m`. -/
theorem fejerFourierCoeff_pos {m : ℕ} {k : ℤ} (hk : |k| < (m : ℤ)) :
    0 < fejerFourierCoeff m k := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := lt_of_le_of_lt (abs_nonneg k) hk
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hk_rlt : |(k : ℝ)| < (m : ℝ) := by exact_mod_cast hk
  rw [fejerFourierCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), sub_pos,
    div_lt_one hm_rpos]
  exact hk_rlt

/-- Nonnegativity `0 ≤ fejerFourierCoeff m k`. -/
theorem fejerFourierCoeff_nonneg (m : ℕ) (k : ℤ) : 0 ≤ fejerFourierCoeff m k := by
  by_cases hk : |k| < (m : ℤ)
  · exact (fejerFourierCoeff_pos hk).le
  · rw [fejerFourierCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Vanishing `fejerFourierCoeff m k = 0` for `m ≤ |k|`. -/
theorem fejerFourierCoeff_eq_zero_of_le {m : ℕ} {k : ℤ} (hk : (m : ℤ) ≤ |k|) :
    fejerFourierCoeff m k = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)

/-- Truncated discrete convolution `(f *_{[-R, R]} g)(k) = ∑ j ∈ Icc (-R) R, f j * g (k - j)` on
`ℤ`. -/
noncomputable def discreteConv (f g : ℤ → ℝ) (R : ℤ) (k : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc (-R) R, f j * g (k - j)

/-- Definitional unfolding of `discreteConv`. -/
theorem discreteConv_def (f g : ℤ → ℝ) (R : ℤ) (k : ℤ) :
    discreteConv f g R k = ∑ j ∈ Finset.Icc (-R) R, f j * g (k - j) := rfl

/-- Iterative `r`-fold discrete convolution of the order-`m` Fejér Fourier sequence
`fejerFourierCoeff m` on `ℤ`, starting from the Kronecker delta at `0`. -/
noncomputable def iterConv (m : ℕ) : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k => discreteConv (fejerFourierCoeff m) (iterConv m r) (m : ℤ) k

/-- Definitional unfolding of `iterConv` at `r = 0`. -/
theorem iterConv_zero (m : ℕ) (k : ℤ) :
    iterConv m 0 k = if k = 0 then 1 else 0 := rfl

/-- Definitional unfolding of `iterConv` at `r + 1`. -/
theorem iterConv_succ (m r : ℕ) (k : ℤ) :
    iterConv m (r + 1) k = discreteConv (fejerFourierCoeff m) (iterConv m r) (m : ℤ) k := rfl

/-- Sum form of `iterConv` at `r + 1`. -/
theorem iterConv_succ_sum (m r : ℕ) (k : ℤ) :
    iterConv m (r + 1) k =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), fejerFourierCoeff m j * iterConv m r (k - j) := rfl

/-- Fourier cosine coefficient `B_{k,m}` of the powered Fejér kernel `W_m = Φ_m^{r_m}`. -/
noncomputable def pfConvCoeff (m : ℕ) (k : ℤ) : ℝ :=
  iterConv m (pfPower m) k

/-- Definitional unfolding of `pfConvCoeff`. -/
theorem pfConvCoeff_def (m : ℕ) (k : ℤ) :
    pfConvCoeff m k = iterConv m (pfPower m) k := rfl

private lemma sum_Icc_odd_eq_zero (R : ℤ) {h : ℤ → ℝ} (hodd : ∀ k : ℤ, h (-k) = -h k) :
    ∑ k ∈ Finset.Icc (-R) R, h k = 0 := by
  have hsymm : ∑ k ∈ Finset.Icc (-R) R, h k = ∑ k ∈ Finset.Icc (-R) R, h (-k) := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk; refine ⟨-k, ?_, neg_neg k⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k _; rw [neg_neg]
  simp_rw [hodd, Finset.sum_neg_distrib] at hsymm
  linarith

/-- Two-sided Fourier cosine expansion of `fejerKernel m` for `1 ≤ m`. -/
theorem fejerKernel_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    fejerKernel m θ =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), fejerFourierCoeff m k * Real.cos ((k : ℝ) * θ) := by
  let Spos : Finset ℤ := Finset.Ico 1 (m : ℤ)
  let Sneg : Finset ℤ := Finset.Ioc (-(m : ℤ)) (-1)
  let Sbdry : Finset ℤ := {-(m : ℤ), (m : ℤ)}
  have hdisj1 : Disjoint {0} Spos := by
    rw [Finset.disjoint_singleton_left]; simp [Spos]
  have hdisj2 : Disjoint ({0} ∪ Spos) Sneg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico,
      Finset.mem_Ioc] at hk1 hk2
    omega
  have hdisj3 : Disjoint ({0} ∪ Spos ∪ Sneg) Sbdry := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Spos, Sneg, Sbdry, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico,
      Finset.mem_Ioc, Finset.mem_insert] at hk1 hk2
    omega
  have hpart : Finset.Icc (-(m : ℤ)) (m : ℤ) = {0} ∪ Spos ∪ Sneg ∪ Sbdry := by
    ext k
    simp only [Spos, Sneg, Sbdry, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hpart, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_singleton]
  have h0 : fejerFourierCoeff m 0 * Real.cos (((0 : ℤ) : ℝ) * θ) = 1 := by
    simp [fejerFourierCoeff_zero hm]
  have hbdry : ∑ k ∈ Sbdry, fejerFourierCoeff m k * Real.cos ((k : ℝ) * θ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Sbdry, Finset.mem_insert, Finset.mem_singleton] at hk
    have habs : |k| = (m : ℤ) := by
      rcases hk with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) m)]
    rw [fejerFourierCoeff_eq_zero_of_le (le_of_eq habs.symm), zero_mul]
  have hneg :
      ∑ k ∈ Sneg, fejerFourierCoeff m k * Real.cos ((k : ℝ) * θ) =
        ∑ k ∈ Spos, fejerFourierCoeff m k * Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Sneg, Spos, Finset.mem_Ioc, Finset.mem_Ico] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [Spos, Sneg, Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢
      omega
    · intro k _
      push_cast
      rw [fejerFourierCoeff_neg, neg_mul, Real.cos_neg]
  have hpos :
      ∑ k ∈ Spos, fejerFourierCoeff m k * Real.cos ((k : ℝ) * θ) =
        ∑ l ∈ Finset.Ico 1 m, (1 - (l : ℝ) / (m : ℝ)) * Real.cos ((l : ℝ) * θ) := by
    symm
    refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
    · intro l hl; simp only [Spos, Finset.mem_Ico] at hl ⊢; omega
    · intro _ _ _ _ h; exact Nat.cast_injective h
    · intro k hk
      simp only [Spos, Finset.mem_Ico] at hk
      exact ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      simp only [Finset.mem_Ico] at hl
      have hlt : |(l : ℤ)| < (m : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) l)]
        exact_mod_cast hl.2
      rw [fejerFourierCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg l)]
  rw [h0, hbdry, hneg, hpos, add_zero, add_assoc, ← two_mul, fejerKernel_def]

/-- Vanishing of the odd sine sum of `fejerFourierCoeff m` on `[-m, m]`. -/
theorem sum_fejerFourierCoeff_mul_sin (m : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), fejerFourierCoeff m k * Real.sin ((k : ℝ) * θ) = 0 := by
  refine sum_Icc_odd_eq_zero (m : ℤ) fun k ↦ ?_
  push_cast
  rw [fejerFourierCoeff_neg, neg_mul, Real.sin_neg, mul_neg]

private lemma sum_Icc_cexp_eq_ofReal_sum_cos {R : ℤ} {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k)
    (θ : ℝ) :
    (∑ k ∈ Finset.Icc (-R) R, (f k : ℂ) * Complex.exp ((k : ℤ) * ((θ : ℂ) * Complex.I))) =
      ((∑ k ∈ Finset.Icc (-R) R, f k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  have hterm : ∀ k : ℤ,
      (f k : ℂ) * Complex.exp ((k : ℤ) * ((θ : ℂ) * Complex.I)) =
        ((f k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
          ((f k * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    intro k
    have harg : (k : ℤ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hodd : ∑ k ∈ Finset.Icc (-R) R, f k * Real.sin ((k : ℝ) * θ) = 0 := by
    refine sum_Icc_odd_eq_zero R fun k ↦ ?_
    push_cast
    rw [heven k, neg_mul, Real.sin_neg, mul_neg]
  rw [hodd, Complex.ofReal_zero, zero_mul, add_zero]

private lemma sum_Icc_cos_mul_sum_Icc_cos {M N : ℤ} {f g : ℤ → ℝ}
    (hf_even : ∀ j : ℤ, f (-j) = f j) (hg_even : ∀ i : ℤ, g (-i) = g i)
    (hg_supp : ∀ i : ℤ, N < |i| → g i = 0) (θ : ℝ) :
    (∑ j ∈ Finset.Icc (-M) M, f j * Real.cos ((j : ℝ) * θ)) *
      (∑ i ∈ Finset.Icc (-N) N, g i * Real.cos ((i : ℝ) * θ)) =
    ∑ k ∈ Finset.Icc (-(M + N)) (M + N), discreteConv f g M k * Real.cos ((k : ℝ) * θ) := by
  have hconv_even : ∀ k : ℤ, discreteConv f g M (-k) = discreteConv f g M k := by
    intro k
    dsimp [discreteConv]
    refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ hab; omega
    · intro j hj; refine ⟨-j, ?_, neg_neg j⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j _
      rw [← hf_even j, show -k - j = -(k - -j) by ring, hg_even (k - -j)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← sum_Icc_cexp_eq_ofReal_sum_cos hf_even,
    ← sum_Icc_cexp_eq_ofReal_sum_cos hg_even, ← sum_Icc_cexp_eq_ofReal_sum_cos hconv_even]
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  simp_rw [Complex.exp_int_mul]
  change (∑ j ∈ Finset.Icc (-M) M, (f j : ℂ) * z ^ j) *
      (∑ i ∈ Finset.Icc (-N) N, (g i : ℂ) * z ^ i) =
    ∑ k ∈ Finset.Icc (-(M + N)) (M + N), (discreteConv f g M k : ℂ) * z ^ k
  simp_rw [discreteConv_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hshift :
      (∑ i ∈ Finset.Icc (-N) N, ((f j : ℂ) * z ^ j) * ((g i : ℂ) * z ^ i)) =
        ∑ k ∈ Finset.Icc (j - N) (j + N), (f j : ℂ) * (g (k - j) : ℂ) * z ^ k := by
    refine Finset.sum_nbij (fun i ↦ j + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro i _
      have hk_eq : j + i - j = i := by omega
      rw [hk_eq, zpow_add₀ hz j i]
      ring
  rw [hshift]
  refine Finset.sum_subset ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk hnot
    simp only [Finset.mem_Icc] at hk hnot
    have hgt : N < |k - j| := by rw [lt_abs]; omega
    rw [hg_supp (k - j) hgt, Complex.ofReal_zero, mul_zero, zero_mul]

/-- Evenness `iterConv m r (-k) = iterConv m r k` for all `m, r` and `k ∈ ℤ`. -/
theorem iterConv_even (m r : ℕ) (k : ℤ) : iterConv m r (-k) = iterConv m r k := by
  induction r generalizing k with
  | zero =>
    simp [iterConv_zero]
  | succ r ih =>
    rw [iterConv_succ_sum, iterConv_succ_sum]
    refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ hab; omega
    · intro j hj; refine ⟨-j, ?_, neg_neg j⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j _
      rw [← fejerFourierCoeff_neg m j, show -k - j = -(k - -j) by ring, ih (k - -j)]

/-- Nonnegativity `0 ≤ iterConv m r k` for all `m, r` and `k ∈ ℤ`. -/
theorem iterConv_nonneg (m r : ℕ) (k : ℤ) : 0 ≤ iterConv m r k := by
  induction r generalizing k with
  | zero =>
    rw [iterConv_zero]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [iterConv_succ_sum]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (fejerFourierCoeff_nonneg m j) (ih (k - j))

/-- Support bound: `iterConv m r k = 0` whenever `r * (m - 1) < |k|` (for `1 ≤ m`). -/
theorem iterConv_eq_zero_of_gt {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {k : ℤ}
    (hk : ((r * (m - 1) : ℕ) : ℤ) < |k|) :
    iterConv m r k = 0 := by
  induction r generalizing k with
  | zero =>
    simp only [zero_mul, Nat.cast_zero] at hk
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      change (0 : ℤ) < 0 at hk
      exact lt_irrefl 0 hk
    rw [iterConv_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
  | succ r ih =>
    rw [iterConv_succ_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (m : ℤ) ≤ |j|
    · rw [fejerFourierCoeff_eq_zero_of_le hj, zero_mul]
    · push Not at hj
      have hj_le : |j| ≤ ((m - 1 : ℕ) : ℤ) := by omega
      have hkj_gt : ((r * (m - 1) : ℕ) : ℤ) < |k - j| := by
        have hstep : ((r + 1) * (m - 1) : ℕ) = r * (m - 1) + (m - 1) := by ring
        have hcast : (((r + 1) * (m - 1) : ℕ) : ℤ) =
            ((r * (m - 1) : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) := by exact_mod_cast hstep
        rw [abs_le] at hj_le
        rw [lt_abs] at hk ⊢
        omega
      rw [ih hkj_gt, mul_zero]

/-- Strict positivity `0 < iterConv m r k` on the full support `|k| ≤ r * (m - 1)` when `2 ≤ m`
and `1 ≤ r`. -/
theorem iterConv_pos {m : ℕ} (hm : 2 ≤ m) {r : ℕ} (hr : 1 ≤ r) {k : ℤ}
    (hk : |k| ≤ ((r * (m - 1) : ℕ) : ℤ)) :
    0 < iterConv m r k := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction r' generalizing k with
  | zero =>
    rw [iterConv_succ_sum]
    rw [Nat.succ_eq_add_one, zero_add, one_mul] at hk
    have hk_lt : |k| < (m : ℤ) := by omega
    have hk_mem : k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      rw [abs_le] at hk
      rw [Finset.mem_Icc]; omega
    have hterm_pos : 0 < fejerFourierCoeff m k * iterConv m 0 (k - k) := by
      rw [sub_self, iterConv_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      exact fejerFourierCoeff_pos hk_lt
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (fejerFourierCoeff_nonneg m j) (iterConv_nonneg m 0 (k - j))) hk_mem)
  | succ r' ih =>
    rw [iterConv_succ_sum]
    let d : ℤ := ((m - 1 : ℕ) : ℤ)
    let j₀ : ℤ := if 0 ≤ k then min k d else max k (-d)
    have hd_nonneg : 0 ≤ d := Nat.cast_nonneg (m - 1)
    have hj₀_abs : |j₀| ≤ d := by
      rw [abs_le]
      by_cases h0 : 0 ≤ k
      · simp only [j₀, h0, ↓reduceIte, le_min_iff, min_le_iff]; omega
      · simp only [j₀, h0, ↓reduceIte, le_max_iff, max_le_iff]; omega
    have hj₀_lt : |j₀| < (m : ℤ) := by dsimp [d] at hj₀_abs; omega
    have hj₀_mem : j₀ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      rw [abs_le] at hj₀_abs
      rw [Finset.mem_Icc]; dsimp [d] at hj₀_abs; omega
    have hkj₀_le : |k - j₀| ≤ (((r' + 1) * (m - 1) : ℕ) : ℤ) := by
      have hstep : ((r' + 1 + 1) * (m - 1) : ℕ) = (r' + 1) * (m - 1) + (m - 1) := by ring
      have hcast : (((r' + 1 + 1) * (m - 1) : ℕ) : ℤ) =
          (((r' + 1) * (m - 1) : ℕ) : ℤ) + d := by dsimp [d]; exact_mod_cast hstep
      have hcast' : (((r' + 1) * (m - 1) : ℕ) : ℤ) = ((r' : ℤ) + 1) * d := by dsimp [d]
      rw [abs_le] at hk ⊢
      rw [hcast, hcast'] at hk
      rw [hcast']
      rcases le_or_gt 0 k with h0 | h0
      · have hj₀_eq : j₀ = min k d := ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)
        rw [hj₀_eq]
        by_cases hkd : k ≤ d
        · rw [min_eq_left hkd]; omega
        · rw [min_eq_right (le_of_not_ge hkd)]; omega
      · have hj₀_eq : j₀ = max k (-d) := ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h0))
        rw [hj₀_eq]
        by_cases hkd : -d ≤ k
        · rw [max_eq_left hkd]; omega
        · rw [max_eq_right (le_of_not_ge hkd)]; omega
    have hterm_pos : 0 < fejerFourierCoeff m j₀ * iterConv m (r' + 1) (k - j₀) :=
      mul_pos (fejerFourierCoeff_pos hj₀_lt) (ih (by omega) hkj₀_le)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (fejerFourierCoeff_nonneg m j) (iterConv_nonneg m (r' + 1) (k - j)))
      hj₀_mem)

/-- Cosine expansion of `(fejerKernel m θ) ^ r` via `iterConv m r` for `1 ≤ m`. -/
theorem fejerKernel_pow_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (θ : ℝ) :
    (fejerKernel m θ) ^ r =
      ∑ k ∈ Finset.Icc (-((r * m : ℕ) : ℤ)) ((r * m : ℕ) : ℤ),
        iterConv m r k * Real.cos ((k : ℝ) * θ) := by
  induction r with
  | zero =>
    simp [iterConv_zero]
  | succ r ih =>
    have hexp : (fejerKernel m θ) ^ (r + 1) = fejerKernel m θ * (fejerKernel m θ) ^ r := by
      rw [pow_succ']
    rw [hexp, ih, fejerKernel_eq_sum_Icc hm θ]
    have hsupp : ∀ i : ℤ, ((r * m : ℕ) : ℤ) < |i| → iterConv m r i = 0 := by
      intro i hi
      refine iterConv_eq_zero_of_gt hm r ?_
      have hle : r * (m - 1) ≤ r * m := Nat.mul_le_mul_left r (Nat.sub_le m 1)
      have hcast : ((r * (m - 1) : ℕ) : ℤ) ≤ ((r * m : ℕ) : ℤ) := by exact_mod_cast hle
      omega
    rw [sum_Icc_cos_mul_sum_Icc_cos
      (fejerFourierCoeff_neg m) (iterConv_even m r) hsupp θ]
    have hMN : (m : ℤ) + ((r * m : ℕ) : ℤ) = (((r + 1) * m : ℕ) : ℤ) := by
      push_cast; ring
    rw [hMN]
    rfl

/-- Evenness `pfConvCoeff m (-k) = pfConvCoeff m k`. -/
@[simp, grind =] theorem pfConvCoeff_neg (m : ℕ) (k : ℤ) :
    pfConvCoeff m (-k) = pfConvCoeff m k :=
  iterConv_even m (pfPower m) k

/-- Nonnegativity `0 ≤ pfConvCoeff m k`. -/
theorem pfConvCoeff_nonneg (m : ℕ) (k : ℤ) : 0 ≤ pfConvCoeff m k :=
  iterConv_nonneg m (pfPower m) k

/-- Support bound: `pfConvCoeff m k = 0` for `pfDegree m < |k|` (when `1 ≤ m`). -/
theorem pfConvCoeff_eq_zero_of_gt {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk : (pfDegree m : ℤ) < |k|) :
    pfConvCoeff m k = 0 :=
  iterConv_eq_zero_of_gt hm (pfPower m) hk

/-- Strict positivity `0 < pfConvCoeff m k` for all `|k| ≤ pfDegree m` when `2 ≤ m`. -/
theorem pfConvCoeff_pos {m : ℕ} (hm : 2 ≤ m) {k : ℤ} (hk : |k| ≤ (pfDegree m : ℤ)) :
    0 < pfConvCoeff m k :=
  iterConv_pos hm (one_le_pfPower hm) hk

/-- Strict positivity `0 < pfConvCoeff m 0` for `2 ≤ m`. -/
theorem pfConvCoeff_zero_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pfConvCoeff m 0 :=
  pfConvCoeff_pos hm (by simp)

/-- Cosine expansion of the powered Fejér kernel `W_m(θ)` for `2 ≤ m`:
`W_m(θ) = B_{0,m} + 2 ∑_{l=1}^{L_m} B_{l,m} cos(l θ)`. -/
theorem poweredFejerKernel_eq_cosine_sum {m : ℕ} (hm : 2 ≤ m) (θ : ℝ) :
    poweredFejerKernel m θ =
      pfConvCoeff m 0 +
        2 * ∑ l ∈ Finset.Icc 1 (pfDegree m), pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * θ) := by
  rw [poweredFejerKernel_def, fejerKernel_pow_eq_sum_Icc (by omega : 1 ≤ m) (pfPower m) θ]
  let L : ℕ := pfDegree m
  have hdeg_le : L ≤ pfPower m * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
  have htrim :
      (∑ k ∈ Finset.Icc (-((pfPower m * m : ℕ) : ℤ)) ((pfPower m * m : ℕ) : ℤ),
        pfConvCoeff m k * Real.cos ((k : ℝ) * θ)) =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), pfConvCoeff m k * Real.cos ((k : ℝ) * θ) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk hnot
      simp only [Finset.mem_Icc] at hk hnot
      have hgt : (L : ℤ) < |k| := by rw [lt_abs]; omega
      rw [pfConvCoeff_eq_zero_of_gt (by omega : 1 ≤ m) hgt, zero_mul]
  change (∑ k ∈ Finset.Icc (-((pfPower m * m : ℕ) : ℤ)) ((pfPower m * m : ℕ) : ℤ),
    pfConvCoeff m k * Real.cos ((k : ℝ) * θ)) = _
  rw [htrim]
  let Spos : Finset ℤ := Finset.Icc 1 (L : ℤ)
  let Sneg : Finset ℤ := Finset.Icc (-(L : ℤ)) (-1)
  have hdisj1 : Disjoint {0} Spos := by
    rw [Finset.disjoint_singleton_left]; simp [Spos]
  have hdisj2 : Disjoint ({0} ∪ Spos) Sneg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
    omega
  have hpart : Finset.Icc (-(L : ℤ)) (L : ℤ) = {0} ∪ Spos ∪ Sneg := by
    ext k
    simp only [Spos, Sneg, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have h0 : pfConvCoeff m 0 * Real.cos (((0 : ℤ) : ℝ) * θ) = pfConvCoeff m 0 := by simp
  have hneg :
      ∑ k ∈ Sneg, pfConvCoeff m k * Real.cos ((k : ℝ) * θ) =
        ∑ k ∈ Spos, pfConvCoeff m k * Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Sneg, Spos, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [Spos, Sneg, Finset.mem_Icc] at hk ⊢
      omega
    · intro k _
      push_cast
      rw [pfConvCoeff_neg, neg_mul, Real.cos_neg]
  have hpos :
      ∑ k ∈ Spos, pfConvCoeff m k * Real.cos ((k : ℝ) * θ) =
        ∑ l ∈ Finset.Icc 1 L, pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * θ) := by
    symm
    refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
    · intro l hl; simp only [Spos, Finset.mem_Icc] at hl ⊢; omega
    · intro _ _ _ _ h; exact Nat.cast_injective h
    · intro k hk
      simp only [Spos, Finset.mem_Icc] at hk
      exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l _; rw [Int.cast_natCast]
  rw [h0, hneg, hpos, add_assoc, ← two_mul]

/-- Common-damping representation of `pfDensity m` for `2 ≤ m`. -/
theorem pfDensity_eq_commonDampingDensity {m : ℕ} (hm : 2 ≤ m) :
    pfDensity m =
      commonDampingDensity (pfDegree m) (pfFreq m) (-pfFreq m) (pfNormConst m)
        (fun l ↦ if l = 0 then pfConvCoeff m 0 else 2 * pfConvCoeff m (l : ℤ))
        (fun _ ↦ 0) := by
  ext t
  rw [pfDensity_def, commonDampingDensity_def]
  split_ifs with ht
  · rw [pfDensityUnnorm_def, trigPoly_def, poweredFejerKernel_eq_cosine_sum hm]
    simp only [↓reduceIte, zero_mul, add_zero]
    have hsum :
        (∑ l ∈ Finset.Icc 1 (pfDegree m),
          (if l = 0 then pfConvCoeff m 0 else 2 * pfConvCoeff m (l : ℤ)) *
            Real.cos ((l : ℝ) * (pfFreq m * t + -pfFreq m))) =
        2 * ∑ l ∈ Finset.Icc 1 (pfDegree m),
          pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * (pfFreq m * (t - 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_Icc] at hl
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : l ≠ 0))]
      have harg : (l : ℝ) * (pfFreq m * t + -pfFreq m) = (l : ℝ) * (pfFreq m * (t - 1)) := by
        ring
      rw [harg]
      ring
    rw [hsum]
    ring
  · rfl

/-- Expanded damped cosine-sine representation of `pfDensity m` for `2 ≤ m`. -/
theorem pfDensity_eq_oscillatoryDamped {m : ℕ} (hm : 2 ≤ m) :
    pfDensity m =
      ProbabilityTheory.oscillatoryDamped (pfDegree m) (pfFreq m)
        (pfNormConst m * pfConvCoeff m 0)
        (fun l ↦ 2 * pfNormConst m * pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * pfFreq m))
        (fun l ↦ 2 * pfNormConst m * pfConvCoeff m (l : ℤ) * Real.sin ((l : ℝ) * pfFreq m)) := by
  ext t
  rw [pfDensity_eq_commonDampingDensity hm, commonDampingDensity_eq_oscillatoryDamped,
    ProbabilityTheory.oscillatoryDamped_def, ProbabilityTheory.oscillatoryDamped_def]
  by_cases ht : 0 ≤ t
  · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ↓reduceIte, zero_mul, add_zero,
      mul_neg, Real.cos_neg, Real.sin_neg, neg_mul, neg_neg]
    congr 2
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_Icc] at hl
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : l ≠ 0))]
    ring
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]

/-! ### 3. Minimal Matrix-Exponential Order of the PF-CME Density -/

/-- For every `m ≥ 2`, `pfDensity m` is a matrix-exponential probability density of order
`pfOrder m = 2 * pfDegree m + 1`. -/
theorem isMatrixExpDensity_pfDensity {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.IsMatrixExpDensity (pfDensity m) (pfOrder m) := by
  rw [pfOrder_def, pfDensity_eq_oscillatoryDamped hm]
  refine ⟨fun t ↦ ?_, ?_, ProbabilityTheory.oscillatoryDampedRep (pfDegree m) (pfFreq m) _ _ _,
    ProbabilityTheory.density_oscillatoryDampedRep (pfDegree m) (pfFreq m) _ _ _⟩
  · by_cases ht : 0 ≤ t
    · rw [← pfDensity_eq_oscillatoryDamped hm]
      exact pfDensity_nonneg (by omega : 1 ≤ m) t
    · rw [ProbabilityTheory.oscillatoryDamped_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  · rw [← pfDensity_eq_oscillatoryDamped hm]
    exact integral_pfDensity_Ioi (by omega : 1 ≤ m)

/-- For every `m ≥ 2`, `pfDensity m` belongs to the matrix-exponential class. -/
theorem isMatrixExp_pfDensity {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.IsMatrixExp (pfDensity m) :=
  ⟨pfOrder m, isMatrixExpDensity_pfDensity hm⟩

/-- For every `m ≥ 2`, the minimal matrix-exponential order of `pfDensity m` equals
`pfOrder m = 2 * pfDegree m + 1`. -/
theorem minimalMEOrder_pfDensity {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.minimalMEOrder (pfDensity m) = pfOrder m := by
  have hnonneg : ∀ t ≥ 0, 0 ≤ commonDampingDensity (pfDegree m) (pfFreq m) (-pfFreq m)
      (pfNormConst m) (fun l ↦ if l = 0 then pfConvCoeff m 0 else 2 * pfConvCoeff m (l : ℤ))
      (fun _ ↦ 0) t := by
    intro t _
    rw [← pfDensity_eq_commonDampingDensity hm]
    exact pfDensity_nonneg (by omega : 1 ≤ m) t
  have hint : (∫ t in Ioi (0 : ℝ), commonDampingDensity (pfDegree m) (pfFreq m) (-pfFreq m)
      (pfNormConst m) (fun l ↦ if l = 0 then pfConvCoeff m 0 else 2 * pfConvCoeff m (l : ℤ))
      (fun _ ↦ 0) t) = 1 := by
    rw [← pfDensity_eq_commonDampingDensity hm]
    exact integral_pfDensity_Ioi (by omega : 1 ≤ m)
  rw [pfDensity_eq_commonDampingDensity hm, pfOrder_def]
  refine minimalMEOrder_commonDampingDensity_eq (pfDegree m) (pfFreq_pos hm)
    (pfNormConst_pos (by omega : 1 ≤ m)) ?_ ?_ hnonneg hint
  · simp [(pfConvCoeff_zero_pos hm).ne']
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    left
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : l ≠ 0))]
    have habs_l : |(l : ℤ)| ≤ (pfDegree m : ℤ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) l)]
      exact_mod_cast hl.2
    have hpos : 0 < pfConvCoeff m (l : ℤ) := pfConvCoeff_pos hm habs_l
    positivity

/-! ### 4. Basis Integrals, Exact Moments, and SCV -/

/-- Damped cosine basis moment `J_k(a) = ∫_0^∞ t^k exp(-t) cos(a t) dt` for `k = 0, 1, 2`
(and `0` for `k ≥ 3`). -/
noncomputable def pfBasisJ : ℕ → ℝ → ℝ
  | 0, a => 1 / (1 + a ^ 2)
  | 1, a => (1 - a ^ 2) / (1 + a ^ 2) ^ 2
  | 2, a => 2 * (1 - 3 * a ^ 2) / (1 + a ^ 2) ^ 3
  | _ + 3, _ => 0

/-- Damped sine basis moment `S_k(a) = ∫_0^∞ t^k exp(-t) sin(a t) dt` for `k = 0, 1, 2`
(and `0` for `k ≥ 3`). -/
noncomputable def pfBasisS : ℕ → ℝ → ℝ
  | 0, a => a / (1 + a ^ 2)
  | 1, a => (2 * a) / (1 + a ^ 2) ^ 2
  | 2, a => 2 * a * (3 - a ^ 2) / (1 + a ^ 2) ^ 3
  | _ + 3, _ => 0

/-- Closed form `pfBasisJ 0 a = 1 / (1 + a ^ 2)`. -/
theorem pfBasisJ_zero (a : ℝ) : pfBasisJ 0 a = 1 / (1 + a ^ 2) := rfl

/-- Closed form `pfBasisJ 1 a = (1 - a ^ 2) / (1 + a ^ 2) ^ 2`. -/
theorem pfBasisJ_one (a : ℝ) : pfBasisJ 1 a = (1 - a ^ 2) / (1 + a ^ 2) ^ 2 := rfl

/-- Closed form `pfBasisJ 2 a = 2 * (1 - 3 * a ^ 2) / (1 + a ^ 2) ^ 3`. -/
theorem pfBasisJ_two (a : ℝ) : pfBasisJ 2 a = 2 * (1 - 3 * a ^ 2) / (1 + a ^ 2) ^ 3 := rfl

/-- Closed form `pfBasisS 0 a = a / (1 + a ^ 2)`. -/
theorem pfBasisS_zero (a : ℝ) : pfBasisS 0 a = a / (1 + a ^ 2) := rfl

/-- Closed form `pfBasisS 1 a = (2 * a) / (1 + a ^ 2) ^ 2`. -/
theorem pfBasisS_one (a : ℝ) : pfBasisS 1 a = (2 * a) / (1 + a ^ 2) ^ 2 := rfl

/-- Closed form `pfBasisS 2 a = 2 * a * (3 - a ^ 2) / (1 + a ^ 2) ^ 3`. -/
theorem pfBasisS_two (a : ℝ) : pfBasisS 2 a = 2 * a * (3 - a ^ 2) / (1 + a ^ 2) ^ 3 := rfl

/-- Integral identity `pfBasisJ k a = ∫ t in Ioi 0, t ^ k * dampedCos a t` for `k ≤ 2`. -/
theorem pfBasisJ_eq_integral {k : ℕ} (hk : k ≤ 2) (a : ℝ) :
    pfBasisJ k a = ∫ t in Ioi (0 : ℝ), t ^ k * ProbabilityTheory.dampedCos a t := by
  interval_cases k
  · simp [pfBasisJ_zero, ProbabilityTheory.integral_Ioi_dampedCos]
  · simp [pfBasisJ_one, ProbabilityTheory.integral_Ioi_mul_dampedCos]
  · simp [pfBasisJ_two, ProbabilityTheory.integral_Ioi_sq_mul_dampedCos]

/-- Integral identity `pfBasisS k a = ∫ t in Ioi 0, t ^ k * dampedSin a t` for `k ≤ 2`. -/
theorem pfBasisS_eq_integral {k : ℕ} (hk : k ≤ 2) (a : ℝ) :
    pfBasisS k a = ∫ t in Ioi (0 : ℝ), t ^ k * ProbabilityTheory.dampedSin a t := by
  interval_cases k
  · simp [pfBasisS_zero, ProbabilityTheory.integral_Ioi_dampedSin]
  · simp [pfBasisS_one, ProbabilityTheory.integral_Ioi_mul_dampedSin]
  · simp [pfBasisS_two, ProbabilityTheory.integral_Ioi_sq_mul_dampedSin]

/-- Exact unnormalized trigonometric moment sum `M_k(m)` for `k ∈ {0, 1, 2}`. -/
noncomputable def pfMomentSum (k m : ℕ) : ℝ :=
  pfConvCoeff m 0 * pfBasisJ k 0 +
    2 * ∑ l ∈ Finset.Icc 1 (pfDegree m),
      pfConvCoeff m (l : ℤ) *
        (Real.cos ((l : ℝ) * pfFreq m) * pfBasisJ k ((l : ℝ) * pfFreq m) +
          Real.sin ((l : ℝ) * pfFreq m) * pfBasisS k ((l : ℝ) * pfFreq m))

/-- Definitional unfolding of `pfMomentSum`. -/
theorem pfMomentSum_def (k m : ℕ) :
    pfMomentSum k m =
      pfConvCoeff m 0 * pfBasisJ k 0 +
        2 * ∑ l ∈ Finset.Icc 1 (pfDegree m),
          pfConvCoeff m (l : ℤ) *
            (Real.cos ((l : ℝ) * pfFreq m) * pfBasisJ k ((l : ℝ) * pfFreq m) +
              Real.sin ((l : ℝ) * pfFreq m) * pfBasisS k ((l : ℝ) * pfFreq m)) := rfl

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Ioi (0 : ℝ)) := by
  have hgamma := TauCeti.Probability.integrable_pow_gammaMeasure zero_lt_one zero_lt_one k
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi zero_lt_one zero_lt_one]
    at hgamma
  refine hgamma.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [smul_eq_mul, Real.Gamma_one, mul_comm]

private lemma integrableOn_pow_mul_dampedCos (k : ℕ) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * ProbabilityTheory.dampedCos a t) (Ioi (0 : ℝ)) := by
  refine (integrableOn_pow_mul_exp_neg k).mono'
    (Continuous.aestronglyMeasurable (by simp_rw [ProbabilityTheory.dampedCos_def]; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, ProbabilityTheory.dampedCos_def, abs_mul, abs_mul,
    abs_of_pos (pow_pos ht k), abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg ht.le k) (Real.exp_pos _).le)
    (Real.abs_cos_le_one _)

private lemma integrableOn_pow_mul_dampedSin (k : ℕ) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * ProbabilityTheory.dampedSin a t) (Ioi (0 : ℝ)) := by
  refine (integrableOn_pow_mul_exp_neg k).mono'
    (Continuous.aestronglyMeasurable (by simp_rw [ProbabilityTheory.dampedSin_def]; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, ProbabilityTheory.dampedSin_def, abs_mul, abs_mul,
    abs_of_pos (pow_pos ht k), abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg ht.le k) (Real.exp_pos _).le)
    (Real.abs_sin_le_one _)

private lemma integral_pow_mul_pfDensityUnnorm_Ioi {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k ≤ 2) :
    (∫ t in Ioi (0 : ℝ), t ^ k * pfDensityUnnorm m t) = pfMomentSum k m := by
  have hC_ne : pfNormConst m ≠ 0 := (pfNormConst_pos (by omega : 1 ≤ m)).ne'
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      t ^ k * pfDensityUnnorm m t =
        pfConvCoeff m 0 * (t ^ k * ProbabilityTheory.dampedCos 0 t) +
          ∑ l ∈ Finset.Icc 1 (pfDegree m),
            (2 * pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * pfFreq m) *
              (t ^ k * ProbabilityTheory.dampedCos ((l : ℝ) * pfFreq m) t) +
            2 * pfConvCoeff m (l : ℤ) * Real.sin ((l : ℝ) * pfFreq m) *
              (t ^ k * ProbabilityTheory.dampedSin ((l : ℝ) * pfFreq m) t)) := by
    intro t ht
    have hdens := congrFun (pfDensity_eq_oscillatoryDamped hm) t
    rw [pfDensity_of_nonneg (le_of_lt ht), ProbabilityTheory.oscillatoryDamped_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h] at hdens
    have hunnorm :
        pfDensityUnnorm m t =
          pfConvCoeff m 0 * ProbabilityTheory.dampedCos 0 t +
            ∑ l ∈ Finset.Icc 1 (pfDegree m),
              (2 * pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * pfFreq m) *
                ProbabilityTheory.dampedCos ((l : ℝ) * pfFreq m) t +
              2 * pfConvCoeff m (l : ℤ) * Real.sin ((l : ℝ) * pfFreq m) *
                ProbabilityTheory.dampedSin ((l : ℝ) * pfFreq m) t) := by
      apply mul_left_cancel₀ hC_ne
      rw [hdens]
      simp_rw [ProbabilityTheory.dampedCos_def, ProbabilityTheory.dampedSin_def]
      simp only [zero_mul, Real.cos_zero, mul_one]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have harg : (l : ℝ) * pfFreq m * t = pfFreq m * (l : ℝ) * t := by ring
        rw [harg]
        ring
    rw [hunnorm, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
  have hint_sum :
      IntegrableOn
        (fun t : ℝ ↦
          ∑ l ∈ Finset.Icc 1 (pfDegree m),
            (2 * pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * pfFreq m) *
              (t ^ k * ProbabilityTheory.dampedCos ((l : ℝ) * pfFreq m) t) +
            2 * pfConvCoeff m (l : ℤ) * Real.sin ((l : ℝ) * pfFreq m) *
              (t ^ k * ProbabilityTheory.dampedSin ((l : ℝ) * pfFreq m) t)))
        (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun l _ ↦
      ((integrableOn_pow_mul_dampedCos k _).const_mul _).add
        ((integrableOn_pow_mul_dampedSin k _).const_mul _)
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add ((integrableOn_pow_mul_dampedCos k 0).const_mul _) hint_sum,
    integral_const_mul,
    integral_finsetSum (Finset.Icc 1 (pfDegree m))
      (f := fun l t ↦
        2 * pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * pfFreq m) *
          (t ^ k * ProbabilityTheory.dampedCos ((l : ℝ) * pfFreq m) t) +
        2 * pfConvCoeff m (l : ℤ) * Real.sin ((l : ℝ) * pfFreq m) *
          (t ^ k * ProbabilityTheory.dampedSin ((l : ℝ) * pfFreq m) t))
      (fun l _ ↦
        ((integrableOn_pow_mul_dampedCos k _).const_mul _).add
          ((integrableOn_pow_mul_dampedSin k _).const_mul _))]
  have hterm : ∀ l ∈ Finset.Icc 1 (pfDegree m),
      (∫ t in Ioi (0 : ℝ),
        (2 * pfConvCoeff m (l : ℤ) * Real.cos ((l : ℝ) * pfFreq m) *
          (t ^ k * ProbabilityTheory.dampedCos ((l : ℝ) * pfFreq m) t) +
        2 * pfConvCoeff m (l : ℤ) * Real.sin ((l : ℝ) * pfFreq m) *
          (t ^ k * ProbabilityTheory.dampedSin ((l : ℝ) * pfFreq m) t))) =
      2 * (pfConvCoeff m (l : ℤ) *
        (Real.cos ((l : ℝ) * pfFreq m) * pfBasisJ k ((l : ℝ) * pfFreq m) +
          Real.sin ((l : ℝ) * pfFreq m) * pfBasisS k ((l : ℝ) * pfFreq m))) := by
    intro l _
    rw [integral_add ((integrableOn_pow_mul_dampedCos k _).const_mul _)
        ((integrableOn_pow_mul_dampedSin k _).const_mul _),
      integral_const_mul, integral_const_mul, ← pfBasisJ_eq_integral hk,
      ← pfBasisS_eq_integral hk]
    ring
  rw [Finset.sum_congr rfl hterm, ← pfBasisJ_eq_integral hk, ← Finset.mul_sum, pfMomentSum_def]

/-- Strict positivity `0 < pfMomentSum 0 m` for `2 ≤ m`. -/
theorem pfMomentSum_zero_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pfMomentSum 0 m := by
  have h0 := integral_pow_mul_pfDensityUnnorm_Ioi hm (by omega : 0 ≤ 2)
  simp only [pow_zero, one_mul] at h0
  rw [← h0]
  exact integral_pfDensityUnnorm_Ioi_pos (by omega : 1 ≤ m)

/-- Closed-form normalizing constant `pfNormConst m = (pfMomentSum 0 m)⁻¹` for `2 ≤ m`. -/
theorem pfNormConst_eq_inv_pfMomentSum {m : ℕ} (hm : 2 ≤ m) :
    pfNormConst m = (pfMomentSum 0 m)⁻¹ := by
  have h0 := integral_pow_mul_pfDensityUnnorm_Ioi hm (by omega : 0 ≤ 2)
  simp only [pow_zero, one_mul] at h0
  rw [pfNormConst_def, h0]

private lemma integrable_pow_mul_pfDensity {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Integrable (fun t : ℝ ↦ pfDensity m t * t ^ k) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic (0 : ℝ))).congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iic]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht hle
    have hne : t ≠ 0 := by simpa using ht
    rw [pfDensity_of_neg (lt_of_le_of_ne hle hne), zero_mul]
  · have hdom : IntegrableOn
        (fun t : ℝ ↦ pfNormConst m * (m : ℝ) ^ pfPower m * (t ^ k * Real.exp (-t)))
        (Ioi (0 : ℝ)) :=
      (integrableOn_pow_mul_exp_neg k).const_mul _
    refine hdom.mono'
      ((Continuous.aestronglyMeasurable
        (by fun_prop :
          Continuous fun t : ℝ ↦ pfNormConst m * pfDensityUnnorm m t * t ^ k)).congr ?_)
      ?_
    · rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht ↦ by
        rw [pfDensity_of_nonneg (le_of_lt ht)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (pfDensity_nonneg hm t) (pow_nonneg ht.le k)),
        pfDensity_of_nonneg (le_of_lt ht), pfDensityUnnorm_def]
      have hle := poweredFejerKernel_le hm (pfFreq m * (t - 1))
      have hC_pos := pfNormConst_pos hm
      have hexp_pos := Real.exp_pos (-t)
      have htk_nonneg : 0 ≤ t ^ k := pow_nonneg ht.le k
      calc
        pfNormConst m * (Real.exp (-t) * poweredFejerKernel m (pfFreq m * (t - 1))) * t ^ k
          ≤ pfNormConst m * (Real.exp (-t) * (m : ℝ) ^ pfPower m) * t ^ k := by gcongr
        _ = pfNormConst m * (m : ℝ) ^ pfPower m * (t ^ k * Real.exp (-t)) := by ring

private lemma integral_pow_pfMeasure {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (∫ t : ℝ, t ^ k ∂(pfMeasure m)) =
      pfNormConst m * ∫ t in Ioi (0 : ℝ), t ^ k * pfDensityUnnorm m t := by
  have hmeas_dens : AEMeasurable (fun t ↦ ENNReal.ofReal (pfDensity m t)) volume :=
    (measurable_pfDensity m).ennreal_ofReal.aemeasurable
  have hlt_top : ∀ᵐ t ∂volume, ENNReal.ofReal (pfDensity m t) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [pfMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hmeas_dens hlt_top]
  have htoReal :
      (∫ t : ℝ, (ENNReal.ofReal (pfDensity m t)).toReal • t ^ k) =
        ∫ t : ℝ, pfDensity m t * t ^ k := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (pfDensity_nonneg hm t), smul_eq_mul]
  rw [htoReal, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_pow_mul_pfDensity hm k).integrableOn
      (integrable_pow_mul_pfDensity hm k).integrableOn]
  have hleft : ∫ t in Iic (0 : ℝ), pfDensity m t * t ^ k = 0 := by
    rw [setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun t ↦ by
        by_cases ht : 0 ≤ t
        · exact mul_nonneg (pfDensity_nonneg hm t) (pow_nonneg ht k)
        · rw [pfDensity_of_neg (not_le.mp ht), zero_mul]; exact le_rfl)
      (integrable_pow_mul_pfDensity hm k).integrableOn]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iic]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht hle
    have hne : t ≠ 0 := by simpa using ht
    rw [pfDensity_of_neg (lt_of_le_of_ne hle hne), zero_mul]
    rfl
  have hright :
      (∫ t in Ioi (0 : ℝ), pfDensity m t * t ^ k) =
        pfNormConst m * ∫ t in Ioi (0 : ℝ), t ^ k * pfDensityUnnorm m t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [pfDensity_of_nonneg (le_of_lt ht)]
    ring
  rw [hleft, zero_add, hright]

/-- Exact first moment `∫ t, t ∂(pfMeasure m) = pfMomentSum 1 m / pfMomentSum 0 m` for `2 ≤ m`. -/
theorem integral_id_pfMeasure_eq_momentSum {m : ℕ} (hm : 2 ≤ m) :
    (∫ t : ℝ, t ∂(pfMeasure m)) = pfMomentSum 1 m / pfMomentSum 0 m := by
  have h1 := integral_pow_pfMeasure (by omega : 1 ≤ m) 1
  have hm1 := integral_pow_mul_pfDensityUnnorm_Ioi hm (by omega : 1 ≤ 2)
  simp only [pow_one] at h1 hm1
  rw [h1, pfNormConst_eq_inv_pfMomentSum hm, hm1, inv_mul_eq_div]

/-- Exact second moment `∫ t, t ^ 2 ∂(pfMeasure m) = pfMomentSum 2 m / pfMomentSum 0 m` for
`2 ≤ m`. -/
theorem integral_sq_pfMeasure_eq_momentSum {m : ℕ} (hm : 2 ≤ m) :
    (∫ t : ℝ, t ^ 2 ∂(pfMeasure m)) = pfMomentSum 2 m / pfMomentSum 0 m := by
  rw [integral_pow_pfMeasure (by omega : 1 ≤ m) 2, pfNormConst_eq_inv_pfMomentSum hm,
    integral_pow_mul_pfDensityUnnorm_Ioi hm (by omega : 2 ≤ 2), inv_mul_eq_div]

/-- Strict positivity `0 < pfMomentSum 1 m` for `2 ≤ m`. -/
theorem pfMomentSum_one_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pfMomentSum 1 m := by
  have hm1 : 1 ≤ m := by omega
  have hint_pos : 0 < ∫ t in Ioi (0 : ℝ), t * pfDensityUnnorm m t := by
    have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * pfDensityUnnorm m t := fun t ht ↦
      mul_nonneg ht (pfDensityUnnorm_nonneg hm1 t)
    have hint_on : IntegrableOn (fun t : ℝ ↦ t * pfDensityUnnorm m t) (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ (m : ℝ) ^ pfPower m * (t ^ 1 * Real.exp (-t)))
          (Ioi (0 : ℝ)) := (integrableOn_pow_mul_exp_neg 1).const_mul _
      refine hdom.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hnonneg t ht.le), pfDensityUnnorm_def]
      have hle := poweredFejerKernel_le hm1 (pfFreq m * (t - 1))
      have ht_nonneg : 0 ≤ t := ht.le
      calc
        t * (Real.exp (-t) * poweredFejerKernel m (pfFreq m * (t - 1)))
          ≤ t * (Real.exp (-t) * (m : ℝ) ^ pfPower m) := by gcongr
        _ = (m : ℝ) ^ pfPower m * (t ^ 1 * Real.exp (-t)) := by ring
    have hpos1 : 0 < (1 : ℝ) * pfDensityUnnorm m 1 := by
      rw [one_mul, pfDensityUnnorm_def, sub_self, mul_zero, poweredFejerKernel_zero hm1]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      positivity
    rw [integral_pos_iff_support_of_nonneg_ae
      (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
          exact Eventually.of_forall fun t ht ↦ hnonneg t ht.le)
      hint_on]
    have hopen : IsOpen (Function.support fun t : ℝ ↦ t * pfDensityUnnorm m t) :=
      isOpen_ne_fun (by fun_prop) continuous_const
    rw [Measure.restrict_apply hopen.measurableSet]
    exact IsOpen.measure_pos (μ := volume) (hopen.inter isOpen_Ioi)
      ⟨(1 : ℝ), hpos1.ne', by norm_num⟩
  have h1 := integral_pow_mul_pfDensityUnnorm_Ioi hm (by omega : 1 ≤ 2)
  simp only [pow_one] at h1
  rwa [← h1]

/-- Exact squared coefficient of variation
`scv (pfMeasure m) = (pfMomentSum 2 m * pfMomentSum 0 m) / (pfMomentSum 1 m) ^ 2 - 1` for
`2 ≤ m`. -/
theorem scv_pfMeasure_eq_momentSum {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.scv (pfMeasure m) =
      (pfMomentSum 2 m * pfMomentSum 0 m) / (pfMomentSum 1 m) ^ 2 - 1 := by
  have hm1 : 1 ≤ m := by omega
  have : IsProbabilityMeasure (pfMeasure m) := isProbabilityMeasure_pfMeasure hm1
  have hmeas_dens : AEMeasurable (fun t ↦ ENNReal.ofReal (pfDensity m t)) volume :=
    (measurable_pfDensity m).ennreal_ofReal.aemeasurable
  have hlt_top : ∀ᵐ t ∂volume, ENNReal.ofReal (pfDensity m t) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmem2 : MemLp id 2 (pfMeasure m) := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, pfMeasure_def,
      integrable_withDensity_iff_integrable_smul₀' hmeas_dens hlt_top]
    refine (integrable_pow_mul_pfDensity hm1 2).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [id]
    rw [ENNReal.toReal_ofReal (pfDensity_nonneg hm1 t), smul_eq_mul]
    simp only [Real.norm_eq_abs, sq_abs]
  have h0 : pfMomentSum 0 m ≠ 0 := (pfMomentSum_zero_pos hm).ne'
  have h1 : pfMomentSum 1 m ≠ 0 := (pfMomentSum_one_pos hm).ne'
  have hmean_ne : (∫ t : ℝ, t ∂(pfMeasure m)) ≠ 0 := by
    rw [integral_id_pfMeasure_eq_momentSum hm]
    exact div_ne_zero h1 h0
  rw [ProbabilityTheory.scv_eq_second_moment_div_sq_sub_one hmem2 hmean_ne,
    integral_sq_pfMeasure_eq_momentSum hm, integral_id_pfMeasure_eq_momentSum hm]
  field_simp [h0, h1]

end Papers.arxiv_2604_26304
