module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "de la Vallée Poussin
   Means of Walsh-Fourier Expansions", arXiv:2605.05135, https://arxiv.org/abs/2605.05135.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WalshFourier.Basic
public import Papers.arxiv_2605_05135.WindowSeq

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Walsh de la Vallée Poussin Means

Formalization of the de la Vallée Poussin means
`V_n^{(λ)}(f; x) = (λ_n + 1)^{-1} ∑_{k = n - λ_n}^n S_k(f; x)` of Walsh–Fourier expansions, their
linearity, spectral block invariance, and everywhere convergence on Walsh polynomials for Ushangi
Goginava, *"de la Vallée Poussin Means of Walsh-Fourier Expansions"* (arXiv:2605.05135).

## Main declarations

* `Papers.arxiv_2605_05135.walshVPMean`: de la Vallée Poussin mean `V_n^{(λ)}(f; x)`
  (`\eqref{eq:vp-def}`).
* `Papers.arxiv_2605_05135.walshVPMean_zero_fun`,
  `Papers.arxiv_2605_05135.walshVPMean_neg`,
  `Papers.arxiv_2605_05135.walshVPMean_const_mul`,
  `Papers.arxiv_2605_05135.walshVPMean_add`,
  `Papers.arxiv_2605_05135.walshVPMean_sub`,
  `Papers.arxiv_2605_05135.walshVPMean_finset_sum`,
  `Papers.arxiv_2605_05135.walshVPMean_congr_ae`: algebraic linearity and a.e. invariance.
* `Papers.arxiv_2605_05135.measurable_walshVPMean`,
  `Papers.arxiv_2605_05135.integrableOn_walshVPMean`: measurability and `L¹([0, 1))`
  integrability.
* `Papers.arxiv_2605_05135.walshVPMean_eq_walshPartialSum_of_walshSpec_disjoint_Ico`:
  exact equality `V_n^{(λ)}(f; x) = S_n(f; x)` when `Spec(f)` is disjoint from `[n - λ_n, n)`.
* `Papers.arxiv_2605_05135.tendsto_walshVPMean_walshPoly`: everywhere convergence
  `V_n^{(λ)}(P; x) → P(x)` for every Walsh polynomial `P` whenever `λ_n → ∞`.

## Source correspondence

Corresponds to `walshVP.tex`:
* `\eqref{eq:vp-def}` (lines 100–106): `walshVPMean`.
* `\eqref{eq:block-constant}` (lines 384–401):
  `walshVPMean_eq_walshPartialSum_of_walshSpec_disjoint_Ico`.
* Lines 442–450: `tendsto_walshVPMean_walshPoly`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2605_05135

section DeLaValleePoussin

/-- The `n`-th de la Vallée Poussin mean `V_n^{(λ)}(f; x)` of the Walsh–Fourier series of `f`
associated with window sequence `lam`, defined in `\eqref{eq:vp-def}` by
`((lam n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x`. -/
def walshVPMean (lam : ℕ → ℕ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((lam n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x
theorem walshVPMean_def (lam : ℕ → ℕ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshVPMean lam f n x =
      ((lam n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x := (rfl)

/-- The de la Vallée Poussin mean of the zero function vanishes identically. -/
theorem walshVPMean_zero_fun (lam : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun _ ↦ 0) n x = 0 := by
  simp [walshVPMean_def, walshFunPartialSum_zero_fun]

/-- Negation linearity of `walshVPMean`. -/
theorem walshVPMean_neg (lam : ℕ → ℕ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun y ↦ -f y) n x = -walshVPMean lam f n x := by
  simp [walshVPMean_def, walshFunPartialSum_neg, Finset.sum_neg_distrib]

/-- Scalar multiplication linearity of `walshVPMean`. -/
theorem walshVPMean_const_mul (lam : ℕ → ℕ) (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun y ↦ c * f y) n x = c * walshVPMean lam f n x := by
  simp only [walshVPMean_def, walshFunPartialSum_const_mul, ← Finset.mul_sum]
  ring

/-- Additivity of `walshVPMean` for `L¹([0, 1))` functions. -/
theorem walshVPMean_add (lam : ℕ → ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun y ↦ f y + g y) n x = walshVPMean lam f n x + walshVPMean lam g n x := by
  simp only [walshVPMean_def, walshFunPartialSum_add hf hg, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `walshVPMean` for `L¹([0, 1))` functions. -/
theorem walshVPMean_sub (lam : ℕ → ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun y ↦ f y - g y) n x = walshVPMean lam f n x - walshVPMean lam g n x := by
  simp only [walshVPMean_def, walshFunPartialSum_sub hf hg, Finset.sum_sub_distrib, mul_sub]

/-- Finite-sum linearity of `walshVPMean` for `L¹([0, 1))` functions. -/
theorem walshVPMean_finset_sum {ι : Type*} (lam : ℕ → ℕ) (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Ico (0 : ℝ) 1) volume) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun y ↦ ∑ i ∈ s, g i y) n x = ∑ i ∈ s, walshVPMean lam (g i) n x := by
  simp only [walshVPMean_def, walshFunPartialSum_finset_sum s g hg, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Almost-everywhere congruence invariance of `walshVPMean` on `[0, 1)`. -/
theorem walshVPMean_congr_ae (lam : ℕ → ℕ) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g) (n : ℕ) (x : ℝ) :
    walshVPMean lam f n x = walshVPMean lam g n x := by
  simp only [walshVPMean_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ walshFunPartialSum_congr_ae hfg k x

/-- Measurability of `walshVPMean lam f n`. -/
theorem measurable_walshVPMean (lam : ℕ → ℕ) (f : ℝ → ℝ) (n : ℕ) :
    Measurable (walshVPMean lam f n) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_walshFunPartialSum f k)

/-- Integrability of `walshVPMean lam f n` on `[0, 1)`. -/
theorem integrableOn_walshVPMean (lam : ℕ → ℕ) (f : ℝ → ℝ) (n : ℕ) :
    IntegrableOn (walshVPMean lam f n) (Set.Ico (0 : ℝ) 1) volume := by
  rw [show walshVPMean lam f n = fun x ↦
      ((lam n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (n - lam n) n, walshFunPartialSum f k x from rfl]
  exact Integrable.const_mul
    (integrable_finsetSum _ fun k _ ↦ integrableOn_walshFunPartialSum f k) _

/-- When `lam n ≤ n` and `walshSpec f` contains no frequencies in `[n - lam n, n)`, every partial
sum `S_k(f; x)` for `n - lam n ≤ k ≤ n` equals `S_n(f; x)`, and hence
`V_n^{(λ)}(f; x) = S_n(f; x)`. -/
theorem walshVPMean_eq_walshPartialSum_of_walshSpec_disjoint_Ico {lam : ℕ → ℕ} {f : ℝ → ℝ}
    {n : ℕ} (hlam : lam n ≤ n)
    (hdisj : ∀ k, n - lam n ≤ k → k < n → k ∉ walshSpec f) (x : ℝ) :
    walshVPMean lam f n x = walshFunPartialSum f n x := by
  rw [walshVPMean_def]
  have hterm : ∀ k ∈ Finset.Icc (n - lam n) n,
      walshFunPartialSum f k x = walshFunPartialSum f n x :=
    fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact (walshFunPartialSum_eq_of_walshSpec_disjoint_Ico hk.2
        (fun j hkj hjn ↦ hdisj j (hk.1.trans hkj) hjn) x).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show n + 1 - (n - lam n) = lam n + 1 by omega, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpos : (0 : ℝ) < (lam n : ℝ) + 1 := by positivity
  rw [inv_mul_cancel_left₀ hpos.ne']

/-- For every Walsh polynomial `P = walshPoly c N` and every Walsh window sequence `lam` with
`lam n → ∞`, the de la Vallée Poussin means `V_n^{(λ)}(P; x)` converge to `P(x)` at every
`x ∈ ℝ`. -/
theorem tendsto_walshVPMean_walshPoly {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam)
    (hlim : Tendsto lam Filter.atTop Filter.atTop) (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    Tendsto (fun n ↦ walshVPMean lam (walshPoly c N) n x) Filter.atTop (𝓝 (walshPoly c N x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ∑ k ∈ Finset.range N, |walshFunPartialSum (walshPoly c N) k x - walshPoly c N x|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hlim ⌈(B + 1) / ε⌉₊)
  refine ⟨max 1 (max N M₀), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnN : N ≤ n := (le_max_left N M₀).trans ((le_max_right 1 _).trans hn)
  have hnM : M₀ ≤ n := (le_max_right N M₀).trans ((le_max_right 1 _).trans hn)
  have hlam_le : lam n ≤ n := hlam.le_self hn1
  have hpos : (0 : ℝ) < (lam n : ℝ) + 1 := by positivity
  have havg : walshPoly c N x =
      ((lam n : ℝ) + 1)⁻¹ * ∑ _k ∈ Finset.Icc (n - lam n) n, walshPoly c N x := by
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - (n - lam n) = lam n + 1 by omega,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ hpos.ne']
  rw [Real.dist_eq, walshVPMean_def, havg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.2 hpos)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (n - lam n) n) (fun k ↦ k < N)]
  have htail0 : ∑ k ∈ (Finset.Icc (n - lam n) n).filter (fun k ↦ ¬ k < N),
      (walshFunPartialSum (walshPoly c N) k x - walshPoly c N x) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : N ≤ k := not_lt.1 (Finset.mem_filter.1 hk).2
    rw [walshFunPartialSum_walshPoly_of_le c hkN x, sub_self]
  rw [htail0, add_zero]
  have hsum_le : |∑ k ∈ (Finset.Icc (n - lam n) n).filter (fun k ↦ k < N),
      (walshFunPartialSum (walshPoly c N) k x - walshPoly c N x)| ≤ B := by
    calc |∑ k ∈ (Finset.Icc (n - lam n) n).filter (fun k ↦ k < N),
            (walshFunPartialSum (walshPoly c N) k x - walshPoly c N x)|
        ≤ ∑ k ∈ (Finset.Icc (n - lam n) n).filter (fun k ↦ k < N),
            |walshFunPartialSum (walshPoly c N) k x - walshPoly c N x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
          (fun _ _ _ ↦ abs_nonneg _)
  have hB1_lt : B + 1 < ε * ((lam n : ℝ) + 1) := by
    have hceil : (B + 1) / ε ≤ (lam n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM₀ n hnM)
    have h1 := (div_le_iff₀ hε).1 hceil
    linarith
  calc ((lam n : ℝ) + 1)⁻¹ *
        |∑ k ∈ (Finset.Icc (n - lam n) n).filter (fun k ↦ k < N),
          (walshFunPartialSum (walshPoly c N) k x - walshPoly c N x)|
      ≤ ((lam n : ℝ) + 1)⁻¹ * B := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpos.le)
    _ < ε := by
        rw [inv_mul_eq_div, div_lt_iff₀ hpos]
        linarith

end DeLaValleePoussin

end Papers.arxiv_2605_05135
