module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.SpecificLimits.StolzCesaro
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Appendix Analytic Tools for TRIGA

Formalization of the analytic tools in the appendix of
Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`).

## Main declarations

* `Papers.arxiv_2601_23035.sum_le_intervalIntegral_le_sum_of_continuousOn_antitoneOn`:
  two-sided sum–integral comparison for continuous antitone functions on `(0, +∞)`.
* `Papers.arxiv_2601_23035.tendsto_div_stolz_cesaro_eventually`: Stolz–Cesàro limit theorem
  for eventually strictly increasing denominators diverging to `+∞`.
* `Papers.arxiv_2601_23035.IsBigOAtTop`,
  `Papers.arxiv_2601_23035.isBigOAtTop_def`, `Papers.arxiv_2601_23035.isBigOAtTop_iff`,
  `Papers.arxiv_2601_23035.isBigOAtTop_of_tendsto_abs_div`,
  `Papers.arxiv_2601_23035.isBigO_atTop_of_isBigOAtTop`,
  `Papers.arxiv_2601_23035.isBigO_atTop_of_tendsto_norm_div`,
  `Papers.arxiv_2601_23035.isBigO_norm_rpow_neg_half_of_norm_sq`: Big-O definitions and criteria.
* `Papers.arxiv_2601_23035.extended_descent_lemma`: extended descent inequality for
  `μ`-strongly convex functions with `L`-Lipschitz gradient.

## Source correspondence

From `AHN_12-01-2026.tex` (`arXiv:2601.23035`,
):
* :
  `sum_le_intervalIntegral_le_sum_of_continuousOn_antitoneOn`.
* : `tendsto_div_stolz_cesaro_eventually`
  (wrapping `Filter.tendsto_stolz_cesaro_atTop`).
* Definition of Big-O and : `IsBigOAtTop`,
  `isBigOAtTop_of_tendsto_abs_div`, `isBigO_atTop_of_isBigOAtTop`,
  `isBigO_atTop_of_tendsto_norm_div`, `isBigO_norm_rpow_neg_half_of_norm_sq`.
* : `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`.
* : `extended_descent_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Sum–integral comparison -/

/-- Two-sided sum–integral inequality on `(0, +∞)` for continuous antitone functions with
`1 ≤ k₀` and `k₀ < k`. -/
theorem sum_le_intervalIntegral_le_sum_of_continuousOn_antitoneOn {g : ℝ → ℝ} {k₀ k : ℕ}
    (hk₀ : 1 ≤ k₀) (hk : k₀ < k) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_anti : AntitoneOn g (Set.Ioi 0)) :
    ∑ j ∈ Finset.Ico k₀ k, g (j + 1 : ℕ) ≤ ∫ t in (k₀ : ℝ)..k, g t ∧
      ∫ t in (k₀ : ℝ)..k, g t ≤ ∑ j ∈ Finset.Ico k₀ k, g (j : ℕ) := by
  have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  have hsub : Set.Icc (k₀ : ℝ) k ⊆ Set.Ioi 0 := fun t ht ↦ hk₀_pos.trans_le ht.1
  have hcast : (k₀ : ℝ) + ↑(k - k₀) = (k : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hk.le]
  have hint : IntegrableOn g (Set.Icc (k₀ : ℝ) ((k₀ : ℝ) + ↑(k - k₀))) := by
    rw [hcast]
    exact (hg_cont.mono hsub).integrableOn_Icc
  have hanti_sub : AntitoneOn g (Set.Icc (k₀ : ℝ) k) := hg_anti.mono hsub
  have hlow : ∑ j ∈ Finset.Ico k₀ k, g (j + 1 : ℕ) ≤ ∫ t in (k₀ : ℝ)..k, g t := by
    have h0 := (hanti_sub.mono (by
      rw [hcast]; exact Set.Ioc_subset_Icc_self)).sum_le_integral_of_integrableOn hint
    rw [hcast] at h0
    have hsum : ∑ i ∈ Finset.range (k - k₀), g ((k₀ : ℝ) + ↑(i + 1)) =
        ∑ j ∈ Finset.Ico k₀ k, g (j + 1 : ℕ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      push_cast
      ring
    linarith
  have hupp : ∫ t in (k₀ : ℝ)..k, g t ≤ ∑ j ∈ Finset.Ico k₀ k, g (j : ℕ) := by
    have h0 := (hanti_sub.mono (by
      rw [hcast]; exact Set.Ico_subset_Icc_self)).integral_le_sum_of_integrableOn hint
    rw [hcast] at h0
    have hsum : ∑ i ∈ Finset.range (k - k₀), g ((k₀ : ℝ) + i) =
        ∑ j ∈ Finset.Ico k₀ k, g (j : ℕ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      push_cast
      ring
    linarith
  exact ⟨hlow, hupp⟩

/-! ### Stolz–Cesàro limit theorem -/

/-- Stolz–Cesàro theorem for eventually strictly increasing real sequences diverging to `+∞`. -/
theorem tendsto_div_stolz_cesaro_eventually {a b : ℕ → ℝ} {l : ℝ}
    (hb_mono : ∃ N, ∀ k ≥ N, b k < b (k + 1)) (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hab : Filter.Tendsto (fun k ↦ (a (k + 1) - a k) / (b (k + 1) - b k)) Filter.atTop (nhds l)) :
    Filter.Tendsto (fun k ↦ a k / b k) Filter.atTop (nhds l) := by
  obtain ⟨N, hN⟩ := hb_mono
  let a' : ℕ → ℝ := fun k ↦ a (k + N)
  let b' : ℕ → ℝ := fun k ↦ b (k + N)
  have hstrict : StrictMono b' := strictMono_nat_of_lt_succ fun k ↦ by
    simpa only [b', Nat.add_right_comm] using hN (k + N) (Nat.le_add_left N k)
  have htop' : Filter.Tendsto b' Filter.atTop Filter.atTop :=
    hb_top.comp (Filter.tendsto_add_atTop_nat N)
  have hab' : Filter.Tendsto
      (fun k ↦ (b' (k + 1) - b' k)⁻¹ • (a' (k + 1) - a' k)) Filter.atTop (nhds l) := by
    refine (hab.comp (Filter.tendsto_add_atTop_nat N)).congr fun k ↦ ?_
    simp only [Function.comp_apply, a', b', smul_eq_mul, div_eq_inv_mul, Nat.add_right_comm]
  have hres := Filter.tendsto_stolz_cesaro_atTop hstrict htop' hab'
  refine (Filter.tendsto_add_atTop_iff_nat N).mp ?_
  refine hres.congr fun k ↦ ?_
  simp only [a', b', smul_eq_mul, div_eq_inv_mul]

/-! ### Big-O asymptotics -/

/-- Classical Big-O domination at `+∞` for functions `f : ℝ → ℝ` and `g : ℝ → ℝ`:
`∃ c > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ c * g x`. -/
def IsBigOAtTop (f g : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ c * g x

/-- Definitional equality for `IsBigOAtTop`. -/
theorem isBigOAtTop_def (f g : ℝ → ℝ) :
    IsBigOAtTop f g = (∃ c > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ c * g x) := by rfl

@[simp, grind =]
theorem isBigOAtTop_iff {f g : ℝ → ℝ} :
    IsBigOAtTop f g ↔ ∃ c > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ c * g x := by exact Iff.rfl

/-- Bridge from `IsBigOAtTop` on `ℝ → ℝ` to Mathlib's `Asymptotics.IsBigO` along `atTop`
when `g` is eventually nonnegative. -/
theorem isBigO_atTop_of_isBigOAtTop {f g : ℝ → ℝ} (hg : ∀ᶠ x in Filter.atTop, 0 ≤ g x)
    (h : IsBigOAtTop f g) : f =O[Filter.atTop] g := by
  obtain ⟨c, _, x₀, hx₀⟩ := h
  refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [hg, Filter.eventually_ge_atTop x₀] with x hgx hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hgx]
  exact hx₀ x hx

/-- Ratio limit criterion for `IsBigOAtTop`: if `g` is everywhere positive and `|f x| / g x`
converges to a finite limit `l` as `x → +∞`, then `IsBigOAtTop f g`. -/
theorem isBigOAtTop_of_tendsto_abs_div {f g : ℝ → ℝ} {l : ℝ} (hg : ∀ x, 0 < g x)
    (hlim : Filter.Tendsto (fun x ↦ |f x| / g x) Filter.atTop (nhds l)) :
    IsBigOAtTop f g := by
  have hl0 : 0 ≤ l :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun x ↦ div_nonneg (abs_nonneg _) (hg x).le)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (lt_add_one l)))
  refine ⟨l + 1, by linarith, x₀, fun x hx ↦ ?_⟩
  exact (div_le_iff₀ (hg x)).mp (hx₀ x hx).le

/-- Ratio limit criterion for `Asymptotics.IsBigO` on `ℕ`-indexed sequences in a seminormed
group: if `g k > 0` eventually and `‖u k‖ / g k → l`, then `u =O[atTop] g`. -/
theorem isBigO_atTop_of_tendsto_norm_div {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {g : ℕ → ℝ} {l : ℝ} (hg : ∀ᶠ k in Filter.atTop, 0 < g k)
    (hlim : Filter.Tendsto (fun k ↦ ‖u k‖ / g k) Filter.atTop (nhds l)) :
    u =O[Filter.atTop] g := by
  have hl0 : 0 ≤ l := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hg] with k hk
    exact div_nonneg (norm_nonneg _) hk.le
  refine Asymptotics.isBigO_iff.mpr ⟨l + 1, ?_⟩
  filter_upwards [hg, hlim.eventually (gt_mem_nhds (lt_add_one l))] with k hgk hlt
  rw [Real.norm_of_nonneg hgk.le]
  exact (div_le_iff₀ hgk).mp hlt.le

/-- Square-root power transfer for `Asymptotics.IsBigO`: if `‖u k‖ ^ 2 = O(k ^ (-α))`, then
`u k = O(k ^ (-(α / 2)))`. -/
theorem isBigO_norm_rpow_neg_half_of_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {α : ℝ}
    (h : (fun k : ℕ ↦ ‖u k‖ ^ 2) =O[Filter.atTop] fun k : ℕ ↦ (k : ℝ) ^ (-α)) :
    u =O[Filter.atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(α / 2)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h
  refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (max c 0), ?_⟩
  filter_upwards [hc, Filter.eventually_ge_atTop 1] with k hkc hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hrpow_pos : 0 < (k : ℝ) ^ (-(α / 2)) := Real.rpow_pos_of_pos hk_pos _
  have hsq_rpow : ((k : ℝ) ^ (-(α / 2))) ^ 2 = (k : ℝ) ^ (-α) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (-(α / 2))) 2, ← Real.rpow_mul hk_pos.le]
    congr 1
    push_cast
    ring
  rw [Real.norm_of_nonneg (sq_nonneg ‖u k‖), Real.norm_of_nonneg (Real.rpow_pos_of_pos hk_pos _).le]
    at hkc
  have hkc' : ‖u k‖ ^ 2 ≤ max c 0 * ((k : ℝ) ^ (-(α / 2))) ^ 2 := by
    rw [hsq_rpow]
    exact hkc.trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
      (Real.rpow_pos_of_pos hk_pos _).le)
  have hrhs_sq : (Real.sqrt (max c 0) * (k : ℝ) ^ (-(α / 2))) ^ 2 =
      max c 0 * ((k : ℝ) ^ (-(α / 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right c 0)]
  have hle_sq : ‖u k‖ ^ 2 ≤ (Real.sqrt (max c 0) * (k : ℝ) ^ (-(α / 2))) ^ 2 :=
    hkc'.trans hrhs_sq.symm.le
  rw [Real.norm_of_nonneg hrpow_pos.le]
  nlinarith [norm_nonneg (u k), mul_nonneg (Real.sqrt_nonneg (max c 0)) hrpow_pos.le]

/-! ### Extended descent lemma -/

/-- Extended descent inequality: for a `μ`-strongly convex function `ψ` with `L`-Lipschitz
gradient `g`, every `s : ℝ` and `x, y : H` satisfy
`ψ (y - s • g y) ≤ ψ x + ⟪g y, y - x⟫_ℝ + (L * s ^ 2 / 2 - s) * ‖g y‖ ^ 2 - μ / 2 * ‖x - y‖ ^ 2`. -/
theorem extended_descent_lemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ L : ℝ} {ψ : H → ℝ} {g : H → H} (hψ_sc : StrongConvexOn Set.univ μ ψ)
    (hψ_lip : TauCeti.HasLipschitzGrad L ψ g) (s : ℝ) (x y : H) :
    ψ (y - s • g y) ≤
      ψ x + ⟪g y, y - x⟫_ℝ + (L * s ^ 2 / 2 - s) * ‖g y‖ ^ 2 - μ / 2 * ‖x - y‖ ^ 2 := by
  have hdesc := hψ_lip.apply_le_add_inner_add_div_norm_sq y (y - s • g y)
  have hdiff : y - s • g y - y = -(s • g y) := by abel
  have hinner : ⟪g y, y - s • g y - y⟫_ℝ = -(s * ‖g y‖ ^ 2) := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖y - s • g y - y‖ ^ 2 = s ^ 2 * ‖g y‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsc := hψ_sc.add_inner_add_half_le_of_hasFDerivAt (hψ_lip.hasFDerivAt y) x
  have hswap : ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner, hnorm] at hdesc
  rw [hswap] at hsc
  linarith

end

end Papers.arxiv_2601_23035
