module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2606_02635.TimeScale

/-!
# Hilger Delta Derivative, Delta Exponential, and General Solutions on `ℙ_{α, β}`

This module defines the Hilger delta derivative `x^Δ` on `ℙ_{α, β}`, proves its algebraic rules
and local characterizations at right-dense and right-scattered points, defines the delta
exponential `e_λ(t, 0)` (`deltaExp`), and proves the complete general-solution characterization
for `x^Δ(t) = λ x(t)`.

## Main declarations

- `Papers.arxiv_2606_02635.HasDeltaDerivAt`, `Papers.arxiv_2606_02635.deltaDeriv`,
  `Papers.arxiv_2606_02635.IsDeltaDifferentiableOn`,
  `Papers.arxiv_2606_02635.IsDeltaSolution`: Hilger delta differentiability, derivative value,
  and homogeneous delta equation solution predicate.
- `Papers.arxiv_2606_02635.deltaBase`, `Papers.arxiv_2606_02635.deltaExp`,
  `Papers.arxiv_2606_02635.isDeltaSolution_iff_eq_mul_deltaExp`: period step base
  `(1 + β λ) exp(α λ)`, delta exponential `e_λ(t, 0)`, and general solution theorem.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`, Section 1
(`x^Δ`).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. Hilger Delta Differentiability and Derivative Value -/

/-- Canonical Hilger delta differentiability of `x : ℝ → ℂ` with delta derivative `d` at `t` on
`timeScale α β`. -/
def HasDeltaDerivAt (α β : ℝ) (x : ℝ → ℂ) (d : ℂ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[timeScale α β] t,
    ‖x (forwardJump α β t) - x s - d * ((forwardJump α β t - s : ℝ) : ℂ)‖ ≤
      ε * |forwardJump α β t - s|

theorem hasDeltaDerivAt_def (α β : ℝ) (x : ℝ → ℂ) (d : ℂ) (t : ℝ) :
    HasDeltaDerivAt α β x d t =
      ∀ ε > 0, ∀ᶠ s in 𝓝[timeScale α β] t,
        ‖x (forwardJump α β t) - x s - d * ((forwardJump α β t - s : ℝ) : ℂ)‖ ≤
          ε * |forwardJump α β t - s| := by rfl

/-- Delta differentiability at `t ∈ timeScale α β` implies continuity within `timeScale α β`. -/
theorem HasDeltaDerivAt.continuousWithinAt {α β : ℝ} {x : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (ht : t ∈ timeScale α β) (h : HasDeltaDerivAt α β x d t) :
    ContinuousWithinAt x (timeScale α β) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set q := forwardJump α β t
  have hjump : x q - x t = d * ((q - t : ℝ) : ℂ) := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add (fun δ hδ ↦ ?_)
    rw [zero_add]
    rcases eq_or_ne q t with hqt | hqt
    · simp [hqt, hδ.le]
    · have hpos : 0 < |q - t| := abs_pos.mpr (sub_ne_zero.mpr hqt)
      have hself : ‖x q - x t - d * ((q - t : ℝ) : ℂ)‖ ≤ (δ / |q - t|) * |q - t| :=
        mem_of_mem_nhdsWithin ht (h (δ / |q - t|) (div_pos hδ hpos))
      rwa [div_mul_cancel₀ _ hpos.ne'] at hself
  have h1 := h (ε / (4 * (|q - t| + 1))) (by positivity)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h1
  rcases h1 with ⟨δ₁, hδ₁, hball⟩
  refine ⟨min δ₁ (min 1 (ε / (4 * (‖d‖ + 1)))), by positivity, fun s hsS hdist ↦ ?_⟩
  have hlt1 : dist s t < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hlt_one : |s - t| < 1 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hlt_d : |s - t| < ε / (4 * (‖d‖ + 1)) := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
  have hs_bound : ‖x q - x s - d * ((q - s : ℝ) : ℂ)‖ ≤
      (ε / (4 * (|q - t| + 1))) * |q - s| := hball ⟨hlt1, hsS⟩
  have hid : x s - x t = -(x q - x s - d * ((q - s : ℝ) : ℂ)) + d * ((s - t : ℝ) : ℂ) := by
    calc
      x s - x t = (x q - x t) - (x q - x s) := by ring
      _ = d * ((q - t : ℝ) : ℂ) - (x q - x s) := by rw [hjump]
      _ = -(x q - x s - d * ((q - s : ℝ) : ℂ)) + d * ((s - t : ℝ) : ℂ) := by push_cast; ring
  have hqs : |q - s| ≤ |q - t| + 1 := by
    have : |q - s| ≤ |q - t| + |t - s| := abs_sub_le q t s
    rw [abs_sub_comm t s] at this
    linarith
  have term1 : ‖x q - x s - d * ((q - s : ℝ) : ℂ)‖ ≤ ε / 4 := by
    calc
      ‖x q - x s - d * ((q - s : ℝ) : ℂ)‖ ≤ (ε / (4 * (|q - t| + 1))) * |q - s| := hs_bound
      _ ≤ (ε / (4 * (|q - t| + 1))) * (|q - t| + 1) := by gcongr
      _ = ε / 4 := by
        have hpos : (|q - t| + 1) ≠ 0 := by positivity
        field_simp [hpos]
  have term2 : ‖d * ((s - t : ℝ) : ℂ)‖ < ε / 4 := by
    calc
      ‖d * ((s - t : ℝ) : ℂ)‖ = ‖d‖ * |s - t| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖d‖ + 1) * |s - t| := by gcongr; linarith
      _ < (‖d‖ + 1) * (ε / (4 * (‖d‖ + 1))) := by gcongr
      _ = ε / 4 := by
        have hpos : (‖d‖ + 1) ≠ 0 := by positivity
        field_simp [hpos]
  rw [dist_eq_norm, hid]
  calc
    ‖-(x q - x s - d * ((q - s : ℝ) : ℂ)) + d * ((s - t : ℝ) : ℂ)‖
        ≤ ‖x q - x s - d * ((q - s : ℝ) : ℂ)‖ + ‖d * ((s - t : ℝ) : ℂ)‖ := by
          simpa only [norm_neg] using
            norm_add_le (-(x q - x s - d * ((q - s : ℝ) : ℂ))) (d * ((s - t : ℝ) : ℂ))
    _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt term1 term2
    _ < ε := by linarith

/-- Congruence of `HasDeltaDerivAt` under equality on `timeScale α β`. -/
theorem HasDeltaDerivAt.congr {α β : ℝ} {x y : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β)
    (hxy : Set.EqOn x y (timeScale α β)) (hx : HasDeltaDerivAt α β x d t) :
    HasDeltaDerivAt α β y d t := by
  intro ε hε
  have hq : forwardJump α β t ∈ timeScale α β := forwardJump_mem_timeScale hα hβ ht
  filter_upwards [hx ε hε, self_mem_nhdsWithin] with s hs hsS
  simpa [hxy hq, hxy hsS] using hs

/-- Constant scalar multiplication rule for `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.const_mul {α β : ℝ} {f : ℝ → ℂ} {df : ℂ} {t : ℝ} (c : ℂ)
    (hf : HasDeltaDerivAt α β f df t) :
    HasDeltaDerivAt α β (fun s ↦ c * f s) (c * df) t := by
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · filter_upwards with s
    simp only [zero_mul, sub_self, Complex.ofReal_sub, norm_zero]
    exact mul_nonneg hε.le (abs_nonneg _)
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    filter_upwards [hf (ε / ‖c‖) (div_pos hε hcpos)] with s hfs
    have hid : c * f (forwardJump α β t) - c * f s -
        c * df * ((forwardJump α β t - s : ℝ) : ℂ) =
        c * (f (forwardJump α β t) - f s - df * ((forwardJump α β t - s : ℝ) : ℂ)) := by ring
    rw [hid, norm_mul]
    calc
      ‖c‖ * ‖f (forwardJump α β t) - f s - df * ((forwardJump α β t - s : ℝ) : ℂ)‖
          ≤ ‖c‖ * (ε / ‖c‖ * |forwardJump α β t - s|) := by gcongr
      _ = ε * |forwardJump α β t - s| := by field_simp [hcpos.ne']

/-- At right-dense points `k (α + β) + j` (`j ∈ [0, α)`), Hilger delta differentiability agrees
with `HasDerivWithinAt` on `timeScale α β`. -/
theorem hasDeltaDerivAt_iff_hasDerivWithinAt_of_lt {α β j : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (hj : j ∈ Set.Ico 0 α) :
    HasDeltaDerivAt α β x d ((k : ℝ) * (α + β) + j) ↔
      HasDerivWithinAt x d (timeScale α β) ((k : ℝ) * (α + β) + j) := by
  set t := (k : ℝ) * (α + β) + j
  rw [HasDeltaDerivAt, forwardJump_of_lt hα hβ k hj, hasDerivWithinAt_iff_tendsto]
  simp only [Metric.tendsto_nhds, dist_zero_right]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with s hs
    have hnorm : ‖(s - t : ℝ)‖⁻¹ * ‖x s - x t - (s - t) • d‖ ≤ ε / 2 := by
      rcases eq_or_ne s t with rfl | hst
      · rw [sub_self, norm_zero, inv_zero, zero_mul]
        exact (half_pos hε).le
      · have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
        have hswap : ‖x s - x t - (s - t) • d‖ = ‖x t - x s - d * ((t - s : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          rw [Complex.real_smul]
          push_cast
          ring
        rw [Real.norm_eq_abs, abs_sub_comm, hswap, inv_mul_le_iff₀ hpos]
        dsimp only [t]
        rw [mul_comm (ε / 2)] at hs
        exact hs
    have hnonneg : 0 ≤ ‖(s - t : ℝ)‖⁻¹ * ‖x s - x t - (s - t) • d‖ := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    linarith
  · intro h ε hε
    filter_upwards [h ε hε] with s hs
    rcases eq_or_ne s t with rfl | hst
    · rw [← show t = (k : ℝ) * (α + β) + j from rfl, sub_self, sub_self, Complex.ofReal_zero,
        mul_zero, sub_self, norm_zero, abs_zero, mul_zero]
    · have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
      have hswap : ‖x t - x s - d * ((t - s : ℝ) : ℂ)‖ = ‖x s - x t - (s - t) • d‖ := by
        rw [← norm_neg]
        congr 1
        rw [Complex.real_smul]
        push_cast
        ring
      have hnonneg : 0 ≤ ‖(s - t : ℝ)‖⁻¹ * ‖x s - x t - (s - t) • d‖ := by positivity
      rw [Real.norm_of_nonneg hnonneg, Real.norm_eq_abs, abs_sub_comm] at hs
      have hs' : ‖x s - x t - (s - t) • d‖ ≤ ε * |t - s| := by
        have := (inv_mul_le_iff₀ hpos).mp hs.le
        linarith
      rwa [hswap]

/-- At right-dense points `k (α + β) + j` (`j ∈ [0, α)`), delta differentiability agrees with
`HasDerivWithinAt` on the local closed dash `[k (α + β), k (α + β) + α]`. -/
theorem hasDeltaDerivAt_iff_hasDerivWithinAt_Icc_of_lt {α β j : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (hj : j ∈ Set.Ico 0 α) :
    HasDeltaDerivAt α β x d ((k : ℝ) * (α + β) + j) ↔
      HasDerivWithinAt x d (Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α))
        ((k : ℝ) * (α + β) + j) := by
  have htIcc : (k : ℝ) * (α + β) + j ∈ Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α) :=
    ⟨by linarith [hj.1], by linarith [hj.2]⟩
  rw [hasDeltaDerivAt_iff_hasDerivWithinAt_of_lt hα hβ k hj, hasDerivWithinAt_iff_tendsto,
    hasDerivWithinAt_iff_tendsto, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ htIcc]

/-- On open interior points `k (α + β) + j` (`j ∈ (0, α)`), delta differentiability agrees with
ordinary differentiability `HasDerivAt`. -/
theorem hasDeltaDerivAt_iff_hasDerivAt_of_mem_Ioo {α β j : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (hj : j ∈ Set.Ioo 0 α) :
    HasDeltaDerivAt α β x d ((k : ℝ) * (α + β) + j) ↔
      HasDerivAt x d ((k : ℝ) * (α + β) + j) := by
  have htIoo : (k : ℝ) * (α + β) + j ∈ Set.Ioo ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α) :=
    ⟨by linarith [hj.1], by linarith [hj.2]⟩
  rw [hasDeltaDerivAt_iff_hasDerivWithinAt_of_lt hα hβ k (Set.Ioo_subset_Ico_self hj),
    ← hasDerivWithinAt_univ, hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto,
    nhdsWithin_timeScale_eq_nhds hα hβ htIoo, nhdsWithin_univ]

/-- At the right-scattered endpoint `t = k (α + β) + α`, delta differentiability is equivalent to
continuity within `timeScale α β` together with `d = (x (t + β) - x t) / β`. -/
theorem hasDeltaDerivAt_iff_of_right_endpoint {α β : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    HasDeltaDerivAt α β x d ((k : ℝ) * (α + β) + α) ↔
      ContinuousWithinAt x (timeScale α β) ((k : ℝ) * (α + β) + α) ∧
        d = (x ((k : ℝ) * (α + β) + α + β) - x ((k : ℝ) * (α + β) + α)) / (β : ℂ) := by
  set t := (k : ℝ) * (α + β) + α
  have ht : t ∈ timeScale α β := mem_timeScale_of_mem_Icc k ⟨hα.le, le_rfl⟩
  have hjump : forwardJump α β t = t + β := by
    rw [forwardJump_of_right_endpoint hα hβ k]
    dsimp [t]; push_cast; ring
  constructor
  · intro h
    refine ⟨h.continuousWithinAt ht, ?_⟩
    have hjump_eq : x (t + β) - x t = d * ((t + β - t : ℝ) : ℂ) := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      refine le_of_forall_pos_le_add (fun δ hδ ↦ ?_)
      rw [zero_add]
      have hpos : 0 < |t + β - t| := by simp [abs_of_pos hβ, hβ]
      have hmem := h (δ / |t + β - t|) (div_pos hδ hpos)
      rw [hjump] at hmem
      have hself : ‖x (t + β) - x t - d * ((t + β - t : ℝ) : ℂ)‖ ≤
          (δ / |t + β - t|) * |t + β - t| :=
        mem_of_mem_nhdsWithin ht hmem
      rwa [div_mul_cancel₀ _ hpos.ne'] at hself
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hβ.ne')]
    simpa [add_sub_cancel_left] using hjump_eq.symm
  · rintro ⟨hcont, rfl⟩ ε hε
    set d : ℂ := (x (t + β) - x t) / (β : ℂ)
    have hjump_eq : d * ((t + β - t : ℝ) : ℂ) = x (t + β) - x t := by
      dsimp [d]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ₁, hδ₁, hball⟩ := hcont (ε * β / 4) (by positivity)
    let r := min δ₁ (min (β / 2) (ε * β / (4 * (‖d‖ + 1))))
    have hr : 0 < r := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hr), self_mem_nhdsWithin]
      with s hs hsS
    rw [Metric.mem_ball] at hs
    have hst_δ₁ : dist s t < δ₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hst_half : |s - t| < β / 2 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
    have hst_d : |s - t| < ε * β / (4 * (‖d‖ + 1)) := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
    have hxst : ‖x s - x t‖ < ε * β / 4 := by
      simpa [dist_eq_norm] using hball hsS hst_δ₁
    have hqs_lower : β / 2 ≤ |t + β - s| := by
      have : β ≤ |t + β - s| + |s - t| := by
        have := abs_sub_le (t + β) s t
        simpa [add_sub_cancel_left, abs_of_pos hβ] using this
      linarith
    have hid : x (t + β) - x s - d * ((t + β - s : ℝ) : ℂ) =
        (x t - x s) + d * ((s - t : ℝ) : ℂ) := by
      calc
        x (t + β) - x s - d * ((t + β - s : ℝ) : ℂ)
            = (x (t + β) - x t) + (x t - x s) -
                d * ((t + β - t : ℝ) : ℂ) + d * ((s - t : ℝ) : ℂ) := by
              push_cast; ring
        _ = (x t - x s) + d * ((s - t : ℝ) : ℂ) := by rw [hjump_eq]; ring
    have hd_bound : ‖d * ((s - t : ℝ) : ℂ)‖ < ε * β / 4 := by
      calc
        ‖d * ((s - t : ℝ) : ℂ)‖ = ‖d‖ * |s - t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖d‖ + 1) * |s - t| := by gcongr; linarith
        _ < (‖d‖ + 1) * (ε * β / (4 * (‖d‖ + 1))) := by gcongr
        _ = ε * β / 4 := by
          have hne : (‖d‖ + 1) ≠ 0 := by positivity
          field_simp [hne]
    rw [hjump, hid]
    calc
      ‖(x t - x s) + d * ((s - t : ℝ) : ℂ)‖
          ≤ ‖x t - x s‖ + ‖d * ((s - t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖x s - x t‖ + ‖d * ((s - t : ℝ) : ℂ)‖ := by rw [norm_sub_rev]
      _ ≤ ε * β / 4 + ε * β / 4 := add_le_add hxst.le hd_bound.le
      _ = ε * (β / 2) := by ring
      _ ≤ ε * |t + β - s| := by gcongr

/-- Every point of `timeScale α β` has unique derivatives within `timeScale α β`. -/
theorem uniqueDiffWithinAt_timeScale {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) : UniqueDiffWithinAt ℝ (timeScale α β) t := by
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  have htIcc : t ∈ Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α) := by
    rw [← stepIndex_mul_add_stepOffset α β t]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)) t :=
    uniqueDiffOn_Icc (by linarith) _ htIcc
  exact huniq.mono_nhds (nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ htIcc).symm.le

/-- Value of the Hilger delta derivative `x^Δ(t)` on `timeScale α β`. -/
noncomputable def deltaDeriv (α β : ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  if stepOffset α β t < α then derivWithin x (timeScale α β) t else (x (t + β) - x t) / (β : ℂ)

theorem deltaDeriv_def (α β : ℝ) (x : ℝ → ℂ) (t : ℝ) :
    deltaDeriv α β x t =
      if stepOffset α β t < α then derivWithin x (timeScale α β) t
      else (x (t + β) - x t) / (β : ℂ) := by rfl

/-- If `HasDeltaDerivAt α β x d t` holds on `timeScale α β`, then `deltaDeriv α β x t = d`. -/
theorem HasDeltaDerivAt.deltaDeriv_eq {α β : ℝ} {x : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β) (h : HasDeltaDerivAt α β x d t) :
    deltaDeriv α β x t = d := by
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  rcases lt_or_eq_of_le hj.2 with hlt | heq
  · rw [deltaDeriv, ite_eq_left hlt]
    have huniq := uniqueDiffWithinAt_timeScale hα hβ ht
    rw [ht_eq] at h huniq ⊢
    exact ((hasDeltaDerivAt_iff_hasDerivWithinAt_of_lt hα hβ k ⟨hj.1, hlt⟩).mp h).derivWithin huniq
  · rw [deltaDeriv, ite_eq_right (by linarith)]
    rw [ht_eq, heq] at h ⊢
    exact ((hasDeltaDerivAt_iff_of_right_endpoint hα hβ k).mp h).2.symm

/-- Predicate that `x : ℝ → ℂ` is delta differentiable at every point of `timeScale α β`. -/
def IsDeltaDifferentiableOn (α β : ℝ) (x : ℝ → ℂ) : Prop :=
  ∀ t ∈ timeScale α β, HasDeltaDerivAt α β x (deltaDeriv α β x t) t

theorem isDeltaDifferentiableOn_def (α β : ℝ) (x : ℝ → ℂ) :
    IsDeltaDifferentiableOn α β x =
      ∀ t ∈ timeScale α β, HasDeltaDerivAt α β x (deltaDeriv α β x t) t := by rfl

@[simp, grind =]
theorem isDeltaDifferentiableOn_iff (α β : ℝ) (x : ℝ → ℂ) :
    IsDeltaDifferentiableOn α β x ↔
      ∀ t ∈ timeScale α β, HasDeltaDerivAt α β x (deltaDeriv α β x t) t := by rfl

/-- Solution predicate for the homogeneous delta dynamic equation `x^Δ(t) = λ x(t)` on
`timeScale α β`. -/
def IsDeltaSolution (α β : ℝ) (lam : ℂ) (x : ℝ → ℂ) : Prop :=
  ∀ t ∈ timeScale α β, HasDeltaDerivAt α β x (lam * x t) t

theorem isDeltaSolution_def (α β : ℝ) (lam : ℂ) (x : ℝ → ℂ) :
    IsDeltaSolution α β lam x = ∀ t ∈ timeScale α β, HasDeltaDerivAt α β x (lam * x t) t := by rfl

@[simp, grind =]
theorem isDeltaSolution_iff (α β : ℝ) (lam : ℂ) (x : ℝ → ℂ) :
    IsDeltaSolution α β lam x ↔ ∀ t ∈ timeScale α β, HasDeltaDerivAt α β x (lam * x t) t := by rfl

/-! ### 2. Delta Exponential and General Solution Characterization -/

/-- Period-step base `(1 + β λ) exp(α λ)` of the delta exponential on `ℙ_{α, β}`. -/
noncomputable def deltaBase (α β : ℝ) (lam : ℂ) : ℂ :=
  (1 + (β : ℂ) * lam) * Complex.exp ((α : ℂ) * lam)

theorem deltaBase_def (α β : ℝ) (lam : ℂ) :
    deltaBase α β lam = (1 + (β : ℂ) * lam) * Complex.exp ((α : ℂ) * lam) := by rfl

@[simp, grind =]
theorem deltaBase_zero_right (α β : ℝ) : deltaBase α β 0 = 1 := by
  simp [deltaBase]

/-- Norm formula `‖deltaBase α β lam‖ = ‖1 + β λ‖ exp(α Re(λ))`. -/
theorem norm_deltaBase (α β : ℝ) (lam : ℂ) :
    ‖deltaBase α β lam‖ = ‖1 + (β : ℂ) * lam‖ * Real.exp (α * lam.re) := by
  rw [deltaBase, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Regressivity equivalence `1 + β λ ≠ 0 ↔ λ ≠ -1 / β` for `0 < β`. -/
theorem one_add_mul_ne_zero {β : ℝ} {lam : ℂ} (hβ : 0 < β) (hlam : lam ≠ -1 / (β : ℂ)) :
    1 + (β : ℂ) * lam ≠ 0 := by
  intro h
  have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  apply hlam
  rw [eq_div_iff hb]
  linear_combination h

/-- `deltaBase α β lam ≠ 0` whenever `0 < β` and `lam ≠ -1 / β`. -/
theorem deltaBase_ne_zero {α β : ℝ} {lam : ℂ} (hβ : 0 < β) (hlam : lam ≠ -1 / (β : ℂ)) :
    deltaBase α β lam ≠ 0 :=
  mul_ne_zero (one_add_mul_ne_zero hβ hlam) (Complex.exp_ne_zero _)

/-- Hilger delta exponential `e_λ(t, 0) = (1 + β λ)^k exp(λ (t - k β))` anchored at `0` on
`ℙ_{α, β}`, where `k = stepIndex α β t`. -/
noncomputable def deltaExp (α β : ℝ) (lam : ℂ) (t : ℝ) : ℂ :=
  (1 + (β : ℂ) * lam) ^ stepIndex α β t *
    Complex.exp (lam * ((t - (stepIndex α β t : ℝ) * β : ℝ) : ℂ))

theorem deltaExp_def (α β : ℝ) (lam : ℂ) (t : ℝ) :
    deltaExp α β lam t =
      (1 + (β : ℂ) * lam) ^ stepIndex α β t *
        Complex.exp (lam * ((t - (stepIndex α β t : ℝ) * β : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem deltaExp_zero (α β : ℝ) (lam : ℂ) : deltaExp α β lam 0 = 1 := by
  simp [deltaExp]

/-- Factored period-offset representation
`deltaExp α β lam (k (α + β) + j) = (deltaBase α β lam)^k * exp(λ j)` for `j ∈ [0, α]`. -/
theorem deltaExp_add_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) (k : ℕ)
    (hj : j ∈ Set.Icc 0 α) :
    deltaExp α β lam ((k : ℝ) * (α + β) + j) =
      deltaBase α β lam ^ k * Complex.exp (lam * (j : ℂ)) := by
  rw [deltaExp, stepIndex_add_offset hα hβ k hj, deltaBase, mul_pow]
  have hexp : lam * ((((k : ℝ) * (α + β) + j - (k : ℝ) * β : ℝ)) : ℂ) =
      (k : ℂ) * ((α : ℂ) * lam) + lam * (j : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul]
  ring

/-- Evaluation of `deltaExp` at period boundaries `k (α + β)`. -/
theorem deltaExp_step {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) (k : ℕ) :
    deltaExp α β lam ((k : ℝ) * (α + β)) = deltaBase α β lam ^ k := by
  simpa using deltaExp_add_offset hα hβ lam k (Set.left_mem_Icc.mpr hα.le)

/-- Regressivity ensures `deltaExp α β lam t ≠ 0` whenever `lam ≠ -1 / β` on `timeScale α β`. -/
theorem deltaExp_ne_zero {α β t : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ -1 / (β : ℂ)) (ht : t ∈ timeScale α β) :
    deltaExp α β lam t ≠ 0 := by
  have hj := stepOffset_mem_Icc hα hβ ht
  rw [← stepIndex_mul_add_stepOffset α β t, deltaExp_add_offset hα hβ lam _ hj]
  exact mul_ne_zero (pow_ne_zero _ (deltaBase_ne_zero hβ hlam)) (Complex.exp_ne_zero _)

private theorem hasDerivAt_const_mul_cexp_sub (c : ℂ) (lam : ℂ) (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * Complex.exp (lam * ((u - a : ℝ) : ℂ)))
      (lam * (c * Complex.exp (lam * ((s - a : ℝ) : ℂ)))) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ((u - a : ℝ) : ℂ)) 1 s := by
    simpa only [← Complex.ofReal_sub, Complex.ofReal_one] using
      (hasDerivAt_id' s).ofReal_comp.sub_const (a : ℂ)
  have h2 : HasDerivAt (fun u : ℝ ↦ lam * ((u - a : ℝ) : ℂ)) lam s := by
    simpa using h1.const_mul lam
  have h3 := h2.cexp.const_mul c
  convert h3 using 1
  ring

/-- The Hilger delta exponential `deltaExp α β lam` solves `x^Δ(t) = λ x(t)` on `timeScale α β`. -/
theorem isDeltaSolution_deltaExp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) :
    IsDeltaSolution α β lam (deltaExp α β lam) := by
  intro t ht
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  let Ik := Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)
  let F : ℝ → ℂ := fun s ↦
    deltaBase α β lam ^ k * Complex.exp (lam * ((s - (k : ℝ) * (α + β) : ℝ) : ℂ))
  have hEqOn : Set.EqOn (deltaExp α β lam) F Ik := by
    intro s hs
    have hsj : s - (k : ℝ) * (α + β) ∈ Set.Icc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_eq : s = (k : ℝ) * (α + β) + (s - (k : ℝ) * (α + β)) := by ring
    conv_lhs => rw [hs_eq]
    exact deltaExp_add_offset hα hβ lam k hsj
  have htIk : t ∈ Ik := by rw [ht_eq]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hF_deriv : ∀ s, HasDerivAt F (lam * F s) s :=
    hasDerivAt_const_mul_cexp_sub (deltaBase α β lam ^ k) lam ((k : ℝ) * (α + β))
  rcases lt_or_eq_of_le hj.2 with hlt | heq
  · rw [ht_eq]
    rw [hasDeltaDerivAt_iff_hasDerivWithinAt_Icc_of_lt hα hβ k ⟨hj.1, hlt⟩]
    rw [← ht_eq, hEqOn htIk]
    exact (hF_deriv t).hasDerivWithinAt.congr hEqOn (hEqOn htIk)
  · rw [ht_eq, heq, hasDeltaDerivAt_iff_of_right_endpoint hα hβ k]
    refine ⟨?_, ?_⟩
    · have hcontIk : ContinuousWithinAt (deltaExp α β lam) Ik ((k : ℝ) * (α + β) + α) := by
        have hend : (k : ℝ) * (α + β) + α ∈ Ik := ⟨by linarith, le_rfl⟩
        exact (hF_deriv _).continuousAt.continuousWithinAt.congr hEqOn (hEqOn hend)
      have hnhds := nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ
        (k := k) ⟨by linarith, le_rfl⟩
      simpa only [ContinuousWithinAt, hnhds] using hcontIk
    · have hnext : (k : ℝ) * (α + β) + α + β = ((k + 1 : ℕ) : ℝ) * (α + β) := by
        push_cast; ring
      rw [hnext, deltaExp_step hα hβ lam (k + 1),
        deltaExp_add_offset hα hβ lam k ⟨hα.le, le_rfl⟩]
      have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      rw [eq_div_iff hb, pow_succ, deltaBase]
      have hcomm : (α : ℂ) * lam = lam * (α : ℂ) := mul_comm _ _
      rw [hcomm]
      ring

/-- Any scalar multiple `c * deltaExp α β lam t` solves `x^Δ(t) = λ x(t)` on `timeScale α β`. -/
theorem isDeltaSolution_mul_deltaExp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam c : ℂ) :
    IsDeltaSolution α β lam (fun t ↦ c * deltaExp α β lam t) := by
  intro t ht
  have h := (isDeltaSolution_deltaExp hα hβ lam t ht).const_mul c
  simpa [mul_left_comm] using h

/-- Complete characterization of solutions to `x^Δ(t) = λ x(t)` on `timeScale α β`: a function `x`
is a delta solution if and only if `x t = x 0 * deltaExp α β lam t` for all `t ∈ timeScale α β`. -/
theorem isDeltaSolution_iff_eq_mul_deltaExp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ)
    (x : ℝ → ℂ) :
    IsDeltaSolution α β lam x ↔ ∀ t ∈ timeScale α β, x t = x 0 * deltaExp α β lam t := by
  constructor
  · intro hx
    have hdash : ∀ (k : ℕ) {j : ℝ}, j ∈ Set.Icc 0 α →
        x ((k : ℝ) * (α + β) + j) = x ((k : ℝ) * (α + β)) * Complex.exp (lam * (j : ℂ)) := by
      intro k j hj
      let Ik := Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)
      have hx_cont : ContinuousOn x Ik := by
        intro s hs
        have hsT : s ∈ timeScale α β := by
          rw [timeScale_def]
          exact Set.mem_iUnion.mpr ⟨k, hs⟩
        have hcontT := (hx s hsT).continuousWithinAt hsT
        have hnhds := nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ hs
        simpa only [ContinuousWithinAt, hnhds] using hcontT
      let g : ℝ → ℂ := fun u ↦ Complex.exp (-lam * (u : ℂ)) * x ((k : ℝ) * (α + β) + u)
      have hg_cont : ContinuousOn g (Set.Icc 0 α) := by
        refine (Continuous.continuousOn ?_).mul ?_
        · fun_prop
        · refine hx_cont.comp (by fun_prop) (fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hg_deriv : ∀ u ∈ Set.Ico 0 α, HasDerivWithinAt g 0 (Set.Ici u) u := by
        intro u hu
        let s := (k : ℝ) * (α + β) + u
        have hsIk : s ∈ Ik := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hs_deriv : HasDerivWithinAt x (lam * x s) Ik s :=
          (hasDeltaDerivAt_iff_hasDerivWithinAt_Icc_of_lt hα hβ k hu).mp (hx s
            (mem_timeScale_of_mem_Icc k (Set.Ico_subset_Icc_self hu)))
        have hs_right : HasDerivWithinAt x (lam * x s) (Set.Ici s) s :=
          hs_deriv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hsIk.1, by linarith [hu.2]⟩)
        have hshift : HasDerivWithinAt (fun v : ℝ ↦ (k : ℝ) * (α + β) + v) 1 (Set.Ici u) u := by
          simpa using ((hasDerivAt_id' u).const_add ((k : ℝ) * (α + β))).hasDerivWithinAt
        have hx_comp : HasDerivWithinAt (fun v : ℝ ↦ x ((k : ℝ) * (α + β) + v))
            (lam * x s) (Set.Ici u) u := by
          have hsc := HasDerivWithinAt.scomp u hs_right hshift
            (fun v (hv : u ≤ v) ↦ show s ≤ (k : ℝ) * (α + β) + v by dsimp [s]; linarith)
          rwa [one_smul] at hsc
        have hexp : HasDerivWithinAt (fun v : ℝ ↦ Complex.exp (-lam * (v : ℂ)))
            (-lam * Complex.exp (-lam * (u : ℂ))) (Set.Ici u) u := by
          have := hasDerivAt_const_mul_cexp_sub 1 (-lam) 0 u
          simpa using this.hasDerivWithinAt
        have hmul := hexp.mul hx_comp
        convert hmul using 1
        dsimp [s]
        ring
      have hconst := constant_of_has_deriv_right_zero hg_cont hg_deriv j hj
      have hg0 : g 0 = x ((k : ℝ) * (α + β)) := by simp [g]
      rw [hg0] at hconst
      calc
        x ((k : ℝ) * (α + β) + j)
            = Complex.exp (lam * (j : ℂ)) * (Complex.exp (-lam * (j : ℂ)) *
                x ((k : ℝ) * (α + β) + j)) := by
              rw [← mul_assoc, ← Complex.exp_add]
              have : lam * (j : ℂ) + -lam * (j : ℂ) = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]
        _ = x ((k : ℝ) * (α + β)) * Complex.exp (lam * (j : ℂ)) := by
              rw [show Complex.exp (-lam * (j : ℂ)) * x ((k : ℝ) * (α + β) + j) = g j from rfl,
                hconst, mul_comm]
    have hstep : ∀ k : ℕ, x ((k : ℝ) * (α + β)) = x 0 * deltaBase α β lam ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let tk := (k : ℝ) * (α + β) + α
        have htk : tk ∈ timeScale α β := mem_timeScale_of_mem_Icc k ⟨hα.le, le_rfl⟩
        have hjump := ((hasDeltaDerivAt_iff_of_right_endpoint hα hβ k).mp (hx tk htk)).2
        have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        have hrel : x (tk + β) = (1 + (β : ℂ) * lam) * x tk := by
          rw [eq_div_iff hb] at hjump
          linear_combination -hjump
        have hnext : tk + β = ((k + 1 : ℕ) : ℝ) * (α + β) := by dsimp [tk]; push_cast; ring
        have htk_val : x tk = x ((k : ℝ) * (α + β)) * Complex.exp (lam * (α : ℂ)) :=
          hdash k ⟨hα.le, le_rfl⟩
        rw [← hnext, hrel, htk_val, ih, pow_succ, deltaBase]
        have hcomm : (α : ℂ) * lam = lam * (α : ℂ) := mul_comm _ _
        rw [hcomm]
        ring
    intro t ht
    have hj := stepOffset_mem_Icc hα hβ ht
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    conv_rhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [hdash _ hj, hstep _, deltaExp_add_offset hα hβ lam _ hj, mul_assoc]
  · intro h t ht
    have hsol := isDeltaSolution_mul_deltaExp hα hβ lam (x 0) t ht
    have hEqOn : Set.EqOn (fun s ↦ x 0 * deltaExp α β lam s) x (timeScale α β) :=
      fun s hs ↦ (h s hs).symm
    rw [h t ht]
    exact hsol.congr hα hβ ht hEqOn

end Papers.arxiv_2606_02635
