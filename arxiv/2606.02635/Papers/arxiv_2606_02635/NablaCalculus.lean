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

public import Papers.arxiv_2606_02635.DeltaCalculus

/-!
# Nabla Derivative, Nabla Exponential, and General Solutions on `ℙ_{α, β}`

This module defines the Atici–Guseinov / Hilger nabla derivative `x^∇` on `ℙ_{α, β}`, proves its
algebraic rules (including the nabla quotient rule and variation-of-parameters quotient
derivative) and local characterizations at left-dense and left-scattered points, defines the
nabla exponential `ê_λ(t, 0)` (`nablaExp`), and proves the complete general-solution
characterization for `x^∇(t) = λ x(t)`.

## Main declarations

- `Papers.arxiv_2606_02635.HasNablaDerivAt`, `Papers.arxiv_2606_02635.nablaDeriv`,
  `Papers.arxiv_2606_02635.IsNablaDifferentiableOn`,
  `Papers.arxiv_2606_02635.IsNablaSolution`: nabla differentiability, derivative value, and
  homogeneous nabla equation solution predicate.
- `Papers.arxiv_2606_02635.nablaBase`, `Papers.arxiv_2606_02635.nablaExp`,
  `Papers.arxiv_2606_02635.HasNablaDerivAt.div_nablaExp`,
  `Papers.arxiv_2606_02635.isNablaSolution_iff_eq_mul_nablaExp`: period step base
  `(1 - β λ)⁻¹ exp(α λ)`, nabla exponential `ê_λ(t, 0)`, variation-of-parameters quotient rule,
  and general solution theorem.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`:
- Section 2, Remark 2.4 (`x^∇`): `HasNablaDerivAt`,
  `nablaDeriv`, `IsNablaSolution`, `nablaBase`, `nablaExp`,
  `isNablaSolution_iff_eq_mul_nablaExp`.
- Section 3, Remark 3.2: `nablaExp_add_offset`.
- Section 4: `HasNablaDerivAt.div_nablaExp`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. Nabla Differentiability, Algebraic Rules, and Local Characterizations -/

/-- Canonical Atici–Guseinov / Hilger nabla differentiability of `x : ℝ → ℂ` with nabla derivative
`d` at `t` on `timeScale α β`. -/
def HasNablaDerivAt (α β : ℝ) (x : ℝ → ℂ) (d : ℂ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[timeScale α β] t,
    ‖x (backwardJump α β t) - x s - d * ((backwardJump α β t - s : ℝ) : ℂ)‖ ≤
      ε * |backwardJump α β t - s|

theorem hasNablaDerivAt_def (α β : ℝ) (x : ℝ → ℂ) (d : ℂ) (t : ℝ) :
    HasNablaDerivAt α β x d t =
      ∀ ε > 0, ∀ᶠ s in 𝓝[timeScale α β] t,
        ‖x (backwardJump α β t) - x s - d * ((backwardJump α β t - s : ℝ) : ℂ)‖ ≤
          ε * |backwardJump α β t - s| := by rfl

private theorem HasNablaDerivAt.jump_sub {α β t : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (ht : t ∈ timeScale α β) (h : HasNablaDerivAt α β x d t) :
    x (backwardJump α β t) - x t = d * ((backwardJump α β t - t : ℝ) : ℂ) := by
  set q := backwardJump α β t
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add (fun δ hδ ↦ ?_)
  rw [zero_add]
  rcases eq_or_ne q t with hqt | hqt
  · simp [hqt, hδ.le]
  · have hpos : 0 < |q - t| := abs_pos.mpr (sub_ne_zero.mpr hqt)
    have hself : ‖x q - x t - d * ((q - t : ℝ) : ℂ)‖ ≤ (δ / |q - t|) * |q - t| :=
      mem_of_mem_nhdsWithin ht (h (δ / |q - t|) (div_pos hδ hpos))
    rwa [div_mul_cancel₀ _ hpos.ne'] at hself

/-- Nabla differentiability at `t ∈ timeScale α β` implies continuity within `timeScale α β`. -/
theorem HasNablaDerivAt.continuousWithinAt {α β : ℝ} {x : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (ht : t ∈ timeScale α β) (h : HasNablaDerivAt α β x d t) :
    ContinuousWithinAt x (timeScale α β) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set q := backwardJump α β t
  have hjump := h.jump_sub ht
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

/-- Congruence of `HasNablaDerivAt` under equality on `timeScale α β`. -/
theorem HasNablaDerivAt.congr {α β : ℝ} {x y : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β)
    (hxy : Set.EqOn x y (timeScale α β)) (hx : HasNablaDerivAt α β x d t) :
    HasNablaDerivAt α β y d t := by
  intro ε hε
  have hq : backwardJump α β t ∈ timeScale α β := backwardJump_mem_timeScale hα hβ ht
  filter_upwards [hx ε hε, self_mem_nhdsWithin] with s hs hsS
  simpa [hxy hq, hxy hsS] using hs

/-- The inclusion `s ↦ (s : ℂ)` has nabla derivative `1` at every `t`. -/
theorem hasNablaDerivAt_ofReal (α β t : ℝ) :
    HasNablaDerivAt α β (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  intro ε hε
  filter_upwards with s
  have hid : (backwardJump α β t : ℂ) - (s : ℂ) -
      1 * ((backwardJump α β t - s : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [hid, norm_zero]
  positivity

/-- Addition rule for `HasNablaDerivAt`. -/
theorem HasNablaDerivAt.add {α β : ℝ} {f g : ℝ → ℂ} {df dg : ℂ} {t : ℝ}
    (hf : HasNablaDerivAt α β f df t) (hg : HasNablaDerivAt α β g dg t) :
    HasNablaDerivAt α β (fun s ↦ f s + g s) (df + dg) t := by
  intro ε hε
  set q := backwardJump α β t
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with s hfs hgs
  have hid : (f q + g q) - (f s + g s) - (df + dg) * ((q - s : ℝ) : ℂ) =
      (f q - f s - df * ((q - s : ℝ) : ℂ)) + (g q - g s - dg * ((q - s : ℝ) : ℂ)) := by ring
  rw [hid]
  calc
    ‖(f q - f s - df * ((q - s : ℝ) : ℂ)) + (g q - g s - dg * ((q - s : ℝ) : ℂ))‖
        ≤ ‖f q - f s - df * ((q - s : ℝ) : ℂ)‖ + ‖g q - g s - dg * ((q - s : ℝ) : ℂ)‖ :=
          norm_add_le _ _
    _ ≤ ε / 2 * |q - s| + ε / 2 * |q - s| := add_le_add hfs hgs
    _ = ε * |q - s| := by ring

/-- Constant scalar multiplication rule for `HasNablaDerivAt`. -/
theorem HasNablaDerivAt.const_mul {α β : ℝ} {f : ℝ → ℂ} {df : ℂ} {t : ℝ} (c : ℂ)
    (hf : HasNablaDerivAt α β f df t) :
    HasNablaDerivAt α β (fun s ↦ c * f s) (c * df) t := by
  intro ε hε
  set q := backwardJump α β t
  rcases eq_or_ne c 0 with rfl | hc
  · filter_upwards with s
    simp only [zero_mul, sub_self, Complex.ofReal_sub, norm_zero]
    exact mul_nonneg hε.le (abs_nonneg _)
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    filter_upwards [hf (ε / ‖c‖) (div_pos hε hcpos)] with s hfs
    have hid : c * f q - c * f s - c * df * ((q - s : ℝ) : ℂ) =
        c * (f q - f s - df * ((q - s : ℝ) : ℂ)) := by ring
    rw [hid, norm_mul]
    calc
      ‖c‖ * ‖f q - f s - df * ((q - s : ℝ) : ℂ)‖ ≤ ‖c‖ * (ε / ‖c‖ * |q - s|) := by gcongr
      _ = ε * |q - s| := by field_simp [hcpos.ne']

/-- Subtraction rule for `HasNablaDerivAt`. -/
theorem HasNablaDerivAt.sub {α β : ℝ} {f g : ℝ → ℂ} {df dg : ℂ} {t : ℝ}
    (hf : HasNablaDerivAt α β f df t) (hg : HasNablaDerivAt α β g dg t) :
    HasNablaDerivAt α β (fun s ↦ f s - g s) (df - dg) t := by
  simpa [sub_eq_add_neg] using hf.add (by simpa using hg.const_mul (-1))

/-- Nabla product rule `(f g)^∇(t) = f(t) g^∇(t) + f^∇(t) g(ρ(t))`. -/
theorem HasNablaDerivAt.mul {α β : ℝ} {f g : ℝ → ℂ} {df dg : ℂ} {t : ℝ}
    (ht : t ∈ timeScale α β) (hf : HasNablaDerivAt α β f df t)
    (hg : HasNablaDerivAt α β g dg t) :
    HasNablaDerivAt α β (fun s ↦ f s * g s) (f t * dg + df * g (backwardJump α β t)) t := by
  intro ε hε
  set q := backwardJump α β t
  let ε₁ := ε / (3 * (‖g q‖ + 1))
  let ε₂ := ε / (3 * (‖f t‖ + 2))
  let η := min 1 (ε / (3 * (‖dg‖ + 1)))
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hη : 0 < η := by positivity
  have hcont : ContinuousWithinAt f (timeScale α β) t := hf.continuousWithinAt ht
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont η hη
  filter_upwards [hf ε₁ hε₁, hg ε₂ hε₂, nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ),
    self_mem_nhdsWithin] with s hfs hgs hsball hsS
  rw [Metric.mem_ball] at hsball
  have hdist : ‖f s - f t‖ < η := by simpa [dist_eq_norm] using hball hsS hsball
  have hft_one : ‖f s - f t‖ ≤ 1 := hdist.le.trans (min_le_left _ _)
  have hft_dg : ‖f s - f t‖ ≤ ε / (3 * (‖dg‖ + 1)) := hdist.le.trans (min_le_right _ _)
  have hfs_norm : ‖f s‖ ≤ ‖f t‖ + 1 := by
    have : ‖f s‖ ≤ ‖f t‖ + ‖f s - f t‖ := norm_le_insert' (f s) (f t)
    linarith
  have hid : f q * g q - f s * g s - (f t * dg + df * g q) * ((q - s : ℝ) : ℂ) =
      (f q - f s - df * ((q - s : ℝ) : ℂ)) * g q +
        f s * (g q - g s - dg * ((q - s : ℝ) : ℂ)) +
        (f s - f t) * dg * ((q - s : ℝ) : ℂ) := by ring
  have b1 : ‖(f q - f s - df * ((q - s : ℝ) : ℂ)) * g q‖ ≤ ε / 3 * |q - s| := by
    rw [norm_mul]
    calc
      ‖f q - f s - df * ((q - s : ℝ) : ℂ)‖ * ‖g q‖
          ≤ (ε₁ * |q - s|) * (‖g q‖ + 1) := by gcongr; linarith
      _ = ε / 3 * |q - s| := by
          have hne : (‖g q‖ + 1) ≠ 0 := by positivity
          dsimp [ε₁]; field_simp [hne]
  have b2 : ‖f s * (g q - g s - dg * ((q - s : ℝ) : ℂ))‖ ≤ ε / 3 * |q - s| := by
    rw [norm_mul]
    calc
      ‖f s‖ * ‖g q - g s - dg * ((q - s : ℝ) : ℂ)‖
          ≤ (‖f t‖ + 2) * (ε₂ * |q - s|) := by gcongr; linarith
      _ = ε / 3 * |q - s| := by
          have hne : (‖f t‖ + 2) ≠ 0 := by positivity
          dsimp [ε₂]; field_simp [hne]
  have b3 : ‖(f s - f t) * dg * ((q - s : ℝ) : ℂ)‖ ≤ ε / 3 * |q - s| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖f s - f t‖ * ‖dg‖ * |q - s|
          ≤ (ε / (3 * (‖dg‖ + 1))) * (‖dg‖ + 1) * |q - s| := by gcongr; linarith
      _ = ε / 3 * |q - s| := by
          have hne : (‖dg‖ + 1) ≠ 0 := by positivity
          field_simp [hne]
  rw [hid]
  calc
    ‖(f q - f s - df * ((q - s : ℝ) : ℂ)) * g q +
        f s * (g q - g s - dg * ((q - s : ℝ) : ℂ)) +
        (f s - f t) * dg * ((q - s : ℝ) : ℂ)‖
        ≤ ‖(f q - f s - df * ((q - s : ℝ) : ℂ)) * g q +
            f s * (g q - g s - dg * ((q - s : ℝ) : ℂ))‖ +
          ‖(f s - f t) * dg * ((q - s : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖(f q - f s - df * ((q - s : ℝ) : ℂ)) * g q‖ +
          ‖f s * (g q - g s - dg * ((q - s : ℝ) : ℂ))‖) +
          ‖(f s - f t) * dg * ((q - s : ℝ) : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε / 3 * |q - s| + ε / 3 * |q - s| + ε / 3 * |q - s| :=
        add_le_add (add_le_add b1 b2) b3
    _ = ε * |q - s| := by ring

/-- Nabla reciprocal rule `(f⁻¹)^∇(t) = -f^∇(t) / (f(t) f(ρ(t)))`. -/
theorem HasNablaDerivAt.inv {α β : ℝ} {f : ℝ → ℂ} {df : ℂ} {t : ℝ}
    (ht : t ∈ timeScale α β) (hf : HasNablaDerivAt α β f df t)
    (hft : f t ≠ 0) (hfq : f (backwardJump α β t) ≠ 0) :
    HasNablaDerivAt α β (fun s ↦ (f s)⁻¹) (-df / (f t * f (backwardJump α β t))) t := by
  intro ε hε
  set q := backwardJump α β t
  have hft_pos : 0 < ‖f t‖ := norm_pos_iff.mpr hft
  have hfq_pos : 0 < ‖f q‖ := norm_pos_iff.mpr hfq
  let m := ‖f q‖ * (‖f t‖ / 2)
  have hm_pos : 0 < m := by positivity
  let ε₁ := ε / 2 * m
  let η := min (‖f t‖ / 2) (ε / 2 * (‖f t‖ * m) / (‖df‖ + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hη : 0 < η := by positivity
  have hcont : ContinuousWithinAt f (timeScale α β) t := hf.continuousWithinAt ht
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont η hη
  filter_upwards [hf ε₁ hε₁, nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin]
    with s hfs hsball hsS
  rw [Metric.mem_ball] at hsball
  have hdist : ‖f s - f t‖ < η := by simpa [dist_eq_norm] using hball hsS hsball
  have hft_half : ‖f s - f t‖ < ‖f t‖ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hft_df : ‖f s - f t‖ ≤ ε / 2 * (‖f t‖ * m) / (‖df‖ + 1) :=
    hdist.le.trans (min_le_right _ _)
  have hfs_lower : ‖f t‖ / 2 ≤ ‖f s‖ := by
    have : ‖f t‖ ≤ ‖f s‖ + ‖f t - f s‖ := norm_le_insert' (f t) (f s)
    rw [norm_sub_rev] at this
    linarith
  have hfs_pos : 0 < ‖f s‖ := lt_of_lt_of_le (half_pos hft_pos) hfs_lower
  have hfs_ne : f s ≠ 0 := norm_ne_zero_iff.mp hfs_pos.ne'
  have hm_le : m ≤ ‖f q‖ * ‖f s‖ := mul_le_mul_of_nonneg_left hfs_lower hfq_pos.le
  have hid : (f q)⁻¹ - (f s)⁻¹ - (-df / (f t * f q)) * ((q - s : ℝ) : ℂ) =
      -(f q - f s - df * ((q - s : ℝ) : ℂ)) / (f q * f s) +
        df * ((q - s : ℝ) : ℂ) * (f s - f t) / (f t * f q * f s) := by
    field_simp [hfq, hft, hfs_ne]
    ring
  have b1 : ‖-(f q - f s - df * ((q - s : ℝ) : ℂ)) / (f q * f s)‖ ≤ ε / 2 * |q - s| := by
    rw [norm_div, norm_neg, norm_mul]
    calc
      ‖f q - f s - df * ((q - s : ℝ) : ℂ)‖ / (‖f q‖ * ‖f s‖)
          ≤ (ε₁ * |q - s|) / m := div_le_div₀ (by positivity) hfs hm_pos hm_le
      _ = ε / 2 * |q - s| := by dsimp [ε₁]; field_simp [hm_pos.ne']
  have b2 : ‖df * ((q - s : ℝ) : ℂ) * (f s - f t) / (f t * f q * f s)‖ ≤ ε / 2 * |q - s| := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul]
    have hden_le : ‖f t‖ * m ≤ ‖f t‖ * ‖f q‖ * ‖f s‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm_le hft_pos.le
    have hnum_le : ‖df‖ * |q - s| * ‖f s - f t‖ ≤
        ((‖df‖ + 1) * (ε / 2 * (‖f t‖ * m) / (‖df‖ + 1))) * |q - s| := by
      have : ‖df‖ * ‖f s - f t‖ ≤ (‖df‖ + 1) * (ε / 2 * (‖f t‖ * m) / (‖df‖ + 1)) := by
        gcongr; linarith
      nlinarith [abs_nonneg (q - s)]
    calc
      ‖df‖ * |q - s| * ‖f s - f t‖ / (‖f t‖ * ‖f q‖ * ‖f s‖)
          ≤ ((‖df‖ + 1) * (ε / 2 * (‖f t‖ * m) / (‖df‖ + 1)) * |q - s|) / (‖f t‖ * m) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
      _ = ε / 2 * |q - s| := by
          have h1 : (‖df‖ + 1) ≠ 0 := by positivity
          have h2 : ‖f t‖ * m ≠ 0 := by positivity
          field_simp [h1, h2]
  rw [hid]
  calc
    ‖-(f q - f s - df * ((q - s : ℝ) : ℂ)) / (f q * f s) +
        df * ((q - s : ℝ) : ℂ) * (f s - f t) / (f t * f q * f s)‖
        ≤ ‖-(f q - f s - df * ((q - s : ℝ) : ℂ)) / (f q * f s)‖ +
          ‖df * ((q - s : ℝ) : ℂ) * (f s - f t) / (f t * f q * f s)‖ := norm_add_le _ _
    _ ≤ ε / 2 * |q - s| + ε / 2 * |q - s| := add_le_add b1 b2
    _ = ε * |q - s| := by ring

/-- Nabla quotient rule `(f / g)^∇(t) = (f^∇(t) g(t) - f(t) g^∇(t)) / (g(t) g(ρ(t)))`. -/
theorem HasNablaDerivAt.div {α β : ℝ} {f g : ℝ → ℂ} {df dg : ℂ} {t : ℝ}
    (ht : t ∈ timeScale α β) (hf : HasNablaDerivAt α β f df t)
    (hg : HasNablaDerivAt α β g dg t) (hgt : g t ≠ 0) (hgq : g (backwardJump α β t) ≠ 0) :
    HasNablaDerivAt α β (fun s ↦ f s / g s)
      ((df * g t - f t * dg) / (g t * g (backwardJump α β t))) t := by
  have hmul := hf.mul ht (hg.inv ht hgt hgq)
  have halg : f t * (-dg / (g t * g (backwardJump α β t))) + df * (g (backwardJump α β t))⁻¹ =
      (df * g t - f t * dg) / (g t * g (backwardJump α β t)) := by
    field_simp [hgt, hgq]
    ring
  rw [halg] at hmul
  simpa only [div_eq_mul_inv] using hmul

/-- At `t = 0`, nabla differentiability agrees with `HasDerivWithinAt` on `timeScale α β`. -/
theorem hasNablaDerivAt_zero_iff {α β : ℝ} {x : ℝ → ℂ} {d : ℂ} :
    HasNablaDerivAt α β x d 0 ↔ HasDerivWithinAt x d (timeScale α β) 0 := by
  rw [HasNablaDerivAt, backwardJump_zero, hasDerivWithinAt_iff_tendsto]
  simp only [Metric.tendsto_nhds, dist_zero_right]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with s hs
    have hnorm : ‖(s - 0 : ℝ)‖⁻¹ * ‖x s - x 0 - (s - 0) • d‖ ≤ ε / 2 := by
      rcases eq_or_ne s 0 with rfl | hst
      · rw [sub_self, norm_zero, inv_zero, zero_mul]
        exact (half_pos hε).le
      · have hpos : 0 < |0 - s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
        have hswap : ‖x s - x 0 - (s - 0) • d‖ = ‖x 0 - x s - d * ((0 - s : ℝ) : ℂ)‖ := by
          rw [← norm_neg]
          congr 1
          rw [Complex.real_smul]
          push_cast
          ring
        rw [Real.norm_eq_abs, abs_sub_comm, hswap, inv_mul_le_iff₀ hpos]
        simpa [mul_comm] using hs
    have hnonneg : 0 ≤ ‖(s - 0 : ℝ)‖⁻¹ * ‖x s - x 0 - (s - 0) • d‖ := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    linarith
  · intro h ε hε
    filter_upwards [h ε hε] with s hs
    rcases eq_or_ne s 0 with rfl | hst
    · simp
    · have hpos : 0 < |0 - s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
      have hswap : ‖x 0 - x s - d * ((0 - s : ℝ) : ℂ)‖ = ‖x s - x 0 - (s - 0) • d‖ := by
        rw [← norm_neg]
        congr 1
        rw [Complex.real_smul]
        push_cast
        ring
      have hnonneg : 0 ≤ ‖(s - 0 : ℝ)‖⁻¹ * ‖x s - x 0 - (s - 0) • d‖ := by positivity
      rw [Real.norm_of_nonneg hnonneg, Real.norm_eq_abs, abs_sub_comm] at hs
      have hs' : ‖x s - x 0 - (s - 0) • d‖ ≤ ε * |0 - s| := by
        have := (inv_mul_le_iff₀ hpos).mp hs.le
        linarith
      rwa [hswap]

/-- At `t = 0`, nabla differentiability agrees with `HasDerivWithinAt` on `[0, α]`. -/
theorem hasNablaDerivAt_zero_iff_Icc {α β : ℝ} {x : ℝ → ℂ} {d : ℂ} (hα : 0 < α) (hβ : 0 < β) :
    HasNablaDerivAt α β x d 0 ↔ HasDerivWithinAt x d (Set.Icc 0 α) 0 := by
  have h0Icc : (0 : ℝ) ∈ Set.Icc ((0 : ℕ) * (α + β)) ((0 : ℕ) * (α + β) + α) := by
    simp [hα.le]
  have hnhds := nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ h0Icc
  simp only [Nat.cast_zero, zero_mul, zero_add] at hnhds
  rw [hasNablaDerivAt_zero_iff, hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto, hnhds]

/-- At left-dense points `k (α + β) + j` (`j ∈ (0, α]`), nabla differentiability agrees with
`HasDerivWithinAt` on `timeScale α β`. -/
theorem hasNablaDerivAt_iff_hasDerivWithinAt_of_pos_offset {α β j : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (hj : j ∈ Set.Ioc 0 α) :
    HasNablaDerivAt α β x d ((k : ℝ) * (α + β) + j) ↔
      HasDerivWithinAt x d (timeScale α β) ((k : ℝ) * (α + β) + j) := by
  set t := (k : ℝ) * (α + β) + j
  rw [HasNablaDerivAt, backwardJump_of_pos_offset hα hβ k hj, hasDerivWithinAt_iff_tendsto]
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

/-- At left-dense points `k (α + β) + j` (`j ∈ (0, α]`), nabla differentiability agrees with
`HasDerivWithinAt` on `[k (α + β), k (α + β) + α]`. -/
theorem hasNablaDerivAt_iff_hasDerivWithinAt_Icc_of_pos_offset {α β j : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (hj : j ∈ Set.Ioc 0 α) :
    HasNablaDerivAt α β x d ((k : ℝ) * (α + β) + j) ↔
      HasDerivWithinAt x d (Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α))
        ((k : ℝ) * (α + β) + j) := by
  have htIcc : (k : ℝ) * (α + β) + j ∈ Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α) :=
    ⟨by linarith [hj.1], by linarith [hj.2]⟩
  rw [hasNablaDerivAt_iff_hasDerivWithinAt_of_pos_offset hα hβ k hj, hasDerivWithinAt_iff_tendsto,
    hasDerivWithinAt_iff_tendsto, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ htIcc]

/-- At positive left-scattered endpoints `t = k (α + β)` (`1 ≤ k`), nabla differentiability is
equivalent to continuity within `timeScale α β` together with `d = (x t - x (t - β)) / β`. -/
theorem hasNablaDerivAt_iff_of_left_endpoint {α β : ℝ} {x : ℝ → ℂ} {d : ℂ}
    (hα : 0 < α) (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) :
    HasNablaDerivAt α β x d ((k : ℝ) * (α + β)) ↔
      ContinuousWithinAt x (timeScale α β) ((k : ℝ) * (α + β)) ∧
        d = (x ((k : ℝ) * (α + β)) - x ((k : ℝ) * (α + β) - β)) / (β : ℂ) := by
  set t := (k : ℝ) * (α + β)
  have ht : t ∈ timeScale α β := mul_period_mem_timeScale hα.le k
  have hjump : backwardJump α β t = t - β := backwardJump_of_left_endpoint hα hβ hk
  constructor
  · intro h
    refine ⟨h.continuousWithinAt ht, ?_⟩
    have hjump_eq := h.jump_sub ht
    rw [hjump] at hjump_eq
    have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    rw [eq_div_iff hb]
    have hsub : ((t - β - t : ℝ) : ℂ) = -(β : ℂ) := by push_cast; ring
    rw [hsub] at hjump_eq
    calc
      d * (β : ℂ) = -(d * -(β : ℂ)) := by ring
      _ = -(x (t - β) - x t) := by rw [hjump_eq]
      _ = x t - x (t - β) := by ring
  · rintro ⟨hcont, rfl⟩ ε hε
    set d : ℂ := (x t - x (t - β)) / (β : ℂ)
    have hjump_eq : d * ((t - β - t : ℝ) : ℂ) = x (t - β) - x t := by
      dsimp [d]
      have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      have hsub : ((t - β - t : ℝ) : ℂ) = -(β : ℂ) := by push_cast; ring
      rw [hsub, div_mul_eq_mul_div, mul_neg, neg_div, mul_div_cancel_right₀ _ hb]
      ring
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
    have hqs_lower : β / 2 ≤ |t - β - s| := by
      have : β ≤ |t - β - s| + |s - t| := by
        have := abs_sub_le (t - β) s t
        have habs : |t - β - t| = β := by
          have : t - β - t = -β := by ring
          rw [this, abs_neg, abs_of_pos hβ]
        rwa [habs] at this
      linarith
    have hid : x (t - β) - x s - d * ((t - β - s : ℝ) : ℂ) =
        (x t - x s) + d * ((s - t : ℝ) : ℂ) := by
      calc
        x (t - β) - x s - d * ((t - β - s : ℝ) : ℂ)
            = (x (t - β) - x t) + (x t - x s) -
                d * ((t - β - t : ℝ) : ℂ) + d * ((s - t : ℝ) : ℂ) := by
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
      _ ≤ ε * |t - β - s| := by gcongr

/-- Value of the nabla derivative `x^∇(t)` on `timeScale α β`. -/
noncomputable def nablaDeriv (α β : ℝ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 < t ∧ stepOffset α β t = 0 then (x t - x (t - β)) / (β : ℂ)
  else derivWithin x (timeScale α β) t

theorem nablaDeriv_def (α β : ℝ) (x : ℝ → ℂ) (t : ℝ) :
    nablaDeriv α β x t =
      if 0 < t ∧ stepOffset α β t = 0 then (x t - x (t - β)) / (β : ℂ)
      else derivWithin x (timeScale α β) t := by rfl

/-- If `HasNablaDerivAt α β x d t` holds on `timeScale α β`, then `nablaDeriv α β x t = d`. -/
theorem HasNablaDerivAt.nablaDeriv_eq {α β : ℝ} {x : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β) (h : HasNablaDerivAt α β x d t) :
    nablaDeriv α β x t = d := by
  by_cases hcond : 0 < t ∧ stepOffset α β t = 0
  · obtain ⟨htpos, hj0⟩ := hcond
    rw [nablaDeriv, ite_eq_left ⟨htpos, hj0⟩]
    set k := stepIndex α β t
    have ht_eq : t = (k : ℝ) * (α + β) := by
      have := (stepIndex_mul_add_stepOffset α β t).symm
      linarith
    have hk : 1 ≤ k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      rw [hkeq] at ht_eq; simp at ht_eq; linarith
    rw [ht_eq] at h ⊢
    exact ((hasNablaDerivAt_iff_of_left_endpoint hα hβ hk).mp h).2.symm
  · rw [nablaDeriv, ite_eq_right hcond]
    have hj := stepOffset_mem_Icc hα hβ ht
    set k := stepIndex α β t
    set j := stepOffset α β t
    have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
    have hderiv : HasDerivWithinAt x d (timeScale α β) t := by
      rcases eq_or_lt_of_le hj.1 with heq | hlt
      · have ht0 : t = 0 := by
          by_contra htne
          have htpos : 0 < t := lt_of_le_of_ne (nonneg_of_mem_timeScale hα.le hβ.le ht)
            (Ne.symm htne)
          exact hcond ⟨htpos, heq.symm⟩
        rw [ht0] at h ⊢
        exact hasNablaDerivAt_zero_iff.mp h
      · rw [ht_eq] at h ⊢
        exact (hasNablaDerivAt_iff_hasDerivWithinAt_of_pos_offset hα hβ k ⟨hlt, hj.2⟩).mp h
    exact hderiv.derivWithin (uniqueDiffWithinAt_timeScale hα hβ ht)

/-- Predicate that `x : ℝ → ℂ` is nabla differentiable at every point of `timeScale α β`. -/
def IsNablaDifferentiableOn (α β : ℝ) (x : ℝ → ℂ) : Prop :=
  ∀ t ∈ timeScale α β, HasNablaDerivAt α β x (nablaDeriv α β x t) t

theorem isNablaDifferentiableOn_def (α β : ℝ) (x : ℝ → ℂ) :
    IsNablaDifferentiableOn α β x =
      ∀ t ∈ timeScale α β, HasNablaDerivAt α β x (nablaDeriv α β x t) t := by rfl

@[simp, grind =]
theorem isNablaDifferentiableOn_iff (α β : ℝ) (x : ℝ → ℂ) :
    IsNablaDifferentiableOn α β x ↔
      ∀ t ∈ timeScale α β, HasNablaDerivAt α β x (nablaDeriv α β x t) t := by rfl

/-- Solution predicate for the homogeneous nabla dynamic equation `x^∇(t) = λ x(t)` on
`timeScale α β`. -/
def IsNablaSolution (α β : ℝ) (lam : ℂ) (x : ℝ → ℂ) : Prop :=
  ∀ t ∈ timeScale α β, HasNablaDerivAt α β x (lam * x t) t

theorem isNablaSolution_def (α β : ℝ) (lam : ℂ) (x : ℝ → ℂ) :
    IsNablaSolution α β lam x = ∀ t ∈ timeScale α β, HasNablaDerivAt α β x (lam * x t) t := by rfl

@[simp, grind =]
theorem isNablaSolution_iff (α β : ℝ) (lam : ℂ) (x : ℝ → ℂ) :
    IsNablaSolution α β lam x ↔ ∀ t ∈ timeScale α β, HasNablaDerivAt α β x (lam * x t) t := by rfl

end Papers.arxiv_2606_02635
