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

public import Mathlib.Analysis.Real.Sqrt

/-!
# Admissible Parameter Regimes for TRIGA: Systems $(\mathcal{K}_0)$ and $(\mathcal{K}_1)$

Formalization of the Tikhonov-schedule decay system $(\mathcal{K}_0)$
(`\eqref{condition:tikhonov-sequence}`), the constant-parameter necessary system $(\mathcal{K}_1)$
(, `\eqref{condition:constant-parameter}`), and the
five-case quadratic solution analysis for condition `(iii)` of $(\mathcal{K}_1)$
(`\eqref{condition:K1_ii}`) from Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`).

## Main declarations

* **Decay system $(\mathcal{K}_0)$**: `Papers.arxiv_2601_23035.TrigaK0`,
  `Papers.arxiv_2601_23035.trigaK0_def`, `Papers.arxiv_2601_23035.trigaK0_iff`,
  `Papers.arxiv_2601_23035.TrigaK0.delta_pos`, `Papers.arxiv_2601_23035.TrigaK0.a_pos`,
  `Papers.arxiv_2601_23035.TrigaK0.b_pos`, `Papers.arxiv_2601_23035.TrigaK0.q_pos`,
  `Papers.arxiv_2601_23035.TrigaK0.lam_pos`, `Papers.arxiv_2601_23035.TrigaK0.lam_lt_delta`,
  `Papers.arxiv_2601_23035.TrigaK0.cond_i`, `Papers.arxiv_2601_23035.TrigaK0.cond_ii`,
  `Papers.arxiv_2601_23035.TrigaK0.cond_iii`, `Papers.arxiv_2601_23035.TrigaK0.cond_iv`,
  `Papers.arxiv_2601_23035.TrigaK0.mono_k0`.
* **Constant-parameter system $(\mathcal{K}_1)$**: `Papers.arxiv_2601_23035.TrigaK1`,
  `Papers.arxiv_2601_23035.trigaK1_def`, `Papers.arxiv_2601_23035.trigaK1_iff`,
  `Papers.arxiv_2601_23035.TrigaK1.delta_pos`, `Papers.arxiv_2601_23035.TrigaK1.a_pos`,
  `Papers.arxiv_2601_23035.TrigaK1.b_pos`, `Papers.arxiv_2601_23035.TrigaK1.q_pos`,
  `Papers.arxiv_2601_23035.TrigaK1.lam_pos`, `Papers.arxiv_2601_23035.TrigaK1.lower_lt_lam`,
  `Papers.arxiv_2601_23035.TrigaK1.lam_lt_delta`, `Papers.arxiv_2601_23035.TrigaK1.cond_ii`,
  `Papers.arxiv_2601_23035.TrigaK1.cond_iii`, `Papers.arxiv_2601_23035.TrigaK1.cond_iv`,
  `Papers.arxiv_2601_23035.trigaK1_of_trigaK0`.
* **Quadratic solution analysis**: `Papers.arxiv_2601_23035.lambdaMinus`,
  `Papers.arxiv_2601_23035.lambdaMinus_def`, `Papers.arxiv_2601_23035.lambdaPlus`,
  `Papers.arxiv_2601_23035.lambdaPlus_def`, `Papers.arxiv_2601_23035.lambdaZero`,
  `Papers.arxiv_2601_23035.lambdaZero_def`,
  `Papers.arxiv_2601_23035.quad_cond_iii_iff_of_b_eq_one`,
  `Papers.arxiv_2601_23035.quad_cond_iii_iff_of_b_lt_one`,
  `Papers.arxiv_2601_23035.quad_cond_iii_iff_of_b_gt_one_of_gt`,
  `Papers.arxiv_2601_23035.quad_cond_iii_iff_of_b_gt_one_of_eq`,
  `Papers.arxiv_2601_23035.quad_cond_iii_iff_of_b_gt_one_of_lt`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
* `\eqref{condition:tikhonov-sequence}` (lines 458–468): `TrigaK0` and its API.
*  / `\eqref{condition:constant-parameter}` (lines
  763–806): `TrigaK1`, `trigaK1_of_trigaK0`.
* `\eqref{condition:K1_ii}` (lines 807–849): `lambdaMinus`, `lambdaPlus`, `lambdaZero`, and
  `quad_cond_iii_iff_of_*`.

## Formalization Notes

None in this module (the parameter table Row 5 discrepancy appears in `ParameterTable.lean`).
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Set
open scoped Topology

/-! ### Condition $(\mathcal{K}_0)$ -/

/-- The Tikhonov-sequence admissibility system $(\mathcal{K}_0)$ for parameters
`(δ s L : ℝ)`, schedule `ε : ℕ → ℝ`, starting index `k₀ : ℕ`, and positive constants
`a, b, q, lam` with `lam < δ`. -/
def TrigaK0 (δ s L : ℝ) (ε : ℕ → ℝ) (k₀ : ℕ) (a b q lam : ℝ) : Prop :=
  0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧ 0 < lam ∧ lam < δ ∧ ∀ k ≥ k₀,
    (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
      δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k) ≤ 0 ∧
    (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1 ≤ 0 ∧
    (1 + a * (1 - q)) * lam / a - δ +
      (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
      q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)) ≤ 0 ∧
    L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) ≤ 0

/-- Definitional equality unfolding `TrigaK0`. -/
theorem trigaK0_def (δ s L : ℝ) (ε : ℕ → ℝ) (k₀ : ℕ) (a b q lam : ℝ) :
    TrigaK0 δ s L ε k₀ a b q lam =
      (0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧ 0 < lam ∧ lam < δ ∧ ∀ k ≥ k₀,
        (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
          δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k) ≤ 0 ∧
        (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1 ≤ 0 ∧
        (1 + a * (1 - q)) * lam / a - δ +
          (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
          q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)) ≤ 0 ∧
        L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) ≤ 0) := by
  rfl

@[simp, grind =]
theorem trigaK0_iff {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ} :
    TrigaK0 δ s L ε k₀ a b q lam ↔
      0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧ 0 < lam ∧ lam < δ ∧ ∀ k ≥ k₀,
        (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
          δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k) ≤ 0 ∧
        (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1 ≤ 0 ∧
        (1 + a * (1 - q)) * lam / a - δ +
          (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
          q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)) ≤ 0 ∧
        L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) ≤ 0 := by
  exact Iff.rfl

/-- Positivity of `δ` from `TrigaK0`. -/
theorem TrigaK0.delta_pos {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) : 0 < δ :=
  h.1

/-- Positivity of `a` from `TrigaK0`. -/
theorem TrigaK0.a_pos {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) : 0 < a :=
  h.2.1

/-- Positivity of `b` from `TrigaK0`. -/
theorem TrigaK0.b_pos {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) : 0 < b :=
  h.2.2.1

/-- Positivity of `q` from `TrigaK0`. -/
theorem TrigaK0.q_pos {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) : 0 < q :=
  h.2.2.2.1

/-- Positivity of `lam` from `TrigaK0`. -/
theorem TrigaK0.lam_pos {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) : 0 < lam :=
  h.2.2.2.2.1

/-- Upper bound `lam < δ` from `TrigaK0`. -/
theorem TrigaK0.lam_lt_delta {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) : lam < δ :=
  h.2.2.2.2.2.1

/-- Condition `(i)` of `TrigaK0` for `k ≥ k₀`. -/
theorem TrigaK0.cond_i {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) {k : ℕ} (hk : k₀ ≤ k) :
    (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
      δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k) ≤ 0 :=
  (h.2.2.2.2.2.2 k hk).1

/-- Condition `(ii)` of `TrigaK0` for `k ≥ k₀`. -/
theorem TrigaK0.cond_ii {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) {k : ℕ} (hk : k₀ ≤ k) :
    (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1 ≤ 0 :=
  (h.2.2.2.2.2.2 k hk).2.1

/-- Condition `(iii)` of `TrigaK0` for `k ≥ k₀`. -/
theorem TrigaK0.cond_iii {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) {k : ℕ} (hk : k₀ ≤ k) :
    (1 + a * (1 - q)) * lam / a - δ +
      (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
      q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)) ≤ 0 :=
  (h.2.2.2.2.2.2 k hk).2.2.1

/-- Condition `(iv)` of `TrigaK0` for `k ≥ k₀`. -/
theorem TrigaK0.cond_iv {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) {k : ℕ} (hk : k₀ ≤ k) :
    L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) ≤ 0 :=
  (h.2.2.2.2.2.2 k hk).2.2.2

/-- Increasing the threshold index preserves `TrigaK0`. -/
theorem TrigaK0.mono_k0 {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ k₁ : ℕ} {a b q lam : ℝ}
    (h : TrigaK0 δ s L ε k₀ a b q lam) (hk : k₀ ≤ k₁) :
    TrigaK0 δ s L ε k₁ a b q lam :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun k hk₁ ↦ h.2.2.2.2.2.2 k (hk.trans hk₁)⟩

/-! ### Condition $(\mathcal{K}_1)$ and necessity from $(\mathcal{K}_0)$ -/

/-- The constant-parameter constraint system $(\mathcal{K}_1)$ necessary for $(\mathcal{K}_0)$
under vanishing nonincreasing positive Tikhonov sequences. -/
def TrigaK1 (δ s L a b q lam : ℝ) : Prop :=
  0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧ 0 < lam ∧
    (1 + q) / (2 + q) * δ < lam ∧ lam < δ ∧
    (1 + a * (1 - q)) * lam - a * δ < 0 ∧
    (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0 ∧
    L * s < q / (q + 1)

/-- Definitional equality unfolding `TrigaK1`. -/
theorem trigaK1_def (δ s L a b q lam : ℝ) :
    TrigaK1 δ s L a b q lam =
      (0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧ 0 < lam ∧
        (1 + q) / (2 + q) * δ < lam ∧ lam < δ ∧
        (1 + a * (1 - q)) * lam - a * δ < 0 ∧
        (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0 ∧
        L * s < q / (q + 1)) := by
  rfl

@[simp, grind =]
theorem trigaK1_iff {δ s L a b q lam : ℝ} :
    TrigaK1 δ s L a b q lam ↔
      0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < q ∧ 0 < lam ∧
        (1 + q) / (2 + q) * δ < lam ∧ lam < δ ∧
        (1 + a * (1 - q)) * lam - a * δ < 0 ∧
        (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0 ∧
        L * s < q / (q + 1) := by
  exact Iff.rfl

/-- Positivity of `δ` from `TrigaK1`. -/
theorem TrigaK1.delta_pos {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) : 0 < δ :=
  h.1

/-- Positivity of `a` from `TrigaK1`. -/
theorem TrigaK1.a_pos {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) : 0 < a :=
  h.2.1

/-- Positivity of `b` from `TrigaK1`. -/
theorem TrigaK1.b_pos {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) : 0 < b :=
  h.2.2.1

/-- Positivity of `q` from `TrigaK1`. -/
theorem TrigaK1.q_pos {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) : 0 < q :=
  h.2.2.2.1

/-- Positivity of `lam` from `TrigaK1`. -/
theorem TrigaK1.lam_pos {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) : 0 < lam :=
  h.2.2.2.2.1

/-- Lower bound `(1 + q) / (2 + q) * δ < lam` from `TrigaK1`. -/
theorem TrigaK1.lower_lt_lam {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) :
    (1 + q) / (2 + q) * δ < lam :=
  h.2.2.2.2.2.1

/-- Upper bound `lam < δ` from `TrigaK1`. -/
theorem TrigaK1.lam_lt_delta {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) : lam < δ :=
  h.2.2.2.2.2.2.1

/-- Condition `(ii)` of `TrigaK1`. -/
theorem TrigaK1.cond_ii {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) :
    (1 + a * (1 - q)) * lam - a * δ < 0 :=
  h.2.2.2.2.2.2.2.1

/-- Condition `(iii)` of `TrigaK1`. -/
theorem TrigaK1.cond_iii {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) :
    (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0 :=
  h.2.2.2.2.2.2.2.2.1

/-- Condition `(iv)` of `TrigaK1`. -/
theorem TrigaK1.cond_iv {δ s L a b q lam : ℝ} (h : TrigaK1 δ s L a b q lam) :
    L * s < q / (q + 1) :=
  h.2.2.2.2.2.2.2.2.2

/-- If a positive, nonincreasing sequence `ε : ℕ → ℝ` converging to `0` satisfies `TrigaK0` for
parameters `δ, s, L, a, b, q, lam` with `0 < s` and `0 ≤ L`, then those parameters necessarily
satisfy `TrigaK1`. -/
theorem trigaK1_of_trigaK0 {δ s L : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} {a b q lam : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hK0 : TrigaK0 δ s L ε k₀ a b q lam) : TrigaK1 δ s L a b q lam := by
  have hlim : Tendsto (fun k ↦ δ * Real.sqrt (s * ε k)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ s * ε k) atTop (𝓝 0) := by
      simpa using hε_tendsto.const_mul s
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (s * ε k)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hmul
      rwa [Real.sqrt_zero] at h0
    simpa using hsqrt.const_mul δ
  have hev_lt : ∀ᶠ k in atTop, δ * Real.sqrt (s * ε k) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k, hk_ge, hk_lt⟩ := ((eventually_ge_atTop (max k₀ 1)).and hev_lt).exists
  have hk0 : k₀ ≤ k := (le_max_left k₀ 1).trans hk_ge
  have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans hk_ge
  have hεk : 0 < ε k := hε_pos k hk1
  have hεk1 : 0 < ε (k + 1) := hε_pos (k + 1) (by omega)
  have hε_le : ε (k + 1) ≤ ε k :=
    hε_anti (Set.mem_Ici.mpr hk1) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ k)
  have hsεk : 0 < s * ε k := mul_pos hs hεk
  have hsεk1 : 0 < s * ε (k + 1) := mul_pos hs hεk1
  have hsqrt_pos_k : 0 < Real.sqrt (s * ε k) := Real.sqrt_pos.mpr hsεk
  have hsqrt_pos_k1 : 0 < Real.sqrt (s * ε (k + 1)) := Real.sqrt_pos.mpr hsεk1
  have hden_pos : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hk_lt
  have hden_lt_one : 1 - δ * Real.sqrt (s * ε k) < 1 :=
    sub_lt_self 1 (mul_pos hK0.delta_pos hsqrt_pos_k)
  have hsqrt_le : Real.sqrt (s * ε (k + 1)) ≤ Real.sqrt (s * ε k) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hε_le hs.le)
  have hinv_diff : 0 ≤ 1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hsqrt_pos_k1 hsqrt_le)
  have h_lower : (1 + q) / (2 + q) * δ < lam := by
    have hfrac_gt : δ < δ / (1 - δ * Real.sqrt (s * ε k)) :=
      lt_div_iff₀ hden_pos |>.mpr (mul_lt_of_lt_one_right hK0.delta_pos hden_lt_one)
    have hratio_le : Real.sqrt (ε (k + 1) / ε k) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hεk).mpr hε_le)
    have hci := hK0.cond_i hk0
    have h1q : 0 < 1 + q := by linarith [hK0.q_pos]
    have h2q : 0 < 2 + q := by linarith [hK0.q_pos]
    have hstep1 :
        (1 + q) * (δ - lam) - lam <
          (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
            δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k) := by
      have hmul1 :
          (1 + q) * (δ - lam) <
            (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
              δ / (1 - δ * Real.sqrt (s * ε k)) - lam) :=
        mul_lt_mul_of_pos_left (by linarith) h1q
      have hmul2 : lam * Real.sqrt (ε (k + 1) / ε k) ≤ lam := by
        simpa using mul_le_mul_of_nonneg_left hratio_le hK0.lam_pos.le
      linarith
    have hcomb : (1 + q) * δ < (2 + q) * lam := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2q]
    linarith
  have h_cond_ii : (1 + a * (1 - q)) * lam - a * δ < 0 := by
    have hciii := hK0.cond_iii hk0
    have hq_term : 0 < q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)) :=
      div_pos (mul_pos (mul_pos hK0.q_pos (sq_pos_of_pos hK0.delta_pos)) hsqrt_pos_k1) hden_pos
    have h1q_nonneg : 0 ≤ (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) :=
      mul_nonneg (by linarith [hK0.q_pos]) hinv_diff
    have hdiv_lt : (1 + a * (1 - q)) * lam / a - δ < 0 := by linarith
    have hmul_lt := mul_lt_mul_of_pos_right hdiv_lt hK0.a_pos
    have ha_ne : a ≠ 0 := hK0.a_pos.ne'
    calc
      (1 + a * (1 - q)) * lam - a * δ =
          ((1 + a * (1 - q)) * lam / a - δ) * a := by
        field_simp [ha_ne]
      _ < 0 * a := hmul_lt
      _ = 0 := zero_mul a
  have h_cond_iii : (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0 := by
    have hcii := hK0.cond_ii hk0
    have hdl_pos : 0 < δ * lam := mul_pos hK0.delta_pos hK0.lam_pos
    have hdl_lt : δ * lam < δ * lam / (1 - δ * Real.sqrt (s * ε k)) :=
      lt_div_iff₀ hden_pos |>.mpr (mul_lt_of_lt_one_right hdl_pos hden_lt_one)
    linarith
  have h_cond_iv : L * s < q / (q + 1) := by
    have hciv := hK0.cond_iv hk0
    have hL_nonneg : 0 ≤ L * s * (lam * Real.sqrt (s * ε (k + 1))) :=
      mul_nonneg (mul_nonneg hL hs.le) (mul_nonneg hK0.lam_pos.le hsqrt_pos_k1.le)
    have hqε_pos : 0 < q * (ε k * s) := mul_pos hK0.q_pos (mul_pos hεk hs)
    have hlin : L * s * (q + 1) - q < 0 := by
      have hid :
          L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) =
            (L * s * (q + 1) - q) + L * s * (lam * Real.sqrt (s * ε (k + 1))) + q * (ε k * s) := by
        ring
      linarith
    exact (lt_div_iff₀ (by linarith [hK0.q_pos])).mpr (by linarith)
  exact ⟨hK0.delta_pos, hK0.a_pos, hK0.b_pos, hK0.q_pos, hK0.lam_pos, h_lower, hK0.lam_lt_delta,
    h_cond_ii, h_cond_iii, h_cond_iv⟩

/-! ### Quadratic solution analysis for condition `(iii)` -/

/-- Smaller quadratic root threshold `λ₋` for condition `(iii)` of $(\mathcal{K}_1)$. -/
def lambdaMinus (δ b : ℝ) : ℝ :=
  b / (2 * (b - 1)) * (δ - Real.sqrt (δ ^ 2 + 4 * (1 - b) / b))

/-- Definitional equality unfolding `lambdaMinus`. -/
theorem lambdaMinus_def (δ b : ℝ) :
    lambdaMinus δ b = b / (2 * (b - 1)) * (δ - Real.sqrt (δ ^ 2 + 4 * (1 - b) / b)) := by
  rfl

/-- Larger quadratic root threshold `λ₊` for condition `(iii)` of $(\mathcal{K}_1)$. -/
def lambdaPlus (δ b : ℝ) : ℝ :=
  b / (2 * (b - 1)) * (δ + Real.sqrt (δ ^ 2 + 4 * (1 - b) / b))

/-- Definitional equality unfolding `lambdaPlus`. -/
theorem lambdaPlus_def (δ b : ℝ) :
    lambdaPlus δ b = b / (2 * (b - 1)) * (δ + Real.sqrt (δ ^ 2 + 4 * (1 - b) / b)) := by
  rfl

/-- Double-root threshold `λ₀` when the discriminant vanishes in condition `(iii)` of
$(\mathcal{K}_1)$. -/
def lambdaZero (δ b : ℝ) : ℝ :=
  b * δ / (2 * (b - 1))

/-- Definitional equality unfolding `lambdaZero`. -/
theorem lambdaZero_def (δ b : ℝ) :
    lambdaZero δ b = b * δ / (2 * (b - 1)) := by
  rfl

private lemma quad_cond_iii_eq_mul_roots {δ b lam : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hdisc : 0 ≤ δ ^ 2 + 4 * (1 - b) / b) :
    (1 - b) / b * lam ^ 2 + δ * lam - 1 =
      (1 - b) / b * ((lam - lambdaMinus δ b) * (lam - lambdaPlus δ b)) := by
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  set r := Real.sqrt (δ ^ 2 + 4 * (1 - b) / b)
  have hsq : r ^ 2 = δ ^ 2 + 4 * (1 - b) / b := Real.sq_sqrt hdisc
  have hid : (lam - b / (2 * (b - 1)) * (δ - r)) * (lam - b / (2 * (b - 1)) * (δ + r)) =
      lam ^ 2 - b * δ / (b - 1) * lam + b ^ 2 * (δ ^ 2 - r ^ 2) / (4 * (b - 1) ^ 2) := by
    field_simp [hb1']
    ring
  rw [lambdaMinus_def, lambdaPlus_def]
  change (1 - b) / b * lam ^ 2 + δ * lam - 1 =
    (1 - b) / b * ((lam - b / (2 * (b - 1)) * (δ - r)) * (lam - b / (2 * (b - 1)) * (δ + r)))
  rw [hid, hsq]
  field_simp [hb0, hb1']
  ring

private lemma quad_cond_iii_eq_sq {δ b lam : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (1 - b) / b * lam ^ 2 + δ * lam - 1 =
      (1 - b) / b *
        ((lam - lambdaZero δ b) ^ 2 - (b / (2 * (b - 1))) ^ 2 * (δ ^ 2 + 4 * (1 - b) / b)) := by
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  rw [lambdaZero_def]
  field_simp [hb0, hb1']
  ring

/-- Solution set of condition `(iii)` of $(\mathcal{K}_1)$ when `b = 1` and `0 < δ`. -/
theorem quad_cond_iii_iff_of_b_eq_one {δ b lam : ℝ} (hδ : 0 < δ) (hb : b = 1) :
    (0 < lam ∧ (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0) ↔ lam ∈ Set.Ioo 0 (1 / δ) := by
  subst hb
  simp only [sub_self, zero_div, zero_mul, zero_add, Set.mem_Ioo]
  exact and_congr_right fun _ ↦ by rw [sub_neg, mul_comm δ lam, ← lt_div_iff₀ hδ]

/-- Solution set of condition `(iii)` of $(\mathcal{K}_1)$ when `0 < b < 1` and `0 < δ`. -/
theorem quad_cond_iii_iff_of_b_lt_one {δ b lam : ℝ} (hδ : 0 < δ) (hb0 : 0 < b) (hb1 : b < 1) :
    (0 < lam ∧ (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0) ↔
      lam ∈ Set.Ioo 0 (lambdaMinus δ b) := by
  have h1mb : 0 < 1 - b := sub_pos.mpr hb1
  have hcoeff : 0 < (1 - b) / b := div_pos h1mb hb0
  have hdisc : δ ^ 2 < δ ^ 2 + 4 * (1 - b) / b :=
    lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) h1mb) hb0)
  have hdisc_pos : 0 < δ ^ 2 + 4 * (1 - b) / b := lt_of_le_of_lt (sq_nonneg δ) hdisc
  have hsqrt_gt : δ < Real.sqrt (δ ^ 2 + 4 * (1 - b) / b) :=
    Real.lt_sqrt_of_sq_lt hdisc
  have hpref : b / (2 * (b - 1)) < 0 := div_neg_of_pos_of_neg hb0 (by linarith)
  have hplus_neg : lambdaPlus δ b < 0 := by
    rw [lambdaPlus_def]
    exact mul_neg_of_neg_of_pos hpref (add_pos hδ (lt_trans hδ hsqrt_gt))
  have hminus_pos : 0 < lambdaMinus δ b := by
    rw [lambdaMinus_def]
    exact mul_pos_of_neg_of_neg hpref (sub_neg.mpr hsqrt_gt)
  rw [quad_cond_iii_eq_mul_roots hb0.ne' hb1.ne hdisc_pos.le,
    mul_neg_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hlam, hmul⟩
    rcases hmul with ⟨_, hprod⟩ | ⟨hc_neg, _⟩
    · rcases mul_neg_iff.mp hprod with ⟨_, h2⟩ | ⟨h1, _⟩
      · exfalso
        have hlt2 : lam < lambdaPlus δ b := sub_neg.mp h2
        linarith
      · exact ⟨hlam, sub_neg.mp h1⟩
    · linarith
  · rintro ⟨hlam, hlt⟩
    refine ⟨hlam, Or.inl ⟨hcoeff, ?_⟩⟩
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (hplus_neg.trans hlam))

/-- Solution set of condition `(iii)` of $(\mathcal{K}_1)$ when `0 < δ < 2` and
`4 / (4 - δ ^ 2) < b` (with `1 < b`). -/
theorem quad_cond_iii_iff_of_b_gt_one_of_gt {δ b lam : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hb1 : 1 < b) (hb : 4 / (4 - δ ^ 2) < b) :
    (0 < lam ∧ (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0) ↔ lam ∈ Set.Ioi 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hcoeff : (1 - b) / b < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hb1) hb0
  have h4d : 0 < 4 - δ ^ 2 := sub_pos.mpr (by nlinarith)
  have hmul_gt : 4 < b * (4 - δ ^ 2) := (div_lt_iff₀ h4d).mp hb
  have hdisc_neg : δ ^ 2 + 4 * (1 - b) / b < 0 := by
    have hnum : b * δ ^ 2 + 4 * (1 - b) < 0 := by linarith
    have hid : δ ^ 2 + 4 * (1 - b) / b = (b * δ ^ 2 + 4 * (1 - b)) / b := by
      field_simp [hb0.ne']
    rw [hid]
    exact div_neg_of_neg_of_pos hnum hb0
  rw [quad_cond_iii_eq_sq hb0.ne' hb1.ne', Set.mem_Ioi]
  constructor
  · exact fun h ↦ h.1
  · intro hlam
    refine ⟨hlam, ?_⟩
    have hpref_sq : 0 < (b / (2 * (b - 1))) ^ 2 :=
      sq_pos_of_pos (div_pos hb0 (mul_pos two_pos (sub_pos.mpr hb1)))
    have hinner :
        0 < (lam - lambdaZero δ b) ^ 2 -
          (b / (2 * (b - 1))) ^ 2 * (δ ^ 2 + 4 * (1 - b) / b) :=
      sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg hpref_sq hdisc_neg) (sq_nonneg _))
    exact mul_neg_of_neg_of_pos hcoeff hinner

/-- Solution set of condition `(iii)` of $(\mathcal{K}_1)$ when `0 < δ < 2` and
`b = 4 / (4 - δ ^ 2)` (with `1 < b`). -/
theorem quad_cond_iii_iff_of_b_gt_one_of_eq {δ b lam : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hb1 : 1 < b) (hb : b = 4 / (4 - δ ^ 2)) :
    (0 < lam ∧ (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0) ↔
      lam ∈ Set.Ioi 0 \ {lambdaZero δ b} := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hcoeff : (1 - b) / b < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hb1) hb0
  have h4d : 0 < 4 - δ ^ 2 := sub_pos.mpr (by nlinarith)
  have hdisc_zero : δ ^ 2 + 4 * (1 - b) / b = 0 := by
    have hmul_eq : b * (4 - δ ^ 2) = 4 := (eq_div_iff h4d.ne').mp hb
    have hid : δ ^ 2 + 4 * (1 - b) / b = (b * δ ^ 2 + 4 * (1 - b)) / b := by
      field_simp [hb0.ne']
    rw [hid]
    have hnum : b * δ ^ 2 + 4 * (1 - b) = 0 := by linarith
    simp [hnum]
  rw [quad_cond_iii_eq_sq hb0.ne' hb1.ne', hdisc_zero, mul_zero, sub_zero, Set.mem_sdiff,
    Set.mem_Ioi, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlam, hmul⟩
    refine ⟨hlam, fun heq ↦ ?_⟩
    rw [heq, sub_self, sq, mul_zero, mul_zero] at hmul
    exact lt_irrefl 0 hmul
  · rintro ⟨hlam, hne⟩
    exact ⟨hlam, mul_neg_of_neg_of_pos hcoeff (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩

/-- Solution set of condition `(iii)` of $(\mathcal{K}_1)$ when `1 < b` and either `2 ≤ δ` or
`δ < 2 ∧ b < 4 / (4 - δ ^ 2)`. -/
theorem quad_cond_iii_iff_of_b_gt_one_of_lt {δ b lam : ℝ} (hδ0 : 0 < δ) (hb1 : 1 < b)
    (hcase : 2 ≤ δ ∨ (δ < 2 ∧ b < 4 / (4 - δ ^ 2))) :
    (0 < lam ∧ (1 - b) / b * lam ^ 2 + δ * lam - 1 < 0) ↔
      lam ∈ Set.Ioo 0 (lambdaMinus δ b) ∪ Set.Ioi (lambdaPlus δ b) := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hcoeff : (1 - b) / b < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hb1) hb0
  have hdisc_pos : 0 < δ ^ 2 + 4 * (1 - b) / b := by
    rcases hcase with h2 | ⟨hδ2, hb_lt⟩
    · have hid : δ ^ 2 + 4 * (1 - b) / b = (δ ^ 2 - 4) + 4 / b := by
        field_simp [hb0.ne']; ring
      rw [hid]
      exact add_pos_of_nonneg_of_pos (by nlinarith) (div_pos (by norm_num) hb0)
    · have h4d : 0 < 4 - δ ^ 2 := sub_pos.mpr (by nlinarith)
      have hmul_lt : b * (4 - δ ^ 2) < 4 := (lt_div_iff₀ h4d).mp hb_lt
      have hid : δ ^ 2 + 4 * (1 - b) / b = (b * δ ^ 2 + 4 * (1 - b)) / b := by
        field_simp [hb0.ne']
      rw [hid]
      exact div_pos (by linarith) hb0
  have hdisc_lt : δ ^ 2 + 4 * (1 - b) / b < δ ^ 2 :=
    add_lt_of_neg_right _
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hb1)) hb0)
  have hsqrt_pos : 0 < Real.sqrt (δ ^ 2 + 4 * (1 - b) / b) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_lt : Real.sqrt (δ ^ 2 + 4 * (1 - b) / b) < δ := by
    rw [Real.sqrt_lt' hδ0]
    exact hdisc_lt
  have hpref : 0 < b / (2 * (b - 1)) := div_pos hb0 (mul_pos two_pos (sub_pos.mpr hb1))
  have hminus_lt_plus : lambdaMinus δ b < lambdaPlus δ b := by
    rw [lambdaMinus_def, lambdaPlus_def]
    exact mul_lt_mul_of_pos_left (by linarith) hpref
  have hminus_pos : 0 < lambdaMinus δ b := by
    rw [lambdaMinus_def]
    exact mul_pos hpref (sub_pos.mpr hsqrt_lt)
  have hplus_pos : 0 < lambdaPlus δ b := hminus_pos.trans hminus_lt_plus
  rw [quad_cond_iii_eq_mul_roots hb0.ne' hb1.ne' hdisc_pos.le,
    mul_neg_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨hlam, hmul⟩
    rcases hmul with ⟨hc_pos, _⟩ | ⟨_, hprod⟩
    · linarith
    · rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (sub_pos.mp h2)
      · exact Or.inl ⟨hlam, sub_neg.mp h1⟩
  · rintro (⟨hlam, hlt⟩ | hgt)
    · refine ⟨hlam, Or.inr ⟨hcoeff, ?_⟩⟩
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hlt.trans hminus_lt_plus))
    · refine ⟨hplus_pos.trans hgt, Or.inr ⟨hcoeff, ?_⟩⟩
      exact mul_pos (sub_pos.mpr (hminus_lt_plus.trans hgt)) (sub_pos.mpr hgt)

end

end Papers.arxiv_2601_23035
