module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Jannis Krüger,
   "Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Lojasiewicz
   constraint qualification for Constrained Composite Optimization", arXiv:2606.25567v1,
   https://arxiv.org/abs/2606.25567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25567.Background
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Locally Lipschitz Sparsity-Promoting Surrogate Penalties (MCP and SCAD)

Formalization of separable sparsity-promoting surrogate functions $\varphi(x) = \sum_{i=1}^n
\psi_{\delta_i}(x_i)$ approximating the $\ell_0$-pseudonorm, the structural properties
`(R1)`–`(R3)`, and complete analytical verification (properties `(R1)`–`(R3)`, $C^1$ regularity
outside zero, and global Lipschitz continuity) for the Minmax Concave Penalty (MCP) and Smoothly
Clipped Absolute Deviation (SCAD) families.

## Main declarations

- `Papers.arxiv_2606_25567.separableSurrogate`,
  `Papers.arxiv_2606_25567.IsSparsitySurrogate`: separable surrogate objective and conditions
  `(R1)` (pointwise limit as $\delta \searrow 0$), `(R2)` (evenness, concavity on $[0, \infty)$,
  monotonicity on $[0, \infty)$), and `(R3)` (saturation at $1$ for $|t| \ge \delta$).
- `Papers.arxiv_2606_25567.mcpPenalty`,
  `Papers.arxiv_2606_25567.mcpPenalty_isSparsitySurrogate`,
  `Papers.arxiv_2606_25567.contDiffAt_mcpPenalty_of_ne_zero`,
  `Papers.arxiv_2606_25567.lipschitzWith_mcpPenalty`: MCP surrogate penalty and its
  surrogate, smoothness, and global Lipschitz properties.
- `Papers.arxiv_2606_25567.scadPenalty`,
  `Papers.arxiv_2606_25567.scadPenalty_isSparsitySurrogate`,
  `Papers.arxiv_2606_25567.contDiffAt_scadPenalty_of_ne_zero`,
  `Papers.arxiv_2606_25567.lipschitzWith_scadPenalty`: SCAD surrogate penalty ($a > 2$) and its
  surrogate, smoothness, and global Lipschitz properties.

## Source correspondence

Anchored to `SALM_PLCQ.tex` (`arXiv:2606.25567v1`, Section 4.2):
- Conditions `(R1)`–`(R3)` and separable surrogate sum: `separableSurrogate`,
  `IsSparsitySurrogate`.
- Example `\ref{ex:MCP}`: `mcpPenalty`, `mcpPenalty_isSparsitySurrogate`,
  `contDiffAt_mcpPenalty_of_ne_zero`, `lipschitzWith_mcpPenalty`.
- SCAD example (`a > 2`): `scadPenalty`, `scadPenalty_isSparsitySurrogate`,
  `contDiffAt_scadPenalty_of_ne_zero`, `lipschitzWith_scadPenalty`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2606_25567

/-! ### Separable Sparsity Surrogates and Conditions (R1)–(R3) -/

/-- Separable sparsity-promoting surrogate `φ(x) = ∑ i, ψ (δ i) (x i)` on `ℝ^n`. -/
def separableSurrogate (ψ : ℝ → ℝ → ℝ) {n : ℕ} (δ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ψ (δ i) (x i)

/-- Definitional unfolding of `separableSurrogate`. -/
theorem separableSurrogate_def (ψ : ℝ → ℝ → ℝ) {n : ℕ} (δ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    separableSurrogate ψ δ x = ∑ i : Fin n, ψ (δ i) (x i) := rfl

/-- Characterization of `separableSurrogate`. -/
@[simp, grind =]
theorem separableSurrogate_apply (ψ : ℝ → ℝ → ℝ) {n : ℕ} (δ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    separableSurrogate ψ δ x = ∑ i : Fin n, ψ (δ i) (x i) := rfl

/-- Structural conditions `(R1)`–`(R3)` for a parameterized sparsity surrogate `ψ : ℝ → ℝ → ℝ`:
- Values in `[0, 1]` for `δ > 0`;
- `(R1)`: `ψ δ t → |t|_0` as `δ ↘ 0` for all `t : ℝ`;
- `(R2)`: for `δ > 0`, `ψ δ` is even, concave on `[0, ∞)`, and nondecreasing on `[0, ∞)`;
- `(R3)`: for `δ > 0`, `ψ δ t = 1` whenever `δ ≤ |t|`. -/
def IsSparsitySurrogate (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ δ > 0, ∀ t : ℝ, ψ δ t ∈ Set.Icc 0 1) ∧
  (∀ t : ℝ, Tendsto (fun δ ↦ ψ δ t) (𝓝[>] 0) (𝓝 (l0Scalar t))) ∧
  (∀ δ > 0, (∀ t ≥ 0, ψ δ (-t) = ψ δ t) ∧
    ConcaveOn ℝ (Set.Ici 0) (ψ δ) ∧ MonotoneOn (ψ δ) (Set.Ici 0)) ∧
  (∀ δ > 0, ∀ t : ℝ, δ ≤ |t| → ψ δ t = 1)

/-- Definitional unfolding of `IsSparsitySurrogate`. -/
theorem isSparsitySurrogate_def (ψ : ℝ → ℝ → ℝ) :
    IsSparsitySurrogate ψ =
      ((∀ δ > 0, ∀ t : ℝ, ψ δ t ∈ Set.Icc 0 1) ∧
      (∀ t : ℝ, Tendsto (fun δ ↦ ψ δ t) (𝓝[>] 0) (𝓝 (l0Scalar t))) ∧
      (∀ δ > 0, (∀ t ≥ 0, ψ δ (-t) = ψ δ t) ∧
        ConcaveOn ℝ (Set.Ici 0) (ψ δ) ∧ MonotoneOn (ψ δ) (Set.Ici 0)) ∧
      (∀ δ > 0, ∀ t : ℝ, δ ≤ |t| → ψ δ t = 1)) := rfl

/-- Characterization of `IsSparsitySurrogate`. -/
@[simp, grind =]
theorem isSparsitySurrogate_iff {ψ : ℝ → ℝ → ℝ} :
    IsSparsitySurrogate ψ ↔
      (∀ δ > 0, ∀ t : ℝ, ψ δ t ∈ Set.Icc 0 1) ∧
      (∀ t : ℝ, Tendsto (fun δ ↦ ψ δ t) (𝓝[>] 0) (𝓝 (l0Scalar t))) ∧
      (∀ δ > 0, (∀ t ≥ 0, ψ δ (-t) = ψ δ t) ∧
        ConcaveOn ℝ (Set.Ici 0) (ψ δ) ∧ MonotoneOn (ψ δ) (Set.Ici 0)) ∧
      (∀ δ > 0, ∀ t : ℝ, δ ≤ |t| → ψ δ t = 1) := Iff.rfl

/-- A separable surrogate formed from globally Lipschitz scalar penalties is globally Lipschitz on
`ℝ^n`. -/
theorem lipschitzWith_separableSurrogate {ψ : ℝ → ℝ → ℝ} {n : ℕ} {δ : Fin n → ℝ}
    {K : Fin n → ℝ≥0} (hK : ∀ i, LipschitzWith (K i) (ψ (δ i))) :
    LipschitzWith (∑ i : Fin n, K i) (separableSurrogate ψ δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [separableSurrogate_apply, Real.dist_eq, NNReal.coe_sum]
  calc |∑ i : Fin n, ψ (δ i) (x i) - ∑ i : Fin n, ψ (δ i) (y i)|
      = |∑ i : Fin n, (ψ (δ i) (x i) - ψ (δ i) (y i))| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, |ψ (δ i) (x i) - ψ (δ i) (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (K i : ℝ) * |x i - y i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [Real.dist_eq] using (hK i).dist_le_mul (x i) (y i)
    _ ≤ ∑ i : Fin n, (K i : ℝ) * dist x y := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (K i).coe_nonneg
        simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
    _ = (∑ i : Fin n, (K i : ℝ)) * dist x y := (Finset.sum_mul _ _ _).symm

/-! ### Minmax Concave Penalty (MCP) -/

/-- The Minmax Concave Penalty (MCP) surrogate function parameterized by `δ > 0`. -/
noncomputable def mcpPenalty (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then 2 * |t| / δ - t ^ 2 / δ ^ 2 else 1

/-- Definitional unfolding of `mcpPenalty`. -/
theorem mcpPenalty_def (δ t : ℝ) :
    mcpPenalty δ t = if |t| ≤ δ then 2 * |t| / δ - t ^ 2 / δ ^ 2 else 1 := rfl

@[simp]
theorem mcpPenalty_neg (δ t : ℝ) : mcpPenalty δ (-t) = mcpPenalty δ t := by
  simp [mcpPenalty_def, abs_neg]

@[simp]
theorem mcpPenalty_zero {δ : ℝ} (hδ : 0 ≤ δ) : mcpPenalty δ 0 = 0 := by
  rw [mcpPenalty_def, abs_zero]
  split_ifs with h
  · ring
  · exact False.elim (h hδ)

private lemma mcpPenalty_eq_one_sub_sq {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    mcpPenalty δ t = 1 - (max 0 (1 - t / δ)) ^ 2 := by
  rw [mcpPenalty_def, abs_of_nonneg ht]
  split_ifs with htd
  · have hnonneg : 0 ≤ 1 - t / δ := sub_nonneg.2 ((div_le_one hδ).2 htd)
    rw [max_eq_right hnonneg]
    field_simp [hδ.ne']
    ring
  · have hlt : 1 - t / δ < 0 := sub_neg.2 ((one_lt_div hδ).2 (not_le.1 htd))
    rw [max_eq_left hlt.le]
    ring

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.2 (hb.trans ha))]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.2 (ha.trans hb))]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- The MCP family satisfies all sparsity surrogate conditions `(R1)`–`(R3)`. -/
theorem mcpPenalty_isSparsitySurrogate : IsSparsitySurrogate mcpPenalty := by
  rw [isSparsitySurrogate_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hδ t
    rw [← mcpPenalty_neg δ t]
    have hnonneg : 0 ≤ |t| := abs_nonneg t
    have heq : mcpPenalty δ (-t) = mcpPenalty δ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, mcpPenalty_neg]
      · rw [abs_of_nonpos ht]
    rw [heq, mcpPenalty_eq_one_sub_sq hδ hnonneg]
    have hm_nonneg : 0 ≤ max 0 (1 - |t| / δ) := le_max_left 0 _
    have hm_le : max 0 (1 - |t| / δ) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (div_nonneg hnonneg hδ.le))
    have hsq_le : (max 0 (1 - |t| / δ)) ^ 2 ≤ 1 := by nlinarith
    exact ⟨by linarith, by linarith [sq_nonneg (max 0 (1 - |t| / δ))]⟩
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [l0Scalar_zero]
      refine tendsto_const_nhds.congr' ?_
      exact eventually_nhdsWithin_of_forall fun δ hδ ↦ (mcpPenalty_zero hδ.le).symm
    · rw [l0Scalar_of_ne_zero ht, Metric.tendsto_nhdsWithin_nhds]
      refine fun ε hε ↦ ⟨|t|, abs_pos.2 ht, fun δ hδ_pos hδ_lt ↦ ?_⟩
      have hle : δ ≤ |t| := (le_abs_self δ).trans_lt (by simpa using hδ_lt) |>.le
      have hm : mcpPenalty δ t = 1 := by
        rw [mcpPenalty_def]
        split_ifs with h
        · have heq : |t| = δ := le_antisymm h hle
          rw [← sq_abs t, heq]
          field_simp [hδ_pos.ne']
          ring
        · rfl
      simpa [hm] using hε
  · intro δ hδ
    refine ⟨fun t _ ↦ mcpPenalty_neg δ t, ?_, ?_⟩
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hcomb : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      rw [mcpPenalty_eq_one_sub_sq hδ hx, mcpPenalty_eq_one_sub_sq hδ hy,
        mcpPenalty_eq_one_sub_sq hδ hcomb]
      set u := max 0 (1 - x / δ)
      set v := max 0 (1 - y / δ)
      set w := max 0 (1 - (a * x + b * y) / δ)
      have hu0 : 0 ≤ u := le_max_left 0 _
      have hv0 : 0 ≤ v := le_max_left 0 _
      have hw0 : 0 ≤ w := le_max_left 0 _
      have haff : 1 - (a * x + b * y) / δ = a * (1 - x / δ) + b * (1 - y / δ) := by
        calc 1 - (a * x + b * y) / δ
            = (a + b) - (a * x + b * y) / δ := by rw [hab]
          _ = a * (1 - x / δ) + b * (1 - y / δ) := by ring
      have hw_le : w ≤ a * u + b * v := by
        refine max_le (add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hv0)) ?_
        rw [haff]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb)
      have hw_sq : w ^ 2 ≤ (a * u + b * v) ^ 2 := by nlinarith
      have hconv_sq : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
        have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
          calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
              = a * (a + b) * u ^ 2 + b * (a + b) * v ^ 2 - (a * u + b * v) ^ 2 := by
                rw [hab, mul_one, mul_one]
            _ = a * b * (u - v) ^ 2 := by ring
        have hnonneg : 0 ≤ a * b * (u - v) ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))
        linarith
      nlinarith
    · intro s hs t ht hst
      rw [mcpPenalty_eq_one_sub_sq hδ hs, mcpPenalty_eq_one_sub_sq hδ ht]
      have h1 : max 0 (1 - t / δ) ≤ max 0 (1 - s / δ) :=
        max_le_max_left 0 (sub_le_sub_left (div_le_div_of_nonneg_right hst hδ.le) 1)
      have h2 : 0 ≤ max 0 (1 - t / δ) := le_max_left 0 _
      nlinarith
  · intro δ hδ t hle
    rw [mcpPenalty_def]
    split_ifs with h
    · have heq : |t| = δ := le_antisymm h hle
      rw [← sq_abs t, heq]
      field_simp [hδ.ne']
      ring
    · rfl

/-- The MCP surrogate is continuously differentiable at every `t ≠ 0`. -/
theorem contDiffAt_mcpPenalty_of_ne_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ContDiffAt ℝ 1 (mcpPenalty δ) t := by
  have hsmooth : ContDiff ℝ 1 (fun s : ℝ ↦ 1 - 2 * ((1 / 2 : ℝ) * (max 0 (1 - s / δ)) ^ 2)) :=
    contDiff_const.sub (contDiff_const.mul
      (contDiff_half_posPart_sq.comp (contDiff_const.sub (contDiff_id.div_const δ))))
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hpos : ContDiffAt ℝ 1 (mcpPenalty δ) (-t) := by
      have hev : mcpPenalty δ =ᶠ[𝓝 (-t)]
          fun s : ℝ ↦ 1 - 2 * ((1 / 2 : ℝ) * (max 0 (1 - s / δ)) ^ 2) := by
        filter_upwards [Ioi_mem_nhds (neg_pos.2 ht_neg)] with s hs
        rw [mcpPenalty_eq_one_sub_sq hδ (le_of_lt hs)]
        ring
      exact hsmooth.contDiffAt.congr_of_eventuallyEq hev
    have hcomp : ContDiffAt ℝ 1 (fun s : ℝ ↦ mcpPenalty δ (-s)) t :=
      hpos.comp t contDiffAt_id.neg
    simpa [mcpPenalty_neg] using hcomp
  · have hev : mcpPenalty δ =ᶠ[𝓝 t]
        fun s : ℝ ↦ 1 - 2 * ((1 / 2 : ℝ) * (max 0 (1 - s / δ)) ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      rw [mcpPenalty_eq_one_sub_sq hδ (le_of_lt hs)]
      ring
    exact hsmooth.contDiffAt.congr_of_eventuallyEq hev

/-- The MCP surrogate is globally `(2 / δ)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_mcpPenalty {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (2 / δ).toNNReal (mcpPenalty δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  have hnonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |mcpPenalty δ x - mcpPenalty δ y| ≤ (2 / δ) * |x - y| := by
    intro x y hx hy
    rw [mcpPenalty_eq_one_sub_sq hδ hx, mcpPenalty_eq_one_sub_sq hδ hy]
    set u := max 0 (1 - x / δ)
    set v := max 0 (1 - y / δ)
    have hu0 : 0 ≤ u := le_max_left 0 _
    have hv0 : 0 ≤ v := le_max_left 0 _
    have hu1 : u ≤ 1 := max_le zero_le_one (sub_le_self 1 (div_nonneg hx hδ.le))
    have hv1 : v ≤ 1 := max_le zero_le_one (sub_le_self 1 (div_nonneg hy hδ.le))
    have huv : |v - u| ≤ |x - y| / δ := by
      refine (abs_max_zero_sub_le (1 - y / δ) (1 - x / δ)).trans_eq ?_
      rw [show (1 - y / δ) - (1 - x / δ) = (x - y) / δ by ring, abs_div, abs_of_pos hδ]
    calc |(1 - u ^ 2) - (1 - v ^ 2)|
        = |v - u| * (v + u) := by
          rw [show (1 - u ^ 2) - (1 - v ^ 2) = (v - u) * (v + u) by ring, abs_mul,
            abs_of_nonneg (add_nonneg hv0 hu0)]
      _ ≤ (|x - y| / δ) * 2 :=
          mul_le_mul huv (by linarith) (add_nonneg hv0 hu0) (div_nonneg (abs_nonneg _) hδ.le)
      _ = (2 / δ) * |x - y| := by ring
  have hs_abs : mcpPenalty δ s = mcpPenalty δ |s| := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, mcpPenalty_neg]
  have ht_abs : mcpPenalty δ t = mcpPenalty δ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mcpPenalty_neg]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), hs_abs, ht_abs]
  exact (hnonneg |s| |t| (abs_nonneg s) (abs_nonneg t)).trans
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le s t) (by positivity))

/-! ### Smoothly Clipped Absolute Deviation (SCAD) -/

/-- The Smoothly Clipped Absolute Deviation (SCAD) surrogate function parameterized by `δ > 0`
and `a > 2`. -/
noncomputable def scadPenalty (δ a t : ℝ) : ℝ :=
  if |t| ≤ δ / a then 2 * a / ((a + 1) * δ) * |t|
  else if |t| ≤ δ then 1 - (δ - |t|) ^ 2 / ((1 - 1 / a ^ 2) * δ ^ 2)
  else 1

/-- Definitional unfolding of `scadPenalty`. -/
theorem scadPenalty_def (δ a t : ℝ) :
    scadPenalty δ a t =
      if |t| ≤ δ / a then 2 * a / ((a + 1) * δ) * |t|
      else if |t| ≤ δ then 1 - (δ - |t|) ^ 2 / ((1 - 1 / a ^ 2) * δ ^ 2)
      else 1 := rfl

@[simp]
theorem scadPenalty_neg (δ a t : ℝ) : scadPenalty δ a (-t) = scadPenalty δ a t := by
  simp [scadPenalty_def, abs_neg]

@[simp]
theorem scadPenalty_zero {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) : scadPenalty δ a 0 = 0 := by
  rw [scadPenalty_def, abs_zero]
  split_ifs with h
  · ring
  · exact False.elim (h (div_nonneg hδ ha))

private noncomputable def scadDeriv (δ a s : ℝ) : ℝ :=
  2 * a / ((a + 1) * δ) * min 1 (max 0 ((δ - s) / (δ - δ / a)))

private lemma continuous_scadDeriv (δ a : ℝ) : Continuous (scadDeriv δ a) := by
  unfold scadDeriv
  exact continuous_const.mul (continuous_const.min
    (continuous_const.max ((continuous_const.sub continuous_id).div_const _)))

private lemma scadDeriv_nonneg {δ a : ℝ} (hδ : 0 < δ) (ha : 2 < a) (s : ℝ) :
    0 ≤ scadDeriv δ a s := by
  unfold scadDeriv
  exact mul_nonneg (by positivity) (le_min zero_le_one (le_max_left 0 _))

private lemma scadDeriv_le {δ a : ℝ} (hδ : 0 < δ) (ha : 2 < a) (s : ℝ) :
    scadDeriv δ a s ≤ 2 * a / ((a + 1) * δ) := by
  unfold scadDeriv
  exact mul_le_of_le_one_right (by positivity) (min_le_left 1 _)

private lemma antitone_scadDeriv {δ a : ℝ} (hδ : 0 < δ) (ha : 2 < a) :
    Antitone (scadDeriv δ a) := by
  intro s t hst
  unfold scadDeriv
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hden : 0 < δ - δ / a := sub_pos.2 (div_lt_self hδ (by linarith))
  exact min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hden.le))

private lemma scadDeriv_eq_of_le {δ a s : ℝ} (hδ : 0 < δ) (ha : 2 < a) (hs : s ≤ δ / a) :
    scadDeriv δ a s = 2 * a / ((a + 1) * δ) := by
  unfold scadDeriv
  have hden : 0 < δ - δ / a := sub_pos.2 (div_lt_self hδ (by linarith))
  have hge : 1 ≤ (δ - s) / (δ - δ / a) := (one_le_div hden).2 (by linarith)
  rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge, mul_one]

private lemma scadDeriv_eq_of_between {δ a s : ℝ} (hδ : 0 < δ) (ha : 2 < a)
    (hs1 : δ / a ≤ s) (hs2 : s ≤ δ) :
    scadDeriv δ a s = 2 * a / ((a + 1) * δ) * ((δ - s) / (δ - δ / a)) := by
  unfold scadDeriv
  have hden : 0 < δ - δ / a := sub_pos.2 (div_lt_self hδ (by linarith))
  have h0 : 0 ≤ (δ - s) / (δ - δ / a) := div_nonneg (sub_nonneg.2 hs2) hden.le
  have h1 : (δ - s) / (δ - δ / a) ≤ 1 := (div_le_one hden).2 (by linarith)
  rw [max_eq_right h0, min_eq_right h1]

private lemma scadDeriv_eq_of_ge {δ a s : ℝ} (hδ : 0 < δ) (ha : 2 < a) (hs : δ ≤ s) :
    scadDeriv δ a s = 0 := by
  unfold scadDeriv
  have hden : 0 < δ - δ / a := sub_pos.2 (div_lt_self hδ (by linarith))
  have hle : (δ - s) / (δ - δ / a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hden.le
  rw [max_eq_left hle, min_eq_right zero_le_one, mul_zero]

private lemma scadPenalty_eq_integral {δ a t : ℝ} (hδ : 0 < δ) (ha : 2 < a) (ht : 0 ≤ t) :
    scadPenalty δ a t = ∫ s in (0 : ℝ)..t, scadDeriv δ a s := by
  have hcont := continuous_scadDeriv δ a
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a + 1 ≠ 0 := by linarith
  have ha_sub : a - 1 ≠ 0 := by linarith
  have hden_eq : (1 - 1 / a ^ 2) * δ ^ 2 = (a - 1) * (a + 1) * δ ^ 2 / a ^ 2 := by
    field_simp [ha0]
    ring
  have hseg1 : ∀ x ∈ Set.Icc (0 : ℝ) (δ / a),
      HasDerivAt (fun s : ℝ ↦ 2 * a / ((a + 1) * δ) * s) (scadDeriv δ a x) x := by
    intro x hx
    rw [scadDeriv_eq_of_le hδ ha hx.2]
    simpa using (hasDerivAt_id x).const_mul (2 * a / ((a + 1) * δ))
  have hseg2 : ∀ x ∈ Set.Icc (δ / a) δ,
      HasDerivAt (fun s : ℝ ↦ 1 - (δ - s) ^ 2 / ((1 - 1 / a ^ 2) * δ ^ 2))
        (scadDeriv δ a x) x := by
    intro x hx
    rw [scadDeriv_eq_of_between hδ ha hx.1 hx.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ δ - s) (-1) x :=
      (hasDerivAt_id x).const_sub δ
    have hpow : HasDerivAt (fun s : ℝ ↦ (δ - s) ^ 2) (2 * (δ - x) ^ 1 * (-1)) x :=
      hlin.pow 2
    have hdiv : HasDerivAt (fun s : ℝ ↦ 1 - (δ - s) ^ 2 / ((1 - 1 / a ^ 2) * δ ^ 2))
        (0 - (2 * (δ - x) ^ 1 * (-1)) / ((1 - 1 / a ^ 2) * δ ^ 2)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        (hpow.div_const ((1 - 1 / a ^ 2) * δ ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    convert hdiv using 1
    rw [hden_eq]
    field_simp [hδ.ne', ha0, ha1, ha_sub]
    ring
  have hseg3 : ∀ x ∈ Set.Icc δ t,
      HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (scadDeriv δ a x) x := by
    intro x hx
    rw [scadDeriv_eq_of_ge hδ ha hx.1]
    exact hasDerivAt_const x (1 : ℝ)
  rw [scadPenalty_def, abs_of_nonneg ht]
  split_ifs with ht1 ht2
  · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hseg1 x ⟨(Set.uIcc_of_le ht ▸ hx).1, (Set.uIcc_of_le ht ▸ hx).2.trans ht1⟩)
      (hcont.intervalIntegrable 0 t)
    linarith [show (2 * a / ((a + 1) * δ) * (0 : ℝ)) = 0 by ring]
  · have hda_le : δ / a ≤ δ := div_le_self hδ.le (by linarith)
    have ht1_lt : δ / a < t := not_le.1 ht1
    have hi1 : ∫ s in (0 : ℝ)..(δ / a), scadDeriv δ a s = 2 / (a + 1) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hseg1 x (by rwa [Set.uIcc_of_le (by positivity)] at hx))
        (hcont.intervalIntegrable 0 (δ / a))
      rw [hint]
      field_simp [hδ.ne', ha0, ha1]
      ring
    have hi2 : ∫ s in (δ / a)..t, scadDeriv δ a s =
        1 - (δ - t) ^ 2 / ((1 - 1 / a ^ 2) * δ ^ 2) - 2 / (a + 1) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hseg2 x (by
          rw [Set.uIcc_of_le ht1_lt.le] at hx
          exact ⟨hx.1, hx.2.trans ht2⟩))
        (hcont.intervalIntegrable (δ / a) t)
      rw [hint, hden_eq]
      field_simp [hδ.ne', ha0, ha1, ha_sub]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (δ / a)) (hcont.intervalIntegrable (δ / a) t), hi1, hi2]
    ring
  · have ht2_lt : δ < t := not_le.1 ht2
    have hi1 : ∫ s in (0 : ℝ)..(δ / a), scadDeriv δ a s = 2 / (a + 1) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hseg1 x (by rwa [Set.uIcc_of_le (by positivity)] at hx))
        (hcont.intervalIntegrable 0 (δ / a))
      rw [hint]
      field_simp [hδ.ne', ha0, ha1]
      ring
    have hi2 : ∫ s in (δ / a)..δ, scadDeriv δ a s = 1 - 2 / (a + 1) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hseg2 x (by rwa [Set.uIcc_of_le (div_le_self hδ.le (by linarith))] at hx))
        (hcont.intervalIntegrable (δ / a) δ)
      rw [hint, hden_eq]
      field_simp [hδ.ne', ha0, ha1, ha_sub]
      ring
    have hi3 : ∫ s in δ..t, scadDeriv δ a s = 0 := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hseg3 x (by rwa [Set.uIcc_of_le ht2_lt.le] at hx))
        (hcont.intervalIntegrable δ t)
      linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 (δ / a)) (hcont.intervalIntegrable (δ / a) δ)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ t)
    linarith

private lemma concaveOn_integral_of_antitone {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : Antitone g) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) := by
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y u v
  · rw [add_comm (u • _), add_comm (u • x)]
    exact this y hy x hx v u hv hu (by linarith) (le_of_not_ge hxy)
  set z := u * x + v * y
  have hxz : x ≤ z := by
    have h1 : x = (u + v) * x := by rw [huv, one_mul]
    have h2 : u * x + v * x ≤ u * x + v * y :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hv)
    linarith
  have hzy : z ≤ y := by
    have h1 : y = (u + v) * y := by rw [huv, one_mul]
    have h2 : u * x + v * y ≤ u * y + v * y :=
      add_le_add (mul_le_mul_of_nonneg_left hxy hu) le_rfl
    linarith
  have hzx_eq : z - x = v * (y - x) := by
    calc z - x = (u * x + v * y) - (u + v) * x := by rw [huv, one_mul]
      _ = v * (y - x) := by ring
  have hyz_eq : y - z = u * (y - x) := by
    calc y - z = (u + v) * y - (u * x + v * y) := by rw [huv, one_mul]
      _ = u * (y - x) := by ring
  have hconst_xz : IntervalIntegrable (fun _ : ℝ ↦ g z) MeasureTheory.volume x z :=
    continuous_const.intervalIntegrable x z
  have hconst_zy : IntervalIntegrable (fun _ : ℝ ↦ g z) MeasureTheory.volume z y :=
    continuous_const.intervalIntegrable z y
  have hint1 : (z - x) * g z ≤ ∫ s in x..z, g s := by
    have hconst : (z - x) * g z = ∫ _ in x..z, g z := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hxz hconst_xz
      (hg_cont.intervalIntegrable x z) fun s hs ↦ hg_anti hs.2
  have hint2 : ∫ s in z..y, g s ≤ (y - z) * g z := by
    have hconst : (y - z) * g z = ∫ _ in z..y, g z := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hzy (hg_cont.intervalIntegrable z y)
      hconst_zy fun s hs ↦ hg_anti hs.1
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg_cont.intervalIntegrable 0 x) (hg_cont.intervalIntegrable x z)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg_cont.intervalIntegrable 0 z) (hg_cont.intervalIntegrable z y)
  have h1 : u * (∫ s in (0 : ℝ)..z, g s) - u * (∫ s in (0 : ℝ)..x, g s) =
      u * (∫ s in x..z, g s) := by rw [← hadj1]; ring
  have h2 : v * (∫ s in (0 : ℝ)..y, g s) - v * (∫ s in (0 : ℝ)..z, g s) =
      v * (∫ s in z..y, g s) := by rw [← hadj2]; ring
  have hprod1 : u * ((z - x) * g z) ≤ u * (∫ s in x..z, g s) :=
    mul_le_mul_of_nonneg_left hint1 hu
  have hprod2 : v * (∫ s in z..y, g s) ≤ v * ((y - z) * g z) :=
    mul_le_mul_of_nonneg_left hint2 hv
  have hbal : u * ((z - x) * g z) = v * ((y - z) * g z) := by
    rw [hzx_eq, hyz_eq]
    ring
  change u • (∫ s in (0 : ℝ)..x, g s) + v • (∫ s in (0 : ℝ)..y, g s) ≤
    ∫ s in (0 : ℝ)..(u • x + v • y), g s
  simp only [smul_eq_mul]
  have hsum_eq : (u + v) * (∫ s in (0 : ℝ)..z, g s) = ∫ s in (0 : ℝ)..z, g s := by
    rw [huv, one_mul]
  linarith

/-- For any `a > 2`, the SCAD family `δ ↦ scadPenalty δ a` satisfies all sparsity surrogate
conditions `(R1)`–`(R3)`. -/
theorem scadPenalty_isSparsitySurrogate {a : ℝ} (ha : 2 < a) :
    IsSparsitySurrogate (fun δ t ↦ scadPenalty δ a t) := by
  rw [isSparsitySurrogate_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hδ t
    have hnonneg : 0 ≤ |t| := abs_nonneg t
    have heq : scadPenalty δ a t = scadPenalty δ a |t| := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, scadPenalty_neg]
    rw [heq, scadPenalty_eq_integral hδ ha hnonneg]
    have hcont := continuous_scadDeriv δ a
    have h0 : (0 : ℝ) ≤ ∫ s in (0 : ℝ)..|t|, scadDeriv δ a s :=
      intervalIntegral.integral_nonneg hnonneg fun s _ ↦ scadDeriv_nonneg hδ ha s
    have h1 : ∫ s in (0 : ℝ)..|t|, scadDeriv δ a s ≤ 1 := by
      have hsat : scadPenalty δ a δ = 1 := by
        rw [scadPenalty_def, abs_of_pos hδ]
        split_ifs with h1 h2
        · exact False.elim (not_le.2 (div_lt_self hδ (by linarith)) h1)
        · simp
        · exact False.elim (h2 le_rfl)
      rw [← hsat, scadPenalty_eq_integral hδ ha hδ.le]
      rcases le_total |t| δ with htd | hdt
      · have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable 0 |t|) (hcont.intervalIntegrable |t| δ)
        have htail : 0 ≤ ∫ s in |t|..δ, scadDeriv δ a s :=
          intervalIntegral.integral_nonneg htd fun s _ ↦ scadDeriv_nonneg hδ ha s
        linarith
      · have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ |t|)
        have htail : ∫ s in δ..|t|, scadDeriv δ a s = 0 := by
          have heq0 : Set.EqOn (scadDeriv δ a) (fun _ ↦ (0 : ℝ)) (Set.uIcc δ |t|) := by
            intro s hs
            rw [Set.uIcc_of_le hdt] at hs
            exact scadDeriv_eq_of_ge hδ ha hs.1
          rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
        linarith
    exact ⟨h0, h1⟩
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [l0Scalar_zero]
      refine tendsto_const_nhds.congr' ?_
      exact eventually_nhdsWithin_of_forall fun δ hδ ↦ (scadPenalty_zero hδ.le (by positivity)).symm
    · rw [l0Scalar_of_ne_zero ht, Metric.tendsto_nhdsWithin_nhds]
      refine fun ε hε ↦ ⟨|t|, abs_pos.2 ht, fun δ hδ_pos hδ_lt ↦ ?_⟩
      have hle : δ ≤ |t| := (le_abs_self δ).trans_lt (by simpa using hδ_lt) |>.le
      have hm : scadPenalty δ a t = 1 := by
        rw [scadPenalty_def]
        split_ifs with h1 h2
        · have hlt : δ / a < δ := div_lt_self hδ_pos (by linarith)
          exact False.elim (not_lt.2 hle (h1.trans_lt hlt))
        · have heq : |t| = δ := le_antisymm h2 hle
          simp [heq]
        · rfl
      simpa [hm] using hε
  · intro δ hδ
    refine ⟨fun t _ ↦ scadPenalty_neg δ a t, ?_, ?_⟩
    · exact (concaveOn_integral_of_antitone (continuous_scadDeriv δ a)
        (antitone_scadDeriv hδ ha)).congr fun t ht ↦ (scadPenalty_eq_integral hδ ha ht).symm
    · intro s hs t ht hst
      dsimp only
      rw [scadPenalty_eq_integral hδ ha hs, scadPenalty_eq_integral hδ ha ht]
      have hcont := continuous_scadDeriv δ a
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t)
      have htail : 0 ≤ ∫ u in s..t, scadDeriv δ a u :=
        intervalIntegral.integral_nonneg hst fun u _ ↦ scadDeriv_nonneg hδ ha u
      linarith
  · intro δ _ t hle
    rw [scadPenalty_def]
    split_ifs with h1 h2
    · exact False.elim (not_lt.2 hle (h1.trans_lt (div_lt_self (by positivity) (by linarith))))
    · have heq : |t| = δ := le_antisymm h2 hle
      simp [heq]
    · rfl

/-- For `δ > 0` and `a > 2`, the SCAD surrogate is continuously differentiable at every `t ≠ 0`. -/
theorem contDiffAt_scadPenalty_of_ne_zero {δ a t : ℝ} (hδ : 0 < δ) (ha : 2 < a) (ht : t ≠ 0) :
    ContDiffAt ℝ 1 (scadPenalty δ a) t := by
  have hcont := continuous_scadDeriv δ a
  have hsmooth : ContDiff ℝ 1 (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, scadDeriv δ a u) := by
    rw [contDiff_one_iff_deriv]
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, scadDeriv δ a u) (scadDeriv δ a s) s :=
      fun s ↦ intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 s) (hcont.stronglyMeasurableAtFilter _ _)
        hcont.continuousAt
    refine ⟨fun s ↦ (hderiv s).differentiableAt, ?_⟩
    have hfun : deriv (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, scadDeriv δ a u) = scadDeriv δ a :=
      funext fun s ↦ (hderiv s).deriv
    rwa [hfun]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hpos : ContDiffAt ℝ 1 (scadPenalty δ a) (-t) := by
      have hev : scadPenalty δ a =ᶠ[𝓝 (-t)]
          fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, scadDeriv δ a u := by
        filter_upwards [Ioi_mem_nhds (neg_pos.2 ht_neg)] with s hs
        exact scadPenalty_eq_integral hδ ha (le_of_lt hs)
      exact hsmooth.contDiffAt.congr_of_eventuallyEq hev
    have hcomp : ContDiffAt ℝ 1 (fun s : ℝ ↦ scadPenalty δ a (-s)) t :=
      hpos.comp t contDiffAt_id.neg
    simpa [scadPenalty_neg] using hcomp
  · have hev : scadPenalty δ a =ᶠ[𝓝 t]
        fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, scadDeriv δ a u := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      exact scadPenalty_eq_integral hδ ha (le_of_lt hs)
    exact hsmooth.contDiffAt.congr_of_eventuallyEq hev

/-- For `δ > 0` and `a > 2`, the SCAD surrogate is globally `(2 * a / ((a + 1) * δ))`-Lipschitz
on `ℝ`. -/
theorem lipschitzWith_scadPenalty {δ a : ℝ} (hδ : 0 < δ) (ha : 2 < a) :
    LipschitzWith (2 * a / ((a + 1) * δ)).toNNReal (scadPenalty δ a) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  set L := 2 * a / ((a + 1) * δ)
  have hL_nonneg : 0 ≤ L := by positivity
  have hnonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |scadPenalty δ a x - scadPenalty δ a y| ≤ L * |x - y| := by
    intro x y hx hy
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm (scadPenalty δ a x), abs_sub_comm x]
      exact this y x hy hx (le_of_not_ge hxy)
    rw [scadPenalty_eq_integral hδ ha hx, scadPenalty_eq_integral hδ ha hy]
    have hcont := continuous_scadDeriv δ a
    have hadj : (∫ u in (0 : ℝ)..x, scadDeriv δ a u) + (∫ u in x..y, scadDeriv δ a u) =
        ∫ u in (0 : ℝ)..y, scadDeriv δ a u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x y)
    have hdiff : (∫ u in (0 : ℝ)..y, scadDeriv δ a u) - (∫ u in (0 : ℝ)..x, scadDeriv δ a u) =
        ∫ u in x..y, scadDeriv δ a u := by linarith
    have hnonneg_int : 0 ≤ ∫ u in x..y, scadDeriv δ a u :=
      intervalIntegral.integral_nonneg hxy fun u _ ↦ scadDeriv_nonneg hδ ha u
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ L) MeasureTheory.volume x y :=
      continuous_const.intervalIntegrable x y
    have hle_int : ∫ u in x..y, scadDeriv δ a u ≤ (y - x) * L := by
      have hconst : (y - x) * L = ∫ _ in x..y, L := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      exact intervalIntegral.integral_mono_on hxy (hcont.intervalIntegrable x y)
        hconst_int fun u _ ↦ scadDeriv_le hδ ha u
    rw [abs_sub_comm, abs_of_nonneg (by linarith), hdiff, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith
  have hs_abs : scadPenalty δ a s = scadPenalty δ a |s| := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, scadPenalty_neg]
  have ht_abs : scadPenalty δ a t = scadPenalty δ a |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, scadPenalty_neg]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL_nonneg, hs_abs, ht_abs]
  exact (hnonneg |s| |t| (abs_nonneg s) (abs_nonneg t)).trans
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le s t) hL_nonneg)

end Papers.arxiv_2606_25567
