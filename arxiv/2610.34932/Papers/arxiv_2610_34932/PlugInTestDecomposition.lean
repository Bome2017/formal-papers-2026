module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.IndependenceTestLimit

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Doubly Centered Kernel and Exact Finite-Sample Plug-In Test Identity

Doubly centered Hoeffding decomposition of $|x_0 - x_1|$ and exact finite-sample algebraic
representation of the plug-in independence test statistic $n \widehat{\mathrm{CM}}$
(`cmTestStat`) from Section 5 of Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gX`, `centeredGX`, `centeredAbsDiffKernel`, `centeredSubKernel`: marginal absolute-deviation
  expectation $g_X(x)$, centered univariate term $\Delta(x) = g_X(x) - U$, doubly centered kernel
  $\tilde{h}(x_0, x_1) = |x_0 - x_1| - g_X(x_0) - g_X(x_1) + U$, and category-restricted kernel
  $\tilde{h}_k$.
- `isSymmetricKernel_centeredAbsDiffKernel`, `memLp_two_centeredAbsDiffKernel`,
  `integral_centeredAbsDiffKernel_pair_eq_zero`, `isSymmetricKernel_centeredSubKernel`,
  `memLp_two_centeredSubKernel`, `degenerate_centeredSubKernel_of_indepFun`: symmetry, $L^2$
  regularity, and $H_0$ order-1 degeneracy.
- `cmTestStat_doublyCentered_eq`: exact finite-sample algebraic representation of
  $n \widehat{\mathrm{CM}}$ separating the doubly centered leading term
  $n U_n(\tilde{h} \otimes D_p)$, remainder $U$-statistics
  $n U_n(\tilde{h} \otimes \mathbf{1}_k^{\otimes 2})$, category averages of $\Delta(X_i)$, and
  the non-vanishing shift $U \frac{n(R - 1)}{n - 1}$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_34932

/-! ### 1. Doubly Centered Kernel and Degeneracy Properties -/

section DoublyCenteredKernel

/-- Marginal absolute-deviation expectation $g_X(x) = \mathbb{E}|x - X| =
\int |x - w_1|\,\mathrm{d}\mu(w)$ under a probability measure $\mu$ on $\mathbb{R} \times
\mathrm{Fin}\,R$. -/
@[expose] noncomputable def gX {R : ℕ} (μ : Measure (ℝ × Fin R)) (x : ℝ) : ℝ :=
  ∫ w : ℝ × Fin R, |x - w.1| ∂μ

/-- Defining formula for `gX`. -/
lemma gX_def {R : ℕ} (μ : Measure (ℝ × Fin R)) (x : ℝ) :
    gX μ x = ∫ w : ℝ × Fin R, |x - w.1| ∂μ := rfl

/-- Centered univariate projection $\Delta(x) = g_X(x) - U$ where $U = \mathbb{E}|X_1 - X_2|$. -/
@[expose] noncomputable def centeredGX {R : ℕ} (μ : Measure (ℝ × Fin R)) (x : ℝ) : ℝ :=
  gX μ x - uStatMean μ uKernel

/-- Defining formula for `centeredGX`. -/
lemma centeredGX_def {R : ℕ} (μ : Measure (ℝ × Fin R)) (x : ℝ) :
    centeredGX μ x = gX μ x - uStatMean μ uKernel := rfl

/-- Doubly centered absolute-difference kernel
$\tilde{h}(x_0, x_1) = |x_0 - x_1| - g_X(x_0) - g_X(x_1) + U$. -/
@[expose] noncomputable def centeredAbsDiffKernel {R : ℕ} (μ : Measure (ℝ × Fin R))
    (x₀ x₁ : ℝ) : ℝ :=
  |x₀ - x₁| - gX μ x₀ - gX μ x₁ + uStatMean μ uKernel

/-- Defining formula for `centeredAbsDiffKernel`. -/
lemma centeredAbsDiffKernel_def {R : ℕ} (μ : Measure (ℝ × Fin R)) (x₀ x₁ : ℝ) :
    centeredAbsDiffKernel μ x₀ x₁ = |x₀ - x₁| - gX μ x₀ - gX μ x₁ + uStatMean μ uKernel := rfl

/-- Exact decomposition of $|x_0 - x_1|$ into the doubly centered kernel, univariate projections,
and mean $U$. -/
lemma abs_sub_eq_centeredAbsDiffKernel_add {R : ℕ} (μ : Measure (ℝ × Fin R)) (x₀ x₁ : ℝ) :
    |x₀ - x₁| =
      centeredAbsDiffKernel μ x₀ x₁ + centeredGX μ x₀ + centeredGX μ x₁ + uStatMean μ uKernel := by
  simp only [centeredAbsDiffKernel_def, centeredGX_def]
  ring

private lemma perm_finTwo_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

/-- Symmetry of the doubly centered kernel $x \mapsto \tilde{h}(x_0, x_1)$ on `Fin 2 → ℝ`. -/
theorem isSymmetricKernel_centeredAbsDiffKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    IsSymmetricKernel (fun x : Fin 2 → ℝ ↦ centeredAbsDiffKernel μ (x 0) (x 1)) := by
  intro e x
  rcases perm_finTwo_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [Function.comp_apply, h0, h1]
  · simp only [Function.comp_apply, h0, h1, centeredAbsDiffKernel_def, abs_sub_comm]
    ring

/-- Lipschitz continuity (`LipschitzWith 1`) of $g_X(x) = \int |x - w_1|\,\mathrm{d}\mu(w)$. -/
lemma lipschitzWith_gX {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    LipschitzWith 1 (gX μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hx_int : Integrable (fun w : ℝ × Fin R ↦ |x - w.1|) μ :=
    ((integrable_const x).sub hX).abs
  have hy_int : Integrable (fun w : ℝ × Fin R ↦ |y - w.1|) μ :=
    ((integrable_const y).sub hX).abs
  rw [gX_def, gX_def, ← integral_sub hx_int hy_int, ← Real.norm_eq_abs]
  calc
    ‖∫ w : ℝ × Fin R, |x - w.1| - |y - w.1| ∂μ‖
        ≤ ∫ w : ℝ × Fin R, ‖|x - w.1| - |y - w.1|‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ × Fin R, |x - y| ∂μ := by
      refine integral_mono (hx_int.sub hy_int).norm (integrable_const _) fun w ↦ ?_
      rw [Real.norm_eq_abs]
      simpa only [sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (x - w.1) (y - w.1)
    _ = |x - y| := by rw [integral_const, probReal_univ, one_smul]

/-- Measurability of $x \mapsto g_X(x)$ and $x \mapsto \Delta(x)$. -/
lemma measurable_gX {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    Measurable (gX μ) :=
  (lipschitzWith_gX μ hX).continuous.measurable

/-- Borel measurability of `(x 0, x 1) ↦ centeredAbsDiffKernel μ (x 0) (x 1)` on `Fin 2 → ℝ`. -/
lemma measurable_centeredAbsDiffKernel_finTwo {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    Measurable (fun x : Fin 2 → ℝ ↦ centeredAbsDiffKernel μ (x 0) (x 1)) := by
  have hm1 : Measurable (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) :=
    continuous_abs.measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  have hm2 : Measurable (fun x : Fin 2 → ℝ ↦ gX μ (x 0)) :=
    (measurable_gX μ (hX.integrable one_le_two)).comp (measurable_pi_apply 0)
  have hm3 : Measurable (fun x : Fin 2 → ℝ ↦ gX μ (x 1)) :=
    (measurable_gX μ (hX.integrable one_le_two)).comp (measurable_pi_apply 1)
  have h12 : Measurable (fun x : Fin 2 → ℝ ↦ |x 0 - x 1| - gX μ (x 0)) := hm1.sub hm2
  have h123 : Measurable (fun x : Fin 2 → ℝ ↦ |x 0 - x 1| - gX μ (x 0) - gX μ (x 1)) :=
    h12.sub hm3
  exact h123.add measurable_const

/-- Square-integrability of $w \mapsto g_X(w_1)$ under $\mu$ when $X \in L^2(\mu)$. -/
lemma memLp_two_gX {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (fun w : ℝ × Fin R ↦ gX μ w.1) 2 μ := by
  have hX1 : Integrable (fun w : ℝ × Fin R ↦ w.1) μ := hX.integrable one_le_two
  let C : ℝ := ∫ w : ℝ × Fin R, |w.1| ∂μ
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hdom : MemLp (fun w : ℝ × Fin R ↦ ‖w.1‖ + C) 2 μ :=
    hX.norm.add (memLp_const C)
  refine hdom.mono ((measurable_gX μ hX1).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  have h_le : |gX μ w.1| ≤ |w.1| + C := by
    have hint : Integrable (fun v : ℝ × Fin R ↦ |w.1 - v.1|) μ :=
      ((integrable_const w.1).sub hX1).abs
    have hbd : |gX μ w.1| ≤ ∫ v : ℝ × Fin R, |w.1 - v.1| ∂μ := by
      rw [gX_def, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    refine hbd.trans ?_
    have htri : ∫ v : ℝ × Fin R, |w.1 - v.1| ∂μ ≤ ∫ v : ℝ × Fin R, (|w.1| + |v.1|) ∂μ :=
      integral_mono hint ((integrable_const |w.1|).add hX1.abs) fun v ↦
        abs_sub _ _
    refine htri.trans_eq ?_
    rw [integral_add (integrable_const _) hX1.abs, integral_const, probReal_univ, one_smul]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simpa only [Real.norm_eq_abs] using h_le

/-- Expectation $\int g_X(w_1)\,\mathrm{d}\mu(w) = U = \mathbb{E}|X_1 - X_2|$. -/
lemma integral_gX_eq_uStatMean {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    ∫ w : ℝ × Fin R, gX μ w.1 ∂μ = uStatMean μ uKernel := by
  rw [uStatMean_uKernel]
  have hf_int : Integrable (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|) (μ.prod μ) :=
    ((measurePreserving_fst.integrable_comp_of_integrable hX).sub
      (measurePreserving_snd.integrable_comp_of_integrable hX)).abs
  exact (integral_prod _ hf_int).symm

/-- Square-integrability of $w \mapsto \Delta(w_1)$ under $\mu$. -/
lemma memLp_two_centeredGX {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (fun w : ℝ × Fin R ↦ centeredGX μ w.1) 2 μ :=
  (memLp_two_gX μ hX).sub (memLp_const _)

/-- Zero expectation $\int \Delta(w_1)\,\mathrm{d}\mu(w) = 0$. -/
lemma integral_centeredGX {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    ∫ w : ℝ × Fin R, centeredGX μ w.1 ∂μ = 0 := by
  have hgX_int : Integrable (fun w : ℝ × Fin R ↦ gX μ w.1) μ := by
    have hC : 0 ≤ ∫ v : ℝ × Fin R, |v.1| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    have hint_dom : Integrable (fun w : ℝ × Fin R ↦ |w.1| + ∫ v : ℝ × Fin R, |v.1| ∂μ) μ :=
      hX.abs.add (integrable_const _)
    refine hint_dom.mono ((measurable_gX μ hX).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    have htri : ∫ v : ℝ × Fin R, |w.1 - v.1| ∂μ ≤
        ∫ v : ℝ × Fin R, (|w.1| + |v.1|) ∂μ :=
      integral_mono (((integrable_const w.1).sub hX).abs)
        ((integrable_const |w.1|).add hX.abs) fun v ↦ abs_sub _ _
    have hsum : ∫ v : ℝ × Fin R, (|w.1| + |v.1|) ∂μ = |w.1| + ∫ v : ℝ × Fin R, |v.1| ∂μ := by
      rw [integral_add (integrable_const _) hX.abs, integral_const, probReal_univ, one_smul]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), gX_def,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact htri.trans_eq hsum
  simp_rw [centeredGX_def]
  rw [integral_sub hgX_int (integrable_const _), integral_gX_eq_uStatMean μ hX,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Square-integrability of $(x_0, x_1) \mapsto \tilde{h}(x_0, x_1)$ under $\mu_X^{\otimes 2}$. -/
theorem memLp_two_centeredAbsDiffKernel {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (fun x : Fin 2 → ℝ ↦ centeredAbsDiffKernel μ (x 0) (x 1)) 2
      (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) := by
  let μX : Measure ℝ := μ.map Prod.fst
  have hμX_id : MemLp (id : ℝ → ℝ) 2 μX :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX
  have hμX_g : MemLp (gX μ) 2 μX :=
    (memLp_map_measure_iff (measurable_gX μ (hX.integrable one_le_two)).aestronglyMeasurable
      measurable_fst.aemeasurable).mpr (memLp_two_gX μ hX)
  have h0 : MemLp (fun x : Fin 2 → ℝ ↦ x 0) 2 (Measure.pi fun _ : Fin 2 ↦ μX) :=
    hμX_id.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 0)
  have h1 : MemLp (fun x : Fin 2 → ℝ ↦ x 1) 2 (Measure.pi fun _ : Fin 2 ↦ μX) :=
    hμX_id.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 1)
  have hg0 : MemLp (fun x : Fin 2 → ℝ ↦ gX μ (x 0)) 2 (Measure.pi fun _ : Fin 2 ↦ μX) :=
    hμX_g.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 0)
  have hg1 : MemLp (fun x : Fin 2 → ℝ ↦ gX μ (x 1)) 2 (Measure.pi fun _ : Fin 2 ↦ μX) :=
    hμX_g.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 1)
  have habs : MemLp (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) 2 (Measure.pi fun _ : Fin 2 ↦ μX) :=
    ((h0.sub h1).norm).ae_eq (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  change MemLp (fun x : Fin 2 → ℝ ↦ |x 0 - x 1| - gX μ (x 0) - gX μ (x 1) + uStatMean μ uKernel)
    2 (Measure.pi fun _ : Fin 2 ↦ μX)
  exact ((habs.sub hg0).sub hg1).add (memLp_const _)

/-- Marginal centering of the doubly centered kernel:
$\int \tilde{h}(x_0, w_1)\,\mathrm{d}\mu(w) = 0$ for every $x_0 \in \mathbb{R}$. -/
lemma integral_centeredAbsDiffKernel_pair_eq_zero {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (x₀ : ℝ) :
    ∫ w : ℝ × Fin R, centeredAbsDiffKernel μ x₀ w.1 ∂μ = 0 := by
  have hX1 := hX.integrable one_le_two
  have h1 : Integrable (fun w : ℝ × Fin R ↦ |x₀ - w.1|) μ := ((integrable_const x₀).sub hX1).abs
  have h2 : Integrable (fun _ : ℝ × Fin R ↦ gX μ x₀) μ := integrable_const _
  have h3 : Integrable (fun w : ℝ × Fin R ↦ gX μ w.1) μ := (memLp_two_gX μ hX).integrable one_le_two
  have h4 : Integrable (fun _ : ℝ × Fin R ↦ uStatMean μ uKernel) μ := integrable_const _
  have h12 : Integrable (fun w : ℝ × Fin R ↦ |x₀ - w.1| - gX μ x₀) μ := h1.sub h2
  have h123 : Integrable (fun w : ℝ × Fin R ↦ |x₀ - w.1| - gX μ x₀ - gX μ w.1) μ := h12.sub h3
  rw [show (fun w : ℝ × Fin R ↦ centeredAbsDiffKernel μ x₀ w.1) =
      fun w ↦ (|x₀ - w.1| - gX μ x₀ - gX μ w.1) + uStatMean μ uKernel from
        funext fun w ↦ centeredAbsDiffKernel_def μ x₀ w.1,
    integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2, ← gX_def,
    integral_const, integral_const, integral_gX_eq_uStatMean μ hX1]
  simp only [probReal_univ, one_smul]
  ring

/-- Category-restricted doubly centered kernel
$\tilde{h}_k(z_0, z_1) = \tilde{h}(x_0, x_1) \mathbf{1}\{y_0 = k, y_1 = k\}$. -/
@[expose] noncomputable def centeredSubKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R)
    (w : Fin 2 → ℝ × Fin R) : ℝ :=
  centeredAbsDiffKernel μ (w 0).1 (w 1).1 * if (w 0).2 = k ∧ (w 1).2 = k then 1 else 0

/-- Symmetry of the category-restricted doubly centered kernel `centeredSubKernel μ k`. -/
theorem isSymmetricKernel_centeredSubKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    IsSymmetricKernel (centeredSubKernel μ k) := by
  intro e w
  rcases perm_finTwo_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [centeredSubKernel, Function.comp_apply, h0, h1]
  · simp only [centeredSubKernel, Function.comp_apply, h0, h1, centeredAbsDiffKernel_def,
      abs_sub_comm, and_comm]
    ring_nf

/-- Square-integrability of `centeredSubKernel μ k` under `μ.pi`. -/
theorem memLp_two_centeredSubKernel {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (k : Fin R) :
    MemLp (centeredSubKernel μ k) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  have h0 : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ (w 0).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0)
  have h1 : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ (w 1).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1)
  have hg0 : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ gX μ (w 0).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (memLp_two_gX μ hX).comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0)
  have hg1 : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ gX μ (w 1).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (memLp_two_gX μ hX).comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1)
  have habs : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ |(w 0).1 - (w 1).1|) 2
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
    ((h0.sub h1).norm).ae_eq (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  have h_sub1 : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ |(w 0).1 - (w 1).1| - gX μ (w 0).1) 2
      (Measure.pi fun _ : Fin 2 ↦ μ) := habs.sub hg0
  have h_sub2 : MemLp
      (fun w : Fin 2 → ℝ × Fin R ↦ |(w 0).1 - (w 1).1| - gX μ (w 0).1 - gX μ (w 1).1) 2
      (Measure.pi fun _ : Fin 2 ↦ μ) := h_sub1.sub hg1
  have hh_mem : MemLp (fun w : Fin 2 → ℝ × Fin R ↦ centeredAbsDiffKernel μ (w 0).1 (w 1).1) 2
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (h_sub2.add (memLp_const (uStatMean μ uKernel))).ae_eq
      (ae_of_all _ fun _ ↦ rfl)
  have hind_meas : Measurable (fun w : Fin 2 → ℝ × Fin R ↦
      if (w 0).2 = k ∧ (w 1).2 = k then (1 : ℝ) else 0) :=
    Measurable.ite
      (((measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton k)).inter
        ((measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton k)))
      measurable_const measurable_const
  have h_aes : AEStronglyMeasurable (centeredSubKernel μ k) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hh_mem.aestronglyMeasurable.mul hind_meas.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq h_aes).mpr <|
    (hh_mem.integrable_sq).mono' (h_aes.pow 2) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [centeredSubKernel, Pi.pow_apply]
  split_ifs <;> simp [sq_nonneg]

/-- Order-1 degeneracy of `centeredSubKernel μ k` under $H_0 : X \perp Y$. -/
theorem degenerate_centeredSubKernel_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hind : IndepFun Prod.fst Prod.snd μ)
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (k : Fin R) :
    uStatMean μ (centeredSubKernel μ k) = 0 ∧
      uStatProj1 μ (centeredSubKernel μ k) =ᵐ[μ] 0 := by
  have hX1 := hX.integrable one_le_two
  have hh_mem := memLp_two_centeredSubKernel μ hX k
  have hh_meas : Measurable (centeredSubKernel μ k) := by
    have h01 : Measurable (fun w : Fin 2 → ℝ × Fin R ↦ centeredAbsDiffKernel μ (w 0).1 (w 1).1) :=
      (((continuous_abs.measurable.comp ((measurable_fst.comp (measurable_pi_apply 0)).sub
        (measurable_fst.comp (measurable_pi_apply 1)))).sub
        ((measurable_gX μ hX1).comp (measurable_fst.comp (measurable_pi_apply 0)))).sub
        ((measurable_gX μ hX1).comp (measurable_fst.comp (measurable_pi_apply 1)))).add
        measurable_const
    have hind_m : Measurable (fun w : Fin 2 → ℝ × Fin R ↦
        if (w 0).2 = k ∧ (w 1).2 = k then (1 : ℝ) else 0) :=
      Measurable.ite
        (((measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton k)).inter
          ((measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton k)))
        measurable_const measurable_const
    exact h01.mul hind_m
  have hpair (z₀ : ℝ × Fin R) : ∫ w : ℝ × Fin R, centeredSubKernel μ k ![z₀, w] ∂μ = 0 := by
    have hsplit : (fun w : ℝ × Fin R ↦ centeredSubKernel μ k ![z₀, w]) =
        fun w ↦ (if z₀.2 = k then (1 : ℝ) else 0) *
          (centeredAbsDiffKernel μ z₀.1 w.1 * if w.2 = k then 1 else 0) := by
      ext w
      simp only [centeredSubKernel, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h1 : z₀.2 = k <;> by_cases h2 : w.2 = k <;> simp [h1, h2]
    rw [hsplit, integral_const_mul]
    have hφ_meas : Measurable (fun x : ℝ ↦ centeredAbsDiffKernel μ z₀.1 x) :=
      ((((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).sub
        measurable_const)).sub (measurable_gX μ hX1)).add measurable_const
    have hψ_meas : Measurable (fun y : Fin R ↦ if y = k then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    have hind_prod := hind.comp hφ_meas hψ_meas
    have hφ_int : Integrable (fun w : ℝ × Fin R ↦ centeredAbsDiffKernel μ z₀.1 w.1) μ :=
      ((((integrable_const z₀.1).sub hX1).abs.sub (integrable_const _)).sub
        ((memLp_two_gX μ hX).integrable one_le_two)).add (integrable_const _)
    have hψ_int : Integrable (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) μ :=
      integrable_catInd μ k
    have hprod_eq := hind_prod.integral_fun_mul_eq_mul_integral
      hφ_int.aestronglyMeasurable hψ_int.aestronglyMeasurable
    change (if z₀.2 = k then (1 : ℝ) else 0) *
      ∫ ω : ℝ × Fin R,
        ((fun x : ℝ ↦ centeredAbsDiffKernel μ z₀.1 x) ∘ Prod.fst) ω *
          ((fun y : Fin R ↦ if y = k then (1 : ℝ) else 0) ∘ Prod.snd) ω ∂μ = 0
    rw [hprod_eq,
      show (fun w : ℝ × Fin R ↦ ((fun x ↦ centeredAbsDiffKernel μ z₀.1 x) ∘ Prod.fst) w) =
        fun w ↦ centeredAbsDiffKernel μ z₀.1 w.1 from rfl,
      integral_centeredAbsDiffKernel_pair_eq_zero μ hX z₀.1, zero_mul, mul_zero]
  have hcond (z₀ : ℝ × Fin R) :
      ∫ u : Fin 1 → ℝ × Fin R, centeredSubKernel μ k (Fin.cons z₀ u)
        ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 0 := by
    have hmp := (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)).symm
    have hmeas : Measurable (fun u : Fin 1 → ℝ × Fin R ↦
        centeredSubKernel μ k (Fin.cons z₀ u)) :=
      hh_meas.comp (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j <;> [exact measurable_const; exact measurable_pi_apply 0])
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
    have hcons :
        (fun w : ℝ × Fin R ↦ centeredSubKernel μ k
          (Fin.cons z₀ ((MeasurableEquiv.piUnique fun _ ↦ ℝ × Fin R).symm w))) =
        fun w ↦ centeredSubKernel μ k ![z₀, w] :=
      funext fun w ↦ congrArg (centeredSubKernel μ k)
        (funext fun j ↦ by fin_cases j <;> rfl)
    rw [hcons]
    exact hpair z₀
  have hmean : uStatMean μ (centeredSubKernel μ k) = 0 := by
    rw [uStatMean_def]
    have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0).symm
    have hsymm_eq (q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R)) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ × Fin R) 0).symm q =
          Fin.cons q.1 q.2 := by
      funext j
      fin_cases j <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hprod_eq :
        (∫ y : Fin 2 → ℝ × Fin R, centeredSubKernel μ k y ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
          ∫ q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R), centeredSubKernel μ k (Fin.cons q.1 q.2)
            ∂(μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
      rw [← hmp0.map_eq, integral_map hmp0.measurable.aemeasurable hh_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun q ↦ congrArg (centeredSubKernel μ k) (hsymm_eq q))
    have hint_prod : Integrable (fun q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R) ↦
        centeredSubKernel μ k (Fin.cons q.1 q.2))
        (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
      have hm := hmp0.integrable_comp_of_integrable (hh_mem.integrable one_le_two)
      refine hm.congr (ae_of_all _ fun q ↦ ?_)
      change centeredSubKernel μ k
          ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ × Fin R) 0).symm q) =
        centeredSubKernel μ k (Fin.cons q.1 q.2)
      exact congrArg (centeredSubKernel μ k) (hsymm_eq q)
    rw [hprod_eq, integral_prod _ hint_prod]
    simp_rw [hcond, integral_zero]
  refine ⟨hmean, ae_of_all _ fun z₀ ↦ ?_⟩
  rw [Pi.zero_apply, uStatProj1_eq_integral_finCons, hcond z₀, hmean, sub_self]

end DoublyCenteredKernel

/-! ### 2. Exact Finite-Sample Doubly Centered Representation -/

section DoublyCenteredIdentity

private lemma card_finTwo_emb_real {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_succ,
    Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

private lemma sum_finTwoEmb_eq {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ e : Fin 2 ↪ Fin n, f (e 0) (e 1) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
  classical
  let S_off : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let E : S_off ≃ (Fin 2 ↪ Fin n) :=
    { toFun := fun p ↦ ⟨![p.1.1, p.1.2], fun a b hab ↦ by
        have hp := (Finset.mem_filter.mp p.2).2
        fin_cases a <;> fin_cases b <;> simp_all⟩
      invFun := fun e ↦ ⟨(e 0, e 1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e.injective.ne (by decide)⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun e ↦ DFunLike.ext _ _ fun j ↦ by fin_cases j <;> rfl }
  rw [← Equiv.sum_comp E (fun e ↦ f (e 0) (e 1))]
  have h01 : (∑ p : S_off, f (E p 0) (E p 1)) = ∑ p ∈ S_off, f p.1 p.2 :=
    Finset.sum_coe_sort S_off (fun p ↦ f p.1 p.2)
  rw [h01]
  simp only [S_off, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [ne_comm]

private lemma sum_erase_catWeight_pHat {n R : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ × Fin R)
    (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, catWeight (fun k ↦ pHat k z) (z i).2 (z j).2 =
      (pHat (z i).2 z)⁻¹ - 1 := by
  let k : Fin R := (z i).2
  let q : Fin R → ℝ := fun r ↦ pHat r z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcnt : ∑ j : Fin n, (if (z j).2 = k then (1 : ℝ) else 0) = (n : ℝ) * q k := by
    simp only [q, pHat_def]
    field_simp [hn_pos.ne']
  have h1_le : (1 : ℝ) ≤ (n : ℝ) * q k := by
    rw [← hcnt]
    exact le_trans (by simp [k])
      (Finset.single_le_sum (f := fun j : Fin n ↦ if (z j).2 = k then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i))
  have hqk_pos : 0 < q k := by nlinarith
  have herase_cnt :
      ∑ j ∈ Finset.univ.erase i, (if (z j).2 = k then (1 : ℝ) else 0) = (n : ℝ) * q k - 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ if (z j).2 = k then (1 : ℝ) else 0) (Finset.mem_univ i)
    have hi_one : (if (z i).2 = k then (1 : ℝ) else 0) = 1 := by simp [k]
    linarith
  have hterm (j : Fin n) : catWeight q k (z j).2 = 1 - if (z j).2 = k then (q k)⁻¹ else 0 :=
    catWeight_eq_one_sub_ite q k (z j).2
  change ∑ j ∈ Finset.univ.erase i, catWeight q k (z j).2 = (q k)⁻¹ - 1
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_sub hn, Nat.cast_one]
  have hsum_ite :
      ∑ j ∈ Finset.univ.erase i, (if (z j).2 = k then (q k)⁻¹ else 0) =
        (q k)⁻¹ * ∑ j ∈ Finset.univ.erase i, (if (z j).2 = k then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_ite, herase_cnt]
  field_simp [hqk_pos.ne']
  ring

/-- **Exact finite-sample doubly centered identity for `cmTestStat`**: for any `n ≥ 2` and any
sample `z : Fin n → ℝ × Fin R` in which every category appears (`∀ k, 0 < pHat k z`),
$$n \widehat{\mathrm{CM}} = n U_n(\tilde{h} \otimes D_p)
  + \sum_{k=1}^R (p_k^{-1} - \widehat{p}_k^{-1})\, n U_n(\tilde{h} \otimes \mathbf{1}_k^{\otimes 2})
  + \frac{2}{n - 1} \sum_{k=1}^R (\widehat{p}_k^{-1} - 1)
    \sum_{i=1}^n \Delta(X_i) \mathbf{1}\{Y_i = k\}
  + U \frac{n(R - 1)}{n - 1}.$$ -/
theorem cmTestStat_doublyCentered_eq {n R : ℕ} (hn : 2 ≤ n) (μ : Measure (ℝ × Fin R))
    (z : Fin n → ℝ × Fin R) (hpHat : ∀ k : Fin R, 0 < pHat k z) :
    cmTestStat z =
      (n : ℝ) * orderedUStatistic (fun w : Fin 2 → ℝ × Fin R ↦
        centeredAbsDiffKernel μ (w 0).1 (w 1).1 * catWeight (catProb μ) (w 0).2 (w 1).2) z +
      ∑ k : Fin R, ((catProb μ k)⁻¹ - (pHat k z)⁻¹) *
        ((n : ℝ) * orderedUStatistic (centeredSubKernel μ k) z) +
      (2 / ((n : ℝ) - 1)) * ∑ k : Fin R, ((pHat k z)⁻¹ - 1) *
        ∑ i : Fin n, (if (z i).2 = k then centeredGX μ (z i).1 else 0) +
      uStatMean μ uKernel * ((n : ℝ) * ((R : ℝ) - 1) / ((n : ℝ) - 1)) := by
  let q : Fin R → ℝ := fun k ↦ pHat k z
  let p : Fin R → ℝ := catProb μ
  let hT := centeredAbsDiffKernel μ
  let Δ := centeredGX μ
  let U := uStatMean μ uKernel
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcm_eq : cmTestStat z = (n : ℝ) * orderedUStatistic (cmKernelOracle q) z := by
    rw [cmTestStat_def, ← cmHatOracle_eq_orderedUStatistic]
    simp [cmHat_def, cmHatOracle_def, q]
  have hker (w : Fin 2 → ℝ × Fin R) :
      cmKernelOracle q w =
        hT (w 0).1 (w 1).1 * catWeight q (w 0).2 (w 1).2 +
          (Δ (w 0).1 + Δ (w 1).1) * catWeight q (w 0).2 (w 1).2 +
          U * catWeight q (w 0).2 (w 1).2 := by
    rw [cmKernelOracle_def, abs_sub_eq_centeredAbsDiffKernel_add μ (w 0).1 (w 1).1]
    dsimp only [hT, Δ, U]; ring
  have hsplit_u :
      orderedUStatistic (cmKernelOracle q) z =
        orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ hT (w 0).1 (w 1).1 * catWeight q (w 0).2 (w 1).2) z +
        orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ (Δ (w 0).1 + Δ (w 1).1) * catWeight q (w 0).2 (w 1).2) z +
        orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ U * catWeight q (w 0).2 (w 1).2) z := by
    simp only [orderedUStatistic_def, smul_eq_mul, hker, Finset.sum_add_distrib, mul_add]
  have h1_eq :
      (n : ℝ) * orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ hT (w 0).1 (w 1).1 * catWeight q (w 0).2 (w 1).2) z =
        (n : ℝ) * orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ hT (w 0).1 (w 1).1 * catWeight p (w 0).2 (w 1).2) z +
        ∑ k : Fin R, ((p k)⁻¹ - (q k)⁻¹) *
          ((n : ℝ) * orderedUStatistic (centeredSubKernel μ k) z) := by
    have hdiff (y₀ y₁ : Fin R) :
        catWeight q y₀ y₁ =
          catWeight p y₀ y₁ + ∑ k : Fin R, ((p k)⁻¹ - (q k)⁻¹) *
            if y₀ = k ∧ y₁ = k then 1 else 0 := by
      have hsub :
          (∑ k : Fin R, ((p k)⁻¹ - (q k)⁻¹) * if y₀ = k ∧ y₁ = k then 1 else 0) =
            (∑ k : Fin R, if y₀ = k ∧ y₁ = k then (p k)⁻¹ else 0) -
              ∑ k : Fin R, if y₀ = k ∧ y₁ = k then (q k)⁻¹ else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      rw [catWeight_def, catWeight_def, hsub]
      ring
    have h1_term (w : Fin 2 → ℝ × Fin R) :
        hT (w 0).1 (w 1).1 * catWeight q (w 0).2 (w 1).2 =
          hT (w 0).1 (w 1).1 * catWeight p (w 0).2 (w 1).2 +
            ∑ k : Fin R, ((p k)⁻¹ - (q k)⁻¹) * centeredSubKernel μ k w := by
      rw [hdiff, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [centeredSubKernel, hT]
      ring
    simp only [orderedUStatistic_def, smul_eq_mul, h1_term, Finset.sum_add_distrib, mul_add]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have h2_eq :
      (n : ℝ) * orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ (Δ (w 0).1 + Δ (w 1).1) * catWeight q (w 0).2 (w 1).2) z =
        (2 / ((n : ℝ) - 1)) * ∑ k : Fin R, ((q k)⁻¹ - 1) *
          ∑ i : Fin n, (if (z i).2 = k then Δ (z i).1 else 0) := by
    simp only [orderedUStatistic_def, smul_eq_mul, Function.comp_apply]
    rw [card_finTwo_emb_real hn1]
    have hpre : (n : ℝ) * (((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ e : Fin 2 ↪ Fin n, (Δ (z (e 0)).1 + Δ (z (e 1)).1) *
          catWeight q (z (e 0)).2 (z (e 1)).2) =
        ((n : ℝ) - 1)⁻¹ *
          ∑ e : Fin 2 ↪ Fin n, (Δ (z (e 0)).1 + Δ (z (e 1)).1) *
            catWeight q (z (e 0)).2 (z (e 1)).2 := by
      field_simp [hn_pos.ne', hn_sub_pos.ne']
    rw [hpre]
    have hsum_e :
        ∑ e : Fin 2 ↪ Fin n, (Δ (z (e 0)).1 + Δ (z (e 1)).1) *
            catWeight q (z (e 0)).2 (z (e 1)).2 =
          2 * ∑ i : Fin n, Δ (z i).1 * ((q (z i).2)⁻¹ - 1) := by
      have hsplit_e (i j : Fin n) :
          (Δ (z i).1 + Δ (z j).1) * catWeight q (z i).2 (z j).2 =
            Δ (z i).1 * catWeight q (z i).2 (z j).2 +
              Δ (z j).1 * catWeight q (z i).2 (z j).2 := by ring
      rw [sum_finTwoEmb_eq (fun i j ↦ (Δ (z i).1 + Δ (z j).1) * catWeight q (z i).2 (z j).2)]
      simp_rw [hsplit_e, Finset.sum_add_distrib]
      have hswap_ij :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Δ (z j).1 * catWeight q (z i).2 (z j).2) =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Δ (z i).1 * catWeight q (z i).2 (z j).2 := by
        have hind1 :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Δ (z j).1 * catWeight q (z i).2 (z j).2) =
              ∑ i : Fin n, ∑ j : Fin n,
                if i ≠ j then Δ (z j).1 * catWeight q (z i).2 (z j).2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp [ne_comm]
        have hind2 :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Δ (z i).1 * catWeight q (z i).2 (z j).2) =
              ∑ j : Fin n, ∑ i : Fin n,
                if i ≠ j then Δ (z j).1 * catWeight q (z j).2 (z i).2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp [ne_comm]
        rw [hind1, hind2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · simp [hij]
        · have hsym : catWeight q (z j).2 (z i).2 = catWeight q (z i).2 (z j).2 := by
            simp only [catWeight_def, and_comm]
          simp [Ne.symm hij, hsym]
      rw [hswap_ij, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      dsimp only [q]
      rw [sum_erase_catWeight_pHat hn1 z i]
    rw [hsum_e]
    have hgroup :
        ∑ i : Fin n, Δ (z i).1 * ((q (z i).2)⁻¹ - 1) =
          ∑ k : Fin R, ((q k)⁻¹ - 1) * ∑ i : Fin n, (if (z i).2 = k then Δ (z i).1 else 0) := by
      have hterm (i : Fin n) :
          Δ (z i).1 * ((q (z i).2)⁻¹ - 1) =
            ∑ k : Fin R, ((q k)⁻¹ - 1) * if (z i).2 = k then Δ (z i).1 else 0 := by
        rw [show Δ (z i).1 * ((q (z i).2)⁻¹ - 1) =
            if (z i).2 ∈ Finset.univ then ((q (z i).2)⁻¹ - 1) * Δ (z i).1 else 0 by
          simp [mul_comm],
          ← Finset.sum_ite_eq' Finset.univ (z i).2 (fun k ↦ ((q k)⁻¹ - 1) * Δ (z i).1)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (z i).2 = k
        · simp [hk, mul_comm]
        · simp [hk, Ne.symm hk]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hgroup]
    ring
  have h3_eq :
      (n : ℝ) * orderedUStatistic
          (fun w : Fin 2 → ℝ × Fin R ↦ U * catWeight q (w 0).2 (w 1).2) z =
        U * ((n : ℝ) * ((R : ℝ) - 1) / ((n : ℝ) - 1)) := by
    simp only [orderedUStatistic_def, smul_eq_mul, Function.comp_apply]
    rw [card_finTwo_emb_real hn1,
      sum_finTwoEmb_eq (fun i j ↦ U * catWeight q (z i).2 (z j).2)]
    simp_rw [← Finset.mul_sum]
    dsimp only [q]
    simp_rw [sum_erase_catWeight_pHat hn1 z]
    have hsum_inv : ∑ i : Fin n, (pHat (z i).2 z)⁻¹ = (R : ℝ) * (n : ℝ) := by
      have hterm (i : Fin n) :
          (pHat (z i).2 z)⁻¹ = ∑ k : Fin R, (q k)⁻¹ * if (z i).2 = k then (1 : ℝ) else 0 := by
        rw [show (pHat (z i).2 z)⁻¹ =
            if (z i).2 ∈ Finset.univ then (q (z i).2)⁻¹ else 0 by simp [q],
          ← Finset.sum_ite_eq' Finset.univ (z i).2 (fun k ↦ (q k)⁻¹)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (z i).2 = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcat (k : Fin R) :
          ∑ i : Fin n, (q k)⁻¹ * (if (z i).2 = k then (1 : ℝ) else 0) = (n : ℝ) := by
        rw [← Finset.mul_sum]
        have hcnt : ∑ i : Fin n, (if (z i).2 = k then (1 : ℝ) else 0) = (n : ℝ) * q k := by
          simp only [q, pHat_def]
          field_simp [hn_pos.ne']
        rw [hcnt]
        dsimp only [q]
        field_simp [(hpHat k).ne']
      simp_rw [hcat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_sub : ∑ i : Fin n, ((pHat (z i).2 z)⁻¹ - 1) = (n : ℝ) * ((R : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, hsum_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    rw [hsum_sub]
    field_simp [hn_pos.ne', hn_sub_pos.ne']
  rw [hcm_eq, hsplit_u, mul_add, mul_add, h1_eq, h2_eq, h3_eq]

end DoublyCenteredIdentity

end Papers.arxiv_2610_34932
