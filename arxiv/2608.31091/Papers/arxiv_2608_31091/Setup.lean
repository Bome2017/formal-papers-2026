module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Problem Setup for Watermarked and Masked Recursive Discrete Distribution Estimation

Formalizes Section 2, Definition 1, and Definition 2 of `arXiv:2608.31091v1` (*Minimax bounds
for watermarked and masked
recursive discrete distribution estimation* by Millen Kanabar and Michael Gastpar).

## Main declarations

* `Papers.arxiv_2608_31091.Simplex`: the canonical probability simplex $\Delta_k$ on `Fin k`
  via `ProbabilityTheory.IsProbDist`.
* `Papers.arxiv_2608_31091.l2Sq`, `Papers.arxiv_2608_31091.l2Loss`: squared $\ell_2$ distance
  and extended-nonnegative loss on `Fin k → ℝ`.
* `Papers.arxiv_2608_31091.watermarkMarginal`, `Papers.arxiv_2608_31091.tildeAlpha`,
  `Papers.arxiv_2608_31091.chiSqSimplex`: marginal watermark distribution $\bar{Q}_\alpha$,
  posterior real-sample probability $\tilde{\alpha}_w$, and Pearson $\chi^2$-divergence on
  `Simplex`.
* `Papers.arxiv_2608_31091.unassistedKernel`, `Papers.arxiv_2608_31091.watermarkKernel`,
  `Papers.arxiv_2608_31091.oracleKernel`: recursive joint sampling kernels $\bar{P}_{t, p}$,
  $\bar{P}_{t, p}^{(\mathrm{w})}$, and $\bar{P}_{t, p}^{(\mathrm{o})}$ constructed via
  `ProbabilityTheory.Kernel.compProd`.
* `Papers.arxiv_2608_31091.unassistedMinimaxRisk`,
  `Papers.arxiv_2608_31091.watermarkMinimaxRisk`,
  `Papers.arxiv_2608_31091.oracleMinimaxRisk`: minimax expected $\ell_2^2$ losses
  $r_{t, k}$, $r_{t, k}^{(\mathrm{w})}$, and $r_{t, k}^{(\mathrm{o})}$ via
  `ProbabilityTheory.minimaxRisk`.
* `Papers.arxiv_2608_31091.memTermG`, `Papers.arxiv_2608_31091.memTermH`,
  `Papers.arxiv_2608_31091.watermarkMemTermG`,
  `Papers.arxiv_2608_31091.watermarkMemTermH`: memory terms $g_t(\rho)$, $h_t(\rho)$,
  $g_t^{(\mathrm{w})}(\rho)$, and $h_t^{(\mathrm{w})}(\rho)$.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Section 2 (`Problem Setup`), Definition 1 (Eq. (3), lines 174–180),
  Definition 2 (Eqs. (4)–(5), lines 194–202), and Appendix A.1
  (Eq. (17)).

## Formalization Notes

None for Section 2 and Definitions 1–2.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Probability simplex, squared l2 loss, and watermark channel quantities -/

section SimplexAndLoss

/-- The probability simplex $\Delta_k$ on `Fin k`, represented canonically via
`ProbabilityTheory.IsProbDist`. -/
abbrev Simplex (k : ℕ) := {p : Fin k → ℝ // IsProbDist p}

/-- The canonical measure on `Fin k` associated to `p : Simplex k`. -/
noncomputable def Simplex.toMeasure {k : ℕ} (p : Simplex k) : Measure (Fin k) :=
  p.2.toPMF.toMeasure

/-- Unfolding formula for `Simplex.toMeasure`. -/
lemma Simplex.toMeasure_def {k : ℕ} (p : Simplex k) :
    p.toMeasure = p.2.toPMF.toMeasure := by rfl

instance {k : ℕ} (p : Simplex k) : IsProbabilityMeasure p.toMeasure := by
  dsimp [Simplex.toMeasure]; infer_instance

/-- Singleton measure of `p.toMeasure` at `x : Fin k`. -/
@[simp, grind =]
lemma Simplex.toMeasure_singleton {k : ℕ} (p : Simplex k) (x : Fin k) :
    p.toMeasure {x} = ENNReal.ofReal (p.1 x) := by
  rw [Simplex.toMeasure_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    IsProbDist.toPMF_apply]

/-- Real singleton measure of `p.toMeasure` at `x : Fin k`. -/
@[simp, grind =]
lemma Simplex.toMeasure_real_singleton {k : ℕ} (p : Simplex k) (x : Fin k) :
    p.toMeasure.real {x} = p.1 x := by
  rw [Measure.real, Simplex.toMeasure_singleton, ENNReal.toReal_ofReal (p.2.nonneg x)]

/-- Squared $\ell_2$ distance $\ell_2^2(p, q) = \sum_{x \in \mathrm{Fin}\, k} (p[x] - q[x])^2$. -/
def l2Sq {k : ℕ} (p q : Fin k → ℝ) : ℝ :=
  ∑ x : Fin k, (p x - q x) ^ 2

/-- Unfolding formula for `l2Sq`. -/
lemma l2Sq_def {k : ℕ} (p q : Fin k → ℝ) :
    l2Sq p q = ∑ x : Fin k, (p x - q x) ^ 2 := by rfl

@[simp, grind =]
lemma l2Sq_self {k : ℕ} (p : Fin k → ℝ) : l2Sq p p = 0 := by
  simp [l2Sq_def]

lemma l2Sq_comm {k : ℕ} (p q : Fin k → ℝ) : l2Sq p q = l2Sq q p := by
  simp only [l2Sq_def]; refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma l2Sq_nonneg {k : ℕ} (p q : Fin k → ℝ) : 0 ≤ l2Sq p q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Any two distributions in `Simplex k` satisfy `l2Sq p.1 q.1 ≤ 2`. -/
lemma l2Sq_le_two {k : ℕ} (p q : Simplex k) : l2Sq p.1 q.1 ≤ 2 := by
  have hp_sq : ∑ x : Fin k, p.1 x ^ 2 ≤ 1 := by
    calc ∑ x : Fin k, p.1 x ^ 2 ≤ ∑ x : Fin k, p.1 x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [sq]
          exact mul_le_of_le_one_right (p.2.nonneg x) (p.2.le_one x)
      _ = 1 := p.2.sum_eq_one
  have hq_sq : ∑ x : Fin k, q.1 x ^ 2 ≤ 1 := by
    calc ∑ x : Fin k, q.1 x ^ 2 ≤ ∑ x : Fin k, q.1 x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [sq]
          exact mul_le_of_le_one_right (q.2.nonneg x) (q.2.le_one x)
      _ = 1 := q.2.sum_eq_one
  have hpq : 0 ≤ ∑ x : Fin k, p.1 x * q.1 x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.2.nonneg x) (q.2.nonneg x)
  calc l2Sq p.1 q.1
      = ∑ x : Fin k, (p.1 x ^ 2 - 2 * (p.1 x * q.1 x) + q.1 x ^ 2) := by
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x : Fin k, p.1 x ^ 2 - 2 * ∑ x : Fin k, p.1 x * q.1 x + ∑ x : Fin k, q.1 x ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ 1 - 0 + 1 := by linarith
    _ = 2 := by norm_num

@[fun_prop]
lemma measurable_l2Sq {k : ℕ} :
    Measurable (fun pq : (Fin k → ℝ) × (Fin k → ℝ) ↦ l2Sq pq.1 pq.2) := by
  unfold l2Sq
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  exact ((measurable_pi_apply x).comp measurable_fst |>.sub
    ((measurable_pi_apply x).comp measurable_snd)).pow_const 2

@[fun_prop]
lemma measurable_l2Sq_left {k : ℕ} (p : Fin k → ℝ) : Measurable (fun q ↦ l2Sq p q) :=
  measurable_l2Sq.comp (measurable_const.prodMk measurable_id)

/-- Extended-nonnegative squared $\ell_2$ loss $\ell_2^2(p, q)$ used in `minimaxRisk`. -/
noncomputable def l2Loss {k : ℕ} (p q : Simplex k) : ℝ≥0∞ :=
  ENNReal.ofReal (l2Sq p.1 q.1)

/-- Unfolding formula for `l2Loss`. -/
lemma l2Loss_def {k : ℕ} (p q : Simplex k) :
    l2Loss p q = ENNReal.ofReal (l2Sq p.1 q.1) := by rfl

@[fun_prop]
lemma measurable_l2Loss_left {k : ℕ} (p : Simplex k) : Measurable (l2Loss p) :=
  (measurable_l2Sq_left p.1).comp measurable_subtype_coe |>.ennreal_ofReal

/-- Convex combination `(1 - θ) • p + θ • q` in `Simplex k`. -/
def simplexMix {k : ℕ} (θ : unitInterval) (p q : Simplex k) : Simplex k :=
  ⟨fun x ↦ (1 - (θ : ℝ)) * p.1 x + (θ : ℝ) * q.1 x, by
    refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · have h0 : 0 ≤ (θ : ℝ) := unitInterval.nonneg θ
      have h1 : 0 ≤ 1 - (θ : ℝ) := sub_nonneg.mpr (unitInterval.le_one θ)
      exact add_nonneg (mul_nonneg h1 (p.2.nonneg x)) (mul_nonneg h0 (q.2.nonneg x))
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.2.sum_eq_one, q.2.sum_eq_one]
      ring⟩

@[simp, grind =]
lemma simplexMix_apply {k : ℕ} (θ : unitInterval) (p q : Simplex k) (x : Fin k) :
    (simplexMix θ p q).1 x = (1 - (θ : ℝ)) * p.1 x + (θ : ℝ) * q.1 x := by rfl

/-- Marginal watermark distribution $\bar{Q}_\alpha = \alpha Q_1 + (1 - \alpha) Q_0$. -/
def watermarkMarginal {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) : Simplex kW :=
  simplexMix α Q₀ Q₁

/-- Unfolding formula for `watermarkMarginal`. -/
lemma watermarkMarginal_def {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) :
    watermarkMarginal α Q₀ Q₁ = simplexMix α Q₀ Q₁ := by rfl

@[simp, grind =]
lemma watermarkMarginal_apply {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) (w : Fin kW) :
    (watermarkMarginal α Q₀ Q₁).1 w = (α : ℝ) * Q₁.1 w + (1 - (α : ℝ)) * Q₀.1 w := by
  rw [watermarkMarginal_def, simplexMix_apply]; ring

/-- Posterior real-sample probability given watermark output $w$,
$\tilde{\alpha}_w = \alpha Q_1[w] / \bar{Q}_\alpha[w]$ (guarded to $0$ on zero-probability
outputs). -/
noncomputable def tildeAlpha {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) (w : Fin kW) : ℝ :=
  (α : ℝ) * Q₁.1 w / (watermarkMarginal α Q₀ Q₁).1 w

/-- Unfolding formula for `tildeAlpha`. -/
lemma tildeAlpha_def {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) (w : Fin kW) :
    tildeAlpha α Q₀ Q₁ w = (α : ℝ) * Q₁.1 w / (watermarkMarginal α Q₀ Q₁).1 w := by rfl

lemma tildeAlpha_nonneg {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) (w : Fin kW) :
    0 ≤ tildeAlpha α Q₀ Q₁ w :=
  div_nonneg (mul_nonneg (unitInterval.nonneg α) (Q₁.2.nonneg w))
    ((watermarkMarginal α Q₀ Q₁).2.nonneg w)

lemma tildeAlpha_le_one {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) (w : Fin kW) :
    tildeAlpha α Q₀ Q₁ w ≤ 1 := by
  rw [tildeAlpha_def]
  have hQbar := (watermarkMarginal α Q₀ Q₁).2.nonneg w
  rcases hQbar.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, watermarkMarginal_apply]
    have h0 : 0 ≤ (1 - (α : ℝ)) * Q₀.1 w :=
      mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α)) (Q₀.2.nonneg w)
    linarith

/-- Bundled `unitInterval` version of `tildeAlpha`. -/
noncomputable def tildeAlphaUI {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (w : Fin kW) : unitInterval :=
  ⟨tildeAlpha α Q₀ Q₁ w, tildeAlpha_nonneg α Q₀ Q₁ w, tildeAlpha_le_one α Q₀ Q₁ w⟩

@[simp, grind =]
lemma tildeAlphaUI_coe {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) (w : Fin kW) :
    (tildeAlphaUI α Q₀ Q₁ w : ℝ) = tildeAlpha α Q₀ Q₁ w := by rfl

/-- Fundamental identity: `Qbar[w] * tildeAlpha w = α * Q₁[w]`. -/
lemma watermarkMarginal_mul_tildeAlpha {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (w : Fin kW) :
    (watermarkMarginal α Q₀ Q₁).1 w * tildeAlpha α Q₀ Q₁ w = (α : ℝ) * Q₁.1 w := by
  rw [tildeAlpha_def]
  rcases ((watermarkMarginal α Q₀ Q₁).2.nonneg w).eq_or_lt with h0 | hpos
  · have hsum0 : (α : ℝ) * Q₁.1 w + (1 - (α : ℝ)) * Q₀.1 w = 0 := by
      simpa only [watermarkMarginal_apply] using h0.symm
    have ha : 0 ≤ (α : ℝ) * Q₁.1 w := mul_nonneg (unitInterval.nonneg α) (Q₁.2.nonneg w)
    have hb : 0 ≤ (1 - (α : ℝ)) * Q₀.1 w :=
      mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α)) (Q₀.2.nonneg w)
    have hnum0 : (α : ℝ) * Q₁.1 w = 0 := by linarith
    rw [← h0, zero_mul, hnum0]
  · exact mul_div_cancel₀ _ hpos.ne'

/-- Complementary identity: `Qbar[w] * (1 - tildeAlpha w) = (1 - α) * Q₀[w]`. -/
lemma watermarkMarginal_mul_one_sub_tildeAlpha {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (w : Fin kW) :
    (watermarkMarginal α Q₀ Q₁).1 w * (1 - tildeAlpha α Q₀ Q₁ w) =
      (1 - (α : ℝ)) * Q₀.1 w := by
  rw [mul_sub, mul_one, watermarkMarginal_mul_tildeAlpha, watermarkMarginal_apply]; ring

/-- Expectation of `tildeAlpha` under $\bar{Q}_\alpha$ equals $\alpha$. -/
lemma sum_watermarkMarginal_mul_tildeAlpha {kW : ℕ} (α : unitInterval) (Q₀ Q₁ : Simplex kW) :
    ∑ w : Fin kW, (watermarkMarginal α Q₀ Q₁).1 w * tildeAlpha α Q₀ Q₁ w = (α : ℝ) := by
  simp_rw [watermarkMarginal_mul_tildeAlpha, ← Finset.mul_sum, Q₁.2.sum_eq_one, mul_one]

/-- Pearson $\chi^2$-divergence on `Simplex kW`, defined directly via
`InformationTheory.chiSqDiv`. -/
noncomputable def chiSqSimplex {kW : ℕ} (Q₁ Q₂ : Simplex kW) : ℝ≥0∞ :=
  chiSqDiv Q₁.toMeasure Q₂.toMeasure

/-- Unfolding formula for `chiSqSimplex`. -/
lemma chiSqSimplex_def {kW : ℕ} (Q₁ Q₂ : Simplex kW) :
    chiSqSimplex Q₁ Q₂ = chiSqDiv Q₁.toMeasure Q₂.toMeasure := by rfl

/-- Absolute continuity characterization for finite simplex distributions. -/
lemma simplex_toMeasure_ac_iff {kW : ℕ} (Q₁ Q₂ : Simplex kW) :
    Q₁.toMeasure ≪ Q₂.toMeasure ↔ ∀ w : Fin kW, Q₂.1 w = 0 → Q₁.1 w = 0 := by
  constructor
  · intro hac w hw2
    have hq2 : Q₂.toMeasure {w} = 0 := by simp [hw2]
    have hq1 : Q₁.toMeasure {w} = 0 := hac hq2
    simp only [Simplex.toMeasure_singleton, ENNReal.ofReal_eq_zero] at hq1
    exact le_antisymm hq1 (Q₁.2.nonneg w)
  · intro hzero
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hws : w ∈ s := (Set.toFinite s).mem_toFinset.mp hw
    have hq2 : Q₂.toMeasure {w} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hws) hs
    simp only [Simplex.toMeasure_singleton, ENNReal.ofReal_eq_zero] at hq2
    have hw2 : Q₂.1 w = 0 := le_antisymm hq2 (Q₂.2.nonneg w)
    simp [hzero w hw2]

/-- Closed-form sum formula for `chiSqSimplex Q₁ Q₂` whenever `Q₁.toMeasure ≪ Q₂.toMeasure`. -/
lemma chiSqSimplex_eq_ofReal_sum_of_ac {kW : ℕ} {Q₁ Q₂ : Simplex kW}
    (hac : Q₁.toMeasure ≪ Q₂.toMeasure) :
    chiSqSimplex Q₁ Q₂ =
      ENNReal.ofReal (∑ w : Fin kW, Q₂.1 w * (Q₁.1 w / Q₂.1 w - 1) ^ 2) := by
  rw [chiSqSimplex_def, chiSqDiv_of_ac hac, lintegral_fintype]
  have hzero := (simplex_toMeasure_ac_iff Q₁ Q₂).mp hac
  have hterm : ∀ w : Fin kW,
      ENNReal.ofReal (((Q₁.toMeasure.rnDeriv Q₂.toMeasure w).toReal - 1) ^ 2) *
        Q₂.toMeasure {w} =
      ENNReal.ofReal (Q₂.1 w * (Q₁.1 w / Q₂.1 w - 1) ^ 2) := fun w ↦ by
    rcases (Q₂.2.nonneg w).eq_or_lt with h2 | h2pos
    · have h1 := hzero w h2.symm
      simp [← h2, h1]
    · have hne : Q₂.toMeasure {w} ≠ 0 := by
        simp only [Simplex.toMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero]
        linarith
      rw [Measure.rnDeriv_eq_measure_singleton_div hne (measure_ne_top _ _)]
      simp only [Simplex.toMeasure_singleton, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (Q₁.2.nonneg w), ENNReal.toReal_ofReal h2pos.le,
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
    mul_nonneg (Q₂.2.nonneg w) (sq_nonneg _)]

/-- Alternative `∑ w, Q₁[w]^2 / Q₂[w] - 1` formula for `1 + chiSqSimplex Q₁ Q₂` when `Q₁ ≪ Q₂`. -/
lemma one_add_toReal_chiSqSimplex_eq {kW : ℕ} {Q₁ Q₂ : Simplex kW}
    (hac : Q₁.toMeasure ≪ Q₂.toMeasure) :
    1 + (chiSqSimplex Q₁ Q₂).toReal = ∑ w : Fin kW, Q₁.1 w ^ 2 / Q₂.1 w := by
  rw [chiSqSimplex_eq_ofReal_sum_of_ac hac, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Q₂.2.nonneg w) (sq_nonneg _))]
  have hzero := (simplex_toMeasure_ac_iff Q₁ Q₂).mp hac
  have hid : ∑ w : Fin kW, Q₂.1 w * (Q₁.1 w / Q₂.1 w - 1) ^ 2 =
      ∑ w : Fin kW, (Q₁.1 w ^ 2 / Q₂.1 w - 2 * Q₁.1 w + Q₂.1 w) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rcases (Q₂.2.nonneg w).eq_or_lt with h2 | h2pos
    · have h1 := hzero w h2.symm
      simp [← h2, h1]
    · field_simp [h2pos.ne']; ring
  rw [hid]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Q₁.2.sum_eq_one, Q₂.2.sum_eq_one]
  ring

/-- `1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal` relates directly to
`∑ w, Qbar[w] * tildeAlpha w ^ 2 = α^2 * (1 + χ²(Q₁ ‖ Qbar))` whenever `0 < α`. -/
lemma sum_watermarkMarginal_mul_tildeAlpha_sq {kW : ℕ} {α : unitInterval} (hα : 0 < (α : ℝ))
    (Q₀ Q₁ : Simplex kW) :
    ∑ w : Fin kW, (watermarkMarginal α Q₀ Q₁).1 w * tildeAlpha α Q₀ Q₁ w ^ 2 =
      (α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) := by
  have hac : Q₁.toMeasure ≪ (watermarkMarginal α Q₀ Q₁).toMeasure := by
    rw [simplex_toMeasure_ac_iff]
    intro w hw
    have ha0 : 0 ≤ (1 - (α : ℝ)) * Q₀.1 w :=
      mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α)) (Q₀.2.nonneg w)
    have hq1_le : (α : ℝ) * Q₁.1 w = 0 := by
      have hm : (α : ℝ) * Q₁.1 w + (1 - (α : ℝ)) * Q₀.1 w = 0 := by
        simpa only [watermarkMarginal_apply] using hw
      linarith [mul_nonneg hα.le (Q₁.2.nonneg w)]
    exact (mul_eq_zero.mp hq1_le).resolve_left hα.ne'
  rw [one_add_toReal_chiSqSimplex_eq hac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rcases ((watermarkMarginal α Q₀ Q₁).2.nonneg w).eq_or_lt with h0 | hpos
  · have hq1 := (simplex_toMeasure_ac_iff Q₁ _).mp hac w h0.symm
    simp only [tildeAlpha_def]
    rw [← h0, hq1]
    simp
  · rw [tildeAlpha_def]
    field_simp [hpos.ne']

/-- When `0 < α`, `chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)` is finite (`≠ ⊤`). -/
lemma chiSqSimplex_watermarkMarginal_ne_top {kW : ℕ} {α : unitInterval} (hα : 0 < (α : ℝ))
    (Q₀ Q₁ : Simplex kW) :
    chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁) ≠ ⊤ := by
  have hac : Q₁.toMeasure ≪ (watermarkMarginal α Q₀ Q₁).toMeasure := by
    rw [simplex_toMeasure_ac_iff]
    intro w hw
    have ha0 : 0 ≤ (1 - (α : ℝ)) * Q₀.1 w :=
      mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α)) (Q₀.2.nonneg w)
    have hq1_le : (α : ℝ) * Q₁.1 w = 0 := by
      have hm : (α : ℝ) * Q₁.1 w + (1 - (α : ℝ)) * Q₀.1 w = 0 := by
        simpa only [watermarkMarginal_apply] using hw
      linarith [mul_nonneg hα.le (Q₁.2.nonneg w)]
    exact (mul_eq_zero.mp hq1_le).resolve_left hα.ne'
  rw [chiSqSimplex_eq_ofReal_sum_of_ac hac]
  exact ENNReal.ofReal_ne_top

end SimplexAndLoss

/-! ### Recursive observation histories and Markov kernels (Section 2) -/

section RecursiveSetup

/-- Data history up to stage `t` in the unassisted setting: nested tuples of `Fin (n i) → Fin k`
for `i ∈ [0 : t]`. -/
@[expose] def UDataHist (n : ℕ → ℕ) (k : ℕ) : ℕ → Type
  | 0 => Fin (n 0) → Fin k
  | t + 1 => UDataHist n k t × (Fin (n (t + 1)) → Fin k)

/-- Data history up to stage `t` in the watermarked setting: nested tuples of
`(Fin (n i) → Fin k) × (Fin (n i) → Fin kW)` for `i ∈ [0 : t]`. -/
@[expose] def WDataHist (n : ℕ → ℕ) (k kW : ℕ) : ℕ → Type
  | 0 => (Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)
  | t + 1 => WDataHist n k kW t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Fin kW))

/-- Data history up to stage `t` in the oracle-assisted setting: nested tuples of
`(Fin (n i) → Fin k) × (Fin (n i) → Bool)` for `i ∈ [0 : t]`. -/
@[expose] def ODataHist (n : ℕ → ℕ) (k : ℕ) : ℕ → Type
  | 0 => (Fin (n 0) → Fin k) × (Fin (n 0) → Bool)
  | t + 1 => ODataHist n k t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Bool))

instance instFintypeUDataHist (n : ℕ → ℕ) (k : ℕ) : ∀ t, Fintype (UDataHist n k t)
  | 0 => inferInstanceAs (Fintype (Fin (n 0) → Fin k))
  | t + 1 =>
      @instFintypeProd _ _ (instFintypeUDataHist n k t) inferInstance

instance instMeasurableSpaceUDataHist (n : ℕ → ℕ) (k : ℕ) :
    ∀ t, MeasurableSpace (UDataHist n k t)
  | 0 => inferInstanceAs (MeasurableSpace (Fin (n 0) → Fin k))
  | t + 1 =>
      @Prod.instMeasurableSpace _ _ (instMeasurableSpaceUDataHist n k t) inferInstance

instance instMeasurableSingletonClassUDataHist (n : ℕ → ℕ) (k : ℕ) :
    ∀ t, MeasurableSingletonClass (UDataHist n k t)
  | 0 => inferInstanceAs (MeasurableSingletonClass (Fin (n 0) → Fin k))
  | t + 1 =>
      let _ := instMeasurableSpaceUDataHist n k t
      let _ := instMeasurableSingletonClassUDataHist n k t
      inferInstanceAs (MeasurableSingletonClass (UDataHist n k t × (Fin (n (t + 1)) → Fin k)))

instance instDiscreteMeasurableSpaceUDataHist (n : ℕ → ℕ) (k : ℕ) :
    ∀ t, DiscreteMeasurableSpace (UDataHist n k t)
  | 0 => inferInstanceAs (DiscreteMeasurableSpace (Fin (n 0) → Fin k))
  | t + 1 =>
      let _ := instMeasurableSpaceUDataHist n k t
      let _ := instDiscreteMeasurableSpaceUDataHist n k t
      inferInstanceAs (DiscreteMeasurableSpace (UDataHist n k t × (Fin (n (t + 1)) → Fin k)))

instance instFintypeWDataHist (n : ℕ → ℕ) (k kW : ℕ) : ∀ t, Fintype (WDataHist n k kW t)
  | 0 => inferInstanceAs (Fintype ((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)))
  | t + 1 =>
      @instFintypeProd _ _ (instFintypeWDataHist n k kW t) inferInstance

instance instMeasurableSpaceWDataHist (n : ℕ → ℕ) (k kW : ℕ) :
    ∀ t, MeasurableSpace (WDataHist n k kW t)
  | 0 => inferInstanceAs (MeasurableSpace ((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)))
  | t + 1 =>
      @Prod.instMeasurableSpace _ _ (instMeasurableSpaceWDataHist n k kW t) inferInstance

instance instMeasurableSingletonClassWDataHist (n : ℕ → ℕ) (k kW : ℕ) :
    ∀ t, MeasurableSingletonClass (WDataHist n k kW t)
  | 0 => inferInstanceAs (MeasurableSingletonClass ((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)))
  | t + 1 =>
      let _ := instMeasurableSpaceWDataHist n k kW t
      let _ := instMeasurableSingletonClassWDataHist n k kW t
      inferInstanceAs (MeasurableSingletonClass
        (WDataHist n k kW t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Fin kW))))

instance instDiscreteMeasurableSpaceWDataHist (n : ℕ → ℕ) (k kW : ℕ) :
    ∀ t, DiscreteMeasurableSpace (WDataHist n k kW t)
  | 0 => inferInstanceAs (DiscreteMeasurableSpace ((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)))
  | t + 1 =>
      let _ := instMeasurableSpaceWDataHist n k kW t
      let _ := instDiscreteMeasurableSpaceWDataHist n k kW t
      inferInstanceAs (DiscreteMeasurableSpace
        (WDataHist n k kW t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Fin kW))))

instance instFintypeODataHist (n : ℕ → ℕ) (k : ℕ) : ∀ t, Fintype (ODataHist n k t)
  | 0 => inferInstanceAs (Fintype ((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)))
  | t + 1 =>
      @instFintypeProd _ _ (instFintypeODataHist n k t) inferInstance

instance instMeasurableSpaceODataHist (n : ℕ → ℕ) (k : ℕ) :
    ∀ t, MeasurableSpace (ODataHist n k t)
  | 0 => inferInstanceAs (MeasurableSpace ((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)))
  | t + 1 =>
      @Prod.instMeasurableSpace _ _ (instMeasurableSpaceODataHist n k t) inferInstance

instance instMeasurableSingletonClassODataHist (n : ℕ → ℕ) (k : ℕ) :
    ∀ t, MeasurableSingletonClass (ODataHist n k t)
  | 0 => inferInstanceAs (MeasurableSingletonClass ((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)))
  | t + 1 =>
      let _ := instMeasurableSpaceODataHist n k t
      let _ := instMeasurableSingletonClassODataHist n k t
      inferInstanceAs (MeasurableSingletonClass
        (ODataHist n k t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Bool))))

instance instDiscreteMeasurableSpaceODataHist (n : ℕ → ℕ) (k : ℕ) :
    ∀ t, DiscreteMeasurableSpace (ODataHist n k t)
  | 0 => inferInstanceAs (DiscreteMeasurableSpace ((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)))
  | t + 1 =>
      let _ := instMeasurableSpaceODataHist n k t
      let _ := instDiscreteMeasurableSpaceODataHist n k t
      inferInstanceAs (DiscreteMeasurableSpace
        (ODataHist n k t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Bool))))

/-- Measurable equivalence `(Fin (n 0) → Fin k) ≃ᵐ UDataHist n k 0`. -/
@[expose] def uHistZeroEquiv (n : ℕ → ℕ) (k : ℕ) : (Fin (n 0) → Fin k) ≃ᵐ UDataHist n k 0 :=
  ⟨{ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    measurable_of_countable _, measurable_of_countable _⟩

/-- Measurable equivalence
`(UDataHist n k t × (Fin (n (t + 1)) → Fin k)) ≃ᵐ UDataHist n k (t + 1)`. -/
@[expose] def uHistSuccEquiv (n : ℕ → ℕ) (k t : ℕ) :
    (UDataHist n k t × (Fin (n (t + 1)) → Fin k)) ≃ᵐ UDataHist n k (t + 1) :=
  ⟨{ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    measurable_of_countable _, measurable_of_countable _⟩

/-- Measurable equivalence
`((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)) ≃ᵐ WDataHist n k kW 0`. -/
@[expose] def wHistZeroEquiv (n : ℕ → ℕ) (k kW : ℕ) :
    ((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)) ≃ᵐ WDataHist n k kW 0 :=
  ⟨{ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    measurable_of_countable _, measurable_of_countable _⟩

/-- Measurable equivalence
`WDataHist n k kW t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Fin kW)) ≃ᵐ
WDataHist n k kW (t + 1)`. -/
@[expose] def wHistSuccEquiv (n : ℕ → ℕ) (k kW t : ℕ) :
    (WDataHist n k kW t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Fin kW))) ≃ᵐ
      WDataHist n k kW (t + 1) :=
  ⟨{ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    measurable_of_countable _, measurable_of_countable _⟩

/-- Measurable equivalence
`((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)) ≃ᵐ ODataHist n k 0`. -/
@[expose] def oHistZeroEquiv (n : ℕ → ℕ) (k : ℕ) :
    ((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)) ≃ᵐ ODataHist n k 0 :=
  ⟨{ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    measurable_of_countable _, measurable_of_countable _⟩

/-- Measurable equivalence
`ODataHist n k t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Bool)) ≃ᵐ
ODataHist n k (t + 1)`. -/
@[expose] def oHistSuccEquiv (n : ℕ → ℕ) (k t : ℕ) :
    (ODataHist n k t × ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Bool))) ≃ᵐ
      ODataHist n k (t + 1) :=
  ⟨{ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    measurable_of_countable _, measurable_of_countable _⟩

/-- Auxiliary randomness prefix projection `Π j : Fin (t + 1), U j.1` from `Π i : ℕ, U i`. -/
@[expose] def auxPrefix {U : ℕ → Type*} (t : ℕ) (u : ∀ i, U i) : (j : Fin (t + 1)) → U j.1 :=
  fun i ↦ u i.1

@[fun_prop]
lemma measurable_auxPrefix {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (t : ℕ) :
    Measurable (auxPrefix (U := U) t) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

/-- Canonical single-sample unassisted mixture measure: `α • p + (1 - α) • qhat`. -/
noncomputable def unassistedSingleSample {k : ℕ} (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) : Measure (Fin k) :=
  (simplexMix α qhat p).toMeasure

lemma unassistedSingleSample_def {k : ℕ} (p : Simplex k) (α : unitInterval) (qhat : Simplex k) :
    unassistedSingleSample p α qhat = (simplexMix α qhat p).toMeasure := by rfl

instance {k : ℕ} (p : Simplex k) (α : unitInterval) (qhat : Simplex k) :
    IsProbabilityMeasure (unassistedSingleSample p α qhat) := by
  rw [unassistedSingleSample_def]; infer_instance

lemma unassistedSingleSample_singleton {k : ℕ} (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) (x : Fin k) :
    unassistedSingleSample p α qhat {x} =
      ENNReal.ofReal ((1 - (α : ℝ)) * qhat.1 x + (α : ℝ) * p.1 x) := by
  rw [unassistedSingleSample_def, Simplex.toMeasure_singleton, simplexMix_apply]

/-- Canonical single-sample oracle-assisted measure `(X, Y)` with `Y ~ Ber(α)` and
`X | Y ~ (if Y then p else qhat)`. -/
noncomputable def oracleSingleSample {k : ℕ} (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) : Measure (Fin k × Bool) :=
  (bernoulliMeasure true false α ⊗ₘ
    Kernel.mk (fun y : Bool ↦ if y then p.toMeasure else qhat.toMeasure)
      (measurable_of_countable _)).map Prod.swap

/-- Canonical single-sample watermarked measure `(X, W)` generated from `Y ~ Ber(α)`,
`X | Y ~ (if Y then p else qhat)`, and `W | Y ~ (if Y then Q₁ else Q₀)`. -/
noncomputable def watermarkSingleSample {k kW : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) : Measure (Fin k × Fin kW) :=
  (bernoulliMeasure true false α ⊗ₘ
    Kernel.mk (fun y : Bool ↦
      if y then p.toMeasure.prod Q₁.toMeasure else qhat.toMeasure.prod Q₀.toMeasure)
      (measurable_of_countable _)).snd

instance {k : ℕ} (p : Simplex k) (α : unitInterval) (qhat : Simplex k) :
    IsProbabilityMeasure (oracleSingleSample p α qhat) := by
  dsimp [oracleSingleSample]
  have : IsMarkovKernel (Kernel.mk (fun y : Bool ↦ if y then p.toMeasure else qhat.toMeasure)
      (measurable_of_countable _)) :=
    ⟨fun y ↦ by simp only [Kernel.coe_mk]; cases y <;> dsimp <;> infer_instance⟩
  infer_instance

instance {k kW : ℕ} (p : Simplex k) (α : unitInterval) (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) :
    IsProbabilityMeasure (watermarkSingleSample p α Q₀ Q₁ qhat) := by
  dsimp [watermarkSingleSample]
  have : IsMarkovKernel (Kernel.mk (fun y : Bool ↦
      if y then p.toMeasure.prod Q₁.toMeasure else qhat.toMeasure.prod Q₀.toMeasure)
      (measurable_of_countable _)) :=
    ⟨fun y ↦ by simp only [Kernel.coe_mk]; cases y <;> dsimp <;> infer_instance⟩
  infer_instance

/-- Singleton probability of `watermarkSingleSample` at `(x, w)`:
`α * p[x] * Q₁[w] + (1 - α) * qhat[x] * Q₀[w]`. -/
lemma watermarkSingleSample_singleton {k kW : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) (x : Fin k) (w : Fin kW) :
    watermarkSingleSample p α Q₀ Q₁ qhat {(x, w)} =
      ENNReal.ofReal ((α : ℝ) * p.1 x * Q₁.1 w + (1 - (α : ℝ)) * qhat.1 x * Q₀.1 w) := by
  rw [watermarkSingleSample, Measure.snd_apply (measurableSet_singleton (x, w))]
  set κ : Kernel Bool (Fin k × Fin kW) := Kernel.mk (fun y : Bool ↦
    if y then p.toMeasure.prod Q₁.toMeasure else qhat.toMeasure.prod Q₀.toMeasure)
    (measurable_of_countable _)
  have hκ : IsMarkovKernel κ :=
    ⟨fun y ↦ by simp only [κ, Kernel.coe_mk]; cases y <;> dsimp <;> infer_instance⟩
  have hpre : Prod.snd ⁻¹' {(x, w)} = (Set.univ : Set Bool) ×ˢ {(x, w)} := by
    ext ⟨y, xw⟩; simp
  rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton (x, w)),
    Measure.restrict_univ, lintegral_fintype, Fintype.sum_bool]
  have htrue : κ true {(x, w)} = ENNReal.ofReal (p.1 x * Q₁.1 w) := by
    simp only [κ, Kernel.coe_mk, ↓reduceIte]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Simplex.toMeasure_singleton, Simplex.toMeasure_singleton,
      ENNReal.ofReal_mul (p.2.nonneg x)]
  have hfalse : κ false {(x, w)} = ENNReal.ofReal (qhat.1 x * Q₀.1 w) := by
    simp only [κ, Kernel.coe_mk, Bool.false_eq_true, ↓reduceIte]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Simplex.toMeasure_singleton, Simplex.toMeasure_singleton,
      ENNReal.ofReal_mul (qhat.2.nonneg x)]
  have hbt : bernoulliMeasure true false α {true} = (unitInterval.toNNReal α : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem α (measurableSet_singleton true) rfl (by simp)
  have hbf : bernoulliMeasure true false α {false} =
      (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_notMem_of_mem α (measurableSet_singleton false) (by simp) rfl
  have h1 : 0 ≤ (α : ℝ) * (p.1 x * Q₁.1 w) :=
    mul_nonneg (unitInterval.nonneg α) (mul_nonneg (p.2.nonneg x) (Q₁.2.nonneg w))
  have h2 : 0 ≤ (1 - (α : ℝ)) * (qhat.1 x * Q₀.1 w) :=
    mul_nonneg (sub_nonneg.mpr (unitInterval.le_one α))
      (mul_nonneg (qhat.2.nonneg x) (Q₀.2.nonneg w))
  rw [htrue, hfalse, hbt, hbf, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    mul_comm (ENNReal.ofReal (p.1 x * Q₁.1 w)),
    mul_comm (ENNReal.ofReal (qhat.1 x * Q₀.1 w)),
    ← ENNReal.ofReal_mul (unitInterval.nonneg α),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (unitInterval.le_one α)), ← ENNReal.ofReal_add h1 h2]
  congr 1; ring

/-- Singleton probability of `oracleSingleSample` at `(x, y)`. -/
lemma oracleSingleSample_singleton {k : ℕ} (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) (x : Fin k) (y : Bool) :
    oracleSingleSample p α qhat {(x, y)} =
      if y then ENNReal.ofReal ((α : ℝ) * p.1 x)
      else ENNReal.ofReal ((1 - (α : ℝ)) * qhat.1 x) := by
  rw [oracleSingleSample, Measure.map_apply measurable_swap (measurableSet_singleton (x, y)),
    show Prod.swap ⁻¹' {(x, y)} = {(y, x)} by ext ⟨a, b⟩; simp [Prod.swap, and_comm]]
  set κ : Kernel Bool (Fin k) :=
    Kernel.mk (fun b : Bool ↦ if b then p.toMeasure else qhat.toMeasure)
      (measurable_of_countable _)
  have hκ : IsMarkovKernel κ :=
    ⟨fun b ↦ by simp only [κ, Kernel.coe_mk]; cases b <;> dsimp <;> infer_instance⟩
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton y) (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _)]
  cases y
  · have hbf : bernoulliMeasure true false α {false} =
        (unitInterval.toNNReal (unitInterval.symm α) : ℝ≥0∞) :=
      bernoulliMeasure_apply_of_notMem_of_mem α (measurableSet_singleton false) (by simp) rfl
    simp [κ, hbf, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (unitInterval.le_one α))]
  · have hbt : bernoulliMeasure true false α {true} = (unitInterval.toNNReal α : ℝ≥0∞) :=
      bernoulliMeasure_apply_of_mem_of_notMem α (measurableSet_singleton true) rfl (by simp)
    simp [κ, hbt, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      ← ENNReal.ofReal_mul (unitInterval.nonneg α)]

/-- Posterior conditional distribution of `X` given watermark `w`,
`\tilde{P}_{w} = \tilde{\alpha}_w p + (1 - \tilde{\alpha}_w) \hat{q}`. -/
noncomputable def watermarkPosteriorX {k kW : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) (w : Fin kW) : Simplex k :=
  simplexMix (tildeAlphaUI α Q₀ Q₁ w) qhat p

@[simp, grind =]
lemma watermarkPosteriorX_apply {k kW : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) (w : Fin kW) (x : Fin k) :
    (watermarkPosteriorX p α Q₀ Q₁ qhat w).1 x =
      tildeAlpha α Q₀ Q₁ w * p.1 x + (1 - tildeAlpha α Q₀ Q₁ w) * qhat.1 x := by
  rw [watermarkPosteriorX, simplexMix_apply, tildeAlphaUI_coe]; ring

/-- Disintegration identity: swapping `(x, w)` into `(w, x)`, `watermarkSingleSample p α Q₀ Q₁ qhat`
equals `Qbar.toMeasure ⊗ₘ (w ↦ watermarkPosteriorX w)`. -/
lemma watermarkSingleSample_map_swap_eq_compProd {k kW : ℕ} (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) :
    (watermarkSingleSample p α Q₀ Q₁ qhat).map Prod.swap =
      (watermarkMarginal α Q₀ Q₁).toMeasure ⊗ₘ
        Kernel.mk (fun w ↦ (watermarkPosteriorX p α Q₀ Q₁ qhat w).toMeasure)
          (measurable_of_countable _) := by
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
    ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ⟨w, x⟩ _ ↦ ?_
  rw [Measure.map_apply measurable_swap (measurableSet_singleton (w, x)),
    show Prod.swap ⁻¹' {(w, x)} = {(x, w)} by ext ⟨a, b⟩; simp [Prod.swap, and_comm],
    watermarkSingleSample_singleton]
  have hκ : IsMarkovKernel (Kernel.mk (fun w ↦ (watermarkPosteriorX p α Q₀ Q₁ qhat w).toMeasure)
      (measurable_of_countable _)) :=
    ⟨fun _ ↦ by simp only [Kernel.coe_mk]; infer_instance⟩
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton w) (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _), Kernel.coe_mk,
    Simplex.toMeasure_singleton, Simplex.toMeasure_singleton, smul_eq_mul,
    ← ENNReal.ofReal_mul ((watermarkMarginal α Q₀ Q₁).2.nonneg w)]
  congr 1
  rw [watermarkPosteriorX_apply, mul_add, ← mul_assoc, watermarkMarginal_mul_tildeAlpha,
    ← mul_assoc, watermarkMarginal_mul_one_sub_tildeAlpha]
  ring

/-- Batch `X_t^{n_t}` single-stage product measure given previous estimate `qhat`. -/
noncomputable def unassistedBatchMeasure {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) : Measure (Fin n → Fin k) :=
  Measure.pi fun _ : Fin n ↦ unassistedSingleSample p α qhat

lemma unassistedBatchMeasure_def {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) :
    unassistedBatchMeasure n p α qhat =
      Measure.pi fun _ : Fin n ↦ unassistedSingleSample p α qhat := by rfl

instance {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval) (qhat : Simplex k) :
    IsProbabilityMeasure (unassistedBatchMeasure n p α qhat) := by
  rw [unassistedBatchMeasure_def]; infer_instance

/-- Batch `(X_t^{n_t}, Y_t^{n_t})` single-stage oracle product measure given `qhat`. -/
noncomputable def oracleBatchMeasure {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) : Measure ((Fin n → Fin k) × (Fin n → Bool)) :=
  (Measure.pi fun _ : Fin n ↦ oracleSingleSample p α qhat).map
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin k) (fun _ ↦ Bool))

lemma oracleBatchMeasure_def {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) :
    oracleBatchMeasure n p α qhat =
      (Measure.pi fun _ : Fin n ↦ oracleSingleSample p α qhat).map
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin k) (fun _ ↦ Bool)) := by rfl

instance {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval) (qhat : Simplex k) :
    IsProbabilityMeasure (oracleBatchMeasure n p α qhat) := by
  rw [oracleBatchMeasure_def]; infer_instance

/-- Batch `(X_t^{n_t}, W_t^{n_t})` single-stage watermarked product measure given `qhat`. -/
noncomputable def watermarkBatchMeasure {k kW : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) :
    Measure ((Fin n → Fin k) × (Fin n → Fin kW)) :=
  (Measure.pi fun _ : Fin n ↦ watermarkSingleSample p α Q₀ Q₁ qhat).map
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin k) (fun _ ↦ Fin kW))

lemma watermarkBatchMeasure_def {k kW : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) :
    watermarkBatchMeasure n p α Q₀ Q₁ qhat =
      (Measure.pi fun _ : Fin n ↦ watermarkSingleSample p α Q₀ Q₁ qhat).map
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin k) (fun _ ↦ Fin kW)) := by rfl

instance {k kW : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval) (Q₀ Q₁ : Simplex kW)
    (qhat : Simplex k) :
    IsProbabilityMeasure (watermarkBatchMeasure n p α Q₀ Q₁ qhat) := by
  rw [watermarkBatchMeasure_def]; infer_instance

/-- Stage-0 batch measure for unassisted setting: `X_0^{n_0} ~ p^{n_0}`. -/
noncomputable def unassistedStage0Measure {k : ℕ} (n0 : ℕ) (p : Simplex k) :
    Measure (Fin n0 → Fin k) :=
  Measure.pi fun _ : Fin n0 ↦ p.toMeasure

lemma unassistedStage0Measure_def {k : ℕ} (n0 : ℕ) (p : Simplex k) :
    unassistedStage0Measure n0 p = Measure.pi fun _ : Fin n0 ↦ p.toMeasure := by rfl

instance {k : ℕ} (n0 : ℕ) (p : Simplex k) :
    IsProbabilityMeasure (unassistedStage0Measure n0 p) := by
  rw [unassistedStage0Measure_def]; infer_instance

/-- Stage-0 batch measure for oracle setting: `X_0^{n_0} ~ p^{n_0}` and `Y_0^{n_0} = 1`. -/
noncomputable def oracleStage0Measure {k : ℕ} (n0 : ℕ) (p : Simplex k) :
    Measure ((Fin n0 → Fin k) × (Fin n0 → Bool)) :=
  (Measure.pi fun _ : Fin n0 ↦ p.toMeasure).prod (Measure.dirac (fun _ ↦ true))

lemma oracleStage0Measure_def {k : ℕ} (n0 : ℕ) (p : Simplex k) :
    oracleStage0Measure n0 p =
      (Measure.pi fun _ : Fin n0 ↦ p.toMeasure).prod (Measure.dirac (fun _ ↦ true)) := by rfl

instance {k : ℕ} (n0 : ℕ) (p : Simplex k) :
    IsProbabilityMeasure (oracleStage0Measure n0 p) := by
  rw [oracleStage0Measure_def]; infer_instance

/-- Stage-0 batch measure for watermarked setting: `X_0^{n_0} ~ p^{n_0}` and
`W_0^{n_0} = 0` (deterministic sentinel vector convention). -/
noncomputable def watermarkStage0Measure {k kW : ℕ} [NeZero kW] (n0 : ℕ) (p : Simplex k) :
    Measure ((Fin n0 → Fin k) × (Fin n0 → Fin kW)) :=
  (Measure.pi fun _ : Fin n0 ↦ p.toMeasure).prod (Measure.dirac (fun _ ↦ 0))

lemma watermarkStage0Measure_def {k kW : ℕ} [NeZero kW] (n0 : ℕ) (p : Simplex k) :
    watermarkStage0Measure (kW := kW) n0 p =
      (Measure.pi fun _ : Fin n0 ↦ p.toMeasure).prod (Measure.dirac (fun _ ↦ 0)) := by rfl

instance {k kW : ℕ} [NeZero kW] (n0 : ℕ) (p : Simplex k) :
    IsProbabilityMeasure (watermarkStage0Measure (kW := kW) n0 p) := by
  rw [watermarkStage0Measure_def]; infer_instance

private lemma measurable_measure_of_fintype {Θ β : Type*} [MeasurableSpace Θ]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μ : Θ → Measure β) (h : ∀ b : β, Measurable fun θ ↦ μ θ {b}) :
    Measurable μ := by
  have := Fintype.ofFinite β
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun θ ↦ μ θ s) = fun θ ↦
      ∑ b ∈ Finset.univ.filter (· ∈ s), μ θ {b} := by
    ext θ
    have hs : (↑(Finset.univ.filter (· ∈ s)) : Set β) = s := by ext b; simp
    have hsing := sum_measure_singleton (μ := μ θ) (s := Finset.univ.filter (· ∈ s))
    rw [hs] at hsing
    exact hsing.symm
  rw [hsum]
  exact Finset.measurable_sum _ fun b _ ↦ h b

private lemma measurable_simplex_apply {k : ℕ} (x : Fin k) :
    Measurable (fun p : Simplex k ↦ p.1 x) :=
  (measurable_pi_apply x).comp measurable_subtype_coe

private lemma measurable_pi_fintype_apply {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ r, IsFiniteMeasure (μ r)]
    (x : Fin n → α) :
    Measure.pi μ {x} = ∏ r : Fin n, μ r {x r} := by
  have hset : ({x} : Set (Fin n → α)) = Set.univ.pi fun r ↦ {x r} := by
    ext y; simp [funext_iff]
  rw [hset, Measure.pi_pi]

lemma unassistedBatchMeasure_singleton {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) (x : Fin n → Fin k) :
    unassistedBatchMeasure n p α qhat {x} =
      ∏ r : Fin n, ENNReal.ofReal ((1 - (α : ℝ)) * qhat.1 (x r) + (α : ℝ) * p.1 (x r)) := by
  simp only [unassistedBatchMeasure_def, measurable_pi_fintype_apply,
    unassistedSingleSample_singleton]

lemma watermarkBatchMeasure_singleton {k kW : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) (x : Fin n → Fin k) (w : Fin n → Fin kW) :
    watermarkBatchMeasure n p α Q₀ Q₁ qhat {(x, w)} =
      ∏ r : Fin n, watermarkSingleSample p α Q₀ Q₁ qhat {(x r, w r)} := by
  rw [watermarkBatchMeasure_def, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton (x, w))]
  have hpre : (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin k) (fun _ ↦ Fin kW)) ⁻¹'
      {(x, w)} = {fun r ↦ (x r, w r)} := by
    ext z; simp [Prod.ext_iff, funext_iff, forall_and]
  rw [hpre, measurable_pi_fintype_apply]

lemma oracleBatchMeasure_singleton {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval)
    (qhat : Simplex k) (x : Fin n → Fin k) (y : Fin n → Bool) :
    oracleBatchMeasure n p α qhat {(x, y)} =
      ∏ r : Fin n, oracleSingleSample p α qhat {(x r, y r)} := by
  rw [oracleBatchMeasure_def, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton (x, y))]
  have hpre : (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin k) (fun _ ↦ Bool)) ⁻¹'
      {(x, y)} = {fun r ↦ (x r, y r)} := by
    ext z; simp [Prod.ext_iff, funext_iff, forall_and]
  rw [hpre, measurable_pi_fintype_apply]

private lemma measurable_unassistedStage0 {k : ℕ} (n0 : ℕ) :
    Measurable (fun p : Simplex k ↦ unassistedStage0Measure n0 p) := by
  refine measurable_measure_of_fintype _ fun x ↦ ?_
  simp only [unassistedStage0Measure_def, measurable_pi_fintype_apply, Simplex.toMeasure_singleton]
  exact Finset.measurable_prod Finset.univ fun r _ ↦ (measurable_simplex_apply (x r)).ennreal_ofReal

private lemma measurable_oracleStage0 {k : ℕ} (n0 : ℕ) :
    Measurable (fun p : Simplex k ↦ oracleStage0Measure n0 p) := by
  refine measurable_measure_of_fintype _ fun ⟨x, y⟩ ↦ ?_
  simp only [oracleStage0Measure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    measurable_pi_fintype_apply, Simplex.toMeasure_singleton]
  refine Measurable.mul ?_ measurable_const
  exact Finset.measurable_prod Finset.univ fun r _ ↦ (measurable_simplex_apply (x r)).ennreal_ofReal

private lemma measurable_watermarkStage0 {k kW : ℕ} [NeZero kW] (n0 : ℕ) :
    Measurable (fun p : Simplex k ↦ watermarkStage0Measure (kW := kW) n0 p) := by
  refine measurable_measure_of_fintype _ fun ⟨x, w⟩ ↦ ?_
  simp only [watermarkStage0Measure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    measurable_pi_fintype_apply, Simplex.toMeasure_singleton]
  refine Measurable.mul ?_ measurable_const
  exact Finset.measurable_prod Finset.univ fun r _ ↦ (measurable_simplex_apply (x r)).ennreal_ofReal

private noncomputable def unassistedStepKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    Kernel ((Simplex k × ((j : Fin (t + 2)) → U j.1)) × UDataHist n k t)
      (Fin (n (t + 1)) → Fin k) :=
  Kernel.mk (fun puh ↦
    unassistedBatchMeasure (n (t + 1)) puh.1.1 (α (t + 1))
      (est t (fun j ↦ puh.1.2 j.castSucc) puh.2)) (by
    refine measurable_measure_of_fintype _ fun x ↦ ?_
    simp only [unassistedBatchMeasure_singleton]
    refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
    have hp : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
        UDataHist n k t ↦ puh.1.1.1 (x r)) :=
      (measurable_simplex_apply (x r)).comp (measurable_fst.comp measurable_fst)
    have hq : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
        UDataHist n k t ↦ (est t (fun j ↦ puh.1.2 j.castSucc) puh.2).1 (x r)) := by
      have hfst : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
          UDataHist n k t ↦ fun j : Fin (t + 1) ↦ puh.1.2 j.castSucc) :=
        Measurable.of_eval fun j ↦
          (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_fst)
      have hest' : Measurable (fun p : ((j : Fin (t + 1)) → U j.1) × UDataHist n k t ↦
          est t p.1 p.2) :=
        measurable_from_prod_countable_left (hest t)
      exact (measurable_simplex_apply (x r)).comp (hest'.comp (hfst.prodMk measurable_snd))
    exact ((measurable_const.mul hq).add (measurable_const.mul hp)).ennreal_ofReal)

private instance instIsMarkovUnassistedStep {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (unassistedStepKernel n α est hest t) :=
  ⟨fun _ ↦ by simp only [unassistedStepKernel, Kernel.coe_mk]; infer_instance⟩

private noncomputable def unassistedDataKernelAux {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) :
    ∀ t, { κ : Kernel (Simplex k × ((j : Fin (t + 1)) → U j.1)) (UDataHist n k t) //
      IsMarkovKernel κ }
  | 0 =>
      let k0 : Kernel (Simplex k × ((j : Fin 1) → U j.1)) (Fin (n 0) → Fin k) :=
        Kernel.mk (fun pu ↦ unassistedStage0Measure (n 0) pu.1)
          ((measurable_unassistedStage0 (n 0)).comp measurable_fst)
      have _ : IsMarkovKernel k0 := ⟨fun _ ↦ by simp only [k0, Kernel.coe_mk]; infer_instance⟩
      ⟨k0.map (uHistZeroEquiv n k), Kernel.IsMarkovKernel.map k0 (uHistZeroEquiv n k).measurable⟩
  | t + 1 =>
      let prevPair := unassistedDataKernelAux n α est hest t
      let prev : Kernel (Simplex k × ((j : Fin (t + 2)) → U j.1)) (UDataHist n k t) :=
        prevPair.1.comap (fun pu ↦ (pu.1, fun j : Fin (t + 1) ↦ pu.2 j.castSucc))
          (measurable_fst.prodMk (Measurable.of_eval fun j : Fin (t + 1) ↦
            (measurable_pi_apply j.castSucc).comp measurable_snd))
      have _ := prevPair.2
      have _ : IsMarkovKernel (prev ⊗ₖ unassistedStepKernel n α est hest t) :=
        Kernel.IsMarkovKernel.compProd _ _
      ⟨(prev ⊗ₖ unassistedStepKernel n α est hest t).map (uHistSuccEquiv n k t),
        Kernel.IsMarkovKernel.map _ (uHistSuccEquiv n k t).measurable⟩

/-- Recursive unassisted data kernel from `(p, u_0^t)` to `UDataHist n k t`. -/
noncomputable def unassistedDataKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h))
    (t : ℕ) : Kernel (Simplex k × ((j : Fin (t + 1)) → U j.1)) (UDataHist n k t) :=
  (unassistedDataKernelAux n α est hest t).1

instance instIsMarkovKernelUnassistedData {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (unassistedDataKernel n α est hest t) :=
  (unassistedDataKernelAux n α est hest t).2

private noncomputable def watermarkStepKernel {k kW : ℕ} (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    Kernel ((Simplex k × ((j : Fin (t + 2)) → U j.1)) × WDataHist n k kW t)
      ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Fin kW)) :=
  Kernel.mk (fun puh ↦
    watermarkBatchMeasure (n (t + 1)) puh.1.1 (α (t + 1)) Q₀ Q₁
      (est t (fun j ↦ puh.1.2 j.castSucc) puh.2)) (by
    refine measurable_measure_of_fintype _ fun ⟨x, w⟩ ↦ ?_
    simp only [watermarkBatchMeasure_singleton, watermarkSingleSample_singleton]
    refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
    have hp : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
        WDataHist n k kW t ↦ puh.1.1.1 (x r)) :=
      (measurable_simplex_apply (x r)).comp (measurable_fst.comp measurable_fst)
    have hq : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
        WDataHist n k kW t ↦ (est t (fun j ↦ puh.1.2 j.castSucc) puh.2).1 (x r)) := by
      have hfst : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
          WDataHist n k kW t ↦ fun j : Fin (t + 1) ↦ puh.1.2 j.castSucc) :=
        Measurable.of_eval fun j ↦
          (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_fst)
      have hest' : Measurable (fun p : ((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t ↦
          est t p.1 p.2) :=
        measurable_from_prod_countable_left (hest t)
      exact (measurable_simplex_apply (x r)).comp (hest'.comp (hfst.prodMk measurable_snd))
    exact (((measurable_const.mul hp).mul measurable_const).add
      ((measurable_const.mul hq).mul measurable_const)).ennreal_ofReal)

private instance instIsMarkovWatermarkStep {k kW : ℕ} (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (watermarkStepKernel n α Q₀ Q₁ est hest t) :=
  ⟨fun _ ↦ by simp only [watermarkStepKernel, Kernel.coe_mk]; infer_instance⟩

private noncomputable def watermarkDataKernelAux {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) :
    ∀ t, { κ : Kernel (Simplex k × ((j : Fin (t + 1)) → U j.1)) (WDataHist n k kW t) //
      IsMarkovKernel κ }
  | 0 =>
      let k0 : Kernel (Simplex k × ((j : Fin 1) → U j.1))
          ((Fin (n 0) → Fin k) × (Fin (n 0) → Fin kW)) :=
        Kernel.mk (fun pu ↦ watermarkStage0Measure (kW := kW) (n 0) pu.1)
          ((measurable_watermarkStage0 (n 0)).comp measurable_fst)
      have _ : IsMarkovKernel k0 := ⟨fun _ ↦ by simp only [k0, Kernel.coe_mk]; infer_instance⟩
      ⟨k0.map (wHistZeroEquiv n k kW),
        Kernel.IsMarkovKernel.map k0 (wHistZeroEquiv n k kW).measurable⟩
  | t + 1 =>
      let prevPair := watermarkDataKernelAux n α Q₀ Q₁ est hest t
      let prev : Kernel (Simplex k × ((j : Fin (t + 2)) → U j.1)) (WDataHist n k kW t) :=
        prevPair.1.comap (fun pu ↦ (pu.1, fun j : Fin (t + 1) ↦ pu.2 j.castSucc))
          (measurable_fst.prodMk (Measurable.of_eval fun j : Fin (t + 1) ↦
            (measurable_pi_apply j.castSucc).comp measurable_snd))
      have _ := prevPair.2
      have _ : IsMarkovKernel (prev ⊗ₖ watermarkStepKernel n α Q₀ Q₁ est hest t) :=
        Kernel.IsMarkovKernel.compProd _ _
      ⟨(prev ⊗ₖ watermarkStepKernel n α Q₀ Q₁ est hest t).map (wHistSuccEquiv n k kW t),
        Kernel.IsMarkovKernel.map _ (wHistSuccEquiv n k kW t).measurable⟩

/-- Recursive watermarked data kernel from `(p, u_0^t)` to `WDataHist n k kW t`. -/
noncomputable def watermarkDataKernel {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h))
    (t : ℕ) : Kernel (Simplex k × ((j : Fin (t + 1)) → U j.1)) (WDataHist n k kW t) :=
  (watermarkDataKernelAux n α Q₀ Q₁ est hest t).1

instance instIsMarkovKernelWatermarkData {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (watermarkDataKernel n α Q₀ Q₁ est hest t) :=
  (watermarkDataKernelAux n α Q₀ Q₁ est hest t).2

private noncomputable def oracleStepKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    Kernel ((Simplex k × ((j : Fin (t + 2)) → U j.1)) × ODataHist n k t)
      ((Fin (n (t + 1)) → Fin k) × (Fin (n (t + 1)) → Bool)) :=
  Kernel.mk (fun puh ↦
    oracleBatchMeasure (n (t + 1)) puh.1.1 (α (t + 1))
      (est t (fun j ↦ puh.1.2 j.castSucc) puh.2)) (by
    refine measurable_measure_of_fintype _ fun ⟨x, y⟩ ↦ ?_
    simp only [oracleBatchMeasure_singleton, oracleSingleSample_singleton]
    refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
    cases y r
    · have hq : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
          ODataHist n k t ↦ (est t (fun j ↦ puh.1.2 j.castSucc) puh.2).1 (x r)) := by
        have hfst : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
            ODataHist n k t ↦ fun j : Fin (t + 1) ↦ puh.1.2 j.castSucc) :=
          Measurable.of_eval fun j ↦
            (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_fst)
        have hest' : Measurable (fun p : ((j : Fin (t + 1)) → U j.1) × ODataHist n k t ↦
            est t p.1 p.2) :=
          measurable_from_prod_countable_left (hest t)
        exact (measurable_simplex_apply (x r)).comp (hest'.comp (hfst.prodMk measurable_snd))
      simpa using (measurable_const.mul hq).ennreal_ofReal
    · have hp : Measurable (fun puh : (Simplex k × ((j : Fin (t + 2)) → U j.1)) ×
          ODataHist n k t ↦ puh.1.1.1 (x r)) :=
        (measurable_simplex_apply (x r)).comp (measurable_fst.comp measurable_fst)
      simpa using (measurable_const.mul hp).ennreal_ofReal)

private instance instIsMarkovOracleStep {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (oracleStepKernel n α est hest t) :=
  ⟨fun _ ↦ by simp only [oracleStepKernel, Kernel.coe_mk]; infer_instance⟩

private noncomputable def oracleDataKernelAux {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) :
    ∀ t, { κ : Kernel (Simplex k × ((j : Fin (t + 1)) → U j.1)) (ODataHist n k t) //
      IsMarkovKernel κ }
  | 0 =>
      let k0 : Kernel (Simplex k × ((j : Fin 1) → U j.1))
          ((Fin (n 0) → Fin k) × (Fin (n 0) → Bool)) :=
        Kernel.mk (fun pu ↦ oracleStage0Measure (n 0) pu.1)
          ((measurable_oracleStage0 (n 0)).comp measurable_fst)
      have _ : IsMarkovKernel k0 := ⟨fun _ ↦ by simp only [k0, Kernel.coe_mk]; infer_instance⟩
      ⟨k0.map (oHistZeroEquiv n k), Kernel.IsMarkovKernel.map k0 (oHistZeroEquiv n k).measurable⟩
  | t + 1 =>
      let prevPair := oracleDataKernelAux n α est hest t
      let prev : Kernel (Simplex k × ((j : Fin (t + 2)) → U j.1)) (ODataHist n k t) :=
        prevPair.1.comap (fun pu ↦ (pu.1, fun j : Fin (t + 1) ↦ pu.2 j.castSucc))
          (measurable_fst.prodMk (Measurable.of_eval fun j : Fin (t + 1) ↦
            (measurable_pi_apply j.castSucc).comp measurable_snd))
      have _ := prevPair.2
      have _ : IsMarkovKernel (prev ⊗ₖ oracleStepKernel n α est hest t) :=
        Kernel.IsMarkovKernel.compProd _ _
      ⟨(prev ⊗ₖ oracleStepKernel n α est hest t).map (oHistSuccEquiv n k t),
        Kernel.IsMarkovKernel.map _ (oHistSuccEquiv n k t).measurable⟩

/-- Recursive oracle-assisted data kernel from `(p, u_0^t)` to `ODataHist n k t`. -/
noncomputable def oracleDataKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h))
    (t : ℕ) : Kernel (Simplex k × ((j : Fin (t + 1)) → U j.1)) (ODataHist n k t) :=
  (oracleDataKernelAux n α est hest t).1

instance instIsMarkovKernelOracleData {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (oracleDataKernel n α est hest t) :=
  (oracleDataKernelAux n α est hest t).2

/-- Joint unassisted experiment kernel $\bar{P}_{t, p}$ on `(U_0^t, X_0^{n_0}, ..., X_t^{n_t})`. -/
noncomputable def unassistedKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    Kernel (Simplex k) (((j : Fin (t + 1)) → U j.1) × UDataHist n k t) :=
  Kernel.const (Simplex k) (μU.map (auxPrefix t)) ⊗ₖ unassistedDataKernel n α est hest t

lemma unassistedKernel_def {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    unassistedKernel n α μU est hest t =
      Kernel.const (Simplex k) (μU.map (auxPrefix t)) ⊗ₖ
        unassistedDataKernel n α est hest t := by rfl

/-- Joint watermarked experiment kernel $\bar{P}_{t, p}^{(\mathrm{w})}$ on
`(U_0^t, (X_0^{n_0}, W_0^{n_0}), ..., (X_t^{n_t}, W_t^{n_t}))`. -/
noncomputable def watermarkKernel {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    Kernel (Simplex k) (((j : Fin (t + 1)) → U j.1) × WDataHist n k kW t) :=
  Kernel.const (Simplex k) (μU.map (auxPrefix t)) ⊗ₖ watermarkDataKernel n α Q₀ Q₁ est hest t

lemma watermarkKernel_def {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    watermarkKernel n α Q₀ Q₁ μU est hest t =
      Kernel.const (Simplex k) (μU.map (auxPrefix t)) ⊗ₖ
        watermarkDataKernel n α Q₀ Q₁ est hest t := by rfl

/-- Joint oracle-assisted experiment kernel $\bar{P}_{t, p}^{(\mathrm{o})}$ on
`(U_0^t, (X_0^{n_0}, Y_0^{n_0}), ..., (X_t^{n_t}, Y_t^{n_t}))`. -/
noncomputable def oracleKernel {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    Kernel (Simplex k) (((j : Fin (t + 1)) → U j.1) × ODataHist n k t) :=
  Kernel.const (Simplex k) (μU.map (auxPrefix t)) ⊗ₖ oracleDataKernel n α est hest t

lemma oracleKernel_def {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    oracleKernel n α μU est hest t =
      Kernel.const (Simplex k) (μU.map (auxPrefix t)) ⊗ₖ
        oracleDataKernel n α est hest t := by rfl

instance {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (unassistedKernel n α μU est hest t) := by
  rw [unassistedKernel_def]; infer_instance

instance {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (watermarkKernel n α Q₀ Q₁ μU est hest t) := by
  rw [watermarkKernel_def]; infer_instance

instance {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    IsMarkovKernel (oracleKernel n α μU est hest t) := by
  rw [oracleKernel_def]; infer_instance

lemma watermarkDataKernel_zero {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h))
    (pu : Simplex k × ((j : Fin 1) → U j.1)) :
    watermarkDataKernel n α Q₀ Q₁ est hest 0 pu =
      (watermarkStage0Measure (kW := kW) (n 0) pu.1).map (wHistZeroEquiv n k kW) := by
  dsimp only [watermarkDataKernel, watermarkDataKernelAux]
  rw [Kernel.map_apply _ (wHistZeroEquiv n k kW).measurable, Kernel.coe_mk]

lemma watermarkDataKernel_succ {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ)
    (pu : Simplex k × ((j : Fin (t + 2)) → U j.1)) :
    watermarkDataKernel n α Q₀ Q₁ est hest (t + 1) pu =
      (watermarkDataKernel n α Q₀ Q₁ est hest t (pu.1, fun j : Fin (t + 1) ↦ pu.2 j.castSucc) ⊗ₘ
        Kernel.mk (fun h : WDataHist n k kW t ↦
          watermarkBatchMeasure (n (t + 1)) pu.1 (α (t + 1)) Q₀ Q₁
            (est t (fun j ↦ pu.2 j.castSucc) h)) (measurable_of_countable _)).map
        (wHistSuccEquiv n k kW t) := by
  have hκ : IsMarkovKernel (Kernel.mk (fun h : WDataHist n k kW t ↦
      watermarkBatchMeasure (n (t + 1)) pu.1 (α (t + 1)) Q₀ Q₁
        (est t (fun j ↦ pu.2 j.castSucc) h)) (measurable_of_countable _)) :=
    ⟨fun _ ↦ by simp only [Kernel.coe_mk]; infer_instance⟩
  have _ := (watermarkDataKernelAux n α Q₀ Q₁ est hest t).2
  dsimp only [watermarkDataKernel, watermarkDataKernelAux]
  rw [Kernel.map_apply _ (wHistSuccEquiv n k kW t).measurable]
  congr 1
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  simp only [Kernel.comap_apply, watermarkStepKernel, Kernel.coe_mk]

lemma unassistedDataKernel_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h))
    (pu : Simplex k × ((j : Fin 1) → U j.1)) :
    unassistedDataKernel n α est hest 0 pu =
      (unassistedStage0Measure (n 0) pu.1).map (uHistZeroEquiv n k) := by
  dsimp only [unassistedDataKernel, unassistedDataKernelAux]
  rw [Kernel.map_apply _ (uHistZeroEquiv n k).measurable, Kernel.coe_mk]

lemma unassistedDataKernel_succ {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ)
    (pu : Simplex k × ((j : Fin (t + 2)) → U j.1)) :
    unassistedDataKernel n α est hest (t + 1) pu =
      (unassistedDataKernel n α est hest t (pu.1, fun j : Fin (t + 1) ↦ pu.2 j.castSucc) ⊗ₘ
        Kernel.mk (fun h : UDataHist n k t ↦
          unassistedBatchMeasure (n (t + 1)) pu.1 (α (t + 1))
            (est t (fun j ↦ pu.2 j.castSucc) h)) (measurable_of_countable _)).map
        (uHistSuccEquiv n k t) := by
  have hκ : IsMarkovKernel (Kernel.mk (fun h : UDataHist n k t ↦
      unassistedBatchMeasure (n (t + 1)) pu.1 (α (t + 1))
        (est t (fun j ↦ pu.2 j.castSucc) h)) (measurable_of_countable _)) :=
    ⟨fun _ ↦ by simp only [Kernel.coe_mk]; infer_instance⟩
  have _ := (unassistedDataKernelAux n α est hest t).2
  dsimp only [unassistedDataKernel, unassistedDataKernelAux]
  rw [Kernel.map_apply _ (uHistSuccEquiv n k t).measurable]
  congr 1
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  simp only [Kernel.comap_apply, unassistedStepKernel, Kernel.coe_mk]

end RecursiveSetup

/-! ### Minimax expected loss (Definition 1) and memory terms (Definition 2) -/

section MinimaxAndMemory

/-- Unassisted minimax expected $\ell_2^2$ loss $r_{t, k}$. -/
noncomputable def unassistedMinimaxRisk {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) : ℝ≥0∞ :=
  minimaxRisk (l2Loss (k := k)) (unassistedKernel n α μU est hest t)

lemma unassistedMinimaxRisk_def {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    unassistedMinimaxRisk n α μU est hest t =
      minimaxRisk (l2Loss (k := k)) (unassistedKernel n α μU est hest t) := by rfl

/-- Watermark-assisted minimax expected $\ell_2^2$ loss $r_{t, k}^{(\mathrm{w})}$. -/
noncomputable def watermarkMinimaxRisk {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) : ℝ≥0∞ :=
  minimaxRisk (l2Loss (k := k)) (watermarkKernel n α Q₀ Q₁ μU est hest t)

lemma watermarkMinimaxRisk_def {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    watermarkMinimaxRisk n α Q₀ Q₁ μU est hest t =
      minimaxRisk (l2Loss (k := k)) (watermarkKernel n α Q₀ Q₁ μU est hest t) := by rfl

/-- Oracle-assisted minimax expected $\ell_2^2$ loss $r_{t, k}^{(\mathrm{o})}$. -/
noncomputable def oracleMinimaxRisk {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) : ℝ≥0∞ :=
  minimaxRisk (l2Loss (k := k)) (oracleKernel n α μU est hest t)

lemma oracleMinimaxRisk_def {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → ODataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) :
    oracleMinimaxRisk n α μU est hest t =
      minimaxRisk (l2Loss (k := k)) (oracleKernel n α μU est hest t) := by rfl

/-- Unassisted memory term
$g_t(\rho) = \sup_{p, x} \bar{\mathbf{P}}_{t, p}\{|\hat{P}_{t-1}[x] - p[x]| \ge \rho\}$
for $t \ge 1$ (`0` at $t = 0$). -/
noncomputable def memTermG {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, ρ =>
      ⨆ (p : Simplex k) (x : Fin k),
        (unassistedKernel n α μU est hest i p).real
          {uh | ρ ≤ |(est i uh.1 uh.2).1 x - p.1 x|}

@[simp, grind =]
lemma memTermG_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (ρ : ℝ) :
    memTermG n α μU est hest 0 ρ = 0 := by rfl

lemma memTermG_succ {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (i : ℕ) (ρ : ℝ) :
    memTermG n α μU est hest (i + 1) ρ =
      ⨆ (p : Simplex k) (x : Fin k),
        (unassistedKernel n α μU est hest i p).real
          {uh | ρ ≤ |(est i uh.1 uh.2).1 x - p.1 x|} := by rfl

/-- Cumulative unassisted memory term $h_t(\rho) = \sum_{i=1}^t n_i \alpha_i g_i(\rho)$. -/
noncomputable def memTermH {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) (ρ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, (n i : ℝ) * (α i : ℝ) * memTermG n α μU est hest i ρ

lemma memTermH_def {k : ℕ} (n : ℕ → ℕ) (α : ℕ → unitInterval)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) (ρ : ℝ) :
    memTermH n α μU est hest t ρ =
      ∑ i ∈ Finset.Icc 1 t, (n i : ℝ) * (α i : ℝ) * memTermG n α μU est hest i ρ := by rfl

/-- Watermarked memory term
$g_t^{(\mathrm{w})}(\rho) =
\sup_{p, x} \bar{\mathbf{P}}_{t, p}^{(\mathrm{w})}\{|\hat{P}_{t-1}^{(\mathrm{w})}[x] - p[x]|
\ge \rho\}$ for $t \ge 1$ (`0` at $t = 0$). -/
noncomputable def watermarkMemTermG {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, ρ =>
      ⨆ (p : Simplex k) (x : Fin k),
        (watermarkKernel n α Q₀ Q₁ μU est hest i p).real
          {uh | ρ ≤ |(est i uh.1 uh.2).1 x - p.1 x|}

@[simp, grind =]
lemma watermarkMemTermG_zero {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (ρ : ℝ) :
    watermarkMemTermG n α Q₀ Q₁ μU est hest 0 ρ = 0 := by rfl

lemma watermarkMemTermG_succ {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (i : ℕ) (ρ : ℝ) :
    watermarkMemTermG n α Q₀ Q₁ μU est hest (i + 1) ρ =
      ⨆ (p : Simplex k) (x : Fin k),
        (watermarkKernel n α Q₀ Q₁ μU est hest i p).real
          {uh | ρ ≤ |(est i uh.1 uh.2).1 x - p.1 x|} := by rfl

/-- Cumulative watermarked memory term
$h_t^{(\mathrm{w})}(\rho) = \sum_{i=1}^t n_i \alpha_i g_i^{(\mathrm{w})}(\rho)$. -/
noncomputable def watermarkMemTermH {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) (ρ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, (n i : ℝ) * (α i : ℝ) * watermarkMemTermG n α Q₀ Q₁ μU est hest i ρ

lemma watermarkMemTermH_def {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) (ρ : ℝ) :
    watermarkMemTermH n α Q₀ Q₁ μU est hest t ρ =
      ∑ i ∈ Finset.Icc 1 t,
        (n i : ℝ) * (α i : ℝ) * watermarkMemTermG n α Q₀ Q₁ μU est hest i ρ := by rfl

lemma watermarkMemTermG_nonneg {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (i : ℕ) (ρ : ℝ) :
    0 ≤ watermarkMemTermG n α Q₀ Q₁ μU est hest i ρ := by
  cases i with
  | zero => simp [watermarkMemTermG_zero]
  | succ i' =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp [watermarkMemTermG_succ]
      · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
        let p₀ : Simplex k := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1, isProbDist_pi_single _⟩
        have hb : ∀ p : Simplex k, BddAbove (Set.range fun x : Fin k ↦
            (watermarkKernel n α Q₀ Q₁ μU est hest i' p).real
              {uh | ρ ≤ |(est i' uh.1 uh.2).1 x - p.1 x|}) := fun p ↦
          ⟨1, Set.forall_mem_range.mpr fun x ↦ measureReal_le_one⟩
        have hbp : BddAbove (Set.range fun p : Simplex k ↦ ⨆ x : Fin k,
            (watermarkKernel n α Q₀ Q₁ μU est hest i' p).real
              {uh | ρ ≤ |(est i' uh.1 uh.2).1 x - p.1 x|}) :=
          ⟨1, Set.forall_mem_range.mpr fun p ↦ ciSup_le fun x ↦ measureReal_le_one⟩
        rw [watermarkMemTermG_succ]
        refine le_trans ?_ (le_ciSup hbp p₀)
        exact le_trans measureReal_nonneg (le_ciSup (hb p₀) ⟨0, Nat.pos_of_ne_zero hk⟩)

lemma watermarkMemTermH_nonneg {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) (ρ : ℝ) :
    0 ≤ watermarkMemTermH n α Q₀ Q₁ μU est hest t ρ :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
      (watermarkMemTermG_nonneg n α Q₀ Q₁ μU est hest i ρ)

lemma measureReal_le_watermarkMemTermG {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i))
    [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (i : ℕ) (p : Simplex k) (x : Fin k) (ρ : ℝ) :
    (watermarkKernel n α Q₀ Q₁ μU est hest i p).real
        {uh | ρ ≤ |(est i uh.1 uh.2).1 x - p.1 x|} ≤
      watermarkMemTermG n α Q₀ Q₁ μU est hest (i + 1) ρ := by
  have : Nonempty (Fin k) := p.2.nonempty
  have hb : BddAbove (Set.range fun y : Fin k ↦
      (watermarkKernel n α Q₀ Q₁ μU est hest i p).real
        {uh | ρ ≤ |(est i uh.1 uh.2).1 y - p.1 y|}) :=
    ⟨1, Set.forall_mem_range.mpr fun _ ↦ measureReal_le_one⟩
  have hbp : BddAbove (Set.range fun q : Simplex k ↦ ⨆ y : Fin k,
      (watermarkKernel n α Q₀ Q₁ μU est hest i q).real
        {uh | ρ ≤ |(est i uh.1 uh.2).1 y - q.1 y|}) :=
    ⟨1, Set.forall_mem_range.mpr fun q ↦ ciSup_le fun _ ↦ measureReal_le_one⟩
  rw [watermarkMemTermG_succ]
  exact le_trans (le_ciSup hb x) (le_ciSup hbp p)

/-- Non-vacuity witness for the recursive watermarked setup on `k = 2`, `kW = 2`. -/
lemma exists_nontrivial_watermarkKernel_witness :
    let Q₀ : Simplex 2 :=
      ⟨binaryPrior (3 / 4 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let Q₁ : Simplex 2 :=
      ⟨binaryPrior (1 / 4 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let p : Simplex 2 :=
      ⟨binaryPrior (1 / 2 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let α : ℕ → unitInterval := fun t ↦ if t = 0 then 1 else ⟨1 / 2, by norm_num, by norm_num⟩
    let n : ℕ → ℕ := fun _ ↦ 2
    let μU : Measure (∀ _ : ℕ, Bool) :=
      Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let est : ∀ i, ((j : Fin (i + 1)) → Bool) → WDataHist n 2 2 i → Simplex 2 :=
      fun _ _ _ ↦ p
    IsProbabilityMeasure (watermarkKernel n α Q₀ Q₁ μU est (fun _ _ ↦ measurable_const) 1 p) ∧
      (chiSqSimplex Q₁ (watermarkMarginal (α 1) Q₀ Q₁)).toReal = 1 / 4 := by
  intro Q₀ Q₁ p α n μU est
  have : IsProbabilityMeasure μU := by dsimp [μU]; infer_instance
  refine ⟨inferInstance, ?_⟩
  have hac : Q₁.toMeasure ≪ (watermarkMarginal (α 1) Q₀ Q₁).toMeasure := by
    rw [simplex_toMeasure_ac_iff]
    intro w hw
    fin_cases w <;> simp [Q₀, Q₁, α, watermarkMarginal_apply] at hw <;> norm_num at hw
  have h1 := one_add_toReal_chiSqSimplex_eq hac
  rw [Fin.sum_univ_two] at h1
  have hsum : ∑ w : Fin 2, Q₁.1 w ^ 2 / (watermarkMarginal (α 1) Q₀ Q₁).1 w = 5 / 4 := by
    rw [Fin.sum_univ_two]
    dsimp [Q₀, Q₁, α]
    simp only [watermarkMarginal_apply, Fin.isValue, binaryPrior_zero, binaryPrior_one]
    norm_num
  rw [Fin.sum_univ_two] at hsum
  linarith

end MinimaxAndMemory

end Papers.arxiv_2608_31091
