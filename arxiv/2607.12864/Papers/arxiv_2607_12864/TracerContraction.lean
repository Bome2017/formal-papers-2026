module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.WellPosedness

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Spatial Muller's Ratchet: Tracer Reaction Bounds and Duhamel Contraction

Linearity and $\ell_1$ perturbation estimates for the tracer reaction operator $F^*(z, z^*)$,
the $\mathscr{C}_b((T_1, T_2]; L_\infty(\mathbb{R}; \ell_1))$ slice space `IsBoundedSliceContOn`,
and the mapping and short-time contraction properties of the linear pre-Picard Duhamel operator
`tracerDuhamelOp` (`arXiv:2607.12864`).

## Main declarations

* `tracerReactionTerm_self`, `tracerReactionTerm_zero_right`, `tracerReactionTerm_add`,
  `tracerReactionTerm_sub`, `norm_tracerReactionTerm_le`, `norm_tracerReactionTerm_sub_le`,
  `norm_tracerReactionTerm_pair_sub_le`, `stronglyMeasurable_tracerReactionTerm_comp`:
  linearity, $\ell_1$ bounds, and measurability of $F^*$.
* `polyPairMaxIcc`, `polyPairMaxIcc_pos`, `eval_add_le_polyPairMaxIcc`: uniform bound
  $\max_{r \in [0, 1]} (q_+(r) + q_-(r))$.
* `tracerDuhamelOp`, `IsBoundedSliceContOn`, `tracerDuhamelOp_memLp_and_contraction`: linear
  Duhamel operator, bounded continuous slice predicate, and short-time contraction estimate.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  `\label{Paper02_aux_est_label_react_i}`, `\label{Paper02_aux_est_label_react}`,
  `\label{Paper02_holder_cooordinate_labelled_ii}`, `\label{Paper02_norm_C_[T_1,T_2]}`,
  `\label{Paper02_definition_linear_map_pre_picard}`,
  `\label{Paper02_definition_linear_semigroup_non_autonomous}`,
  `\label{Paper02_contraction_principle}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Elementary Algebraic and $\ell_1$ Bounds on `tracerReactionTerm` -/

/-- When the labelled profile coincides with the total profile, `tracerReactionTerm` reduces to
`reactionTerm`. -/
theorem tracerReactionTerm_self {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos qNeg : Polynomial ℝ)
    (μ : ℝ) (z : ℓ¹(ℕ, ℝ)) :
    tracerReactionTerm s qPos qNeg μ z z = reactionTerm s qPos qNeg μ z := by
  ext k; simp [tracerReactionTerm_apply hs, reactionTerm_apply hs, tracerReactionTermCoord_def,
    reactionTermCoord_def]

/-- Linearity of `tracerReactionTerm` at zero in the labelled argument. -/
theorem tracerReactionTerm_zero_right {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    (qPos qNeg : Polynomial ℝ) (μ : ℝ) (z : ℓ¹(ℕ, ℝ)) :
    tracerReactionTerm s qPos qNeg μ z 0 = 0 := by
  ext k; simp [tracerReactionTerm_apply hs, tracerReactionTermCoord_def]

/-- Additivity of `tracerReactionTerm` in the labelled argument. -/
theorem tracerReactionTerm_add {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos qNeg : Polynomial ℝ)
    (μ : ℝ) (z z₁ z₂ : ℓ¹(ℕ, ℝ)) :
    tracerReactionTerm s qPos qNeg μ z (z₁ + z₂) =
      tracerReactionTerm s qPos qNeg μ z z₁ + tracerReactionTerm s qPos qNeg μ z z₂ := by
  ext k; simp only [lp.coeFn_add, Pi.add_apply, tracerReactionTerm_apply hs,
    tracerReactionTermCoord_def]; split_ifs <;> ring

/-- Subtraction identity for `tracerReactionTerm` in the labelled argument. -/
theorem tracerReactionTerm_sub {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos qNeg : Polynomial ℝ)
    (μ : ℝ) (z zStar z' : ℓ¹(ℕ, ℝ)) :
    tracerReactionTerm s qPos qNeg μ z zStar - tracerReactionTerm s qPos qNeg μ z z' =
      tracerReactionTerm s qPos qNeg μ z (zStar - z') := by
  ext k; simp only [lp.coeFn_sub, Pi.sub_apply, tracerReactionTerm_apply hs,
    tracerReactionTermCoord_def]; split_ifs <;> ring

private lemma tsum_abs_mutation_linear_le {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (a b : ℝ) (w : ℓ¹(ℕ, ℝ)) :
    let term : ℕ → ℝ := fun k ↦
      a * (s k * (1 - μ) * w k + (if 1 ≤ k then s (k - 1) * μ * w (k - 1) else 0)) - b * w k
    Summable (fun k : ℕ ↦ |term k|) ∧ (∑' k : ℕ, |term k|) ≤ ‖w‖ * (|a| + |b|) := by
  intro term; have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2; have hw := summable_abs_lp_one w
  have hsh : Summable (fun k : ℕ ↦ if 1 ≤ k then |w (k - 1)| else 0) :=
    (summable_nat_add_iff 1).mp (by simpa using hw)
  have htsh : (∑' k : ℕ, if 1 ≤ k then |w (k - 1)| else 0) = ‖w‖ := by
    have hsp := hsh.sum_add_tsum_nat_add 1
    have h0 : (∑ k ∈ Finset.range 1, if 1 ≤ k then |w (k - 1)| else (0 : ℝ)) = 0 := by simp
    have h1 : (∑' k : ℕ, if 1 ≤ k + 1 then |w (k + 1 - 1)| else 0) = ‖w‖ := by
      rw [norm_lp_one_eq_tsum_abs]; exact tsum_congr fun _ ↦ by simp
    linarith
  let maj : ℕ → ℝ := fun k ↦
    |a| * ((1 - μ) * |w k| + μ * (if 1 ≤ k then |w (k - 1)| else 0)) + |b| * |w k|
  have hmaj : Summable maj :=
    (((hw.mul_left (1 - μ)).add (hsh.mul_left μ)).mul_left |a|).add (hw.mul_left |b|)
  have hle (k : ℕ) : |term k| ≤ maj k := by
    dsimp [term, maj]; refine (abs_sub _ _).trans (add_le_add ?_ (abs_mul b (w k)).le)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      (abs_nonneg a)
    · rw [abs_mul, abs_mul, abs_of_nonneg (hs.nonneg k), abs_of_nonneg h1m]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one k) h1m)
        (abs_nonneg _)).trans_eq (by ring)
    · split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (hs.nonneg _), abs_of_nonneg hμ.1]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one _) hμ.1)
          (abs_nonneg _)).trans_eq (by ring)
      · simp
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hmaj
  refine ⟨hsum, (hsum.tsum_le_tsum hle hmaj).trans_eq ?_⟩; dsimp [maj]
  rw [Summable.tsum_add (((hw.mul_left (1 - μ)).add (hsh.mul_left μ)).mul_left |a|)
      (hw.mul_left |b|), tsum_mul_left, Summable.tsum_add (hw.mul_left (1 - μ)) (hsh.mul_left μ),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, ← norm_lp_one_eq_tsum_abs, htsh]; ring

/-- Elementary $\ell_1$ bound $\|F^*(z, z^*)\|_{\ell_1} \le
\|z^*\|_{\ell_1}(q_+(\|z\|_{\ell_1}) + q_-(\|z\|_{\ell_1}))$ on `tracerReactionTerm`. -/
theorem norm_tracerReactionTerm_le {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (z zStar : ℓ¹(ℕ, ℝ)) :
    ‖tracerReactionTerm s qPos qNeg μ z zStar‖ ≤ ‖zStar‖ * (qPos.eval ‖z‖ + qNeg.eval ‖z‖) := by
  rw [norm_lp_one_eq_tsum_abs]
  have hb := (tsum_abs_mutation_linear_le hs hμ (qPos.eval ‖z‖) (qNeg.eval ‖z‖) zStar).2
  rw [abs_of_nonneg (hq.eval_nonneg_pos ‖z‖ (norm_nonneg z)),
    abs_of_nonneg (hq.eval_nonneg_neg ‖z‖ (norm_nonneg z))] at hb
  exact (tsum_congr fun k ↦ by
    rw [tracerReactionTerm_apply hs, tracerReactionTermCoord_def]).trans_le hb

/-- Difference bound $\|F^*(z, z^*) - F^*(z, z')\|_{\ell_1} \le
\|z^* - z'\|_{\ell_1}(q_+(\|z\|_{\ell_1}) + q_-(\|z\|_{\ell_1}))$ in the labelled argument. -/
theorem norm_tracerReactionTerm_sub_le {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (z zStar z' : ℓ¹(ℕ, ℝ)) :
    ‖tracerReactionTerm s qPos qNeg μ z zStar - tracerReactionTerm s qPos qNeg μ z z'‖ ≤
      ‖zStar - z'‖ * (qPos.eval ‖z‖ + qNeg.eval ‖z‖) := by
  rw [tracerReactionTerm_sub hs]; exact norm_tracerReactionTerm_le hs hq hμ z (zStar - z')

/-- Joint perturbation bound for `tracerReactionTerm` across both total and labelled profiles. -/
theorem norm_tracerReactionTerm_pair_sub_le {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (z₁ z₂ w₁ w₂ : ℓ¹(ℕ, ℝ)) :
    ‖tracerReactionTerm s qPos qNeg μ z₁ w₁ - tracerReactionTerm s qPos qNeg μ z₂ w₂‖ ≤
      (qPos.eval ‖z₁‖ + qNeg.eval ‖z₁‖) * ‖w₁ - w₂‖ +
        ‖w₂‖ * (|qPos.eval ‖z₁‖ - qPos.eval ‖z₂‖| + |qNeg.eval ‖z₁‖ - qNeg.eval ‖z₂‖|) := by
  have h1 : ‖tracerReactionTerm s qPos qNeg μ z₁ w₁ - tracerReactionTerm s qPos qNeg μ z₁ w₂‖ ≤
      (qPos.eval ‖z₁‖ + qNeg.eval ‖z₁‖) * ‖w₁ - w₂‖ := by
    simpa [mul_comm] using norm_tracerReactionTerm_sub_le hs hq hμ z₁ w₁ w₂
  have h2 : ‖tracerReactionTerm s qPos qNeg μ z₁ w₂ - tracerReactionTerm s qPos qNeg μ z₂ w₂‖ ≤
      ‖w₂‖ * (|qPos.eval ‖z₁‖ - qPos.eval ‖z₂‖| + |qNeg.eval ‖z₁‖ - qNeg.eval ‖z₂‖|) := by
    rw [norm_lp_one_eq_tsum_abs]
    refine (tsum_congr fun k ↦ ?_).trans_le (tsum_abs_mutation_linear_le hs hμ
      (qPos.eval ‖z₁‖ - qPos.eval ‖z₂‖) (qNeg.eval ‖z₁‖ - qNeg.eval ‖z₂‖) w₂).2
    rw [lp.coeFn_sub, Pi.sub_apply, tracerReactionTerm_apply hs, tracerReactionTerm_apply hs,
      tracerReactionTermCoord_def, tracerReactionTermCoord_def]; exact congrArg abs (by ring)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (tracerReactionTerm s qPos qNeg μ z₁ w₂) _).trans
    (add_le_add h1 h2)

/-- Bochner measurability of $a \mapsto F^*(g(a), h(a))$ for Bochner measurable $g, h : \alpha \to
\ell_1$. -/
theorem stronglyMeasurable_tracerReactionTerm_comp {α : Type*} [MeasurableSpace α]
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    {g h : α → ℓ¹(ℕ, ℝ)} (hg : StronglyMeasurable g) (hh : StronglyMeasurable h) :
    StronglyMeasurable (fun a : α ↦ tracerReactionTerm s qPos qNeg μ (g a) (h a)) := by
  rw [stronglyMeasurable_lp_one_iff]; intro k
  have hc (j : ℕ) : Measurable (fun a : α ↦ h a j) :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j).continuous.comp_stronglyMeasurable hh).measurable
  rw [show (fun a : α ↦ tracerReactionTerm s qPos qNeg μ (g a) (h a) k) = fun a ↦
      qPos.eval ‖g a‖ *
        (s k * (1 - μ) * h a k + if 1 ≤ k then s (k - 1) * μ * h a (k - 1) else 0) -
      qNeg.eval ‖g a‖ * h a k from
    funext fun a ↦ by simp [tracerReactionTerm_apply hs, tracerReactionTermCoord_def]]
  have hsh : Measurable (fun a : α ↦ if 1 ≤ k then s (k - 1) * μ * h a (k - 1) else 0) := by
    split_ifs; · exact measurable_const.mul (hc (k - 1))
    · exact measurable_const
  exact ((qPos.continuous.measurable.comp hg.norm.measurable).mul
    ((measurable_const.mul (hc k)).add hsh)).sub
    ((qNeg.continuous.measurable.comp hg.norm.measurable).mul (hc k))

/-! ### 2. Linear Pre-Picard Duhamel Operator and Contraction Estimate -/

/-- Linear pre-Picard Duhamel operator $(H(T_1, g, t)\phi)(x) = (P_{t - T_1} g)(x) +
\int_{T_1}^t (P_{t - \tau} F^*(u(\tau, \cdot), \phi(\tau, \cdot)))(x)\,d\tau$. -/
@[expose] def tracerDuhamelOp (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (T₁ : ℝ) (g : ℝ → ℓ¹(ℕ, ℝ))
    (φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (t x : ℝ) : ℓ¹(ℕ, ℝ) :=
  heatSemigroup m (t - T₁) g x + ∫ τ in Icc T₁ t,
    heatSemigroup m (t - τ) (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (φ τ y)) x

lemma tracerDuhamelOp_def (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (T₁ : ℝ) (g : ℝ → ℓ¹(ℕ, ℝ)) (φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)) :
    tracerDuhamelOp m s qPos qNeg μ u T₁ g φ = fun t x ↦ heatSemigroup m (t - T₁) g x +
      ∫ τ in Icc T₁ t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (φ τ y)) x := rfl

@[simp, grind =]
lemma tracerDuhamelOp_apply (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (T₁ : ℝ) (g : ℝ → ℓ¹(ℕ, ℝ)) (φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (t x : ℝ) :
    tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t x = heatSemigroup m (t - T₁) g x +
      ∫ τ in Icc T₁ t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (φ τ y)) x := rfl

/-- Membership in $\mathscr{C}_b((T_1, T_2]; L_\infty(\mathbb{R}; \ell_1))$: Bochner-measurable
fields on $(T_1, T_2] \times \mathbb{R}$ with continuous, uniformly bounded spatial $L_\infty$
slices. -/
structure IsBoundedSliceContOn (T₁ T₂ : ℝ) (φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Bochner measurability of the restriction of $\phi$ to $(T_1, T_2] \times \mathbb{R}$. -/
  stronglyMeasurable_slab :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ if p.1 ∈ Ioc T₁ T₂ then φ p.1 p.2 else 0)
  /-- Slicewise essential boundedness $\phi(t, \cdot) \in L_\infty(\mathbb{R}; \ell_1)$. -/
  memLp_top : ∀ t ∈ Ioc T₁ T₂, MemLp (φ t) ⊤ volume
  /-- Continuity of $t \mapsto \phi(t, \cdot)$ on $(T_1, T_2]$ in $L_\infty(\mathbb{R}; \ell_1)$. -/
  continuous_slice : ∀ t₀ ∈ Ioc T₁ T₂, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Ioc T₁ T₂,
    |t - t₀| < η → eLpNorm (φ t - φ t₀) ⊤ volume < ENNReal.ofReal ε
  /-- Uniform bound $\sup_{t \in (T_1, T_2]} \|\phi(t, \cdot)\|_{L_\infty(\mathbb{R}; \ell_1)} <
  \infty$. -/
  iSup_eLpNorm_lt_top : (⨆ t ∈ Ioc T₁ T₂, eLpNorm (φ t) ⊤ volume) < ⊤

@[simp, grind =]
lemma isBoundedSliceContOn_iff {T₁ T₂ : ℝ} {φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)} :
    IsBoundedSliceContOn T₁ T₂ φ ↔
      StronglyMeasurable (fun p : ℝ × ℝ ↦ if p.1 ∈ Ioc T₁ T₂ then φ p.1 p.2 else 0) ∧
      (∀ t ∈ Ioc T₁ T₂, MemLp (φ t) ⊤ volume) ∧
      (∀ t₀ ∈ Ioc T₁ T₂, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Ioc T₁ T₂,
        |t - t₀| < η → eLpNorm (φ t - φ t₀) ⊤ volume < ENNReal.ofReal ε) ∧
      (⨆ t ∈ Ioc T₁ T₂, eLpNorm (φ t) ⊤ volume) < ⊤ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma setIntegral_Icc_add_left_lp (r d : ℝ) (H : ℝ → ℓ¹(ℕ, ℝ)) :
    ∫ u in Icc r (r + d), H u = ∫ τ in Icc (0 : ℝ) d, H (r + τ) := by
  rw [← integral_indicator measurableSet_Icc,
    ← integral_add_left_eq_self ((Icc r (r + d)).indicator H) r,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  have hm : r + τ ∈ Icc r (r + d) ↔ τ ∈ Icc (0 : ℝ) d :=
    ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩, fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  by_cases hτ : τ ∈ Icc (0 : ℝ) d <;> simp [hτ, hm.mpr, mt hm.mp]

/-- Maximum total birth-plus-death rate $\max_{r \in [0, 1]} (q_+(r) + q_-(r))$. -/
def polyPairMaxIcc (qPos qNeg : Polynomial ℝ) : ℝ :=
  sSup ((fun r : ℝ ↦ qPos.eval r + qNeg.eval r) '' Icc 0 1)

lemma polyPairMaxIcc_def (qPos qNeg : Polynomial ℝ) :
    polyPairMaxIcc qPos qNeg = sSup ((fun r : ℝ ↦ qPos.eval r + qNeg.eval r) '' Icc 0 1) := by
  rfl

theorem polyPairMaxIcc_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) : 0 < polyPairMaxIcc qPos qNeg :=
  (add_pos_of_pos_of_nonneg (hmono.pos_on_Icc 0 ⟨le_rfl, zero_le_one⟩)
    (hmono.poly.eval_nonneg_neg 0 le_rfl)).trans_le
    (le_csSup (isCompact_Icc.image (qPos.continuous.add qNeg.continuous)).bddAbove
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

theorem eval_add_le_polyPairMaxIcc {qPos qNeg : Polynomial ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : qPos.eval r + qNeg.eval r ≤ polyPairMaxIcc qPos qNeg :=
  le_csSup (isCompact_Icc.image (qPos.continuous.add qNeg.continuous)).bddAbove ⟨r, hr, rfl⟩

private lemma tracerDuhamelOp_shift_bridge {m : ℝ}
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1) {T₁ T₂ : ℝ} (_ : 0 ≤ T₁)
    {g : ℝ → ℓ¹(ℕ, ℝ)} (hg : MemLp g ⊤ volume) {φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hφ : IsBoundedSliceContOn T₁ T₂ φ) :
    ∃ gHat : ℝ → ℓ¹(ℕ, ℝ), ∃ Fsh : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      StronglyMeasurable gHat ∧ MemLp gHat ⊤ volume ∧
      eLpNorm gHat ⊤ volume = eLpNorm g ⊤ volume ∧ StronglyMeasurable (Function.uncurry Fsh) ∧
      (∀ σ y : ℝ, ‖Fsh σ y‖ ≤
        polyPairMaxIcc qPos qNeg * (⨆ τ ∈ Ioc T₁ T₂, eLpNorm (φ τ) ⊤ volume).toReal) ∧
      (∀ σ ∈ Ioc (0 : ℝ) (T₂ - T₁), Fsh σ =ᵐ[volume]
        fun y ↦ tracerReactionTerm s qPos qNeg μ (u (T₁ + σ) y) (φ (T₁ + σ) y)) ∧
      MemLp (Function.uncurry Fsh) ⊤ (volume.restrict (Icc (0 : ℝ) (T₂ - T₁) ×ˢ univ)) ∧
      (∀ t ∈ Ioc T₁ T₂, ∀ x : ℝ, (∫ τ in Icc T₁ t, heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (φ τ y)) x) =
        ∫ σ in Icc (0 : ℝ) (t - T₁), heatSemigroup m ((t - T₁) - σ) (Fsh σ) x) ∧
      ∀ t ∈ Ioc T₁ T₂, ∀ x : ℝ, tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t x =
        heatSemigroup m (t - T₁) gHat x +
          ∫ σ in Icc (0 : ℝ) (t - T₁), heatSemigroup m ((t - T₁) - σ) (Fsh σ) x := by
  have hs := hmono.fitness; have hq := hmono.poly; have hμ := Ioo_subset_Icc_self hmono.mu_mem
  let gHat : ℝ → ℓ¹(ℕ, ℝ) := hg.aestronglyMeasurable.mk g
  have hg_ae : g =ᵐ[volume] gHat := hg.aestronglyMeasurable.ae_eq_mk
  let Bφ : ℝ := (⨆ τ ∈ Ioc T₁ T₂, eLpNorm (φ τ) ⊤ volume).toReal
  let φSlab : ℝ × ℝ → ℓ¹(ℕ, ℝ) := fun p ↦ if p.1 ∈ Ioc T₁ T₂ then φ p.1 p.2 else 0
  let S_B : Set (ℝ × ℝ) := {p : ℝ × ℝ | ‖φSlab p‖ ≤ Bφ}
  let φHatP : ℝ × ℝ → ℓ¹(ℕ, ℝ) := S_B.indicator φSlab
  have hφHat_sm : StronglyMeasurable φHatP := hφ.stronglyMeasurable_slab.indicator
    (measurableSet_le hφ.stronglyMeasurable_slab.norm.measurable measurable_const)
  have hφHat_bdd (p : ℝ × ℝ) : ‖φHatP p‖ ≤ Bφ := by
    change ‖S_B.indicator φSlab p‖ ≤ Bφ; by_cases hp : p ∈ S_B
    · rw [Set.indicator_of_mem hp]; exact hp
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact ENNReal.toReal_nonneg
  have hφHat_ae (t : ℝ) (ht : t ∈ Ioc T₁ T₂) : (fun y ↦ φHatP (t, y)) =ᵐ[volume] φ t := by
    filter_upwards [ae_norm_le_eLpNorm_toReal (hφ.memLp_top t ht)] with y hy
    have hslab : φSlab (t, y) = φ t y := ite_eq_left_iff.mpr (absurd ht)
    have hmem : (t, y) ∈ S_B := by
      change ‖φSlab (t, y)‖ ≤ Bφ; rw [hslab]
      exact hy.trans (ENNReal.toReal_mono hφ.iSup_eLpNorm_lt_top.ne (le_iSup₂_of_le t ht le_rfl))
    exact (Set.indicator_of_mem hmem φSlab).trans hslab
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  let S_Ioc : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) (T₂ - T₁)}
  let Fraw : ℝ × ℝ → ℓ¹(ℕ, ℝ) := fun p ↦
    tracerReactionTerm s qPos qNeg μ (u (T₁ + p.1) p.2) (φHatP (T₁ + p.1, p.2))
  let Fsh : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun σ y ↦ S_Ioc.indicator Fraw (σ, y)
  have hFsh_sm : StronglyMeasurable (Function.uncurry Fsh) :=
    (stronglyMeasurable_tracerReactionTerm_comp hs
      (hu_sm.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd))
      (hφHat_sm.comp_measurable
        ((measurable_const.add measurable_fst).prodMk measurable_snd))).indicator
      (measurableSet_Ioc.preimage measurable_fst)
  have hFsh_bdd (σ y : ℝ) : ‖Fsh σ y‖ ≤ Cq * Bφ := by
    by_cases hσ : (σ, y) ∈ S_Ioc
    · rw [show Fsh σ y = S_Ioc.indicator Fraw (σ, y) from rfl, Set.indicator_of_mem hσ]
      exact (norm_tracerReactionTerm_le hs hq hμ _ _).trans ((mul_comm _ _).trans_le (mul_le_mul
        (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm (T₁ + σ) (by linarith [hσ.1]) y⟩)
        (hφHat_bdd (T₁ + σ, y)) (norm_nonneg _) hCq_pos.le))
    · rw [show Fsh σ y = S_Ioc.indicator Fraw (σ, y) from rfl, Set.indicator_of_notMem hσ,
        norm_zero]; exact mul_nonneg hCq_pos.le ENNReal.toReal_nonneg
  have hFsh_ae (σ : ℝ) (hσ : σ ∈ Ioc (0 : ℝ) (T₂ - T₁)) :
      Fsh σ =ᵐ[volume]
        fun y ↦ tracerReactionTerm s qPos qNeg μ (u (T₁ + σ) y) (φ (T₁ + σ) y) :=
    (hφHat_ae (T₁ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).mono fun y hy ↦ by
      have hm_σ : (σ, y) ∈ S_Ioc := hσ
      rw [show Fsh σ y = S_Ioc.indicator Fraw (σ, y) from rfl, Set.indicator_of_mem hm_σ]
      exact congrArg (tracerReactionTerm s qPos qNeg μ (u (T₁ + σ) y)) hy
  have hFsh_lp : MemLp (Function.uncurry Fsh) ⊤
      (volume.restrict (Icc (0 : ℝ) (T₂ - T₁) ×ˢ univ)) :=
    memLp_top_of_bound hFsh_sm.aestronglyMeasurable (Cq * Bφ)
      (Eventually.of_forall fun p ↦ hFsh_bdd p.1 p.2)
  have hint_eq (t : ℝ) (ht : t ∈ Ioc T₁ T₂) (x : ℝ) :
      (∫ τ in Icc T₁ t, heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (φ τ y)) x) =
        ∫ σ in Icc (0 : ℝ) (t - T₁), heatSemigroup m ((t - T₁) - σ) (Fsh σ) x := by
    rw [show Icc T₁ t = Icc T₁ (T₁ + (t - T₁)) by congr 1; ring,
      setIntegral_Icc_add_left_lp T₁ (t - T₁)]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0),
      ae_restrict_of_ae (Measure.ae_ne volume (t - T₁))] with σ hσ hne0 hnet
    have hdt_pos : 0 < (t - T₁) - σ := sub_pos.mpr (lt_of_le_of_ne hσ.2 hnet)
    rw [show t - (T₁ + σ) = (t - T₁) - σ by ring, heatSemigroup_of_pos hdt_pos,
      heatSemigroup_of_pos hdt_pos]
    exact integral_congr_ae ((hFsh_ae σ
      ⟨lt_of_le_of_ne hσ.1 (Ne.symm hne0), hσ.2.trans (by linarith [ht.2])⟩).symm.mono fun y hy ↦
      congrArg (gaussianKernel m (t - T₁ - σ) (x - y) • ·) hy)
  refine ⟨gHat, Fsh, hg.aestronglyMeasurable.stronglyMeasurable_mk, hg.ae_eq hg_ae,
    eLpNorm_congr_ae hg_ae.symm, hFsh_sm, hFsh_bdd, hFsh_ae, hFsh_lp, hint_eq, fun t ht x ↦ ?_⟩
  have hpos_t : 0 < t - T₁ := sub_pos.mpr ht.1
  rw [tracerDuhamelOp_apply, hint_eq t ht x, heatSemigroup_of_pos hpos_t,
    heatSemigroup_of_pos hpos_t]
  exact congrArg (· + _) (integral_congr_ae (hg_ae.mono fun y hy ↦
    congrArg (gaussianKernel m (t - T₁) (x - y) • ·) hy))

/-- Mapping properties and short-time $L_\infty((T_1, T_2]; L_\infty(\mathbb{R}; \ell_1))$
contraction estimate for the linear pre-Picard Duhamel operator `tracerDuhamelOp`. -/
theorem tracerDuhamelOp_memLp_and_contraction {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) :
    let u := continuousMildSolution m s qPos qNeg μ f
    (∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ → ∀ g : ℝ → ℓ¹(ℕ, ℝ), MemLp g ⊤ volume →
      ∀ φ : ℝ → ℝ → ℓ¹(ℕ, ℝ), IsBoundedSliceContOn T₁ T₂ φ →
        (∀ t ∈ Ioc T₁ T₂, MemLp (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t) ⊤ volume) ∧
        IsBoundedSliceContOn T₁ T₂ (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ)) ∧
    ∃ C > 0, ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ → ∀ g : ℝ → ℓ¹(ℕ, ℝ), MemLp g ⊤ volume →
      ∀ φ ψ : ℝ → ℝ → ℓ¹(ℕ, ℝ), IsBoundedSliceContOn T₁ T₂ φ → IsBoundedSliceContOn T₁ T₂ ψ →
        (⨆ t ∈ Ioc T₁ T₂, eLpNorm (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t -
          tracerDuhamelOp m s qPos qNeg μ u T₁ g ψ t) ⊤ volume).toReal ≤
          C * (T₂ - T₁) * (⨆ t ∈ Ioc T₁ T₂, eLpNorm (φ t - ψ t) ⊤ volume).toReal := by
  intro u
  have hu_sm := (continuousMildSolution_isMildSolution hm hmono.fitness hmono.poly
    (Ioo_subset_Icc_self hmono.mu_mem) hf.initial).stronglyMeasurable
  have hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1 :=
    fun _ ht y ↦ continuousMildSolution_norm_le_one hm hmono hf ht y
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  have hmain : ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ → ∀ g : ℝ → ℓ¹(ℕ, ℝ), MemLp g ⊤ volume →
      ∀ φ : ℝ → ℝ → ℓ¹(ℕ, ℝ), IsBoundedSliceContOn T₁ T₂ φ →
        (∀ t ∈ Ioc T₁ T₂, MemLp (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t) ⊤ volume) ∧
        IsBoundedSliceContOn T₁ T₂ (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ) := by
    intro T₁ T₂ hT₁ hT g hg φ hφ
    obtain ⟨gHat, Fsh, hgHat_sm, hgHat_lp, hgHat_norm, hFsh_sm, hFsh_bdd, _, hFsh_lp, _,
      hbridge⟩ := tracerDuhamelOp_shift_bridge hmono hu_sm hu_norm hT₁ hg hφ
    let D : ℝ := T₂ - T₁; have hD : 0 < D := sub_pos.mpr hT
    let Bφ : ℝ := (⨆ τ ∈ Ioc T₁ T₂, eLpNorm (φ τ) ⊤ volume).toReal
    let Mg : ℝ := (eLpNorm g ⊤ volume).toReal
    have hH_cont : ContinuousOn
        (Function.uncurry (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ)) (Ioc T₁ T₂ ×ˢ univ) :=
      ((continuousOn_heat_duhamel_ell1 hm hD hgHat_sm hgHat_lp hFsh_sm hFsh_lp).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
        (fun p (hp : p ∈ Ioc T₁ T₂ ×ˢ (univ : Set ℝ)) ↦
          ⟨⟨sub_pos.mpr hp.1.1, sub_le_sub_right hp.1.2 T₁⟩, hp.2⟩)).congr
        fun p hp ↦ hbridge p.1 hp.1 p.2
    have hH_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦
        if p.1 ∈ Ioc T₁ T₂ then tracerDuhamelOp m s qPos qNeg μ u T₁ g φ p.1 p.2 else 0) := by
      rw [stronglyMeasurable_lp_one_iff]; intro k; classical
      let S : Set (ℝ × ℝ) := Ioc T₁ T₂ ×ˢ univ
      have hmeas := ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn
        hH_cont).measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
        (measurableSet_Ioc.prod MeasurableSet.univ)
      rw [show (fun p : ℝ × ℝ ↦
          (if p.1 ∈ Ioc T₁ T₂ then tracerDuhamelOp m s qPos qNeg μ u T₁ g φ p.1 p.2 else 0) k) =
          S.piecewise (fun p : ℝ × ℝ ↦ tracerDuhamelOp m s qPos qNeg μ u T₁ g φ p.1 p.2 k) 0 from
        funext fun p ↦ by
          by_cases hp : p.1 ∈ Ioc T₁ T₂
          · simp [Set.piecewise, hp, show p ∈ S from ⟨hp, mem_univ p.2⟩]
          · simp [Set.piecewise, hp, show p ∉ S from fun h ↦ hp h.1]]
      exact hmeas
    have hpt (t : ℝ) (ht : t ∈ Ioc T₁ T₂) :
        Continuous (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t) ∧
          ∀ x : ℝ, ‖tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t x‖ ≤ Mg + Cq * D * Bφ := by
      have hs_Ioc : t - T₁ ∈ Ioc (0 : ℝ) D := ⟨sub_pos.mpr ht.1, sub_le_sub_right ht.2 T₁⟩
      refine ⟨hH_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ x⟩, fun x ↦ ?_⟩; rw [hbridge t ht x]
      have h1 : ‖heatSemigroup m (t - T₁) gHat x‖ ≤ Mg := by
        rw [show Mg = (eLpNorm gHat ⊤ volume).toReal from congrArg ENNReal.toReal hgHat_norm.symm]
        exact norm_heatSemigroup_le hm hs_Ioc.1 (ae_norm_le_eLpNorm_toReal hgHat_lp) x
      have h2 : ‖∫ σ in Icc (0 : ℝ) (t - T₁), heatSemigroup m ((t - T₁) - σ) (Fsh σ) x‖ ≤
          Cq * D * Bφ := by
        refine (norm_integral_le_of_norm_le
          (integrableOn_const (C := Cq * Bφ) measure_Icc_lt_top.ne) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (Measure.ae_ne volume (t - T₁))] with σ hσ hne
          exact norm_heatSemigroup_le hm (sub_pos.mpr (lt_of_le_of_ne hσ.2 hne))
            (Eventually.of_forall (hFsh_bdd σ)) x
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hs_Ioc.1.le]
          exact (mul_le_mul_of_nonneg_right hs_Ioc.2
            (mul_nonneg hCq_pos.le ENNReal.toReal_nonneg)).trans_eq (by ring)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hmem (t : ℝ) (ht : t ∈ Ioc T₁ T₂) :
        MemLp (tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t) ⊤ volume :=
      memLp_top_of_bound (hpt t ht).1.stronglyMeasurable.aestronglyMeasurable (Mg + Cq * D * Bφ)
        (Eventually.of_forall (hpt t ht).2)
    refine ⟨hmem, ⟨hH_sm, hmem, fun t₀ ht₀ ε hε ↦ ?_, ?_⟩⟩
    · let δ : ℝ := (t₀ - T₁) / 2
      have hδ_mem : δ ∈ Ioo (0 : ℝ) D :=
        ⟨half_pos (sub_pos.mpr ht₀.1), by change (t₀ - T₁) / 2 < T₂ - T₁; linarith [ht₀.1, ht₀.2]⟩
      obtain ⟨Cδ, hCδ_pos, hhol⟩ :=
        heat_holder_ell1 hm hD hgHat_sm hgHat_lp hFsh_sm hFsh_lp hδ_mem
      refine ⟨min δ ((ε / (Cδ + 1)) ^ 2), lt_min hδ_mem.1 (by positivity), fun t ht hd ↦ ?_⟩
      have hd_δ : |t - t₀| < δ := hd.trans_le (min_le_left _ _)
      have hs_t : t - T₁ ∈ Icc δ D :=
        ⟨by change (t₀ - T₁) / 2 ≤ t - T₁; change |t - t₀| < (t₀ - T₁) / 2 at hd_δ
            linarith [(abs_lt.mp hd_δ).1], sub_le_sub_right ht.2 T₁⟩
      have hs_t₀ : t₀ - T₁ ∈ Icc δ D :=
        ⟨by change (t₀ - T₁) / 2 ≤ t₀ - T₁; linarith [ht₀.1], sub_le_sub_right ht₀.2 T₁⟩
      let R : ℝ := Cδ * |t - t₀| ^ ((1 : ℝ) / 2)
      have hR_lt : R < ε := by
        have hsq : |t - t₀| ^ ((1 : ℝ) / 2) < ε / (Cδ + 1) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ ε / (Cδ + 1))]
          exact Real.sqrt_lt_sqrt (abs_nonneg _) (hd.trans_le (min_le_right _ _))
        calc Cδ * |t - t₀| ^ ((1 : ℝ) / 2) ≤ Cδ * (ε / (Cδ + 1)) :=
              mul_le_mul_of_nonneg_left hsq.le hCδ_pos.le
          _ < (Cδ + 1) * (ε / (Cδ + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      rw [eLpNorm_exponent_top ((hmem t ht).sub (hmem t₀ ht₀)).aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := R) (Eventually.of_forall fun x ↦ ?_)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hR_lt)
      change ‖tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t x -
        tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t₀ x‖ ≤ R
      rw [hbridge t ht x, hbridge t₀ ht₀ x]
      have hh := hhol (t - T₁) hs_t (t₀ - T₁) hs_t₀ x x
      rwa [sub_self, abs_zero, zero_add, show (t - T₁) - (t₀ - T₁) = t - t₀ by ring] at hh
    · refine (iSup₂_le fun t ht ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := Mg + Cq * D * Bφ))
      rw [eLpNorm_exponent_top (hmem t ht).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hpt t ht).2)
  refine ⟨hmain, Cq, hCq_pos, fun T₁ T₂ hT₁ hT g hg φ ψ hφ hψ ↦ ?_⟩
  obtain ⟨_, Fφ, _, _, _, hFφ_sm, hFφ_bdd, hFφ_ae, hFφ_lp, hint_φ, _⟩ :=
    tracerDuhamelOp_shift_bridge hmono hu_sm hu_norm hT₁ hg hφ
  obtain ⟨_, Fψ, _, _, _, hFψ_sm, hFψ_bdd, hFψ_ae, hFψ_lp, hint_ψ, _⟩ :=
    tracerDuhamelOp_shift_bridge hmono hu_sm hu_norm hT₁ hg hψ
  let Bd : ℝ := (⨆ τ ∈ Ioc T₁ T₂, eLpNorm (φ τ - ψ τ) ⊤ volume).toReal
  have hsup_lt : (⨆ τ ∈ Ioc T₁ T₂, eLpNorm (φ τ - ψ τ) ⊤ volume) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun τ hτ ↦ (eLpNorm_sub_le le_top).trans
      (add_le_add (le_iSup₂_of_le τ hτ le_rfl) (le_iSup₂_of_le τ hτ le_rfl)))
      (ENNReal.add_lt_top.mpr ⟨hφ.iSup_eLpNorm_lt_top, hψ.iSup_eLpNorm_lt_top⟩)
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg hCq_pos.le (sub_pos.mpr hT).le) ENNReal.toReal_nonneg)
    (iSup₂_le fun t ht ↦ ?_)
  have hmem_d := ((hmain T₁ T₂ hT₁ hT g hg φ hφ).1 t ht).sub
    ((hmain T₁ T₂ hT₁ hT g hg ψ hψ).1 t ht)
  rw [eLpNorm_exponent_top hmem_d.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
  change ‖tracerDuhamelOp m s qPos qNeg μ u T₁ g φ t x -
    tracerDuhamelOp m s qPos qNeg μ u T₁ g ψ t x‖ ≤ Cq * (T₂ - T₁) * Bd
  have hs_Icc : t - T₁ ∈ Icc (0 : ℝ) (T₂ - T₁) := ⟨(sub_pos.mpr ht.1).le, by linarith [ht.2]⟩
  rw [tracerDuhamelOp_apply, tracerDuhamelOp_apply, add_sub_add_left_eq_sub, hint_φ t ht x,
    hint_ψ t ht x, ← integral_sub (integrableOn_heatSemigroup_duhamel hm hFφ_sm hFφ_lp hs_Icc x)
      (integrableOn_heatSemigroup_duhamel hm hFψ_sm hFψ_lp hs_Icc x)]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C := Cq * Bd) measure_Icc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0),
      ae_restrict_of_ae (Measure.ae_ne volume (t - T₁))] with σ hσ hne0 hnet
    have hσ_Ioc : σ ∈ Ioc (0 : ℝ) (T₂ - T₁) :=
      ⟨lt_of_le_of_ne hσ.1 (Ne.symm hne0), hσ.2.trans (by linarith [ht.2])⟩
    have hτ_Ioc : T₁ + σ ∈ Ioc T₁ T₂ := ⟨by linarith [hσ_Ioc.1], by linarith [hσ_Ioc.2]⟩
    have hdt : 0 < (t - T₁) - σ := sub_pos.mpr (lt_of_le_of_ne hσ.2 hnet)
    have hFφ_s : AEStronglyMeasurable (Fφ σ) volume :=
      (hFφ_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hFψ_s : AEStronglyMeasurable (Fψ σ) volume :=
      (hFψ_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hsub_eq : heatSemigroup m ((t - T₁) - σ) (Fφ σ) x -
        heatSemigroup m ((t - T₁) - σ) (Fψ σ) x =
        heatSemigroup m ((t - T₁) - σ) (Fφ σ - Fψ σ) x := by
      rw [heatSemigroup_of_pos hdt, heatSemigroup_of_pos hdt, heatSemigroup_of_pos hdt,
        ← integral_sub
          (integrable_gaussianKernel_smul hm hdt hFφ_s (Eventually.of_forall (hFφ_bdd σ)) x)
          (integrable_gaussianKernel_smul hm hdt hFψ_s (Eventually.of_forall (hFψ_bdd σ)) x)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
    rw [hsub_eq]; refine norm_heatSemigroup_le hm hdt ?_ x
    filter_upwards [hFφ_ae σ hσ_Ioc, hFψ_ae σ hσ_Ioc,
      ae_norm_le_eLpNorm_toReal ((hφ.memLp_top _ hτ_Ioc).sub (hψ.memLp_top _ hτ_Ioc))]
      with y h1 h2 hbd
    rw [Pi.sub_apply, h1, h2, tracerReactionTerm_sub hmono.fitness]
    exact (norm_tracerReactionTerm_le hmono.fitness hmono.poly (Ioo_subset_Icc_self hmono.mu_mem)
      _ _).trans ((mul_comm _ _).trans_le (mul_le_mul
        (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm _ (by linarith [hσ_Ioc.1]) y⟩)
        (hbd.trans (ENNReal.toReal_mono hsup_lt.ne (le_iSup₂_of_le _ hτ_Ioc le_rfl)))
        (norm_nonneg _) hCq_pos.le))
  · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hs_Icc.1]
    exact (mul_le_mul_of_nonneg_right hs_Icc.2
      (mul_nonneg hCq_pos.le ENNReal.toReal_nonneg)).trans_eq (by ring)

end Papers.arxiv_2607_12864
