module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glaydston C. Bento, Boris S. Mordukhovich,
   Tiago S. Mota, Antoine Soubeyran, "Convergence Rates for the Alternating Minimization
   Algorithm in Structured Nonsmooth and Nonconvex Optimization", arXiv:2601.22850,
   https://arxiv.org/abs/2601.22850v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_22850/README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Structured Nonsmooth Optimization, Proximal Alternating Minimization, and PLK Conditions

This module formalizes the foundational problem setup, standing assumptions, proximal alternating
minimization dynamics, descent and subdifferential stationarity properties, and
Polyak–Łojasiewicz–Kurdyka (`PLK`) desingularizing conditions under standard Lean axioms on the
Euclidean product space `WithLp 2 (E₁ × E₂)`:

1. **Structured cost objective**: `structuredCost f Q g` representing `L(x, y) = f(x) + Q(x, y) +
   g(y)` for extended-real nonsmooth potentials `f`, `g` coupled by a `C¹` function `Q`.
2. **Standing assumptions and partial Riesz gradients**: `HasStandingAssumptions` (`(ℋ)`),
   `HasInitialStepAssumptions` (`(ℋ₁)`), bounded-set Riesz-gradient Lipschitz equivalence, and
   partial gradients `gradX`, `gradY`.
3. **Proximal alternating minimization dynamics**: `IsProximalAMSeq`, finite-dimensional existence,
   sufficient decrease, square-summable and vanishing steps, explicit subgradients
   (`proximalAMSubgradPair`), relative-error bounds, bounded-subsequence stationarity, and
   subsequence value continuity.
4. **Polyak–Łojasiewicz–Kurdyka conditions**: `HasBasicPLKAt`, `HasExponentPLKAt`, and
   `HasLowerExponentPLKAt`, with closed-interval `C¹` equivalence, guarded `Metric.infDist`
   characterizations, `HasSubdiffLojasiewiczAt` bridge, monotonicity, and noncritical automaticity.

## Main declarations

- `Papers.arxiv_2601_22850.structuredCost`, `Papers.arxiv_2601_22850.HasStandingAssumptions`,
  `Papers.arxiv_2601_22850.HasInitialStepAssumptions`, `Papers.arxiv_2601_22850.gradX`,
  `Papers.arxiv_2601_22850.gradY`, `Papers.arxiv_2601_22850.IsProximalAMSeq`,
  `Papers.arxiv_2601_22850.exists_isProximalAMSeq`.
- `Papers.arxiv_2601_22850.proximalAM_sufficient_decrease_ereal`,
  `Papers.arxiv_2601_22850.proximalAM_sufficient_decrease`,
  `Papers.arxiv_2601_22850.summable_norm_sub_sq_proximalAM`,
  `Papers.arxiv_2601_22850.tendsto_norm_sub_add_proximalAM`,
  `Papers.arxiv_2601_22850.proximalAMSubgradPair`,
  `Papers.arxiv_2601_22850.toDual_proximalAMSubgradPair_mem_limitingSubdiff`,
  `Papers.arxiv_2601_22850.tendsto_infDist_limitingSubdiff_subseq`,
  `Papers.arxiv_2601_22850.proximalAM_clusterPt_stationarity_and_tendsto_toReal`,
  `Papers.arxiv_2601_22850.proximalAM_tendsto_stationarity_and_toReal`.
- `Papers.arxiv_2601_22850.HasBasicPLKAt`, `Papers.arxiv_2601_22850.HasExponentPLKAt`,
  `Papers.arxiv_2601_22850.HasLowerExponentPLKAt`,
  `Papers.arxiv_2601_22850.hasBasicPLKAt_iff_exists_Icc_contDiffOn`,
  `Papers.arxiv_2601_22850.hasExponentPLKAt_iff_forall_limitingSubdiff`,
  `Papers.arxiv_2601_22850.hasExponentPLKAt_iff_exists_rpow_le_norm`,
  `Papers.arxiv_2601_22850.hasExponentPLKAt_iff_infDist`,
  `Papers.arxiv_2601_22850.hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt`,
  `Papers.arxiv_2601_22850.HasExponentPLKAt.mono_exponent`,
  `Papers.arxiv_2601_22850.hasExponentPLKAt_of_zero_notMem_limitingSubdiff`.

## Source correspondence

Anchored to `ProximalAlternating30January2026.tex`:
- Section 1, Eqs. `\label{L}`, `\label{proximaly}`:
  `structuredCost`, `IsProximalAMSeq`.
- Section 2, `(\mathcal{H})`, `(\mathcal{H}_1)`, Eqs. `\label{lsub}`–
  `\label{rsub}`, Lemma 2.1, Eq. `\label{decrescimo}`:
  `HasStandingAssumptions`, `HasInitialStepAssumptions`, `exists_isProximalAMSeq`, descent,
  subgradient relative error, stationarity, and subsequence value continuity.
- Section 2, Definition 2.2, Eqs. `\label{plk}`–`\label{desigualdadeklND}`:
  `HasBasicPLKAt`, `HasExponentPLKAt`, `HasLowerExponentPLKAt`, and equivalence lemmas.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2601_22850

/-! ### Extended-real, metric, and lower-semicontinuity helpers -/

private lemma ereal_add_coe_add_coe (a : EReal) (r s : ℝ) :
    a + (r : EReal) + (s : EReal) = a + ((r + s : ℝ) : EReal) := by
  induction a <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_add_coe_add_eq {a c : EReal} (ha : a ≠ ⊥) (hc : c ≠ ⊥) (b : ℝ) :
    a + (b : EReal) + c = (a + c) + (b : EReal) := by
  induction a with
  | bot => exact absurd rfl ha
  | top => simp [EReal.top_add_of_ne_bot hc]
  | coe r =>
    induction c with
    | bot => exact absurd rfl hc
    | top => simp
    | coe s => simp only [← EReal.coe_add]; congr 1; ring

private lemma isBounded_range_of_tendsto_atTop {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {c : X} (h : Tendsto u atTop (𝓝 c)) : Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h 1 zero_lt_one
  refine (((Finset.range N).finite_toSet.image u).isBounded.union
    (Metric.isBounded_closedBall (x := c) (r := 1))).subset ?_
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k N with hk | hk
  · exact Or.inl ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hk), rfl⟩
  · exact Or.inr (Metric.mem_closedBall.2 (hN k hk).le)

private lemma sub_one_tendsto_and_eq {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun j ↦ σ j - 1) atTop atTop ∧ ∀ᶠ j in atTop, σ j - 1 + 1 = σ j := by
  refine ⟨tendsto_atTop_atTop.2 fun N ↦ ?_,
    (hσ.eventually (eventually_ge_atTop 1)).mono fun _ hj ↦ by omega⟩
  obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ (N + 1)
  exact ⟨J, fun j hj ↦ by have := hJ j hj; omega⟩

private lemma lowerSemicontinuous_add_ereal {X : Type*} [TopologicalSpace X]
    {φ₁ φ₂ : X → EReal} (h₁ : LowerSemicontinuous φ₁) (h₂ : LowerSemicontinuous φ₂)
    (hb₁ : ∀ x, φ₁ x ≠ ⊥) (hb₂ : ∀ x, φ₂ x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ φ₁ x + φ₂ x) := by
  intro x y hy
  induction y with
  | bot =>
    exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hb₁ z, hb₂ z⟩)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a : ℝ, (a : EReal) < φ₁ x ∧ ((r - a : ℝ) : EReal) < φ₂ x := by
      rcases eq_or_ne (φ₁ x) ⊤ with ht₁ | ht₁
      · rcases eq_or_ne (φ₂ x) ⊤ with ht₂ | ht₂
        · exact ⟨r, ht₁ ▸ EReal.coe_lt_top r, by simp [ht₂]⟩
        · refine ⟨r - ((φ₂ x).toReal - 1), ht₁ ▸ EReal.coe_lt_top _, ?_⟩
          conv_rhs => rw [← EReal.coe_toReal ht₂ (hb₂ x)]
          rw [EReal.coe_lt_coe_iff]; linarith
      · rcases eq_or_ne (φ₂ x) ⊤ with ht₂ | ht₂
        · refine ⟨(φ₁ x).toReal - 1, ?_, ht₂ ▸ EReal.coe_lt_top _⟩
          conv_rhs => rw [← EReal.coe_toReal ht₁ (hb₁ x)]
          rw [EReal.coe_lt_coe_iff]; linarith
        · change (r : EReal) < φ₁ x + φ₂ x at hy
          rw [← EReal.coe_toReal ht₁ (hb₁ x), ← EReal.coe_toReal ht₂ (hb₂ x),
            ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
          refine ⟨(φ₁ x).toReal - ((φ₁ x).toReal + (φ₂ x).toReal - r) / 2, ?_, ?_⟩
          · conv_rhs => rw [← EReal.coe_toReal ht₁ (hb₁ x)]
            rw [EReal.coe_lt_coe_iff]; linarith
          · conv_rhs => rw [← EReal.coe_toReal ht₂ (hb₂ x)]
            rw [EReal.coe_lt_coe_iff]; linarith
    filter_upwards [h₁ x _ ha₁, h₂ x _ ha₂] with z hz₁ hz₂
    have hr : (r : EReal) = (a : EReal) + ((r - a : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    exact hr ▸ EReal.add_lt_add hz₁ hz₂

private lemma lowerSemicontinuous_coe_real {X : Type*} [TopologicalSpace X] {q : X → ℝ}
    (hq : Continuous q) : LowerSemicontinuous (fun x ↦ (q x : EReal)) :=
  (EReal.continuous_coe_iff.2 hq).lowerSemicontinuous

/-! ### Structured Cost Objective -/

section StructuredCost
variable {E₁ E₂ : Type*}

/-- The structured nonsmooth coupled cost functional `L(x, y) = f(x) + Q(x, y) + g(y)` on
`WithLp 2 (E₁ × E₂)`. -/
def structuredCost (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ)
    (g : E₂ → EReal) (z : WithLp 2 (E₁ × E₂)) : EReal :=
  f z.fst + (Q z : EReal) + g z.snd
/-- Definitional unfolding of `structuredCost`. -/
theorem structuredCost_def (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal) :
    structuredCost f Q g = fun z ↦ f z.fst + (Q z : EReal) + g z.snd := rfl
/-- Pointwise evaluation of `structuredCost`. -/
@[simp, grind =]
theorem structuredCost_apply (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ)
    (g : E₂ → EReal) (z : WithLp 2 (E₁ × E₂)) :
    structuredCost f Q g z = f z.fst + (Q z : EReal) + g z.snd := rfl

/-- Whenever `f z.fst ≠ ⊥` and `g z.snd ≠ ⊥`, `structuredCost f Q g z` never takes `-∞`. -/
theorem structuredCost_ne_bot {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
    {z : WithLp 2 (E₁ × E₂)} (hf : f z.fst ≠ ⊥) (hg : g z.snd ≠ ⊥) :
    structuredCost f Q g z ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hf, EReal.coe_ne_bot _⟩, hg⟩

/-- Exact finiteness (`≠ ⊤`) characterization of `structuredCost f Q g z`. -/
theorem structuredCost_ne_top_iff {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
    {z : WithLp 2 (E₁ × E₂)} (hf : f z.fst ≠ ⊥) (hg : g z.snd ≠ ⊥) :
    structuredCost f Q g z ≠ ⊤ ↔ f z.fst ≠ ⊤ ∧ g z.snd ≠ ⊤ := by
  rw [structuredCost_apply, ereal_add_coe_add_eq hf hg (Q z)]
  refine ⟨fun h ↦ ⟨fun hft ↦ h ?_, fun hgt ↦ h ?_⟩, fun ⟨hft, hgt⟩ ↦
    EReal.add_ne_top (EReal.add_ne_top hft hgt) (EReal.coe_ne_top _)⟩
  · rw [hft, EReal.top_add_of_ne_bot hg, EReal.top_add_coe]
  · rw [hgt, EReal.add_top_of_ne_bot hf, EReal.top_add_coe]

/-- Real-valued decomposition of `(structuredCost f Q g z).toReal` when finite. -/
theorem structuredCost_toReal {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
    {z : WithLp 2 (E₁ × E₂)} (hf_bot : f z.fst ≠ ⊥) (hf_top : f z.fst ≠ ⊤)
    (hg_bot : g z.snd ≠ ⊥) (hg_top : g z.snd ≠ ⊤) :
    (structuredCost f Q g z).toReal = (f z.fst).toReal + Q z + (g z.snd).toReal := by
  conv_lhs =>
    rw [structuredCost_apply, ← EReal.coe_toReal hf_top hf_bot,
      ← EReal.coe_toReal hg_top hg_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]

/-- Lower semicontinuity of `structuredCost f Q g` when `f`, `g` are LSC (`≠ ⊥`) and `Q` is
continuous. -/
theorem lowerSemicontinuous_structuredCost [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf : LowerSemicontinuous f) (hQ : Continuous Q) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (structuredCost f Q g) := by
  have h1 := lowerSemicontinuous_add_ereal
    (hf.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)))
    (lowerSemicontinuous_coe_real hQ) (fun z ↦ hf_bot z.fst) (fun _ ↦ EReal.coe_ne_bot _)
  exact lowerSemicontinuous_add_ereal h1
    (hg.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)))
    (fun z ↦ EReal.add_ne_bot_iff.2 ⟨hf_bot z.fst, EReal.coe_ne_bot _⟩) (fun z ↦ hg_bot z.snd)
end StructuredCost

/-! ### Standing Assumptions and Partial Riesz Gradients -/

section StandingAssumptions
variable {E₁ E₂ : Type*}

/-- Standing structural assumptions on `(f, Q, g)`. -/
def HasStandingAssumptions [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
    VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧ ContDiff ℝ 1 Q ∧
    ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ Q) (Metric.closedBall 0 R)
/-- Definitional unfolding of `HasStandingAssumptions`. -/
theorem hasStandingAssumptions_def [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal) :
    HasStandingAssumptions f Q g = (VariationalAnalysis.IsProperPotential f ∧
      LowerSemicontinuous f ∧ VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
      ContDiff ℝ 1 Q ∧ ∀ R : ℝ, ∃ K : ℝ≥0,
        LipschitzOnWith K (fderiv ℝ Q) (Metric.closedBall 0 R)) := rfl
/-- Logical characterization of `HasStandingAssumptions`. -/
@[simp, grind =]
theorem hasStandingAssumptions_iff [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal} :
    HasStandingAssumptions f Q g ↔ VariationalAnalysis.IsProperPotential f ∧
      LowerSemicontinuous f ∧ VariationalAnalysis.IsProperPotential g ∧ LowerSemicontinuous g ∧
      ContDiff ℝ 1 Q ∧ ∀ R : ℝ, ∃ K : ℝ≥0,
        LipschitzOnWith K (fderiv ℝ Q) (Metric.closedBall 0 R) := Iff.rfl

/-- Initial-point, lower-boundedness, and stepsize assumptions for proximal alternating
minimization. -/
def HasInitialStepAssumptions (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal)
    (y₀ : E₂) (r_minus r_plus : ℝ) (lam mu : ℕ → ℝ) : Prop :=
  (∃ m : ℝ, ∀ z : WithLp 2 (E₁ × E₂), (m : EReal) ≤ structuredCost f Q g z) ∧
    VariationalAnalysis.IsProperPotential
      (fun x : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (x, y₀))) ∧
    0 < r_minus ∧ r_minus < r_plus ∧
    ∀ k : ℕ, lam k ∈ Set.Ioo r_minus r_plus ∧ mu k ∈ Set.Ioo r_minus r_plus
/-- Definitional unfolding of `HasInitialStepAssumptions`. -/
theorem hasInitialStepAssumptions_def (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ)
    (g : E₂ → EReal) (y₀ : E₂) (r_minus r_plus : ℝ) (lam mu : ℕ → ℝ) :
    HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu =
      ((∃ m : ℝ, ∀ z : WithLp 2 (E₁ × E₂), (m : EReal) ≤ structuredCost f Q g z) ∧
        VariationalAnalysis.IsProperPotential
          (fun x : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (x, y₀))) ∧
        0 < r_minus ∧ r_minus < r_plus ∧
        ∀ k : ℕ, lam k ∈ Set.Ioo r_minus r_plus ∧ mu k ∈ Set.Ioo r_minus r_plus) := rfl
/-- Logical characterization of `HasInitialStepAssumptions`. -/
@[simp, grind =]
theorem hasInitialStepAssumptions_iff {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ}
    {g : E₂ → EReal} {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} :
    HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu ↔
      (∃ m : ℝ, ∀ z : WithLp 2 (E₁ × E₂), (m : EReal) ≤ structuredCost f Q g z) ∧
        VariationalAnalysis.IsProperPotential
          (fun x : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (x, y₀))) ∧
        0 < r_minus ∧ r_minus < r_plus ∧
        ∀ k : ℕ, lam k ∈ Set.Ioo r_minus r_plus ∧ mu k ∈ Set.Ioo r_minus r_plus := Iff.rfl

/-- Under `HasStandingAssumptions` and `HasInitialStepAssumptions`, `g y₀ ≠ ⊤`. -/
theorem HasInitialStepAssumptions.g_ne_top [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
    {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ}
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) : g y₀ ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hH1.2.1.exists_ne_top
  exact ((structuredCost_ne_top_iff (Q := Q) (z := WithLp.toLp 2 (x₀, y₀))
    (hH.1.ne_bot x₀) (hH.2.2.1.ne_bot y₀)).1 hx₀).2

/-- Under `HasStandingAssumptions`, `fderiv ℝ Q` is Lipschitz on every bounded subset. -/
theorem HasStandingAssumptions.exists_lipschitzOnWith_fderiv_of_isBounded
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
    (hH : HasStandingAssumptions f Q g) {S : Set (WithLp 2 (E₁ × E₂))}
    (hS : Bornology.IsBounded S) : ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ Q) S := by
  obtain ⟨R, hsub⟩ := hS.subset_closedBall (0 : WithLp 2 (E₁ × E₂))
  obtain ⟨K, hK⟩ := hH.2.2.2.2.2 R; exact ⟨K, hK.mono hsub⟩
end StandingAssumptions

section PartialGradients
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- On `WithLp 2 (E₁ × E₂)`, `gradient Q` is `K`-Lipschitz on `S` iff `fderiv ℝ Q` is. -/
theorem lipschitzOnWith_gradient_iff_fderiv [CompleteSpace E₁] [CompleteSpace E₂]
    {Q : WithLp 2 (E₁ × E₂) → ℝ} {K : ℝ≥0} {S : Set (WithLp 2 (E₁ × E₂))} :
    LipschitzOnWith K (gradient Q) S ↔ LipschitzOnWith K (fderiv ℝ Q) S := by
  simp only [lipschitzOnWith_iff_dist_le_mul]
  refine forall₂_congr fun z₁ _ ↦ forall₂_congr fun z₂ _ ↦ ?_
  have hd : dist (gradient Q z₁) (gradient Q z₂) = dist (fderiv ℝ Q z₁) (fderiv ℝ Q z₂) := by
    simp [gradient]
  rw [hd]

/-- Bounded-ball Lipschitz continuity of `fderiv ℝ Q` iff bounded-set Lipschitz `gradient Q`. -/
theorem forall_closedBall_lipschitz_fderiv_iff_forall_isBounded_gradient
    [CompleteSpace E₁] [CompleteSpace E₂] {Q : WithLp 2 (E₁ × E₂) → ℝ} :
    (∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ Q) (Metric.closedBall 0 R)) ↔
      ∀ S : Set (WithLp 2 (E₁ × E₂)), Bornology.IsBounded S →
        ∃ K : ℝ≥0, LipschitzOnWith K (gradient Q) S := by
  refine ⟨fun h S hS ↦ ?_, fun h R ↦ ?_⟩
  · obtain ⟨R, hsub⟩ := hS.subset_closedBall (0 : WithLp 2 (E₁ × E₂))
    obtain ⟨K, hK⟩ := h R; exact ⟨K, (lipschitzOnWith_gradient_iff_fderiv.2 hK).mono hsub⟩
  · obtain ⟨K, hK⟩ := h (Metric.closedBall 0 R) Metric.isBounded_closedBall
    exact ⟨K, lipschitzOnWith_gradient_iff_fderiv.1 hK⟩

/-- The partial Riesz gradient `\nabla_x Q(x, y)` of `Q` at `(x, y)`. -/
noncomputable def gradX [CompleteSpace E₁] (Q : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) : E₁ :=
  (InnerProductSpace.toDual ℝ E₁).symm ((fderiv ℝ Q (WithLp.toLp 2 (x, y))).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
        E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)))
/-- Definitional unfolding of `gradX`. -/
theorem gradX_def [CompleteSpace E₁] (Q : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) :
    gradX Q x y = (InnerProductSpace.toDual ℝ E₁).symm ((fderiv ℝ Q (WithLp.toLp 2 (x, y))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂))) := rfl

/-- The partial Riesz gradient `\nabla_y Q(x, y)` of `Q` at `(x, y)`. -/
noncomputable def gradY [CompleteSpace E₂] (Q : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) : E₂ :=
  (InnerProductSpace.toDual ℝ E₂).symm ((fderiv ℝ Q (WithLp.toLp 2 (x, y))).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
        E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)))
/-- Definitional unfolding of `gradY`. -/
theorem gradY_def [CompleteSpace E₂] (Q : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) :
    gradY Q x y = (InnerProductSpace.toDual ℝ E₂).symm ((fderiv ℝ Q (WithLp.toLp 2 (x, y))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂))) := rfl

/-- Inner product pairing of `gradX Q x y` with any direction `u : E₁`. -/
@[simp, grind =]
theorem inner_gradX [CompleteSpace E₁] (Q : WithLp 2 (E₁ × E₂) → ℝ) (x u : E₁) (y : E₂) :
    ⟪gradX Q x y, u⟫ = fderiv ℝ Q (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (u, 0)) := by
  change InnerProductSpace.toDual ℝ E₁ (gradX Q x y) u = _
  rw [gradX_def, (InnerProductSpace.toDual ℝ E₁).apply_symm_apply]; rfl
/-- Inner product pairing of `gradY Q x y` with any direction `v : E₂`. -/
@[simp, grind =]
theorem inner_gradY [CompleteSpace E₂] (Q : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y v : E₂) :
    ⟪gradY Q x y, v⟫ = fderiv ℝ Q (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (0, v)) := by
  change InnerProductSpace.toDual ℝ E₂ (gradY Q x y) v = _
  rw [gradY_def, (InnerProductSpace.toDual ℝ E₂).apply_symm_apply]; rfl

/-- Full Riesz gradient decomposition `gradient Q (toLp 2 (x, y)) = toLp 2 (gradX, gradY)`. -/
theorem gradient_eq_toLp_gradX_gradY [CompleteSpace E₁] [CompleteSpace E₂]
    (Q : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) :
    gradient Q (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (gradX Q x y, gradY Q x y) := by
  apply (InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))).injective; ext w; rw [toDual_gradient]
  change fderiv ℝ Q (WithLp.toLp 2 (x, y)) w = ⟪WithLp.toLp 2 (gradX Q x y, gradY Q x y), w⟫
  rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_gradX, inner_gradY, ← map_add]
  congr 1; rw [← WithLp.toLp_add]; simp; rfl

/-- Lipschitz bound on `gradX Q` on any set `S` where `fderiv ℝ Q` is `K`-Lipschitz. -/
theorem norm_gradX_sub_le_of_lipschitzOnWith [CompleteSpace E₁] [CompleteSpace E₂]
    {Q : WithLp 2 (E₁ × E₂) → ℝ} {K : ℝ≥0} {S : Set (WithLp 2 (E₁ × E₂))}
    (hLip : LipschitzOnWith K (fderiv ℝ Q) S) {x₁ x₂ : E₁} {y₁ y₂ : E₂}
    (hz₁ : WithLp.toLp 2 (x₁, y₁) ∈ S) (hz₂ : WithLp.toLp 2 (x₂, y₂) ∈ S) :
    ‖gradX Q x₁ y₁ - gradX Q x₂ y₂‖ ≤
      (K : ℝ) * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := by
  have hg := lipschitzOnWith_iff_dist_le_mul.1
    (lipschitzOnWith_gradient_iff_fderiv.2 hLip) _ hz₁ _ hz₂
  rw [dist_eq_norm, dist_eq_norm, gradient_eq_toLp_gradX_gradY, gradient_eq_toLp_gradX_gradY] at hg
  exact (WithLp.norm_fst_le E₁ (WithLp.toLp 2 (gradX Q x₁ y₁, gradY Q x₁ y₁) -
    WithLp.toLp 2 (gradX Q x₂ y₂, gradY Q x₂ y₂))).trans hg

/-- Fréchet derivative of the first-coordinate slice `u ↦ Q (WithLp.toLp 2 (u, y))`. -/
theorem hasFDerivAt_partial_fst [CompleteSpace E₁] {Q : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hQ : DifferentiableAt ℝ Q (WithLp.toLp 2 (x, y))) :
    HasFDerivAt (fun u : E₁ ↦ Q (WithLp.toLp 2 (u, y)))
      (InnerProductSpace.toDual ℝ E₁ (gradX Q x y)) x := by
  let inl₂ : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
        E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)
  have hpt : ∀ u : E₁, inl₂ u + WithLp.toLp 2 (0, y) = WithLp.toLp 2 (u, y) := fun u ↦ by
    change WithLp.toLp 2 (u, (0 : E₂)) + WithLp.toLp 2 (0, y) = _; rw [← WithLp.toLp_add]; simp
  have hQ' : HasFDerivAt Q (fderiv ℝ Q (WithLp.toLp 2 (x, y))) (inl₂ x + WithLp.toLp 2 (0, y)) :=
    (hpt x).symm ▸ hQ.hasFDerivAt
  have hcomp := hQ'.comp x (inl₂.hasFDerivAt.add_const (WithLp.toLp 2 (0, y)))
  have hdual : (fderiv ℝ Q (WithLp.toLp 2 (x, y))).comp inl₂ =
      InnerProductSpace.toDual ℝ E₁ (gradX Q x y) := by
    rw [gradX_def, (InnerProductSpace.toDual ℝ E₁).apply_symm_apply]
  simpa only [Function.comp_def, hpt, hdual] using hcomp

/-- Fréchet derivative of the second-coordinate slice `v ↦ Q (WithLp.toLp 2 (x, v))`. -/
theorem hasFDerivAt_partial_snd [CompleteSpace E₂] {Q : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hQ : DifferentiableAt ℝ Q (WithLp.toLp 2 (x, y))) :
    HasFDerivAt (fun v : E₂ ↦ Q (WithLp.toLp 2 (x, v)))
      (InnerProductSpace.toDual ℝ E₂ (gradY Q x y)) y := by
  let inr₂ : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
        E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)
  have hpt : ∀ v : E₂, WithLp.toLp 2 (x, 0) + inr₂ v = WithLp.toLp 2 (x, v) := fun v ↦ by
    change WithLp.toLp 2 (x, (0 : E₂)) + WithLp.toLp 2 (0, v) = _; rw [← WithLp.toLp_add]; simp
  have hQ' : HasFDerivAt Q (fderiv ℝ Q (WithLp.toLp 2 (x, y))) (WithLp.toLp 2 (x, 0) + inr₂ y) :=
    (hpt y).symm ▸ hQ.hasFDerivAt
  have hcomp := hQ'.comp y (inr₂.hasFDerivAt.const_add (WithLp.toLp 2 (x, 0)))
  have hdual : (fderiv ℝ Q (WithLp.toLp 2 (x, y))).comp inr₂ =
      InnerProductSpace.toDual ℝ E₂ (gradY Q x y) := by
    rw [gradY_def, (InnerProductSpace.toDual ℝ E₂).apply_symm_apply]
  simpa only [Function.comp_def, hpt, hdual] using hcomp
end PartialGradients

/-! ### Proximal Alternating Minimization Algorithm and Basic Properties -/

section ProximalAMDefs
variable {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
  {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}

/-- A pair of sequences `(x, y)` is generated by the *proximal alternating minimization algorithm*
for `structuredCost f Q g` with stepsizes `(lam, mu)`. -/
def IsProximalAMSeq (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal)
    (lam mu : ℕ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (u, y k)) +
        (((1 / (2 * lam k)) * ‖u - x k‖ ^ 2 : ℝ) : EReal)) Set.univ (x (k + 1)) ∧
    IsMinOn (fun v : E₂ ↦ structuredCost f Q g (WithLp.toLp 2 (x (k + 1), v)) +
        (((1 / (2 * mu k)) * ‖v - y k‖ ^ 2 : ℝ) : EReal)) Set.univ (y (k + 1))
/-- Definitional unfolding of `IsProximalAMSeq`. -/
theorem isProximalAMSeq_def (f : E₁ → EReal) (Q : WithLp 2 (E₁ × E₂) → ℝ) (g : E₂ → EReal)
    (lam mu : ℕ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) :
    IsProximalAMSeq f Q g lam mu x y = (∀ k : ℕ,
      IsMinOn (fun u : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (u, y k)) +
          (((1 / (2 * lam k)) * ‖u - x k‖ ^ 2 : ℝ) : EReal)) Set.univ (x (k + 1)) ∧
      IsMinOn (fun v : E₂ ↦ structuredCost f Q g (WithLp.toLp 2 (x (k + 1), v)) +
          (((1 / (2 * mu k)) * ‖v - y k‖ ^ 2 : ℝ) : EReal)) Set.univ (y (k + 1))) := rfl
/-- Logical characterization of `IsProximalAMSeq`. -/
@[simp, grind =]
theorem isProximalAMSeq_iff :
    IsProximalAMSeq f Q g lam mu x y ↔ ∀ k : ℕ,
      IsMinOn (fun u : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (u, y k)) +
          (((1 / (2 * lam k)) * ‖u - x k‖ ^ 2 : ℝ) : EReal)) Set.univ (x (k + 1)) ∧
      IsMinOn (fun v : E₂ ↦ structuredCost f Q g (WithLp.toLp 2 (x (k + 1), v)) +
          (((1 / (2 * mu k)) * ‖v - y k‖ ^ 2 : ℝ) : EReal)) Set.univ (y (k + 1)) := Iff.rfl

/-- **Extended-real sufficient decrease** for proximal alternating minimization at every step `k`.
-/
theorem proximalAM_sufficient_decrease_ereal (hseq : IsProximalAMSeq f Q g lam mu x y) (k : ℕ) :
    structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1))) +
        (((1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 +
            (1 / (2 * mu k)) * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      structuredCost f Q g (WithLp.toLp 2 (x k, y k)) := by
  have hx := isMinOn_univ_iff.1 (hseq k).1 (x k); have hy := isMinOn_univ_iff.1 (hseq k).2 (y k)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, EReal.coe_zero, add_zero] at hx hy
  have hsum := (add_le_add_left hy (((1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal)).trans
    hx
  rwa [ereal_add_coe_add_coe, add_comm ((1 / (2 * mu k)) * ‖y (k + 1) - y k‖ ^ 2)] at hsum

/-- Euclidean step-norm lower bound on the proximal alternating quadratic penalty. -/
theorem div_two_mul_norm_sub_sq_le_proximalAM_penalty {k : ℕ}
    (hlam_pos : 0 < lam k) (hlam_lt : lam k < r_plus)
    (hmu_pos : 0 < mu k) (hmu_lt : mu k < r_plus) :
    (1 / (2 * r_plus)) *
        ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ ^ 2 ≤
      (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 / (2 * mu k)) * ‖y (k + 1) - y k‖ ^ 2 := by
  have hc1 : 1 / (2 * r_plus) ≤ 1 / (2 * lam k) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc2 : 1 / (2 * r_plus) ≤ 1 / (2 * mu k) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))

/-- Extended-real cost sequence `k ↦ L(x k, y k)` is antitone when stepsizes are nonnegative. -/
theorem antitone_structuredCost_proximalAM (hlam : ∀ k, 0 ≤ lam k) (hmu : ∀ k, 0 ≤ mu k)
    (hseq : IsProximalAMSeq f Q g lam mu x y) :
    Antitone (fun k : ℕ ↦ structuredCost f Q g (WithLp.toLp 2 (x k, y k))) :=
  antitone_nat_of_succ_le fun k ↦ (le_add_of_nonneg_right (EReal.coe_nonneg.2
    (by have := hlam k; have := hmu k; positivity))).trans
      (proximalAM_sufficient_decrease_ereal hseq k)

/-- Finiteness of intermediate and full proximal alternating iterates for every `k : ℕ`. -/
theorem structuredCost_proximalAM_ne_top
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) (k : ℕ) :
    structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y k)) ≠ ⊤ ∧
      structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1))) ≠ ⊤ := by
  induction k with
  | zero =>
    obtain ⟨u₀, hu₀⟩ := hH1.2.1.exists_ne_top; rw [← hy₀] at hu₀
    have hx0 := isMinOn_univ_iff.1 (hseq 0).1 u₀; have hy0 := isMinOn_univ_iff.1 (hseq 0).2 (y 0)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, EReal.coe_zero, add_zero] at hy0
    have hmid : structuredCost f Q g (WithLp.toLp 2 (x 1, y 0)) ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe, top_le_iff] at hx0
      exact EReal.add_ne_top hu₀ (EReal.coe_ne_top _) hx0
    exact ⟨hmid, fun htop ↦ hmid (by rwa [htop, EReal.top_add_coe, top_le_iff] at hy0)⟩
  | succ k ih =>
    have hx := isMinOn_univ_iff.1 (hseq (k + 1)).1 (x (k + 1))
    have hy := isMinOn_univ_iff.1 (hseq (k + 1)).2 (y (k + 1))
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, EReal.coe_zero, add_zero] at hx hy
    have hmid : structuredCost f Q g (WithLp.toLp 2 (x (k + 2), y (k + 1))) ≠ ⊤ := fun htop ↦
      ih.2 (by rwa [htop, EReal.top_add_coe, top_le_iff] at hx)
    exact ⟨hmid, fun htop ↦ hmid (by rwa [htop, EReal.top_add_coe, top_le_iff] at hy)⟩

/-- For every `k ≥ 1`, `structuredCost f Q g (WithLp.toLp 2 (x k, y k)) ≠ ⊤`. -/
theorem structuredCost_proximalAM_ne_top_of_pos
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) {k : ℕ} (hk : 1 ≤ k) :
    structuredCost f Q g (WithLp.toLp 2 (x k, y k)) ≠ ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (structuredCost_proximalAM_ne_top hH1 hy₀ hseq m).2
end ProximalAMDefs

section ProximalAMDescent

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
  {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}

private lemma exists_prox_step {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {α : ℝ} (hα : 0 < α) (hbot : ∀ z, φ z ≠ ⊥) (hex : ∃ z₀, φ z₀ ≠ ⊤)
    (hlsc : LowerSemicontinuous φ) (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ φ z) (x : E) :
    ∃ z : E, φ z ≠ ⊤ ∧
      IsMinOn (fun u : E ↦ φ u + (((1 / (2 * α)) * ‖u - x‖ ^ 2 : ℝ) : EReal)) Set.univ z := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal α := Real.toNNReal_pos.2 hα
  obtain ⟨z, hz⟩ :=
    PaperLib.Optimization.nonempty_moreauYosidaResolvent_of_bddBelow hτ hbot hex hlsc hbdd x
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn] at hz
  have hpen : ∀ u : E, ((edist x u ^ 2 / (2 * Real.toNNReal α) : ℝ≥0∞) : EReal) =
      (((1 / (2 * α)) * ‖u - x‖ ^ 2 : ℝ) : EReal) := fun u ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, Real.coe_toNNReal α hα.le, dist_eq_norm,
      norm_sub_rev]
    congr 1; ring
  have hmin : IsMinOn (fun u : E ↦ φ u + (((1 / (2 * α)) * ‖u - x‖ ^ 2 : ℝ) : EReal))
      Set.univ z := isMinOn_univ_iff.2 fun u ↦ by simpa only [hpen] using isMinOn_univ_iff.1 hz u
  obtain ⟨z₀, hz₀⟩ := hex; refine ⟨z, fun htop ↦ ?_, hmin⟩
  have hle := isMinOn_univ_iff.1 hmin z₀
  rw [htop, EReal.top_add_coe, top_le_iff] at hle
  exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hle

/-- **Existence of proximal alternating minimization sequences** in finite dimensions. -/
theorem exists_isProximalAMSeq [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu) (x₀ : E₁) :
    ∃ x : ℕ → E₁, ∃ y : ℕ → E₂,
      x 0 = x₀ ∧ y 0 = y₀ ∧ IsProximalAMSeq f Q g lam mu x y := by
  classical
  rcases hH1.1 with ⟨m, hm⟩
  have hlsc_L : LowerSemicontinuous (structuredCost f Q g) :=
    lowerSemicontinuous_structuredCost hH.1.ne_bot hH.2.2.1.ne_bot hH.2.1
      hH.2.2.2.2.1.continuous hH.2.2.2.1
  have hstep : ∀ (k : ℕ) (xk : E₁) (yk : E₂), g yk ≠ ⊤ →
      ∃ (xk1 : E₁) (yk1 : E₂), g yk1 ≠ ⊤ ∧
        IsMinOn (fun u : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (u, yk)) +
            (((1 / (2 * lam k)) * ‖u - xk‖ ^ 2 : ℝ) : EReal)) Set.univ xk1 ∧
        IsMinOn (fun v : E₂ ↦ structuredCost f Q g (WithLp.toLp 2 (xk1, v)) +
            (((1 / (2 * mu k)) * ‖v - yk‖ ^ 2 : ℝ) : EReal)) Set.univ yk1 := by
    intro k xk yk hgyk
    obtain ⟨u₀, hu₀⟩ := hH.1.exists_ne_top
    have hinl : Continuous (fun u : E₁ ↦ WithLp.toLp 2 (u, yk)) :=
      (WithLp.prod_continuous_toLp 2 E₁ E₂).comp (continuous_id.prodMk continuous_const)
    obtain ⟨xk1, hxk1_top, hxk1_min⟩ := exists_prox_step (hH1.2.2.1.trans (hH1.2.2.2.2 k).1.1)
      (fun u ↦ structuredCost_ne_bot (Q := Q) (z := WithLp.toLp 2 (u, yk))
        (hH.1.ne_bot u) (hH.2.2.1.ne_bot yk))
      ⟨u₀, (structuredCost_ne_top_iff (Q := Q) (z := WithLp.toLp 2 (u₀, yk))
        (hH.1.ne_bot u₀) (hH.2.2.1.ne_bot yk)).2 ⟨hu₀, hgyk⟩⟩
      (hlsc_L.comp hinl) ⟨m, fun u ↦ hm (WithLp.toLp 2 (u, yk))⟩ xk
    have hinr : Continuous (fun v : E₂ ↦ WithLp.toLp 2 (xk1, v)) :=
      (WithLp.prod_continuous_toLp 2 E₁ E₂).comp (continuous_const.prodMk continuous_id)
    obtain ⟨yk1, hyk1_top, hyk1_min⟩ := exists_prox_step (hH1.2.2.1.trans (hH1.2.2.2.2 k).2.1)
      (fun v ↦ structuredCost_ne_bot (Q := Q) (z := WithLp.toLp 2 (xk1, v))
        (hH.1.ne_bot xk1) (hH.2.2.1.ne_bot v))
      ⟨yk, hxk1_top⟩ (hlsc_L.comp hinr) ⟨m, fun v ↦ hm (WithLp.toLp 2 (xk1, v))⟩ yk
    exact ⟨xk1, yk1, ((structuredCost_ne_top_iff (Q := Q) (z := WithLp.toLp 2 (xk1, yk1))
      (hH.1.ne_bot xk1) (hH.2.2.1.ne_bot yk1)).1 hyk1_top).2, hxk1_min, hyk1_min⟩
  let seq : ℕ → { p : E₁ × E₂ // g p.2 ≠ ⊤ } := fun k ↦
    Nat.rec ⟨(x₀, y₀), hH1.g_ne_top hH⟩ (fun n prev ↦
      let hex := hstep n prev.1.1 prev.1.2 prev.2
      ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec.1⟩) k
  refine ⟨fun k ↦ (seq k).1.1, fun k ↦ (seq k).1.2, rfl, rfl, fun k ↦ ?_⟩
  let hex := hstep k (seq k).1.1 (seq k).1.2 (seq k).2
  exact ⟨hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2⟩

/-- Real-valued sufficient decrease at any step `k` where `L(x k, y k) ≠ ⊤`. -/
theorem proximalAM_sufficient_decrease_of_ne_top
    (hH : HasStandingAssumptions f Q g) (hseq : IsProximalAMSeq f Q g lam mu x y) {k : ℕ}
    (htop : structuredCost f Q g (WithLp.toLp 2 (x k, y k)) ≠ ⊤) :
    (structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal +
        (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 / (2 * mu k)) * ‖y (k + 1) - y k‖ ^ 2 ≤
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal := by
  have hdec := proximalAM_sufficient_decrease_ereal hseq k
  have hbot_k : structuredCost f Q g (WithLp.toLp 2 (x k, y k)) ≠ ⊥ :=
    structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
  have hbot_k1 : structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1))) ≠ ⊥ :=
    structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
  have htop_k1 : structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1))) ≠ ⊤ := fun ht ↦
    htop (by rwa [ht, EReal.top_add_coe, top_le_iff] at hdec)
  rw [← EReal.coe_toReal htop_k1 hbot_k1, ← EReal.coe_toReal htop hbot_k,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hdec
  linarith

/-- **Real-valued sufficient decrease** for all `k ≥ 1`. -/
theorem proximalAM_sufficient_decrease (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) {k : ℕ} (hk : 1 ≤ k) :
    (structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal +
        (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 / (2 * mu k)) * ‖y (k + 1) - y k‖ ^ 2 ≤
      (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal :=
  proximalAM_sufficient_decrease_of_ne_top hH hseq
    (structuredCost_proximalAM_ne_top_of_pos hH1 hy₀ hseq hk)

/-- The shifted real-valued cost sequence `k ↦ (L(x (k + 1), y (k + 1))).toReal` is antitone. -/
theorem antitone_structuredCost_toReal_succ (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) :
    Antitone (fun k : ℕ ↦
      (structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := proximalAM_sufficient_decrease hH hH1 hy₀ hseq (Nat.le_add_left 1 k)
  have hlam : 0 < lam (k + 1) := hH1.2.2.1.trans (hH1.2.2.2.2 (k + 1)).1.1
  have hmu : 0 < mu (k + 1) := hH1.2.2.1.trans (hH1.2.2.2.2 (k + 1)).2.1
  have hnn : 0 ≤ (1 / (2 * lam (k + 1))) * ‖x (k + 2) - x (k + 1)‖ ^ 2 +
      (1 / (2 * mu (k + 1))) * ‖y (k + 2) - y (k + 1)‖ ^ 2 := by positivity
  linarith

/-- **Square-summability of step lengths**:
`∑_{k=0}^∞ (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) < ∞`. -/
theorem summable_norm_sub_sq_proximalAM (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) := by
  rcases hH1.1 with ⟨m, hm⟩
  let e : ℕ → ℝ := fun j ↦ (structuredCost f Q g (WithLp.toLp 2 (x (j + 1), y (j + 1)))).toReal
  have hm_le : ∀ j, m ≤ e j := fun j ↦ by
    have hle := hm (WithLp.toLp 2 (x (j + 1), y (j + 1)))
    have htop := (structuredCost_proximalAM_ne_top hH1 hy₀ hseq j).2
    have hbot : structuredCost f Q g (WithLp.toLp 2 (x (j + 1), y (j + 1))) ≠ ⊥ :=
      structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
    rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
  have hr_pos : 0 < r_plus := hH1.2.2.1.trans hH1.2.2.2.1
  have hstep : ∀ j, ‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2 ≤
      2 * r_plus * (e j - e (j + 1)) := fun j ↦ by
    have hdec := proximalAM_sufficient_decrease hH hH1 hy₀ hseq (Nat.le_add_left 1 j)
    have hpen := div_two_mul_norm_sub_sq_le_proximalAM_penalty (x := x) (y := y)
      (hH1.2.2.1.trans (hH1.2.2.2.2 (j + 1)).1.1) (hH1.2.2.2.2 (j + 1)).1.2
      (hH1.2.2.1.trans (hH1.2.2.2.2 (j + 1)).2.1) (hH1.2.2.2.2 (j + 1)).2.2
    rw [WithLp.prod_norm_sq_eq_of_L2] at hpen
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd] at hpen
    have h1 : (1 / (2 * r_plus)) *
        (‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2) ≤ e j - e (j + 1) := by
      dsimp only [e]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * r_plus by positivity)
    have hcancel : (2 * r_plus) * ((1 / (2 * r_plus)) *
        (‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2)) =
        ‖x (j + 2) - x (j + 1)‖ ^ 2 + ‖y (j + 2) - y (j + 1)‖ ^ 2 := by field_simp [hr_pos.ne']
    linarith
  have hsum_shift : Summable (fun j : ℕ ↦
      ‖x (j + 1 + 1) - x (j + 1)‖ ^ 2 + ‖y (j + 1 + 1) - y (j + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (c := 2 * r_plus * (e 0 - m)) (fun _ ↦ by positivity) fun N ↦ ?_
    have htel : ∑ j ∈ Finset.range N, (e j - e (j + 1)) = e 0 - e N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    exact (Finset.sum_le_sum fun j _ ↦ hstep j).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (htel ▸ mul_le_mul_of_nonneg_left (by linarith [hm_le N]) (by positivity)))
  exact (summable_nat_add_iff 1).1 hsum_shift

/-- Vanishing Euclidean step norm `‖z (k + 1) - z k‖ → 0` for proximal alternating minimization. -/
theorem tendsto_norm_sub_proximalAM (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (summable_norm_sub_sq_proximalAM hH hH1 hy₀ hseq).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ (WithLp.prod_norm_eq_of_L2
    (WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k))).symm

/-- **Vanishing sum of block step norms** `‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ → 0`. -/
theorem tendsto_norm_sub_add_proximalAM (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) :
    Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
  have hz := tendsto_norm_sub_proximalAM hH hH1 hy₀ hseq
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) (by simpa using hz.const_mul 2)
  have h1 : ‖x (k + 1) - x k‖ ≤
      ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ :=
    WithLp.norm_fst_le E₁ (WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k))
  have h2 : ‖y (k + 1) - y k‖ ≤
      ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ :=
    WithLp.norm_snd_le E₁ (WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k))
  linarith

/-- Vanishing Euclidean distance `dist (z (k + 1)) (z k) → 0`. -/
theorem tendsto_dist_proximalAM (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) :
    Tendsto (fun k : ℕ ↦
      dist (WithLp.toLp 2 (x (k + 1), y (k + 1))) (WithLp.toLp 2 (x k, y k))) atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using tendsto_norm_sub_proximalAM hH hH1 hy₀ hseq
end ProximalAMDescent

/-! ### Limiting Subgradient Pair, Relative Error, and Subsequence Stationarity -/

section SubgradAndStationarity
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  {f : E₁ → EReal} {Q : WithLp 2 (E₁ × E₂) → ℝ} {g : E₂ → EReal}
  {y₀ : E₂} {r_minus r_plus : ℝ} {lam mu : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}

/-- Subgradient pair `(x^*_{k+1}, y^*_{k+1}) ∈ WithLp 2 (E₁ × E₂)` at `(x (k + 1), y (k + 1))`. -/
noncomputable def proximalAMSubgradPair [CompleteSpace E₁]
    (Q : WithLp 2 (E₁ × E₂) → ℝ) (lam mu : ℕ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) (k : ℕ) :
    WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (gradX Q (x (k + 1)) (y (k + 1)) - gradX Q (x (k + 1)) (y k) -
    (1 / lam k) • (x (k + 1) - x k), -((1 / mu k) • (y (k + 1) - y k)))
/-- Definitional unfolding of `proximalAMSubgradPair`. -/
theorem proximalAMSubgradPair_def [CompleteSpace E₁]
    (Q : WithLp 2 (E₁ × E₂) → ℝ) (lam mu : ℕ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) (k : ℕ) :
    proximalAMSubgradPair Q lam mu x y k = WithLp.toLp 2
      (gradX Q (x (k + 1)) (y (k + 1)) - gradX Q (x (k + 1)) (y k) -
        (1 / lam k) • (x (k + 1) - x k), -((1 / mu k) • (y (k + 1) - y k))) := rfl
/-- First coordinate of `proximalAMSubgradPair`. -/
@[simp, grind =]
theorem proximalAMSubgradPair_fst [CompleteSpace E₁]
    (Q : WithLp 2 (E₁ × E₂) → ℝ) (lam mu : ℕ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) (k : ℕ) :
    (proximalAMSubgradPair Q lam mu x y k).fst = gradX Q (x (k + 1)) (y (k + 1)) -
      gradX Q (x (k + 1)) (y k) - (1 / lam k) • (x (k + 1) - x k) := rfl
/-- Second coordinate of `proximalAMSubgradPair`. -/
@[simp, grind =]
theorem proximalAMSubgradPair_snd [CompleteSpace E₁]
    (Q : WithLp 2 (E₁ × E₂) → ℝ) (lam mu : ℕ → ℝ) (x : ℕ → E₁) (y : ℕ → E₂) (k : ℕ) :
    (proximalAMSubgradPair Q lam mu x y k).snd = -((1 / mu k) • (y (k + 1) - y k)) := rfl

private lemma hasFDerivAt_prox_quad {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (α : ℝ) (c u : F) :
    HasFDerivAt (fun z : F ↦ (1 / (2 * α)) * ‖z - c‖ ^ 2)
      (InnerProductSpace.toDual ℝ F ((1 / α) • (u - c))) u := by
  have hsq : HasFDerivAt (fun z : F ↦ ‖z - c‖ ^ 2) ((2 : ℕ) • innerSL ℝ (u - c)) u := by
    simpa [Function.comp_def] using
      (hasStrictFDerivAt_norm_sq (u - c)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const c)
  convert hsq.const_mul (1 / (2 * α)) using 1
  ext v; simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- **Fréchet subdifferential inclusion** for `proximalAMSubgradPair` at `(x (k + 1), y (k + 1))`.
-/
theorem toDual_proximalAMSubgradPair_mem_frechetSubdiff [CompleteSpace E₁] [CompleteSpace E₂]
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) (k : ℕ) :
    InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂)) (proximalAMSubgradPair Q lam mu x y k) ∈
      VariationalAnalysis.frechetSubdiff (structuredCost f Q g)
        (WithLp.toLp 2 (x (k + 1), y (k + 1))) := by
  have hfin := structuredCost_proximalAM_ne_top hH1 hy₀ hseq k
  have hf_k1_top : f (x (k + 1)) ≠ ⊤ := ((structuredCost_ne_top_iff (Q := Q)
    (z := WithLp.toLp 2 (x (k + 1), y k)) (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hfin.1).1
  have hg_k_top : g (y k) ≠ ⊤ := ((structuredCost_ne_top_iff (Q := Q)
    (z := WithLp.toLp 2 (x (k + 1), y k)) (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hfin.1).2
  have hg_k1_top : g (y (k + 1)) ≠ ⊤ := ((structuredCost_ne_top_iff (Q := Q)
    (z := WithLp.toLp 2 (x (k + 1), y (k + 1))) (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hfin.2).2
  have hQ_diff : Differentiable ℝ Q := hH.2.2.2.2.1.differentiable one_ne_zero
  let q₁ : E₁ → ℝ := fun u ↦ Q (WithLp.toLp 2 (u, y k)) + (g (y k)).toReal +
    (1 / (2 * lam k)) * ‖u - x k‖ ^ 2
  have hobj₁ : (fun u : E₁ ↦ structuredCost f Q g (WithLp.toLp 2 (u, y k)) +
      (((1 / (2 * lam k)) * ‖u - x k‖ ^ 2 : ℝ) : EReal)) = fun u ↦ f u + (q₁ u : EReal) := by
    ext u; dsimp only [structuredCost, WithLp.toLp_fst, WithLp.toLp_snd, q₁]
    conv_lhs => rw [← EReal.coe_toReal hg_k_top (hH.2.2.1.ne_bot (y k))]
    rw [ereal_add_coe_add_coe, ereal_add_coe_add_coe]; congr 1; congr 1; ring
  have h0₁ := VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
    (f := fun u : E₁ ↦ f u + (q₁ u : EReal)) (x := x (k + 1))
    (EReal.add_ne_bot_iff.2 ⟨hH.1.ne_bot _, EReal.coe_ne_bot _⟩)
    (EReal.add_ne_top hf_k1_top (EReal.coe_ne_top _))
    ((hobj₁ ▸ (hseq k).1).isLocalMin Filter.univ_mem)
  have hq₁_deriv := ((hasFDerivAt_partial_fst
    (hQ_diff (WithLp.toLp 2 (x (k + 1), y k)))).add_const (g (y k)).toReal).add
      (hasFDerivAt_prox_quad (lam k) (x k) (x (k + 1)))
  have hsub₁ := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq₁_deriv).1 h0₁
  let q₂ : E₂ → ℝ := fun v ↦ (f (x (k + 1))).toReal + Q (WithLp.toLp 2 (x (k + 1), v)) +
    (1 / (2 * mu k)) * ‖v - y k‖ ^ 2
  have hobj₂ : (fun v : E₂ ↦ structuredCost f Q g (WithLp.toLp 2 (x (k + 1), v)) +
      (((1 / (2 * mu k)) * ‖v - y k‖ ^ 2 : ℝ) : EReal)) = fun v ↦ g v + (q₂ v : EReal) := by
    ext v; dsimp only [structuredCost, WithLp.toLp_fst, WithLp.toLp_snd, q₂]
    conv_lhs => rw [← EReal.coe_toReal hf_k1_top (hH.1.ne_bot (x (k + 1)))]
    rw [← EReal.coe_add,
      add_comm (((f (x (k + 1))).toReal + Q (WithLp.toLp 2 (x (k + 1), v)) : ℝ) : EReal) (g v),
      ereal_add_coe_add_coe]
  have h0₂ := VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
    (f := fun v : E₂ ↦ g v + (q₂ v : EReal)) (x := y (k + 1))
    (EReal.add_ne_bot_iff.2 ⟨hH.2.2.1.ne_bot _, EReal.coe_ne_bot _⟩)
    (EReal.add_ne_top hg_k1_top (EReal.coe_ne_top _))
    ((hobj₂ ▸ (hseq k).2).isLocalMin Filter.univ_mem)
  have hq₂_deriv := ((hasFDerivAt_partial_snd
    (hQ_diff (WithLp.toLp 2 (x (k + 1), y (k + 1))))).const_add (f (x (k + 1))).toReal).add
      (hasFDerivAt_prox_quad (mu k) (y k) (y (k + 1)))
  have hsub₂ := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq₂_deriv).1 h0₂
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have he : e (WithLp.toLp 2 (x (k + 1), y (k + 1))) = (x (k + 1), y (k + 1)) := rfl
  have hlp := (VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv e
    (x := WithLp.toLp 2 (x (k + 1), y (k + 1)))).2
      (he ▸ VariationalAnalysis.mem_frechetSubdiff_add_prod hsub₁ hsub₂)
  let ζ := InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂)) (proximalAMSubgradPair Q lam mu x y k)
  have hζ_sub : ζ - fderiv ℝ Q (WithLp.toLp 2 (x (k + 1), y (k + 1))) =
      (((0 - (InnerProductSpace.toDual ℝ E₁ (gradX Q (x (k + 1)) (y k)) +
          InnerProductSpace.toDual ℝ E₁ ((1 / lam k) • (x (k + 1) - x k)))).comp (.fst ℝ E₁ E₂)) +
        ((0 - (InnerProductSpace.toDual ℝ E₂ (gradY Q (x (k + 1)) (y (k + 1))) +
          InnerProductSpace.toDual ℝ E₂ ((1 / mu k) • (y (k + 1) - y k)))).comp
            (.snd ℝ E₁ E₂))).comp (e : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂) := by
    ext w
    have hw_split : fderiv ℝ Q (WithLp.toLp 2 (x (k + 1), y (k + 1))) w =
        fderiv ℝ Q (WithLp.toLp 2 (x (k + 1), y (k + 1))) (WithLp.toLp 2 (w.fst, 0)) +
          fderiv ℝ Q (WithLp.toLp 2 (x (k + 1), y (k + 1))) (WithLp.toLp 2 (0, w.snd)) := by
      rw [← map_add]; congr 1; rw [← WithLp.toLp_add]; simp; rfl
    change ⟪proximalAMSubgradPair Q lam mu x y k, w⟫ -
        fderiv ℝ Q (WithLp.toLp 2 (x (k + 1), y (k + 1))) w =
      (0 - (⟪gradX Q (x (k + 1)) (y k), w.fst⟫ + ⟪(1 / lam k) • (x (k + 1) - x k), w.fst⟫)) +
      (0 - (⟪gradY Q (x (k + 1)) (y (k + 1)), w.snd⟫ + ⟪(1 / mu k) • (y (k + 1) - y k), w.snd⟫))
    rw [WithLp.prod_inner_apply]
    change ⟪(proximalAMSubgradPair Q lam mu x y k).fst, w.fst⟫ +
        ⟪(proximalAMSubgradPair Q lam mu x y k).snd, w.snd⟫ -
        fderiv ℝ Q (WithLp.toLp 2 (x (k + 1), y (k + 1))) w = _
    rw [proximalAMSubgradPair_fst, proximalAMSubgradPair_snd, inner_sub_left, inner_sub_left,
      inner_neg_left, inner_gradX, inner_gradX, inner_gradY, hw_split]; ring
  have hsum_L : (fun z : WithLp 2 (E₁ × E₂) ↦ ((fun p : E₁ × E₂ ↦ f p.1 + g p.2) ∘ e) z +
      (Q z : EReal)) = structuredCost f Q g := by
    ext z; exact (ereal_add_coe_add_eq (hH.1.ne_bot z.fst) (hH.2.2.1.ne_bot z.snd) (Q z)).symm
  have hfull := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (f := (fun p : E₁ × E₂ ↦ f p.1 + g p.2) ∘ e) (ξ := ζ)
    (hQ_diff (WithLp.toLp 2 (x (k + 1), y (k + 1)))).hasFDerivAt).2 (hζ_sub.symm ▸ hlp)
  rwa [hsum_L] at hfull

/-- **Limiting subdifferential inclusion** for `proximalAMSubgradPair` at `(x (k + 1), y (k + 1))`.
-/
theorem toDual_proximalAMSubgradPair_mem_limitingSubdiff [CompleteSpace E₁] [CompleteSpace E₂]
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) (k : ℕ) :
    InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂)) (proximalAMSubgradPair Q lam mu x y k) ∈
      VariationalAnalysis.limitingSubdiff (structuredCost f Q g)
        (WithLp.toLp 2 (x (k + 1), y (k + 1))) :=
  VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
    (toDual_proximalAMSubgradPair_mem_frechetSubdiff hH hH1 hy₀ hseq k)

/-- **Relative-error norm bound** on `proximalAMSubgradPair` on a Lipschitz set `S`. -/
theorem norm_proximalAMSubgradPair_le_of_lipschitzOnWith [CompleteSpace E₁] [CompleteSpace E₂]
    {K : ℝ≥0} {S : Set (WithLp 2 (E₁ × E₂))} {k : ℕ}
    (hLip : LipschitzOnWith K (fderiv ℝ Q) S)
    (hz₁ : WithLp.toLp 2 (x (k + 1), y (k + 1)) ∈ S) (hz₂ : WithLp.toLp 2 (x (k + 1), y k) ∈ S)
    (hr : 0 < r_minus) (hlam : r_minus ≤ lam k) (hmu : r_minus ≤ mu k) :
    ‖proximalAMSubgradPair Q lam mu x y k‖ ≤
      ((K : ℝ) + 1 / r_minus) *
        ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ := by
  let d := WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)
  let w₁ : WithLp 2 (E₁ × E₂) :=
    WithLp.toLp 2 (gradX Q (x (k + 1)) (y (k + 1)) - gradX Q (x (k + 1)) (y k), 0)
  let w₂ : WithLp 2 (E₁ × E₂) :=
    WithLp.toLp 2 ((1 / lam k) • (x (k + 1) - x k), (1 / mu k) • (y (k + 1) - y k))
  have hsplit : proximalAMSubgradPair Q lam mu x y k = w₁ - w₂ := by
    dsimp only [proximalAMSubgradPair, w₁, w₂]; rw [← WithLp.toLp_sub]; simp [sub_eq_add_neg]
  have hw₁ : ‖w₁‖ ≤ (K : ℝ) * ‖d‖ := by
    rw [WithLp.norm_toLp_fst]
    have hg := norm_gradX_sub_le_of_lipschitzOnWith hLip hz₁ hz₂
    have heq : WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x (k + 1), y k) =
        WithLp.toLp 2 (0, y (k + 1) - y k) := by rw [← WithLp.toLp_sub]; simp
    rw [heq, WithLp.norm_toLp_snd] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le E₁ d) K.coe_nonneg)
  have hlam_pos : 0 < lam k := hr.trans_le hlam; have hmu_pos : 0 < mu k := hr.trans_le hmu
  have hc₁ : 1 / lam k ≤ 1 / r_minus := one_div_le_one_div_of_le hr hlam
  have hc₂ : 1 / mu k ≤ 1 / r_minus := one_div_le_one_div_of_le hr hmu
  have hw₂_sq : ‖w₂‖ ^ 2 ≤ ((1 / r_minus) * ‖d‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.2 hlam_pos.le),
      Real.norm_of_nonneg (one_div_nonneg.2 hmu_pos.le),
      mul_pow, mul_pow, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    simp only [d, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc₁ 2) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc₂ 2) (sq_nonneg _))
  have hw₂ : ‖w₂‖ ≤ (1 / r_minus) * ‖d‖ := by
    have hnn : 0 ≤ (1 / r_minus) * ‖d‖ := by positivity
    nlinarith [norm_nonneg w₂]
  rw [hsplit]; exact (norm_sub_le w₁ w₂).trans ((add_le_add hw₁ hw₂).trans_eq (add_mul _ _ _).symm)

/-- Relative-error bound on closed balls when `‖z (k + 1)‖ ≤ R` and `‖z k‖ ≤ R`. -/
theorem norm_proximalAMSubgradPair_le_of_norm_le [CompleteSpace E₁] [CompleteSpace E₂]
    {K : ℝ≥0} {R : ℝ} {k : ℕ}
    (hLip : LipschitzOnWith K (fderiv ℝ Q) (Metric.closedBall 0 (2 * max R 0)))
    (hz₁ : ‖WithLp.toLp 2 (x (k + 1), y (k + 1))‖ ≤ R) (hz₀ : ‖WithLp.toLp 2 (x k, y k)‖ ≤ R)
    (hr : 0 < r_minus) (hlam : r_minus ≤ lam k) (hmu : r_minus ≤ mu k) :
    ‖proximalAMSubgradPair Q lam mu x y k‖ ≤
      ((K : ℝ) + 1 / r_minus) *
        ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (x k, y k)‖ := by
  have hmem₁ : WithLp.toLp 2 (x (k + 1), y (k + 1)) ∈ Metric.closedBall 0 (2 * max R 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0, le_max_right R 0]
  have hmem₂ : WithLp.toLp 2 (x (k + 1), y k) ∈ Metric.closedBall 0 (2 * max R 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx1 : ‖x (k + 1)‖ ≤ R :=
      (WithLp.norm_fst_le E₁ (WithLp.toLp 2 (x (k + 1), y (k + 1)))).trans hz₁
    have hy0 : ‖y k‖ ≤ R := (WithLp.norm_snd_le E₁ (WithLp.toLp 2 (x k, y k))).trans hz₀
    have hsplit : WithLp.toLp 2 (x (k + 1), y k) =
        WithLp.toLp 2 (x (k + 1), (0 : E₂)) + WithLp.toLp 2 ((0 : E₁), y k) := by
      rw [← WithLp.toLp_add]; simp
    rw [hsplit]
    have htri := norm_add_le (WithLp.toLp 2 (x (k + 1), (0 : E₂))) (WithLp.toLp 2 ((0 : E₁), y k))
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] at htri; linarith [le_max_left R 0]
  exact norm_proximalAMSubgradPair_le_of_lipschitzOnWith hLip hmem₁ hmem₂ hr hlam hmu

/-- **Asymptotic vanishing of `proximalAMSubgradPair` along any bounded subsequence**. -/
theorem tendsto_proximalAMSubgradPair_subseq [CompleteSpace E₁] [CompleteSpace E₂]
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hbdd : Bornology.IsBounded (Set.range fun j ↦ WithLp.toLp 2 (x (m j + 1), y (m j + 1)))) :
    Tendsto (fun j ↦ proximalAMSubgradPair Q lam mu x y (m j)) atTop (𝓝 0) := by
  have hstep_lim : Tendsto (fun j ↦
      ‖WithLp.toLp 2 (x (m j + 1), y (m j + 1)) - WithLp.toLp 2 (x (m j), y (m j))‖)
      atTop (𝓝 0) := (tendsto_norm_sub_proximalAM hH hH1 hy₀ hseq).comp hm
  obtain ⟨R₁, hR₁⟩ := hbdd.subset_closedBall (0 : WithLp 2 (E₁ × E₂))
  obtain ⟨R₂, hR₂⟩ := (isBounded_range_of_tendsto_atTop hstep_lim).subset_closedBall (0 : ℝ)
  let R : ℝ := max R₁ 0 + max R₂ 0; obtain ⟨K, hK⟩ := hH.2.2.2.2.2 (2 * max R 0)
  have hz₁_le : ∀ j, ‖WithLp.toLp 2 (x (m j + 1), y (m j + 1))‖ ≤ R := fun j ↦ by
    have hmem := hR₁ (Set.mem_range_self j); rw [Metric.mem_closedBall, dist_zero_right] at hmem
    dsimp only [R]; linarith [le_max_left R₁ 0, le_max_right R₂ 0]
  have hz₀_le : ∀ j, ‖WithLp.toLp 2 (x (m j), y (m j))‖ ≤ R := fun j ↦ by
    have hmem := hR₂ (Set.mem_range_self j)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    have htri := norm_sub_norm_le (WithLp.toLp 2 (x (m j), y (m j)))
      (WithLp.toLp 2 (x (m j + 1), y (m j + 1)))
    rw [norm_sub_rev] at htri; have h1 := hR₁ (Set.mem_range_self j)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    dsimp only [R]; linarith [le_max_left R₁ 0, le_max_left R₂ 0]
  have hlim0 : Tendsto (fun j ↦ ((K : ℝ) + 1 / r_minus) *
      ‖WithLp.toLp 2 (x (m j + 1), y (m j + 1)) - WithLp.toLp 2 (x (m j), y (m j))‖)
      atTop (𝓝 0) := by simpa only [mul_zero] using hstep_lim.const_mul ((K : ℝ) + 1 / r_minus)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦
    norm_proximalAMSubgradPair_le_of_norm_le hK (hz₁_le j) (hz₀_le j)
      hH1.2.2.1 (hH1.2.2.2.2 (m j)).1.1.le (hH1.2.2.2.2 (m j)).2.1.le) hlim0

/-- **Bounded-subsequence asymptotic stationarity**: along any index map `σ : ℕ → ℕ` with
`Tendsto σ atTop atTop` and bounded iterates, `Metric.infDist 0 (limitingSubdiff L (z (σ j))) → 0`.
-/
theorem tendsto_infDist_limitingSubdiff_subseq [CompleteSpace E₁] [CompleteSpace E₂]
    (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop)
    (hbdd : Bornology.IsBounded (Set.range fun j ↦ WithLp.toLp 2 (x (σ j), y (σ j)))) :
    Tendsto (fun j ↦ Metric.infDist (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (structuredCost f Q g)
        (WithLp.toLp 2 (x (σ j), y (σ j))))) atTop (𝓝 0) := by
  obtain ⟨hm, hm_eq⟩ := sub_one_tendsto_and_eq hσ
  have hbdd_m : Bornology.IsBounded
      (Set.range fun j ↦ WithLp.toLp 2 (x (σ j - 1 + 1), y (σ j - 1 + 1))) := by
    refine (Bornology.isBounded_singleton (x := WithLp.toLp 2 (x 1, y 1)).union hbdd).subset ?_
    rintro _ ⟨j, rfl⟩; rcases Nat.eq_zero_or_pos (σ j) with h0 | hpos
    · exact Or.inl (by simp [h0])
    · exact Or.inr ⟨j, by dsimp only; rw [Nat.sub_add_cancel hpos]⟩
  have hp := tendsto_zero_iff_norm_tendsto_zero.1
    (tendsto_proximalAMSubgradPair_subseq hH hH1 hy₀ hseq hm hbdd_m)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_ hp
  filter_upwards [hm_eq] with j hj
  have hmem := toDual_proximalAMSubgradPair_mem_limitingSubdiff hH hH1 hy₀ hseq (σ j - 1)
  rw [hj] at hmem
  exact (Metric.infDist_le_dist_of_mem hmem).trans_eq
    (by rw [dist_zero_left, LinearIsometryEquiv.norm_map])

private lemma ereal_min_step_toReal_le {a b : EReal} {p q : ℝ}
    (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤)
    (hle : a + (p : EReal) ≤ b + (q : EReal)) : a.toReal + p ≤ b.toReal + q := by
  rwa [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

/-- **Subsequence value continuity, M-stationarity, and full-sequence value convergence**. -/
theorem proximalAM_clusterPt_stationarity_and_tendsto_toReal [CompleteSpace E₁] [CompleteSpace E₂]
    {zStar : WithLp 2 (E₁ × E₂)} (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop)
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (x (σ j), y (σ j))) atTop (𝓝 zStar)) :
    structuredCost f Q g zStar ≠ ⊤ ∧
      (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (structuredCost f Q g) zStar ∧
      Tendsto (fun j ↦ (structuredCost f Q g (WithLp.toLp 2 (x (σ j), y (σ j)))).toReal)
        atTop (𝓝 (structuredCost f Q g zStar).toReal) ∧
      Tendsto (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        atTop (𝓝 (structuredCost f Q g zStar).toReal) := by
  let m : ℕ → ℕ := fun j ↦ σ j - 1; obtain ⟨hm_top, hm_eq⟩ := sub_one_tendsto_and_eq hσ
  have hm_lim : Tendsto (fun j ↦ WithLp.toLp 2 (x (m j + 1), y (m j + 1))) atTop (𝓝 zStar) :=
    hlim.congr' (hm_eq.mono fun j hj ↦ by dsimp only [m]; rw [hj])
  have hQ_cont : Continuous Q := hH.2.2.2.2.1.continuous
  have hlsc_L : LowerSemicontinuous (structuredCost f Q g) :=
    lowerSemicontinuous_structuredCost hH.1.ne_bot hH.2.2.1.ne_bot hH.2.1 hQ_cont hH.2.2.2.1
  let e : ℕ → ℝ := fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x (k + 1), y (k + 1)))).toReal
  have he_anti : Antitone e := antitone_structuredCost_toReal_succ hH hH1 hy₀ hseq
  have hz_bot : structuredCost f Q g zStar ≠ ⊥ :=
    structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
  have hz_top : structuredCost f Q g zStar ≠ ⊤ := fun htop ↦ by
    obtain ⟨j, hj⟩ :=
      (hm_lim.eventually (hlsc_L zStar _ (htop ▸ EReal.coe_lt_top (e 0 + 1)))).exists
    have hfin := (structuredCost_proximalAM_ne_top hH1 hy₀ hseq (m j)).2
    have hbot : structuredCost f Q g (WithLp.toLp 2 (x (m j + 1), y (m j + 1))) ≠ ⊥ :=
      structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
    have hj' : ((e 0 + 1 : ℝ) : EReal) <
        structuredCost f Q g (WithLp.toLp 2 (x (m j + 1), y (m j + 1))) := hj
    rw [← EReal.coe_toReal hfin hbot, EReal.coe_lt_coe_iff] at hj'
    linarith [he_anti (Nat.zero_le (m j))]
  have hfx_star := ((structuredCost_ne_top_iff (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hz_top).1
  have hgy_star := ((structuredCost_ne_top_iff (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hz_top).2
  have hx_m1 : Tendsto (fun j ↦ x (m j + 1)) atTop (𝓝 zStar.fst) :=
    ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).tendsto zStar).comp hm_lim
  have hstep_z : Tendsto (fun j ↦
      WithLp.toLp 2 (x (m j + 1), y (m j + 1)) - WithLp.toLp 2 (x (m j), y (m j))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 ((tendsto_norm_sub_proximalAM hH hH1 hy₀ hseq).comp hm_top)
  have hm0_lim : Tendsto (fun j ↦ WithLp.toLp 2 (x (m j), y (m j))) atTop (𝓝 zStar) := by
    simpa [sub_zero] using hm_lim.sub hstep_z
  have hx_m0 : Tendsto (fun j ↦ x (m j)) atTop (𝓝 zStar.fst) :=
    ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).tendsto zStar).comp hm0_lim
  have hy_m0 : Tendsto (fun j ↦ y (m j)) atTop (𝓝 zStar.snd) :=
    ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).tendsto zStar).comp hm0_lim
  have hr_pos : 0 < r_minus := hH1.2.2.1
  let upper : ℕ → ℝ := fun j ↦ (structuredCost f Q g zStar).toReal +
    (Q (WithLp.toLp 2 (zStar.fst, y (m j))) - Q (WithLp.toLp 2 (x (m j + 1), y (m j))) +
      Q (WithLp.toLp 2 (x (m j + 1), zStar.snd)) - Q zStar) +
    (1 / (2 * r_minus)) * ‖zStar.fst - x (m j)‖ ^ 2 +
    (1 / (2 * r_minus)) * ‖zStar.snd - y (m j)‖ ^ 2
  have he_le_upper : ∀ j, e (m j) ≤ upper j := fun j ↦ by
    have hfin := structuredCost_proximalAM_ne_top hH1 hy₀ hseq (m j)
    have hf_j1 : f (x (m j + 1)) ≠ ⊤ := ((structuredCost_ne_top_iff (Q := Q)
      (z := WithLp.toLp 2 (x (m j + 1), y (m j))) (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hfin.1).1
    have hg_j : g (y (m j)) ≠ ⊤ := ((structuredCost_ne_top_iff (Q := Q)
      (z := WithLp.toLp 2 (x (m j + 1), y (m j))) (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).1 hfin.1).2
    have hg_j1 : g (y (m j + 1)) ≠ ⊤ := ((structuredCost_ne_top_iff (Q := Q)
      (z := WithLp.toLp 2 (x (m j + 1), y (m j + 1))) (hH.1.ne_bot _)
        (hH.2.2.1.ne_bot _)).1 hfin.2).2
    have hlam_ge : r_minus ≤ lam (m j) := (hH1.2.2.2.2 (m j)).1.1.le
    have hmu_ge : r_minus ≤ mu (m j) := (hH1.2.2.2.2 (m j)).2.1.le
    have hlam_pos : 0 < lam (m j) := hr_pos.trans_le hlam_ge
    have hmu_pos : 0 < mu (m j) := hr_pos.trans_le hmu_ge
    have hx_opt := ereal_min_step_toReal_le
      (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)) hfin.1
      (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _))
      ((structuredCost_ne_top_iff (Q := Q) (z := WithLp.toLp 2 (zStar.fst, y (m j)))
        (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).2 ⟨hfx_star, hg_j⟩)
      (isMinOn_univ_iff.1 (hseq (m j)).1 zStar.fst)
    have hy_opt := ereal_min_step_toReal_le
      (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)) hfin.2
      (structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _))
      ((structuredCost_ne_top_iff (Q := Q) (z := WithLp.toLp 2 (x (m j + 1), zStar.snd))
        (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)).2 ⟨hf_j1, hgy_star⟩)
      (isMinOn_univ_iff.1 (hseq (m j)).2 zStar.snd)
    rw [structuredCost_toReal (Q := Q) (z := WithLp.toLp 2 (x (m j + 1), y (m j)))
        (hH.1.ne_bot _) hf_j1 (hH.2.2.1.ne_bot _) hg_j,
      structuredCost_toReal (Q := Q) (z := WithLp.toLp 2 (zStar.fst, y (m j)))
        (hH.1.ne_bot _) hfx_star (hH.2.2.1.ne_bot _) hg_j] at hx_opt
    rw [structuredCost_toReal (Q := Q) (z := WithLp.toLp 2 (x (m j + 1), y (m j + 1)))
        (hH.1.ne_bot _) hf_j1 (hH.2.2.1.ne_bot _) hg_j1,
      structuredCost_toReal (Q := Q) (z := WithLp.toLp 2 (x (m j + 1), zStar.snd))
        (hH.1.ne_bot _) hf_j1 (hH.2.2.1.ne_bot _) hgy_star] at hy_opt
    have hc_lam : (1 / (2 * lam (m j))) * ‖zStar.fst - x (m j)‖ ^ 2 ≤
        (1 / (2 * r_minus)) * ‖zStar.fst - x (m j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by linarith)) (sq_nonneg _)
    have hc_mu : (1 / (2 * mu (m j))) * ‖zStar.snd - y (m j)‖ ^ 2 ≤
        (1 / (2 * r_minus)) * ‖zStar.snd - y (m j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by linarith)) (sq_nonneg _)
    have he_eq := structuredCost_toReal (Q := Q) (z := WithLp.toLp 2 (x (m j + 1), y (m j + 1)))
      (hH.1.ne_bot _) hf_j1 (hH.2.2.1.ne_bot _) hg_j1
    have hz_eq := structuredCost_toReal (Q := Q) (z := zStar)
      (hH.1.ne_bot _) hfx_star (hH.2.2.1.ne_bot _) hgy_star
    dsimp only [e, upper, WithLp.toLp_fst, WithLp.toLp_snd] at hx_opt hy_opt he_eq hz_eq ⊢
    rw [he_eq, hz_eq]
    have hnn₁ : 0 ≤ (1 / (2 * lam (m j))) * ‖x (m j + 1) - x (m j)‖ ^ 2 := by positivity
    have hnn₂ : 0 ≤ (1 / (2 * mu (m j))) * ‖y (m j + 1) - y (m j)‖ ^ 2 := by positivity
    linarith
  have htoLp_lim : ∀ {u : ℕ → E₁} {v : ℕ → E₂},
      Tendsto u atTop (𝓝 zStar.fst) → Tendsto v atTop (𝓝 zStar.snd) →
      Tendsto (fun j ↦ Q (WithLp.toLp 2 (u j, v j))) atTop (𝓝 (Q zStar)) := fun {u v} hu hv ↦ by
    have hz_eta : WithLp.toLp 2 (zStar.fst, zStar.snd) = zStar := rfl
    exact (hQ_cont.tendsto zStar).comp (hz_eta ▸
      ((WithLp.prod_continuous_toLp 2 E₁ E₂).tendsto _).comp (hu.prodMk_nhds hv))
  have hupper_lim : Tendsto upper atTop (𝓝 (structuredCost f Q g zStar).toReal) := by
    have hnx : Tendsto (fun j ↦ (1 / (2 * r_minus)) * ‖zStar.fst - x (m j)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := zStar.fst)).sub hx_m0).norm.pow 2).const_mul
        (1 / (2 * r_minus))
    have hny : Tendsto (fun j ↦ (1 / (2 * r_minus)) * ‖zStar.snd - y (m j)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := zStar.snd)).sub hy_m0).norm.pow 2).const_mul
        (1 / (2 * r_minus))
    have hbr := (((htoLp_lim tendsto_const_nhds hy_m0).sub (htoLp_lim hx_m1 hy_m0)).add
      (htoLp_lim hx_m1 tendsto_const_nhds)).sub (tendsto_const_nhds (x := Q zStar))
    simpa [upper] using
      (((tendsto_const_nhds (x := (structuredCost f Q g zStar).toReal)).add hbr).add hnx).add hny
  have he_m_lim : Tendsto (fun j ↦ e (m j)) atTop (𝓝 (structuredCost f Q g zStar).toReal) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha_ereal : (a : EReal) < structuredCost f Q g zStar := by
        rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_lt_coe_iff]; exact ha
      filter_upwards [hm_lim.eventually (hlsc_L zStar _ ha_ereal)] with j hj
      have hfin := (structuredCost_proximalAM_ne_top hH1 hy₀ hseq (m j)).2
      have hbot : structuredCost f Q g (WithLp.toLp 2 (x (m j + 1), y (m j + 1))) ≠ ⊥ :=
        structuredCost_ne_bot (hH.1.ne_bot _) (hH.2.2.1.ne_bot _)
      have hj' : (a : EReal) < structuredCost f Q g (WithLp.toLp 2 (x (m j + 1), y (m j + 1))) := hj
      rwa [← EReal.coe_toReal hfin hbot, EReal.coe_lt_coe_iff] at hj'
    · filter_upwards [(tendsto_order.1 hupper_lim).2 b hb] with j hj
      exact (he_le_upper j).trans_lt hj
  have he_σ_lim : Tendsto (fun j ↦
      (structuredCost f Q g (WithLp.toLp 2 (x (σ j), y (σ j)))).toReal)
      atTop (𝓝 (structuredCost f Q g zStar).toReal) :=
    he_m_lim.congr' (hm_eq.mono fun j hj ↦ by dsimp only [e, m]; rw [hj])
  have hc_le_e : ∀ k, (structuredCost f Q g zStar).toReal ≤ e k := fun k ↦
    le_of_tendsto he_m_lim ((hm_top.eventually (eventually_ge_atTop k)).mono fun _ hj ↦ he_anti hj)
  have he_full_lim : Tendsto e atTop (𝓝 (structuredCost f Q g zStar).toReal) := by
    have hconv := tendsto_atTop_ciInf he_anti ⟨_, by rintro _ ⟨k, rfl⟩; exact hc_le_e k⟩
    rwa [tendsto_nhds_unique (hconv.comp hm_top) he_m_lim] at hconv
  have hsub_zero : Tendsto (fun j ↦ InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))
      (proximalAMSubgradPair Q lam mu x y (m j))) atTop (𝓝 0) := by
    have hc := ((InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))).continuous.tendsto 0).comp
      (tendsto_proximalAMSubgradPair_subseq hH hH1 hy₀ hseq hm_top
        (isBounded_range_of_tendsto_atTop hm_lim))
    rw [map_zero] at hc; exact hc.congr fun _ ↦ rfl
  exact ⟨hz_top, VariationalAnalysis.mem_limitingSubdiff_of_tendsto hz_bot hz_top
      (fun j ↦ toDual_proximalAMSubgradPair_mem_limitingSubdiff hH hH1 hy₀ hseq (m j))
      hm_lim he_m_lim hsub_zero,
    he_σ_lim, (tendsto_add_atTop_iff_nat 1).1 he_full_lim⟩

/-- **Full-sequence stationarity, value convergence, and lower bound** when `(x k, y k) → zStar`.
-/
theorem proximalAM_tendsto_stationarity_and_toReal [CompleteSpace E₁] [CompleteSpace E₂]
    {zStar : WithLp 2 (E₁ × E₂)} (hH : HasStandingAssumptions f Q g)
    (hH1 : HasInitialStepAssumptions f Q g y₀ r_minus r_plus lam mu)
    (hy₀ : y 0 = y₀) (hseq : IsProximalAMSeq f Q g lam mu x y)
    (hlim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, y k)) atTop (𝓝 zStar)) :
    structuredCost f Q g zStar ≠ ⊤ ∧
      (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (structuredCost f Q g) zStar ∧
      Tendsto (fun k ↦ (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal)
        atTop (𝓝 (structuredCost f Q g zStar).toReal) ∧
      ∀ k ≥ 1, (structuredCost f Q g zStar).toReal ≤
        (structuredCost f Q g (WithLp.toLp 2 (x k, y k))).toReal := by
  obtain ⟨htop, h0, _, hval⟩ :=
    proximalAM_clusterPt_stationarity_and_tendsto_toReal hH hH1 hy₀ hseq tendsto_id hlim
  refine ⟨htop, h0, hval, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have he_anti := antitone_structuredCost_toReal_succ hH hH1 hy₀ hseq
  exact le_of_tendsto (hval.comp (tendsto_add_atTop_nat 1))
    ((eventually_ge_atTop m).mono fun _ hj ↦ he_anti hj)

end SubgradAndStationarity

/-! ### Basic, Exponent, and Lower-Exponent PLK Conditions -/

section PLKConditions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → EReal} {xBar : E} {q : ℝ}

/-- The *(basic) Polyak–Łojasiewicz–Kurdyka (`PLK`) condition* at `xBar`. -/
def HasBasicPLKAt (h : E → EReal) (xBar : E) : Prop :=
  VariationalAnalysis.HasLocalSubdiffKLAt h xBar
/-- Definitional unfolding of `HasBasicPLKAt`. -/
theorem hasBasicPLKAt_def (h : E → EReal) (xBar : E) :
    HasBasicPLKAt h xBar = VariationalAnalysis.HasLocalSubdiffKLAt h xBar := rfl
/-- Logical characterization of `HasBasicPLKAt`. -/
@[simp, grind =]
theorem hasBasicPLKAt_iff :
    HasBasicPLKAt h xBar ↔ VariationalAnalysis.HasLocalSubdiffKLAt h xBar := Iff.rfl

private lemma forall_limitingSubdiff_iff_nonempty_infDist {x : E} {c : ℝ} (hc : 0 ≤ c) :
    (∀ ξ ∈ VariationalAnalysis.limitingSubdiff h x, 1 ≤ c * ‖ξ‖) ↔
      ((VariationalAnalysis.limitingSubdiff h x).Nonempty →
        1 ≤ c * Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff h x)) := by
  by_cases hne : (VariationalAnalysis.limitingSubdiff h x).Nonempty
  · simp only [hne, true_implies]
    exact VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne hc
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- **Closed-interval `C¹` and `Metric.infDist` characterization of `HasBasicPLKAt`**. -/
theorem hasBasicPLKAt_iff_exists_Icc_contDiffOn :
    HasBasicPLKAt h xBar ↔ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ φ : ℝ → ℝ,
        φ 0 = 0 ∧ (∀ t ∈ Set.Icc 0 η, 0 ≤ φ t) ∧
        ContinuousOn φ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) φ ∧
        ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧ (∀ s ∈ Set.Ioo 0 η, 0 < deriv φ s) ∧
        ∀ x ∈ U, h x ≠ ⊥ → h x ≠ ⊤ →
          (h x).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + η) →
          (VariationalAnalysis.limitingSubdiff h x).Nonempty →
          1 ≤ deriv φ ((h x).toReal - (h xBar).toReal) *
            Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff h x) := by
  constructor
  · rintro ⟨hbot, htop, U, hU, η, ψ, hψ, hkl⟩
    have hlt2 : η / 2 < η := half_lt_self hψ.eta_pos
    have hsub_Icc : Set.Icc 0 (η / 2) ⊆ Set.Ico 0 η := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hlt2⟩
    have hsub_Ioo : Set.Ioo 0 (η / 2) ⊆ Set.Ioo 0 η := fun t ht ↦ ⟨ht.1, ht.2.trans hlt2⟩
    refine ⟨hbot, htop, U, hU, η / 2, half_pos hψ.eta_pos, ψ, hψ.map_zero,
      fun t ht ↦ hψ.nonneg (hsub_Icc ht), hψ.continuousOn.mono hsub_Icc,
      hψ.concaveOn.subset hsub_Icc (convex_Icc 0 (η / 2)),
      (VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hψ).mono hsub_Ioo,
      fun s hs ↦ hψ.deriv_pos (hsub_Ioo hs), fun x hx hxbot hxtop hxval hne ↦ ?_⟩
    have hxval_full : (h x).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + η) :=
      ⟨hxval.1, by linarith [hxval.2, hlt2]⟩
    have hs_mem : (h x).toReal - (h xBar).toReal ∈ Set.Ioo 0 η :=
      ⟨sub_pos.2 hxval_full.1, by linarith [hxval_full.2]⟩
    exact (forall_limitingSubdiff_iff_nonempty_infDist (hψ.deriv_pos hs_mem).le).1
      (hkl x hx hxbot hxtop hxval_full) hne
  · rintro ⟨hbot, htop, U, hU, η, hη, φ, hφ0, _, hcont, hconc, hcd, hpos, hkl⟩
    have hdes : TauCeti.IsDesingularizingOn η φ := ⟨hη, hφ0, hcont.mono Ico_subset_Icc_self,
      hconc.subset Ico_subset_Icc_self (convex_Ico 0 η), fun r hr ↦
        ⟨((hcd.differentiableOn one_ne_zero) r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2),
          hpos r hr⟩⟩
    refine ⟨hbot, htop, U, hU, η, φ, hdes, fun x hx hxbot hxtop hxval ↦ ?_⟩
    have hs_mem : (h x).toReal - (h xBar).toReal ∈ Set.Ioo 0 η :=
      ⟨sub_pos.2 hxval.1, by linarith [hxval.2]⟩
    exact (forall_limitingSubdiff_iff_nonempty_infDist (hpos _ hs_mem).le).2
      (hkl x hx hxbot hxtop hxval)

private lemma isDesingularizingOn_mul_rpow {η M : ℝ} (hη : 0 < η) (hM : 0 < M)
    (hq : q ∈ Set.Ico 0 1) : TauCeti.IsDesingularizingOn η (fun t ↦ M * t ^ (1 - q)) := by
  have hp_pos : 0 < 1 - q := sub_pos.2 hq.2
  refine ⟨hη, by simp [Real.zero_rpow hp_pos.ne'],
    continuousOn_const.mul (Real.continuous_rpow_const hp_pos.le).continuousOn,
    ((Real.concaveOn_rpow hp_pos.le (by linarith [hq.1])).smul hM.le).subset
      Ico_subset_Ici_self (convex_Ico 0 η), fun r hr ↦ ?_⟩
  have hd := (Real.hasDerivAt_rpow_const (x := r) (p := 1 - q) (Or.inl hr.1.ne')).const_mul M
  exact ⟨hd.differentiableAt,
    hd.deriv.symm ▸ mul_pos hM (mul_pos hp_pos (Real.rpow_pos_of_pos hr.1 _))⟩

private lemma deriv_mul_rpow_of_pos {M r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ ↦ M * t ^ (1 - q)) r = M * (1 - q) * r ^ (-q) := by
  have hd := (Real.hasDerivAt_rpow_const (x := r) (p := 1 - q) (Or.inl hr.ne')).const_mul M
  rw [hd.deriv, show 1 - q - 1 = -q by ring, mul_assoc]

/-- The *exponent Polyak–Łojasiewicz–Kurdyka (`PLK`) condition* at `xBar` with exponent `q ∈ [0, 1)`
and power desingularizing function `t ↦ M * t ^ (1 - q)`. -/
def HasExponentPLKAt (h : E → EReal) (xBar : E) (q : ℝ) : Prop :=
  q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
    ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ M > (0 : ℝ),
      VariationalAnalysis.SatisfiesSubdiffKLOn h U (h xBar).toReal η (fun t ↦ M * t ^ (1 - q))
/-- Definitional unfolding of `HasExponentPLKAt`. -/
theorem hasExponentPLKAt_def (h : E → EReal) (xBar : E) (q : ℝ) :
    HasExponentPLKAt h xBar q = (q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ M > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn h U (h xBar).toReal η
          (fun t ↦ M * t ^ (1 - q))) := rfl
/-- Logical characterization of `HasExponentPLKAt`. -/
@[simp, grind =]
theorem hasExponentPLKAt_iff :
    HasExponentPLKAt h xBar q ↔ q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ M > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn h U (h xBar).toReal η
          (fun t ↦ M * t ^ (1 - q)) := Iff.rfl

/-- Every functional satisfying `HasExponentPLKAt h xBar q` satisfies `HasBasicPLKAt h xBar`. -/
theorem HasExponentPLKAt.hasBasicPLKAt (hplk : HasExponentPLKAt h xBar q) : HasBasicPLKAt h xBar :=
  let ⟨_, hbot, htop, U, hU, η, _, M, _, hsat⟩ := hplk
  ⟨hbot, htop, U, hU, η, fun t ↦ M * t ^ (1 - q), hsat⟩

/-- Equivalence of `HasExponentPLKAt` with `TauCeti.lojasiewiczProfile (M * (1 - q)) q`. -/
theorem hasExponentPLKAt_iff_lojasiewiczProfile :
    HasExponentPLKAt h xBar q ↔ q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ M > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn h U (h xBar).toReal η
          (TauCeti.lojasiewiczProfile (M * (1 - q)) q) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hq, hbot, htop, U, hU, η, hη, M, hM, _, hkl⟩
    refine ⟨hq, hbot, htop, U, hU, η, hη, M, hM,
      TauCeti.isDesingularizingOn_lojasiewiczProfile hη (mul_pos hM (sub_pos.2 hq.2)) hq,
      fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    rw [TauCeti.deriv_lojasiewiczProfile hq.2 (sub_pos.2 hxval.1),
      ← deriv_mul_rpow_of_pos (sub_pos.2 hxval.1)]
    exact hkl x hx hxbot hxtop hxval ξ hξ
  · rintro ⟨hq, hbot, htop, U, hU, η, hη, M, hM, _, hkl⟩
    refine ⟨hq, hbot, htop, U, hU, η, hη, M, hM, isDesingularizingOn_mul_rpow hη hM hq,
      fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    rw [deriv_mul_rpow_of_pos (sub_pos.2 hxval.1),
      ← TauCeti.deriv_lojasiewiczProfile hq.2 (sub_pos.2 hxval.1)]
    exact hkl x hx hxbot hxtop hxval ξ hξ

/-- Explicit negative-exponent characterization of `HasExponentPLKAt` over `limitingSubdiff h x`. -/
theorem hasExponentPLKAt_iff_forall_limitingSubdiff :
    HasExponentPLKAt h xBar q ↔ q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ M > (0 : ℝ),
        ∀ x ∈ U, h x ≠ ⊥ → h x ≠ ⊤ →
          (h x).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + η) →
          ∀ ξ ∈ VariationalAnalysis.limitingSubdiff h x,
            1 ≤ M * (1 - q) * ((h x).toReal - (h xBar).toReal) ^ (-q) * ‖ξ‖ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hq, hbot, htop, U, hU, η, hη, M, hM, _, hkl⟩
    refine ⟨hq, hbot, htop, U, hU, η, hη, M, hM, fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    rw [← deriv_mul_rpow_of_pos (sub_pos.2 hxval.1)]; exact hkl x hx hxbot hxtop hxval ξ hξ
  · rintro ⟨hq, hbot, htop, U, hU, η, hη, M, hM, hkl⟩
    refine ⟨hq, hbot, htop, U, hU, η, hη, M, hM, isDesingularizingOn_mul_rpow hη hM hq,
      fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    rw [deriv_mul_rpow_of_pos (sub_pos.2 hxval.1)]; exact hkl x hx hxbot hxtop hxval ξ hξ

/-- Guarded `Metric.infDist` characterization of `HasExponentPLKAt`. -/
theorem hasExponentPLKAt_iff_infDist :
    HasExponentPLKAt h xBar q ↔ q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ M > (0 : ℝ),
        ∀ x ∈ U, h x ≠ ⊥ → h x ≠ ⊤ →
          (h x).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + η) →
          (VariationalAnalysis.limitingSubdiff h x).Nonempty →
          1 ≤ M * (1 - q) * ((h x).toReal - (h xBar).toReal) ^ (-q) *
            Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff h x) := by
  rw [hasExponentPLKAt_iff_forall_limitingSubdiff]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun U ↦ and_congr_right fun _ ↦ exists_congr fun η ↦
      and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun hM ↦
        forall₂_congr fun x _ ↦ forall₃_congr fun _ _ hxval ↦
          forall_limitingSubdiff_iff_nonempty_infDist (mul_nonneg
            (mul_nonneg hM.le (sub_nonneg.2 hq.2.le)) (Real.rpow_nonneg (sub_pos.2 hxval.1).le _))

/-- Positive-exponent Łojasiewicz subgradient lower-bound characterization of `HasExponentPLKAt`. -/
theorem hasExponentPLKAt_iff_exists_rpow_le_norm :
    HasExponentPLKAt h xBar q ↔ q ∈ Set.Ico 0 1 ∧ h xBar ≠ ⊥ ∧ h xBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xBar, ∃ η > (0 : ℝ), ∃ b > (0 : ℝ),
        ∀ x ∈ U, h x ≠ ⊥ → h x ≠ ⊤ →
          (h x).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + η) →
          ∀ ξ ∈ VariationalAnalysis.limitingSubdiff h x,
            b * ((h x).toReal - (h xBar).toReal) ^ q ≤ ‖ξ‖ := by
  rw [hasExponentPLKAt_iff_forall_limitingSubdiff]; constructor
  · rintro ⟨hq, hbot, htop, U, hU, η, hη, M, hM, hkl⟩
    have hp : 0 < 1 - q := sub_pos.2 hq.2; have hc : 0 < M * (1 - q) := mul_pos hM hp
    refine ⟨hq, hbot, htop, U, hU, η, hη, (M * (1 - q))⁻¹, inv_pos.2 hc,
      fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    set t : ℝ := (h x).toReal - (h xBar).toReal
    have ht_pos : 0 < t := sub_pos.2 hxval.1
    have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
    have h1 := hkl x hx hxbot hxtop hxval ξ hξ; rw [Real.rpow_neg ht_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hc) htq_pos).le
    have hlhs : (M * (1 - q))⁻¹ * t ^ q * (M * (1 - q) * (t ^ q)⁻¹ * ‖ξ‖) = ‖ξ‖ := by
      field_simp [hM.ne', hp.ne', htq_pos.ne']
    linarith
  · rintro ⟨hq, hbot, htop, U, hU, η, hη, b, hb, hkl⟩
    have hp : 0 < 1 - q := sub_pos.2 hq.2
    refine ⟨hq, hbot, htop, U, hU, η, hη, (b * (1 - q))⁻¹, inv_pos.2 (mul_pos hb hp),
      fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
    set t : ℝ := (h x).toReal - (h xBar).toReal
    have ht_pos : 0 < t := sub_pos.2 hxval.1
    have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
    rw [Real.rpow_neg ht_pos.le]; have h1 := hkl x hx hxbot hxtop hxval ξ hξ
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hb) (inv_pos.2 htq_pos)).le
    have hlhs : (b * (1 - q))⁻¹ * (1 - q) * (t ^ q)⁻¹ * ‖ξ‖ = b⁻¹ * (t ^ q)⁻¹ * ‖ξ‖ := by
      field_simp [hb.ne', hp.ne']
    have hrhs : b⁻¹ * (t ^ q)⁻¹ * (b * t ^ q) = 1 := by field_simp [hb.ne', htq_pos.ne']
    linarith

/-- For `0 < q`, `HasExponentPLKAt h xBar q` iff `VariationalAnalysis.HasSubdiffLojasiewiczAt`. -/
theorem hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt (hq : 0 < q) :
    HasExponentPLKAt h xBar q ↔ VariationalAnalysis.HasSubdiffLojasiewiczAt h xBar q := by
  rw [hasExponentPLKAt_iff_exists_rpow_le_norm,
    VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ ⟨hq, h.2⟩, fun h ↦ ⟨hq.le, h.2⟩⟩

/-- **Exponent monotonicity**: if `HasExponentPLKAt h xBar q₁` holds and `q₁ ≤ q₂ < 1`, then
`HasExponentPLKAt h xBar q₂` also holds. -/
theorem HasExponentPLKAt.mono_exponent {q₁ q₂ : ℝ}
    (hplk : HasExponentPLKAt h xBar q₁) (hle : q₁ ≤ q₂) (hlt : q₂ < 1) :
    HasExponentPLKAt h xBar q₂ := by
  rw [hasExponentPLKAt_iff_exists_rpow_le_norm] at hplk ⊢
  rcases hplk with ⟨hq₁, hbot, htop, U, hU, η, hη, b, hb, hkl⟩
  refine ⟨⟨hq₁.1.trans hle, hlt⟩, hbot, htop, U, hU, min η 1, lt_min hη zero_lt_one, b, hb,
    fun x hx hxbot hxtop hxval ξ hξ ↦ ?_⟩
  set t : ℝ := (h x).toReal - (h xBar).toReal; have ht_pos : 0 < t := sub_pos.2 hxval.1
  have ht_le1 : t ≤ 1 := by linarith [hxval.2, min_le_right η 1]
  have hxval' : (h x).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + η) :=
    ⟨hxval.1, by linarith [hxval.2, min_le_left η 1]⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hle)
    hb.le).trans (hkl x hx hxbot hxtop hxval' ξ hξ)

/-- **Automatic exponent PLK at noncritical points** where `0 ∉ limitingSubdiff h xBar`. -/
theorem hasExponentPLKAt_of_zero_notMem_limitingSubdiff (hbot : h xBar ≠ ⊥) (htop : h xBar ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ VariationalAnalysis.limitingSubdiff h xBar)
    (hq : q ∈ Set.Ico 0 1) : HasExponentPLKAt h xBar q := by
  have hzero_exp : HasExponentPLKAt h xBar 0 := by
    rw [hasExponentPLKAt_iff_exists_rpow_le_norm]
    refine ⟨⟨le_rfl, zero_lt_one⟩, hbot, htop, ?_⟩; by_contra! hfail
    have hex (n : ℕ) : ∃ y ξ, y ∈ Metric.ball xBar (1 / ((n : ℝ) + 1)) ∧
        (h y).toReal ∈ Set.Ioo (h xBar).toReal ((h xBar).toReal + 1 / ((n : ℝ) + 1)) ∧
        ξ ∈ VariationalAnalysis.limitingSubdiff h y ∧ ‖ξ‖ < 1 / ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, hy_ball, _, _, hy_val, ξ, hξ, hnorm⟩ :=
        hfail (Metric.ball xBar (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds xBar hn) _ hn _ hn
      rw [Real.rpow_zero, mul_one] at hnorm; exact ⟨y, ξ, hy_ball, hy_val, hξ, hnorm⟩
    choose u ξ hu_ball hval hξ_mem hξ_norm using hex
    have hinv_le : ∀ {K n : ℕ}, K ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := fun hKn ↦ by
      gcongr
    have hu : Tendsto u atTop (𝓝 xBar) := Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      exact ⟨K, fun n hn ↦ (hu_ball n).trans_le ((hinv_le hn).trans hK.le)⟩
    have hh : Tendsto (fun n ↦ (h (u n)).toReal) atTop (𝓝 (h xBar).toReal) :=
      Metric.tendsto_atTop.2 fun ε hε ↦ by
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε; refine ⟨K, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hval n).1)]
        have hlt : (h (u n)).toReal - (h xBar).toReal < 1 / ((n : ℝ) + 1) := by
          linarith [(hval n).2]
        exact hlt.trans_le ((hinv_le hn).trans hK.le)
    have hξ_lim : Tendsto ξ atTop (𝓝 (0 : E →L[ℝ] ℝ)) := Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε; refine ⟨K, fun n hn ↦ ?_⟩
      rw [dist_zero_right]; exact (hξ_norm n).trans_le ((hinv_le hn).trans hK.le)
    exact h0 (VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop hξ_mem hu hh hξ_lim)
  exact hzero_exp.mono_exponent hq.1 hq.2

/-- The *PLK condition with lower exponents* `q ∈ (0, 1 / 2)` at `xBar`. -/
def HasLowerExponentPLKAt (h : E → EReal) (xBar : E) (q : ℝ) : Prop :=
  q ∈ Set.Ioo 0 (1 / 2) ∧ HasExponentPLKAt h xBar q
/-- Definitional unfolding of `HasLowerExponentPLKAt`. -/
theorem hasLowerExponentPLKAt_def (h : E → EReal) (xBar : E) (q : ℝ) :
    HasLowerExponentPLKAt h xBar q = (q ∈ Set.Ioo 0 (1 / 2) ∧ HasExponentPLKAt h xBar q) := rfl
/-- Logical characterization of `HasLowerExponentPLKAt`. -/
@[simp, grind =]
theorem hasLowerExponentPLKAt_iff :
    HasLowerExponentPLKAt h xBar q ↔ q ∈ Set.Ioo 0 (1 / 2) ∧ HasExponentPLKAt h xBar q := Iff.rfl
/-- `HasLowerExponentPLKAt h xBar q` implies `VariationalAnalysis.HasSubdiffLojasiewiczAt`. -/
theorem HasLowerExponentPLKAt.hasSubdiffLojasiewiczAt (hlow : HasLowerExponentPLKAt h xBar q) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt h xBar q :=
  (hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hlow.1.1).1 hlow.2
end PLKConditions

/-! ### Non-Vacuity Witness -/

section NonVacuity
/-- Joint non-vacuity of `HasStandingAssumptions`, `HasInitialStepAssumptions`, and
`IsProximalAMSeq` on a non-constant coupled objective on `WithLp 2 (ℝ × ℝ)`. -/
theorem exists_nonvacuous_proximalAM_setup :
    ∃ (f : ℝ → EReal) (Q : WithLp 2 (ℝ × ℝ) → ℝ) (g : ℝ → EReal)
      (r_minus r_plus : ℝ) (lam mu : ℕ → ℝ) (x y : ℕ → ℝ),
      HasStandingAssumptions f Q g ∧ HasInitialStepAssumptions f Q g 0 r_minus r_plus lam mu ∧
        x 0 = 1 ∧ y 0 = 0 ∧ structuredCost f Q g (WithLp.toLp 2 (1, 0)) ≠
          structuredCost f Q g (WithLp.toLp 2 (0, 0)) ∧ IsProximalAMSeq f Q g lam mu x y := by
  let f : ℝ → EReal := fun u ↦ ((u ^ 2 : ℝ) : EReal)
  let Q : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ ‖z‖ ^ 2
  let g : ℝ → EReal := fun v ↦ ((v ^ 2 : ℝ) : EReal)
  have hf_prop : VariationalAnalysis.IsProperPotential f :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_prop : VariationalAnalysis.IsProperPotential g :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hQ_fderiv : fderiv ℝ Q = fun z : WithLp 2 (ℝ × ℝ) ↦ (2 : ℝ) • innerSL ℝ z := by
    ext z v; rw [(hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]; simp [nsmul_eq_mul]; ring
  have hQ_lip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ Q) (Metric.closedBall 0 R) := by
    intro R; let L : WithLp 2 (ℝ × ℝ) →L[ℝ] (WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) := (2 : ℝ) • innerSL ℝ
    have heq : fderiv ℝ Q = L := by rw [hQ_fderiv]; rfl
    exact ⟨‖L‖₊, heq ▸ L.lipschitzWith.lipschitzOnWith⟩
  have hH : HasStandingAssumptions f Q g :=
    ⟨hf_prop, lowerSemicontinuous_coe_real (continuous_id.pow 2),
      hg_prop, lowerSemicontinuous_coe_real (continuous_id.pow 2), contDiff_norm_sq ℝ, hQ_lip⟩
  have hH1 : HasInitialStepAssumptions f Q g 0 (1 / 2) 2 (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨⟨0, fun z ↦ ?_⟩, ⟨fun u ↦ ?_, 0, ?_⟩, by norm_num, by norm_num,
      fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    · dsimp [structuredCost, f, Q, g]
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
    · exact structuredCost_ne_bot (Q := Q) (z := WithLp.toLp 2 (u, 0))
        (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
    · dsimp only; exact (structuredCost_ne_top_iff (f := f) (Q := Q) (g := g)
        (z := WithLp.toLp 2 (0, 0)) (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)).2
          ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  obtain ⟨x, y, hx0, hy0, hseq⟩ := exists_isProximalAMSeq hH hH1 1
  refine ⟨f, Q, g, 1 / 2, 2, fun _ ↦ 1, fun _ ↦ 1, x, y, hH, hH1, hx0, hy0, ?_, hseq⟩
  dsimp [structuredCost, f, Q, g]; rw [WithLp.norm_toLp_fst]
  have h0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  rw [h0, norm_zero]; norm_num
end NonVacuity

end Papers.arxiv_2601_22850
end
