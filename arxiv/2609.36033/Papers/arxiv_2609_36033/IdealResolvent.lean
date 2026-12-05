module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2609_36033.Defs
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Independence.CondExp

/-!
# Samplewise Resolvent Approximation: Damped Picard and Ideal Streaming Resolvent

This module develops basic resolvent displacement and scaling identities, samplewise
monotonicity and Lipschitzness (`Assumption~\ref{ass:samplewise}`), constructive measurability
via damped Picard contractions, the single-sample stochastic resolvent comparison lemma, and
ideal streaming resolvent iteration (`eq:streaming-ideal`, `eq:streaming-comparison`) for Yoon and
Loizou, *Dual-Anchor Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding*
(`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.lem_simple_resolvent_bound`,
  `Papers.arxiv_2609_36033.norm_sub_resolvent_le`,
  `Papers.arxiv_2609_36033.resolvent_smul_one`,
  `Papers.arxiv_2609_36033.resolvent_eq_resolvent_smul`: resolvent displacement and scaling
  identities for maximally monotone single-valued operators.
- `Papers.arxiv_2609_36033.IsSamplewiseMonotoneLipschitz`,
  `Papers.arxiv_2609_36033.mean_monotone_lipschitz_of_samplewise`: samplewise monotonicity and
  Lipschitzness (`Assumption~\ref{ass:samplewise}`) and preservation under expectation.
- `Papers.arxiv_2609_36033.dampedPicardStep`,
  `Papers.arxiv_2609_36033.dampedPicardIter`,
  `Papers.arxiv_2609_36033.dampedPicardLimit`,
  `Papers.arxiv_2609_36033.dampedPicardStep_contractingWith`,
  `Papers.arxiv_2609_36033.aestronglyMeasurable_resolvent`,
  `Papers.arxiv_2609_36033.memLp_resolvent`: constructive joint measurability and `L^2`
  integrability of sampled resolvents via damped Picard contractions.
- `Papers.arxiv_2609_36033.lem_resolvent`: single-sample stochastic resolvent `L^2`
  comparison bound.
- `Papers.arxiv_2609_36033.idealResolventIterate`,
  `Papers.arxiv_2609_36033.idealResolvent`,
  `Papers.arxiv_2609_36033.idealResolvent_nonexpansive`,
  `Papers.arxiv_2609_36033.idealResolvent_comparison`: ideal streaming resolvent iteration,
  pathwise nonexpansiveness, and `O(\alpha^2 \sigma^2 / (B + 1))` expected comparison bound.

## Source correspondence

- `lem:simple-resolvent-bound` (`sections/appendix.tex`): `lem_simple_resolvent_bound`.
- `Assumption~\ref{ass:samplewise}` (`sections/monotone.tex`):
  `IsSamplewiseMonotoneLipschitz`, `mean_monotone_lipschitz_of_samplewise`.
- `lem:resolvent` / `eq:resolvent-comparison` (`sections/appendix.tex`): `lem_resolvent`.
- `eq:streaming-ideal` & `eq:streaming-comparison`
  (`sections/monotone.tex`, `sections/appendix.tex`): `idealResolventIterate`, `idealResolvent`,
  `idealResolvent_nonexpansive`, `idealResolvent_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_36033

/-! ### Basic Resolvent Displacement and Scaling Identities -/

section BasicResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive scaling preserves maximal monotonicity of a single-valued operator. -/
theorem isMaximalMonotone_smul_ofFun {G : H → H}
    (hG : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun G))
    {γ : ℝ} (hγ : 0 < γ) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun fun z ↦ γ • G z) := by
  rw [← MonotoneOperator.opSmul_ofFun]; exact hG.opSmul hγ

variable [CompleteSpace H]

/-- Displacement bound for the unit-step resolvent of a maximally monotone single-valued operator:
$\|x - J_G(x)\| \le \|G(x)\|$. -/
theorem lem_simple_resolvent_bound {G : H → H}
    (hG : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun G)) (x : H) :
    ‖x - MonotoneOperator.resolvent (MonotoneOperator.ofFun G) 1 x‖ ≤ ‖G x‖ := by
  have hx : x = MonotoneOperator.resolvent (MonotoneOperator.ofFun G) 1 (x + G x) :=
    (hG.eq_resolvent_iff zero_lt_one).mpr ⟨G x, rfl, by simp⟩
  have hd := (hG.isFirmlyNonexpansive_resolvent zero_lt_one).lipschitzWith_one.dist_le_mul
    (x + G x) x
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← hx, add_sub_cancel_left] using hd

/-- Scaled displacement bound for the $\gamma$-resolvent of a maximally monotone single-valued
operator: $\|x - J_{\gamma G}(x)\| \le \gamma \|G(x)\|$ for $\gamma > 0$. -/
theorem norm_sub_resolvent_le {G : H → H}
    (hG : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun G))
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    ‖x - MonotoneOperator.resolvent (MonotoneOperator.ofFun G) γ x‖ ≤ γ * ‖G x‖ := by
  have hx : x = MonotoneOperator.resolvent (MonotoneOperator.ofFun G) γ (x + γ • G x) :=
    (hG.eq_resolvent_iff hγ).mpr ⟨G x, rfl, rfl⟩
  have hd := (hG.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul (x + γ • G x) x
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← hx, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hγ.le] using hd

/-- Unit-step resolvent of `γ • G` equals the `γ`-resolvent of `G` when `0 < γ`. -/
theorem resolvent_smul_one {G : H → H}
    (hG : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun G))
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun fun z ↦ γ • G z) 1 x =
      MonotoneOperator.resolvent (MonotoneOperator.ofFun G) γ x := by
  set y := MonotoneOperator.resolvent (MonotoneOperator.ofFun G) γ x
  have hy : y + γ • G y = x := by
    obtain ⟨u, hu, heq⟩ := (hG.eq_resolvent_iff hγ).mp rfl
    rw [MonotoneOperator.mem_ofFun_iff] at hu; subst hu; exact heq
  exact ((isMaximalMonotone_smul_ofFun hG hγ).eq_resolvent_iff zero_lt_one).mpr
    ⟨γ • G y, rfl, by simpa only [one_smul] using hy⟩ |>.symm

/-- Fixed-point scaling identity for resolvents: if `y = J_{α F}(v)` with `0 < α` and `0 < γ`,
then `y = J_{α γ F}((1 - γ) y + γ v)`. -/
theorem resolvent_eq_resolvent_smul {F : H → H}
    (hF : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F))
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (v : H) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (α * γ)
        ((1 - γ) • MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v + γ • v) =
      MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v := by
  set y := MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v
  have hy : y + α • F y = v := by
    obtain ⟨u, hu, heq⟩ := (hF.eq_resolvent_iff hα).mp rfl
    rw [MonotoneOperator.mem_ofFun_iff] at hu; subst hu; exact heq
  symm
  refine (hF.eq_resolvent_iff (mul_pos hα hγ)).mpr ⟨F y, rfl, ?_⟩
  rw [← hy, smul_add, smul_smul, sub_smul, one_smul]
  calc
    y + (α * γ) • F y = y - γ • y + γ • y + (γ * α) • F y := by rw [sub_add_cancel, mul_comm]
    _ = y - γ • y + (γ • y + (γ * α) • F y) := by abel

end BasicResolvent

/-! ### Samplewise Monotonicity and Lipschitzness -/

section Samplewise

/-- Samplewise monotonicity and uniform `L`-Lipschitz continuity of a stochastic operator
`F_oracle (ξ ω)` with `0 < L`. -/
def IsSamplewiseMonotoneLipschitz {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (ξ : Ω → Ξ) (F_oracle : Ξ → H → H) (L : ℝ) : Prop :=
  0 < L ∧
    ∀ᵐ ω ∂P, IsMonotoneOperator (F_oracle (ξ ω)) ∧ LipschitzWith L.toNNReal (F_oracle (ξ ω))

/-- Definitional unfolding of `IsSamplewiseMonotoneLipschitz`. -/
theorem isSamplewiseMonotoneLipschitz_def {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (ξ : Ω → Ξ) (F_oracle : Ξ → H → H) (L : ℝ) :
    IsSamplewiseMonotoneLipschitz P ξ F_oracle L =
      (0 < L ∧ ∀ᵐ ω ∂P, IsMonotoneOperator (F_oracle (ξ ω)) ∧
        LipschitzWith L.toNNReal (F_oracle (ξ ω))) := rfl

/-- Logical equivalence unfolding of `IsSamplewiseMonotoneLipschitz`. -/
@[simp, grind =]
theorem isSamplewiseMonotoneLipschitz_iff {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {L : ℝ} :
    IsSamplewiseMonotoneLipschitz P ξ F_oracle L ↔
      0 < L ∧ ∀ᵐ ω ∂P, IsMonotoneOperator (F_oracle (ξ ω)) ∧
        LipschitzWith L.toNNReal (F_oracle (ξ ω)) := Iff.rfl

/-- Positivity of the uniform samplewise Lipschitz constant `L`. -/
theorem IsSamplewiseMonotoneLipschitz.pos {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {L : ℝ}
    (h : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) : 0 < L := h.1

/-- Almost sure monotonicity of `F_oracle (ξ ω)`. -/
theorem IsSamplewiseMonotoneLipschitz.ae_monotone {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {L : ℝ}
    (h : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) :
    ∀ᵐ ω ∂P, IsMonotoneOperator (F_oracle (ξ ω)) := h.2.mono fun _ hω ↦ hω.1

/-- Almost sure `L`-Lipschitz continuity of `F_oracle (ξ ω)`. -/
theorem IsSamplewiseMonotoneLipschitz.ae_lipschitz {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {L : ℝ}
    (h : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) :
    ∀ᵐ ω ∂P, LipschitzWith L.toNNReal (F_oracle (ξ ω)) := h.2.mono fun _ hω ↦ hω.2

/-- Expectation of a samplewise monotone and `L`-Lipschitz unbiased stochastic oracle is itself
monotone and `L`-Lipschitz. -/
theorem mean_monotone_lipschitz_of_samplewise {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Ξ}
    {F_oracle : Ξ → H → H} {F : H → H} {σ L : ℝ}
    (hOrac : IsStochasticOracle P ξ F_oracle F σ)
    (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) :
    IsMonotoneOperator F ∧ LipschitzWith L.toNNReal F := by
  have hint : ∀ z : H, Integrable (fun ω ↦ F_oracle (ξ ω) z) P :=
    fun z ↦ (hOrac.memLp_oracle z).integrable one_le_two
  refine ⟨fun x y ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · have hsub_int : Integrable (fun ω ↦ F_oracle (ξ ω) x - F_oracle (ξ ω) y) P :=
      (hint x).sub (hint y)
    have hdiff : F x - F y = ∫ ω, F_oracle (ξ ω) x - F_oracle (ξ ω) y ∂P := by
      rw [← hOrac.unbiased x, ← hOrac.unbiased y, ← integral_sub (hint x) (hint y)]
    have hswap := (innerSL ℝ (x - y)).integral_comp_comm hsub_int
    have hcomm : ⟪F x - F y, x - y⟫_ℝ =
        ∫ ω, ⟪F_oracle (ξ ω) x - F_oracle (ξ ω) y, x - y⟫_ℝ ∂P := by
      rw [real_inner_comm, hdiff]
      change (innerSL ℝ (x - y)) (∫ ω, F_oracle (ξ ω) x - F_oracle (ξ ω) y ∂P) = _
      rw [← hswap]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    rw [hcomm]
    exact integral_nonneg_of_ae (hSW.ae_monotone.mono fun ω hω ↦ hω x y)
  · have hsub_int : Integrable (fun ω ↦ F_oracle (ξ ω) x - F_oracle (ξ ω) y) P :=
      (hint x).sub (hint y)
    have hdiff : F x - F y = ∫ ω, F_oracle (ξ ω) x - F_oracle (ξ ω) y ∂P := by
      rw [← hOrac.unbiased x, ← hOrac.unbiased y, ← integral_sub (hint x) (hint y)]
    rw [dist_eq_norm, dist_eq_norm, hdiff, Real.coe_toNNReal L hSW.pos.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae : (fun ω ↦ ‖F_oracle (ξ ω) x - F_oracle (ξ ω) y‖) ≤ᵐ[P] fun _ ↦ L * ‖x - y‖ := by
      filter_upwards [hSW.ae_lipschitz] with ω hω
      simpa only [dist_eq_norm, Real.coe_toNNReal L hSW.pos.le] using hω.dist_le_mul x y
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hsub_int.norm (integrable_const (L * ‖x - y‖)) hae

/-- The mean operator of a samplewise monotone and `L`-Lipschitz unbiased stochastic oracle is
maximally monotone. -/
theorem mean_isMaximalMonotone_of_samplewise {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Ξ}
    {F_oracle : Ξ → H → H} {F : H → H} {σ L : ℝ}
    (hOrac : IsStochasticOracle P ξ F_oracle F σ)
    (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F) :=
  let hML := mean_monotone_lipschitz_of_samplewise hOrac hSW
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hML.1 hML.2.continuous

end Samplewise

/-! ### Constructive Measurability and `L^2` Integrability via Damped Picard Iteration -/

section DampedPicard

/-- Single damped Picard iteration step for solving `y + β • F_oracle x y = u` with damping
factor `θ = 1 / (1 + β^2 * L^2)`. -/
noncomputable def dampedPicardStep {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (β L : ℝ) (u : H) (x : Ξ) (y : H) : H :=
  let θ : ℝ := 1 / (1 + β ^ 2 * L ^ 2)
  (1 - θ) • y + θ • (u - β • F_oracle x y)

/-- Definitional unfolding of `dampedPicardStep`. -/
theorem dampedPicardStep_def {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (β L : ℝ) (u : H) (x : Ξ) (y : H) :
    dampedPicardStep F_oracle β L u x y =
      let θ : ℝ := 1 / (1 + β ^ 2 * L ^ 2)
      (1 - θ) • y + θ • (u - β • F_oracle x y) := rfl

/-- `n`-th iterate of damped Picard iteration starting from `u`. -/
noncomputable def dampedPicardIter {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (β L : ℝ) (n : ℕ) (x : Ξ) (u : H) : H :=
  Nat.iterate (dampedPicardStep F_oracle β L u x) n u

/-- Definitional unfolding of `dampedPicardIter`. -/
theorem dampedPicardIter_def {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (β L : ℝ) (n : ℕ) (x : Ξ) (u : H) :
    dampedPicardIter F_oracle β L n x u = Nat.iterate (dampedPicardStep F_oracle β L u x) n u :=
  rfl

/-- Base case of `dampedPicardIter` at `n = 0`. -/
@[simp, grind =]
theorem dampedPicardIter_zero {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (β L : ℝ) (x : Ξ) (u : H) :
    dampedPicardIter F_oracle β L 0 x u = u := rfl

/-- Step equation of `dampedPicardIter` at `n + 1`. -/
@[simp, grind =]
theorem dampedPicardIter_succ {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (β L : ℝ) (n : ℕ) (x : Ξ) (u : H) :
    dampedPicardIter F_oracle β L (n + 1) x u =
      dampedPicardStep F_oracle β L u x (dampedPicardIter F_oracle β L n x u) :=
  Function.iterate_succ_apply' (dampedPicardStep F_oracle β L u x) n u

/-- Pointwise limit of the damped Picard iterates in `H`. -/
noncomputable def dampedPicardLimit {Ξ H : Type*} [TopologicalSpace H] [AddCommGroup H]
    [Module ℝ H] (F_oracle : Ξ → H → H) (β L : ℝ) (x : Ξ) (u : H) : H :=
  Filter.limUnder Filter.atTop (fun n ↦ dampedPicardIter F_oracle β L n x u)

/-- Definitional unfolding of `dampedPicardLimit`. -/
theorem dampedPicardLimit_def {Ξ H : Type*} [TopologicalSpace H] [AddCommGroup H]
    [Module ℝ H] (F_oracle : Ξ → H → H) (β L : ℝ) (x : Ξ) (u : H) :
    dampedPicardLimit F_oracle β L x u =
      Filter.limUnder Filter.atTop (fun n ↦ dampedPicardIter F_oracle β L n x u) := rfl

/-- The damped Picard contraction constant `(β * L) / √(1 + β^2 * L^2)` is strictly less than
`1` for all `β, L : ℝ`. -/
theorem dampedPicard_contraction_lt_one (β L : ℝ) :
    (β * L) / Real.sqrt (1 + β ^ 2 * L ^ 2) < 1 := by
  have hden_pos : 0 < Real.sqrt (1 + β ^ 2 * L ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hden_pos]
  have hsq' : (β * L) ^ 2 < (Real.sqrt (1 + β ^ 2 * L ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  nlinarith [norm_nonneg (β * L)]

/-- On any sample `x` where `F_oracle x` is monotone and `L`-Lipschitz (`0 < β`, `0 < L`), the
damped Picard step is a strict contraction with rate `(β * L) / √(1 + β^2 * L^2)`. -/
theorem dampedPicardStep_contractingWith {Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F_oracle : Ξ → H → H} {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (u : H) {x : Ξ} (hmono : IsMonotoneOperator (F_oracle x))
    (hlip : LipschitzWith L.toNNReal (F_oracle x)) :
    ContractingWith (((β * L) / Real.sqrt (1 + β ^ 2 * L ^ 2)).toNNReal)
      (dampedPicardStep F_oracle β L u x) := by
  set c : ℝ := (β * L) / Real.sqrt (1 + β ^ 2 * L ^ 2)
  have hc_nn : 0 ≤ c := by positivity
  refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal c hc_nn, NNReal.coe_one]
             exact dampedPicard_contraction_lt_one β L,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal c hc_nn, dist_eq_norm, dist_eq_norm]
  let θ : ℝ := 1 / (1 + β ^ 2 * L ^ 2)
  have hden_pos : 0 < 1 + β ^ 2 * L ^ 2 := by positivity
  have hθ_pos : 0 < θ := div_pos zero_lt_one hden_pos
  have h1θ_nn : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg (β * L)]) hden_pos.le
    linarith
  have hsub : dampedPicardStep F_oracle β L u x y₁ - dampedPicardStep F_oracle β L u x y₂ =
      (1 - θ) • (y₁ - y₂) - (θ * β) • (F_oracle x y₁ - F_oracle x y₂) := by
    dsimp only [dampedPicardStep]; module
  have hsq : ‖dampedPicardStep F_oracle β L u x y₁ - dampedPicardStep F_oracle β L u x y₂‖ ^ 2 ≤
      c ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1θ_nn,
      Real.norm_of_nonneg (mul_pos hθ_pos hβ).le, real_inner_smul_left, real_inner_smul_right]
    have hinner_nn : 0 ≤ ⟪y₁ - y₂, F_oracle x y₁ - F_oracle x y₂⟫_ℝ := by
      rw [real_inner_comm]; exact hmono y₁ y₂
    have hcross : 0 ≤ 2 * ((1 - θ) * ((θ * β) * ⟪y₁ - y₂, F_oracle x y₁ - F_oracle x y₂⟫_ℝ)) :=
      mul_nonneg zero_le_two (mul_nonneg h1θ_nn (mul_nonneg (mul_pos hθ_pos hβ).le hinner_nn))
    have hF_sq : ‖F_oracle x y₁ - F_oracle x y₂‖ ^ 2 ≤ L ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      have hd := hlip.dist_le_mul y₁ y₂
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hd
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hquad : (1 - θ) ^ 2 + (θ * β) ^ 2 * L ^ 2 = c ^ 2 := by
      dsimp only [c, θ]; rw [div_pow, Real.sq_sqrt hden_pos.le]; field_simp [hden_pos.ne']; ring
    have hmul1 : ((θ * β) * ‖F_oracle x y₁ - F_oracle x y₂‖) ^ 2 ≤
        (θ * β) ^ 2 * L ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hF_sq (sq_nonneg _)
    calc
      ((1 - θ) * ‖y₁ - y₂‖) ^ 2 -
          2 * ((1 - θ) * ((θ * β) * ⟪y₁ - y₂, F_oracle x y₁ - F_oracle x y₂⟫_ℝ)) +
          ((θ * β) * ‖F_oracle x y₁ - F_oracle x y₂‖) ^ 2
        ≤ (1 - θ) ^ 2 * ‖y₁ - y₂‖ ^ 2 + (θ * β) ^ 2 * L ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
            rw [mul_pow]; linarith
      _ = c ^ 2 * ‖y₁ - y₂‖ ^ 2 := by rw [← add_mul, hquad]
  nlinarith [show ‖dampedPicardStep F_oracle β L u x y₁ -
      dampedPicardStep F_oracle β L u x y₂‖ ^ 2 ≤ (c * ‖y₁ - y₂‖) ^ 2 by
        simpa only [mul_pow] using hsq,
    norm_nonneg (dampedPicardStep F_oracle β L u x y₁ - dampedPicardStep F_oracle β L u x y₂),
    mul_nonneg hc_nn (norm_nonneg (y₁ - y₂))]

/-- The exact resolvent `J_{β F_oracle(x)}(u)` is a fixed point of `dampedPicardStep`. -/
theorem isFixedPt_dampedPicardStep_resolvent {Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F_oracle : Ξ → H → H} {β L : ℝ} (hβ : 0 < β)
    (u : H) {x : Ξ} (hmono : IsMonotoneOperator (F_oracle x)) (hcont : Continuous (F_oracle x)) :
    Function.IsFixedPt (dampedPicardStep F_oracle β L u x)
      (MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle x)) β u) := by
  have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hmono hcont
  set y := MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle x)) β u
  have hy : y + β • F_oracle x y = u := by
    obtain ⟨v, hv, heq⟩ := (hmax.eq_resolvent_iff hβ).mp rfl
    rw [MonotoneOperator.mem_ofFun_iff] at hv; subst hv; exact heq
  have hub : u - β • F_oracle x y = y := (eq_sub_of_add_eq hy).symm
  change (1 - 1 / (1 + β ^ 2 * L ^ 2)) • y +
    (1 / (1 + β ^ 2 * L ^ 2)) • (u - β • F_oracle x y) = y
  rw [hub, ← add_smul, sub_add_cancel, one_smul]

/-- Convergence of the damped Picard iterates `dampedPicardIter` to `J_{β F_oracle(x)}(u)`
whenever `F_oracle x` is monotone and `L`-Lipschitz (`0 < β`, `0 < L`). -/
theorem tendsto_dampedPicardIter_resolvent {Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F_oracle : Ξ → H → H} {β L : ℝ} (hβ : 0 < β)
    (hL : 0 < L) (x : Ξ) (u : H) (hmono : IsMonotoneOperator (F_oracle x))
    (hlip : LipschitzWith L.toNNReal (F_oracle x)) :
    Filter.Tendsto (fun n ↦ dampedPicardIter F_oracle β L n x u) Filter.atTop
      (𝓝 (MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle x)) β u)) := by
  have hcw := dampedPicardStep_contractingWith hβ hL u hmono hlip
  have hfp := isFixedPt_dampedPicardStep_resolvent (L := L) hβ u hmono hlip.continuous
  rw [hcw.fixedPoint_unique hfp]
  exact hcw.tendsto_iterate_fixedPoint u

/-- Identification of `dampedPicardLimit` with `resolvent` whenever `F_oracle x` is monotone and
`L`-Lipschitz (`0 < β`, `0 < L`). -/
theorem dampedPicardLimit_eq_resolvent {Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F_oracle : Ξ → H → H} {β L : ℝ} (hβ : 0 < β)
    (hL : 0 < L) {x : Ξ} (hmono : IsMonotoneOperator (F_oracle x))
    (hlip : LipschitzWith L.toNNReal (F_oracle x)) (u : H) :
    dampedPicardLimit F_oracle β L x u =
      MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle x)) β u := by
  rw [dampedPicardLimit_def]
  exact (tendsto_dampedPicardIter_resolvent hβ hL x u hmono hlip).limUnder_eq

/-- Joint measurability of each finite damped Picard iterate `(x, u) ↦ dampedPicardIter ... n x u`.
-/
theorem measurable_dampedPicardIter {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {F_oracle : Ξ → H → H}
    (hF : Measurable (Function.uncurry F_oracle)) (β L : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (dampedPicardIter F_oracle β L n)) := by
  induction n with
  | zero => simpa only [Function.uncurry_def, dampedPicardIter_zero] using measurable_snd
  | succ k ih =>
      let θ : ℝ := 1 / (1 + β ^ 2 * L ^ 2)
      have hF_comp := hF.comp (measurable_fst.prodMk ih)
      have hstep : Measurable (fun p : Ξ × H ↦
          (1 - θ) • dampedPicardIter F_oracle β L k p.1 p.2 +
            θ • (p.2 - β • F_oracle p.1 (dampedPicardIter F_oracle β L k p.1 p.2))) :=
        (ih.const_smul (1 - θ)).add ((measurable_snd.sub (hF_comp.const_smul β)).const_smul θ)
      simpa only [Function.uncurry_def, dampedPicardIter_succ, dampedPicardStep_def, θ] using hstep

/-- Global joint strong measurability of `dampedPicardLimit` on `Ξ × H`. -/
theorem stronglyMeasurable_dampedPicardLimit {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {F_oracle : Ξ → H → H}
    (hF : Measurable (Function.uncurry F_oracle)) (β L : ℝ) :
    StronglyMeasurable (Function.uncurry (dampedPicardLimit F_oracle β L)) :=
  StronglyMeasurable.limUnder (l := Filter.atTop)
    fun n ↦ (measurable_dampedPicardIter hF β L n).stronglyMeasurable

/-- Global joint Borel measurability of `dampedPicardLimit` on `Ξ × H`. -/
theorem measurable_dampedPicardLimit {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {F_oracle : Ξ → H → H}
    (hF : Measurable (Function.uncurry F_oracle)) (β L : ℝ) :
    Measurable (Function.uncurry (dampedPicardLimit F_oracle β L)) :=
  (stronglyMeasurable_dampedPicardLimit hF β L).measurable

/-- Almost sure uniform identification of `dampedPicardLimit F_oracle β L (ξ ω)` with the
sampled resolvent `J_{β F_oracle(ξ ω)}` for all `u : H` simultaneously. -/
theorem ae_eq_dampedPicardLimit_resolvent {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {β L : ℝ}
    (hβ : 0 < β) (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) :
    ∀ᵐ ω ∂P, ∀ u : H,
      dampedPicardLimit F_oracle β L (ξ ω) u =
        MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u := by
  filter_upwards [hSW.2] with ω hω u
  exact dampedPicardLimit_eq_resolvent hβ hSW.pos hω.1 hω.2 u

private lemma measurable_dampedPicardLimit_comp {Ω Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {F_oracle : Ξ → H → H}
    (hF : Measurable (Function.uncurry F_oracle)) (β L : ℝ) {m : MeasurableSpace Ω}
    {ξ : Ω → Ξ} {g : Ω → H} (hξ : Measurable[m] ξ) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ dampedPicardLimit F_oracle β L (ξ ω) (g ω)) := by
  let L_lim : Ξ × H → H := Function.uncurry (dampedPicardLimit F_oracle β L)
  change Measurable[m] (fun ω ↦ L_lim (ξ ω, g ω))
  exact (measurable_dampedPicardLimit hF β L).comp (hξ.prodMk hg)

/-- Almost sure strong measurability of the sampled resolvent
`ω ↦ J_{β F_oracle(ξ ω)}(u)` for `β > 0`. -/
theorem aestronglyMeasurable_resolvent {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {β L : ℝ}
    (hβ : 0 < β) (hξ : Measurable ξ) (hF : Measurable (Function.uncurry F_oracle))
    (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) (u : H) :
    AEStronglyMeasurable
      (fun ω ↦ MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u) P := by
  let L_lim : Ξ × H → H := Function.uncurry (dampedPicardLimit F_oracle β L)
  have hmeas : Measurable (fun ω ↦ L_lim (ξ ω, u)) :=
    (measurable_dampedPicardLimit hF β L).comp (hξ.prodMk measurable_const)
  have hae : (fun ω ↦ L_lim (ξ ω, u)) =ᵐ[P]
      (fun ω ↦ MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u) :=
    (ae_eq_dampedPicardLimit_resolvent hβ hSW).mono fun _ hω ↦ hω u
  exact hmeas.aestronglyMeasurable.congr hae

/-- Square-integrability (`MemLp · 2 P`) of the sampled resolvent
`ω ↦ J_{β F_oracle(ξ ω)}(u)` for `β > 0`. -/
theorem memLp_resolvent {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Ξ} {F_oracle : Ξ → H → H}
    {F : H → H} {σ L β : ℝ} (hβ : 0 < β)
    (hOrac : IsStochasticOracle P ξ F_oracle F σ)
    (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) (u : H) :
    MemLp (fun ω ↦ MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u)
      2 P := by
  have haesm := aestronglyMeasurable_resolvent hβ hOrac.meas_ξ hOrac.jointly_meas hSW u
  refine (((hOrac.memLp_oracle u).norm.const_mul β).add (memLp_const ‖u‖)).mono' haesm ?_
  filter_upwards [hSW.2] with ω hω
  have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hω.1 hω.2.continuous
  have hdisp := norm_sub_resolvent_le hmax hβ u
  have htri : ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u‖ ≤
      ‖u‖ + ‖u - MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u‖ := by
    calc
      ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u‖
        = ‖u - (u - MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u)‖ := by
            rw [sub_sub_cancel]
      _ ≤ ‖u‖ + ‖u - MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u‖ :=
            norm_sub_le _ _
  change ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u‖ ≤
    β * ‖F_oracle (ξ ω) u‖ + ‖u‖
  linarith

end DampedPicard

/-! ### Single-Sample Resolvent Comparison Lemma -/

section ResolventComparison

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Integrability of the squared distance between the sampled resolvent and deterministic
resolvent. -/
theorem integrable_norm_sub_resolvent_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L β : ℝ} (hβ : 0 < β)
    (hOrac : IsStochasticOracle P ξ F_oracle F σ)
    (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) (u v : H) :
    Integrable (fun ω ↦
      ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun F) β v‖ ^ 2) P :=
  ((memLp_resolvent hβ hOrac hSW u).sub
    (memLp_const (MonotoneOperator.resolvent (MonotoneOperator.ofFun F) β v))).integrable_norm_pow
    (by norm_num)

/-- Single-sample `L^2` resolvent comparison bound:
$\mathbb{E}[\|J_{\beta F(\cdot; \xi)}(u) - J_{\beta F}(v)\|^2] \le
\|u - v\|^2 + \beta^2 \sigma^2$. -/
theorem lem_resolvent {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L β : ℝ} (hβ : 0 < β)
    (hOrac : IsStochasticOracle P ξ F_oracle F σ)
    (hSW : IsSamplewiseMonotoneLipschitz P ξ F_oracle L) (u v : H) :
    ∫ ω, ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun F) β v‖ ^ 2 ∂P ≤
      ‖u - v‖ ^ 2 + β ^ 2 * σ ^ 2 := by
  set y : H := MonotoneOperator.resolvent (MonotoneOperator.ofFun F) β v
  set δ : Ω → H := fun ω ↦ F_oracle (ξ ω) y - F y
  have hFmax := mean_isMaximalMonotone_of_samplewise hOrac hSW
  have hy_eq : y + β • F y = v := by
    obtain ⟨w, hw, heq⟩ := (hFmax.eq_resolvent_iff hβ).mp rfl
    rw [MonotoneOperator.mem_ofFun_iff] at hw; subst hw; exact heq
  have hδ_L2 : MemLp δ 2 P := (hOrac.memLp_oracle y).sub (memLp_const (F y))
  have hδ_int : Integrable δ P := hδ_L2.integrable one_le_two
  have hδ_sq_int : Integrable (fun ω ↦ ‖δ ω‖ ^ 2) P := hδ_L2.integrable_norm_pow (by norm_num)
  have hinner_int : Integrable (fun ω ↦ ⟪u - v, δ ω⟫_ℝ) P :=
    (innerSL ℝ (u - v)).integrable_comp hδ_int
  have hδ_mean : ∫ ω, δ ω ∂P = 0 := by
    simp only [δ]
    rw [integral_sub ((hOrac.memLp_oracle y).integrable one_le_two) (integrable_const (F y)),
      hOrac.unbiased y, integral_const, probReal_univ, one_smul, sub_self]
  have hinner_mean : ∫ ω, ⟪u - v, δ ω⟫_ℝ ∂P = 0 := by
    change ∫ ω, (innerSL ℝ (u - v)) (δ ω) ∂P = 0
    rw [(innerSL ℝ (u - v)).integral_comp_comm hδ_int, hδ_mean, map_zero]
  have hae : (fun ω ↦ ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β u -
      y‖ ^ 2) ≤ᵐ[P] fun ω ↦ ‖(u - v) - β • δ ω‖ ^ 2 := by
    filter_upwards [hSW.2] with ω hω
    have hω_max := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hω.1 hω.2.continuous
    have hy_res : y = MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ ω))) β
        (v + β • δ ω) := by
      refine (hω_max.eq_resolvent_iff hβ).mpr ⟨F_oracle (ξ ω) y, rfl, ?_⟩
      dsimp only [δ]; rw [← hy_eq, smul_sub]; abel
    have hd := (hω_max.isFirmlyNonexpansive_resolvent hβ).lipschitzWith_one.dist_le_mul u
      (v + β • δ ω)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hy_res,
      show u - (v + β • δ ω) = (u - v) - β • δ ω by abel] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hexp : ∀ ω : Ω, ‖(u - v) - β • δ ω‖ ^ 2 =
      ‖u - v‖ ^ 2 - 2 * β * ⟪u - v, δ ω⟫_ℝ + β ^ 2 * ‖δ ω‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hrhs_int : Integrable (fun ω ↦ ‖(u - v) - β • δ ω‖ ^ 2) P := by
    simp_rw [hexp]
    have h_diff := (integrable_const (‖u - v‖ ^ 2)).sub (hinner_int.const_mul (2 * β))
    exact h_diff.add (hδ_sq_int.const_mul (β ^ 2))
  have hmono := integral_mono_ae (integrable_norm_sub_resolvent_sq hβ hOrac hSW u v) hrhs_int hae
  refine hmono.trans ?_
  simp_rw [hexp]
  have hadd := integral_add
    (f := fun ω ↦ ‖u - v‖ ^ 2 - 2 * β * ⟪u - v, δ ω⟫_ℝ) (g := fun ω ↦ β ^ 2 * ‖δ ω‖ ^ 2)
    ((integrable_const _).sub (hinner_int.const_mul (2 * β))) (hδ_sq_int.const_mul (β ^ 2))
  have hsub := integral_sub (f := fun _ : Ω ↦ ‖u - v‖ ^ 2) (g := fun ω ↦ 2 * β * ⟪u - v, δ ω⟫_ℝ)
    (integrable_const _) (hinner_int.const_mul (2 * β))
  rw [hadd, hsub, integral_const, probReal_univ, one_smul, integral_const_mul, hinner_mean,
    mul_zero, sub_zero, integral_const_mul]
  nlinarith [hOrac.var_le y, sq_nonneg β]

end ResolventComparison

/-! ### Ideal Streaming Resolvent Iteration -/

section IdealResolvent

/-- Ideal streaming resolvent iteration `z_j` defined recursively by
`z_{j+1} = J_{α γ_j F(·; ξ_j)}((1 - γ_j) z_j + γ_j u)` with `γ_j = 2 / (j + 2)`. -/
noncomputable def idealResolventIterate {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (α : ℝ) (u : H) : ℕ → H
  | 0 => u
  | j + 1 =>
      let γ : ℝ := 2 / ((j : ℝ) + 2)
      let p : H := (1 - γ) • idealResolventIterate F_oracle ξ α u j + γ • u
      MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ j))) (α * γ) p

/-- Base case `j = 0` of `idealResolventIterate`. -/
@[simp, grind =]
theorem idealResolventIterate_zero {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (α : ℝ) (u : H) :
    idealResolventIterate F_oracle ξ α u 0 = u := rfl

/-- Inductive step of `idealResolventIterate` at `j + 1`. -/
@[simp, grind =]
theorem idealResolventIterate_succ {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (α : ℝ) (u : H) (j : ℕ) :
    idealResolventIterate F_oracle ξ α u (j + 1) =
      MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ j)))
        (α * (2 / ((j : ℝ) + 2)))
        ((1 - 2 / ((j : ℝ) + 2)) • idealResolventIterate F_oracle ξ α u j +
          (2 / ((j : ℝ) + 2)) • u) := rfl

/-- Congruence of `idealResolventIterate` on sample prefixes `i < j`. -/
theorem idealResolventIterate_congr {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    {F_oracle : Ξ → H → H} {ξ₁ ξ₂ : ℕ → Ξ} {α : ℝ} {u : H} :
    ∀ {j : ℕ}, (∀ i < j, ξ₁ i = ξ₂ i) →
      idealResolventIterate F_oracle ξ₁ α u j = idealResolventIterate F_oracle ξ₂ α u j
  | 0, _ => rfl
  | j + 1, h => by
      have hij := idealResolventIterate_congr (F_oracle := F_oracle) (α := α) (u := u)
        (j := j) fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      rw [idealResolventIterate_succ, idealResolventIterate_succ, hij, h j (Nat.lt_succ_self j)]

/-- Ideal streaming resolvent map $\widehat{T}_k(u) = z_B$ after `B` streaming steps. -/
noncomputable def idealResolvent {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (B : ℕ) (α : ℝ) (u : H) : H :=
  idealResolventIterate F_oracle ξ α u B

/-- Definitional unfolding of `idealResolvent`. -/
theorem idealResolvent_def {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) (B : ℕ) (α : ℝ) (u : H) :
    idealResolvent F_oracle ξ B α u = idealResolventIterate F_oracle ξ α u B := rfl

/-- Congruence of `idealResolvent` on sample indices `i < B`. -/
theorem idealResolvent_congr {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    {F_oracle : Ξ → H → H} {ξ₁ ξ₂ : ℕ → Ξ} {B : ℕ} {α : ℝ} {u : H}
    (h : ∀ i < B, ξ₁ i = ξ₂ i) :
    idealResolvent F_oracle ξ₁ B α u = idealResolvent F_oracle ξ₂ B α u :=
  idealResolventIterate_congr h

private lemma gamma_pos (j : ℕ) : 0 < 2 / ((j : ℝ) + 2) := by positivity

private lemma gamma_le_one (j : ℕ) : 2 / ((j : ℝ) + 2) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith

/-- Telescoping bound for weighted recursions
`E (j + 1) ≤ (1 - 2 / (j + 2)) * E j + c / (j + 2)^2`. -/
lemma telescoping_weighted_rec {E : ℕ → ℝ} {c : ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hc : 0 ≤ c)
    (hstep : ∀ j < B, E (j + 1) ≤ (1 - 2 / ((j : ℝ) + 2)) * E j + c / ((j : ℝ) + 2) ^ 2) :
    E B ≤ c / ((B : ℝ) + 1) := by
  have hchain : ∀ j ≤ B,
      ((j : ℝ) * ((j : ℝ) + 1)) * E j ≤
        c * ∑ i ∈ Finset.range j, ((i : ℝ) + 1) / ((i : ℝ) + 2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ r ih =>
        have hrB : r < B := Nat.lt_of_succ_le hj
        have hr_step := hstep r hrB
        have hpos_r2 : (r : ℝ) + 2 ≠ 0 := by positivity
        have h1γ : 1 - 2 / ((r : ℝ) + 2) = (r : ℝ) / ((r : ℝ) + 2) := by
          field_simp [hpos_r2]; ring
        rw [h1γ] at hr_step
        have hmul := mul_le_mul_of_nonneg_left hr_step
          (by positivity : 0 ≤ ((r : ℝ) + 1) * ((r : ℝ) + 2))
        have h_id : ((r : ℝ) + 1) * ((r : ℝ) + 2) *
            (((r : ℝ) / ((r : ℝ) + 2)) * E r + c / ((r : ℝ) + 2) ^ 2) =
            ((r : ℝ) * ((r : ℝ) + 1)) * E r + c * (((r : ℝ) + 1) / ((r : ℝ) + 2)) := by
          field_simp [hpos_r2]
        rw [h_id] at hmul
        have h_ih := ih hrB.le
        have h_sum : c * ∑ i ∈ Finset.range (r + 1), ((i : ℝ) + 1) / ((i : ℝ) + 2) =
            c * ∑ i ∈ Finset.range r, ((i : ℝ) + 1) / ((i : ℝ) + 2) +
              c * (((r : ℝ) + 1) / ((r : ℝ) + 2)) := by
          rw [Finset.sum_range_succ, mul_add]
        have h_cast : (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) =
            ((r : ℝ) + 1) * ((r : ℝ) + 2) := by push_cast; ring
        rw [h_cast]; linarith
  have hsum_le : ∑ i ∈ Finset.range B, ((i : ℝ) + 1) / ((i : ℝ) + 2) ≤ (B : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ (div_le_one (by positivity)).mpr (by linarith)).trans_eq (by simp)
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right
    ((hchain B le_rfl).trans (mul_le_mul_of_nonneg_left hsum_le hc)) (mul_pos hB_pos hB1_pos).le
  rw [mul_div_cancel_left₀ _ (mul_pos hB_pos hB1_pos).ne'] at hdiv
  exact hdiv.trans_eq (by field_simp [hB_pos.ne', hB1_pos.ne'])

/-- Pathwise nonexpansiveness of `idealResolventIterate` along monotone continuous samples. -/
theorem idealResolventIterate_nonexpansive {Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F_oracle : Ξ → H → H} {ξ : ℕ → Ξ}
    {α : ℝ} (hα : 0 < α) {B : ℕ}
    (hF : ∀ j < B, IsMonotoneOperator (F_oracle (ξ j)) ∧ Continuous (F_oracle (ξ j)))
    (u v : H) :
    ∀ j ≤ B, ‖idealResolventIterate F_oracle ξ α u j - idealResolventIterate F_oracle ξ α v j‖ ≤
      ‖u - v‖ := by
  intro j hj
  induction j with
  | zero => simp
  | succ r ih =>
      have hrB : r < B := Nat.lt_of_succ_le hj
      have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (hF r hrB).1 (hF r hrB).2
      let γ : ℝ := 2 / ((r : ℝ) + 2)
      have hγ_pos : 0 < γ := gamma_pos r
      have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr (gamma_le_one r)
      have hstep :=
        (hmax.isFirmlyNonexpansive_resolvent (mul_pos hα hγ_pos)).lipschitzWith_one.dist_le_mul
          ((1 - γ) • idealResolventIterate F_oracle ξ α u r + γ • u)
          ((1 - γ) • idealResolventIterate F_oracle ξ α v r + γ • v)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hstep
      have hcomb :
          ((1 - γ) • idealResolventIterate F_oracle ξ α u r + γ • u) -
            ((1 - γ) • idealResolventIterate F_oracle ξ α v r + γ • v) =
          (1 - γ) • (idealResolventIterate F_oracle ξ α u r -
            idealResolventIterate F_oracle ξ α v r) + γ • (u - v) := by module
      rw [hcomb] at hstep
      have htri :
          ‖(1 - γ) • (idealResolventIterate F_oracle ξ α u r -
              idealResolventIterate F_oracle ξ α v r) + γ • (u - v)‖ ≤
            (1 - γ) * ‖idealResolventIterate F_oracle ξ α u r -
              idealResolventIterate F_oracle ξ α v r‖ + γ * ‖u - v‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1γ_nn, Real.norm_of_nonneg hγ_pos.le])
      have hih := ih hrB.le
      calc
        ‖idealResolventIterate F_oracle ξ α u (r + 1) -
            idealResolventIterate F_oracle ξ α v (r + 1)‖
          ≤ (1 - γ) * ‖idealResolventIterate F_oracle ξ α u r -
              idealResolventIterate F_oracle ξ α v r‖ + γ * ‖u - v‖ := hstep.trans htri
        _ ≤ (1 - γ) * ‖u - v‖ + γ * ‖u - v‖ := by gcongr
        _ = ‖u - v‖ := by ring

/-- Pathwise nonexpansiveness of `idealResolvent`. -/
theorem idealResolvent_nonexpansive {Ξ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F_oracle : Ξ → H → H} {ξ : ℕ → Ξ}
    {α : ℝ} (hα : 0 < α) {B : ℕ}
    (hF : ∀ j < B, IsMonotoneOperator (F_oracle (ξ j)) ∧ Continuous (F_oracle (ξ j)))
    (u v : H) :
    ‖idealResolvent F_oracle ξ B α u - idealResolvent F_oracle ξ B α v‖ ≤ ‖u - v‖ :=
  idealResolventIterate_nonexpansive hα hF u v B le_rfl

/-- Almost sure pathwise nonexpansiveness of `idealResolvent` under samplewise monotonicity and
Lipschitz continuity. -/
theorem idealResolvent_nonexpansive_ae {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {L α : ℝ} (hα : 0 < α) {B : ℕ}
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u v : H) :
    ∀ᵐ ω ∂P, ‖idealResolvent F_oracle (fun j ↦ ξ j ω) B α u -
      idealResolvent F_oracle (fun j ↦ ξ j ω) B α v‖ ≤ ‖u - v‖ := by
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin B,
      IsMonotoneOperator (F_oracle (ξ j.1 ω)) ∧ LipschitzWith L.toNNReal (F_oracle (ξ j.1 ω)) :=
    ae_all_iff.mpr fun j ↦ (hSW j.1 j.2).2
  filter_upwards [hae] with ω hω
  exact idealResolvent_nonexpansive hα
    (fun j hj ↦ ⟨(hω ⟨j, hj⟩).1, (hω ⟨j, hj⟩).2.continuous⟩) u v

section IdealMeasurable

private noncomputable def idealResolventMeas {Ω Ξ H : Type*} [TopologicalSpace H]
    [AddCommGroup H] [Module ℝ H] (F_oracle : Ξ → H → H) (ξ : ℕ → Ω → Ξ)
    (α L : ℝ) (u : H) : ℕ → Ω → H
  | 0 => fun _ ↦ u
  | j + 1 => fun ω ↦
      let γ : ℝ := 2 / ((j : ℝ) + 2)
      let p : H := (1 - γ) • idealResolventMeas F_oracle ξ α L u j ω + γ • u
      dampedPicardLimit F_oracle (α * γ) L (ξ j ω) p

private lemma ae_eq_idealResolventMeas {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {L α : ℝ}
    (hα : 0 < α) {B : ℕ}
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    ∀ᵐ ω ∂P, ∀ j ≤ B,
      idealResolventMeas F_oracle ξ α L u j ω =
        idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j := by
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin B,
      IsMonotoneOperator (F_oracle (ξ j.1 ω)) ∧ LipschitzWith L.toNNReal (F_oracle (ξ j.1 ω)) :=
    ae_all_iff.mpr fun j ↦ (hSW j.1 j.2).2
  filter_upwards [hae] with ω hω j hj
  induction j with
  | zero => rfl
  | succ r ih =>
      have hrB : r < B := Nat.lt_of_succ_le hj
      simp only [idealResolventMeas, idealResolventIterate_succ, ih hrB.le]
      exact dampedPicardLimit_eq_resolvent (mul_pos hα (gamma_pos r)) (hSW r hrB).pos
        (hω ⟨r, hrB⟩).1 (hω ⟨r, hrB⟩).2 _

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableSpace Ω] in
private lemma measurable_idealResolventMeas {B : ℕ} {F_oracle : Ξ → H → H} {ξ : ℕ → Ω → Ξ}
    (hF : Measurable (Function.uncurry F_oracle)) (α L : ℝ) (u : H) :
    ∀ j ≤ B, Measurable[TauCeti.Probability.blockSigma (fun i : Fin B ↦ ξ i.1)
      {i : Fin B | (i : ℕ) < j}] (idealResolventMeas F_oracle ξ α L u j) := by
  intro j hj
  induction j with
  | zero => exact measurable_const
  | succ r ih =>
      have hrB : r < B := Nat.lt_of_succ_le hj
      let Z : Fin B → Ω → Ξ := fun i ↦ ξ i.1
      have hih := (ih hrB.le).mono
        (TauCeti.Probability.blockSigma_mono (Z := Z) (S := {i : Fin B | (i : ℕ) < r})
          (T := {i : Fin B | (i : ℕ) < r + 1}) fun i (hi : (i : ℕ) < r) ↦
            Nat.lt_succ_of_lt hi)
        le_rfl
      have hξr := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (S := {i : Fin B | (i : ℕ) < r + 1}) (i := ⟨r, hrB⟩) (Nat.lt_succ_self r)
      exact measurable_dampedPicardLimit_comp hF (α * (2 / ((r : ℝ) + 2))) L hξr
        ((hih.const_smul (1 - 2 / ((r : ℝ) + 2))).add measurable_const)

/-- `L^2` integrability and almost sure measurability of `idealResolventIterate` for `j ≤ B`. -/
theorem memLp_idealResolventIterate {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α : ℝ}
    (hα : 0 < α) {B : ℕ}
    (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    ∀ j ≤ B, MemLp (fun ω ↦ idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j) 2 P := by
  intro j hj
  induction j with
  | zero => simpa only [idealResolventIterate_zero] using memLp_const u
  | succ r ih =>
      have hrB : r < B := Nat.lt_of_succ_le hj
      have hm_le : TauCeti.Probability.blockSigma (fun i : Fin B ↦ ξ i.1)
          {i : Fin B | (i : ℕ) < r + 1} ≤ (inferInstance : MeasurableSpace Ω) :=
        TauCeti.Probability.blockSigma_le_iff.mpr fun i _ ↦ (hOrac i.1 i.2).meas_ξ
      have hmeas : Measurable (idealResolventMeas F_oracle ξ α L u (r + 1)) :=
        (measurable_idealResolventMeas (hOrac r hrB).jointly_meas α L u (r + 1) hj).mono
          hm_le le_rfl
      have haesm : AEStronglyMeasurable
          (fun ω ↦ idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u (r + 1)) P :=
        hmeas.aestronglyMeasurable.congr ((ae_eq_idealResolventMeas hα hSW u).mono fun _ h ↦
          h (r + 1) hj)
      let γ : ℝ := 2 / ((r : ℝ) + 2)
      let p : Ω → H :=
        fun ω ↦ (1 - γ) • idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u r + γ • u
      have hp_L2 : MemLp p 2 P := ((ih hrB.le).const_smul (1 - γ)).add (memLp_const (γ • u))
      have hJ0_L2 := memLp_resolvent (mul_pos hα (gamma_pos r)) (hOrac r hrB) (hSW r hrB) 0
      refine (hp_L2.norm.add hJ0_L2.norm).mono' haesm ?_
      filter_upwards [(hSW r hrB).2] with ω hω
      have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hω.1 hω.2.continuous
      have hres := hmax.isFirmlyNonexpansive_resolvent (mul_pos hα (gamma_pos r))
      have hdist := hres.lipschitzWith_one.dist_le_mul (p ω) 0
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero] at hdist
      rw [idealResolventIterate_succ]
      have htri := norm_le_insert'
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ r ω))) (α * γ) (p ω))
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ r ω))) (α * γ) 0)
      change ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ r ω)))
          (α * γ) (p ω)‖ ≤
        ‖p ω‖ + ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ r ω)))
          (α * γ) 0‖
      linarith

/-- `L^2` integrability of `idealResolvent`. -/
theorem memLp_idealResolvent {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α : ℝ}
    (hα : 0 < α) {B : ℕ}
    (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    MemLp (fun ω ↦ idealResolvent F_oracle (fun i ↦ ξ i ω) B α u) 2 P :=
  memLp_idealResolventIterate hα hOrac hSW u B le_rfl

private lemma idealResolvent_comparison_step {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α : ℝ} {B : ℕ}
    (hα : 0 < α) (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L)
    (hInd : ProbabilityTheory.iIndepFun (fun j : Fin B ↦ ξ j) P) (u v : H)
    (hFmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F))
    (hF_meas : Measurable (Function.uncurry F_oracle))
    (hξ_meas : ∀ i : Fin B, Measurable (ξ i.1))
    (hint_sq : ∀ j ≤ B, Integrable (fun ω ↦
      ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v‖ ^ 2) P)
    (hae_meas : ∀ᵐ ω ∂P, ∀ j ≤ B,
      idealResolventMeas F_oracle ξ α L u j ω =
        idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j)
    (j : ℕ) (hj : j < B) :
    ∫ ω, ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u (j + 1) -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v‖ ^ 2 ∂P - ‖u - v‖ ^ 2 ≤
      (1 - 2 / ((j : ℝ) + 2)) *
        (∫ ω, ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j -
          MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v‖ ^ 2 ∂P - ‖u - v‖ ^ 2) +
        (4 * α ^ 2 * σ ^ 2) / ((j : ℝ) + 2) ^ 2 := by
  let T_det : H → H := MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α
  let γ : ℝ := 2 / ((j : ℝ) + 2)
  have hγ_pos : 0 < γ := gamma_pos j
  have hγ_le : γ ≤ 1 := gamma_le_one j
  let Z : Fin B → Ω → Ξ := fun i ↦ ξ i.1
  let S_pref : Set (Fin B) := {i : Fin B | (i : ℕ) < j}
  have hm_le : TauCeti.Probability.blockSigma Z S_pref ≤ (inferInstance : MeasurableSpace Ω) :=
    TauCeti.Probability.blockSigma_le_iff.mpr fun i _ ↦ hξ_meas i
  have h_ind_blocks : Indep (TauCeti.Probability.blockSigma Z {⟨j, hj⟩})
      (TauCeti.Probability.blockSigma Z S_pref) P := by
    refine TauCeti.Probability.indep_blockSigma_of_disjoint hInd hξ_meas ?_
    rw [Set.disjoint_singleton_left]
    exact Nat.lt_irrefl j
  have h_ind_single : Indep (MeasurableSpace.comap (ξ j) inferInstance)
      (TauCeti.Probability.blockSigma Z S_pref) P :=
    indep_of_indep_of_le_left h_ind_blocks
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (S := {⟨j, hj⟩}) (i := ⟨j, hj⟩) (Set.mem_singleton _)).comap_le
  let z' : Ω → H := idealResolventMeas F_oracle ξ α L u j
  have hz'_meas : Measurable[TauCeti.Probability.blockSigma Z S_pref] z' :=
    measurable_idealResolventMeas hF_meas α L u j hj.le
  let L_lim : Ξ × H → H := Function.uncurry (dampedPicardLimit F_oracle (α * γ) L)
  let f : H × Ξ → ℝ := fun p ↦ ‖L_lim (p.2, (1 - γ) • p.1 + γ • u) - T_det v‖ ^ 2
  have hf_sm : StronglyMeasurable f := by
    have harg : Measurable (fun p : H × Ξ ↦ (p.2, (1 - γ) • p.1 + γ • u)) :=
      measurable_snd.prodMk ((measurable_fst.const_smul (1 - γ)).add measurable_const)
    have hlim : StronglyMeasurable (fun p : H × Ξ ↦ L_lim (p.2, (1 - γ) • p.1 + γ • u)) :=
      (stronglyMeasurable_dampedPicardLimit hF_meas (α * γ) L).comp_measurable harg
    exact (hlim.sub stronglyMeasurable_const).norm.pow 2
  have hf_ae : (fun ω ↦ f (z' ω, ξ j ω)) =ᵐ[P]
      (fun ω ↦ ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u (j + 1) - T_det v‖ ^ 2) := by
    filter_upwards [hae_meas, ae_eq_dampedPicardLimit_resolvent (mul_pos hα hγ_pos)
      (hSW j hj)] with ω hω₁ hω₂
    have hz'eq : z' ω = idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j := hω₁ j hj.le
    have hL_eq : L_lim (ξ j ω, (1 - γ) • z' ω + γ • u) =
        MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ j ω))) (α * γ)
          ((1 - γ) • z' ω + γ • u) := hω₂ _
    dsimp only [f]; rw [hL_eq, hz'eq, idealResolventIterate_succ]
  have hf_int : Integrable (fun ω ↦ f (z' ω, ξ j ω)) P := (hint_sq (j + 1) hj).congr hf_ae.symm
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm_le hz'_meas (hξ_meas ⟨j, hj⟩) h_ind_single hf_sm hf_int
  have hLHS : ∫ ω, ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u (j + 1) - T_det v‖ ^ 2 ∂P =
      ∫ ω, P[fun ω' ↦ f (z' ω', ξ j ω') | TauCeti.Probability.blockSigma Z S_pref] ω ∂P := by
    rw [← integral_congr_ae hf_ae, integral_condExp hm_le]
  have hpt : ∀ ω : Ω, ∫ x, f (z' ω, x) ∂(P.map (ξ j)) ≤
      (1 - γ) * ‖z' ω - T_det v‖ ^ 2 + γ * ‖u - v‖ ^ 2 + α ^ 2 * γ ^ 2 * σ ^ 2 := by
    intro ω
    have hf_x_sm : StronglyMeasurable (fun x : Ξ ↦ f (z' ω, x)) :=
      hf_sm.comp_measurable (measurable_const.prodMk measurable_id)
    rw [integral_map (hξ_meas ⟨j, hj⟩).aemeasurable hf_x_sm.aestronglyMeasurable]
    let u' : H := (1 - γ) • z' ω + γ • u
    let v' : H := (1 - γ) • T_det v + γ • v
    have hT_eq : MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (α * γ) v' = T_det v :=
      resolvent_eq_resolvent_smul hFmax hα hγ_pos v
    have hae_x : (fun ω' ↦ f (z' ω, ξ j ω')) =ᵐ[P]
        (fun ω' ↦ ‖MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ j ω')))
          (α * γ) u' - MonotoneOperator.resolvent (MonotoneOperator.ofFun F) (α * γ) v'‖ ^ 2) := by
      filter_upwards [ae_eq_dampedPicardLimit_resolvent (mul_pos hα hγ_pos) (hSW j hj)]
        with ω' hω'
      have hL_eq : L_lim (ξ j ω', u') =
          MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ j ω'))) (α * γ) u' :=
        hω' u'
      dsimp only [f]; rw [hL_eq, hT_eq]
    rw [integral_congr_ae hae_x]
    have hres := lem_resolvent (mul_pos hα hγ_pos) (hOrac j hj) (hSW j hj) u' v'
    have haff : ‖u' - v'‖ ^ 2 ≤ (1 - γ) * ‖z' ω - T_det v‖ ^ 2 + γ * ‖u - v‖ ^ 2 := by
      have hsub : u' - v' = (1 - γ) • (z' ω - T_det v) + γ • (u - v) := by
        dsimp only [u', v']; module
      rw [hsub, norm_one_sub_smul_add_smul_sq]
      linarith [mul_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le))
        (sq_nonneg ‖(z' ω - T_det v) - (u - v)‖)]
    rw [mul_pow] at hres; linarith
  have hz'_ae : (fun ω ↦ ‖z' ω - T_det v‖ ^ 2) =ᵐ[P]
      (fun ω ↦ ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j - T_det v‖ ^ 2) :=
    hae_meas.mono fun ω hω ↦ by dsimp only [z']; rw [hω j hj.le]
  have hz'_int : Integrable (fun ω ↦ (1 - γ) * ‖z' ω - T_det v‖ ^ 2) P :=
    ((hint_sq j hj.le).congr hz'_ae.symm).const_mul (1 - γ)
  have hrhs_int : Integrable (fun ω ↦
      (1 - γ) * ‖z' ω - T_det v‖ ^ 2 + (γ * ‖u - v‖ ^ 2 + α ^ 2 * γ ^ 2 * σ ^ 2)) P :=
    hz'_int.add (integrable_const _)
  have hint_mono := integral_mono_ae integrable_condExp hrhs_int
    (hcond.mono fun ω hω ↦ by rw [hω]; linarith [hpt ω])
  rw [← hLHS, integral_add hz'_int (integrable_const _),
    integral_const_mul, integral_congr_ae hz'_ae, integral_const, probReal_univ, one_smul]
    at hint_mono
  have hsq : α ^ 2 * γ ^ 2 * σ ^ 2 = (4 * α ^ 2 * σ ^ 2) / ((j : ℝ) + 2) ^ 2 := by
    dsimp only [γ]; field_simp; ring
  linarith

/-- Ideal streaming resolvent `L^2` comparison bound: for `1 ≤ B` and `0 < α`,
$\mathbb{E}[\|\widehat{T}_k(u) - J_{\alpha F}(v)\|^2] \le \|u - v\|^2 +
\frac{4\alpha^2\sigma^2}{B + 1}$.
-/
theorem idealResolvent_comparison {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α : ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hα : 0 < α)
    (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L)
    (hInd : ProbabilityTheory.iIndepFun (fun j : Fin B ↦ ξ j) P) (u v : H) :
    Integrable (fun ω ↦ ‖idealResolvent F_oracle (fun j ↦ ξ j ω) B α u -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v‖ ^ 2) P ∧
      ∫ ω, ‖idealResolvent F_oracle (fun j ↦ ξ j ω) B α u -
          MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v‖ ^ 2 ∂P ≤
        ‖u - v‖ ^ 2 + 4 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1) := by
  have hB0 : 0 < B := hB
  let T_det : H → H := MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α
  have hFmax := mean_isMaximalMonotone_of_samplewise (hOrac 0 hB0) (hSW 0 hB0)
  have hF_meas : Measurable (Function.uncurry F_oracle) := (hOrac 0 hB0).jointly_meas
  have hξ_meas : ∀ i : Fin B, Measurable (ξ i.1) := fun i ↦ (hOrac i.1 i.2).meas_ξ
  have hz_L2 := memLp_idealResolventIterate hα hOrac hSW u
  have hint_sq : ∀ j ≤ B, Integrable (fun ω ↦
      ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j - T_det v‖ ^ 2) P := fun j hj ↦
    ((hz_L2 j hj).sub (memLp_const (T_det v))).integrable_norm_pow (by norm_num)
  have hae_meas := ae_eq_idealResolventMeas hα hSW u
  let E : ℕ → ℝ := fun j ↦
    ∫ ω, ‖idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j - T_det v‖ ^ 2 ∂P - ‖u - v‖ ^ 2
  have hstep : ∀ j < B,
      E (j + 1) ≤ (1 - 2 / ((j : ℝ) + 2)) * E j + (4 * α ^ 2 * σ ^ 2) / ((j : ℝ) + 2) ^ 2 :=
    fun j hj ↦ idealResolvent_comparison_step hα hOrac hSW hInd u v hFmax hF_meas hξ_meas hint_sq
      hae_meas j hj
  have hB_le := telescoping_weighted_rec hB (by positivity : 0 ≤ 4 * α ^ 2 * σ ^ 2) hstep
  refine ⟨hint_sq B le_rfl, ?_⟩
  change ∫ ω, ‖idealResolventIterate F_oracle (fun j ↦ ξ j ω) α u B - T_det v‖ ^ 2 ∂P ≤ _
  dsimp only [E] at hB_le; linarith

end IdealMeasurable

end IdealResolvent

end Papers.arxiv_2609_36033
