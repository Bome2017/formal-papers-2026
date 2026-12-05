module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2609_30877.OracleModel

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# SAPD+ Algorithm Parameters, State Machine, and Call Budget

Formalizes the SAPD+ algorithm parameters, deterministic oracle call budget, measurable
zero-respecting state machine, and inner-stage trajectory unrolling from Qihao Zhou,
"Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization"
(`arXiv:2609.30877v1`):

1. **Step sizes, iteration counts, and call budget**: `sapdTauX`, `sapdTauY`, `sapdTheta`,
   `sapdInnerSteps`, `sapdOuterSteps`, `sapdCallsPerOuter`, `sapdPlusCallBudget`, and the
   explicit upper bound `sapdPlusCallBudget_le`.
2. **Explicit measurable zero-respecting implementation**: `SapdState`, `sapdInitState`,
   `sapdStateQueryX`, `sapdStateQueryY`, `sapdStepState`, `sapdRunState`, `ValidSapdState`, and
   `sapdPlusAlg : ZeroRespectingAlg dx dy N Y` on any bounded box `Y` containing `0`.
3. **Inner-loop sequences and outer-stage unrolling**: `sapdInnerGy`, `sapdInnerX`, `sapdInnerY`,
   `sapdShadowY`, and `sapdRunState_stage_unroll` characterizing the exact outer iterates and
   intermediate queries across every proximal-point stage.

## Main declarations

* `Papers.arxiv_2609_30877.sapdTauX`, `Papers.arxiv_2609_30877.sapdTauY`,
  `Papers.arxiv_2609_30877.sapdTheta`, `Papers.arxiv_2609_30877.sapdInnerSteps`,
  `Papers.arxiv_2609_30877.sapdOuterSteps`, `Papers.arxiv_2609_30877.sapdPlusCallBudget`,
  `Papers.arxiv_2609_30877.sapdPlusCallBudget_le`
* `Papers.arxiv_2609_30877.SapdState`, `Papers.arxiv_2609_30877.sapdRunState`,
  `Papers.arxiv_2609_30877.sapdPlusAlg`
* `Papers.arxiv_2609_30877.sapdInnerGy`, `Papers.arxiv_2609_30877.sapdInnerX`,
  `Papers.arxiv_2609_30877.sapdInnerY`, `Papers.arxiv_2609_30877.sapdShadowY`,
  `Papers.arxiv_2609_30877.sapdRunState_stage_unroll`

## Source correspondence

* `\label{app:sapd-specialization}`: `sapdTauX`, `sapdTauY`, `sapdTheta`, `sapdInnerSteps`,
  `sapdOuterSteps`, `sapdPlusCallBudget`, `sapdPlusAlg`.
* `\label{eq:sapd-upper}`: `sapdPlusCallBudget_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. SAPD+ Parameters and Deterministic Oracle Call Budget -/

section Parameters

/-- Primal step size `τ_x` for the inner SAPD subproblem solver. -/
def sapdTauX (L σ ε : ℝ) : ℝ :=
  ε ^ 2 / (8 * L * (ε ^ 2 + 8192 * σ ^ 2))

/-- Definitional unfolding of `sapdTauX`. -/
theorem sapdTauX_def (L σ ε : ℝ) :
    sapdTauX L σ ε = ε ^ 2 / (8 * L * (ε ^ 2 + 8192 * σ ^ 2)) := rfl

/-- Dual step size `τ_y` for the inner SAPD subproblem solver. -/
def sapdTauY (L σ ε : ℝ) : ℝ :=
  ε ^ 2 / (8 * L * (ε ^ 2 + 131072 * σ ^ 2))

/-- Definitional unfolding of `sapdTauY`. -/
theorem sapdTauY_def (L σ ε : ℝ) :
    sapdTauY L σ ε = ε ^ 2 / (8 * L * (ε ^ 2 + 131072 * σ ^ 2)) := rfl

/-- Momentum parameter `θ = 1` for the inner SAPD updates. -/
def sapdTheta (_L _μ _σ _ε : ℝ) : ℝ := 1

/-- Definitional unfolding of `sapdTheta`. -/
theorem sapdTheta_def (L μ σ ε : ℝ) : sapdTheta L μ σ ε = 1 := rfl

@[simp]
theorem sapdTheta_eq_one (L μ σ ε : ℝ) : sapdTheta L μ σ ε = 1 := rfl

/-- Number of inner SAPD iterations `N_in` per outer proximal-point stage. -/
def sapdInnerSteps (L μ σ ε : ℝ) : ℕ :=
  Nat.ceil (8192 / (μ * sapdTauY L σ ε)) + 1

/-- Definitional unfolding of `sapdInnerSteps`. -/
theorem sapdInnerSteps_def (L μ σ ε : ℝ) :
    sapdInnerSteps L μ σ ε = Nat.ceil (8192 / (μ * sapdTauY L σ ε)) + 1 := rfl

/-- Outer proximal-point stage index cap `K` (yielding `K + 1` outer iterates `x^0, ..., x^K`). -/
def sapdOuterSteps (L G ε : ℝ) : ℕ :=
  Nat.ceil (32 * L * G / ε ^ 2)

/-- Definitional unfolding of `sapdOuterSteps`. -/
theorem sapdOuterSteps_def (L G ε : ℝ) :
    sapdOuterSteps L G ε = Nat.ceil (32 * L * G / ε ^ 2) := rfl

/-- Number of stochastic first-order oracle calls issued during one outer stage. -/
def sapdCallsPerOuter (L μ σ ε : ℝ) : ℕ :=
  1 + 2 * sapdInnerSteps L μ σ ε

/-- Definitional unfolding of `sapdCallsPerOuter`. -/
theorem sapdCallsPerOuter_def (L μ σ ε : ℝ) :
    sapdCallsPerOuter L μ σ ε = 1 + 2 * sapdInnerSteps L μ σ ε := rfl

/-- Total deterministic oracle call budget `N_sapd(L, μ, G, σ, ε)` for SAPD+. -/
def sapdPlusCallBudget (L μ G σ ε : ℝ) : ℕ :=
  (sapdOuterSteps L G ε + 1) * sapdCallsPerOuter L μ σ ε

/-- Definitional unfolding of `sapdPlusCallBudget`. -/
theorem sapdPlusCallBudget_def (L μ G σ ε : ℝ) :
    sapdPlusCallBudget L μ G σ ε =
      (sapdOuterSteps L G ε + 1) * sapdCallsPerOuter L μ σ ε := rfl

/-- Positivity of `sapdTauX` for `0 < L` and `0 < ε`. -/
theorem sapdTauX_pos {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) : 0 < sapdTauX L σ ε := by
  rw [sapdTauX_def]; positivity

/-- Positivity of `sapdTauY` for `0 < L` and `0 < ε`. -/
theorem sapdTauY_pos {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) : 0 < sapdTauY L σ ε := by
  rw [sapdTauY_def]; positivity

/-- Dual step size is bounded above by primal step size (`τ_y ≤ τ_x`). -/
theorem sapdTauY_le_sapdTauX {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    sapdTauY L σ ε ≤ sapdTauX L σ ε := by
  rw [sapdTauY_def, sapdTauX_def]
  refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
  have h1 : ε ^ 2 + 8192 * σ ^ 2 ≤ ε ^ 2 + 131072 * σ ^ 2 := by nlinarith [sq_nonneg σ]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Upper bound `τ_x ≤ 1 / (8 * L)`. -/
theorem sapdTauX_le_inv_eight_L {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    sapdTauX L σ ε ≤ 1 / (8 * L) := by
  rw [sapdTauX_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ε, sq_nonneg σ]

/-- Upper bound `τ_y ≤ 1 / (8 * L)`. -/
theorem sapdTauY_le_inv_eight_L {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    sapdTauY L σ ε ≤ 1 / (8 * L) :=
  (sapdTauY_le_sapdTauX hL hε).trans (sapdTauX_le_inv_eight_L hL hε)

/-- Noise-variance product bound `τ_x * σ ^ 2 ≤ ε ^ 2 / (65536 * L)`. -/
theorem sapdTauX_mul_sigma_sq_le {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    sapdTauX L σ ε * σ ^ 2 ≤ ε ^ 2 / (65536 * L) := by
  rw [sapdTauX_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ 8 * L * ε ^ 4 by positivity]

/-- Noise-variance product bound `τ_y * σ ^ 2 ≤ ε ^ 2 / (1048576 * L)`. -/
theorem sapdTauY_mul_sigma_sq_le {L σ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    sapdTauY L σ ε * σ ^ 2 ≤ ε ^ 2 / (1048576 * L) := by
  rw [sapdTauY_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ 8 * L * ε ^ 4 by positivity]

/-- Every outer stage performs at least one inner SAPD iteration (`1 ≤ sapdInnerSteps`). -/
theorem sapdInnerSteps_pos (L μ σ ε : ℝ) : 1 ≤ sapdInnerSteps L μ σ ε :=
  Nat.le_add_left 1 _

/-- Inner step count satisfies `8192 ≤ μ * τ_y * sapdInnerSteps`. -/
theorem sapdInnerSteps_mul_ge {L μ σ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) :
    8192 ≤ μ * sapdTauY L σ ε * (sapdInnerSteps L μ σ ε : ℝ) := by
  have hty : 0 < sapdTauY L σ ε := sapdTauY_pos hL hε
  have hceil : 8192 / (μ * sapdTauY L σ ε) ≤ (Nat.ceil (8192 / (μ * sapdTauY L σ ε)) : ℝ) :=
    Nat.le_ceil _
  have h1 : 8192 ≤ (Nat.ceil (8192 / (μ * sapdTauY L σ ε)) : ℝ) * (μ * sapdTauY L σ ε) :=
    (div_le_iff₀ (by positivity)).mp hceil
  rw [sapdInnerSteps_def, Nat.cast_add, Nat.cast_one]
  nlinarith [mul_pos hμ hty]

/-- Outer step count satisfies `32 * L * G / ε ^ 2 ≤ sapdOuterSteps`. -/
theorem sapdOuterSteps_ge (L G ε : ℝ) :
    32 * L * G / ε ^ 2 ≤ (sapdOuterSteps L G ε : ℝ) :=
  Nat.le_ceil _

/-- Explicit numerical constant `C_sapd` in the `O(κ * max{1, σ^2/ε^2} * (1 + L*G/ε^2))` SAPD+
oracle complexity upper bound. -/
def sapdComplexityConst : ℝ := 917504000000

/-- Positivity of `sapdComplexityConst`. -/
theorem sapdComplexityConst_pos : 0 < sapdComplexityConst := by
  unfold sapdComplexityConst; norm_num

/-- **SAPD+ oracle call budget bound**: for all `0 < μ ≤ L`, `0 ≤ G`,
and `0 < ε`, the SAPD+ call budget satisfies
`sapdPlusCallBudget L μ G σ ε ≤ C_sapd * (L / μ) * max 1 (σ ^ 2 / ε ^ 2) * (1 + L * G / ε ^ 2)`. -/
theorem sapdPlusCallBudget_le {L μ G σ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hG : 0 ≤ G) (hε : 0 < ε) :
    (sapdPlusCallBudget L μ G σ ε : ℝ) ≤
      sapdComplexityConst * (L / μ) * max 1 (σ ^ 2 / ε ^ 2) * (1 + L * G / ε ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hty : 0 < sapdTauY L σ ε := sapdTauY_pos hL hε
  set M : ℝ := max 1 (σ ^ 2 / ε ^ 2)
  have h1M : 1 ≤ M := le_max_left 1 _
  have hrM : σ ^ 2 / ε ^ 2 ≤ M := le_max_right 1 _
  have hκM : 1 ≤ (L / μ) * M := one_le_mul_of_one_le_of_one_le ((one_le_div hμ).mpr hμL) h1M
  have hinv_ty : 1 / (μ * sapdTauY L σ ε) ≤ 1048584 * ((L / μ) * M) := by
    have heq : 1 / (μ * sapdTauY L σ ε) = 8 * (L / μ) * (1 + 131072 * (σ ^ 2 / ε ^ 2)) := by
      rw [sapdTauY_def]; field_simp
    rw [heq]; nlinarith [div_pos hL hμ]
  have hin_le : (sapdCallsPerOuter L μ σ ε : ℝ) ≤ 17180000261 * ((L / μ) * M) := by
    have hceil : (Nat.ceil (8192 / (μ * sapdTauY L σ ε)) : ℝ) <
        8192 * (1 / (μ * sapdTauY L σ ε)) + 1 := by
      simpa [div_eq_mul_inv, one_div] using
        Nat.ceil_lt_add_one (by positivity : 0 ≤ 8192 / (μ * sapdTauY L σ ε))
    have hcast : (sapdCallsPerOuter L μ σ ε : ℝ) =
        3 + 2 * (Nat.ceil (8192 / (μ * sapdTauY L σ ε)) : ℝ) := by
      simp [sapdCallsPerOuter, sapdInnerSteps]; ring
    have h16384 : 2 * (8192 * (1 / (μ * sapdTauY L σ ε))) ≤
        16384 * (1048584 * ((L / μ) * M)) := by
      calc 2 * (8192 * (1 / (μ * sapdTauY L σ ε)))
          = 16384 * (1 / (μ * sapdTauY L σ ε)) := by ring
        _ ≤ 16384 * (1048584 * ((L / μ) * M)) :=
          mul_le_mul_of_nonneg_left hinv_ty (by norm_num)
    linarith
  have hout_le : ((sapdOuterSteps L G ε + 1 : ℕ) : ℝ) ≤ 34 * (1 + L * G / ε ^ 2) := by
    have hceil : (Nat.ceil (32 * L * G / ε ^ 2) : ℝ) < 32 * (L * G / ε ^ 2) + 1 := by
      simpa [mul_assoc, mul_div_assoc] using
        Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * L * G / ε ^ 2)
    have hcast : ((sapdOuterSteps L G ε + 1 : ℕ) : ℝ) =
        (Nat.ceil (32 * L * G / ε ^ 2) : ℝ) + 1 := by
      simp [sapdOuterSteps]
    have hnonneg : 0 ≤ L * G / ε ^ 2 := by positivity
    linarith
  have hprod : (sapdPlusCallBudget L μ G σ ε : ℝ) =
      ((sapdOuterSteps L G ε + 1 : ℕ) : ℝ) * (sapdCallsPerOuter L μ σ ε : ℝ) := by
    simp [sapdPlusCallBudget]
  rw [hprod]; unfold sapdComplexityConst
  calc ((sapdOuterSteps L G ε + 1 : ℕ) : ℝ) * (sapdCallsPerOuter L μ σ ε : ℝ)
      ≤ (34 * (1 + L * G / ε ^ 2)) * (17180000261 * ((L / μ) * M)) :=
        mul_le_mul hout_le hin_le (Nat.cast_nonneg _) (by positivity)
    _ ≤ 917504000000 * (L / μ) * M * (1 + L * G / ε ^ 2) := by
        nlinarith [mul_pos (div_pos hL hμ) (zero_lt_one.trans_le h1M),
          show (0 : ℝ) < 1 + L * G / ε ^ 2 by positivity]

end Parameters

/-! ### 2. Explicit Measurable Zero-Respecting SAPD+ Algorithm -/

section Algorithm

/-- Canonical extended-real lower box bounds extracted from `IsBoundedBox Y`. -/
def sapdBoxLower {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) : Fin dy → EReal :=
  fun i ↦ (Classical.choose hY i : EReal)

/-- Canonical extended-real upper box bounds extracted from `IsBoundedBox Y`. -/
def sapdBoxUpper {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) : Fin dy → EReal :=
  fun i ↦ (Classical.choose (Classical.choose_spec hY) i : EReal)

/-- Origin containment in the canonical box bounds of `IsBoundedBox Y`. -/
theorem sapdBox_zero_mem {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) (i : Fin dy) :
    sapdBoxLower hY i ≤ 0 ∧ 0 ≤ sapdBoxUpper hY i := by
  have hlu := (Classical.choose_spec (Classical.choose_spec hY)).1 i
  exact ⟨EReal.coe_le_coe_iff.mpr hlu.1, EReal.coe_le_coe_iff.mpr hlu.2⟩

/-- Extended-box validity for `(sapdBoxLower hY, sapdBoxUpper hY)`. -/
theorem sapdBox_isExtendedBox {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) :
    BoxProjection.IsExtendedBox (sapdBoxLower hY) (sapdBoxUpper hY) := by
  intro i
  have hlu := (Classical.choose_spec (Classical.choose_spec hY)).1 i
  exact ⟨EReal.coe_le_coe_iff.mpr (hlu.1.trans hlu.2), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Representation `Y = BoxProjection.extendedBox (sapdBoxLower hY) (sapdBoxUpper hY)`. -/
theorem sapdBox_eq {dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) :
    Y = BoxProjection.extendedBox (sapdBoxLower hY) (sapdBoxUpper hY) :=
  (Classical.choose_spec (Classical.choose_spec hY)).2

/-- Internal execution state of SAPD+ tracking the outer stage `outerIdx`, inner step `innerIdx`,
phase `0` (stage anchor query `(x^k, y^k)`), `1` (half-step query `(x_t, y_{t+1})`), or `2`
(full-step query `(x_{t+1}, y_{t+1})`), iterates, dual gradient memory, and ergodic accumulators. -/
structure SapdState (dx dy : ℕ) where
  /-- Current outer proximal-point stage `k`. -/
  outerIdx : ℕ
  /-- Current inner SAPD iteration `t`. -/
  innerIdx : ℕ
  /-- Current oracle-call phase within inner step `t`. -/
  phase : Fin 3
  /-- Current outer primal center `x^k`. -/
  xOuter : EuclideanSpace ℝ (Fin dx)
  /-- Current outer dual center `y^k`. -/
  yOuter : EuclideanSpace ℝ (Fin dy)
  /-- Current inner primal iterate `x_t`. -/
  xCur : EuclideanSpace ℝ (Fin dx)
  /-- Current inner dual iterate `y_t`. -/
  yCur : EuclideanSpace ℝ (Fin dy)
  /-- Next inner dual iterate `y_{t+1}`. -/
  yNext : EuclideanSpace ℝ (Fin dy)
  /-- Previous inner dual stochastic gradient `\tilde{g}_y^{t-1}`. -/
  gyPrev : EuclideanSpace ℝ (Fin dy)
  /-- Current inner dual stochastic gradient `\tilde{g}_y^t`. -/
  gyCur : EuclideanSpace ℝ (Fin dy)
  /-- Weighted inner primal sum `∑_{j < t} θ^{-(j+1)} x_{j+1}`. -/
  sumX : EuclideanSpace ℝ (Fin dx)
  /-- Weighted inner dual sum `∑_{j < t} θ^{-(j+1)} y_{j+1}`. -/
  sumY : EuclideanSpace ℝ (Fin dy)
  /-- Accumulated inner weight `∑_{j < t} θ^{-(j+1)}`. -/
  sumW : ℝ
  /-- Recorded outer primal iterates `x^0, x^1, ...`. -/
  outerHist : ℕ → EuclideanSpace ℝ (Fin dx)

/-- Initial SAPD+ state at `(x^0, y^0) = (0, 0)`. -/
def sapdInitState (dx dy : ℕ) : SapdState dx dy where
  outerIdx := 0
  innerIdx := 0
  phase := 0
  xOuter := 0
  yOuter := 0
  xCur := 0
  yCur := 0
  yNext := 0
  gyPrev := 0
  gyCur := 0
  sumX := 0
  sumY := 0
  sumW := 0
  outerHist := fun _ ↦ 0

/-- Primal query emitted from `st : SapdState dx dy` (`0` after `K + 1` outer stages). -/
def sapdStateQueryX {dx dy : ℕ} (K : ℕ) (st : SapdState dx dy) : EuclideanSpace ℝ (Fin dx) :=
  if K < st.outerIdx then 0
  else if st.phase = 0 then st.xOuter
  else st.xCur

/-- Dual query emitted from `st : SapdState dx dy` (`0` after `K + 1` outer stages). -/
def sapdStateQueryY {dx dy : ℕ} (K : ℕ) (st : SapdState dx dy) : EuclideanSpace ℝ (Fin dy) :=
  if K < st.outerIdx then 0
  else if st.phase = 0 then st.yOuter
  else if st.phase = 1 then st.yNext
  else st.yCur

/-- Single-step state transition of SAPD+ upon receiving an oracle response `(gx, gy)`. -/
def sapdStepState {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (l u : Fin dy → EReal) (st : SapdState dx dy)
    (g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) : SapdState dx dy :=
  if K < st.outerIdx then st
  else if st.phase = 0 then
    if N_in = 0 then
      { st with
        outerIdx := st.outerIdx + 1
        outerHist := Function.update st.outerHist (st.outerIdx + 1) st.xOuter }
    else
      let s₀ := (1 + θ) • g.2 - θ • g.2
      let y₁ := BoxProjection.extendedEuclideanBoxProj l u (st.yOuter + τ_y • s₀)
      { st with
        innerIdx := 0
        phase := 1
        xCur := st.xOuter
        yCur := st.yOuter
        yNext := y₁
        gyPrev := g.2
        gyCur := g.2
        sumX := 0
        sumY := 0
        sumW := 0 }
  else if st.phase = 1 then
    let c := 1 / (1 + 2 * L * τ_x)
    let x₁ := c • (st.xCur - τ_x • g.1 + (2 * L * τ_x) • st.xOuter)
    { st with
      phase := 2
      xCur := x₁
      yCur := st.yNext }
  else
    let w := (θ⁻¹) ^ (st.innerIdx + 1)
    let sumX' := st.sumX + w • st.xCur
    let sumY' := st.sumY + w • st.yCur
    let sumW' := st.sumW + w
    if st.innerIdx + 1 < N_in then
      let sNext := (1 + θ) • g.2 - θ • st.gyCur
      let yNext' := BoxProjection.extendedEuclideanBoxProj l u (st.yCur + τ_y • sNext)
      { st with
        innerIdx := st.innerIdx + 1
        phase := 1
        yNext := yNext'
        gyPrev := st.gyCur
        gyCur := g.2
        sumX := sumX'
        sumY := sumY'
        sumW := sumW' }
    else
      let xOut' := (1 / sumW') • sumX'
      let yOut' := (1 / sumW') • sumY'
      { outerIdx := st.outerIdx + 1
        innerIdx := 0
        phase := 0
        xOuter := xOut'
        yOuter := yOut'
        xCur := xOut'
        yCur := yOut'
        yNext := yOut'
        gyPrev := 0
        gyCur := 0
        sumX := 0
        sumY := 0
        sumW := 0
        outerHist := Function.update st.outerHist (st.outerIdx + 1) xOut' }

/-- State of SAPD+ after processing the length-`s` prefix of oracle responses `hist`. -/
def sapdRunState {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (l u : Fin dy → EReal) :
    (s : ℕ) → (Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) → SapdState dx dy
  | 0, _ => sapdInitState dx dy
  | s + 1, hist =>
    sapdStepState K N_in L τ_x τ_y θ l u
      (sapdRunState K N_in L τ_x τ_y θ l u s (Fin.init hist))
      (hist (Fin.last s))

/-- The stage, inner, phase, and weight counters of `sapdRunState` are deterministic. -/
theorem sapdRunState_counters_eq {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (l u : Fin dy → EReal) (s : ℕ)
    (hist₁ hist₂ : Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    (sapdRunState K N_in L τ_x τ_y θ l u s hist₁).outerIdx =
        (sapdRunState K N_in L τ_x τ_y θ l u s hist₂).outerIdx ∧
      (sapdRunState K N_in L τ_x τ_y θ l u s hist₁).innerIdx =
        (sapdRunState K N_in L τ_x τ_y θ l u s hist₂).innerIdx ∧
      (sapdRunState K N_in L τ_x τ_y θ l u s hist₁).phase =
        (sapdRunState K N_in L τ_x τ_y θ l u s hist₂).phase ∧
      (sapdRunState K N_in L τ_x τ_y θ l u s hist₁).sumW =
        (sapdRunState K N_in L τ_x τ_y θ l u s hist₂).sumW := by
  induction s with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (Fin.init hist₁) (Fin.init hist₂)
    simp only [sapdRunState, sapdStepState, h1, h2, h3, h4]
    split_ifs <;> simp [h1, h2, h3, h4]

/-- Tuple projection of all continuous vector/function fields of `SapdState`. -/
def sapdTuple {dx dy : ℕ} (st : SapdState dx dy) :=
  (st.xOuter, st.yOuter, st.xCur, st.yCur, st.yNext, st.gyPrev, st.gyCur,
    st.sumX, st.sumY, st.outerHist)

private lemma measurable_sapdTuple_mk {α : Type*} [MeasurableSpace α] {dx dy : ℕ}
    {f1 f3 f8 : α → EuclideanSpace ℝ (Fin dx)} {f2 f4 f5 f6 f7 f9 : α → EuclideanSpace ℝ (Fin dy)}
    {f10 : α → ℕ → EuclideanSpace ℝ (Fin dx)}
    (h1 : Measurable f1) (h2 : Measurable f2) (h3 : Measurable f3) (h4 : Measurable f4)
    (h5 : Measurable f5) (h6 : Measurable f6) (h7 : Measurable f7) (h8 : Measurable f8)
    (h9 : Measurable f9) (h10 : Measurable f10) :
    Measurable (fun a ↦ (f1 a, f2 a, f3 a, f4 a, f5 a, f6 a, f7 a, f8 a, f9 a, f10 a)) :=
  h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk
    (h6.prodMk (h7.prodMk (h8.prodMk (h9.prodMk h10))))))))

/-- Measurability of all state fields of `sapdRunState` as a function of the response history. -/
theorem measurable_sapdRunState_fields {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (l u : Fin dy → EReal) (s : ℕ) :
    Measurable (fun hist : Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      sapdTuple (sapdRunState K N_in L τ_x τ_y θ l u s hist)) := by
  have hproj : Measurable (BoxProjection.extendedEuclideanBoxProj l u) :=
    (BoxProjection.continuous_extendedEuclideanBoxProj l u).measurable
  induction s with
  | zero => dsimp only [sapdTuple, sapdRunState, sapdInitState]; exact measurable_const
  | succ m ih =>
    let Hist := Fin (m + 1) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)
    let st0 : SapdState dx dy := sapdRunState K N_in L τ_x τ_y θ l u m (fun _ ↦ 0)
    have hinit : Measurable (Fin.init : Hist → Fin m →
        EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i)
    have hprev := ih.comp hinit
    let s1 := measurable_snd.comp hprev; let s2 := measurable_snd.comp s1
    let s3 := measurable_snd.comp s2; let s4 := measurable_snd.comp s3
    let s5 := measurable_snd.comp s4; let s6 := measurable_snd.comp s5
    let s7 := measurable_snd.comp s6; let s8 := measurable_snd.comp s7
    have hxOuter := measurable_fst.comp hprev; have hyOuter := measurable_fst.comp s1
    have hxCur := measurable_fst.comp s2; have hyCur := measurable_fst.comp s3
    have hyNext := measurable_fst.comp s4; have hgyPrev := measurable_fst.comp s5
    have hgyCur := measurable_fst.comp s6; have hsumX := measurable_fst.comp s7
    have hsumY := measurable_fst.comp s8; have houterHist := measurable_snd.comp s8
    have hlast : Measurable (fun hist : Hist ↦ hist (Fin.last m)) :=
      measurable_pi_apply (Fin.last m)
    have hlast1 := measurable_fst.comp hlast; have hlast2 := measurable_snd.comp hlast
    have hupd : ∀ (k : ℕ) (f : Hist → ℕ → EuclideanSpace ℝ (Fin dx))
        (v : Hist → EuclideanSpace ℝ (Fin dx)), Measurable f → Measurable v →
        Measurable (fun hist ↦ Function.update (f hist) k (v hist)) := by
      intro k f v hf hv; rw [measurable_pi_iff]; intro j
      by_cases hjk : j = k
      · subst hjk; simpa using hv
      · have heq : (fun hist ↦ Function.update (f hist) k (v hist) j) = fun hist ↦ f hist j :=
          funext fun hist ↦ Function.update_of_ne hjk _ _
        rw [heq]; exact (measurable_pi_apply j).comp hf
    let w := (θ⁻¹) ^ (st0.innerIdx + 1)
    have hsumX' := hsumX.add (hxCur.const_smul w)
    have hsumY' := hsumY.add (hyCur.const_smul w)
    have hfun : (fun hist : Hist ↦ sapdTuple (sapdRunState K N_in L τ_x τ_y θ l u (m + 1) hist)) =
        fun hist ↦
          let st := sapdRunState K N_in L τ_x τ_y θ l u m (Fin.init hist)
          let g := hist (Fin.last m)
          if K < st0.outerIdx then sapdTuple st
          else if st0.phase = 0 then
            if N_in = 0 then
              (st.xOuter, st.yOuter, st.xCur, st.yCur, st.yNext, st.gyPrev, st.gyCur,
                st.sumX, st.sumY, Function.update st.outerHist (st0.outerIdx + 1) st.xOuter)
            else
              let y₁ := BoxProjection.extendedEuclideanBoxProj l u
                (st.yOuter + τ_y • ((1 + θ) • g.2 - θ • g.2))
              (st.xOuter, st.yOuter, st.xOuter, st.yOuter, y₁, g.2, g.2, 0, 0, st.outerHist)
          else if st0.phase = 1 then
            let x₁ := (1 / (1 + 2 * L * τ_x)) •
              (st.xCur - τ_x • g.1 + (2 * L * τ_x) • st.xOuter)
            (st.xOuter, st.yOuter, x₁, st.yNext, st.yNext, st.gyPrev, st.gyCur,
              st.sumX, st.sumY, st.outerHist)
          else
            let sumX' := st.sumX + w • st.xCur
            let sumY' := st.sumY + w • st.yCur
            if st0.innerIdx + 1 < N_in then
              let yNext' := BoxProjection.extendedEuclideanBoxProj l u
                (st.yCur + τ_y • ((1 + θ) • g.2 - θ • st.gyCur))
              (st.xOuter, st.yOuter, st.xCur, st.yCur, yNext', st.gyCur, g.2,
                sumX', sumY', st.outerHist)
            else
              let xOut' := (1 / (st0.sumW + w)) • sumX'
              let yOut' := (1 / (st0.sumW + w)) • sumY'
              (xOut', yOut', xOut', yOut', yOut', 0, 0, 0, 0,
                Function.update st.outerHist (st0.outerIdx + 1) xOut') := by
      funext hist
      obtain ⟨h1, h2, h3, h4⟩ :=
        sapdRunState_counters_eq K N_in L τ_x τ_y θ l u m (Fin.init hist) (fun _ ↦ 0)
      simp only [sapdTuple, sapdRunState, sapdStepState, h1, h2, h3, h4]
      split_ifs <;> rfl
    rw [hfun]; split_ifs
    · exact hprev
    · exact measurable_sapdTuple_mk hxOuter hyOuter hxCur hyCur hyNext hgyPrev hgyCur
        hsumX hsumY (hupd _ _ _ houterHist hxOuter)
    · have hy1 := hproj.comp
        (hyOuter.add (((hlast2.const_smul (1 + θ)).sub (hlast2.const_smul θ)).const_smul τ_y))
      exact measurable_sapdTuple_mk hxOuter hyOuter hxOuter hyOuter hy1 hlast2 hlast2
        measurable_const measurable_const houterHist
    · have hx1 := ((hxCur.sub (hlast1.const_smul τ_x)).add
        (hxOuter.const_smul (2 * L * τ_x))).const_smul (1 / (1 + 2 * L * τ_x))
      exact measurable_sapdTuple_mk hxOuter hyOuter hx1 hyNext hyNext hgyPrev hgyCur
        hsumX hsumY houterHist
    · have hyNext' := hproj.comp
        (hyCur.add (((hlast2.const_smul (1 + θ)).sub (hgyCur.const_smul θ)).const_smul τ_y))
      exact measurable_sapdTuple_mk hxOuter hyOuter hxCur hyCur hyNext' hgyCur hlast2
        hsumX' hsumY' houterHist
    · have hxOut' := hsumX'.const_smul (1 / (st0.sumW + w))
      have hyOut' := hsumY'.const_smul (1 / (st0.sumW + w))
      exact measurable_sapdTuple_mk hxOut' hyOut' hxOut' hyOut' hyOut' measurable_const
        measurable_const measurable_const measurable_const (hupd _ _ _ houterHist hxOut')

/-- Support and dual-box invariance predicate for `SapdState`. -/
structure ValidSapdState {dx dy : ℕ} (Y : Set (EuclideanSpace ℝ (Fin dy)))
    (Sx : Set (Fin dx)) (Sy : Set (Fin dy)) (st : SapdState dx dy) : Prop where
  yOuter_mem : st.yOuter ∈ Y
  yCur_mem : st.yCur ∈ Y
  yNext_mem : st.yNext ∈ Y
  sumW_nonneg : 0 ≤ st.sumW
  sumY_eq_zero : st.sumW = 0 → st.sumY = 0
  sumY_scaled_mem : 0 < st.sumW → (1 / st.sumW) • st.sumY ∈ Y
  supp_xOuter : vecSupp st.xOuter ⊆ Sx
  supp_yOuter : vecSupp st.yOuter ⊆ Sy
  supp_xCur : vecSupp st.xCur ⊆ Sx
  supp_yCur : vecSupp st.yCur ⊆ Sy
  supp_yNext : vecSupp st.yNext ⊆ Sy
  supp_gyPrev : vecSupp st.gyPrev ⊆ Sy
  supp_gyCur : vecSupp st.gyCur ⊆ Sy
  supp_sumX : vecSupp st.sumX ⊆ Sx
  supp_sumY : vecSupp st.sumY ⊆ Sy
  supp_outerHist : ∀ k, vecSupp (st.outerHist k) ⊆ Sx

private lemma validSapdState_mono {dx dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    {Sx Sx' : Set (Fin dx)} {Sy Sy' : Set (Fin dy)} {st : SapdState dx dy}
    (h : ValidSapdState Y Sx Sy st) (hx : Sx ⊆ Sx') (hy : Sy ⊆ Sy') :
    ValidSapdState Y Sx' Sy' st :=
  { h with
    supp_xOuter := h.supp_xOuter.trans hx, supp_yOuter := h.supp_yOuter.trans hy
    supp_xCur := h.supp_xCur.trans hx, supp_yCur := h.supp_yCur.trans hy
    supp_yNext := h.supp_yNext.trans hy, supp_gyPrev := h.supp_gyPrev.trans hy
    supp_gyCur := h.supp_gyCur.trans hy, supp_sumX := h.supp_sumX.trans hx
    supp_sumY := h.supp_sumY.trans hy, supp_outerHist := fun k ↦ (h.supp_outerHist k).trans hx }

private lemma validSapdState_init {dx dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (h0 : (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y) :
    ValidSapdState Y ∅ ∅ (sapdInitState dx dy) where
  yOuter_mem := h0
  yCur_mem := h0
  yNext_mem := h0
  sumW_nonneg := le_rfl
  sumY_eq_zero _ := rfl
  sumY_scaled_mem h := (lt_irrefl 0 h).elim
  supp_xOuter := by simp [sapdInitState]
  supp_yOuter := by simp [sapdInitState]
  supp_xCur := by simp [sapdInitState]
  supp_yCur := by simp [sapdInitState]
  supp_yNext := by simp [sapdInitState]
  supp_gyPrev := by simp [sapdInitState]
  supp_gyCur := by simp [sapdInitState]
  supp_sumX := by simp [sapdInitState]
  supp_sumY := by simp [sapdInitState]
  supp_outerHist _ := by simp [sapdInitState]

private lemma vecSupp_sub_subset {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    vecSupp (u - v) ⊆ vecSupp u ∪ vecSupp v := by
  rw [sub_eq_add_neg]; exact (vecSupp_add_subset u (-v)).trans (by rw [vecSupp_neg])

private lemma mem_extendedBox_weighted_add {dy : ℕ} {lE uE : Fin dy → EReal}
    {sumY yCur : EuclideanSpace ℝ (Fin dy)} {sumW w : ℝ}
    (hw_pos : 0 < w) (hsumW_nonneg : 0 ≤ sumW) (hsumY0 : sumW = 0 → sumY = 0)
    (hsumY_mem : 0 < sumW → (1 / sumW) • sumY ∈ BoxProjection.extendedBox lE uE)
    (hyCur_mem : yCur ∈ BoxProjection.extendedBox lE uE) :
    (1 / (sumW + w)) • (sumY + w • yCur) ∈ BoxProjection.extendedBox lE uE := by
  have hsumW'_pos : 0 < sumW + w := add_pos_of_nonneg_of_pos hsumW_nonneg hw_pos
  by_cases h0 : sumW = 0
  · have heq : (1 / (sumW + w)) • (sumY + w • yCur) = yCur := by
      simp only [h0, hsumY0 h0, zero_add, smul_smul, one_div_mul_cancel hw_pos.ne', one_smul]
    rw [heq]; exact hyCur_mem
  · have hpos : 0 < sumW := lt_of_le_of_ne hsumW_nonneg (Ne.symm h0)
    have hcomb : (1 / (sumW + w)) • (sumY + w • yCur) =
        (sumW / (sumW + w)) • ((1 / sumW) • sumY) + (w / (sumW + w)) • yCur := by
      simp only [smul_add, smul_smul]; congr 1
      · congr 1; field_simp
      · congr 1; ring
    rw [hcomb]
    exact BoxProjection.convex_extendedBox lE uE (hsumY_mem hpos) hyCur_mem
      (div_nonneg hsumW_nonneg hsumW'_pos.le) (div_nonneg hw_pos.le hsumW'_pos.le)
      (by rw [← add_div, div_self hsumW'_pos.ne'])

private lemma vecSupp_proj_update {dy : ℕ} {lE uE : Fin dy → EReal}
    (h0E : ∀ i, lE i ≤ 0 ∧ 0 ≤ uE i) {Sy : Set (Fin dy)}
    {y g1 g2 : EuclideanSpace ℝ (Fin dy)} (hy : vecSupp y ⊆ Sy)
    (hg1 : vecSupp g1 ⊆ Sy) (hg2 : vecSupp g2 ⊆ Sy) (τ θ : ℝ) :
    vecSupp (BoxProjection.extendedEuclideanBoxProj lE uE
      (y + τ • ((1 + θ) • g1 - θ • g2))) ⊆ Sy :=
  (vecSupp_extendedEuclideanBoxProj_subset h0E _).trans ((vecSupp_add_subset _ _).trans
    (union_subset hy ((vecSupp_smul_subset _ _).trans ((vecSupp_sub_subset _ _).trans
      (union_subset ((vecSupp_smul_subset _ _).trans hg1) ((vecSupp_smul_subset _ _).trans hg2))))))

private lemma validSapdState_step {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (hθ : 0 < θ) {lE uE : Fin dy → EReal}
    (hbox : BoxProjection.IsExtendedBox lE uE) (h0E : ∀ i, lE i ≤ 0 ∧ 0 ≤ uE i)
    {Sx : Set (Fin dx)} {Sy : Set (Fin dy)} {st : SapdState dx dy}
    (hst : ValidSapdState (BoxProjection.extendedBox lE uE) Sx Sy st)
    (g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ValidSapdState (BoxProjection.extendedBox lE uE)
      (Sx ∪ vecSupp g.1) (Sy ∪ vecSupp g.2)
      (sapdStepState K N_in L τ_x τ_y θ lE uE st g) := by
  have hst' := validSapdState_mono hst
    (Set.subset_union_left (t := vecSupp g.1)) (Set.subset_union_left (t := vecSupp g.2))
  simp only [sapdStepState]
  split_ifs with hK hp0 hN hp1 hNin
  · exact hst'
  · refine { hst' with supp_outerHist := fun k ↦ ?_ }
    by_cases hk : k = st.outerIdx + 1
    · subst hk; simpa using hst'.supp_xOuter
    · simp [hk, hst'.supp_outerHist]
  · exact { yOuter_mem := hst'.yOuter_mem, yCur_mem := hst'.yOuter_mem
            yNext_mem := BoxProjection.extendedEuclideanBoxProj_mem hbox _
            sumW_nonneg := le_rfl, sumY_eq_zero := fun _ ↦ rfl
            sumY_scaled_mem := fun h ↦ (lt_irrefl 0 h).elim
            supp_xOuter := hst'.supp_xOuter, supp_yOuter := hst'.supp_yOuter
            supp_xCur := hst'.supp_xOuter, supp_yCur := hst'.supp_yOuter
            supp_yNext := vecSupp_proj_update h0E hst'.supp_yOuter
              Set.subset_union_right Set.subset_union_right τ_y θ
            supp_gyPrev := Set.subset_union_right, supp_gyCur := Set.subset_union_right
            supp_sumX := by simp, supp_sumY := by simp, supp_outerHist := hst'.supp_outerHist }
  · have hx₁_supp : vecSupp ((1 / (1 + 2 * L * τ_x)) •
        (st.xCur - τ_x • g.1 + (2 * L * τ_x) • st.xOuter)) ⊆ Sx ∪ vecSupp g.1 :=
      (vecSupp_smul_subset _ _).trans ((vecSupp_add_subset _ _).trans (union_subset
        ((vecSupp_sub_subset _ _).trans (union_subset hst'.supp_xCur
          ((vecSupp_smul_subset _ _).trans Set.subset_union_right)))
        ((vecSupp_smul_subset _ _).trans hst'.supp_xOuter)))
    exact { hst' with
            yCur_mem := hst'.yNext_mem, supp_xCur := hx₁_supp, supp_yCur := hst'.supp_yNext }
  · set w := (θ⁻¹) ^ (st.innerIdx + 1)
    have hw_pos : 0 < w := pow_pos (inv_pos.mpr hθ) _
    have hsumW'_pos : 0 < st.sumW + w := add_pos_of_nonneg_of_pos hst'.sumW_nonneg hw_pos
    have hsumY'_mem := mem_extendedBox_weighted_add hw_pos hst'.sumW_nonneg hst'.sumY_eq_zero
      hst'.sumY_scaled_mem hst'.yCur_mem
    exact { hst' with
            yNext_mem := BoxProjection.extendedEuclideanBoxProj_mem hbox _
            sumW_nonneg := hsumW'_pos.le, sumY_eq_zero := fun h ↦ (hsumW'_pos.ne' h).elim
            sumY_scaled_mem := fun _ ↦ hsumY'_mem
            supp_yNext := vecSupp_proj_update h0E hst'.supp_yCur
              Set.subset_union_right hst'.supp_gyCur τ_y θ
            supp_gyPrev := hst'.supp_gyCur, supp_gyCur := Set.subset_union_right
            supp_sumX := (vecSupp_add_subset _ _).trans
              (union_subset hst'.supp_sumX ((vecSupp_smul_subset _ _).trans hst'.supp_xCur))
            supp_sumY := (vecSupp_add_subset _ _).trans
              (union_subset hst'.supp_sumY ((vecSupp_smul_subset _ _).trans hst'.supp_yCur)) }
  · set w := (θ⁻¹) ^ (st.innerIdx + 1)
    have hw_pos : 0 < w := pow_pos (inv_pos.mpr hθ) _
    have hsumY'_mem := mem_extendedBox_weighted_add hw_pos hst'.sumW_nonneg hst'.sumY_eq_zero
      hst'.sumY_scaled_mem hst'.yCur_mem
    have hsx : vecSupp ((1 / (st.sumW + w)) • (st.sumX + w • st.xCur)) ⊆ Sx ∪ vecSupp g.1 :=
      (vecSupp_smul_subset _ _).trans ((vecSupp_add_subset _ _).trans
        (union_subset hst'.supp_sumX ((vecSupp_smul_subset _ _).trans hst'.supp_xCur)))
    have hsy : vecSupp ((1 / (st.sumW + w)) • (st.sumY + w • st.yCur)) ⊆ Sy ∪ vecSupp g.2 :=
      (vecSupp_smul_subset _ _).trans ((vecSupp_add_subset _ _).trans
        (union_subset hst'.supp_sumY ((vecSupp_smul_subset _ _).trans hst'.supp_yCur)))
    exact { yOuter_mem := hsumY'_mem, yCur_mem := hsumY'_mem, yNext_mem := hsumY'_mem
            sumW_nonneg := le_rfl, sumY_eq_zero := fun _ ↦ rfl
            sumY_scaled_mem := fun h ↦ (lt_irrefl 0 h).elim
            supp_xOuter := hsx, supp_yOuter := hsy, supp_xCur := hsx, supp_yCur := hsy
            supp_yNext := hsy, supp_gyPrev := by simp, supp_gyCur := by simp
            supp_sumX := by simp, supp_sumY := by simp
            supp_outerHist := fun k ↦ by
              by_cases hk : k = st.outerIdx + 1
              · subst hk; simpa using hsx
              · simp [hk, hst'.supp_outerHist] }

/-- Dual-box feasibility and zero-respecting coordinate support invariant across `sapdRunState`. -/
theorem validSapdState_runState {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (hθ : 0 < θ) {lE uE : Fin dy → EReal}
    (hbox : BoxProjection.IsExtendedBox lE uE) (h0E : ∀ i, lE i ≤ 0 ∧ 0 ≤ uE i) (s : ℕ)
    (hist : Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ValidSapdState (BoxProjection.extendedBox lE uE)
      (⋃ r : Fin s, vecSupp (hist r).1) (⋃ r : Fin s, vecSupp (hist r).2)
      (sapdRunState K N_in L τ_x τ_y θ lE uE s hist) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin dy)) ∈ BoxProjection.extendedBox lE uE := fun i ↦ h0E i
  have hunion : ∀ {d : ℕ} (m : ℕ) (f : Fin (m + 1) → EuclideanSpace ℝ (Fin d)),
      (⋃ r : Fin m, vecSupp (Fin.init f r)) ∪ vecSupp (f (Fin.last m)) =
        ⋃ r : Fin (m + 1), vecSupp (f r) := by
    intro d m f; ext i; simp only [mem_union, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr⟩ | hr); exacts [⟨Fin.castSucc r, hr⟩, ⟨Fin.last m, hr⟩]
    · rintro ⟨r, hr⟩; exact Fin.lastCases (fun h ↦ Or.inr h) (fun j h ↦ Or.inl ⟨j, h⟩) r hr
  induction s with
  | zero =>
    have he1 : (⋃ r : Fin 0, vecSupp (hist r).1) = ∅ := by ext; simp
    have he2 : (⋃ r : Fin 0, vecSupp (hist r).2) = ∅ := by ext; simp
    rw [he1, he2]; exact validSapdState_init h0
  | succ m ih =>
    have hstep := validSapdState_step K N_in L τ_x τ_y θ hθ hbox h0E (ih (Fin.init hist))
      (hist (Fin.last m))
    have hux := hunion m (fun r ↦ (hist r).1)
    have huy := hunion m (fun r ↦ (hist r).2)
    change ValidSapdState _
      ((⋃ r, vecSupp (Fin.init (fun r ↦ (hist r).1) r)) ∪
        vecSupp ((fun r ↦ (hist r).1) (Fin.last m)))
      ((⋃ r, vecSupp (Fin.init (fun r ↦ (hist r).2) r)) ∪
        vecSupp ((fun r ↦ (hist r).2) (Fin.last m))) _ at hstep
    rw [hux, huy] at hstep
    exact hstep

/-- Measurability of the primal query generated by `sapdRunState`. -/
theorem measurable_sapdStateQueryX {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (l u : Fin dy → EReal) (s : ℕ) :
    Measurable (fun hist : Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      sapdStateQueryX K (sapdRunState K N_in L τ_x τ_y θ l u s hist)) := by
  let Hist := Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)
  let st0 : SapdState dx dy := sapdRunState K N_in L τ_x τ_y θ l u s (fun _ ↦ 0)
  have hprev := measurable_sapdRunState_fields (dx := dx) (dy := dy) K N_in L τ_x τ_y θ l u s
  have heq : (fun hist : Hist ↦ sapdStateQueryX K (sapdRunState K N_in L τ_x τ_y θ l u s hist)) =
      fun hist : Hist ↦ if K < st0.outerIdx then 0
        else if st0.phase = 0 then (sapdRunState K N_in L τ_x τ_y θ l u s hist).xOuter
        else (sapdRunState K N_in L τ_x τ_y θ l u s hist).xCur := by
    funext hist
    obtain ⟨h1, _, h3, _⟩ := sapdRunState_counters_eq K N_in L τ_x τ_y θ l u s hist (fun _ ↦ 0)
    dsimp only [sapdStateQueryX]
    rw [h1, h3]
  rw [heq]; split_ifs
  exacts [measurable_const, measurable_fst.comp hprev,
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hprev))]

/-- Measurability of the dual query generated by `sapdRunState`. -/
theorem measurable_sapdStateQueryY {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (l u : Fin dy → EReal) (s : ℕ) :
    Measurable (fun hist : Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) ↦
      sapdStateQueryY K (sapdRunState K N_in L τ_x τ_y θ l u s hist)) := by
  let Hist := Fin s → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)
  let st0 : SapdState dx dy := sapdRunState K N_in L τ_x τ_y θ l u s (fun _ ↦ 0)
  have hprev := measurable_sapdRunState_fields (dx := dx) (dy := dy) K N_in L τ_x τ_y θ l u s
  have heq : (fun hist : Hist ↦ sapdStateQueryY K (sapdRunState K N_in L τ_x τ_y θ l u s hist)) =
      fun hist : Hist ↦ if K < st0.outerIdx then 0
        else if st0.phase = 0 then (sapdRunState K N_in L τ_x τ_y θ l u s hist).yOuter
        else if st0.phase = 1 then (sapdRunState K N_in L τ_x τ_y θ l u s hist).yNext
        else (sapdRunState K N_in L τ_x τ_y θ l u s hist).yCur := by
    funext hist
    obtain ⟨h1, _, h3, _⟩ := sapdRunState_counters_eq K N_in L τ_x τ_y θ l u s hist (fun _ ↦ 0)
    dsimp only [sapdStateQueryY]
    rw [h1, h3]
  rw [heq]; split_ifs
  exacts [measurable_const, measurable_fst.comp (measurable_snd.comp hprev),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp hprev)))),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp hprev)))]

/-- **SAPD+ zero-respecting algorithm**: runs `K + 1` outer
proximal-point stages (`K = sapdOuterSteps L G ε`) with `N_in = sapdInnerSteps L μ σ ε` inner
SAPD steps per stage on any bounded box `Y` containing `0`, padding any excess budget with origin
queries and outputting the uniformly selected outer iterate `x^J` (`J ~ Uniform(Fin (K + 1))`). -/
def sapdPlusAlg {dx dy : ℕ} (N : ℕ) {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (hY : IsBoundedBox Y) (L μ G σ ε : ℝ) : ZeroRespectingAlg dx dy N Y :=
  let lE : Fin dy → EReal := sapdBoxLower hY
  let uE : Fin dy → EReal := sapdBoxUpper hY
  let hbox := sapdBox_isExtendedBox hY
  let h0E := sapdBox_zero_mem hY
  let hY_eq := sapdBox_eq hY
  let K : ℕ := sapdOuterSteps L G ε
  let N_in : ℕ := sapdInnerSteps L μ σ ε
  let τ_x : ℝ := sapdTauX L σ ε
  let τ_y : ℝ := sapdTauY L σ ε
  let θ : ℝ := sapdTheta L μ σ ε
  have hθ_pos : 0 < θ := by dsimp only [θ]; rw [sapdTheta_eq_one]; exact zero_lt_one
  have h0Y : (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y := hY.isAdmissibleDomain.zero_mem
  { Ω₀ := Fin (K + 1)
    μ₀ := Measure.uniformOfFinset (Finset.univ : Finset (Fin (K + 1)))
    instIsProbabilityMeasure := ⟨by
      rw [Measure.uniformOfFinset_apply (s := (Finset.univ : Finset (Fin (K + 1))))]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one]
      exact ENNReal.div_self (by positivity) (by simp)⟩
    queryX := fun t _ hist ↦
      sapdStateQueryX K (sapdRunState K N_in L τ_x τ_y θ lE uE t.1 hist)
    queryY := fun t _ hist ↦
      sapdStateQueryY K (sapdRunState K N_in L τ_x τ_y θ lE uE t.1 hist)
    out := fun J hist ↦
      (sapdRunState K N_in L τ_x τ_y θ lE uE N hist).outerHist J.1
    measurable_queryX := fun t ↦ (measurable_sapdStateQueryX K N_in L τ_x τ_y θ lE uE t.1).comp
      measurable_snd
    measurable_queryY := fun t ↦ (measurable_sapdStateQueryY K N_in L τ_x τ_y θ lE uE t.1).comp
      measurable_snd
    measurable_out := by
      have hprev := measurable_sapdRunState_fields (dx := dx) (dy := dy) K N_in L τ_x τ_y θ lE uE N
      have houterHist := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hprev))))))))
      intro s hs
      have hpre : (fun p : Fin (K + 1) × (Fin N →
          EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ↦
          (sapdRunState K N_in L τ_x τ_y θ lE uE N p.2).outerHist p.1.1) ⁻¹' s =
          ⋃ J : Fin (K + 1), ({J} : Set (Fin (K + 1))) ×ˢ
            ((fun hist ↦ (sapdRunState K N_in L τ_x τ_y θ lE uE N hist).outerHist J.1) ⁻¹' s) := by
        ext ⟨J, hist⟩; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun J ↦
        (measurableSet_singleton J).prod (((measurable_pi_apply J.1).comp houterHist) hs)
    queryY_mem := fun t _ hist ↦ by
      have hv := validSapdState_runState K N_in L τ_x τ_y θ hθ_pos hbox h0E t.1 hist
      simp only [sapdStateQueryY]; split_ifs
      exacts [h0Y, hY_eq ▸ hv.yOuter_mem, hY_eq ▸ hv.yNext_mem, hY_eq ▸ hv.yCur_mem]
    supp_queryX_subset := fun t _ hist ↦ by
      have hv := validSapdState_runState K N_in L τ_x τ_y θ hθ_pos hbox h0E t.1 hist
      simp only [sapdStateQueryX]; split_ifs
      exacts [by simp, hv.supp_xOuter, hv.supp_xCur]
    supp_queryY_subset := fun t _ hist ↦ by
      have hv := validSapdState_runState K N_in L τ_x τ_y θ hθ_pos hbox h0E t.1 hist
      simp only [sapdStateQueryY]; split_ifs
      exacts [by simp, hv.supp_yOuter, hv.supp_yNext, hv.supp_yCur]
    supp_out_subset := fun J hist ↦
      (validSapdState_runState K N_in L τ_x τ_y θ hθ_pos hbox h0E N hist).supp_outerHist J.1 }

end Algorithm

/-! ### 3. Inner SAPD Recurrence Sequences and Deterministic Stage Unrolling -/

section InnerRecurrence

/-- Dual stochastic gradient stream `g_y^{t}` for a single inner SAPD stage (`t = 0` uses the
anchor call `g_anchor.2`, while `t + 1` uses the full-step call `(g_end t).2`). -/
def sapdInnerGy {dx dy : ℕ}
    (g_anchor : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (g_end : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ℕ → EuclideanSpace ℝ (Fin dy)
  | 0 => g_anchor.2
  | t + 1 => (g_end t).2

/-- Inner SAPD primal iterate sequence `x_0, x_1, ...` for proximal center `xk`. -/
def sapdInnerX {dx dy : ℕ} (L τ_x : ℝ)
    (xk x_init : EuclideanSpace ℝ (Fin dx))
    (g_mid : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ℕ → EuclideanSpace ℝ (Fin dx)
  | 0 => x_init
  | t + 1 =>
    (1 / (1 + 2 * L * τ_x)) •
      (sapdInnerX L τ_x xk x_init g_mid t - τ_x • (g_mid t).1 + (2 * L * τ_x) • xk)

/-- Inner SAPD dual iterate sequence `y_0, y_1, ...` with momentum `θ = 1`. -/
def sapdInnerY {dx dy : ℕ} (τ_y : ℝ) (lE uE : Fin dy → EReal)
    (y_init : EuclideanSpace ℝ (Fin dy))
    (g_anchor : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (g_end : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ℕ → EuclideanSpace ℝ (Fin dy)
  | 0 => y_init
  | t + 1 =>
    BoxProjection.extendedEuclideanBoxProj lE uE
      (sapdInnerY τ_y lE uE y_init g_anchor g_end t +
        τ_y • (2 • sapdInnerGy g_anchor g_end t - sapdInnerGy g_anchor g_end (t - 1)))

/-- Virtual projected dual sequence `ỹ_0, ỹ_1, ...` used to control martingale noise in SAPD. -/
def sapdShadowY {dy : ℕ} (τ_y : ℝ) (lE uE : Fin dy → EReal)
    (y_init : EuclideanSpace ℝ (Fin dy)) (v : ℕ → EuclideanSpace ℝ (Fin dy)) :
    ℕ → EuclideanSpace ℝ (Fin dy)
  | 0 => y_init
  | t + 1 =>
    BoxProjection.extendedEuclideanBoxProj lE uE (sapdShadowY τ_y lE uE y_init v t + τ_y • v t)

private lemma sapdRunState_prefix_eq_of_eq {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (lE uE : Fin dy → EReal) {N : ℕ}
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    {a b : ℕ} (hab : a = b) (hb : b ≤ N) :
    sapdRunState K N_in L τ_x τ_y θ lE uE a (fun i : Fin a ↦ hist ⟨i.1, by omega⟩) =
      sapdRunState K N_in L τ_x τ_y θ lE uE b (fun i : Fin b ↦ hist ⟨i.1, by omega⟩) := by
  subst hab; rfl

/-- Exact unrolling of a single outer stage `k ≤ K` (`N_in = M + 1`, `θ = 1`) from step
`s₀ = k * (1 + 2 * (M + 1))` to `s₁ = (k + 1) * (1 + 2 * (M + 1))`. -/
theorem sapdRunState_stage_unroll {dx dy : ℕ} (K M : ℕ) (L τ_x τ_y : ℝ)
    (lE uE : Fin dy → EReal) {N : ℕ}
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    {k s₀ : ℕ} (hk : k ≤ K) (hsN : s₀ + (1 + 2 * (M + 1)) ≤ N)
    (hcnt :
      let st₀ := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE s₀ (fun i : Fin s₀ ↦ hist ⟨i.1, by omega⟩)
      st₀.outerIdx = k ∧ st₀.innerIdx = 0 ∧ st₀.phase = 0) :
    let st₀ := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE s₀ (fun i : Fin s₀ ↦ hist ⟨i.1, by omega⟩)
    let g_anchor := hist ⟨s₀, by omega⟩
    let g_mid : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
      fun t ↦ if h : s₀ + 1 + 2 * t < N then hist ⟨s₀ + 1 + 2 * t, h⟩ else 0
    let g_end : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
      fun t ↦ if h : s₀ + 2 + 2 * t < N then hist ⟨s₀ + 2 + 2 * t, h⟩ else 0
    let x_seq := sapdInnerX L τ_x st₀.xOuter st₀.xOuter g_mid
    let y_seq := sapdInnerY τ_y lE uE st₀.yOuter g_anchor g_end
    let s₁ := s₀ + (1 + 2 * (M + 1))
    let st₁ := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE s₁ (fun i : Fin s₁ ↦ hist ⟨i.1, by omega⟩)
    (∀ t (ht : t ≤ M),
      let sm := s₀ + 1 + 2 * t
      let se := s₀ + 2 + 2 * t
      let stm := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE sm (fun i : Fin sm ↦ hist ⟨i.1, by omega⟩)
      let ste := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE se (fun i : Fin se ↦ hist ⟨i.1, by omega⟩)
      sapdStateQueryX K stm = x_seq t ∧ sapdStateQueryY K stm = y_seq (t + 1) ∧
      sapdStateQueryX K ste = x_seq (t + 1) ∧ sapdStateQueryY K ste = y_seq (t + 1)) ∧
    st₁.outerIdx = k + 1 ∧ st₁.innerIdx = 0 ∧ st₁.phase = 0 ∧
    st₁.xOuter = (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), x_seq (t + 1) ∧
    st₁.yOuter = (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), y_seq (t + 1) ∧
    st₁.outerHist (k + 1) = st₁.xOuter ∧
    (∀ j ≤ k, st₁.outerHist j = st₀.outerHist j) := by
  intro st₀ g_anchor g_mid g_end x_seq y_seq s₁ st₁
  obtain ⟨ho0, hi0, hp0⟩ := hcnt
  have hnotK : ¬ K < k := Nat.not_lt.mpr hk
  have hs0_step :
      let st_a := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE (s₀ + 1)
        (fun i : Fin (s₀ + 1) ↦ hist ⟨i.1, by omega⟩)
      st_a.outerIdx = k ∧ st_a.innerIdx = 0 ∧ st_a.phase = 1 ∧
      st_a.xOuter = st₀.xOuter ∧ st_a.yOuter = st₀.yOuter ∧
      st_a.xCur = x_seq 0 ∧ st_a.yCur = y_seq 0 ∧ st_a.yNext = y_seq 1 ∧
      st_a.gyCur = sapdInnerGy g_anchor g_end 0 ∧
      st_a.sumX = 0 ∧ st_a.sumY = 0 ∧ st_a.sumW = 0 ∧ st_a.outerHist = st₀.outerHist := by
    intro st_a
    have hstep0 : st_a = sapdStepState K (M + 1) L τ_x τ_y 1 lE uE st₀ g_anchor := rfl
    have hy1 : BoxProjection.extendedEuclideanBoxProj lE uE
        (st₀.yOuter + τ_y • (((1 : ℝ) + 1) • g_anchor.2 - (1 : ℝ) • g_anchor.2)) = y_seq 1 := by
      simp only [y_seq, sapdInnerY, sapdInnerGy, Nat.zero_sub, two_nsmul]
      congr 2; module
    rw [hstep0]; dsimp only [sapdStepState]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho0 ▸ h) hnotK),
      ite_eq_left_iff.mpr (fun h ↦ absurd hp0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero M))]
    refine ⟨ho0, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only; exact hy1
  have hloop : ∀ t (ht : t ≤ M),
      let sm := s₀ + 1 + 2 * t
      let stm := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE sm (fun i : Fin sm ↦ hist ⟨i.1, by omega⟩)
      stm.outerIdx = k ∧ stm.innerIdx = t ∧ stm.phase = 1 ∧
      stm.xOuter = st₀.xOuter ∧ stm.yOuter = st₀.yOuter ∧
      stm.xCur = x_seq t ∧ stm.yCur = y_seq t ∧ stm.yNext = y_seq (t + 1) ∧
      stm.gyCur = sapdInnerGy g_anchor g_end t ∧
      stm.sumX = ∑ j ∈ Finset.range t, x_seq (j + 1) ∧
      stm.sumY = ∑ j ∈ Finset.range t, y_seq (j + 1) ∧
      stm.sumW = (t : ℝ) ∧ stm.outerHist = st₀.outerHist := by
    intro t ht
    induction t with
    | zero =>
      simpa using hs0_step
    | succ m ih =>
      obtain ⟨ho_m, hi_m, hp_m, hxo_m, hyo_m, hxc_m, hyc_m, hyn_m, hgy_m,
        hsx_m, hsy_m, hsw_m, hoh_m⟩ := ih (Nat.le_of_succ_le ht)
      let sm := s₀ + 1 + 2 * m
      let se := s₀ + 2 + 2 * m
      let sm1 := s₀ + 1 + 2 * (m + 1)
      let stm := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE sm (fun i : Fin sm ↦ hist ⟨i.1, by omega⟩)
      let ste := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE se (fun i : Fin se ↦ hist ⟨i.1, by omega⟩)
      have hgm : hist ⟨sm, by omega⟩ = g_mid m := by
        dsimp only [g_mid]; exact (dite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
      have hge : hist ⟨se, by omega⟩ = g_end m := by
        dsimp only [g_end]; exact (dite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
      have hste : ste = sapdStepState K (M + 1) L τ_x τ_y 1 lE uE stm (g_mid m) := by
        have h1 := sapdRunState_prefix_eq_of_eq K (M + 1) L τ_x τ_y 1 lE uE hist
          (a := se) (b := sm + 1) (by dsimp [se, sm]; omega) (by dsimp [sm]; omega)
        dsimp only [ste]; rw [h1, ← hgm]; rfl
      have hste_f : ste.outerIdx = k ∧ ste.innerIdx = m ∧ ste.phase = 2 ∧
          ste.xOuter = st₀.xOuter ∧ ste.yOuter = st₀.yOuter ∧
          ste.xCur = x_seq (m + 1) ∧ ste.yCur = y_seq (m + 1) ∧
          ste.gyCur = sapdInnerGy g_anchor g_end m ∧
          ste.sumX = ∑ j ∈ Finset.range m, x_seq (j + 1) ∧
          ste.sumY = ∑ j ∈ Finset.range m, y_seq (j + 1) ∧
          ste.sumW = (m : ℝ) ∧ ste.outerHist = st₀.outerHist := by
        rw [hste]; dsimp only [sapdStepState]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_m ▸ h) hnotK),
          ite_eq_right_iff.mpr (fun h ↦ by rw [hp_m] at h; exact absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hp_m h)]
        refine ⟨ho_m, hi_m, rfl, hxo_m, hyo_m, ?_, hyn_m, hgy_m, hsx_m, hsy_m, hsw_m, hoh_m⟩
        dsimp only [stm, x_seq, sapdInnerX]; rw [hxc_m, hxo_m]
      obtain ⟨ho_e, hi_e, hp_e, hxo_e, hyo_e, hxc_e, hyc_e, hgy_e,
        hsx_e, hsy_e, hsw_e, hoh_e⟩ := hste_f
      have hstm1 : sapdRunState K (M + 1) L τ_x τ_y 1 lE uE sm1
          (fun i : Fin sm1 ↦ hist ⟨i.1, by omega⟩) =
          sapdStepState K (M + 1) L τ_x τ_y 1 lE uE ste (g_end m) := by
        have h1 := sapdRunState_prefix_eq_of_eq K (M + 1) L τ_x τ_y 1 lE uE hist
          (a := sm1) (b := se + 1) (by dsimp [sm1, se]; omega) (by dsimp [se]; omega)
        rw [h1, ← hge]; rfl
      dsimp only [sm1] at hstm1
      dsimp only
      rw [hstm1]; dsimp only [sapdStepState]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_e ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp_e] at h; exact absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp_e] at h; exact absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hi_e]; omega) h)]
      have hy_next_eq : BoxProjection.extendedEuclideanBoxProj lE uE
          (ste.yCur + τ_y • (((1 : ℝ) + 1) • (g_end m).2 - (1 : ℝ) • ste.gyCur)) =
          y_seq (m + 1 + 1) := by
        rw [hyc_e, hgy_e]
        simp only [y_seq, sapdInnerY, sapdInnerGy, Nat.add_sub_cancel, two_nsmul]
        congr 2; module
      have hw_eq : ((1 : ℝ)⁻¹) ^ (ste.innerIdx + 1) = 1 := by simp
      dsimp only
      refine ⟨ho_e, by omega, rfl, hxo_e, hyo_e, hxc_e, hyc_e, hy_next_eq, rfl, ?_, ?_, ?_, hoh_e⟩
      · rw [hsx_e, hxc_e, hw_eq, one_smul, Finset.sum_range_succ]
      · rw [hsy_e, hyc_e, hw_eq, one_smul, Finset.sum_range_succ]
      · rw [hsw_e, hw_eq, Nat.cast_add, Nat.cast_one]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · obtain ⟨ho_t, hi_t, hp_t, hxo_t, hyo_t, hxc_t, hyc_t, hyn_t, hgy_t,
      hsx_t, hsy_t, hsw_t, hoh_t⟩ := hloop t ht
    let sm := s₀ + 1 + 2 * t
    let se := s₀ + 2 + 2 * t
    let stm := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE sm (fun i : Fin sm ↦ hist ⟨i.1, by omega⟩)
    let ste := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE se (fun i : Fin se ↦ hist ⟨i.1, by omega⟩)
    have hgm : hist ⟨sm, by omega⟩ = g_mid t := by
      dsimp only [g_mid]; exact (dite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    have hste : ste = sapdStepState K (M + 1) L τ_x τ_y 1 lE uE stm (g_mid t) := by
      have h1 := sapdRunState_prefix_eq_of_eq K (M + 1) L τ_x τ_y 1 lE uE hist
        (a := se) (b := sm + 1) (by dsimp [se, sm]; omega) (by dsimp [sm]; omega)
      dsimp only [ste]; rw [h1, ← hgm]; rfl
    have hste_f : ste.outerIdx = k ∧ ste.phase = 2 ∧
        ste.xCur = x_seq (t + 1) ∧ ste.yCur = y_seq (t + 1) := by
      rw [hste]; dsimp only [sapdStepState]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_t ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp_t] at h; exact absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp_t h)]
      refine ⟨ho_t, rfl, ?_, hyn_t⟩
      dsimp only [stm, x_seq, sapdInnerX]; rw [hxc_t, hxo_t]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [sapdStateQueryX]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_t ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp_t] at h; exact absurd h (by decide)), hxc_t]
    · dsimp only [sapdStateQueryY]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_t ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp_t] at h; exact absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp_t h), hyn_t]
    · dsimp only [sapdStateQueryX]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hste_f.1 ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hste_f.2.1] at h; exact absurd h (by decide)),
        hste_f.2.2.1]
    · dsimp only [sapdStateQueryY]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hste_f.1 ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hste_f.2.1] at h; exact absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hste_f.2.1] at h; exact absurd h (by decide)),
        hste_f.2.2.2]
  · obtain ⟨ho_M, hi_M, hp_M, hxo_M, hyo_M, hxc_M, hyc_M, hyn_M, hgy_M,
      hsx_M, hsy_M, hsw_M, hoh_M⟩ := hloop M le_rfl
    let sm := s₀ + 1 + 2 * M
    let se := s₀ + 2 + 2 * M
    let stm := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE sm (fun i : Fin sm ↦ hist ⟨i.1, by omega⟩)
    let ste := sapdRunState K (M + 1) L τ_x τ_y 1 lE uE se (fun i : Fin se ↦ hist ⟨i.1, by omega⟩)
    have hgm : hist ⟨sm, by omega⟩ = g_mid M := by
      dsimp only [g_mid]; exact (dite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    have hge : hist ⟨se, by omega⟩ = g_end M := by
      dsimp only [g_end]; exact (dite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
    have hste : ste = sapdStepState K (M + 1) L τ_x τ_y 1 lE uE stm (g_mid M) := by
      have h1 := sapdRunState_prefix_eq_of_eq K (M + 1) L τ_x τ_y 1 lE uE hist
        (a := se) (b := sm + 1) (by dsimp [se, sm]; omega) (by dsimp [sm]; omega)
      dsimp only [ste]; rw [h1, ← hgm]; rfl
    have hste_f : ste.outerIdx = k ∧ ste.innerIdx = M ∧ ste.phase = 2 ∧
        ste.xCur = x_seq (M + 1) ∧ ste.yCur = y_seq (M + 1) ∧
        ste.sumX = ∑ j ∈ Finset.range M, x_seq (j + 1) ∧
        ste.sumY = ∑ j ∈ Finset.range M, y_seq (j + 1) ∧
        ste.sumW = (M : ℝ) ∧ ste.outerHist = st₀.outerHist := by
      rw [hste]; dsimp only [sapdStepState]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_M ▸ h) hnotK),
        ite_eq_right_iff.mpr (fun h ↦ by rw [hp_M] at h; exact absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp_M h)]
      refine ⟨ho_M, hi_M, rfl, ?_, hyn_M, hsx_M, hsy_M, hsw_M, hoh_M⟩
      dsimp only [stm, x_seq, sapdInnerX]; rw [hxc_M, hxo_M]
    obtain ⟨ho_e, hi_e, hp_e, hxc_e, hyc_e, hsx_e, hsy_e, hsw_e, hoh_e⟩ := hste_f
    have hst1 : st₁ = sapdStepState K (M + 1) L τ_x τ_y 1 lE uE ste (g_end M) := by
      have h1 := sapdRunState_prefix_eq_of_eq K (M + 1) L τ_x τ_y 1 lE uE hist
        (a := s₁) (b := se + 1) (by dsimp [s₁, se]; omega) (by dsimp [se]; omega)
      dsimp only [st₁]; rw [h1, ← hge]; rfl
    rw [hst1]; dsimp only [sapdStepState]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ho_e ▸ h) hnotK),
      ite_eq_right_iff.mpr (fun h ↦ by rw [hp_e] at h; exact absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ by rw [hp_e] at h; exact absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ by rw [hi_e] at h; omega)]
    have hw_eq : ((1 : ℝ)⁻¹) ^ (ste.innerIdx + 1) = 1 := by simp
    have hsumX_tot : ste.sumX + ((1 : ℝ)⁻¹) ^ (ste.innerIdx + 1) • ste.xCur =
        ∑ t ∈ Finset.range (M + 1), x_seq (t + 1) := by
      rw [hsx_e, hxc_e, hw_eq, one_smul, Finset.sum_range_succ]
    have hsumY_tot : ste.sumY + ((1 : ℝ)⁻¹) ^ (ste.innerIdx + 1) • ste.yCur =
        ∑ t ∈ Finset.range (M + 1), y_seq (t + 1) := by
      rw [hsy_e, hyc_e, hw_eq, one_smul, Finset.sum_range_succ]
    have hsumW_tot : ste.sumW + ((1 : ℝ)⁻¹) ^ (ste.innerIdx + 1) = (M + 1 : ℝ) := by
      rw [hsw_e, hw_eq]
    dsimp only
    refine ⟨by omega, rfl, rfl, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [hsumX_tot, hsumW_tot]
    · rw [hsumY_tot, hsumW_tot]
    · rw [ho_e, Function.update_self]
    · rw [hoh_e, Function.update_of_ne (by omega)]

/-- Once `K < st.outerIdx`, `sapdRunState` freezes `outerIdx` and `outerHist` for all subsequent
steps. -/
theorem sapdRunState_freeze_of_gt {dx dy : ℕ} (K N_in : ℕ) (L τ_x τ_y θ : ℝ)
    (lE uE : Fin dy → EReal) {N : ℕ}
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    {s₀ s : ℕ} (hs₀ : s₀ ≤ s) (hsN : s ≤ N)
    (hgt : K < (sapdRunState K N_in L τ_x τ_y θ lE uE s₀
      (fun i : Fin s₀ ↦ hist ⟨i.1, by omega⟩)).outerIdx) :
    (sapdRunState K N_in L τ_x τ_y θ lE uE s
        (fun i : Fin s ↦ hist ⟨i.1, by omega⟩)).outerIdx =
      (sapdRunState K N_in L τ_x τ_y θ lE uE s₀
        (fun i : Fin s₀ ↦ hist ⟨i.1, by omega⟩)).outerIdx ∧
    (sapdRunState K N_in L τ_x τ_y θ lE uE s
        (fun i : Fin s ↦ hist ⟨i.1, by omega⟩)).outerHist =
      (sapdRunState K N_in L τ_x τ_y θ lE uE s₀
        (fun i : Fin s₀ ↦ hist ⟨i.1, by omega⟩)).outerHist := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs₀
  induction d with
  | zero => simp
  | succ m ih =>
    obtain ⟨ho_m, hoh_m⟩ := ih (Nat.le_add_right s₀ m) (by omega) hgt
    have hstep : sapdRunState K N_in L τ_x τ_y θ lE uE (s₀ + (m + 1))
        (fun i : Fin (s₀ + (m + 1)) ↦ hist ⟨i.1, by omega⟩) =
        sapdStepState K N_in L τ_x τ_y θ lE uE
          (sapdRunState K N_in L τ_x τ_y θ lE uE (s₀ + m)
            (fun i : Fin (s₀ + m) ↦ hist ⟨i.1, by omega⟩))
          (hist ⟨s₀ + m, by omega⟩) := by
      have h1 := sapdRunState_prefix_eq_of_eq K N_in L τ_x τ_y θ lE uE hist
        (a := s₀ + (m + 1)) (b := (s₀ + m) + 1) (by omega) (by omega)
      rw [h1]; rfl
    rw [hstep]; dsimp only [sapdStepState]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (ho_m ▸ hgt) h)]
    exact ⟨ho_m, hoh_m⟩

end InnerRecurrence

end Papers.arxiv_2609_30877

end

end
