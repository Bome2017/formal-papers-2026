module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Vajahat Karim Khan, Vijendra Kumar Varshney, and Md. Kalimuddin
Ahmad, "Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed
Variational Inequalities", arXiv:2605.00002 (v1),
https://arxiv.org/abs/2605.00002. Original paper copyright (c) 2026 Vajahat Karim
Khan, Vijendra Kumar Varshney, and Md. Kalimuddin Ahmad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Preliminaries, Proximal Operators, and Projections for Mixed Variational Inequalities

Foundational definitions and analytic estimates for Mixed Variational Inequality Problems (MVIPs)
on a real Hilbert space `H` (`arXiv:2605.00002v1`, Section 2):

1. **Constrained extended-real regularizer and MVIP solutions**:
`Papers.arxiv_2605_00002.mviTotalPsi`
   (`Ψ + δ_Ω`), regularity preservation (`isProper_mviTotalPsi`, `convex_epigraph_mviTotalPsi`,
   `lowerSemicontinuous_mviTotalPsi`), and
   `Papers.arxiv_2605_00002.IsMixedVariationalInequalitySol`
   characterized equivalently via subdifferential inclusion `-Υ w* ∈ ∂(Ψ + δ_Ω)(w*)` and
   specialized to `GameTheory.IsVariationalInequalitySol` when `Ψ = 0` or `Ψ = charIndicator Ω`.
2. **Constrained proximal operator**: `Papers.arxiv_2605_00002.mviProx`, variational optimality
and
   `1`-Lipschitz nonexpansiveness (`eq_mviProx_iff`, `lipschitzWith_one_mviProx`,
   `norm_mviProx_sub_le`), and specialization to `GameTheory.hilbertProjection` when `Ψ = 0` or
   `Ψ = charIndicator Ω`.
3. **Monotonicity hierarchy and assumptions `(A1)–(A3)`**: `Ψ`-strongly pseudomonotone
   (`Papers.arxiv_2605_00002.IsPsiStronglyPseudomonotoneOn`) and `Ψ`-pseudomonotone
   (`Papers.arxiv_2605_00002.IsPsiPseudomonotoneOn`) operators, the full implication hierarchy
   `(1) ⇒ (2)`,
   `(1) ⇒ (A1)`, `(A1) ⇒ (A1*)`, `(2) ⇒ (A1*)`, solution uniqueness under `(A1)`, and the
   inner-product Pythagoras identity (`Papers.arxiv_2605_00002.pythagoras_inner_eq`).
4. **Proximal forward-backward map and fundamental norm bounds**:
`Papers.arxiv_2605_00002.mviOperator`,
   `Papers.arxiv_2605_00002.mviResidual`, contraction modulus
   `Papers.arxiv_2605_00002.xiModulus` (`0 < Ξ < 1`), upper
   modulus `Papers.arxiv_2605_00002.lambdaModulus` (`1 ≤ Λ < 2`), and both domain-restricted (`w ∈
   Ω` from
   Lipschitz continuity on `Ω`) and global (`w : H` from global Lipschitz continuity) forms of the
   four fundamental inequalities and the `Λ`-upper bound on `‖w - H(w)‖`.

## Main declarations

* `Papers.arxiv_2605_00002.mviTotalPsi`, `Papers.arxiv_2605_00002.isProper_mviTotalPsi`,
  `Papers.arxiv_2605_00002.convex_epigraph_mviTotalPsi`,
  `Papers.arxiv_2605_00002.lowerSemicontinuous_mviTotalPsi`.
* `Papers.arxiv_2605_00002.IsMixedVariationalInequalitySol`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_neg_mem_subdifferential`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_zero_iff`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_charIndicator_iff`.
* `Papers.arxiv_2605_00002.mviProx`, `Papers.arxiv_2605_00002.mviProx_mem`,
  `Papers.arxiv_2605_00002.eq_mviProx_iff`,
  `Papers.arxiv_2605_00002.lipschitzWith_one_mviProx`,
  `Papers.arxiv_2605_00002.norm_mviProx_sub_le`,
  `Papers.arxiv_2605_00002.mviProx_zero_eq_hilbertProjection`,
  `Papers.arxiv_2605_00002.mviProx_charIndicator_eq_hilbertProjection`.
* `Papers.arxiv_2605_00002.IsPsiStronglyPseudomonotoneOn`,
  `Papers.arxiv_2605_00002.IsPsiPseudomonotoneOn`,
  `Papers.arxiv_2605_00002.eq_of_isMixedVariationalInequalitySol`,
  `Papers.arxiv_2605_00002.pythagoras_inner_eq`.
* `Papers.arxiv_2605_00002.mviOperator`, `Papers.arxiv_2605_00002.mviResidual`,
  `Papers.arxiv_2605_00002.xiModulus`,
  `Papers.arxiv_2605_00002.lambdaModulus`, `Papers.arxiv_2605_00002.mviOperator_sub_norm_le_on`,
  `Papers.arxiv_2605_00002.inner_mviResidual_sub_sol_le_on`,
  `Papers.arxiv_2605_00002.inner_sub_sol_mviResidual_ge_on`,
  `Papers.arxiv_2605_00002.norm_mviResidual_ge_on`,
  `Papers.arxiv_2605_00002.norm_mviResidual_le_on`,
  `Papers.arxiv_2605_00002.mviOperator_sub_norm_le`,
  `Papers.arxiv_2605_00002.inner_mviResidual_sub_sol_le`,
  `Papers.arxiv_2605_00002.inner_sub_sol_mviResidual_ge`,
  `Papers.arxiv_2605_00002.norm_mviResidual_ge`,
  `Papers.arxiv_2605_00002.norm_mviResidual_le`.

## Source correspondence

* `main.tex` (`arXiv:2605.00002v1`, Section `\ref{p3sec2}`):
  - `\eqref{MV}`: `Papers.arxiv_2605_00002.IsMixedVariationalInequalitySol`.
  - `\eqref{eqproximal}`: `Papers.arxiv_2605_00002.mviProx`.
  - Assumptions `(A1)`, `(A1*)`, `(A2)`, `(A3)` and Remark 1:
    `Papers.arxiv_2605_00002.IsPsiStronglyPseudomonotoneOn`,
    `Papers.arxiv_2605_00002.IsPsiPseudomonotoneOn`,
    `Papers.arxiv_2605_00002.IsStronglyMonotoneOperatorOn.isPsiStronglyPseudomonotoneOn`,
    `Papers.arxiv_2605_00002.IsPsiStronglyPseudomonotoneOn.isPsiPseudomonotoneOn`,
    `Papers.arxiv_2605_00002.IsMonotoneOperatorOn.isPsiPseudomonotoneOn`,
    `Papers.arxiv_2605_00002.eq_of_isMixedVariationalInequalitySol`.
  - Pythagoras identity: `Papers.arxiv_2605_00002.pythagoras_inner_eq`.
  - Lemma `\ref{EPvklem6}`: `Papers.arxiv_2605_00002.eq_mviProx_iff`,
    `Papers.arxiv_2605_00002.lipschitzWith_one_mviProx`,
    `Papers.arxiv_2605_00002.norm_mviProx_sub_le`.
  - Lemma `\ref{lemE2.5}`:
    `Papers.arxiv_2605_00002.mviOperator_sub_norm_le_on`–`norm_mviResidual_le_on`
    and `Papers.arxiv_2605_00002.mviOperator_sub_norm_le`–`norm_mviResidual_le`.

## Formalization Notes

* Remark 1 (`arXiv:2605.00002v1`) attributes uniqueness to `(A2)`; uniqueness requires `(A1)` with
  `ζ > 0` (`Papers.arxiv_2605_00002.eq_of_isMixedVariationalInequalitySol`), whereas `(A2)` alone
  holds for
  `Υ = 0`.
* Lemma `\ref{lemE2.5}` (`arXiv:2605.00002v1`) assumes `(A2)` only on `Ω` yet states bounds for
  all `w ∈ ℝ^l`; both the `w ∈ Ω` version under `(A2)` on `Ω` and the global `w : H` version under
  `(A2)` on `Set.univ` are provided below, with a counterexample in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_00002

/-! ### 1. Total Regularizer and Mixed Variational Inequality Solutions -/

section MVITotalPsi

variable {H : Type*}

/-- Constrained extended-real regularizer `(Ψ + δ_Ω)(x) := Ψ x + charIndicator Ω x` enforcing
feasibility in `Ω : Set H` inside the Moreau–Yosida proximal operator. -/
noncomputable def mviTotalPsi (Ω : Set H) (Ψ : H → EReal) (x : H) : EReal :=
  Ψ x + VariationalAnalysis.charIndicator Ω x

/-- Definitional unfolding of `Papers.arxiv_2605_00002.mviTotalPsi`. -/
lemma mviTotalPsi_def (Ω : Set H) (Ψ : H → EReal) (x : H) :
    mviTotalPsi Ω Ψ x = Ψ x + VariationalAnalysis.charIndicator Ω x :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_00002.mviTotalPsi` on `Ω`. -/
@[simp, grind =]
theorem mviTotalPsi_of_mem {Ω : Set H} {Ψ : H → EReal} {x : H} (hx : x ∈ Ω) :
    mviTotalPsi Ω Ψ x = Ψ x := by
  simp [mviTotalPsi_def, hx]

/-- Pointwise evaluation of `Papers.arxiv_2605_00002.mviTotalPsi` outside `Ω` when `Ψ x ≠ ⊥`. -/
@[simp, grind =]
theorem mviTotalPsi_of_notMem {Ω : Set H} {Ψ : H → EReal} {x : H}
    (hx : x ∉ Ω) (hbot : Ψ x ≠ ⊥) :
    mviTotalPsi Ω Ψ x = ⊤ := by
  rw [mviTotalPsi_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.add_top_of_ne_bot hbot]

/-- Unconstrained specialization `mviTotalPsi Set.univ Ψ = Ψ`. -/
@[simp]
theorem mviTotalPsi_univ (Ψ : H → EReal) :
    mviTotalPsi Set.univ Ψ = Ψ := by
  ext x
  simp

/-- Pure indicator specialization `mviTotalPsi Ω 0 = charIndicator Ω`. -/
@[simp]
theorem mviTotalPsi_zero (Ω : Set H) :
    mviTotalPsi Ω (0 : H → EReal) = VariationalAnalysis.charIndicator Ω := by
  ext x
  simp [mviTotalPsi_def]

/-- Idempotent indicator specialization `mviTotalPsi Ω (charIndicator Ω) = charIndicator Ω`. -/
@[simp]
theorem mviTotalPsi_charIndicator (Ω : Set H) :
    mviTotalPsi Ω (VariationalAnalysis.charIndicator Ω) = VariationalAnalysis.charIndicator Ω := by
  ext x
  by_cases hx : x ∈ Ω
  · simp [hx]
  · simp [hx]

/-- `Papers.arxiv_2605_00002.mviTotalPsi Ω Ψ` never takes `⊥` when `Ψ` never takes `⊥`. -/
theorem mviTotalPsi_ne_bot {Ω : Set H} {Ψ : H → EReal} (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (x : H) :
    mviTotalPsi Ω Ψ x ≠ ⊥ := by
  rw [mviTotalPsi_def]
  exact EReal.add_ne_bot_iff.mpr ⟨hΨ_bot x, VariationalAnalysis.charIndicator_ne_bot Ω x⟩

/-- Properness of `Papers.arxiv_2605_00002.mviTotalPsi Ω Ψ` when `Ψ` never takes `⊥` and is finite
at some
feasible point `x₀ ∈ Ω`. -/
theorem isProper_mviTotalPsi {Ω : Set H} {Ψ : H → EReal}
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) :
    TauCeti.IsProper (mviTotalPsi Ω Ψ) := by
  obtain ⟨x₀, hx₀, hx₀_top⟩ := hdom
  exact TauCeti.isProper_iff.mpr ⟨mviTotalPsi_ne_bot hΨ_bot, x₀, by rwa [mviTotalPsi_of_mem hx₀]⟩

/-- Epigraph convexity of `Papers.arxiv_2605_00002.mviTotalPsi Ω Ψ` from convexity of `Ω` and
epigraph
convexity of `Ψ`. -/
theorem convex_epigraph_mviTotalPsi [AddCommMonoid H] [Module ℝ H] {Ω : Set H} {Ψ : H → EReal}
    (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ | mviTotalPsi Ω Ψ p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : H × ℝ | mviTotalPsi Ω Ψ p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)} ∩ {p : H × ℝ | p.1 ∈ Ω} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, mem_inter_iff]
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx, mviTotalPsi_of_notMem hx (hΨ_bot x)]
  rw [heq]
  exact hΨ_conv.inter (hΩ_conv.linear_preimage (LinearMap.fst ℝ H ℝ))

/-- Lower semicontinuity of `Papers.arxiv_2605_00002.mviTotalPsi Ω Ψ` when `Ω` is closed and `Ψ`
is lower
semicontinuous with `Ψ x ≠ ⊥`. -/
theorem lowerSemicontinuous_mviTotalPsi [TopologicalSpace H] {Ω : Set H} {Ψ : H → EReal}
    (hΩ_cl : IsClosed Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (hΨ_lsc : LowerSemicontinuous Ψ) :
    LowerSemicontinuous (mviTotalPsi Ω Ψ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · convert isClosed_univ using 1
    ext x
    simp
  · have hpre : mviTotalPsi Ω Ψ ⁻¹' Iic a = Ω ∩ (Ψ ⁻¹' Iic a) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_inter_iff]
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, mviTotalPsi_of_notMem hx (hΨ_bot x), ha_top]
    rw [hpre]
    exact hΩ_cl.inter (hΨ_lsc.isClosed_preimage a)

end MVITotalPsi

section MVICore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the mixed variational inequality `MVIP(Υ, Ω, Ψ)`: `wStar ∈ Ω`,
`Ψ wStar` is finite, and `Ψ wStar ≤ Ψ y + ⟪Υ wStar, y - wStar⟫` for all `y ∈ Ω`. -/
def IsMixedVariationalInequalitySol (Ω : Set H) (Υ : H → H) (Ψ : H → EReal)
    (wStar : H) : Prop :=
  wStar ∈ Ω ∧ Ψ wStar ≠ ⊥ ∧ Ψ wStar ≠ ⊤ ∧
    ∀ y ∈ Ω, Ψ wStar ≤ Ψ y + ((⟪Υ wStar, y - wStar⟫ : ℝ) : EReal)

/-- Definitional equality for `Papers.arxiv_2605_00002.IsMixedVariationalInequalitySol`. -/
lemma isMixedVariationalInequalitySol_def (Ω : Set H) (Υ : H → H) (Ψ : H → EReal)
    (wStar : H) :
    IsMixedVariationalInequalitySol Ω Υ Ψ wStar =
      (wStar ∈ Ω ∧ Ψ wStar ≠ ⊥ ∧ Ψ wStar ≠ ⊤ ∧
        ∀ y ∈ Ω, Ψ wStar ≤ Ψ y + ((⟪Υ wStar, y - wStar⟫ : ℝ) : EReal)) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2605_00002.IsMixedVariationalInequalitySol`. -/
@[simp, grind =]
lemma isMixedVariationalInequalitySol_iff {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ wStar ↔
      wStar ∈ Ω ∧ Ψ wStar ≠ ⊥ ∧ Ψ wStar ≠ ⊤ ∧
        ∀ y ∈ Ω, Ψ wStar ≤ Ψ y + ((⟪Υ wStar, y - wStar⟫ : ℝ) : EReal) :=
  Iff.rfl

/-- Any solution of `MVIP(Υ, Ω, Ψ)` belongs to `Ω`. -/
lemma IsMixedVariationalInequalitySol.mem {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    {wStar : H} (h : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) : wStar ∈ Ω :=
  h.1

/-- Real-representative inequality at any `y ∈ Ω` where `Ψ y ≠ ⊤` for a solution `wStar` of
`MVIP(Υ, Ω, Ψ)`. -/
theorem IsMixedVariationalInequalitySol.toReal_le {Ω : Set H} {Υ : H → H} {Ψ : H → EReal}
    {wStar : H} (h : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) (hΨ_bot : ∀ y, Ψ y ≠ ⊥)
    {y : H} (hy : y ∈ Ω) (hy_top : Ψ y ≠ ⊤) :
    0 ≤ ⟪Υ wStar, y - wStar⟫ + (Ψ y).toReal - (Ψ wStar).toReal := by
  have hle := h.2.2.2 y hy
  rw [← EReal.coe_toReal h.2.2.1 h.2.1, ← EReal.coe_toReal hy_top (hΨ_bot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- For a real-valued regularizer `ψ : H → ℝ`, `IsMixedVariationalInequalitySol` unfolds to the
classical real inequality `0 ≤ ⟪Υ wStar, y - wStar⟫ + ψ y - ψ wStar`. -/
theorem isMixedVariationalInequalitySol_coe_iff {Ω : Set H} {Υ : H → H} {ψ : H → ℝ}
    {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ (fun x ↦ (ψ x : EReal)) wStar ↔
      wStar ∈ Ω ∧ ∀ y ∈ Ω, 0 ≤ ⟪Υ wStar, y - wStar⟫ + ψ y - ψ wStar := by
  simp only [isMixedVariationalInequalitySol_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, ← EReal.coe_add, EReal.coe_le_coe_iff, true_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- When `Ψ = 0`, `IsMixedVariationalInequalitySol` reduces to
`GameTheory.IsVariationalInequalitySol Ω Υ wStar`. -/
theorem isMixedVariationalInequalitySol_zero_iff {Ω : Set H} {Υ : H → H} {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ (0 : H → EReal) wStar ↔
      GameTheory.IsVariationalInequalitySol Ω Υ wStar := by
  simp only [isMixedVariationalInequalitySol_iff, Pi.zero_apply, ne_eq, EReal.zero_ne_top,
    EReal.zero_ne_bot, not_false_eq_true, zero_add, EReal.coe_nonneg, true_and,
    GameTheory.isVariationalInequalitySol_iff]

/-- When `Ψ = charIndicator Ω`, `IsMixedVariationalInequalitySol` reduces to
`GameTheory.IsVariationalInequalitySol Ω Υ wStar`. -/
theorem isMixedVariationalInequalitySol_charIndicator_iff {Ω : Set H} {Υ : H → H} {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ (VariationalAnalysis.charIndicator Ω) wStar ↔
      GameTheory.IsVariationalInequalitySol Ω Υ wStar := by
  rw [isMixedVariationalInequalitySol_iff, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨hw, _, _, h⟩ ↦ ⟨hw, fun y hy ↦ ?_⟩,
    fun ⟨hw, h⟩ ↦ ⟨hw, by simp [hw], by simp [hw], fun y hy ↦ ?_⟩⟩
  · have hy' := h y hy
    simpa [hw, hy] using hy'
  · simpa [hw, hy] using h y hy

/-- Subdifferential equivalence for `MVIP(Υ, Ω, Ψ)`: when `Ψ` never takes `⊥`, `wStar` solves
`MVIP(Υ, Ω, Ψ)` iff `-Υ wStar ∈ TauCeti.subdifferential (innerₗ H) (mviTotalPsi Ω Ψ) wStar`. -/
theorem isMixedVariationalInequalitySol_iff_neg_mem_subdifferential
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} (hΨ_bot : ∀ x, Ψ x ≠ ⊥) {wStar : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ wStar ↔
      -Υ wStar ∈ TauCeti.subdifferential (innerₗ H) (mviTotalPsi Ω Ψ) wStar := by
  rw [TauCeti.mem_subdifferential_iff, isMixedVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hw, hbot, htop, hle⟩
    refine ⟨mviTotalPsi_ne_bot hΨ_bot wStar, by rwa [mviTotalPsi_of_mem hw], fun y ↦ ?_⟩
    rw [mviTotalPsi_of_mem hw, innerₗ_apply_apply, inner_neg_right]
    by_cases hy : y ∈ Ω
    · rw [mviTotalPsi_of_mem hy]
      have hsub := hle y hy
      have hcomm : ⟪y - wStar, Υ wStar⟫ = ⟪Υ wStar, y - wStar⟫ := real_inner_comm _ _
      rcases eq_or_ne (Ψ y) ⊤ with hy_top | hy_top
      · rw [hy_top]
        exact le_top
      · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top (hΨ_bot y)] at hsub ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, hcomm]
        linarith
    · rw [mviTotalPsi_of_notMem hy (hΨ_bot y)]
      exact le_top
  · rintro ⟨_, htop, hsub⟩
    have hw : wStar ∈ Ω := by
      by_contra hnot
      exact htop (mviTotalPsi_of_notMem hnot (hΨ_bot wStar))
    rw [mviTotalPsi_of_mem hw] at htop
    refine ⟨hw, hΨ_bot wStar, htop, fun y hy ↦ ?_⟩
    have hsy := hsub y
    rw [mviTotalPsi_of_mem hw, mviTotalPsi_of_mem hy, innerₗ_apply_apply, inner_neg_right,
      real_inner_comm] at hsy
    rcases eq_or_ne (Ψ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.top_add_coe]
      exact le_top
    · rw [← EReal.coe_toReal htop (hΨ_bot wStar), ← EReal.coe_toReal hy_top (hΨ_bot y)] at hsy ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsy
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

end MVICore

/-! ### 2. Constrained Proximal Operator `mviProx` -/

section MVIProxDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Constrained proximal operator `prox_{μ Ψ}^Ω(v) := argmin_{z ∈ Ω} { Ψ z + ‖v - z‖^2 / (2μ) }`
realized via `TauCeti.proximalMap (mviTotalPsi Ω Ψ) μ.toNNReal v`. -/
noncomputable def mviProx (Ω : Set H) (Ψ : H → EReal) (μ : ℝ) (v : H) : H :=
  TauCeti.proximalMap (mviTotalPsi Ω Ψ) μ.toNNReal v

/-- Definitional unfolding of `Papers.arxiv_2605_00002.mviProx`. -/
lemma mviProx_def (Ω : Set H) (Ψ : H → EReal) (μ : ℝ) (v : H) :
    mviProx Ω Ψ μ v = TauCeti.proximalMap (mviTotalPsi Ω Ψ) μ.toNNReal v :=
  rfl

/-- Unconstrained specialization `mviProx Set.univ Ψ μ v = TauCeti.proximalMap Ψ μ.toNNReal v`. -/
@[simp]
theorem mviProx_univ (Ψ : H → EReal) (μ : ℝ) (v : H) :
    mviProx Set.univ Ψ μ v = TauCeti.proximalMap Ψ μ.toNNReal v := by
  simp [mviProx_def]

end MVIProxDefs

section MVIProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Range and finiteness of `Papers.arxiv_2605_00002.mviProx`: under standing convexity,
closedness, and
feasibility hypotheses for `0 < μ`, `mviProx Ω Ψ μ v ∈ Ω` and `Ψ (mviProx Ω Ψ μ v) ≠ ⊤`. -/
theorem mviProx_mem {Ω : Set H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (v : H) :
    mviProx Ω Ψ μ v ∈ Ω ∧ Ψ (mviProx Ω Ψ μ v) ≠ ⊤ := by
  have hprop := isProper_mviTotalPsi hΨ_bot hdom
  have hconv := convex_epigraph_mviTotalPsi hΩ_conv hΨ_bot hΨ_conv
  have hlsc := lowerSemicontinuous_mviTotalPsi hΩ_cl hΨ_bot hΨ_lsc
  have hμnn : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
  have htop : mviTotalPsi Ω Ψ (mviProx Ω Ψ μ v) ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hμnn v
  have hv_mem : mviProx Ω Ψ μ v ∈ Ω := by
    by_contra hnot
    exact htop (mviTotalPsi_of_notMem hnot (hΨ_bot _))
  rw [mviTotalPsi_of_mem hv_mem] at htop
  exact ⟨hv_mem, htop⟩

/-- Variational characterization of `Papers.arxiv_2605_00002.mviProx`:
`p = mviProx Ω Ψ μ v ↔ p ∈ Ω ∧ Ψ p ≠ ⊤ ∧ ∀ y ∈ Ω, Ψ p ≤ Ψ y + (1 / μ) * ⟪p - v, y - p⟫`
(equivalent to `⟨p - v, y - p⟩ ≥ μ (Ψ p - Ψ y)`). -/
theorem eq_mviProx_iff {Ω : Set H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) {v p : H} :
    p = mviProx Ω Ψ μ v ↔
      p ∈ Ω ∧ Ψ p ≠ ⊤ ∧
        ∀ y ∈ Ω, Ψ p ≤ Ψ y + (((μ⁻¹ * ⟪p - v, y - p⟫ : ℝ) : EReal)) := by
  have hprop := isProper_mviTotalPsi hΨ_bot hdom
  have hconv := convex_epigraph_mviTotalPsi hΩ_conv hΨ_bot hΨ_conv
  have hlsc := lowerSemicontinuous_mviTotalPsi hΩ_cl hΨ_bot hΨ_lsc
  have hμnn : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
  have hμ_coe : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal μ hμ.le
  rw [mviProx_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hμnn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hμnn,
    TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, htop, hsub⟩
    have hp : p ∈ Ω := by
      by_contra hnot
      exact htop (mviTotalPsi_of_notMem hnot (hΨ_bot p))
    rw [mviTotalPsi_of_mem hp] at htop
    refine ⟨hp, htop, fun y hy ↦ ?_⟩
    have hsy := hsub y
    rw [mviTotalPsi_of_mem hp, mviTotalPsi_of_mem hy, hμ_coe, innerₗ_apply_apply,
      real_inner_smul_right, real_inner_comm] at hsy
    rcases eq_or_ne (Ψ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.top_add_coe]
      exact le_top
    · rw [← EReal.coe_toReal htop (hΨ_bot p), ← EReal.coe_toReal hy_top (hΨ_bot y)] at hsy ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsy
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hcomm : ⟪v - p, y - p⟫ = -⟪p - v, y - p⟫ := by
        rw [show v - p = -(p - v) by abel, inner_neg_left]
      rw [hcomm] at hsy
      linarith
  · rintro ⟨hp, htop, hle⟩
    refine ⟨mviTotalPsi_ne_bot hΨ_bot p, by rwa [mviTotalPsi_of_mem hp], fun y ↦ ?_⟩
    rw [mviTotalPsi_of_mem hp, hμ_coe, innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
    by_cases hy : y ∈ Ω
    · rw [mviTotalPsi_of_mem hy]
      rcases eq_or_ne (Ψ y) ⊤ with hy_top | hy_top
      · rw [hy_top]
        exact le_top
      · have hsub := hle y hy
        rw [← EReal.coe_toReal htop (hΨ_bot p), ← EReal.coe_toReal hy_top (hΨ_bot y)] at hsub ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        have hcomm : ⟪v - p, y - p⟫ = -⟪p - v, y - p⟫ := by
          rw [show v - p = -(p - v) by abel, inner_neg_left]
        rw [hcomm]
        linarith
    · rw [mviTotalPsi_of_notMem hy (hΨ_bot y)]
      exact le_top

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `Papers.arxiv_2605_00002.mviProx Ω Ψ μ`. -/
theorem lipschitzWith_one_mviProx {Ω : Set H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) :
    LipschitzWith 1 (mviProx Ω Ψ μ) :=
  TauCeti.lipschitzWith_proximalMap (isProper_mviTotalPsi hΨ_bot hdom)
    (convex_epigraph_mviTotalPsi hΩ_conv hΨ_bot hΨ_conv)
    (lowerSemicontinuous_mviTotalPsi hΩ_cl hΨ_bot hΨ_lsc) (Real.toNNReal_pos.mpr hμ)

/-- Pointwise nonexpansiveness `‖mviProx Ω Ψ μ w - mviProx Ω Ψ μ y‖ ≤ ‖w - y‖`. -/
theorem norm_mviProx_sub_le {Ω : Set H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (w y : H) :
    ‖mviProx Ω Ψ μ w - mviProx Ω Ψ μ y‖ ≤ ‖w - y‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (lipschitzWith_one_mviProx hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ).dist_le_mul w y

/-- For `Ψ = 0`, `Papers.arxiv_2605_00002.mviProx Ω 0 μ` coincides with
`GameTheory.hilbertProjection`. -/
theorem mviProx_zero_eq_hilbertProjection {Ω : Set H} (hne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) {μ : ℝ} (hμ : 0 < μ) (v : H) :
    mviProx Ω (0 : H → EReal) μ v =
      GameTheory.hilbertProjection Ω hne hΩ_cl.isComplete hΩ_conv v := by
  let x₀ := hne.some
  have hx₀ : x₀ ∈ Ω := hne.some_mem
  have hconv0 : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _
    simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hmem := (eq_mviProx_iff hΩ_cl hΩ_conv (fun _ ↦ EReal.zero_ne_bot)
    ⟨x₀, hx₀, EReal.zero_ne_top⟩ hconv0 continuous_const.lowerSemicontinuous hμ (v := v)
    (p := mviProx Ω (0 : H → EReal) μ v)).mp rfl
  refine (GameTheory.eq_hilbertProjection_iff hne hΩ_cl.isComplete hΩ_conv).mpr ⟨hmem.1, ?_⟩
  intro y hy
  have hle := hmem.2.2 y hy
  simp only [zero_add, EReal.coe_nonneg] at hle
  have hmul : 0 ≤ ⟪mviProx Ω (0 : H → EReal) μ v - v, y - mviProx Ω (0 : H → EReal) μ v⟫ :=
    (mul_nonneg_iff_of_pos_left (inv_pos.mpr hμ)).mp hle
  have hneg : v - mviProx Ω (0 : H → EReal) μ v = -(mviProx Ω (0 : H → EReal) μ v - v) := by abel
  rw [hneg, inner_neg_left, neg_nonpos]
  exact hmul

/-- For `Ψ = charIndicator Ω`, `Papers.arxiv_2605_00002.mviProx Ω (charIndicator Ω) μ` coincides
with
`GameTheory.hilbertProjection`. -/
theorem mviProx_charIndicator_eq_hilbertProjection {Ω : Set H} (hne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) {μ : ℝ} (hμ : 0 < μ) (v : H) :
    mviProx Ω (VariationalAnalysis.charIndicator Ω) μ v =
      GameTheory.hilbertProjection Ω hne hΩ_cl.isComplete hΩ_conv v := by
  rw [mviProx_def, mviTotalPsi_charIndicator, ← mviTotalPsi_zero Ω, ← mviProx_def]
  exact mviProx_zero_eq_hilbertProjection hne hΩ_cl hΩ_conv hμ v

end MVIProx

/-! ### 3. Monotonicity Hierarchy, Uniqueness, and Pythagoras Identity -/

section MonotonicityAndPythagoras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Assumption `(A1)`: `Υ : H → H` is `Ψ`-strongly pseudomonotone with modulus `ζ` on `Ω` if for
all `w, y ∈ Ω` with `Ψ w ≠ ⊤`, `Ψ w ≤ Ψ y + ⟪Υ w, y - w⟫` implies
`Ψ w + ζ ‖w - y‖^2 ≤ Ψ y + ⟪Υ y, y - w⟫`. -/
def IsPsiStronglyPseudomonotoneOn (Ω : Set H) (ζ : ℝ) (Υ : H → H)
    (Ψ : H → EReal) : Prop :=
  ∀ w ∈ Ω, ∀ y ∈ Ω, Ψ w ≠ ⊤ → Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) →
    Ψ w + ((ζ * ‖w - y‖ ^ 2 : ℝ) : EReal) ≤ Ψ y + ((⟪Υ y, y - w⟫ : ℝ) : EReal)

/-- Definitional equality for `Papers.arxiv_2605_00002.IsPsiStronglyPseudomonotoneOn`. -/
lemma isPsiStronglyPseudomonotoneOn_def (Ω : Set H) (ζ : ℝ) (Υ : H → H) (Ψ : H → EReal) :
    IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ =
      (∀ w ∈ Ω, ∀ y ∈ Ω, Ψ w ≠ ⊤ → Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) →
        Ψ w + ((ζ * ‖w - y‖ ^ 2 : ℝ) : EReal) ≤ Ψ y + ((⟪Υ y, y - w⟫ : ℝ) : EReal)) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2605_00002.IsPsiStronglyPseudomonotoneOn`. -/
@[simp, grind =]
lemma isPsiStronglyPseudomonotoneOn_iff {Ω : Set H} {ζ : ℝ} {Υ : H → H} {Ψ : H → EReal} :
    IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ ↔
      ∀ w ∈ Ω, ∀ y ∈ Ω, Ψ w ≠ ⊤ → Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) →
        Ψ w + ((ζ * ‖w - y‖ ^ 2 : ℝ) : EReal) ≤ Ψ y + ((⟪Υ y, y - w⟫ : ℝ) : EReal) :=
  Iff.rfl

/-- Assumption `(A1*)`: `Υ : H → H` is `Ψ`-pseudomonotone on `Ω` if for all `w, y ∈ Ω` with
`Ψ w ≠ ⊤`, `Ψ w ≤ Ψ y + ⟪Υ w, y - w⟫` implies `Ψ w ≤ Ψ y + ⟪Υ y, y - w⟫`. -/
def IsPsiPseudomonotoneOn (Ω : Set H) (Υ : H → H) (Ψ : H → EReal) : Prop :=
  ∀ w ∈ Ω, ∀ y ∈ Ω, Ψ w ≠ ⊤ → Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) →
    Ψ w ≤ Ψ y + ((⟪Υ y, y - w⟫ : ℝ) : EReal)

/-- Definitional equality for `Papers.arxiv_2605_00002.IsPsiPseudomonotoneOn`. -/
lemma isPsiPseudomonotoneOn_def (Ω : Set H) (Υ : H → H) (Ψ : H → EReal) :
    IsPsiPseudomonotoneOn Ω Υ Ψ =
      (∀ w ∈ Ω, ∀ y ∈ Ω, Ψ w ≠ ⊤ → Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) →
        Ψ w ≤ Ψ y + ((⟪Υ y, y - w⟫ : ℝ) : EReal)) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2605_00002.IsPsiPseudomonotoneOn`. -/
@[simp, grind =]
lemma isPsiPseudomonotoneOn_iff {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} :
    IsPsiPseudomonotoneOn Ω Υ Ψ ↔
      ∀ w ∈ Ω, ∀ y ∈ Ω, Ψ w ≠ ⊤ → Ψ w ≤ Ψ y + ((⟪Υ w, y - w⟫ : ℝ) : EReal) →
        Ψ w ≤ Ψ y + ((⟪Υ y, y - w⟫ : ℝ) : EReal) :=
  Iff.rfl

/-- When `Ψ = 0`, `Papers.arxiv_2605_00002.IsPsiPseudomonotoneOn` coincides with
`GameTheory.IsPseudoMonotoneOperatorOn`. -/
theorem isPsiPseudomonotoneOn_zero_iff {Ω : Set H} {Υ : H → H} :
    IsPsiPseudomonotoneOn Ω Υ (0 : H → EReal) ↔
      GameTheory.IsPseudoMonotoneOperatorOn Ω Υ := by
  simp [isPsiPseudomonotoneOn_iff, GameTheory.isPseudoMonotoneOperatorOn_iff]

/-- Remark 1 implication `(1) ⇒ (A1)`: every `ζ`-strongly monotone operator on `Ω` is
`Ψ`-strongly pseudomonotone with modulus `ζ` on `Ω` for any regularizer `Ψ` avoiding `⊥`. -/
theorem isPsiStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn
    {Ω : Set H} {ζ : ℝ} {Υ : H → H} {Ψ : H → EReal} (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn Ω ζ Υ) :
    IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ := by
  intro w hw y hy hw_top hle
  rcases eq_or_ne (Ψ y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_coe]
    exact le_top
  · have hm := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong) y hy w hw
    rw [inner_sub_left, norm_sub_rev y w] at hm
    rw [← EReal.coe_toReal hw_top (hΨ_bot w), ← EReal.coe_toReal hy_top (hΨ_bot y)] at hle ⊢
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Remark 1 implication `(A1) ⇒ (A1*)`: every `Ψ`-strongly pseudomonotone operator with `0 ≤ ζ`
is `Ψ`-pseudomonotone on `Ω`. -/
theorem IsPsiStronglyPseudomonotoneOn.isPsiPseudomonotoneOn
    {Ω : Set H} {ζ : ℝ} {Υ : H → H} {Ψ : H → EReal} (hζ : 0 ≤ ζ)
    (h : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ) :
    IsPsiPseudomonotoneOn Ω Υ Ψ := by
  intro w hw y hy hw_top hle
  have hstr := h w hw y hy hw_top hle
  have hnonneg : Ψ w ≤ Ψ w + ((ζ * ‖w - y‖ ^ 2 : ℝ) : EReal) :=
    le_add_of_nonneg_right (EReal.coe_nonneg.mpr (mul_nonneg hζ (sq_nonneg _)))
  exact hnonneg.trans hstr

/-- Remark 1 implication `(2) ⇒ (A1*)`: every monotone operator on `Ω` is `Ψ`-pseudomonotone on
`Ω` for any regularizer `Ψ` avoiding `⊥`. -/
theorem isPsiPseudomonotoneOn_of_isMonotoneOperatorOn
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hmono : GameTheory.IsMonotoneOperatorOn Ω Υ) :
    IsPsiPseudomonotoneOn Ω Υ Ψ := by
  have h0 : GameTheory.IsStronglyMonotoneOperatorOn Ω 0 Υ :=
    GameTheory.isStronglyMonotoneOperatorOn_iff.mpr fun x hx y hy ↦ by
      simpa using (GameTheory.isMonotoneOperatorOn_iff.mp hmono) x hx y hy
  exact
    (isPsiStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn hΨ_bot h0).isPsiPseudomonotoneOn
      le_rfl

/-- Uniqueness of solutions of `MVIP(Υ, Ω, Ψ)` under `(A1)` with `ζ > 0` (corrected Remark 1). -/
theorem eq_of_isMixedVariationalInequalitySol
    {Ω : Set H} {ζ : ℝ} {Υ : H → H} {Ψ : H → EReal} (hζ : 0 < ζ)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    {w₁ w₂ : H} (hw₁ : IsMixedVariationalInequalitySol Ω Υ Ψ w₁)
    (hw₂ : IsMixedVariationalInequalitySol Ω Υ Ψ w₂) :
    w₁ = w₂ := by
  by_contra hne
  have h1 := hA1 w₁ hw₁.mem w₂ hw₂.mem hw₁.2.2.1 (hw₁.2.2.2 w₂ hw₂.mem)
  have h2 := hw₂.2.2.2 w₁ hw₁.mem
  rw [← EReal.coe_toReal hw₁.2.2.1 hw₁.2.1, ← EReal.coe_toReal hw₂.2.2.1 hw₂.2.1] at h1 h2
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have hopp : w₁ - w₂ = -(w₂ - w₁) := by abel
  rw [hopp, inner_neg_right] at h2
  have hpos : 0 < ζ * ‖w₁ - w₂‖ ^ 2 :=
    mul_pos hζ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  linarith

/-- **Pythagoras identity** on real inner product spaces:
`2 ⟪a - b, c - b⟫ = ‖a - b‖^2 + ‖c - b‖^2 - ‖a - c‖^2`. -/
theorem pythagoras_inner_eq (a b c : H) :
    2 * ⟪a - b, c - b⟫ = ‖a - b‖ ^ 2 + ‖c - b‖ ^ 2 - ‖a - c‖ ^ 2 := by
  have hid : a - c = (a - b) - (c - b) := by abel
  rw [hid, norm_sub_sq_real (a - b) (c - b)]
  ring

end MonotonicityAndPythagoras

/-! ### 4. Proximal Forward-Backward Map, Moduli, and Fundamental Inequalities -/

section ModuliAndOperators

/-- Contraction modulus `Ξ := (1 + 2 μ ζ - μ^2 L^2)^(-1/2)` associated with step size `μ`,
strong pseudomonotonicity modulus `ζ`, and Lipschitz constant `L`. -/
noncomputable def xiModulus (μ ζ L : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 2 * μ * ζ - μ ^ 2 * L ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2605_00002.xiModulus`. -/
lemma xiModulus_def (μ ζ L : ℝ) :
    xiModulus μ ζ L = 1 / Real.sqrt (1 + 2 * μ * ζ - μ ^ 2 * L ^ 2) :=
  rfl

/-- Upper residual modulus `Λ := 4ζ / (4ζ - μ L^2)` (`1 < Λ < 2` under `(A3)`). -/
noncomputable def lambdaModulus (μ ζ L : ℝ) : ℝ :=
  (4 * ζ) / (4 * ζ - μ * L ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2605_00002.lambdaModulus`. -/
lemma lambdaModulus_def (μ ζ L : ℝ) :
    lambdaModulus μ ζ L = (4 * ζ) / (4 * ζ - μ * L ^ 2) :=
  rfl

/-- Under `0 < μ` and `(A3)` (`μ L^2 < 2 ζ`), `1 < 1 + 2 μ ζ - μ^2 L^2`. -/
theorem one_lt_xiModulus_radicand {μ ζ L : ℝ} (hμ : 0 < μ) (hA3 : μ * L ^ 2 < 2 * ζ) :
    1 < 1 + 2 * μ * ζ - μ ^ 2 * L ^ 2 := by
  have h1 : μ * L ^ 2 * μ < 2 * ζ * μ := mul_lt_mul_of_pos_right hA3 hμ
  linarith

/-- Under `0 < μ` and `(A3)` (`μ L^2 < 2 ζ`), `0 < xiModulus μ ζ L`. -/
theorem xiModulus_pos {μ ζ L : ℝ} (hμ : 0 < μ) (hA3 : μ * L ^ 2 < 2 * ζ) :
    0 < xiModulus μ ζ L := by
  rw [xiModulus_def]
  exact one_div_pos.mpr
    (Real.sqrt_pos.mpr (lt_trans zero_lt_one (one_lt_xiModulus_radicand hμ hA3)))

/-- Under `0 < μ` and `(A3)` (`μ L^2 < 2 ζ`), `xiModulus μ ζ L < 1`. -/
theorem xiModulus_lt_one {μ ζ L : ℝ} (hμ : 0 < μ) (hA3 : μ * L ^ 2 < 2 * ζ) :
    xiModulus μ ζ L < 1 := by
  have hrad := one_lt_xiModulus_radicand hμ hA3
  rw [xiModulus_def, div_lt_one (Real.sqrt_pos.mpr (lt_trans zero_lt_one hrad))]
  exact (Real.lt_sqrt zero_le_one).mpr (by simpa using hrad)

/-- Under `0 < μ`, `0 < L`, and `(A3)` (`μ L^2 < 2 ζ`), `1 < lambdaModulus μ ζ L`. -/
theorem lambdaModulus_gt_one {μ ζ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hA3 : μ * L ^ 2 < 2 * ζ) :
    1 < lambdaModulus μ ζ L := by
  have hpos : 0 < μ * L ^ 2 := mul_pos hμ (sq_pos_of_pos hL)
  rw [lambdaModulus_def, one_lt_div (by linarith)]
  linarith

/-- Under `0 ≤ μ` and `(A3)` (`μ L^2 < 2 ζ`), `1 ≤ lambdaModulus μ ζ L`. -/
theorem one_le_lambdaModulus {μ ζ L : ℝ} (hμ : 0 ≤ μ) (hA3 : μ * L ^ 2 < 2 * ζ) :
    1 ≤ lambdaModulus μ ζ L := by
  have hnn : 0 ≤ μ * L ^ 2 := mul_nonneg hμ (sq_nonneg L)
  rw [lambdaModulus_def, one_le_div (by linarith)]
  linarith

/-- Under `0 ≤ μ` and `(A3)` (`μ L^2 < 2 ζ`), `lambdaModulus μ ζ L < 2`. -/
theorem lambdaModulus_lt_two {μ ζ L : ℝ} (hμ : 0 ≤ μ) (hA3 : μ * L ^ 2 < 2 * ζ) :
    lambdaModulus μ ζ L < 2 := by
  have hnn : 0 ≤ μ * L ^ 2 := mul_nonneg hμ (sq_nonneg L)
  rw [lambdaModulus_def, div_lt_iff₀ (by linarith)]
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proximal forward-backward operator `H(w) := mviProx Ω Ψ μ (w - μ • Υ w)`. -/
noncomputable def mviOperator (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ : ℝ) (w : H) : H :=
  mviProx Ω Ψ μ (w - μ • Υ w)

/-- Definitional unfolding of `Papers.arxiv_2605_00002.mviOperator`. -/
lemma mviOperator_def (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ : ℝ) (w : H) :
    mviOperator Ω Ψ Υ μ w = mviProx Ω Ψ μ (w - μ • Υ w) :=
  rfl

/-- Proximal forward-backward residual `φ(w) := w - mviOperator Ω Ψ Υ μ w`. -/
noncomputable def mviResidual (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ : ℝ) (w : H) : H :=
  w - mviOperator Ω Ψ Υ μ w

/-- Definitional unfolding of `Papers.arxiv_2605_00002.mviResidual`. -/
lemma mviResidual_def (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ : ℝ) (w : H) :
    mviResidual Ω Ψ Υ μ w = w - mviOperator Ω Ψ Υ μ w :=
  rfl

/-- Zero locus characterization: `mviResidual Ω Ψ Υ μ w = 0 ↔ w = mviOperator Ω Ψ Υ μ w`. -/
@[simp, grind =]
theorem mviResidual_eq_zero_iff (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ : ℝ) (w : H) :
    mviResidual Ω Ψ Υ μ w = 0 ↔ w = mviOperator Ω Ψ Υ μ w := by
  rw [mviResidual_def, sub_eq_zero]

end ModuliAndOperators

section FundamentalInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma quad_bound_core {μ ζ L a b c : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ)
    (hL : 0 ≤ L) (hA3 : μ * L ^ 2 < 2 * ζ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (htri : b ≤ a + c)
    (hquad : (1 + 2 * μ * ζ) * a ^ 2 - 2 * μ * L * a * b + b ^ 2 ≤ c ^ 2) :
    b ≤ lambdaModulus μ ζ L * c := by
  set x := μ * ζ
  set y := μ * L ^ 2 / ζ
  set M := μ * L
  have hx : 0 < x := mul_pos hμ hζ
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hμ.le (sq_nonneg L)) hζ.le
  have hy2 : y < 2 := (div_lt_iff₀ hζ).mpr (by simpa [mul_comm] using hA3)
  have hM0 : 0 ≤ M := mul_nonneg hμ.le hL
  have hMsq : M ^ 2 = x * y := by
    dsimp only [x, y, M]
    field_simp [hζ.ne']
  have hL_eq : lambdaModulus μ ζ L = 4 / (4 - y) := by
    rw [lambdaModulus_def]
    dsimp only [y]
    have h4y : 4 - μ * L ^ 2 / ζ ≠ 0 := (by linarith : 0 < 4 - μ * L ^ 2 / ζ).ne'
    field_simp [hζ.ne']
  rw [hL_eq]
  have h4y_pos : 0 < 4 - y := by linarith
  have hden_pos : 0 < 1 + 2 * x := by linarith
  suffices hgoal : (4 - y) * b ≤ 4 * c by
    rw [div_mul_eq_mul_div, le_div_iff₀ h4y_pos]
    linarith
  have hquad' : (1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2 ≤ c ^ 2 := by
    simpa only [x, M, ← mul_assoc] using hquad
  by_cases hregime : (1 + 2 * x) * y ≤ 8
  · have hid : (1 + 2 * x) * (16 * c ^ 2 - (4 - y) ^ 2 * b ^ 2) =
        16 * (1 + 2 * x) * (c ^ 2 - ((1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2)) +
          16 * ((1 + 2 * x) * a - M * b) ^ 2 + y * (8 - (1 + 2 * x) * y) * b ^ 2 := by
      calc (1 + 2 * x) * (16 * c ^ 2 - (4 - y) ^ 2 * b ^ 2)
          = 16 * (1 + 2 * x) * (c ^ 2 - ((1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2)) +
              16 * ((1 + 2 * x) * a - M * b) ^ 2 +
              (16 * (x * y - M ^ 2) + y * (8 - (1 + 2 * x) * y)) * b ^ 2 := by ring
        _ = 16 * (1 + 2 * x) * (c ^ 2 - ((1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2)) +
              16 * ((1 + 2 * x) * a - M * b) ^ 2 + y * (8 - (1 + 2 * x) * y) * b ^ 2 := by
            rw [hMsq]; ring
    have ht1 : 0 ≤ 16 * (1 + 2 * x) * (c ^ 2 - ((1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hquad')
    have ht2 : 0 ≤ 16 * ((1 + 2 * x) * a - M * b) ^ 2 := by positivity
    have ht3 : 0 ≤ y * (8 - (1 + 2 * x) * y) * b ^ 2 :=
      mul_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hregime)) (sq_nonneg b)
    have hprod_nn : 0 ≤ (1 + 2 * x) * (16 * c ^ 2 - (4 - y) ^ 2 * b ^ 2) := by linarith
    have hdiff_nn : 0 ≤ 16 * c ^ 2 - (4 - y) ^ 2 * b ^ 2 :=
      nonneg_of_mul_nonneg_right hprod_nn hden_pos
    have hsq_le : ((4 - y) * b) ^ 2 ≤ (4 * c) ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  · push Not at hregime
    have hy_pos : 0 < y := by
      by_contra hle
      push Not at hle
      have hnonpos : (1 + 2 * x) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hden_pos.le hle
      linarith
    have h4M : 4 * M ≤ (1 + 2 * x) * y := by
      have h16 : (4 * M) ^ 2 < ((1 + 2 * x) * y) ^ 2 := by
        calc (4 * M) ^ 2 = 16 * M ^ 2 := by ring
          _ = (16 * x) * y := by rw [hMsq]; ring
          _ < (8 * (1 + 2 * x)) * y := mul_lt_mul_of_pos_right (by linarith) hy_pos
          _ = 8 * ((1 + 2 * x) * y) := by ring
          _ < ((1 + 2 * x) * y) * ((1 + 2 * x) * y) :=
              mul_lt_mul_of_pos_right hregime (by positivity)
          _ = ((1 + 2 * x) * y) ^ 2 := by ring
      exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) h16).le
    by_cases hbc : b ≤ c
    · exact (mul_le_mul_of_nonneg_left hbc h4y_pos.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) hc)
    · push Not at hbc
      have hbc_pos : 0 < b - c := sub_pos.mpr hbc
      have ha_ge : b - c ≤ a := by linarith
      by_cases hcase : (1 + 2 * x) * (b - c) ≤ M * b
      · have h1 : (1 + 2 * x - M) * b ≤ (1 + 2 * x) * c := by linarith
        have h2 : (4 - y) * (1 + 2 * x) ≤ 4 * (1 + 2 * x - M) := by linarith
        have h3 : (4 - y) * (1 + 2 * x) * b ≤ 4 * (1 + 2 * x) * c := by
          calc (4 - y) * (1 + 2 * x) * b
              ≤ (4 * (1 + 2 * x - M)) * b := mul_le_mul_of_nonneg_right h2 hb
            _ = 4 * ((1 + 2 * x - M) * b) := by ring
            _ ≤ 4 * ((1 + 2 * x) * c) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * (1 + 2 * x) * c := by ring
        have h3' : (1 + 2 * x) * ((4 - y) * b) ≤ (1 + 2 * x) * (4 * c) := by linarith
        exact le_of_mul_le_mul_left h3' hden_pos
      · push Not at hcase
        have hpoly : (1 + 2 * x) * (b - c) ^ 2 - 2 * M * (b - c) * b + b ^ 2 ≤
            (1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2 := by
          have hfac : ((1 + 2 * x) * a ^ 2 - 2 * M * a * b + b ^ 2) -
              ((1 + 2 * x) * (b - c) ^ 2 - 2 * M * (b - c) * b + b ^ 2) =
              (a - (b - c)) * ((1 + 2 * x) * (a - (b - c)) +
                2 * ((1 + 2 * x) * (b - c) - M * b)) := by ring
          have hpos_r : 0 ≤ (1 + 2 * x) * (a - (b - c)) +
              2 * ((1 + 2 * x) * (b - c) - M * b) := by
            have h1 : 0 ≤ (1 + 2 * x) * (a - (b - c)) :=
              mul_nonneg hden_pos.le (sub_nonneg.mpr ha_ge)
            linarith
          have hnn : 0 ≤ (a - (b - c)) * ((1 + 2 * x) * (a - (b - c)) +
              2 * ((1 + 2 * x) * (b - c) - M * b)) :=
            mul_nonneg (sub_nonneg.mpr ha_ge) hpos_r
          linarith
        have hfact : (b - c) * ((2 + 2 * x - 2 * M) * b - 2 * x * c) =
            ((1 + 2 * x) * (b - c) ^ 2 - 2 * M * (b - c) * b + b ^ 2) - c ^ 2 := by ring
        have hprod_le : (b - c) * ((2 + 2 * x - 2 * M) * b - 2 * x * c) ≤ 0 := by linarith
        have hlin : (1 + x - M) * b ≤ x * c := by
          have hdiv := nonpos_of_mul_nonpos_right hprod_le hbc_pos
          linarith
        have h4_rel : (4 - y) * x ≤ 4 * (1 + x - M) := by
          have hid4 : 4 * (1 + x - M) - (4 - y) * x = (2 - M) ^ 2 + (x * y - M ^ 2) := by ring
          rw [← hMsq, sub_self, add_zero] at hid4
          linarith [sq_nonneg (2 - M)]
        have h3 : (4 - y) * x * b ≤ 4 * x * c := by
          calc (4 - y) * x * b
              ≤ 4 * (1 + x - M) * b := mul_le_mul_of_nonneg_right h4_rel hb
            _ = 4 * ((1 + x - M) * b) := by ring
            _ ≤ 4 * (x * c) := mul_le_mul_of_nonneg_left hlin (by positivity)
            _ = 4 * x * c := by ring
        have h3' : x * ((4 - y) * b) ≤ x * (4 * c) := by linarith
        exact le_of_mul_le_mul_left h3' hx

private lemma lemE2_5_core
    {Ω : Set H} {ζ L μ : ℝ} {Υ : H → H} {Ψ : H → EReal} {wStar w : H}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ) (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    (hw_lip : ‖Υ w - Υ (mviOperator Ω Ψ Υ μ w)‖ ≤ L * ‖w - mviOperator Ω Ψ Υ μ w‖) :
    let p := mviOperator Ω Ψ Υ μ w
    ‖p - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖ ∧
      ⟪w - p, wStar - p⟫ ≤ ‖w - p‖ ^ 2 ∧
      (1 - xiModulus μ ζ L) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, w - p⟫ ∧
      (1 - xiModulus μ ζ L) * ‖w - wStar‖ ≤ ‖w - p‖ ∧
      ‖w - p‖ ≤ lambdaModulus μ ζ L * ‖w - wStar‖ := by
  intro p
  have hp_mem : p ∈ Ω ∧ Ψ p ≠ ⊤ :=
    mviProx_mem hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ (w - μ • Υ w)
  have hp_prox := (eq_mviProx_iff hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ
    (v := w - μ • Υ w) (p := p)).mp rfl
  have hprox_ineq := hp_prox.2.2 wStar hwStar.mem
  have hmvi_A1 := hA1 wStar hwStar.mem p hp_mem.1 hwStar.2.2.1 (hwStar.2.2.2 p hp_mem.1)
  rw [← EReal.coe_toReal hwStar.2.2.1 hwStar.2.1,
    ← EReal.coe_toReal hp_mem.2 (hΨ_bot p), ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox_ineq
  rw [← EReal.coe_toReal hwStar.2.2.1 hwStar.2.1,
    ← EReal.coe_toReal hp_mem.2 (hΨ_bot p), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmvi_A1
  have hprox_mul :
      μ * (Ψ p).toReal ≤ μ * (Ψ wStar).toReal + ⟪p - (w - μ • Υ w), wStar - p⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hprox_ineq hμ.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul] at hmul
    exact hmul
  have hA1_mul : μ * (Ψ wStar).toReal + μ * ζ * ‖wStar - p‖ ^ 2 ≤
      μ * (Ψ p).toReal + μ * ⟪Υ p, p - wStar⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hmvi_A1 hμ.le
    linarith
  have hsplit : ⟪p - (w - μ • Υ w), wStar - p⟫ =
      ⟪w - p, p - wStar⟫ - μ * ⟪Υ w, p - wStar⟫ := by
    have hpv : p - (w - μ • Υ w) = -(w - p) + μ • Υ w := by abel
    have hwp : wStar - p = -(p - wStar) := by abel
    rw [hpv, hwp, inner_add_left, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, inner_neg_right]
    ring
  rw [hsplit] at hprox_mul
  have hcombined : μ * ζ * ‖p - wStar‖ ^ 2 ≤ ⟪w - p, p - wStar⟫ + μ * ⟪Υ p - Υ w, p - wStar⟫ := by
    rw [norm_sub_rev wStar p] at hA1_mul
    have hmu_u : μ * ⟪Υ p - Υ w, p - wStar⟫ = μ * ⟪Υ p, p - wStar⟫ - μ * ⟪Υ w, p - wStar⟫ := by
      rw [inner_sub_left, mul_sub]
    linarith
  have hlip_cs : ⟪Υ p - Υ w, p - wStar⟫ ≤ L * ‖w - p‖ * ‖p - wStar‖ := by
    have hcs := real_inner_le_norm (Υ p - Υ w) (p - wStar)
    rw [norm_sub_rev (Υ p) (Υ w)] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hw_lip (norm_nonneg _))
  have hcore : μ * ζ * ‖p - wStar‖ ^ 2 ≤ ⟪w - p, p - wStar⟫ + μ * L * ‖w - p‖ * ‖p - wStar‖ := by
    nlinarith
  have hpyth := pythagoras_inner_eq w p wStar
  rw [norm_sub_rev wStar p, show wStar - p = -(p - wStar) by abel, inner_neg_right] at hpyth
  have hquad : (1 + 2 * μ * ζ) * ‖p - wStar‖ ^ 2 - 2 * μ * L * ‖p - wStar‖ * ‖w - p‖ +
      ‖w - p‖ ^ 2 ≤ ‖w - wStar‖ ^ 2 := by
    linarith
  have hitem1 : ‖p - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖ := by
    have hsq : (1 + 2 * μ * ζ - μ ^ 2 * L ^ 2) * ‖p - wStar‖ ^ 2 ≤ ‖w - wStar‖ ^ 2 := by
      have hcomp_sq : 0 ≤ (‖w - p‖ - μ * L * ‖p - wStar‖) ^ 2 := sq_nonneg _
      linarith
    have hrad := lt_trans zero_lt_one (one_lt_xiModulus_radicand hμ hA3)
    have hdiv : ‖p - wStar‖ ^ 2 ≤ (xiModulus μ ζ L * ‖w - wStar‖) ^ 2 := by
      rw [xiModulus_def, mul_pow, one_div_pow, Real.sq_sqrt hrad.le, one_div_mul_eq_div,
        le_div_iff₀ hrad, mul_comm (‖p - wStar‖ ^ 2)]
      exact hsq
    have hle := abs_le_of_sq_le_sq' hdiv (mul_nonneg (xiModulus_pos hμ hA3).le (norm_nonneg _))
    exact hle.2
  have hitem2 : ⟪w - p, wStar - p⟫ ≤ ‖w - p‖ ^ 2 := by
    have hneg : wStar - p = -(p - wStar) := by abel
    rw [hneg, inner_neg_right]
    have h4z : 4 * ζ * (μ * L * ‖w - p‖ * ‖p - wStar‖ - μ * ζ * ‖p - wStar‖ ^ 2) =
        μ * L ^ 2 * ‖w - p‖ ^ 2 - μ * (2 * ζ * ‖p - wStar‖ - L * ‖w - p‖) ^ 2 := by ring
    have h4z_le : 4 * ζ * (μ * L * ‖w - p‖ * ‖p - wStar‖ - μ * ζ * ‖p - wStar‖ ^ 2) ≤
        4 * ζ * ‖w - p‖ ^ 2 := by
      have hml : μ * L ^ 2 * ‖w - p‖ ^ 2 ≤ 4 * ζ * ‖w - p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith [mul_nonneg hμ.le (sq_nonneg (2 * ζ * ‖p - wStar‖ - L * ‖w - p‖))]
    have hle_b : μ * L * ‖w - p‖ * ‖p - wStar‖ - μ * ζ * ‖p - wStar‖ ^ 2 ≤ ‖w - p‖ ^ 2 :=
      le_of_mul_le_mul_left h4z_le (by positivity)
    linarith
  have hitem3 : (1 - xiModulus μ ζ L) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, w - p⟫ := by
    have hrew : w - p = (w - wStar) - (p - wStar) := by abel
    rw [hrew, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪w - wStar, p - wStar⟫ ≤ ‖w - wStar‖ * ‖p - wStar‖ := real_inner_le_norm _ _
    have hprod : ‖w - wStar‖ * ‖p - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hitem1 (norm_nonneg (w - wStar))
      linarith [show ‖w - wStar‖ * (xiModulus μ ζ L * ‖w - wStar‖) =
        xiModulus μ ζ L * ‖w - wStar‖ ^ 2 by ring]
    linarith
  have hitem4 : (1 - xiModulus μ ζ L) * ‖w - wStar‖ ≤ ‖w - p‖ := by
    have htri : ‖w - wStar‖ ≤ ‖w - p‖ + ‖p - wStar‖ := by
      rw [show w - wStar = (w - p) + (p - wStar) by abel]
      exact norm_add_le _ _
    linarith
  have hitem5 : ‖w - p‖ ≤ lambdaModulus μ ζ L * ‖w - wStar‖ := by
    have htri : ‖w - p‖ ≤ ‖p - wStar‖ + ‖w - wStar‖ := by
      rw [show w - p = (w - wStar) - (p - wStar) by abel]
      have := norm_sub_le (w - wStar) (p - wStar)
      linarith
    exact quad_bound_core hμ hζ hL hA3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) htri hquad
  exact ⟨hitem1, hitem2, hitem3, hitem4, hitem5⟩

section RestrictedA2

variable {Ω : Set H} {ζ L μ : ℝ} {Υ : H → H} {Ψ : H → EReal} {wStar : H}

/-- Lemma (i) on `Ω`: under `(A1)`, `(A2)` on `Ω`, and `(A3)`, every `w ∈ Ω` satisfies
`‖mviOperator Ω Ψ Υ μ w - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖`. -/
theorem mviOperator_sub_norm_le_on
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    {w : H} (hw : w ∈ Ω) :
    ‖mviOperator Ω Ψ Υ μ w - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w hw (mviOperator Ω Ψ Υ μ w)
      (mviProx_mem hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ (w - μ • Υ w)).1)).1

/-- Lemma (ii) on `Ω`: under `(A1)`, `(A2)` on `Ω`, and `(A3)`, every `w ∈ Ω` satisfies
`⟪w - mviOperator Ω Ψ Υ μ w, wStar - mviOperator Ω Ψ Υ μ w⟫ ≤ ‖w - mviOperator Ω Ψ Υ μ w‖^2`. -/
theorem inner_mviResidual_sub_sol_le_on
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    {w : H} (hw : w ∈ Ω) :
    ⟪mviResidual Ω Ψ Υ μ w, wStar - mviOperator Ω Ψ Υ μ w⟫ ≤
      ‖mviResidual Ω Ψ Υ μ w‖ ^ 2 :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w hw (mviOperator Ω Ψ Υ μ w)
      (mviProx_mem hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ (w - μ • Υ w)).1)).2.1

/-- Lemma (iii) on `Ω`: under `(A1)`, `(A2)` on `Ω`, and `(A3)`, every `w ∈ Ω` satisfies
`(1 - xiModulus μ ζ L) * ‖w - wStar‖^2 ≤ ⟪w - wStar, mviResidual Ω Ψ Υ μ w⟫`. -/
theorem inner_sub_sol_mviResidual_ge_on
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    {w : H} (hw : w ∈ Ω) :
    (1 - xiModulus μ ζ L) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, mviResidual Ω Ψ Υ μ w⟫ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w hw (mviOperator Ω Ψ Υ μ w)
      (mviProx_mem hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ (w - μ • Υ w)).1)).2.2.1

/-- Lemma (iv) on `Ω`: under `(A1)`, `(A2)` on `Ω`, and `(A3)`, every `w ∈ Ω` satisfies
`(1 - xiModulus μ ζ L) * ‖w - wStar‖ ≤ ‖mviResidual Ω Ψ Υ μ w‖`. -/
theorem norm_mviResidual_ge_on
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    {w : H} (hw : w ∈ Ω) :
    (1 - xiModulus μ ζ L) * ‖w - wStar‖ ≤ ‖mviResidual Ω Ψ Υ μ w‖ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w hw (mviOperator Ω Ψ Υ μ w)
      (mviProx_mem hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ (w - μ • Υ w)).1)).2.2.2.1

/-- Residual upper bound on `Ω`: under `(A1)`, `(A2)` on `Ω`, and `(A3)`, every `w ∈ Ω` satisfies
`‖mviResidual Ω Ψ Υ μ w‖ ≤ lambdaModulus μ ζ L * ‖w - wStar‖`. -/
theorem norm_mviResidual_le_on
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    {w : H} (hw : w ∈ Ω) :
    ‖mviResidual Ω Ψ Υ μ w‖ ≤ lambdaModulus μ ζ L * ‖w - wStar‖ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w hw (mviOperator Ω Ψ Υ μ w)
      (mviProx_mem hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ (w - μ • Υ w)).1)).2.2.2.2

end RestrictedA2

section GlobalA2

variable {Ω : Set H} {ζ L μ : ℝ} {Υ : H → H} {Ψ : H → EReal} {wStar : H}

/-- Lemma (i) globally on `H`: under `(A1)` on `Ω`, global `(A2)` on `H`, and `(A3)`, every
`w : H` satisfies `‖mviOperator Ω Ψ Υ μ w - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖`. -/
theorem mviOperator_sub_norm_le
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) (w : H) :
    ‖mviOperator Ω Ψ Υ μ w - wStar‖ ≤ xiModulus μ ζ L * ‖w - wStar‖ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w (mviOperator Ω Ψ Υ μ w))).1

/-- Lemma (ii) globally on `H`: under `(A1)` on `Ω`, global `(A2)` on `H`, and `(A3)`, every
`w : H` satisfies
`⟪mviResidual Ω Ψ Υ μ w, wStar - mviOperator Ω Ψ Υ μ w⟫ ≤ ‖mviResidual Ω Ψ Υ μ w‖^2`. -/
theorem inner_mviResidual_sub_sol_le
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) (w : H) :
    ⟪mviResidual Ω Ψ Υ μ w, wStar - mviOperator Ω Ψ Υ μ w⟫ ≤ ‖mviResidual Ω Ψ Υ μ w‖ ^ 2 :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w (mviOperator Ω Ψ Υ μ w))).2.1

/-- Lemma (iii) globally on `H`: under `(A1)` on `Ω`, global `(A2)` on `H`, and `(A3)`, every
`w : H` satisfies `(1 - xiModulus μ ζ L) * ‖w - wStar‖^2 ≤ ⟪w - wStar, mviResidual Ω Ψ Υ μ w⟫`.
-/
theorem inner_sub_sol_mviResidual_ge
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) (w : H) :
    (1 - xiModulus μ ζ L) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, mviResidual Ω Ψ Υ μ w⟫ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w (mviOperator Ω Ψ Υ μ w))).2.2.1

/-- Lemma (iv) globally on `H`: under `(A1)` on `Ω`, global `(A2)` on `H`, and `(A3)`, every
`w : H` satisfies `(1 - xiModulus μ ζ L) * ‖w - wStar‖ ≤ ‖mviResidual Ω Ψ Υ μ w‖`. -/
theorem norm_mviResidual_ge
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) (w : H) :
    (1 - xiModulus μ ζ L) * ‖w - wStar‖ ≤ ‖mviResidual Ω Ψ Υ μ w‖ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w (mviOperator Ω Ψ Υ μ w))).2.2.2.1

/-- Global residual upper bound on `H`: under `(A1)` on `Ω`, global `(A2)` on `H`, and `(A3)`,
every `w : H` satisfies `‖mviResidual Ω Ψ Υ μ w‖ ≤ lambdaModulus μ ζ L * ‖w - wStar‖`. -/
theorem norm_mviResidual_le
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar) (w : H) :
    ‖mviResidual Ω Ψ Υ μ w‖ ≤ lambdaModulus μ ζ L * ‖w - wStar‖ :=
  (lemE2_5_core hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA3 hwStar
    (hA2 w (mviOperator Ω Ψ Υ μ w))).2.2.2.2

end GlobalA2

end FundamentalInequalities

end Papers.arxiv_2605_00002
