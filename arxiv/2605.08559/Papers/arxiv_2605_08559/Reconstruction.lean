module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, "Structure-Preserving
   Reconstruction of Convex Lipschitz Functionals on Hilbert Spaces from Finite Samples",
   arXiv:2605.08559, https://arxiv.org/abs/2605.08559. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2605_08559.PrimalDual

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quantitative Complexity Estimates and Structure-Preserving Reconstruction

This module formalizes the metric covering invariants, finite-dimensional dual-ball volumetric
covering bounds, main quantitative reconstruction theorems, and an infinite-dimensional benchmark
witness on $\ell^2(\mathbb{N}; \mathbb{R})$ for structure-preserving reconstruction of convex
Lipschitz functionals on Hilbert spaces from finite samples (`arXiv:2605.08559`) under standard
Lean axioms.

Given a real Hilbert space $H$ (without even requiring separability, as compactness of $C$ makes
$C$ itself separable), a compact convex subset $C \subseteq H$ with positive
diameter $D = \mathrm{diam}(C) > 0$, a convex $L$-Lipschitz functional $\rho : C \to \mathbb{R}$
($L > 0$), and an accuracy parameter $\varepsilon > 0$, we establish:
1. Open-ball $\delta$-nets (`IsOpenCoverNet`), the internal open-ball covering number
   $N_\delta(C)$ (`openCoveringNumber`), its attainment on compact sets, its comparison with
   `Metric.coveringNumber`, and the effective linear dimension $d_C(\alpha)$
   (`effectiveLinearDim`) together with subspace attainment (`exists_subspace_effectiveLinearDim`).
2. The complexity bounds $d_C(\alpha) \le N_\alpha(C)$ (`effectiveLinearDim_le_openCoveringNumber`)
   and the volumetric Euclidean ball-covering bound $M \le (1 + 2L/\eta)^d$ for $\eta$-nets of
   $V_d \cap \overline{B}_H(0, L)$ (`exists_isNet_subspace_closedBall_card_le`,
   `finite_d_M_estimates`).
3. The quantitative structure-preserving reconstruction formulas (`reconstruction_of_isNet`,
   `reconstruction_full`, `exists_reconstruction_full`, `reconstruction_from_finite_data`),
   producing a finite-dimensional subspace $V_d \subseteq H$ of dimension
   $d = d_C(\varepsilon / (16L)) \le N_{\varepsilon/(16L)}(C)$ and a dual net
   $p_1, \dots, p_M \in V_d \cap \overline{B}_H(0, L)$ with
   $M \le (1 + 16 L D / \varepsilon)^d$ whose induced `discretizedDual` functional is globally
   convex, globally $L$-Lipschitz, and uniformly within $\varepsilon$ of $\rho$ on $C$.
4. An explicit infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N}; \mathbb{R})$
   via the Hilbert cube `hilbertCubeL2` and norm functional $x \mapsto \|x\|$, verifying joint
   satisfiability of all hypotheses on a compact convex set that is not contained in any
   finite-dimensional subspace (`hilbertCubeL2_reconstruction_witness`).

## Main declarations

* `Papers.arxiv_2605_08559.IsOpenCoverNet`, `Papers.arxiv_2605_08559.openCoveringNumber`:
  internal open-ball $\delta$-net predicate and minimal open-ball covering number $N_\delta(C)$.
* `Papers.arxiv_2605_08559.effectiveLinearDim`,
  `Papers.arxiv_2605_08559.exists_subspace_effectiveLinearDim`: effective linear dimension
  $d_C(\alpha)$ and compact attainment.
* `Papers.arxiv_2605_08559.effectiveLinearDim_le_openCoveringNumber`,
  `Papers.arxiv_2605_08559.exists_isNet_subspace_closedBall_card_le`,
  `Papers.arxiv_2605_08559.finite_d_M_estimates`: finiteness and volumetric dual-ball covering
  estimates.
* `Papers.arxiv_2605_08559.reconstruction_of_isNet`,
  `Papers.arxiv_2605_08559.reconstruction_full`,
  `Papers.arxiv_2605_08559.exists_reconstruction_full`,
  `Papers.arxiv_2605_08559.reconstruction_from_finite_data`: quantitative and headline
  structure-preserving reconstruction theorems from finite sample data.
* `Papers.arxiv_2605_08559.hilbertCubeL2`,
  `Papers.arxiv_2605_08559.hilbertCubeL2_reconstruction_witness`: infinite-dimensional Hilbert
  cube in $\ell^2(\mathbb{N}; \mathbb{R})$ and joint non-vacuity witness.

## Source correspondence

From `Main.tex` (`arXiv:2605.08559`):

* Section 2.1: `IsOpenCoverNet`, `openCoveringNumber`,
  `exists_finset_card_eq_openCoveringNumber`, `exists_fin_openCoveringNumber`,
  `coveringNumber_le_openCoveringNumber`.
* Setting 3.1 & Theorem 3.1:
  `reconstruction_from_finite_data`.
* Theorem 4.1:
  `effectiveLinearDim`, `whitneyMcShaneExt_approx_on_isNet`, `reconstruction_of_isNet`,
  `reconstruction_full`, `exists_reconstruction_full`.
* Lemma 4.5: `exists_subspace_effectiveLinearDim`,
  `effectiveLinearDim_le_openCoveringNumber`, `exists_isNet_subspace_closedBall_card_le`,
  `finite_d_M_estimates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08559

open scoped InnerProductSpace NNReal ENNReal

/-! ### Open-ball nets and open-ball covering numbers -/

/-- A subset `X` of a pseudometric space `E` is an internal open-ball `δ`-net of `C` if `X ⊆ C`
and the open balls of radius `δ` centered at points of `X` cover `C`. -/
def IsOpenCoverNet {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C X : Set E) : Prop :=
  X ⊆ C ∧ C ⊆ ⋃ ξ ∈ X, Metric.ball ξ δ

/-- Definitional unfolding of `IsOpenCoverNet`. -/
theorem isOpenCoverNet_def {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C X : Set E) :
    IsOpenCoverNet δ C X = (X ⊆ C ∧ C ⊆ ⋃ ξ ∈ X, Metric.ball ξ δ) := rfl

/-- Logical characterization of `IsOpenCoverNet`. -/
@[simp, grind =]
theorem isOpenCoverNet_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C X : Set E} :
    IsOpenCoverNet δ C X ↔ X ⊆ C ∧ C ⊆ ⋃ ξ ∈ X, Metric.ball ξ δ := Iff.rfl

/-- An internal open-ball `δ`-net of `C` is contained in `C`. -/
theorem IsOpenCoverNet.subset {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C X : Set E}
    (h : IsOpenCoverNet δ C X) : X ⊆ C := h.1

/-- Every point of `C` lies at distance strictly less than `δ` from some center in an open-ball
`δ`-net `X`. -/
theorem IsOpenCoverNet.exists_dist_lt {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C X : Set E}
    (h : IsOpenCoverNet δ C X) {x : E} (hx : x ∈ C) : ∃ ξ ∈ X, dist x ξ < δ := by
  obtain ⟨ξ, hξ, hball⟩ := Set.mem_iUnion₂.1 (h.2 hx)
  exact ⟨ξ, hξ, Metric.mem_ball.1 hball⟩

/-- Every open-ball `δ`-net of a nonempty set is nonempty. -/
theorem IsOpenCoverNet.nonempty {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C X : Set E}
    (h : IsOpenCoverNet δ C X) (hC : C.Nonempty) : X.Nonempty := by
  obtain ⟨x, hx⟩ := hC
  obtain ⟨ξ, hξ, -⟩ := h.exists_dist_lt hx
  exact ⟨ξ, hξ⟩

/-- Monotonicity of `IsOpenCoverNet` in the radius parameter. -/
theorem IsOpenCoverNet.mono_radius {E : Type*} [PseudoMetricSpace E] {δ₁ δ₂ : ℝ} {C X : Set E}
    (hδ : δ₁ ≤ δ₂) (h : IsOpenCoverNet δ₁ C X) : IsOpenCoverNet δ₂ C X := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ, hlt⟩ := h.exists_dist_lt hx
  exact Set.mem_iUnion₂.2 ⟨ξ, hξ, Metric.mem_ball.2 (hlt.trans_le hδ)⟩

/-- Every internal open-ball `δ`-net is a closed-ball `δ`-net (`IsNet`). -/
theorem IsOpenCoverNet.isNet {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C X : Set E}
    (h : IsOpenCoverNet δ C X) : IsNet δ C X :=
  isNet_iff.2 ⟨h.subset, fun _ hx ↦
    let ⟨ξ, hξ, hlt⟩ := h.exists_dist_lt hx
    ⟨ξ, hξ, hlt.le⟩⟩

/-- Every compact subset of a pseudometric space admits a finite internal open-ball `δ`-net for
every `δ > 0`. -/
theorem exists_finite_isOpenCoverNet_of_isCompact {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    (hδ : 0 < δ) {C : Set E} (hC : IsCompact C) :
    ∃ X, X.Finite ∧ IsOpenCoverNet δ C X := by
  obtain ⟨X, hXC, hXfin, hcov⟩ := hC.elim_finite_subcover_image
    (c := fun ξ ↦ Metric.ball ξ δ) (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion₂.2 ⟨x, hx, Metric.mem_ball_self hδ⟩)
  exact ⟨X, hXfin, hXC, hcov⟩

/-- Every compact subset of a pseudometric space admits a `Finset` internal open-ball `δ`-net for
every `δ > 0`. -/
theorem exists_finset_isOpenCoverNet_of_isCompact {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    (hδ : 0 < δ) {C : Set E} (hC : IsCompact C) :
    ∃ s : Finset E, IsOpenCoverNet δ C (s : Set E) := by
  obtain ⟨X, hXfin, hXcov⟩ := exists_finite_isOpenCoverNet_of_isCompact hδ hC
  exact ⟨hXfin.toFinset, by simpa using hXcov⟩

/-- The internal open-ball covering number $N_\delta(C)$, defined as the minimal cardinality of a
finite subset `s ⊆ C` whose open balls of radius `δ` cover `C`. -/
noncomputable def openCoveringNumber {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C : Set E) : ℕ :=
  sInf { k : ℕ | ∃ s : Finset E, s.card = k ∧ IsOpenCoverNet δ C (s : Set E) }

/-- Definitional unfolding of `openCoveringNumber`. -/
theorem openCoveringNumber_def {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C : Set E) :
    openCoveringNumber δ C =
      sInf { k : ℕ | ∃ s : Finset E, s.card = k ∧ IsOpenCoverNet δ C (s : Set E) } := rfl

/-- Any finite internal open-ball `δ`-net `s` of `C` bounds `openCoveringNumber δ C` from above. -/
theorem openCoveringNumber_le_of_finset {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C : Set E}
    {s : Finset E} (hs : IsOpenCoverNet δ C (s : Set E)) :
    openCoveringNumber δ C ≤ s.card :=
  Nat.sInf_le ⟨s, rfl, hs⟩

/-- For any compact set `C` and `δ > 0`, `openCoveringNumber δ C` is attained by a `Finset`
open-ball `δ`-net of `C`. -/
theorem exists_finset_card_eq_openCoveringNumber {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    (hδ : 0 < δ) {C : Set E} (hC : IsCompact C) :
    ∃ s : Finset E, s.card = openCoveringNumber δ C ∧ IsOpenCoverNet δ C (s : Set E) := by
  obtain ⟨s₀, hs₀⟩ := exists_finset_isOpenCoverNet_of_isCompact hδ hC
  exact Nat.sInf_mem (s := { k : ℕ | ∃ s : Finset E, s.card = k ∧ IsOpenCoverNet δ C (s : Set E) })
    ⟨s₀.card, s₀, rfl, hs₀⟩

/-- For any nonempty compact set `C` and `δ > 0`, `openCoveringNumber δ C` is strictly positive. -/
theorem openCoveringNumber_pos {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 < δ)
    {C : Set E} (hCne : C.Nonempty) (hC : IsCompact C) :
    0 < openCoveringNumber δ C := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_card_eq_openCoveringNumber hδ hC
  have hs_ne : s.Nonempty := Finset.coe_nonempty.1 (hs.nonempty hCne)
  exact hcard ▸ Finset.card_pos.2 hs_ne

/-- For any nonempty compact set `C` and `δ > 0`, `openCoveringNumber δ C` is positive and
attained by an injective `Fin (openCoveringNumber δ C)`-indexed open-ball `δ`-net of `C`. -/
theorem exists_fin_openCoveringNumber {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 < δ)
    {C : Set E} (hCne : C.Nonempty) (hC : IsCompact C) :
    0 < openCoveringNumber δ C ∧
      ∃ ξ : Fin (openCoveringNumber δ C) → E,
        Function.Injective ξ ∧ IsOpenCoverNet δ C (Set.range ξ) := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_card_eq_openCoveringNumber hδ hC
  have hs_ne : s.Nonempty := Finset.coe_nonempty.1 (hs.nonempty hCne)
  have hpos : 0 < openCoveringNumber δ C := hcard ▸ Finset.card_pos.2 hs_ne
  let e : Fin (openCoveringNumber δ C) ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨hpos, fun n ↦ (e n : E), Subtype.val_injective.comp e.injective, ?_⟩
  have hrange : Set.range (fun n ↦ (e n : E)) = (s : Set E) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rwa [hrange]

/-- Antitonicity of `openCoveringNumber` in the radius parameter on compact sets. -/
theorem openCoveringNumber_anti {E : Type*} [PseudoMetricSpace E] {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) {C : Set E} (hC : IsCompact C) :
    openCoveringNumber δ₂ C ≤ openCoveringNumber δ₁ C := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_card_eq_openCoveringNumber hδ₁ hC
  exact hcard ▸ openCoveringNumber_le_of_finset (hs.mono_radius hδ)

/-- On any compact set `C` with `δ > 0`, the closed-ball internal covering number
`Metric.coveringNumber δ.toNNReal C` is bounded above by `openCoveringNumber δ C`. -/
theorem coveringNumber_le_openCoveringNumber {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    (hδ : 0 < δ) {C : Set E} (hC : IsCompact C) :
    Metric.coveringNumber δ.toNNReal C ≤ (openCoveringNumber δ C : ℕ∞) := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_card_eq_openCoveringNumber hδ hC
  obtain ⟨hsub, hcov⟩ := (isNet_iff_isCover hδ.le).1 hs.isNet
  calc
    Metric.coveringNumber δ.toNNReal C ≤ (s : Set E).encard := hcov.coveringNumber_le_encard hsub
    _ = (openCoveringNumber δ C : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, hcard]

/-- Conversely, for `0 < δ₁ < δ₂` on a compact set `C`, `openCoveringNumber δ₂ C` is bounded above
by the closed-ball covering number `Metric.coveringNumber δ₁.toNNReal C`. -/
theorem openCoveringNumber_le_coveringNumber_of_lt {E : Type*} [PseudoMetricSpace E]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) {C : Set E} (hC : IsCompact C) :
    (openCoveringNumber δ₂ C : ℕ∞) ≤ Metric.coveringNumber δ₁.toNNReal C := by
  obtain ⟨X, hXC, hXfin, hXnet⟩ := exists_finite_isNet_of_isCompact hδ₁ hC
  obtain ⟨-, hXcov⟩ := (isNet_iff_isCover hδ₁.le).1 hXnet
  have hlt_top : Metric.coveringNumber δ₁.toNNReal C ≠ ⊤ := by
    refine ne_top_of_le_ne_top hXfin.encard_lt_top.ne ?_
    exact hXcov.coveringNumber_le_encard hXC
  obtain ⟨Y, hYC, hYfin, hYcov, henc⟩ := Metric.exists_set_encard_eq_coveringNumber hlt_top
  have hYnet : IsNet δ₁ C Y := (isNet_iff_isCover hδ₁.le).2 ⟨hYC, hYcov⟩
  let s : Finset E := hYfin.toFinset
  have hs_open : IsOpenCoverNet δ₂ C (s : Set E) := by
    refine ⟨by simpa [s] using hYC, fun x hx ↦ ?_⟩
    obtain ⟨ξ, hξ, hd⟩ := hYnet.exists_dist_le hx
    exact Set.mem_iUnion₂.2 ⟨ξ, by simpa [s] using hξ, Metric.mem_ball.2 (hd.trans_lt hδ)⟩
  calc
    (openCoveringNumber δ₂ C : ℕ∞) ≤ (s.card : ℕ∞) :=
      Nat.cast_le.2 (openCoveringNumber_le_of_finset hs_open)
    _ = Y.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      simp [s]
    _ = Metric.coveringNumber δ₁.toNNReal C := henc

/-! ### Effective linear dimension -/

/-- The effective linear dimension $d_C(\alpha)$ of a subset `C ⊆ H` at scale `α`, defined as the
smallest dimension of a finite-dimensional linear subspace `V ⊆ H` such that every `ξ ∈ C` has
`Metric.infDist ξ V ≤ α`. -/
noncomputable def effectiveLinearDim {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (C : Set H) (α : ℝ) : ℕ :=
  sInf { k : ℕ | ∃ V : Submodule ℝ H,
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = k ∧ ∀ ξ ∈ C, Metric.infDist ξ (V : Set H) ≤ α }

/-- Definitional unfolding of `effectiveLinearDim`. -/
theorem effectiveLinearDim_def {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (C : Set H) (α : ℝ) :
    effectiveLinearDim C α = sInf { k : ℕ | ∃ V : Submodule ℝ H,
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = k ∧
        ∀ ξ ∈ C, Metric.infDist ξ (V : Set H) ≤ α } := rfl

/-- Any finite-dimensional subspace `V ⊆ H` approximating `C` within distance `α` bounds
`effectiveLinearDim C α` from above by `Module.finrank ℝ V`. -/
theorem effectiveLinearDim_le_of_subspace {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {α : ℝ} (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (hV : ∀ ξ ∈ C, Metric.infDist ξ (V : Set H) ≤ α) :
    effectiveLinearDim C α ≤ Module.finrank ℝ V :=
  Nat.sInf_le ⟨V, inferInstance, rfl, hV⟩

/-- Helper constructing the span of a finite open-ball `α`-net and bounding its dimension and
distance to `C`. -/
private theorem span_finset_approx_of_isOpenCoverNet {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {C : Set H} {α : ℝ} {s : Finset H}
    (hs : IsOpenCoverNet α C (s : Set H)) :
    FiniteDimensional ℝ (Submodule.span ℝ (s : Set H)) ∧
      Module.finrank ℝ (Submodule.span ℝ (s : Set H)) ≤ s.card ∧
      ∀ ξ ∈ C, Metric.infDist ξ (Submodule.span ℝ (s : Set H) : Set H) ≤ α := by
  set V : Submodule ℝ H := Submodule.span ℝ (s : Set H)
  have hfin : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ s.finite_toSet
  refine ⟨hfin, finrank_span_finset_le_card s, fun ξ hξ ↦ ?_⟩
  obtain ⟨c, hc, hdist⟩ := hs.exists_dist_lt hξ
  exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hc)).trans hdist.le

/-- For any compact set `C ⊆ H` and `α > 0`, `effectiveLinearDim C α` is attained by a
finite-dimensional subspace `V ⊆ H`. -/
theorem exists_subspace_effectiveLinearDim {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {α : ℝ} (hα : 0 < α) (hC : IsCompact C) :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
      Module.finrank ℝ V = effectiveLinearDim C α ∧
      ∀ ξ ∈ C, Metric.infDist ξ (V : Set H) ≤ α := by
  obtain ⟨s, -, hs⟩ := exists_finset_card_eq_openCoveringNumber hα hC
  obtain ⟨hfin, -, hdist⟩ := span_finset_approx_of_isOpenCoverNet hs
  exact Nat.sInf_mem
    (s := { k : ℕ | ∃ V : Submodule ℝ H,
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = k ∧ ∀ ξ ∈ C, Metric.infDist ξ (V : Set H) ≤ α })
    ⟨Module.finrank ℝ (Submodule.span ℝ (s : Set H)),
      Submodule.span ℝ (s : Set H), hfin, rfl, hdist⟩

/-- Antitonicity of `effectiveLinearDim` in the approximation scale `α > 0` on compact sets. -/
theorem effectiveLinearDim_anti {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} (hC : IsCompact C) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    effectiveLinearDim C α₂ ≤ effectiveLinearDim C α₁ := by
  obtain ⟨V, hVfin, hVdim, hVdist⟩ := exists_subspace_effectiveLinearDim hα₁ hC
  exact hVdim ▸ effectiveLinearDim_le_of_subspace V fun ξ hξ ↦ (hVdist ξ hξ).trans hα

/-! ### Complexity and volumetric dual-ball covering estimates -/

/-- For any compact subset `C` of a real normed space `H` and any `α > 0`, the effective linear
dimension `effectiveLinearDim C α` is bounded above by `openCoveringNumber α C`. -/
theorem effectiveLinearDim_le_openCoveringNumber {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {C : Set H} {α : ℝ} (hα : 0 < α) (hC : IsCompact C) :
    effectiveLinearDim C α ≤ openCoveringNumber α C := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_card_eq_openCoveringNumber hα hC
  obtain ⟨hfin, hdim, hdist⟩ := span_finset_approx_of_isOpenCoverNet hs
  exact (effectiveLinearDim_le_of_subspace (Submodule.span ℝ (s : Set H)) hdist).trans
    (hcard ▸ hdim)

/-- Volumetric cardinality bound for `η`-separated finite subsets of the closed ball of radius `L`
in `EuclideanSpace ℝ (Fin d)`. -/
private theorem card_le_of_isSeparated_euclideanClosedBall {d : ℕ} {L η : ℝ}
    (hL : 0 < L) (hη : 0 < η) {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) L)
    (hF_sep : Metric.IsSeparated η.toNNReal (F : Set (EuclideanSpace ℝ (Fin d)))) :
    (F.card : ℝ) ≤ (1 + 2 * L / η) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : MeasureTheory.Measure E := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.addHaar
  have hfinrank : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hhalf : 0 < η / 2 := half_pos hη
  have hrad_big : 0 < L + η / 2 := add_pos hL hhalf
  have hdisj : (F : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x (η / 2)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hzx hzy ↦ ?_
    have hsep : (η.toNNReal : ℝ≥0∞) < edist x y := hF_sep hx hy hxy
    rw [edist_dist] at hsep
    have hlt : η < dist x y := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le).1 hsep
    have htri := dist_triangle_left x y z
    rw [Metric.mem_ball] at hzx hzy
    linarith
  have hsub_union : (⋃ x ∈ F, Metric.ball x (η / 2)) ⊆ Metric.ball (0 : E) (L + η / 2) := by
    intro z hz
    obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.1 hz
    have hxL : dist x (0 : E) ≤ L := Metric.mem_closedBall.1 (hF_sub hxF)
    rw [Metric.mem_ball] at hzx ⊢
    linarith [dist_triangle z x (0 : E)]
  have hvol_le : ∑ x ∈ F, μ (Metric.ball x (η / 2)) ≤ μ (Metric.ball (0 : E) (L + η / 2)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact MeasureTheory.measure_mono hsub_union
  have hball_small : ∀ x : E,
      μ (Metric.ball x (η / 2)) = ENNReal.ofReal ((η / 2) ^ d) * μ (Metric.ball (0 : E) 1) := by
    intro x
    rw [MeasureTheory.Measure.addHaar_ball_of_pos μ x hhalf, hfinrank]
  have hball_big : μ (Metric.ball (0 : E) (L + η / 2)) =
      ENNReal.ofReal ((1 + 2 * L / η) ^ d) *
        (ENNReal.ofReal ((η / 2) ^ d) * μ (Metric.ball (0 : E) 1)) := by
    rw [MeasureTheory.Measure.addHaar_ball_of_pos μ (0 : E) hrad_big, hfinrank]
    have hscale : L + η / 2 = (1 + 2 * L / η) * (η / 2) := by
      field_simp [hη.ne']
      ring
    rw [hscale, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [hball_small] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, hball_big] at hvol_le
  set u : ℝ≥0∞ := ENNReal.ofReal ((η / 2) ^ d) * μ (Metric.ball (0 : E) 1)
  have hu_pos : u ≠ 0 := by
    refine mul_ne_zero ?_ (Metric.measure_ball_pos μ (0 : E) zero_lt_one).ne'
    exact (ENNReal.ofReal_pos.2 (pow_pos hhalf d)).ne'
  have hu_top : u ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top MeasureTheory.measure_ball_lt_top.ne
  have hcard_enn : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * L / η) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hu_pos hu_top).1 hvol_le
  rw [← ENNReal.ofReal_natCast] at hcard_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcard_enn

/-- Volumetric Euclidean ball-covering bound: for any `d`-dimensional subspace `V` of a real
inner product space `H`, any radius `L > 0`, and any resolution `η > 0`, the intersection
`V ∩ closedBall 0 L` admits an injective `Fin M`-indexed `η`-net with
`(M : ℝ) ≤ (1 + 2 * L / η) ^ d`. -/
theorem exists_isNet_subspace_closedBall_card_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Submodule ℝ H) [FiniteDimensional ℝ V] {d : ℕ}
    (hd : Module.finrank ℝ V = d) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
      have : NeZero M := ⟨hM.ne'⟩
      Function.Injective p ∧
      IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
      (M : ℝ) ≤ (1 + 2 * L / η) ^ d := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := Metric.closedBall (0 : E) L
  set S : Set ℕ := { k : ℕ | ∃ F : Finset E,
    F.card = k ∧ (F : Set E) ⊆ K ∧ Metric.IsSeparated η.toNNReal (F : Set E) }
  have h1_mem : 1 ∈ S := ⟨{0}, Finset.card_singleton 0,
    by simp [K, Metric.mem_closedBall_self hL.le], by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨⌊(1 + 2 * L / η) ^ d⌋₊, ?_⟩
    rintro k ⟨F, rfl, hF_sub, hF_sep⟩
    exact Nat.le_floor (card_le_of_isSeparated_euclideanClosedBall hL hη hF_sub hF_sep)
  have hSup_mem : sSup S ∈ S := Nat.sSup_mem ⟨1, h1_mem⟩ hS_bdd
  obtain ⟨F, hF_card, hF_sub, hF_sep⟩ := hSup_mem
  set M : ℕ := sSup S
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le zero_lt_one (le_csSup hS_bdd h1_mem)
  have hM_le : (M : ℝ) ≤ (1 + 2 * L / η) ^ d := by
    rw [← hF_card]
    exact card_le_of_isSeparated_euclideanClosedBall hL hη hF_sub hF_sep
  have hF_net : IsNet η K (F : Set E) := by
    refine isNet_iff.2 ⟨hF_sub, fun x hx ↦ ?_⟩
    by_contra! hfar
    have hx_not : x ∉ F := fun hxF ↦ by
      have hxx := hfar x hxF
      rw [dist_self] at hxx
      linarith
    have hins_sub : ((insert x F : Finset E) : Set E) ⊆ K := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hx hF_sub
    have hins_sep : Metric.IsSeparated η.toNNReal ((insert x F : Finset E) : Set E) := by
      rw [Finset.coe_insert, Metric.isSeparated_insert_of_notMem hx_not]
      refine ⟨hF_sep, fun y hy ↦ ?_⟩
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le).2 (hfar y hy)
    have hmem_succ : M + 1 ∈ S := ⟨insert x F, by rw [Finset.card_insert_of_notMem hx_not, hF_card],
      hins_sub, hins_sep⟩
    exact absurd (le_csSup hS_bdd hmem_succ) (Nat.not_succ_le_self M)
  let b : OrthonormalBasis (Fin d) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (Fintype.equivFinOfCardEq (by simp [hd]))
  let iso : E ≃ₗᵢ[ℝ] V := b.repr.symm
  let eF : Fin M ≃ F := (Fintype.equivFinOfCardEq (by simp [hF_card])).symm
  let p : Fin M → H := fun m ↦ (iso (eF m : E) : H)
  have hp_inj : Function.Injective p :=
    Subtype.val_injective.comp (iso.injective.comp (Subtype.val_injective.comp eF.injective))
  refine ⟨M, hM_pos, p, hp_inj, isNet_iff.2 ⟨?_, ?_⟩, hM_le⟩
  · rintro _ ⟨m, rfl⟩
    have hmK : (eF m : E) ∈ K := hF_sub (eF m).2
    rw [Metric.mem_closedBall, dist_zero_right] at hmK
    exact ⟨(iso (eF m : E)).2, by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖((iso (eF m : E) : V) : H)‖ ≤ L
      rwa [Submodule.norm_coe, LinearIsometryEquiv.norm_map]⟩
  · rintro x ⟨hxV, hxL⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxL
    have hpre : iso.symm ⟨x, hxV⟩ ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
      exact hxL
    obtain ⟨y, hyF, hxy⟩ := hF_net.exists_dist_le hpre
    let m : Fin M := eF.symm ⟨y, hyF⟩
    refine ⟨p m, ⟨m, rfl⟩, ?_⟩
    have hm_eq : (eF m : E) = y := by simp [m]
    have hdist_eq : dist x (p m) = dist (iso.symm ⟨x, hxV⟩) y := by
      calc
        dist x (p m) = dist ((⟨x, hxV⟩ : V) : H) ((iso y : V) : H) := by simp [p, hm_eq]
        _ = dist (⟨x, hxV⟩ : V) (iso y) := Subtype.dist_eq _ _
        _ = dist (iso (iso.symm ⟨x, hxV⟩)) (iso y) := by simp
        _ = dist (iso.symm ⟨x, hxV⟩) y := iso.isometry.dist_eq _ _
    exact hdist_eq ▸ hxy

/-- Combined finiteness and volumetric complexity estimates for a nonempty compact subset `C` of a
real inner product space `H`: `openCoveringNumber α C > 0`,
`effectiveLinearDim C α ≤ openCoveringNumber α C`, `effectiveLinearDim C α` is attained by a
subspace `V`, and `V ∩ closedBall 0 L` admits an `η`-net of size at most
`(1 + 2 * L / η) ^ effectiveLinearDim C α`. -/
theorem finite_d_M_estimates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hCne : C.Nonempty) (hC : IsCompact C) {α L η : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hη : 0 < η) :
    0 < openCoveringNumber α C ∧
      effectiveLinearDim C α ≤ openCoveringNumber α C ∧
      ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
        Module.finrank ℝ V = effectiveLinearDim C α ∧
        (∀ ξ ∈ C, Metric.infDist ξ (V : Set H) ≤ α) ∧
        ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
          have : NeZero M := ⟨hM.ne'⟩
          Function.Injective p ∧
          IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
          (M : ℝ) ≤ (1 + 2 * L / η) ^ effectiveLinearDim C α := by
  obtain ⟨V, hVfin, hVdim, hVdist⟩ := exists_subspace_effectiveLinearDim hα hC
  exact ⟨openCoveringNumber_pos hα hCne hC,
    effectiveLinearDim_le_openCoveringNumber hα hC,
    V, hVfin, hVdim, hVdist,
    exists_isNet_subspace_closedBall_card_le V hVdim hL hη⟩

/-! ### Quantitative and headline structure-preserving reconstruction theorems -/

/-- Any subset `C` of a pseudometric space with strictly positive diameter `0 < Metric.diam C` is
nonempty. -/
theorem nonempty_of_diam_pos {E : Type*} [PseudoMetricSpace E] {C : Set E}
    (hD : 0 < Metric.diam C) : C.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.1 h, Metric.diam_empty] at hD
  exact lt_irrefl 0 hD

/-- Any pseudometric space containing a subset `C` with `0 < Metric.diam C` is nontrivial. -/
theorem nontrivial_of_diam_pos {E : Type*} [PseudoMetricSpace E] {C : Set E}
    (hD : 0 < Metric.diam C) : Nontrivial E := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Metric.diam_subsingleton (Set.subsingleton_of_subsingleton (s := C))] at hD
  exact lt_irrefl 0 hD

/-- Uniform approximation of a convex `L`-Lipschitz functional `ρ` on a convex set `C` by its
convexified Whitney-McShane extension `whitneyMcShaneExt L ρ ξ` over any `δ`-net `ξ` of `C`:
every `x ∈ C` satisfies `|ρ x - whitneyMcShaneExt L ρ ξ x| ≤ 2 * L * δ`. -/
theorem whitneyMcShaneExt_approx_on_isNet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC : Convex ℝ C) {L δ : ℝ}
    (hL : 0 ≤ L) {ρ : H → ℝ} (hρ_conv : ConvexOn ℝ C ρ)
    (hρ_lip : LipschitzOnWith L.toNNReal ρ C) {N : ℕ} [NeZero N] {ξ : Fin N → H}
    (hξ_net : IsNet δ C (Set.range ξ)) {x : H} (hx : x ∈ C) :
    |ρ x - whitneyMcShaneExt L ρ ξ x| ≤ 2 * L * δ := by
  have hξ_mem : ∀ n, ξ n ∈ C := fun n ↦ hξ_net.subset ⟨n, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hξ_net.exists_norm_sub_le hx
  have hinterp := whitneyMcShaneExt_eval_sample hC hL hρ_conv hρ_lip hξ_mem n
  have hlip₁ := hρ_lip.dist_le_mul x hx (ξ n) (hξ_mem n)
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm] at hlip₁
  have hlip₂ := (lipschitzWith_whitneyMcShaneExt hL ρ ξ).dist_le_mul (ξ n) x
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, norm_sub_rev] at hlip₂
  have htri : |ρ x - whitneyMcShaneExt L ρ ξ x| ≤
      |ρ x - ρ (ξ n)| + |whitneyMcShaneExt L ρ ξ (ξ n) - whitneyMcShaneExt L ρ ξ x| := by
    rw [hinterp]
    exact abs_sub_le (ρ x) (ρ (ξ n)) (whitneyMcShaneExt L ρ ξ x)
  have hmul : L * ‖x - ξ n‖ ≤ L * δ := mul_le_mul_of_nonneg_left hxn hL
  linarith

/-- Quantitative structure-preserving reconstruction from an arbitrary closed-ball
`(ε / (4 * L))`-net `ξ : Fin N → H` of `C`: constructs `d = effectiveLinearDim C (ε / (16 * L))`,
a `d`-dimensional subspace `V ⊆ H`, and an `(ε / (8 * Metric.diam C))`-net `p : Fin M → H` of
`V ∩ closedBall 0 L` with `(M : ℝ) ≤ (1 + 16 * L * Metric.diam C / ε) ^ d` such that
`discretizedDual (fun n ↦ ρ (ξ n)) ξ p` is globally convex, globally `L`-Lipschitz, and uniformly
within `ε` of `ρ` on `C`. -/
theorem reconstruction_of_isNet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ} (hL : 0 < L)
    {C : Set H} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hD : 0 < Metric.diam C)
    {ρ : H → ℝ} (hρ_conv : ConvexOn ℝ C ρ) (hρ_lip : LipschitzOnWith L.toNNReal ρ C)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} [NeZero N] {ξ : Fin N → H}
    (hξ_net : IsNet (ε / (4 * L)) C (Set.range ξ)) :
    ∃ (d : ℕ) (V : Submodule ℝ H),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
      d = effectiveLinearDim C (ε / (16 * L)) ∧ d ≤ openCoveringNumber (ε / (16 * L)) C ∧
      (∀ x ∈ C, Metric.infDist x (V : Set H) ≤ ε / (16 * L)) ∧
      ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
        have : NeZero M := ⟨hM.ne'⟩; let f := discretizedDual (fun n ↦ ρ (ξ n)) ξ p
        Function.Injective p ∧ (M : ℝ) ≤ (1 + 16 * L * Metric.diam C / ε) ^ d ∧
        IsNet (ε / (8 * Metric.diam C))
          ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
        ConvexOn ℝ Set.univ f ∧ LipschitzWith L.toNNReal f ∧ (∀ x ∈ C, |ρ x - f x| < ε) ∧
        sSup ((fun x ↦ |ρ x - f x|) '' C) < ε := by
  set D : ℝ := Metric.diam C
  set α : ℝ := ε / (16 * L)
  set η : ℝ := ε / (8 * D)
  have hα_pos : 0 < α := div_pos hε (mul_pos (by norm_num) hL)
  have hη_pos : 0 < η := div_pos hε (mul_pos (by norm_num) hD)
  set d : ℕ := effectiveLinearDim C α
  obtain ⟨V, hVfin, hVdim, hVdist⟩ := exists_subspace_effectiveLinearDim hα_pos hC_comp
  have hd_le : d ≤ openCoveringNumber α C :=
    effectiveLinearDim_le_openCoveringNumber hα_pos hC_comp
  obtain ⟨M, hM, p, hp_inj, hp_net, hM_le⟩ :=
    exists_isNet_subspace_closedBall_card_le V hVdim hL hη_pos
  let instM : NeZero M := ⟨hM.ne'⟩
  have hratio : 1 + 2 * L / η = 1 + 16 * L * D / ε := by
    simp only [η]
    field_simp [hD.ne', hε.ne']
    ring
  rw [hratio] at hM_le
  have hξ_mem : ∀ n, ξ n ∈ C := fun n ↦ hξ_net.subset ⟨n, rfl⟩
  have hC_bdd : Bornology.IsBounded C := hC_comp.isBounded
  have herr_34 : ∀ x ∈ C,
      |ρ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x| ≤ 3 * ε / 4 := by
    intro x hx
    have hmc := whitneyMcShaneExt_approx_on_isNet hC_conv hL.le hρ_conv hρ_lip hξ_net hx
    have hmc_half : 2 * L * (ε / (4 * L)) = ε / 2 := by
      field_simp [hL.ne']
      ring
    rw [hmc_half] at hmc
    have hR : ∀ n, ‖x - ξ n‖ ≤ D := fun n ↦ by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hC_bdd hx (hξ_mem n)
    obtain ⟨h0, hdisc⟩ := sSup_dualObjective_sub_discretizedDual_le_of_infDist V
      (fun n ↦ ρ (ξ n)) ξ hp_net (hVdist x hx) (fun n ↦ hVdist (ξ n) (hξ_mem n)) hR
    rw [← whitneyMcShaneExt_eq_sSup_closedBall hL.le ρ ξ x] at h0 hdisc
    have hdisc_abs :
        |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x| ≤ ε / 4 := by
      rw [abs_of_nonneg h0]
      have hquarter : L * (α + α) + η * D = ε / 4 := by
        simp only [α, η]
        field_simp [hL.ne', hD.ne']
        ring
      exact hdisc.trans_eq hquarter
    have htri := abs_sub_le (ρ x) (whitneyMcShaneExt L ρ ξ x)
      (discretizedDual (fun n ↦ ρ (ξ n)) ξ p x)
    linarith
  have hCne : C.Nonempty := nonempty_of_diam_pos hD
  have hsup_lt :
      sSup ((fun x ↦ |ρ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x|) '' C) < ε := by
    refine lt_of_le_of_lt (csSup_le (hCne.image _) ?_) (by linarith : 3 * ε / 4 < ε)
    rintro _ ⟨x, hx, rfl⟩
    exact herr_34 x hx
  refine ⟨d, V, hVfin, hVdim, rfl, hd_le, hVdist, M, hM, p, hp_inj, hM_le, hp_net,
    convexOn_discretizedDual (fun n ↦ ρ (ξ n)) ξ p,
    lipschitzWith_discretizedDual (fun n ↦ ρ (ξ n)) ξ (fun m ↦ (hp_net.subset ⟨m, rfl⟩).2),
    fun x hx ↦ (herr_34 x hx).trans_lt (by linarith), hsup_lt⟩

/-- Full quantitative structure-preserving reconstruction theorem from a minimal-cardinality
`(ε / (4 * L))`-net `ξ : Fin N → H` with `N = openCoveringNumber (ε / (4 * L)) C`. -/
theorem reconstruction_full {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ} (hL : 0 < L)
    {C : Set H} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hD : 0 < Metric.diam C)
    {ρ : H → ℝ} (hρ_conv : ConvexOn ℝ C ρ) (hρ_lip : LipschitzOnWith L.toNNReal ρ C)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} [NeZero N] {ξ : Fin N → H}
    (hξ_net : IsNet (ε / (4 * L)) C (Set.range ξ))
    (hN : N = openCoveringNumber (ε / (4 * L)) C) :
    N = openCoveringNumber (ε / (4 * L)) C ∧
      ∃ (d : ℕ) (V : Submodule ℝ H),
        FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
        d = effectiveLinearDim C (ε / (16 * L)) ∧ d ≤ openCoveringNumber (ε / (16 * L)) C ∧
        (∀ x ∈ C, Metric.infDist x (V : Set H) ≤ ε / (16 * L)) ∧
        ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
          have : NeZero M := ⟨hM.ne'⟩; let f := discretizedDual (fun n ↦ ρ (ξ n)) ξ p
          Function.Injective p ∧ (M : ℝ) ≤ (1 + 16 * L * Metric.diam C / ε) ^ d ∧
          IsNet (ε / (8 * Metric.diam C))
            ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
          ConvexOn ℝ Set.univ f ∧ LipschitzWith L.toNNReal f ∧ (∀ x ∈ C, |ρ x - f x| < ε) ∧
          sSup ((fun x ↦ |ρ x - f x|) '' C) < ε :=
  ⟨hN, reconstruction_of_isNet hL hC_comp hC_conv hD hρ_conv hρ_lip hε hξ_net⟩

/-- Self-contained existential form of the full quantitative reconstruction theorem: constructs
both the minimal open-ball `(ε / (4 * L))`-net `ξ` of cardinality
`N = openCoveringNumber (ε / (4 * L)) C` and the finite-dimensional dual reconstruction
`discretizedDual` directly from compactness and positive diameter of `C`. -/
theorem exists_reconstruction_full {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ} (hL : 0 < L)
    {C : Set H} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hD : 0 < Metric.diam C)
    {ρ : H → ℝ} (hρ_conv : ConvexOn ℝ C ρ) (hρ_lip : LipschitzOnWith L.toNNReal ρ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN_pos : 0 < N) (ξ : Fin N → H),
      have : NeZero N := ⟨hN_pos.ne'⟩
      N = openCoveringNumber (ε / (4 * L)) C ∧ Function.Injective ξ ∧
      IsOpenCoverNet (ε / (4 * L)) C (Set.range ξ) ∧
      ∃ (d : ℕ) (V : Submodule ℝ H),
        FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
        d = effectiveLinearDim C (ε / (16 * L)) ∧ d ≤ openCoveringNumber (ε / (16 * L)) C ∧
        (∀ x ∈ C, Metric.infDist x (V : Set H) ≤ ε / (16 * L)) ∧
        ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
          have : NeZero M := ⟨hM.ne'⟩; let f := discretizedDual (fun n ↦ ρ (ξ n)) ξ p
          Function.Injective p ∧ (M : ℝ) ≤ (1 + 16 * L * Metric.diam C / ε) ^ d ∧
          IsNet (ε / (8 * Metric.diam C))
            ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
          ConvexOn ℝ Set.univ f ∧ LipschitzWith L.toNNReal f ∧ (∀ x ∈ C, |ρ x - f x| < ε) ∧
          sSup ((fun x ↦ |ρ x - f x|) '' C) < ε := by
  have hδ_pos : 0 < ε / (4 * L) := div_pos hε (mul_pos (by norm_num) hL)
  obtain ⟨hN_pos, ξ, hξ_inj, hξ_open⟩ :=
    exists_fin_openCoveringNumber hδ_pos (nonempty_of_diam_pos hD) hC_comp
  let instN : NeZero (openCoveringNumber (ε / (4 * L)) C) := ⟨hN_pos.ne'⟩
  exact ⟨openCoveringNumber (ε / (4 * L)) C, hN_pos, ξ, rfl, hξ_inj, hξ_open,
    reconstruction_of_isNet hL hC_comp hC_conv hD hρ_conv hρ_lip hε hξ_open.isNet⟩

/-- Headline convexity- and regularity-preserving reconstruction formula from finite sample data:
for any `(ε / (4 * L))`-net `ξ : Fin N → H` of `C` with
`N ≤ openCoveringNumber (ε / (4 * L)) C`, there exist `d ≤ openCoveringNumber (ε / (16 * L)) C`,
a `d`-dimensional subspace `V ⊆ H`, and an `(ε / (8 * Metric.diam C))`-net `p : Fin M → H` of
`V ∩ closedBall 0 L` with `(M : ℝ) ≤ (1 + 16 * L * Metric.diam C / ε) ^ d` whose induced
`discretizedDual` functional is convex, `L`-Lipschitz, and uniformly within `ε` of `ρ` on `C`. -/
theorem reconstruction_from_finite_data {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : ℝ} (hL : 0 < L) {C : Set H} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hD : 0 < Metric.diam C) {ρ : H → ℝ} (hρ_conv : ConvexOn ℝ C ρ)
    (hρ_lip : LipschitzOnWith L.toNNReal ρ C) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} [NeZero N] {ξ : Fin N → H}
    (hξ_net : IsNet (ε / (4 * L)) C (Set.range ξ))
    (hN : N ≤ openCoveringNumber (ε / (4 * L)) C) :
    N ≤ openCoveringNumber (ε / (4 * L)) C ∧
      ∃ (d : ℕ) (V : Submodule ℝ H),
        FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
        d ≤ openCoveringNumber (ε / (16 * L)) C ∧
        ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
          have : NeZero M := ⟨hM.ne'⟩; let f := discretizedDual (fun n ↦ ρ (ξ n)) ξ p
          (M : ℝ) ≤ (1 + 16 * L * Metric.diam C / ε) ^ d ∧
          IsNet (ε / (8 * Metric.diam C))
            ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
          ConvexOn ℝ Set.univ f ∧ LipschitzWith L.toNNReal f ∧ (∀ x ∈ C, |ρ x - f x| < ε) ∧
          sSup ((fun x ↦ |ρ x - f x|) '' C) < ε := by
  obtain ⟨d, V, hVfin, hVdim, -, hd_le, -, M, hM, p, -, hM_le, hp_net, hconv, hlip, hpt, hsup⟩ :=
    reconstruction_of_isNet hL hC_comp hC_conv hD hρ_conv hρ_lip hε hξ_net
  exact ⟨hN, d, V, hVfin, hVdim, hd_le, M, hM, p, hM_le, hp_net, hconv, hlip, hpt, hsup⟩

/-! ### Infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N}; \mathbb{R})$ -/

/-- Separability of the infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem separableSpace_lp_nat_two :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hsep : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℝ (Set.range b) : Set (lp (fun _ : ℕ ↦ ℝ) 2))) :=
    ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
  have hdense : closure (Submodule.span ℝ (Set.range b) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = Set.univ :=
    congrArg (fun S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦ (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)))
      b.dense_span
  rw [hdense] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.1 hsep

/-- Linear independence of the standard coordinate vectors `k ↦ lp.single 2 k 1` in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
private theorem linearIndependent_lp_single_two :
    LinearIndependent ℝ (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hg k hk
  have heval := congrArg (lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ ↦ ℝ) 2 k) hg
  simpa [map_sum, map_smul, lp.single_apply, Pi.single_apply, hk] using heval

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is genuinely infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  have : Finite ℕ := linearIndependent_lp_single_two.finite
  exact not_finite ℕ

/-- The infinite-dimensional Hilbert cube in `lp (fun _ : ℕ ↦ ℝ) 2`, consisting of all
square-summable sequences `x` satisfying `0 ≤ x k ≤ 1 / (k + 1)` for every `k : ℕ`. -/
def hilbertCubeL2 : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  { x | ∀ k : ℕ, x k ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) }

/-- Definitional unfolding of `hilbertCubeL2`. -/
theorem hilbertCubeL2_def :
    hilbertCubeL2 =
      { x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ k : ℕ, x k ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) } := rfl

/-- Membership characterization for `hilbertCubeL2`. -/
@[simp, grind =]
theorem mem_hilbertCubeL2_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ hilbertCubeL2 ↔ ∀ k : ℕ, 0 ≤ x k ∧ x k ≤ 1 / ((k : ℝ) + 1) := Iff.rfl

/-- The origin `0` belongs to `hilbertCubeL2`. -/
theorem zero_mem_hilbertCubeL2 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ hilbertCubeL2 := fun k ↦ by
  simp only [lp.coeFn_zero, Pi.zero_apply]
  exact ⟨le_rfl, by positivity⟩

/-- Every scaled coordinate vector `(1 / (k + 1)) • lp.single 2 k 1` belongs to
`hilbertCubeL2`. -/
theorem scaledSingle_mem_hilbertCubeL2 (k : ℕ) :
    (1 / ((k : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 ∈ hilbertCubeL2 := by
  intro j
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [Pi.single_eq_same, mul_one]
    exact ⟨by positivity, le_rfl⟩
  · simp only [Pi.single_eq_of_ne hjk, mul_zero]
    exact ⟨le_rfl, by positivity⟩

/-- No finite-dimensional linear subspace of `lp (fun _ : ℕ ↦ ℝ) 2` contains `hilbertCubeL2`. -/
theorem not_finiteDimensional_of_hilbertCubeL2_subset
    (V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (hV : hilbertCubeL2 ⊆ (V : Set _)) :
    ¬ FiniteDimensional ℝ V := by
  intro _
  have hsingle_mem : ∀ k : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) ∈ V := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmem : (1 / ((k : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) ∈ V :=
      hV (scaledSingle_mem_hilbertCubeL2 k)
    have hsmul := V.smul_mem ((k : ℝ) + 1) hmem
    rwa [smul_smul, mul_one_div_cancel hk_pos.ne', one_smul] at hsmul
  let v : ℕ → V := fun k ↦ ⟨lp.single 2 k 1, hsingle_mem k⟩
  have hv_li : LinearIndependent ℝ v := linearIndependent_lp_single_two.of_comp V.subtype
  have : Finite ℕ := hv_li.finite
  exact not_finite ℕ

/-- Summability of the squared Hilbert-cube side lengths `k ↦ (1 / (k + 1)) ^ 2`. -/
private theorem summable_inv_add_one_sq :
    Summable fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 := by
  have hp : Summable fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hshift : Summable fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    (_root_.summable_nat_add_iff 1).2 hp
  refine hshift.congr fun k ↦ ?_
  rw [one_div_pow]
  push_cast
  rfl

/-- Square-summability of every coordinate sequence inside the product box
`∏ k, [0, 1 / (k + 1)]`. -/
private theorem memℓp_of_mem_pi_Icc {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, f k ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) :
    Memℓp f 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  refine summable_inv_add_one_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hfk := hf k
  rw [Real.rpow_two, Real.norm_of_nonneg hfk.1]
  exact pow_le_pow_left₀ hfk.1 hfk.2 2

/-- Compactness of `hilbertCubeL2` in the norm topology of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompact_hilbertCubeL2 : IsCompact hilbertCubeL2 := by
  let Q : Set (ℕ → ℝ) := Set.pi Set.univ fun k : ℕ ↦ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 1))
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let Φ : Q → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun f ↦ ⟨f.1, memℓp_of_mem_pi_Icc fun k ↦ f.2 k (Set.mem_univ k)⟩
  have hΦ_range : Set.range Φ = hilbertCubeL2 := by
    ext x
    simp only [Set.mem_range, Subtype.exists, mem_hilbertCubeL2_iff]
    refine ⟨fun ⟨f, hfQ, hfx⟩ k ↦ hfx ▸ hfQ k (Set.mem_univ k), fun hx ↦ ?_⟩
    exact ⟨(x : ℕ → ℝ), fun k _ ↦ hx k, Subtype.ext rfl⟩
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    have htail_lim := _root_.tendsto_sum_nat_add (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htail_lim (ε ^ 2 / 2) hε2)
    specialize hK K le_rfl
    rw [Real.dist_0_eq_abs,
      abs_of_nonneg (tsum_nonneg fun k ↦ sq_nonneg (1 / (((k + K : ℕ) : ℝ) + 1)))] at hK
    let F : Q → ℝ := fun g ↦ ∑ k ∈ Finset.range K, (g.1 k - f.1 k) ^ 2
    have hF_cont : Continuous F := by
      refine continuous_finsetSum (Finset.range K) fun k _ ↦ ?_
      exact (((continuous_apply k).comp continuous_subtype_val).sub continuous_const).pow 2
    have hF_nhds : ∀ᶠ g in nhds f, F g < ε ^ 2 / 2 := by
      have hFf : F f < ε ^ 2 / 2 := by simpa [F] using hε2
      exact (hF_cont.tendsto f).eventually (gt_mem_nhds hFf)
    refine hF_nhds.mono fun g hFg ↦ ?_
    have hsum_gf : Summable fun k : ℕ ↦ (g.1 k - f.1 k) ^ 2 := by
      refine summable_inv_add_one_sq.of_nonneg_of_le (fun k ↦ sq_nonneg _) fun k ↦ ?_
      have hg := g.2 k (Set.mem_univ k)
      have hf' := f.2 k (Set.mem_univ k)
      have habs : |g.1 k - f.1 k| ≤ 1 / ((k : ℝ) + 1) :=
        abs_le.2 ⟨by linarith [hg.1, hf'.2], by linarith [hg.2, hf'.1]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have htsum_tail : ∑' k : ℕ, (g.1 (k + K) - f.1 (k + K)) ^ 2 ≤
        ∑' k : ℕ, (1 / (((k + K : ℕ) : ℝ) + 1)) ^ 2 := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((_root_.summable_nat_add_iff K).2 hsum_gf)
        ((_root_.summable_nat_add_iff K).2 summable_inv_add_one_sq)
      have hg := g.2 (k + K) (Set.mem_univ _)
      have hf' := f.2 (k + K) (Set.mem_univ _)
      have habs : |g.1 (k + K) - f.1 (k + K)| ≤ 1 / (((k + K : ℕ) : ℝ) + 1) :=
        abs_le.2 ⟨by linarith [hg.1, hf'.2], by linarith [hg.2, hf'.1]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnorm_sq : ‖Φ g - Φ f‖ ^ 2 = ∑' k : ℕ, (g.1 k - f.1 k) ^ 2 := by
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hr := lp.norm_rpow_eq_tsum hp2 (Φ g - Φ f)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2, Real.rpow_two] at hr
      rw [hr]
      refine tsum_congr fun k ↦ ?_
      rw [Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsplit := (hsum_gf.sum_add_tsum_nat_add K).symm
    have hlt_sq : ‖Φ g - Φ f‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_sq, hsplit]
      change F g + ∑' k : ℕ, (g.1 (k + K) - f.1 (k + K)) ^ 2 < ε ^ 2
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (Φ g - Φ f)]
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ_comp
  rw [← hΦ_range]
  exact isCompact_range hΦ_cont

/-- Convexity of `hilbertCubeL2` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_hilbertCubeL2 : Convex ℝ hilbertCubeL2 := by
  intro x hx y hy a b ha hb hab k
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (convex_Icc (0 : ℝ) (1 / ((k : ℝ) + 1))) (hx k) (hy k) ha hb hab

/-- Strict positivity of the metric diameter of `hilbertCubeL2` (in fact `1 ≤ diam hilbertCubeL2`).
-/
theorem diam_hilbertCubeL2_pos : 0 < Metric.diam hilbertCubeL2 := by
  have he0_mem : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∈ hilbertCubeL2 := by
    simpa using scaledSingle_mem_hilbertCubeL2 0
  have hnorm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ), norm_one]
  have hdist : (1 : ℝ) ≤ dist (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 := by
    rw [dist_zero_right, hnorm]
  exact lt_of_lt_of_le zero_lt_one
    (hdist.trans (Metric.dist_le_diam_of_mem isCompact_hilbertCubeL2.isBounded he0_mem
      zero_mem_hilbertCubeL2))

/-- Convexity of the Hilbert-space norm `x ↦ ‖x‖` on `hilbertCubeL2`. -/
theorem convexOn_norm_hilbertCubeL2 :
    ConvexOn ℝ hilbertCubeL2 (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖) :=
  convexOn_univ_norm.subset (Set.subset_univ _) convex_hilbertCubeL2

/-- `1`-Lipschitz regularity of the Hilbert-space norm `x ↦ ‖x‖` on `hilbertCubeL2`. -/
theorem lipschitzOnWith_norm_hilbertCubeL2 :
    LipschitzOnWith (1 : ℝ).toNNReal (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖x‖) hilbertCubeL2 := by
  rw [Real.toNNReal_one]
  exact lipschitzWith_one_norm.lipschitzOnWith

/-- Non-degenerate infinite-dimensional reconstruction witness on `lp (fun _ : ℕ ↦ ℝ) 2`:
`lp (fun _ : ℕ ↦ ℝ) 2` is an infinite-dimensional separable Hilbert space, `hilbertCubeL2` is a
compact convex subset of positive diameter not contained in any finite-dimensional subspace, and
for every `ε > 0` the norm functional `x ↦ ‖x‖` admits a full quantitative finite-sample convex
`1`-Lipschitz reconstruction within uniform error `ε` on `hilbertCubeL2`. -/
theorem hilbertCubeL2_reconstruction_witness {ε : ℝ} (hε : 0 < ε) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        hilbertCubeL2 ⊆ (V : Set _) → ¬ FiniteDimensional ℝ V) ∧
      ∃ (N : ℕ) (hN_pos : 0 < N) (ξ : Fin N → lp (fun _ : ℕ ↦ ℝ) 2),
        have : NeZero N := ⟨hN_pos.ne'⟩
        N = openCoveringNumber (ε / (4 * 1)) hilbertCubeL2 ∧ Function.Injective ξ ∧
        IsOpenCoverNet (ε / (4 * 1)) hilbertCubeL2 (Set.range ξ) ∧
        ∃ (d : ℕ) (V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
          FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
          d = effectiveLinearDim hilbertCubeL2 (ε / (16 * 1)) ∧
          d ≤ openCoveringNumber (ε / (16 * 1)) hilbertCubeL2 ∧
          (∀ x ∈ hilbertCubeL2, Metric.infDist x (V : Set _) ≤ ε / (16 * 1)) ∧
          ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → lp (fun _ : ℕ ↦ ℝ) 2),
            have : NeZero M := ⟨hM.ne'⟩; let f := discretizedDual (fun n ↦ ‖ξ n‖) ξ p
            Function.Injective p ∧
            (M : ℝ) ≤ (1 + 16 * 1 * Metric.diam hilbertCubeL2 / ε) ^ d ∧
            IsNet (ε / (8 * Metric.diam hilbertCubeL2))
              ((V : Set _) ∩ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (Set.range p) ∧
            ConvexOn ℝ Set.univ f ∧ LipschitzWith (1 : ℝ).toNNReal f ∧
            (∀ x ∈ hilbertCubeL2, |‖x‖ - f x| < ε) ∧
            sSup ((fun x ↦ |‖x‖ - f x|) '' hilbertCubeL2) < ε :=
  ⟨separableSpace_lp_nat_two,
    not_finiteDimensional_lp_nat_two,
    not_finiteDimensional_of_hilbertCubeL2_subset,
    exists_reconstruction_full zero_lt_one isCompact_hilbertCubeL2 convex_hilbertCubeL2
      diam_hilbertCubeL2_pos convexOn_norm_hilbertCubeL2 lipschitzOnWith_norm_hilbertCubeL2 hε⟩

end Papers.arxiv_2605_08559
