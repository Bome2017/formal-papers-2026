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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Primal-Dual Convexified Whitney-McShane Extension and Discretization

This module formalizes the primal, dual, and finite-dimensional discretized dual constructions for
structure-preserving reconstruction of convex Lipschitz functionals on Hilbert spaces from finite
samples (`arXiv:2605.08559`) under standard Lean axioms.

Given a real Hilbert space $H$, a convex subset $C \subseteq H$, a convex $L$-Lipschitz functional
$\rho : C \to \mathbb{R}$, and finitely many sample points $\xi_1, \dots, \xi_N \in C$, we develop:
1. Closed-ball $\delta$-nets (`IsNet`) and finite net extraction on compact sets.
2. The upper McShane extension $g_N(x) = \min_{1 \le n \le N} (\rho(\xi_n) + L \|x - \xi_n\|)$
   (`upperMcShane`), its Fenchel biconjugate $f_N = g_N^{\star\star}$ (`whitneyMcShaneExt`), and
   its attainment as a minimum over the standard probability simplex (`simplexPrimalObjective`,
   `whitneyMcShaneExt_eq_sInf_stdSimplex`, `convexification_finite_whitney_mcshane`).
3. The dual representation of $f_N(x)$ as a supremum over $\overline{B}_H(0, L)$
   (`dualObjective`, `whitneyMcShaneExt_eq_sSup_closedBall`).
4. The finite-dimensional discretized dual functional $f_N^{p^\eta : V_d}$ (`discretizedDual`),
   its global convexity and $L$-Lipschitz regularity, the quantitative projection and
   $\eta$-net error bound (`sSup_dualObjective_sub_discretizedDual_le`,
   `sSup_dualObjective_sub_discretizedDual_le_of_infDist`), and uniform compact approximation
   (`exists_discretizedDual_approx`, `exists_discretizedDual_approx_of_isCompact`).

## Main declarations

* `Papers.arxiv_2605_08559.IsNet`: closed-ball $\delta$-net predicate $X \subseteq S$ bridged to
  `Metric.IsCover` (`isNet_iff_isCover`) with compact finite net extraction
  (`exists_finite_isNet_of_isCompact`, `exists_finset_isNet_of_isCompact`,
  `exists_fin_isNet_of_isCompact`).
* `Papers.arxiv_2605_08559.upperMcShane`, `Papers.arxiv_2605_08559.whitneyMcShaneExt`,
  `Papers.arxiv_2605_08559.simplexPrimalObjective`: upper McShane extension, Fenchel biconjugate
  extension, and simplex primal objective.
* `Papers.arxiv_2605_08559.convexification_finite_whitney_mcshane`: convexity, $L$-Lipschitz
  regularity, sample interpolation, and simplex minimum representation of $f_N$.
* `Papers.arxiv_2605_08559.dualObjective`,
  `Papers.arxiv_2605_08559.whitneyMcShaneExt_eq_sSup_closedBall`: dual representation of $f_N$.
* `Papers.arxiv_2605_08559.discretizedDual`,
  `Papers.arxiv_2605_08559.sSup_dualObjective_sub_discretizedDual_le`,
  `Papers.arxiv_2605_08559.exists_discretizedDual_approx`: finite max-min dual functional,
  quantitative subspace-net error bound, and uniform compact approximation.

## Source correspondence

From `Main.tex` (`arXiv:2605.08559`):

* Section 2.1: `IsNet`, `isNet_iff_isCover`,
  `exists_finite_isNet_of_isCompact`, `exists_fin_isNet_of_isCompact`.
* Lemma 4.2: `upperMcShane`, `whitneyMcShaneExt`, `simplexPrimalObjective`,
  `coe_whitneyMcShaneExt_eq_biconjugate`, `convexOn_whitneyMcShaneExt`,
  `lipschitzWith_whitneyMcShaneExt`, `whitneyMcShaneExt_eval_sample`,
  `whitneyMcShaneExt_eq_sInf_stdSimplex`, `exists_stdSimplex_eq_whitneyMcShaneExt`,
  `exists_mem_stdSimplex_eq_whitneyMcShaneExt`, `convexification_finite_whitney_mcshane`.
* Lemma 4.3: `dualObjective`,
  `whitneyMcShaneExt_eq_sSup_closedBall`.
* Lemma 4.4: `discretizedDual`, `convexOn_discretizedDual`,
  `lipschitzWith_discretizedDual`, `sSup_dualObjective_sub_discretizedDual_le`,
  `sSup_dualObjective_sub_discretizedDual_le_of_infDist`,
  `exists_discretizedDual_approx_of_isCompact`, `exists_discretizedDual_approx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08559

open scoped InnerProductSpace NNReal

/-! ### Closed-ball nets -/

/-- A subset `X` of a pseudometric space `E` is a closed-ball `δ`-net of `S` if `X ⊆ S` and every
point `x ∈ S` lies within distance at most `δ` of some point `ξ ∈ X`. -/
def IsNet {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (S X : Set E) : Prop :=
  X ⊆ S ∧ ∀ x ∈ S, ∃ ξ ∈ X, dist x ξ ≤ δ

/-- Definitional unfolding of `IsNet`. -/
theorem isNet_def {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (S X : Set E) :
    IsNet δ S X = (X ⊆ S ∧ ∀ x ∈ S, ∃ ξ ∈ X, dist x ξ ≤ δ) := rfl

/-- Logical characterization of `IsNet`. -/
@[simp, grind =]
theorem isNet_iff {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {S X : Set E} :
    IsNet δ S X ↔ X ⊆ S ∧ ∀ x ∈ S, ∃ ξ ∈ X, dist x ξ ≤ δ := Iff.rfl

/-- A `δ`-net of `S` is contained in `S`. -/
theorem IsNet.subset {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {S X : Set E}
    (h : IsNet δ S X) : X ⊆ S := h.1

/-- Every point of `S` is within distance at most `δ` of some point of a `δ`-net `X`. -/
theorem IsNet.exists_dist_le {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {S X : Set E}
    (h : IsNet δ S X) {x : E} (hx : x ∈ S) : ∃ ξ ∈ X, dist x ξ ≤ δ := h.2 x hx

/-- In a seminormed additive group, every point of `S` lies within norm distance at most `δ` of
some point of a `δ`-net `X`. -/
theorem IsNet.exists_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {δ : ℝ} {S X : Set E}
    (h : IsNet δ S X) {x : E} (hx : x ∈ S) : ∃ ξ ∈ X, ‖x - ξ‖ ≤ δ := by
  obtain ⟨ξ, hξ, hd⟩ := h.exists_dist_le hx
  exact ⟨ξ, hξ, by rwa [← dist_eq_norm]⟩

/-- Any `δ`-net of a nonempty set is nonempty. -/
theorem IsNet.nonempty {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {S X : Set E}
    (h : IsNet δ S X) (hS : S.Nonempty) : X.Nonempty := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨ξ, hξ, -⟩ := h.exists_dist_le hx
  exact ⟨ξ, hξ⟩

/-- Monotonicity of `IsNet` in the radius parameter. -/
theorem IsNet.mono_radius {E : Type*} [PseudoMetricSpace E] {δ₁ δ₂ : ℝ} {S X : Set E}
    (hδ : δ₁ ≤ δ₂) (h : IsNet δ₁ S X) : IsNet δ₂ S X :=
  ⟨h.1, fun x hx ↦ let ⟨ξ, hξ, hd⟩ := h.2 x hx; ⟨ξ, hξ, hd.trans hδ⟩⟩

/-- For nonnegative radius `δ`, `IsNet δ S X` is equivalent to `X ⊆ S` together with
`Metric.IsCover δ.toNNReal S X`. -/
theorem isNet_iff_isCover {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 ≤ δ) {S X : Set E} :
    IsNet δ S X ↔ X ⊆ S ∧ Metric.IsCover δ.toNNReal S X := by
  rw [isNet_iff, Metric.isCover_iff_subset_iUnion_closedBall]
  refine and_congr_right' ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨ξ, hξ, hd⟩ := h x hx
    exact Set.mem_iUnion₂.2 ⟨ξ, hξ, by rwa [Metric.mem_closedBall, Real.coe_toNNReal δ hδ]⟩
  · obtain ⟨ξ, hξ, hd⟩ := Set.mem_iUnion₂.1 (h hx)
    exact ⟨ξ, hξ, by rwa [Metric.mem_closedBall, Real.coe_toNNReal δ hδ] at hd⟩

/-- Every compact subset of a pseudometric space admits a finite `δ`-net for every `δ > 0`. -/
theorem exists_finite_isNet_of_isCompact {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 < δ)
    {S : Set E} (hS : IsCompact S) : ∃ X ⊆ S, X.Finite ∧ IsNet δ S X := by
  obtain ⟨X, hXS, hXfin, hcov⟩ :=
    Metric.exists_finite_isCover_of_isCompact (Real.toNNReal_pos.2 hδ).ne' hS
  exact ⟨X, hXS, hXfin, (isNet_iff_isCover hδ.le).2 ⟨hXS, hcov⟩⟩

/-- Every nonempty compact subset of a pseudometric space admits a nonempty `Finset` `δ`-net for
every `δ > 0`. -/
theorem exists_finset_isNet_of_isCompact {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 < δ)
    {S : Set E} (hSne : S.Nonempty) (hS : IsCompact S) :
    ∃ X : Finset E, X.Nonempty ∧ IsNet δ S (X : Set E) := by
  obtain ⟨X, -, hXfin, hXnet⟩ := exists_finite_isNet_of_isCompact hδ hS
  exact ⟨hXfin.toFinset, by simpa using hXnet.nonempty hSne, by simpa using hXnet⟩

/-- Every nonempty compact subset of a pseudometric space admits a finite `δ`-net indexed by
`Fin M` with `0 < M` and injective enumeration for every `δ > 0`. -/
theorem exists_fin_isNet_of_isCompact {E : Type*} [PseudoMetricSpace E] {δ : ℝ} (hδ : 0 < δ)
    {S : Set E} (hSne : S.Nonempty) (hS : IsCompact S) :
    ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → E),
      have : NeZero M := ⟨hM.ne'⟩
      Function.Injective p ∧ IsNet δ S (Set.range p) := by
  obtain ⟨X, hXne, hXnet⟩ := exists_finset_isNet_of_isCompact hδ hSne hS
  let e : Fin X.card ≃ X := X.equivFin.symm
  refine ⟨X.card, Finset.card_pos.2 hXne, fun m ↦ (e m : E),
    Subtype.val_injective.comp e.injective, ?_⟩
  have hrange : Set.range (fun m ↦ (e m : E)) = (X : Set E) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (e m).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rwa [hrange]

/-! ### Upper McShane extension and convexified Whitney-McShane extension -/

/-- The finite-sample upper McShane extension
$g_N(x) = \min_{1 \le n \le N} (\rho(\xi_n) + L \|x - \xi_n\|)$. -/
def upperMcShane {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun n ↦ ρ (ξ n) + L * ‖x - ξ n‖

/-- Definitional unfolding of `upperMcShane`. -/
theorem upperMcShane_def {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    upperMcShane L ρ ξ x =
      Finset.univ.inf' Finset.univ_nonempty fun n ↦ ρ (ξ n) + L * ‖x - ξ n‖ := rfl

/-- Each sample cone bounds `upperMcShane` from above. -/
theorem upperMcShane_le {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) (n : Fin N) :
    upperMcShane L ρ ξ x ≤ ρ (ξ n) + L * ‖x - ξ n‖ :=
  Finset.inf'_le (fun k ↦ ρ (ξ k) + L * ‖x - ξ k‖) (Finset.mem_univ n)

/-- Pointwise lower-bound characterization of `upperMcShane`. -/
@[simp, grind =]
theorem le_upperMcShane_iff {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    {L : ℝ} {ρ : H → ℝ} {ξ : Fin N → H} {x : H} {c : ℝ} :
    c ≤ upperMcShane L ρ ξ x ↔ ∀ n, c ≤ ρ (ξ n) + L * ‖x - ξ n‖ := by
  simp [upperMcShane]

/-- For every `x`, the minimum defining `upperMcShane` is attained at some sample index `n`. -/
theorem exists_eq_upperMcShane {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    ∃ n : Fin N, ρ (ξ n) + L * ‖x - ξ n‖ = upperMcShane L ρ ξ x := by
  obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin N ↦ ρ (ξ k) + L * ‖x - ξ k‖)
  exact ⟨n, hn.symm⟩

/-- For `0 ≤ L`, the upper McShane extension `upperMcShane L ρ ξ` is `L`-Lipschitz on `H`. -/
theorem lipschitzWith_upperMcShane {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) :
    LipschitzWith L.toNNReal (upperMcShane L ρ ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hbound : ∀ u v : H, upperMcShane L ρ ξ u - upperMcShane L ρ ξ v ≤ L * ‖u - v‖ := by
    intro u v
    obtain ⟨n, hn⟩ := exists_eq_upperMcShane L ρ ξ v
    have htri := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub u v (ξ n)) hL
    linarith [upperMcShane_le L ρ ξ u n]
  exact ⟨hbound x y, by simpa [norm_sub_rev] using hbound y x⟩

/-- If `ρ` is `L`-Lipschitz on `C` (`0 ≤ L`) and all sample points lie in `C`, then
`upperMcShane L ρ ξ` interpolates `ρ` at every sample point `ξ m`. -/
theorem upperMcShane_eval_sample {H : Type*} [SeminormedAddCommGroup H] {N : ℕ} [NeZero N]
    {C : Set H} {L : ℝ} (hL : 0 ≤ L) {ρ : H → ℝ} (hρLip : LipschitzOnWith L.toNNReal ρ C)
    {ξ : Fin N → H} (hξ : ∀ n, ξ n ∈ C) (m : Fin N) :
    upperMcShane L ρ ξ (ξ m) = ρ (ξ m) := by
  refine le_antisymm (by simpa using upperMcShane_le L ρ ξ (ξ m) m)
    (le_upperMcShane_iff.2 fun n ↦ ?_)
  have hdist := hρLip.dist_le_mul (ξ m) (hξ m) (ξ n) (hξ n)
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm] at hdist
  linarith [le_abs_self (ρ (ξ m) - ρ (ξ n))]

/-- The convexified Whitney-McShane extension $f_N = g_N^{\star\star}$, defined as the real part
of the Hilbert-space Fenchel biconjugate of `upperMcShane L ρ ξ`. -/
noncomputable def whitneyMcShaneExt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ H)
    (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) x).toReal

/-- Definitional unfolding of `whitneyMcShaneExt`. -/
theorem whitneyMcShaneExt_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    whitneyMcShaneExt L ρ ξ x =
      (TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H)
          (fun y ↦ (upperMcShane L ρ ξ y : EReal))) x).toReal := rfl

/-- The primal simplex objective
$F_N(x, w) = \sum_{n=1}^N w_n \rho(\xi_n) + L \|x - \sum_{n=1}^N w_n \xi_n\|$. -/
def simplexPrimalObjective {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H] {N : ℕ}
    (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) (w : Fin N → ℝ) : ℝ :=
  ∑ n, w n * ρ (ξ n) + L * ‖x - ∑ n, w n • ξ n‖

/-- Definitional unfolding of `simplexPrimalObjective`. -/
@[simp, grind =]
theorem simplexPrimalObjective_def {H : Type*} [SeminormedAddCommGroup H] [Module ℝ H] {N : ℕ}
    (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) (w : Fin N → ℝ) :
    simplexPrimalObjective L ρ ξ x w = ∑ n, w n * ρ (ξ n) + L * ‖x - ∑ n, w n • ξ n‖ := rfl

/-! ### Dual objective and direct Fenchel conjugate evaluation -/

/-- The dual objective
$\Phi_x(p) = \langle p, x \rangle + \min_{1 \le n \le N} (y_n - \langle p, \xi_n \rangle)$. -/
def dualObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} [NeZero N]
    (y : Fin N → ℝ) (ξ : Fin N → H) (x p : H) : ℝ :=
  ⟪p, x⟫_ℝ + Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n - ⟪p, ξ n⟫_ℝ

/-- Definitional unfolding of `dualObjective`. -/
theorem dualObjective_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (y : Fin N → ℝ) (ξ : Fin N → H) (x p : H) :
    dualObjective y ξ x p =
      ⟪p, x⟫_ℝ + Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n - ⟪p, ξ n⟫_ℝ := rfl

/-- Equivalent single-minimum expression
$\Phi_x(p) = \min_{1 \le n \le N} (y_n + \langle p, x - \xi_n \rangle)$ for `dualObjective`. -/
theorem dualObjective_eq_inf'_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (y : Fin N → ℝ) (ξ : Fin N → H) (x p : H) :
    dualObjective y ξ x p =
      Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n + ⟪p, x - ξ n⟫_ℝ := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro n _
    have hle := Finset.inf'_le (fun k ↦ y k - ⟪p, ξ k⟫_ℝ) (Finset.mem_univ n)
    rw [inner_sub_right]
    linarith [dualObjective_def y ξ x p]
  · obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin N ↦ y k - ⟪p, ξ k⟫_ℝ)
    have hle := Finset.inf'_le (fun k ↦ y k + ⟪p, x - ξ k⟫_ℝ) (Finset.mem_univ n)
    rw [inner_sub_right] at hle
    linarith [dualObjective_def y ξ x p]

/-- Pointwise sensitivity of `dualObjective` with respect to the dual slope `p`. -/
theorem abs_dualObjective_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (y : Fin N → ℝ) (ξ : Fin N → H) (x p q : H) :
    |dualObjective y ξ x p - dualObjective y ξ x q| ≤
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ |⟪p - q, x - ξ n⟫_ℝ| := by
  rw [abs_sub_le_iff]
  have hstep : ∀ u v : H, dualObjective y ξ x u - dualObjective y ξ x v ≤
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ |⟪u - v, x - ξ n⟫_ℝ| := by
    intro u v
    rw [dualObjective_eq_inf'_add y ξ x u, dualObjective_eq_inf'_add y ξ x v]
    obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin N ↦ y k + ⟪v, x - ξ k⟫_ℝ)
    have hu := Finset.inf'_le (fun k ↦ y k + ⟪u, x - ξ k⟫_ℝ) (Finset.mem_univ n)
    have hdiff : (y n + ⟪u, x - ξ n⟫_ℝ) - (y n + ⟪v, x - ξ n⟫_ℝ) = ⟪u - v, x - ξ n⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hsup := Finset.le_sup' (fun k : Fin N ↦ |⟪u - v, x - ξ k⟫_ℝ|) (Finset.mem_univ n)
    linarith [le_abs_self ⟪u - v, x - ξ n⟫_ℝ]
  refine ⟨hstep p q, (hstep q p).trans_eq ?_⟩
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun n _ ↦ ?_
  rw [← neg_sub p q, inner_neg_left, abs_neg]

/-- For `0 ≤ L`, the image of `closedBall 0 L` under `dualObjective y ξ x` is nonempty. -/
theorem dualObjective_image_nonempty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (y : Fin N → ℝ) (ξ : Fin N → H) (x : H) :
    (dualObjective y ξ x '' Metric.closedBall (0 : H) L).Nonempty :=
  ⟨dualObjective y ξ x 0, 0, Metric.mem_closedBall_self hL, rfl⟩

/-- The image of `closedBall 0 L` under `dualObjective y ξ x` is bounded above. -/
theorem bddAbove_dualObjective_image {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] (L : ℝ) (y : Fin N → ℝ) (ξ : Fin N → H) (x : H) :
    BddAbove (dualObjective y ξ x '' Metric.closedBall (0 : H) L) := by
  refine ⟨y 0 + L * ‖x - ξ 0‖, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  rw [dualObjective_eq_inf'_add]
  have h0 := Finset.inf'_le (fun n ↦ y n + ⟪p, x - ξ n⟫_ℝ) (Finset.mem_univ (0 : Fin N))
  have hcs := (real_inner_le_norm p (x - ξ 0)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  linarith

/-- Inside `closedBall 0 L`, the Fenchel conjugate of `upperMcShane L ρ ξ` equals
`- min_n (ρ (ξ n) - ⟪p, ξ n⟫)`. -/
private theorem fenchelConjugate_upperMcShane_of_mem_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} [NeZero N]
    {L : ℝ} (ρ : H → ℝ) (ξ : Fin N → H) {p : H} (hp : p ∈ Metric.closedBall (0 : H) L) :
    TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal)) p =
      ((-Finset.univ.inf' Finset.univ_nonempty fun n ↦ ρ (ξ n) - ⟪p, ξ n⟫_ℝ : ℝ) : EReal) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  set c : ℝ := -Finset.univ.inf' Finset.univ_nonempty fun n ↦ ρ (ξ n) - ⟪p, ξ n⟫_ℝ
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun y ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    obtain ⟨n, hn⟩ := exists_eq_upperMcShane L ρ ξ y
    have hinf := Finset.inf'_le (fun k ↦ ρ (ξ k) - ⟪p, ξ k⟫_ℝ) (Finset.mem_univ n)
    have hcs := (real_inner_le_norm p (y - ξ n)).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have hsplit : ⟪y, p⟫_ℝ = ⟪p, ξ n⟫_ℝ + ⟪p, y - ξ n⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel, real_inner_comm]
    linarith
  · obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun n : Fin N ↦ ρ (ξ n) - ⟪p, ξ n⟫_ℝ)
    refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun y ↦ (upperMcShane L ρ ξ y : EReal)) (ξ m) p)
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hmc : upperMcShane L ρ ξ (ξ m) ≤ ρ (ξ m) := by simpa using upperMcShane_le L ρ ξ (ξ m) m
    have hc : c = ⟪ξ m, p⟫_ℝ - ρ (ξ m) := by rw [real_inner_comm]; linarith
    linarith

/-- Outside `closedBall 0 L` (for `0 ≤ L`), the Fenchel conjugate of `upperMcShane L ρ ξ` is `⊤`. -/
private theorem fenchelConjugate_upperMcShane_of_lt_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} [NeZero N]
    {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) {p : H} (hp : L < ‖p‖) :
    TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal)) p = ⊤ := by
  have hprod_pos : 0 < ‖p‖ * (‖p‖ - L) := mul_pos (lt_of_le_of_lt hL hp) (sub_pos.2 hp)
  have hall : ∀ t : ℝ, (t : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal)) p := by
    intro t
    set base : ℝ := ⟪ξ 0, p⟫_ℝ - ρ (ξ 0)
    set s : ℝ := max 0 ((t - base) / (‖p‖ * (‖p‖ - L)))
    have hs_nonneg : 0 ≤ s := le_max_left _ _
    set y : H := ξ 0 + s • p
    have hy_norm : ‖y - ξ 0‖ = s * ‖p‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_nonneg]
    have hmc : upperMcShane L ρ ξ y ≤ ρ (ξ 0) + L * (s * ‖p‖) := by
      simpa [hy_norm] using upperMcShane_le L ρ ξ y 0
    have hinner : ⟪y, p⟫_ℝ = ⟪ξ 0, p⟫_ℝ + s * (‖p‖ * ‖p‖) := by
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_mul_norm]; simp
    have hmul : t - base ≤ s * (‖p‖ * (‖p‖ - L)) := (div_le_iff₀ hprod_pos).1 (le_max_right _ _)
    refine (EReal.coe_le_coe_iff.2 (by nlinarith : t ≤ ⟪y, p⟫_ℝ - upperMcShane L ρ ξ y)).trans ?_
    simpa [innerₗ_apply_apply, ← EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ H) (fun z ↦ (upperMcShane L ρ ξ z : EReal)) y p
  generalize
    TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal)) p = z at hall ⊢
  induction z with
  | bot => exact absurd (hall 0) (by simp)
  | coe r => linarith [EReal.coe_le_coe_iff.1 (hall (r + 1))]
  | top => rfl

/-- Exact `EReal` biconjugate identity: for `0 ≤ L`, the Fenchel biconjugate of `upperMcShane L ρ ξ`
equals the real supremum of `dualObjective` over `closedBall 0 L` at every point `x : H`. -/
private theorem biconjugate_upperMcShane_eq_coe_sSup_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} [NeZero N]
    {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) x =
      ((sSup (dualObjective (fun n ↦ ρ (ξ n)) ξ x '' Metric.closedBall (0 : H) L) : ℝ) :
        EReal) := by
  have hbdd := bddAbove_dualObjective_image L (fun n ↦ ρ (ξ n)) ξ x
  have hne := dualObjective_image_nonempty hL (fun n ↦ ρ (ξ n)) ξ x
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun p ↦ ?_) ?_
  · by_cases hp : p ∈ Metric.closedBall (0 : H) L
    · rw [fenchelConjugate_upperMcShane_of_mem_closedBall ρ ξ hp, innerₗ_apply_apply,
        ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_neg_eq_add, ← dualObjective_def]
      exact le_csSup hbdd ⟨p, hp, rfl⟩
    · have hp_lt : L < ‖p‖ := by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hp
      rw [fenchelConjugate_upperMcShane_of_lt_norm hL ρ ξ hp_lt, EReal.sub_top]
      exact bot_le
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, hpr⟩ := (lt_csSup_iff hbdd hne).1 (EReal.coe_lt_coe_iff.1 hr)
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) p x
    rw [fenchelConjugate_upperMcShane_of_mem_closedBall ρ ξ hp, innerₗ_apply_apply,
      ← EReal.coe_sub, sub_neg_eq_add, ← dualObjective_def] at hle
    exact (EReal.coe_le_coe_iff.2 hpr.le).trans hle

/-- For `0 ≤ L`, the Fenchel biconjugate of `upperMcShane L ρ ξ` is finite everywhere and coincides
with `(whitneyMcShaneExt L ρ ξ x : EReal)`. -/
theorem coe_whitneyMcShaneExt_eq_biconjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ)
    (ξ : Fin N → H) (x : H) :
    (whitneyMcShaneExt L ρ ξ x : EReal) =
      TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) x := by
  rw [whitneyMcShaneExt_def, biconjugate_upperMcShane_eq_coe_sSup_closedBall hL ρ ξ x,
    EReal.toReal_coe]

/-- Dual representation of the convexified Whitney-McShane extension over the closed ball of
radius `L` in `H`. -/
theorem whitneyMcShaneExt_eq_sSup_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ)
    (ξ : Fin N → H) (x : H) :
    whitneyMcShaneExt L ρ ξ x =
      sSup (dualObjective (fun n ↦ ρ (ξ n)) ξ x '' Metric.closedBall (0 : H) L) := by
  rw [whitneyMcShaneExt_def, biconjugate_upperMcShane_eq_coe_sSup_closedBall hL ρ ξ x,
    EReal.toReal_coe]

/-- For `0 ≤ L`, `whitneyMcShaneExt L ρ ξ` is convex on all of `H`. -/
theorem convexOn_whitneyMcShaneExt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) :
    ConvexOn ℝ Set.univ (whitneyMcShaneExt L ρ ξ) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H)
    (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal)))
  have hmem (x : H) : (x, whitneyMcShaneExt L ρ ξ x) ∈
      {q : H × ℝ | TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) q.1 ≤
          (q.2 : EReal)} := by
    simp [← coe_whitneyMcShaneExt_eq_biconjugate hL ρ ξ x]
  have hcomb := hepi (hmem x₁) (hmem x₂) ha hb hab
  simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, ← coe_whitneyMcShaneExt_eq_biconjugate hL ρ ξ (a • x₁ + b • x₂),
    EReal.coe_le_coe_iff] using hcomb

/-- For `0 ≤ L`, `whitneyMcShaneExt L ρ ξ` is `L`-Lipschitz on `H`. -/
theorem lipschitzWith_whitneyMcShaneExt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) :
    LipschitzWith L.toNNReal (whitneyMcShaneExt L ρ ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hstep : ∀ u v : H, whitneyMcShaneExt L ρ ξ u - whitneyMcShaneExt L ρ ξ v ≤ L * ‖u - v‖ := by
    intro u v
    rw [whitneyMcShaneExt_eq_sSup_closedBall hL ρ ξ u,
      whitneyMcShaneExt_eq_sSup_closedBall hL ρ ξ v, sub_le_iff_le_add']
    refine csSup_le (dualObjective_image_nonempty hL (fun n ↦ ρ (ξ n)) ξ u) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp_norm : ‖p‖ ≤ L := by rwa [Metric.mem_closedBall, dist_zero_right] at hp
    have hv_le := le_csSup (bddAbove_dualObjective_image L (fun n ↦ ρ (ξ n)) ξ v) ⟨p, hp, rfl⟩
    have hlin : dualObjective (fun n ↦ ρ (ξ n)) ξ u p =
        dualObjective (fun n ↦ ρ (ξ n)) ξ v p + ⟪p, u - v⟫_ℝ := by
      simp only [dualObjective_def, inner_sub_right]; ring
    have hcs := (real_inner_le_norm p (u - v)).trans
      (mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _))
    linarith
  exact ⟨hstep x y, by simpa [norm_sub_rev] using hstep y x⟩

/-! ### Primal simplex attainment and Fenchel-Moreau envelope identity -/

/-- Attainment of the primal objective over `Convexity.StdSimplex ℝ (Fin N)`. -/
private theorem exists_isLeast_simplexPrimalObjective {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {N : ℕ} [NeZero N] (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    ∃ w₀ : Convexity.StdSimplex ℝ (Fin N),
      IsLeast (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
        simplexPrimalObjective L ρ ξ x w.weights)
        (simplexPrimalObjective L ρ ξ x w₀.weights) := by
  have hcont : Continuous (fun w : Convexity.StdSimplex ℝ (Fin N) ↦
      simplexPrimalObjective L ρ ξ x w.weights) := by
    simp only [simplexPrimalObjective_def]; fun_prop
  obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨w₀, ⟨w₀, rfl⟩, fun _ ⟨w, hw⟩ ↦ hw ▸ hw₀ (Set.mem_univ w)⟩

/-- Evaluating `simplexPrimalObjective` at `.single n` recovers the `n`-th sample cone. -/
private theorem simplexPrimalObjective_single {H : Type*} [SeminormedAddCommGroup H]
    [Module ℝ H] {N : ℕ} (L : ℝ) (ρ : H → ℝ) (ξ : Fin N → H) (x : H) (n : Fin N) :
    simplexPrimalObjective L ρ ξ x (Convexity.StdSimplex.single (R := ℝ) n).weights =
      ρ (ξ n) + L * ‖x - ξ n‖ := by
  simp only [simplexPrimalObjective_def, Convexity.StdSimplex.weights_single]
  have h1 : ∑ k : Fin N, (Finsupp.single n (1 : ℝ)) k * ρ (ξ k) = ρ (ξ n) := by
    rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Finsupp.single_eq_of_ne' hkn.symm])
      (by simp)]
    simp
  have h2 : ∑ k : Fin N, (Finsupp.single n (1 : ℝ)) k • ξ k = ξ n := by
    rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Finsupp.single_eq_of_ne' hkn.symm])
      (by simp)]
    simp
  rw [h1, h2]

/-- Lipschitz regularity of the simplex infimum functional $R_N(x)$. -/
private theorem lipschitzWith_sInf_stdSimplex {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) :
    LipschitzWith L.toNNReal (fun x ↦ sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
      simplexPrimalObjective L ρ ξ x w.weights)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hstep : ∀ u v : H,
      sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
        simplexPrimalObjective L ρ ξ u w.weights) -
      sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
        simplexPrimalObjective L ρ ξ v w.weights) ≤ L * ‖u - v‖ := by
    intro u v
    obtain ⟨wv, hwv⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ v
    obtain ⟨wu, hwu⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ u
    rw [hwv.csInf_eq]
    have hu_le := csInf_le hwu.bddBelow ⟨wv, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub u v (∑ n, wv.weights n • ξ n)) hL
    simp only [simplexPrimalObjective_def] at hu_le ⊢
    linarith
  exact ⟨hstep x y, by simpa [norm_sub_rev] using hstep y x⟩

/-- Convexity of the simplex infimum functional $R_N(x)$ on `H`. -/
private theorem convexOn_sInf_stdSimplex {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) (ξ : Fin N → H) :
    ConvexOn ℝ Set.univ (fun x ↦ sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
      simplexPrimalObjective L ρ ξ x w.weights)) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨w₁, hw₁⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ x₁
  obtain ⟨w₂, hw₂⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ x₂
  obtain ⟨w₀, hw₀⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ (a • x₁ + b • x₂)
  rw [hw₁.csInf_eq, hw₂.csInf_eq]
  set w := Convexity.convexCombPair a b ha hb hab w₁ w₂
  have hle := csInf_le hw₀.bddBelow ⟨w, rfl⟩
  have hw_apply : ∀ n, w.weights n = a * w₁.weights n + b * w₂.weights n := fun n ↦ by
    simp [w, Convexity.StdSimplex.weights_convexCombPair]
  have hsum_val : ∑ n, w.weights n * ρ (ξ n) =
      a * ∑ n, w₁.weights n * ρ (ξ n) + b * ∑ n, w₂.weights n * ρ (ξ n) := by
    simp_rw [hw_apply, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvec : (a • x₁ + b • x₂) - ∑ n, w.weights n • ξ n =
      a • (x₁ - ∑ n, w₁.weights n • ξ n) + b • (x₂ - ∑ n, w₂.weights n • ξ n) := by
    simp_rw [hw_apply, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub]
    abel
  have hnorm : ‖(a • x₁ + b • x₂) - ∑ n, w.weights n • ξ n‖ ≤
      a * ‖x₁ - ∑ n, w₁.weights n • ξ n‖ + b * ‖x₂ - ∑ n, w₂.weights n • ξ n‖ := by
    rw [hvec]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hLnorm := mul_le_mul_of_nonneg_left hnorm hL
  simp only [simplexPrimalObjective_def] at hle ⊢
  linarith

/-- On a complete real inner product space, for `0 ≤ L`, `whitneyMcShaneExt L ρ ξ x` equals the
infimum of `simplexPrimalObjective` over `Convexity.StdSimplex ℝ (Fin N)`. -/
theorem whitneyMcShaneExt_eq_sInf_stdSimplex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L)
    (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    whitneyMcShaneExt L ρ ξ x =
      sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
        simplexPrimalObjective L ρ ξ x w.weights) := by
  set R : H → ℝ := fun z ↦ sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
    simplexPrimalObjective L ρ ξ z w.weights)
  have hR_epi : Convex ℝ {p : H × ℝ | (R p.1 : EReal) ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have h12 := (convexOn_sInf_stdSimplex hL ρ ξ).2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1)
      ha hb hab
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h12 ⊢
    linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  have hR_lsc : LowerSemicontinuous (fun z ↦ (R z : EReal)) :=
    (continuous_coe_real_ereal.comp (lipschitzWith_sInf_stdSimplex hL ρ ξ).continuous
      ).lowerSemicontinuous
  have hR_biconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hR_epi hR_lsc
    (fun z ↦ EReal.coe_ne_bot (R z))
  have hR_le_mc : ∀ z : H, (R z : EReal) ≤ (upperMcShane L ρ ξ z : EReal) := fun z ↦ by
    rw [EReal.coe_le_coe_iff]
    obtain ⟨n, hn⟩ := exists_eq_upperMcShane L ρ ξ z
    obtain ⟨w₀, hw₀⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ z
    rw [← hn, ← simplexPrimalObjective_single L ρ ξ z n]
    exact csInf_le hw₀.bddBelow ⟨.single n, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ x
    change whitneyMcShaneExt L ρ ξ x ≤ R x
    rw [show R x = simplexPrimalObjective L ρ ξ x w.weights from hw.csInf_eq,
      ← EReal.coe_le_coe_iff, coe_whitneyMcShaneExt_eq_biconjugate hL ρ ξ x]
    set yw : H := ∑ k, w.weights k • ξ k
    set z : Fin N → H := fun n ↦ ξ n + x - yw
    set r : Fin N → ℝ := fun n ↦ ρ (ξ n) + L * ‖x - yw‖
    have hepi := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal)))
    have hmem : ∀ n ∈ (Finset.univ : Finset (Fin N)), (z n, r n) ∈
        {p : H × ℝ | TauCeti.fenchelConjugate (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) p.1 ≤
            (p.2 : EReal)} := by
      intro n _
      have hbiconj_le : TauCeti.fenchelConjugate (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) (z n) ≤
          (upperMcShane L ρ ξ (z n) : EReal) := by
        simpa only [flip_innerₗ] using
          TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ H)
            (fun y ↦ (upperMcShane L ρ ξ y : EReal)) (z n)
      refine hbiconj_le.trans (EReal.coe_le_coe_iff.2 ?_)
      have hzn : z n - ξ n = x - yw := by simp only [z]; abel
      simpa [r, hzn] using upperMcShane_le L ρ ξ (z n) n
    have hsum_mem := hepi.sum_mem (fun n _ ↦ w.weights_nonneg n) w.total_of_fintype hmem
    have hfst : (∑ n : Fin N, w.weights n • (z n, r n)).1 = x := by
      rw [Prod.fst_sum]
      simp only [Prod.smul_fst, z, sub_eq_add_neg, add_assoc]
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, w.total_of_fintype, one_smul]
      simp [yw]
    have hsnd : (∑ n : Fin N, w.weights n • (z n, r n)).2 =
        simplexPrimalObjective L ρ ξ x w.weights := by
      rw [Prod.snd_sum]
      simp only [Prod.smul_snd, smul_eq_mul, r, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        w.total_of_fintype, one_mul, simplexPrimalObjective_def, yw]
    simpa only [Set.mem_ofPred_eq, hfst, hsnd] using hsum_mem
  · rw [← EReal.coe_le_coe_iff, coe_whitneyMcShaneExt_eq_biconjugate hL ρ ξ x]
    have hmono := TauCeti.fenchelConjugate_antitone (innerₗ H)
      (TauCeti.fenchelConjugate_antitone (innerₗ H) hR_le_mc) x
    rwa [hR_biconj] at hmono

/-- Attainment of the simplex minimum for `whitneyMcShaneExt` on
`Convexity.StdSimplex ℝ (Fin N)`. -/
theorem exists_stdSimplex_eq_whitneyMcShaneExt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L)
    (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    ∃ w : Convexity.StdSimplex ℝ (Fin N),
      simplexPrimalObjective L ρ ξ x w.weights = whitneyMcShaneExt L ρ ξ x := by
  obtain ⟨w, hw⟩ := exists_isLeast_simplexPrimalObjective L ρ ξ x
  exact ⟨w, by rw [whitneyMcShaneExt_eq_sInf_stdSimplex hL ρ ξ x, hw.csInf_eq]⟩

/-- Attainment of the simplex minimum for `whitneyMcShaneExt` as a weight vector `w : Fin N → ℝ`
with nonnegative coordinates summing to `1`. -/
theorem exists_mem_stdSimplex_eq_whitneyMcShaneExt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 ≤ L)
    (ρ : H → ℝ) (ξ : Fin N → H) (x : H) :
    ∃ w ∈ {w : Fin N → ℝ | (∀ n, 0 ≤ w n) ∧ ∑ n, w n = 1},
      simplexPrimalObjective L ρ ξ x w = whitneyMcShaneExt L ρ ξ x := by
  obtain ⟨t, ht⟩ := exists_stdSimplex_eq_whitneyMcShaneExt hL ρ ξ x
  exact ⟨t.weights, ⟨t.weights_nonneg, t.total_of_fintype⟩, ht⟩

/-- Exact sample interpolation of `whitneyMcShaneExt`: when `C` is convex and `ρ` is convex and
`L`-Lipschitz on `C` (`0 ≤ L`), `whitneyMcShaneExt L ρ ξ` agrees with `ρ` at every sample `ξ m`. -/
theorem whitneyMcShaneExt_eval_sample {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC : Convex ℝ C) {L : ℝ} (hL : 0 ≤ L) {ρ : H → ℝ}
    (hρConv : ConvexOn ℝ C ρ) (hρLip : LipschitzOnWith L.toNNReal ρ C) {N : ℕ} [NeZero N]
    {ξ : Fin N → H} (hξ : ∀ n, ξ n ∈ C) (m : Fin N) :
    whitneyMcShaneExt L ρ ξ (ξ m) = ρ (ξ m) := by
  obtain ⟨w, hw⟩ := exists_stdSimplex_eq_whitneyMcShaneExt hL ρ ξ (ξ m)
  refine le_antisymm ?_ ?_
  · have hbiconj_le : TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ (upperMcShane L ρ ξ y : EReal))) (ξ m) ≤
        (upperMcShane L ρ ξ (ξ m) : EReal) := by
      simpa only [flip_innerₗ] using
        TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ H)
          (fun y ↦ (upperMcShane L ρ ξ y : EReal)) (ξ m)
    rw [← coe_whitneyMcShaneExt_eq_biconjugate hL ρ ξ (ξ m), EReal.coe_le_coe_iff] at hbiconj_le
    exact hbiconj_le.trans (by simpa using upperMcShane_le L ρ ξ (ξ m) m)
  · rw [← hw, simplexPrimalObjective_def]
    set yw : H := ∑ n, w.weights n • ξ n
    have hy_mem : yw ∈ C :=
      hC.sum_mem (fun n _ ↦ w.weights_nonneg n) w.total_of_fintype (fun n _ ↦ hξ n)
    have hjensen : ρ yw ≤ ∑ n, w.weights n * ρ (ξ n) := by
      simpa only [smul_eq_mul] using
        hρConv.map_sum_le (fun n _ ↦ w.weights_nonneg n) w.total_of_fintype (fun n _ ↦ hξ n)
    have hdist := hρLip.dist_le_mul (ξ m) (hξ m) yw hy_mem
    rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm] at hdist
    linarith [le_abs_self (ρ (ξ m) - ρ yw)]

/-- Convexified Whitney-McShane extension theorem: for a convex `L`-Lipschitz functional `ρ` on a
convex subset `C` of a Hilbert space `H` and samples `ξ : Fin N → H` in `C`, the Fenchel
biconjugate extension `whitneyMcShaneExt L ρ ξ` is convex on `H`, `L`-Lipschitz on `H`,
interpolates `ρ` on all samples, and is attained at a probability weight vector in the standard
simplex at every point of `H`. -/
theorem convexification_finite_whitney_mcshane {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC : Convex ℝ C) {L : ℝ}
    (hL : 0 ≤ L) {ρ : H → ℝ} (hρConv : ConvexOn ℝ C ρ)
    (hρLip : LipschitzOnWith L.toNNReal ρ C) {N : ℕ} [NeZero N] {ξ : Fin N → H}
    (hξ : ∀ n, ξ n ∈ C) :
    ConvexOn ℝ Set.univ (whitneyMcShaneExt L ρ ξ) ∧
      LipschitzWith L.toNNReal (whitneyMcShaneExt L ρ ξ) ∧
      (∀ n, whitneyMcShaneExt L ρ ξ (ξ n) = ρ (ξ n)) ∧
      ∀ x, whitneyMcShaneExt L ρ ξ x =
          sInf (Set.range fun w : Convexity.StdSimplex ℝ (Fin N) ↦
            simplexPrimalObjective L ρ ξ x w.weights) ∧
        ∃ w : Convexity.StdSimplex ℝ (Fin N),
          simplexPrimalObjective L ρ ξ x w.weights = whitneyMcShaneExt L ρ ξ x :=
  ⟨convexOn_whitneyMcShaneExt hL ρ ξ,
    lipschitzWith_whitneyMcShaneExt hL ρ ξ,
    whitneyMcShaneExt_eval_sample hC hL hρConv hρLip hξ,
    fun x ↦ ⟨whitneyMcShaneExt_eq_sInf_stdSimplex hL ρ ξ x,
      exists_stdSimplex_eq_whitneyMcShaneExt hL ρ ξ x⟩⟩

/-! ### Discretized dual functional and quantitative subspace-net error estimate -/

/-- The finite-dimensional discretized dual functional
$f_N^{p : V}(x) = \max_{1 \le m \le M} (\langle p_m, x \rangle +
  \min_{1 \le n \le N} (y_n - \langle p_m, \xi_n \rangle))$. -/
def discretizedDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N M : ℕ} [NeZero N] [NeZero M] (y : Fin N → ℝ) (ξ : Fin N → H) (p : Fin M → H) (x : H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m ↦
    ⟪p m, x⟫_ℝ + Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n - ⟪p m, ξ n⟫_ℝ

/-- Definitional unfolding of `discretizedDual`. -/
theorem discretizedDual_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N M : ℕ} [NeZero N] [NeZero M] (y : Fin N → ℝ) (ξ : Fin N → H) (p : Fin M → H) (x : H) :
    discretizedDual y ξ p x =
      Finset.univ.sup' Finset.univ_nonempty fun m ↦
        ⟪p m, x⟫_ℝ + Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n - ⟪p m, ξ n⟫_ℝ := rfl

/-- `discretizedDual` is the finite supremum of `dualObjective` over the directions `p m`. -/
theorem discretizedDual_eq_sup'_dualObjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N M : ℕ} [NeZero N] [NeZero M]
    (y : Fin N → ℝ) (ξ : Fin N → H) (p : Fin M → H) (x : H) :
    discretizedDual y ξ p x =
      Finset.univ.sup' Finset.univ_nonempty fun m ↦ dualObjective y ξ x (p m) := rfl

/-- Every direction `p m` bounds `discretizedDual` from below. -/
theorem dualObjective_le_discretizedDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N M : ℕ} [NeZero N] [NeZero M]
    (y : Fin N → ℝ) (ξ : Fin N → H) (p : Fin M → H) (x : H) (m : Fin M) :
    dualObjective y ξ x (p m) ≤ discretizedDual y ξ p x :=
  Finset.le_sup' (fun k ↦ dualObjective y ξ x (p k)) (Finset.mem_univ m)

/-- Pointwise upper-bound characterization of `discretizedDual`. -/
@[simp, grind =]
theorem discretizedDual_le_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N M : ℕ} [NeZero N] [NeZero M] {y : Fin N → ℝ} {ξ : Fin N → H} {p : Fin M → H} {x : H}
    {c : ℝ} :
    discretizedDual y ξ p x ≤ c ↔ ∀ m, dualObjective y ξ x (p m) ≤ c := by
  simp [discretizedDual_eq_sup'_dualObjective]

/-- `discretizedDual y ξ p` is globally convex on all of `H` for any sample values `y`,
sample locations `ξ`, and dual directions `p`. -/
theorem convexOn_discretizedDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N M : ℕ} [NeZero N] [NeZero M] (y : Fin N → ℝ) (ξ : Fin N → H) (p : Fin M → H) :
    ConvexOn ℝ Set.univ (discretizedDual y ξ p) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ discretizedDual_le_iff.2 fun m ↦ ?_⟩
  have haff : dualObjective y ξ (a • x₁ + b • x₂) (p m) =
      a * dualObjective y ξ x₁ (p m) + b * dualObjective y ξ x₂ (p m) := by
    rw [dualObjective_def, dualObjective_def, dualObjective_def, inner_add_right,
      inner_smul_right, inner_smul_right]
    set c := Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n - ⟪p m, ξ n⟫_ℝ
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    linarith
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (dualObjective_le_discretizedDual y ξ p x₁ m) ha)
    (mul_le_mul_of_nonneg_left (dualObjective_le_discretizedDual y ξ p x₂ m) hb)

/-- Whenever all dual directions `p m` lie in `closedBall 0 L`, `discretizedDual y ξ p` is
`L`-Lipschitz on all of `H`. -/
theorem lipschitzWith_discretizedDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N M : ℕ} [NeZero N] [NeZero M] {L : ℝ} (y : Fin N → ℝ) (ξ : Fin N → H) {p : Fin M → H}
    (hp : ∀ m, p m ∈ Metric.closedBall (0 : H) L) :
    LipschitzWith L.toNNReal (discretizedDual y ξ p) := by
  have hL : 0 ≤ L := (norm_nonneg (p 0)).trans (by simpa using hp 0)
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hstep : ∀ u v : H, discretizedDual y ξ p u - discretizedDual y ξ p v ≤ L * ‖u - v‖ := by
    intro u v
    rw [sub_le_iff_le_add', discretizedDual_le_iff]
    intro m
    have hpm : ‖p m‖ ≤ L := by simpa using hp m
    have hv := dualObjective_le_discretizedDual y ξ p v m
    have hlin : dualObjective y ξ u (p m) = dualObjective y ξ v (p m) + ⟪p m, u - v⟫_ℝ := by
      simp only [dualObjective_def, inner_sub_right]; ring
    have hcs := (real_inner_le_norm (p m) (u - v)).trans
      (mul_le_mul_of_nonneg_right hpm (norm_nonneg _))
    linarith
  exact ⟨hstep x₁ x₂, by simpa [norm_sub_rev] using hstep x₂ x₁⟩

/-- Subadditivity of distance to a subspace with orthogonal projection under subtraction. -/
theorem infDist_sub_submodule_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x z : H) :
    Metric.infDist (x - z) (V : Set H) ≤
      Metric.infDist x (V : Set H) + Metric.infDist z (V : Set H) := by
  rw [← V.dist_starProjection_eq_infDist, ← V.dist_starProjection_eq_infDist,
    ← V.dist_starProjection_eq_infDist, dist_eq_norm, dist_eq_norm, dist_eq_norm, map_sub]
  have hsplit : (x - z) - (V.starProjection x - V.starProjection z) =
      (x - V.starProjection x) - (z - V.starProjection z) := by abel
  rw [hsplit]
  exact norm_sub_le (x - V.starProjection x) (z - V.starProjection z)

/-- Quantitative subspace-projection and `η`-net error bound between the full dual supremum over
`closedBall 0 L` and `discretizedDual` over an `η`-net `p` of `V ∩ closedBall 0 L`. -/
theorem sSup_dualObjective_sub_discretizedDual_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N M : ℕ} [NeZero N] [NeZero M]
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] {L η α R : ℝ}
    (y : Fin N → ℝ) (ξ : Fin N → H) {p : Fin M → H}
    (hp : IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p))
    {x : H} (hα : ∀ n, Metric.infDist (x - ξ n) (V : Set H) ≤ α)
    (hR : ∀ n, ‖x - ξ n‖ ≤ R) :
    0 ≤ sSup (dualObjective y ξ x '' Metric.closedBall (0 : H) L) - discretizedDual y ξ p x ∧
      sSup (dualObjective y ξ x '' Metric.closedBall (0 : H) L) - discretizedDual y ξ p x ≤
        L * α + η * R := by
  have hp_ball : ∀ m, p m ∈ Metric.closedBall (0 : H) L := fun m ↦ (hp.subset ⟨m, rfl⟩).2
  have hL : 0 ≤ L := (norm_nonneg (p 0)).trans (by simpa using hp_ball 0)
  obtain ⟨q₀, -, hq₀⟩ := hp.exists_dist_le ⟨V.zero_mem, Metric.mem_closedBall_self hL⟩
  have hη : 0 ≤ η := dist_nonneg.trans hq₀
  refine ⟨sub_nonneg.2 <| discretizedDual_le_iff.2 fun m ↦
    le_csSup (bddAbove_dualObjective_image L y ξ x) ⟨p m, hp_ball m, rfl⟩, ?_⟩
  rw [sub_le_iff_le_add']
  refine csSup_le (dualObjective_image_nonempty hL y ξ x) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu_norm : ‖u‖ ≤ L := by rwa [Metric.mem_closedBall, dist_zero_right] at hu
  set q : H := V.starProjection u
  have hq_mem : q ∈ (V : Set H) ∩ Metric.closedBall (0 : H) L :=
    ⟨V.starProjection_apply_mem u, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (V.norm_starProjection_apply_le u).trans hu_norm⟩
  obtain ⟨_, ⟨m, rfl⟩, hqm⟩ := hp.exists_norm_sub_le hq_mem
  have hproj : dualObjective y ξ x u - dualObjective y ξ x q ≤ L * α := by
    refine (le_abs_self _).trans ((abs_dualObjective_sub_le y ξ x u q).trans ?_)
    rw [Finset.sup'_le_iff]
    intro n _
    set z : H := x - ξ n
    have north : ⟪u - q, z⟫_ℝ = ⟪u - q, z - V.starProjection z⟫_ℝ := by
      conv_lhs => rw [show z = V.starProjection z + (z - V.starProjection z) from
        (add_sub_cancel _ _).symm]
      rw [inner_add_right, V.starProjection_inner_eq_zero u _ (V.starProjection_apply_mem z),
        zero_add]
    have huq_norm : ‖u - q‖ ≤ L := by
      rw [show ‖u - q‖ = ‖Vᗮ.starProjection u‖ by simp [q]]
      exact (Vᗮ.norm_starProjection_apply_le u).trans hu_norm
    rw [north]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm z (V.starProjection z), V.dist_starProjection_eq_infDist z]
    exact (mul_le_mul huq_norm le_rfl Metric.infDist_nonneg hL).trans
      (mul_le_mul_of_nonneg_left (hα n) hL)
  have hnet : dualObjective y ξ x q - dualObjective y ξ x (p m) ≤ η * R := by
    refine (le_abs_self _).trans ((abs_dualObjective_sub_le y ξ x q (p m)).trans ?_)
    rw [Finset.sup'_le_iff]
    intro n _
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hqm (hR n) (norm_nonneg _) hη)
  linarith [dualObjective_le_discretizedDual y ξ p x m]

/-- Quantitative subspace-projection and `η`-net error bound in terms of separate subspace
distances `infDist x V ≤ αx` and `infDist (ξ n) V ≤ αξ`. -/
theorem sSup_dualObjective_sub_discretizedDual_le_of_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N M : ℕ} [NeZero N] [NeZero M]
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] {L η αx αξ R : ℝ}
    (y : Fin N → ℝ) (ξ : Fin N → H) {p : Fin M → H}
    (hp : IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p))
    {x : H} (hx : Metric.infDist x (V : Set H) ≤ αx)
    (hξ : ∀ n, Metric.infDist (ξ n) (V : Set H) ≤ αξ)
    (hR : ∀ n, ‖x - ξ n‖ ≤ R) :
    0 ≤ sSup (dualObjective y ξ x '' Metric.closedBall (0 : H) L) - discretizedDual y ξ p x ∧
      sSup (dualObjective y ξ x '' Metric.closedBall (0 : H) L) - discretizedDual y ξ p x ≤
        L * (αx + αξ) + η * R :=
  sSup_dualObjective_sub_discretizedDual_le V y ξ hp
    (fun n ↦ (infDist_sub_submodule_le V x (ξ n)).trans (add_le_add hx (hξ n))) hR

/-- Compactness of `(V : Set H) ∩ closedBall 0 L` for any finite-dimensional subspace `V ⊆ H`. -/
private theorem isCompact_submodule_inter_closedBall {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (V : Submodule ℝ H) [FiniteDimensional ℝ V] (L : ℝ) :
    IsCompact ((V : Set H) ∩ Metric.closedBall (0 : H) L) := by
  have heq : (V : Set H) ∩ Metric.closedBall (0 : H) L =
      Subtype.val '' Metric.closedBall (0 : V) L := by
    ext v
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_closedBall, dist_zero_right,
      Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨hv, hnorm⟩ ↦ ⟨v, hv, hnorm, rfl⟩,
      fun ⟨u, hu, hnorm, huv⟩ ↦ ⟨huv ▸ hu, huv ▸ hnorm⟩⟩
  rw [heq]
  exact (isCompact_closedBall (0 : V) L).image continuous_subtype_val

/-- Core uniform approximation construction on any finite-dimensional subspace `V` containing all
samples `ξ n` and approximating a nonempty compact set `K` within `α` where `L * α < ε / 2`. -/
private theorem exists_net_discretizedDual_approx_on_subspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) {N : ℕ} [NeZero N] (ξ : Fin N → H)
    {K : Set H} (hKne : K.Nonempty) (hK : IsCompact K)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] {α ε : ℝ}
    (hξV : ∀ n, ξ n ∈ V) (hKV : ∀ x ∈ K, Metric.infDist x (V : Set H) ≤ α)
    (hLα : L * α < ε / 2) (hε : 0 < ε) :
    ∃ (η : ℝ), 0 < η ∧
      ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
        have : NeZero M := ⟨hM.ne'⟩
        IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
        (∀ x ∈ K,
          |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x| < ε) ∧
        sSup ((fun x ↦
          |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x|) '' K) < ε ∧
        ConvexOn ℝ Set.univ (discretizedDual (fun n ↦ ρ (ξ n)) ξ p) ∧
        LipschitzWith L.toNNReal (discretizedDual (fun n ↦ ρ (ξ n)) ξ p) := by
  have hmax_cont : Continuous (fun x : H ↦
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖x - ξ n‖) :=
    Continuous.finset_sup'_apply _ fun n _ ↦ by fun_prop
  obtain ⟨xmax, -, hxmax⟩ := hK.exists_isMaxOn hKne hmax_cont.continuousOn
  set R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖xmax - ξ n‖
  have hR_pos1 : 0 < R + 1 := by
    have hR0 := (norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖xmax - ξ n‖) (Finset.mem_univ (0 : Fin N)))
    linarith
  set η : ℝ := ε / (4 * (R + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hηR : η * R < ε / 2 := by
    have h1 : η * R ≤ η * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    have h2 : η * (R + 1) = ε / 4 := by simp only [η]; field_simp [hR_pos1.ne']
    linarith
  have hball_ne : ((V : Set H) ∩ Metric.closedBall (0 : H) L).Nonempty :=
    ⟨0, V.zero_mem, Metric.mem_closedBall_self hL⟩
  obtain ⟨M, hM, p, -, hp_net⟩ := exists_fin_isNet_of_isCompact hη_pos hball_ne
    (isCompact_submodule_inter_closedBall V L)
  let instM : NeZero M := ⟨hM.ne'⟩
  have herr : ∀ x ∈ K,
      |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x| ≤ L * α + η * R := by
    intro x hx
    rw [whitneyMcShaneExt_eq_sSup_closedBall hL ρ ξ x]
    have hα_x : ∀ n, Metric.infDist (x - ξ n) (V : Set H) ≤ α := fun n ↦ by
      have hξ0 : Metric.infDist (ξ n) (V : Set H) = 0 := Metric.infDist_zero_of_mem (hξV n)
      simpa [hξ0] using (infDist_sub_submodule_le V x (ξ n)).trans (add_le_add (hKV x hx) hξ0.le)
    have hR_x : ∀ n, ‖x - ξ n‖ ≤ R := fun n ↦
      (Finset.le_sup' (fun k ↦ ‖x - ξ k‖) (Finset.mem_univ n)).trans (hxmax hx)
    obtain ⟨h0, hup⟩ := sSup_dualObjective_sub_discretizedDual_le V (fun n ↦ ρ (ξ n)) ξ hp_net
      hα_x hR_x
    rwa [abs_of_nonneg h0]
  have hsup : sSup ((fun x ↦
      |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x|) '' K) < ε := by
    refine lt_of_le_of_lt (csSup_le (hKne.image _) ?_) (show L * α + η * R < ε by linarith)
    rintro _ ⟨x, hx, rfl⟩
    exact herr x hx
  exact ⟨η, hη_pos, M, hM, p, hp_net, fun x hx ↦ (herr x hx).trans_lt (by linarith), hsup,
    convexOn_discretizedDual (fun n ↦ ρ (ξ n)) ξ p,
    lipschitzWith_discretizedDual (fun n ↦ ρ (ξ n)) ξ fun m ↦ (hp_net.subset ⟨m, rfl⟩).2⟩

/-- Helper constructing a finite generating set containing all samples `ξ n` whose span approximates
a nonempty compact set `K` within `α` with `L * α < ε / 2`. -/
private theorem exists_finset_generator_approx {H : Type*} [SeminormedAddCommGroup H]
    {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (ξ : Fin N → H) {K : Set H} (hKne : K.Nonempty)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (G : Finset H), L * α < ε / 2 ∧ (∀ n, ξ n ∈ G) ∧
      ∀ x ∈ K, ∃ z ∈ G, dist x z ≤ α := by
  classical
  have hL1 : 0 < L + 1 := by linarith
  set α : ℝ := ε / (4 * (L + 1))
  have hα_pos : 0 < α := div_pos hε (by positivity)
  have hLα : L * α < ε / 2 := by
    have h1 : L * α ≤ (L + 1) * α := mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
    have h2 : (L + 1) * α = ε / 4 := by simp only [α]; field_simp [hL1.ne']
    linarith
  obtain ⟨Z, -, hZnet⟩ := exists_finset_isNet_of_isCompact hα_pos hKne hK
  refine ⟨α, Z ∪ Finset.univ.image ξ, hLα,
    fun n ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ n)),
    fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := hZnet.exists_dist_le hx
  exact ⟨z, Finset.mem_union_left _ hz, hxz⟩

/-- Discretized dual approximation on any real inner product space (without requiring
`[Nontrivial H]`): for every nonempty compact `K ⊆ H` and `ε > 0`, there exist `d : ℕ`, a
`d`-dimensional subspace `V`, `η > 0`, and a finite `η`-net `p : Fin M → H` of
`V ∩ closedBall 0 L` whose `discretizedDual` is convex, `L`-Lipschitz, and uniformly within `ε`
of `whitneyMcShaneExt L ρ ξ` on `K`. -/
theorem exists_discretizedDual_approx_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) {N : ℕ} [NeZero N] (ξ : Fin N → H)
    {K : Set H} (hKne : K.Nonempty) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (V : Submodule ℝ H), FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
      ∃ (η : ℝ), 0 < η ∧
      ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
        have : NeZero M := ⟨hM.ne'⟩
        IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
        (∀ x ∈ K,
          |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x| < ε) ∧
        sSup ((fun x ↦
          |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x|) '' K) < ε ∧
        ConvexOn ℝ Set.univ (discretizedDual (fun n ↦ ρ (ξ n)) ξ p) ∧
        LipschitzWith L.toNNReal (discretizedDual (fun n ↦ ρ (ξ n)) ξ p) := by
  obtain ⟨α, G, hLα, hξG, hKG⟩ := exists_finset_generator_approx hL ξ hKne hK hε
  set V : Submodule ℝ H := Submodule.span ℝ (G : Set H)
  have hξV : ∀ n, ξ n ∈ V := fun n ↦ Submodule.subset_span (Finset.mem_coe.2 (hξG n))
  have hKV : ∀ x ∈ K, Metric.infDist x (V : Set H) ≤ α := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := hKG x hx
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span (Finset.mem_coe.2 hz))).trans hxz
  exact ⟨Module.finrank ℝ V, V, inferInstance, rfl,
    exists_net_discretizedDual_approx_on_subspace hL ρ ξ hKne hK V hξV hKV hLα hε⟩

/-- Discretized dual form of $f_N$: on a nontrivial real inner product space `H`, for every
nonempty compact subset `K ⊆ H` and `ε > 0`, there exist a positive integer `d > 0`, a
`d`-dimensional linear subspace `V ⊆ H`, `η > 0`, and a finite `η`-net `p : Fin M → H` of
`V ∩ closedBall 0 L` such that `discretizedDual` uniformly approximates `whitneyMcShaneExt` within
`ε` on `K` while remaining convex and `L`-Lipschitz on all of `H`. -/
theorem exists_discretizedDual_approx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {L : ℝ} (hL : 0 ≤ L) (ρ : H → ℝ) {N : ℕ} [NeZero N] (ξ : Fin N → H)
    {K : Set H} (hKne : K.Nonempty) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ), 0 < d ∧
      ∃ (V : Submodule ℝ H), FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
      ∃ (η : ℝ), 0 < η ∧
      ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H),
        have : NeZero M := ⟨hM.ne'⟩
        IsNet η ((V : Set H) ∩ Metric.closedBall (0 : H) L) (Set.range p) ∧
        (∀ x ∈ K,
          |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x| < ε) ∧
        sSup ((fun x ↦
          |whitneyMcShaneExt L ρ ξ x - discretizedDual (fun n ↦ ρ (ξ n)) ξ p x|) '' K) < ε ∧
        ConvexOn ℝ Set.univ (discretizedDual (fun n ↦ ρ (ξ n)) ξ p) ∧
        LipschitzWith L.toNNReal (discretizedDual (fun n ↦ ρ (ξ n)) ξ p) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  obtain ⟨α, G₀, hLα, hξG₀, hKG₀⟩ := exists_finset_generator_approx hL ξ hKne hK hε
  set G : Finset H := insert v₀ G₀
  set V : Submodule ℝ H := Submodule.span ℝ (G : Set H)
  have hv₀V : v₀ ∈ V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self v₀ G₀))
  have hV_nt : Nontrivial V :=
    ⟨⟨0, V.zero_mem⟩, ⟨v₀, hv₀V⟩, fun h ↦ hv₀ (congrArg Subtype.val h).symm⟩
  have hξV : ∀ n, ξ n ∈ V := fun n ↦
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem (hξG₀ n)))
  have hKV : ∀ x ∈ K, Metric.infDist x (V : Set H) ≤ α := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := hKG₀ x hx
    exact (Metric.infDist_le_dist_of_mem
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem hz)))).trans hxz
  exact ⟨Module.finrank ℝ V, Module.finrank_pos, V, inferInstance, rfl,
    exists_net_discretizedDual_approx_on_subspace hL ρ ξ hKne hK V hξV hKV hLα hε⟩

end Papers.arxiv_2605_08559
