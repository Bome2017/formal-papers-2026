module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai
   Zhang, "Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from
   Algorithmic Perspective", arXiv:2605.26599 (v1), https://arxiv.org/abs/2605.26599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.BlockedDot
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2605_26599.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Delta Reconstruction, Selected-Row Rounding, and WPROD Chains (`arXiv:2605.26599v1`)

Formalization of compact denominator-shift reconstruction, selected-row matrix-product rounding
bounds, and multiplicative perturbation bounds for secular-vector factor chains in Ruiyi Zhan,
Dajun Huang, Lu Shi, and Shaoshuai Zhang, *"Reducing Internal State in Eigenvalue-Only
Divide-and-Conquer Tridiagonal Eigensolvers"* (arXiv listing title: *"Revisiting Eigenvalue-Only
Divide-and-Conquer Tridiagonal Eigensolver from Algorithmic Perspective"*), `arXiv:2605.26599v1`,
proved under standard Lean axioms:

1. **Compact delta reconstruction**:
   - Exact denominator shift `exactDelta D D_org τ i = D_i - D_org - τ` and set/list compact
     reconstructions `reconstructDelta` and `reconstructDeltaList`, with exact arithmetic recovery
     (`compact_delta_correctness`, `compact_delta_list_correctness`).
   - Pointwise-to-Euclidean vector error bound `‖Δ_hat - Δ‖₂ ≤ √n · η`
     (`pointwise_delta_error_to_l2`).
   - Two-subtraction far-entry absolute rounding bounds (`far_entry_abs_rounding_bound`,
     `far_entry_abs_rounding_bound_of_floatRound`) and separation-conditioned relative rounding
     bound (`far_entry_rel_rounding_bound`).
2. **Selected-row rounding error**:
   - Dot-product forward error model `DotProductErrorModel`, sequential error constant bound
     `seq_gamma_bound`, and instantiation via `FloatingPoint.flDot`
     (`seq_flDot_satisfies_error_model`).
   - Frobenius norm error bounds `selected_row_frobenius_bound` and
     `selected_row_dot_product_bound` for selected-row updates `Y = Q_σ S`.
3. **WPROD product chains**:
   - Multiplicative perturbation identity `wprod_perturbed_eq`, relative error bound
     `wprod_abs_theta_le`, and simplification `gammaPM_eq_of_le_one` on `0 ≤ u ≤ 1`.

## Main declarations

- `Papers.arxiv_2605_26599.exactDelta`, `Papers.arxiv_2605_26599.reconstructDelta`,
  `Papers.arxiv_2605_26599.compact_delta_correctness`,
  `Papers.arxiv_2605_26599.reconstructDeltaList`,
  `Papers.arxiv_2605_26599.compact_delta_list_correctness`.
- `Papers.arxiv_2605_26599.pointwise_delta_error_to_l2`,
  `Papers.arxiv_2605_26599.far_entry_abs_rounding_bound`,
  `Papers.arxiv_2605_26599.far_entry_abs_rounding_bound_of_floatRound`,
  `Papers.arxiv_2605_26599.far_entry_rel_rounding_bound`.
- `Papers.arxiv_2605_26599.DotProductErrorModel`,
  `Papers.arxiv_2605_26599.seq_gamma_bound`,
  `Papers.arxiv_2605_26599.seq_flDot_satisfies_error_model`,
  `Papers.arxiv_2605_26599.selected_row_frobenius_bound`,
  `Papers.arxiv_2605_26599.selected_row_dot_product_bound`.
- `Papers.arxiv_2605_26599.wprod_perturbed_eq`,
  `Papers.arxiv_2605_26599.wprod_abs_theta_le`,
  `Papers.arxiv_2605_26599.gammaPM_eq_of_le_one`.

## Source correspondence

- `sections/appendix-proof.tex` lines 60–126 (Appendix C: Compact Delta Reconstruction):
  `exactDelta`, `reconstructDelta`, `compact_delta_correctness`, `reconstructDeltaList`,
  `compact_delta_list_correctness`, `pointwise_delta_error_to_l2`,
  `far_entry_abs_rounding_bound`, `far_entry_abs_rounding_bound_of_floatRound`,
  `far_entry_rel_rounding_bound`.
- `sections/appendix-proof.tex` lines 127–172 (Appendix D: Selected-Row Rounding Error):
  `DotProductErrorModel`, `seq_gamma_bound`, `seq_flDot_satisfies_error_model`,
  `selected_row_frobenius_bound`, `selected_row_dot_product_bound`.
- `sections/appendix-proof.tex` lines 173–197 (Appendix E: WPROD Product Chains):
  `wprod_perturbed_eq`, `wprod_abs_theta_le`, `gammaPM_eq_of_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26599

/-! ### Compact delta reconstruction and far-entry rounding bounds -/

section CompactDeltaSection

/-- Exact denominator shift `Δ_i = D_i - D_org - τ` for a secular root `λ = D_org + τ`. -/
def exactDelta {n : ℕ} (D : Fin n → ℝ) (D_org τ : ℝ) (i : Fin n) : ℝ :=
  D i - D_org - τ

/-- Unapplied definitional expansion of `exactDelta`. -/
theorem exactDelta_def {n : ℕ} (D : Fin n → ℝ) (D_org τ : ℝ) :
    exactDelta D D_org τ = fun i ↦ D i - D_org - τ := by rfl

/-- Coordinate evaluation of `exactDelta`. -/
@[simp, grind =] theorem exactDelta_apply {n : ℕ} (D : Fin n → ℝ) (D_org τ : ℝ) (i : Fin n) :
    exactDelta D D_org τ i = D i - D_org - τ := by rfl

/-- Reconstructs the denominator shift vector from a `CompactDelta` representation by reading
cached near-pole entries on `cd.nearSet` and evaluating `D_i - D_org - τ` off `cd.nearSet`. -/
def reconstructDelta {n : ℕ} (cd : CompactDelta n) (i : Fin n) : ℝ :=
  if i ∈ cd.nearSet then cd.nearCache i else cd.poles i - cd.origin - cd.offset

/-- Unapplied definitional expansion of `reconstructDelta`. -/
theorem reconstructDelta_def {n : ℕ} (cd : CompactDelta n) :
    reconstructDelta cd =
      fun i ↦ if i ∈ cd.nearSet then cd.nearCache i else cd.poles i - cd.origin - cd.offset := by
  rfl

/-- Coordinate evaluation of `reconstructDelta`. -/
@[simp, grind =] theorem reconstructDelta_apply {n : ℕ} (cd : CompactDelta n) (i : Fin n) :
    reconstructDelta cd i =
      if i ∈ cd.nearSet then cd.nearCache i else cd.poles i - cd.origin - cd.offset := by rfl

/-- If cached near entries equal the exact shifts `Δ_i`, then `reconstructDelta cd` recovers the
exact shift vector `Δ` at every coordinate. -/
theorem compact_delta_correctness {n : ℕ} (cd : CompactDelta n)
    (hnear : ∀ i ∈ cd.nearSet, cd.nearCache i = exactDelta cd.poles cd.origin cd.offset i) :
    reconstructDelta cd = exactDelta cd.poles cd.origin cd.offset := by
  ext i
  rw [reconstructDelta_apply]
  split_ifs with hi
  · exact hnear i hi
  · simp [exactDelta_apply]

/-- Reconstructs the denominator shift vector from an index-list representation
`CompactDeltaList n m` by looking up `i` in `cd.nearIndices` and falling back to
`D_i - D_org - τ` when absent. -/
def reconstructDeltaList {n m : ℕ} (cd : CompactDeltaList n m) (i : Fin n) : ℝ :=
  match (List.finRange m).find? (fun k ↦ cd.nearIndices k == i) with
  | some k => cd.nearValues k
  | none => cd.poles i - cd.origin - cd.offset

/-- Unapplied definitional expansion of `reconstructDeltaList`. -/
theorem reconstructDeltaList_def {n m : ℕ} (cd : CompactDeltaList n m) :
    reconstructDeltaList cd = fun i ↦
      match (List.finRange m).find? (fun k ↦ cd.nearIndices k == i) with
      | some k => cd.nearValues k
      | none => cd.poles i - cd.origin - cd.offset := by rfl

/-- Coordinate evaluation of `reconstructDeltaList`. -/
@[simp, grind =] theorem reconstructDeltaList_apply {n m : ℕ} (cd : CompactDeltaList n m)
    (i : Fin n) :
    reconstructDeltaList cd i =
      match (List.finRange m).find? (fun k ↦ cd.nearIndices k == i) with
      | some k => cd.nearValues k
      | none => cd.poles i - cd.origin - cd.offset := by rfl

/-- Whenever every cached entry `cd.nearValues k` equals the exact shift at `cd.nearIndices k`,
`reconstructDeltaList cd` returns the exact shift vector everywhere. -/
theorem compact_delta_list_correctness {n m : ℕ} (cd : CompactDeltaList n m)
    (hnear : ∀ k : Fin m,
      cd.nearValues k = exactDelta cd.poles cd.origin cd.offset (cd.nearIndices k)) :
    reconstructDeltaList cd = exactDelta cd.poles cd.origin cd.offset := by
  ext i
  rw [reconstructDeltaList_apply]
  cases hfind : (List.finRange m).find? (fun k ↦ cd.nearIndices k == i) with
  | none => simp [exactDelta_apply]
  | some k =>
      have hpred : (cd.nearIndices k == i) = true :=
        List.find?_some (p := fun k ↦ cd.nearIndices k == i) hfind
      have hik : cd.nearIndices k = i := beq_iff_eq.mp hpred
      dsimp only
      rw [hnear k, hik]

/-- Pointwise denominator-shift error to Euclidean vector error: if `|Δ_hat i - Δ i| ≤ η` for
every coordinate `i`, then `‖Δ_hat - Δ‖₂ ≤ √n · η`. -/
theorem pointwise_delta_error_to_l2 {n : ℕ} (Δ_hat Δ : Fin n → ℝ) (η : ℝ)
    (hpt : ∀ i : Fin n, |Δ_hat i - Δ i| ≤ η) :
    ‖WithLp.toLp 2 (Δ_hat - Δ)‖ ≤ Real.sqrt (n : ℝ) * η := by
  cases n with
  | zero =>
      simp [EuclideanSpace.norm_eq]
  | succ m =>
      have hη : 0 ≤ η := le_trans (abs_nonneg _) (hpt 0)
      rw [EuclideanSpace.norm_eq]
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      have hsum : ∑ i : Fin (m + 1), (Δ_hat i - Δ i) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * η ^ 2 := by
        calc ∑ i : Fin (m + 1), (Δ_hat i - Δ i) ^ 2
            = ∑ i : Fin (m + 1), |Δ_hat i - Δ i| ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq_abs]
          _ ≤ ∑ _ : Fin (m + 1), η ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact sq_le_sq' (by linarith [abs_nonneg (Δ_hat i - Δ i), hpt i]) (hpt i)
          _ = ((m + 1 : ℕ) : ℝ) * η ^ 2 := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hrhs_sq : (Real.sqrt ((m + 1 : ℕ) : ℝ) * η) ^ 2 = ((m + 1 : ℕ) : ℝ) * η ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [hrhs_sq]
      exact hsum

private theorem far_entry_abs_of_two_rounds
    (D_i D_org τ D_hat_i D_hat_org τ_hat s₁ s₂ u η_D η_τ : ℝ)
    (hs₁ : FloatingPoint.IsFloatRound u (D_hat_i - D_hat_org) s₁)
    (hs₂ : FloatingPoint.IsFloatRound u (s₁ - τ_hat) s₂)
    (hDi : |D_hat_i - D_i| ≤ η_D) (hDorg : |D_hat_org - D_org| ≤ η_D)
    (hτ : |τ_hat - τ| ≤ η_τ) :
    |s₂ - (D_i - D_org - τ)| ≤
      u * |D_hat_i - D_hat_org| + u * |s₁ - τ_hat| + 2 * η_D + η_τ := by
  set a : ℝ := D_hat_i - D_hat_org
  set b : ℝ := s₁ - τ_hat
  have hb_exact : |b - (D_i - D_org - τ)| ≤ u * |a| + 2 * η_D + η_τ := by
    have hsplit : b - (D_i - D_org - τ) =
        (s₁ - a) + ((D_hat_i - D_i) - (D_hat_org - D_org) - (τ_hat - τ)) := by
      simp only [b, a]; ring
    have h2 : |(D_hat_i - D_i) - (D_hat_org - D_org) - (τ_hat - τ)| ≤ 2 * η_D + η_τ := by
      calc |(D_hat_i - D_i) - (D_hat_org - D_org) - (τ_hat - τ)|
          ≤ |(D_hat_i - D_i) - (D_hat_org - D_org)| + |τ_hat - τ| := abs_sub _ _
        _ ≤ (|D_hat_i - D_i| + |D_hat_org - D_org|) + |τ_hat - τ| := by
            gcongr; exact abs_sub _ _
        _ ≤ (η_D + η_D) + η_τ := by gcongr
        _ = 2 * η_D + η_τ := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hs₁.abs_sub_le h2).trans_eq (by ring))
  exact (abs_sub_le s₂ b _).trans ((add_le_add hs₂.abs_sub_le hb_exact).trans_eq (by ring))

/-- Far-entry absolute rounding bound for any floating-point subtraction operator `flSubOp`
satisfying `FloatingPoint.IsFloatRound u (x - y) (flSubOp x y)`. -/
theorem far_entry_abs_rounding_bound_of_floatRound
    (flSubOp : ℝ → ℝ → ℝ) (D_i D_org τ D_hat_i D_hat_org τ_hat u η_D η_τ : ℝ)
    (hfl : ∀ x y : ℝ, FloatingPoint.IsFloatRound u (x - y) (flSubOp x y))
    (hDi : |D_hat_i - D_i| ≤ η_D) (hDorg : |D_hat_org - D_org| ≤ η_D)
    (hτ : |τ_hat - τ| ≤ η_τ) :
    |flSubOp (flSubOp D_hat_i D_hat_org) τ_hat - (D_i - D_org - τ)| ≤
      u * |D_hat_i - D_hat_org| +
        u * |flSubOp D_hat_i D_hat_org - τ_hat| +
        2 * η_D + η_τ := by
  exact far_entry_abs_of_two_rounds D_i D_org τ D_hat_i D_hat_org τ_hat
    (flSubOp D_hat_i D_hat_org) (flSubOp (flSubOp D_hat_i D_hat_org) τ_hat) u η_D η_τ
    (hfl D_hat_i D_hat_org) (hfl (flSubOp D_hat_i D_hat_org) τ_hat) hDi hDorg hτ

/-- Far-entry absolute rounding bound: under two rounded subtractions
`Δ_hat_i = flSub (flSub D_hat_i D_hat_org δ₁) τ_hat δ₂` with `|δ₁| ≤ u`, `|δ₂| ≤ u` and input
errors `|D_hat_i - D_i| ≤ η_D`, `|D_hat_org - D_org| ≤ η_D`, `|τ_hat - τ| ≤ η_τ`,
`|Δ_hat_i - (D_i - D_org - τ)| ≤ u |D_hat_i - D_hat_org| +
u |flSub D_hat_i D_hat_org δ₁ - τ_hat| + 2 η_D + η_τ`. -/
theorem far_entry_abs_rounding_bound
    (D_i D_org τ D_hat_i D_hat_org τ_hat δ₁ δ₂ u η_D η_τ : ℝ)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u)
    (hDi : |D_hat_i - D_i| ≤ η_D) (hDorg : |D_hat_org - D_org| ≤ η_D)
    (hτ : |τ_hat - τ| ≤ η_τ) :
    |FloatingPoint.flSub (FloatingPoint.flSub D_hat_i D_hat_org δ₁) τ_hat δ₂ -
        (D_i - D_org - τ)| ≤
      u * |D_hat_i - D_hat_org| +
        u * |FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ_hat| +
        2 * η_D + η_τ := by
  exact far_entry_abs_of_two_rounds D_i D_org τ D_hat_i D_hat_org τ_hat
    (FloatingPoint.flSub D_hat_i D_hat_org δ₁)
    (FloatingPoint.flSub (FloatingPoint.flSub D_hat_i D_hat_org δ₁) τ_hat δ₂) u η_D η_τ
    (FloatingPoint.isFloatRound_flSub hδ₁) (FloatingPoint.isFloatRound_flSub hδ₂) hDi hDorg hτ

/-- Far-entry relative rounding bound under the pole-separation condition
`α (|D_i - D_org| + |τ|) ≤ |D_i - D_org - τ|` (`0 < α`). -/
theorem far_entry_rel_rounding_bound
    (D_i D_org τ D_hat_i D_hat_org τ_hat δ₁ δ₂ u η_D η_τ α : ℝ)
    (hu : 0 ≤ u) (hα : 0 < α)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u)
    (hDi : |D_hat_i - D_i| ≤ η_D) (hDorg : |D_hat_org - D_org| ≤ η_D)
    (hτ : |τ_hat - τ| ≤ η_τ)
    (hΔ_ne : D_i - D_org - τ ≠ 0)
    (hsep : α * (|D_i - D_org| + |τ|) ≤ |D_i - D_org - τ|) :
    |FloatingPoint.flSub (FloatingPoint.flSub D_hat_i D_hat_org δ₁) τ_hat δ₂ -
        (D_i - D_org - τ)| / |D_i - D_org - τ| ≤
      u * (2 + u) / α + (1 + u) ^ 2 * (2 * η_D + η_τ) / |D_i - D_org - τ| := by
  have habs := far_entry_abs_rounding_bound
    D_i D_org τ D_hat_i D_hat_org τ_hat δ₁ δ₂ u η_D η_τ hδ₁ hδ₂ hDi hDorg hτ
  have hητ : 0 ≤ η_τ := le_trans (abs_nonneg _) hτ
  have ha : |D_hat_i - D_hat_org| ≤ |D_i - D_org| + 2 * η_D := by
    have hid : D_hat_i - D_hat_org =
        (D_i - D_org) + ((D_hat_i - D_i) - (D_hat_org - D_org)) := by
      ring
    calc |D_hat_i - D_hat_org|
        ≤ |D_i - D_org| + |(D_hat_i - D_i) - (D_hat_org - D_org)| := by
            rw [hid]; exact abs_add_le _ _
      _ ≤ |D_i - D_org| + (|D_hat_i - D_i| + |D_hat_org - D_org|) := by
            gcongr; exact abs_sub _ _
      _ ≤ |D_i - D_org| + (η_D + η_D) := by gcongr
      _ = |D_i - D_org| + 2 * η_D := by ring
  have hfl : |FloatingPoint.flSub D_hat_i D_hat_org δ₁| ≤
      (1 + u) * (|D_i - D_org| + 2 * η_D) := by
    calc |FloatingPoint.flSub D_hat_i D_hat_org δ₁|
        ≤ (1 + u) * |D_hat_i - D_hat_org| :=
          (FloatingPoint.isFloatRound_flSub hδ₁).abs_le
      _ ≤ (1 + u) * (|D_i - D_org| + 2 * η_D) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
  have hb : |FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ_hat| ≤
      (1 + u) * (|D_i - D_org| + 2 * η_D) + |τ| + η_τ := by
    have hid : FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ_hat =
        FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ - (τ_hat - τ) := by ring
    calc |FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ_hat|
        ≤ |FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ| + |τ_hat - τ| := by
            rw [hid]; exact abs_sub _ _
      _ ≤ (|FloatingPoint.flSub D_hat_i D_hat_org δ₁| + |τ|) + |τ_hat - τ| := by
            gcongr; exact abs_sub _ _
      _ ≤ ((1 + u) * (|D_i - D_org| + 2 * η_D) + |τ|) + η_τ := by gcongr
      _ = (1 + u) * (|D_i - D_org| + 2 * η_D) + |τ| + η_τ := by ring
  have hnum : |FloatingPoint.flSub (FloatingPoint.flSub D_hat_i D_hat_org δ₁) τ_hat δ₂ -
      (D_i - D_org - τ)| ≤
      u * (2 + u) / α * |D_i - D_org - τ| + (1 + u) ^ 2 * (2 * η_D + η_τ) := by
    have h1 : u * |D_hat_i - D_hat_org| ≤ u * (|D_i - D_org| + 2 * η_D) :=
      mul_le_mul_of_nonneg_left ha hu
    have h2 : u * |FloatingPoint.flSub D_hat_i D_hat_org δ₁ - τ_hat| ≤
        u * ((1 + u) * (|D_i - D_org| + 2 * η_D) + |τ| + η_τ) :=
      mul_le_mul_of_nonneg_left hb hu
    have htau : u * |τ| ≤ u * (2 + u) * |τ| := by
      have hu2 : u ≤ u * (2 + u) := by nlinarith
      exact mul_le_mul_of_nonneg_right hu2 (abs_nonneg τ)
    have hsep' : |D_i - D_org| + |τ| ≤ |D_i - D_org - τ| / α := (le_div_iff₀' hα).mpr hsep
    have hu2_nonneg : 0 ≤ u * (2 + u) := by positivity
    have hcomb : u * (2 + u) * (|D_i - D_org| + |τ|) ≤
        u * (2 + u) / α * |D_i - D_org - τ| := by
      calc u * (2 + u) * (|D_i - D_org| + |τ|)
          ≤ u * (2 + u) * (|D_i - D_org - τ| / α) :=
            mul_le_mul_of_nonneg_left hsep' hu2_nonneg
        _ = u * (2 + u) / α * |D_i - D_org - τ| := by ring
    have hexpand : u * (|D_i - D_org| + 2 * η_D) +
        u * ((1 + u) * (|D_i - D_org| + 2 * η_D) + |τ| + η_τ) + 2 * η_D + η_τ =
        u * (2 + u) * |D_i - D_org| + u * |τ| +
          (1 + u) ^ 2 * (2 * η_D + η_τ) - u * (1 + u) * η_τ := by
      ring
    have hu_eta : 0 ≤ u * (1 + u) * η_τ := by positivity
    nlinarith
  have hΔ_pos : 0 < |D_i - D_org - τ| := abs_pos.mpr hΔ_ne
  rw [div_le_iff₀ hΔ_pos]
  calc |FloatingPoint.flSub (FloatingPoint.flSub D_hat_i D_hat_org δ₁) τ_hat δ₂ -
          (D_i - D_org - τ)|
      ≤ u * (2 + u) / α * |D_i - D_org - τ| + (1 + u) ^ 2 * (2 * η_D + η_τ) := hnum
    _ = (u * (2 + u) / α + (1 + u) ^ 2 * (2 * η_D + η_τ) / |D_i - D_org - τ|) *
          |D_i - D_org - τ| := by
        field_simp

end CompactDeltaSection

/-! ### Selected-row rounding error and dot-product forward error model -/

section SelectedRowRounding

/-- Dot-product forward rounding error model:
`|flDot(x, y) - ∑ t, x_t y_t| ≤ γ ∑ t, |x_t y_t|`. -/
def DotProductErrorModel (k : ℕ) (γ : ℝ) (flDotOp : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin k → ℝ, |flDotOp x y - ∑ t : Fin k, x t * y t| ≤ γ * ∑ t : Fin k, |x t * y t|

/-- Definitional equality for `DotProductErrorModel`. -/
theorem dotProductErrorModel_def (k : ℕ) (γ : ℝ)
    (flDotOp : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) :
    DotProductErrorModel k γ flDotOp =
      (∀ x y : Fin k → ℝ,
        |flDotOp x y - ∑ t : Fin k, x t * y t| ≤ γ * ∑ t : Fin k, |x t * y t|) := by rfl

/-- Logical characterization of `DotProductErrorModel`. -/
@[simp, grind =] theorem dotProductErrorModel_iff (k : ℕ) (γ : ℝ)
    (flDotOp : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) :
    DotProductErrorModel k γ flDotOp ↔
      ∀ x y : Fin k → ℝ,
        |flDotOp x y - ∑ t : Fin k, x t * y t| ≤ γ * ∑ t : Fin k, |x t * y t| := by rfl

/-- Sequential rounding constant bound: whenever `0 ≤ u` and `(k : ℝ) * u < 1`,
`(1 + u)^k - 1 ≤ FloatingPoint.gamma k u` and `FloatingPoint.gamma k u = k u / (1 - k u)`. -/
theorem seq_gamma_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    (1 + u) ^ k - 1 ≤ FloatingPoint.gamma k u ∧
      FloatingPoint.gamma k u = (k : ℝ) * u / (1 - (k : ℝ) * u) :=
  ⟨FloatingPoint.one_add_pow_sub_one_le_gamma hu hku, FloatingPoint.gamma_def k u⟩

/-- Sequential floating-point summation (`FloatingPoint.flDot`) satisfies `DotProductErrorModel`
with `(1 + u)^k - 1` for all `0 ≤ u`, and with `FloatingPoint.gamma k u = k u / (1 - k u)` whenever
`(k : ℝ) * u < 1`. -/
theorem seq_flDot_satisfies_error_model {k : ℕ} (δ η : Fin k → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ t, |δ t| ≤ u) (hη : ∀ t, |η t| ≤ u) :
    DotProductErrorModel k ((1 + u) ^ k - 1) (fun x y ↦ FloatingPoint.flDot x y δ η) ∧
      ((k : ℝ) * u < 1 →
        DotProductErrorModel k (FloatingPoint.gamma k u)
          (fun x y ↦ FloatingPoint.flDot x y δ η)) := by
  have h1 : DotProductErrorModel k ((1 + u) ^ k - 1)
      (fun x y ↦ FloatingPoint.flDot x y δ η) := by
    rw [dotProductErrorModel_iff]
    intro x y
    rw [abs_sub_comm]
    simpa [abs_mul] using FloatingPoint.abs_dot_sub_flDot_le_mul x y δ η hu hδ hη
  refine ⟨h1, fun hku ↦ ?_⟩
  rw [dotProductErrorModel_iff]
  intro x y
  have hsum_nonneg : 0 ≤ ∑ t : Fin k, |x t * y t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact le_trans (dotProductErrorModel_iff _ _ _ |>.mp h1 x y)
    (mul_le_mul_of_nonneg_right (seq_gamma_bound k hu hku).1 hsum_nonneg)

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- Selected-row update Frobenius error bound: for `Y = Q_σ * S` with
`Q : Matrix (Fin m) (Fin k) ℝ`, `σ : Fin r → Fin m`, and `S : Matrix (Fin k) (Fin ℓ) ℝ`, if every
entry of `Y_hat` satisfies `|Y_hat i j - (Q_hat_σ * S_hat) i j| ≤ η_round` and
`|(Q_hat_σ * S_hat) i j - Y i j| ≤ η_input`, then
`‖Y_hat - Y‖_F ≤ √(r ℓ) (η_round + η_input)`. -/
theorem selected_row_frobenius_bound {m k r ℓ : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (σ : Fin r → Fin m) (S : Matrix (Fin k) (Fin ℓ) ℝ)
    (Y_hat : Matrix (Fin r) (Fin ℓ) ℝ) (Q_hat_σ : Matrix (Fin r) (Fin k) ℝ)
    (S_hat : Matrix (Fin k) (Fin ℓ) ℝ) (η_round η_input : ℝ)
    (hround : ∀ i j, |Y_hat i j - (Q_hat_σ * S_hat) i j| ≤ η_round)
    (hinput : ∀ i j, |(Q_hat_σ * S_hat) i j - (rowSelect Q σ * S) i j| ≤ η_input) :
    ‖Y_hat - rowSelect Q σ * S‖ ≤
      Real.sqrt ((r * ℓ : ℕ) : ℝ) * (η_round + η_input) := by
  set Y : Matrix (Fin r) (Fin ℓ) ℝ := rowSelect Q σ * S
  cases r with
  | zero =>
      have hzero : Y_hat - Y = 0 := by ext i; exact Fin.elim0 i
      rw [hzero, norm_zero]
      simp
  | succ r' =>
      cases ℓ with
      | zero =>
          have hzero : Y_hat - Y = 0 := by ext i j; exact Fin.elim0 j
          rw [hzero, norm_zero]
          simp
      | succ ℓ' =>
          have hpt : ∀ i j, |Y_hat i j - Y i j| ≤ η_round + η_input := fun i j ↦
            le_trans (abs_sub_le _ ((Q_hat_σ * S_hat) i j) _)
              (add_le_add (hround i j) (hinput i j))
          have hnonneg : 0 ≤ η_round + η_input := le_trans (abs_nonneg _) (hpt 0 0)
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          simp only [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two]
          have hsum : ∑ i : Fin (r' + 1), ∑ j : Fin (ℓ' + 1), |Y_hat i j - Y i j| ^ 2 ≤
              (((r' + 1) * (ℓ' + 1) : ℕ) : ℝ) * (η_round + η_input) ^ 2 := by
            calc ∑ i : Fin (r' + 1), ∑ j : Fin (ℓ' + 1), |Y_hat i j - Y i j| ^ 2
                ≤ ∑ _ : Fin (r' + 1), ∑ _ : Fin (ℓ' + 1), (η_round + η_input) ^ 2 := by
                    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                    exact sq_le_sq' (by linarith [abs_nonneg (Y_hat i j - Y i j), hpt i j])
                      (hpt i j)
              _ = (((r' + 1) * (ℓ' + 1) : ℕ) : ℝ) * (η_round + η_input) ^ 2 := by
                    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]
                    ring
          have hrhs_sq :
              (Real.sqrt (((r' + 1) * (ℓ' + 1) : ℕ) : ℝ) * (η_round + η_input)) ^ 2 =
                (((r' + 1) * (ℓ' + 1) : ℕ) : ℝ) * (η_round + η_input) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [hrhs_sq]
          exact hsum

/-- Selected-row update Frobenius error bound instantiated with a dot-product error model
(`η_round = γ_k * M_abs`). -/
theorem selected_row_dot_product_bound {m k r ℓ : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (σ : Fin r → Fin m) (S : Matrix (Fin k) (Fin ℓ) ℝ)
    (Q_hat_σ : Matrix (Fin r) (Fin k) ℝ) (S_hat : Matrix (Fin k) (Fin ℓ) ℝ)
    (flDotOp : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) (γ_k M_abs η_input : ℝ)
    (hγ : 0 ≤ γ_k)
    (hmodel : DotProductErrorModel k γ_k flDotOp)
    (hMabs : ∀ i j, ∑ t : Fin k, |Q_hat_σ i t * S_hat t j| ≤ M_abs)
    (hinput : ∀ i j, |(Q_hat_σ * S_hat) i j - (rowSelect Q σ * S) i j| ≤ η_input) :
    ‖Matrix.of (fun i j ↦ flDotOp (Q_hat_σ i) (fun t ↦ S_hat t j)) -
        rowSelect Q σ * S‖ ≤
      Real.sqrt ((r * ℓ : ℕ) : ℝ) * (γ_k * M_abs + η_input) := by
  refine selected_row_frobenius_bound Q σ S
    (Matrix.of fun i j ↦ flDotOp (Q_hat_σ i) (fun t ↦ S_hat t j))
    Q_hat_σ S_hat (γ_k * M_abs) η_input ?_ hinput
  intro i j
  rw [Matrix.of_apply, Matrix.mul_apply]
  exact le_trans (dotProductErrorModel_iff _ _ _ |>.mp hmodel (Q_hat_σ i) (fun t ↦ S_hat t j))
    (mul_le_mul_of_nonneg_left (hMabs i j) hγ)

end FrobeniusNorm

end SelectedRowRounding

/-! ### WPROD product chains -/

section WprodSection

/-- Multiplicative factor-chain perturbation identity: if `f_hat i = f i * (1 + δ i)` for each
`i : Fin m`, then `W₀ * ∏ i, f_hat i = (W₀ * ∏ i, f i) * (1 + θ)` where
`θ = ∏ i, (1 + δ i) - 1`. -/
theorem wprod_perturbed_eq {m : ℕ} (W₀ : ℝ) (f f_hat δ : Fin m → ℝ)
    (hf : ∀ i : Fin m, f_hat i = f i * (1 + δ i)) :
    W₀ * ∏ i : Fin m, f_hat i =
      (W₀ * ∏ i : Fin m, f i) * (1 + (∏ i : Fin m, (1 + δ i) - 1)) := by
  have hprod : ∏ i : Fin m, f_hat i = (∏ i : Fin m, f i) * ∏ i : Fin m, (1 + δ i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hf i
  rw [hprod]
  ring

private theorem two_le_one_sub_pow_add_one_add_pow (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 ≤ (1 - u) ^ m + (1 + u) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
      have hpow : (1 - u) ^ k ≤ (1 + u) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hdiff : (1 - u) ^ (k + 1) + (1 + u) ^ (k + 1) =
          ((1 - u) ^ k + (1 + u) ^ k) + u * ((1 + u) ^ k - (1 - u) ^ k) := by
        ring
      have hterm : 0 ≤ u * ((1 + u) ^ k - (1 - u) ^ k) :=
        mul_nonneg hu0 (sub_nonneg.mpr hpow)
      linarith

/-- Relative factor-chain perturbation bound: if `0 ≤ u` and `|δ i| ≤ u` for all `i : Fin m`,
then `|∏ i, (1 + δ i) - 1| ≤ Γ_m^±(u) = max{(1 + u)^m - 1, 1 - (1 - u)^m}`. -/
theorem wprod_abs_theta_le {m : ℕ} (δ : Fin m → ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (hδ : ∀ i : Fin m, |δ i| ≤ u) :
    |∏ i : Fin m, (1 + δ i) - 1| ≤ gammaPM m u := by
  rw [gammaPM_def]
  have hupper := FloatingPoint.abs_prod_one_add_sub_one_le Finset.univ δ hu0
    (fun i _ ↦ hδ i)
  simp only [Finset.card_univ, Fintype.card_fin] at hupper
  exact le_trans hupper (le_max_left _ _)

/-- On `0 ≤ u ≤ 1`, `1 - (1 - u)^m ≤ (1 + u)^m - 1`, so `Γ_m^±(u) = (1 + u)^m - 1`. -/
theorem gammaPM_eq_of_le_one (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gammaPM m u = (1 + u) ^ m - 1 := by
  rw [gammaPM_def, max_eq_left_iff]
  linarith [two_le_one_sub_pow_add_one_add_pow m hu0 hu1]

end WprodSection

end Papers.arxiv_2605_26599
