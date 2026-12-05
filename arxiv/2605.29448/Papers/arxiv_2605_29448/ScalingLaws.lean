module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2605_29448.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Scaling Laws are Submodular

Formalization of Section 2 and Appendix D of *How Much Is a Dataset Worth? Scaling Laws, the
Vendi Score, and Matrix Spectral Functions* (`arXiv:2605.29448v2`), proved unconditionally under
standard Lean axioms.

## Main declarations

- Concave-of-cardinality and supermodular loss bridges:
  `isSubmodular_comp_card_of_concaveOn`, `isSubmodular_const_sub_comp_card_of_convexOn`,
  `marginalReturn_antitone_of_concaveOn_Ioi`, `submodular_comp_card_of_concaveOn_Ioi`,
  `supermodular_of_neg_isSubmodular`, `supermodular_comp_card_of_convexOn`,
  `supermodular_comp_card_of_convexOn_Ioi`, `isSubmodular_inter_const`.
- Chinchilla scaling law:
  `chinchillaLoss`, `chinchillaValue`, `chinchillaValueShifted`,
  `chinchilla_concaveOn_Ioi`, `chinchillaValue_marginalReturn_antitone`,
  `chinchillaValue_submodular_of_nonempty_inter`, `chinchillaValueShifted_isSubmodular`,
  `chinchillaValue_zero_submodular_of_nonempty_inter`, `chinchillaValueShifted_zero_isSubmodular`.
- Cluster-based scaling law:
  `clusterLoss`, `clusterValue`, `clusterValue_isSubmodular`, `clusterValue_mono`,
  `clusterValue_marginalReturn_antitone_of_nonempty`,
  `clusterValue_submodular_of_nonempty_inter`.
- Epoch-based scaling law:
  `epochExponent`, `epochLossHat`, `epochScalingValue`, `epochScalingValueShifted`,
  `epochLossHat_eq_of_eq_mul`, `continuousOn_epochLossHat`,
  `hasDerivAt_epochLossHat_of_mem_Ioo`, `hasDerivAt_deriv_epochLossHat_of_mem_Ioo`,
  `epochLossHat_leftSlope_lt_rightSlope`, `convexOn_epochLossHat`, `antitoneOn_epochLossHat`,
  `epochScalingValue_mono_of_nonempty`, `epochScalingValue_marginalReturn_antitone`,
  `epochScalingValue_submodular_of_nonempty_inter`, `epochScalingValueShifted_isSubmodular`.

## Source correspondence

- Section 2 and Appendix D:
  - General cardinality concavity and supermodular losses (Appendix D).
  - Chinchilla scaling law (`\label{lem:chinchilla-submodular}`, Section 2 and Appendix D),
    including the negative log perplexity / cross-entropy loss instance (`c' = 0`,
    `neurips_2026_flat.tex` L630–633), specialized in
    `chinchillaValue_zero_submodular_of_nonempty_inter` and
    `chinchillaValueShifted_zero_isSubmodular`.
  - Cluster scaling law (`\label{cor:cluster-scaling-submodular}`, Section 2 and Appendix D),
    summed over `k ∈ K` (`neurips_2026_flat.tex` L664) in `clusterLoss` and `clusterValue`.
  - Epoch scaling law (`\label{thm:epoch-scaling-submodular}`, Section 2 and Appendix D).

## Domain note on `d = 0`

For unshifted power-law losses (`chinchillaLoss`, `clusterValue` with `c k = 0`, and
`epochLossHat`), the mathematical loss diverges to `+∞` as `d → 0+` (matching the source
paper's extended-real formulation and discussion of `d_min > 0` in Appendix D), whereas Lean's
totalized `0 ^ (-β) = 0`. Accordingly, the unshifted value functions are proved submodular and
monotone on nonempty sets / nonempty intersections, while positive-pseudocount shifts
(`c₀ > 0` or `c k > 0`) give full `TauCeti.IsSubmodular` and `Monotone` on all `Finset E`.
-/

public section

noncomputable section

open Set Real Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2605_29448

/-! ### Concave-of-Cardinality and Supermodular Loss Bridge -/

section ConcaveOfCardinality

private lemma concaveOn_unitStep_anti {s : Set ℝ} {ϕ : ℝ → ℝ} (hϕ : ConcaveOn ℝ s ϕ)
    {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ s) (hy : y + 1 ∈ s) :
    ϕ (y + 1) - ϕ y ≤ ϕ (x + 1) - ϕ x := by
  let w : ℝ := y - x
  have hden : 0 < w + 1 := by linarith [sub_nonneg.mpr hxy]
  let a : ℝ := w / (w + 1)
  let b : ℝ := 1 / (w + 1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy) hden.le
  have hb : 0 ≤ b := div_nonneg zero_le_one hden.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']
  have hba : b + a = 1 := by linarith
  have hx1 : a • x + b • (y + 1) = x + 1 := by
    simp only [smul_eq_mul, a, b, w]; field_simp [hden.ne']; ring
  have hy0 : b • x + a • (y + 1) = y := by
    simp only [smul_eq_mul, a, b, w]; field_simp [hden.ne']; ring
  have h1 := hϕ.2 hx hy ha hb hab
  have h2 := hϕ.2 hx hy hb ha hba
  rw [hx1] at h1; rw [hy0] at h2; simp only [smul_eq_mul] at h1 h2
  have hsum : (a + b) * ϕ x + (b + a) * ϕ (y + 1) ≤ ϕ (x + 1) + ϕ y := by linarith
  rw [hab, hba, one_mul, one_mul] at hsum
  linarith

private lemma concaveOn_quad_le {s : Set ℝ} {ϕ : ℝ → ℝ} (hϕ : ConcaveOn ℝ s ϕ)
    {a b c d : ℝ} (ha : a ∈ s) (hd : d ∈ s) (hab : a ≤ b) (hbd : b ≤ d)
    (hac : a ≤ c) (hcd : c ≤ d) (hsum : d + a = b + c) :
    ϕ d + ϕ a ≤ ϕ b + ϕ c := by
  rcases eq_or_lt_of_le (hab.trans hbd) with had | had
  · have hba : b = a := le_antisymm (hbd.trans_eq had.symm) hab
    have hca : c = a := le_antisymm (hcd.trans_eq had.symm) hac
    rw [← had, hba, hca]
  · have hden : 0 < d - a := sub_pos.mpr had
    let t : ℝ := (b - a) / (d - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hden.le
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hden]; linarith
    have hcomb1 : (1 - t) • a + t • d = b := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hcomb2 : t • a + (1 - t) • d = c := by
      have hbc : b - a = d - c := by linarith
      have h1 : 1 - (b - a) / (d - a) = (c - a) / (d - a) := by
        rw [hbc]; field_simp [hden.ne']; ring
      simp only [smul_eq_mul, t]; rw [h1, hbc]; field_simp [hden.ne']; ring
    have h1 := hϕ.2 ha hd ht1 ht0 (by ring)
    have h2 := hϕ.2 ha hd ht0 ht1 (by ring)
    rw [hcomb1] at h1; rw [hcomb2] at h2; simp only [smul_eq_mul] at h1 h2
    linarith

private lemma concaveOn_const_sub {s : Set ℝ} (c' : ℝ) {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ s ψ) : ConcaveOn ℝ s (fun x ↦ c' - ψ x) := by
  refine ⟨hψ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h := hψ.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  linear_combination h + c' * hab

/-- Marginal returns of `X ↦ ϕ (X.card)` are antitone along subset inclusions when `ϕ` is concave
on `[0, ∞)`. -/
theorem marginalReturn_antitone_of_concaveOn_Ici {E : Type*} [DecidableEq E] {ϕ : ℝ → ℝ}
    (hϕ : ConcaveOn ℝ (Set.Ici 0) ϕ) {S T : Finset E} (hST : S ⊆ T) {e : E} (he : e ∉ T) :
    marginalReturn (fun X : Finset E ↦ ϕ (X.card : ℝ)) e T ≤
      marginalReturn (fun X : Finset E ↦ ϕ (X.card : ℝ)) e S := by
  have heS : e ∉ S := fun hm ↦ he (hST hm)
  rw [marginalReturn_def, marginalReturn_def, Finset.card_insert_of_notMem he,
    Finset.card_insert_of_notMem heS, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  exact concaveOn_unitStep_anti hϕ (Nat.cast_le.mpr (Finset.card_le_card hST))
    (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr (by positivity))

/-- Any concave function on `[0, ∞)` composed with set cardinality defines a submodular set
function. -/
theorem isSubmodular_comp_card_of_concaveOn {E : Type*} [DecidableEq E] {ϕ : ℝ → ℝ}
    (hϕ : ConcaveOn ℝ (Set.Ici 0) ϕ) :
    TauCeti.IsSubmodular (fun X : Finset E ↦ ϕ (X.card : ℝ)) :=
  isSubmodular_iff_marginalReturn_antitone.mpr fun _ _ hST _ he ↦
    marginalReturn_antitone_of_concaveOn_Ici hϕ hST he

/-- Subtracting a convex function of cardinality from a constant yields a submodular set
function. -/
theorem isSubmodular_const_sub_comp_card_of_convexOn {E : Type*} [DecidableEq E] (c' : ℝ)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Ici 0) ψ) :
    TauCeti.IsSubmodular (fun X : Finset E ↦ c' - ψ (X.card : ℝ)) :=
  isSubmodular_comp_card_of_concaveOn (concaveOn_const_sub c' hψ)

/-- Marginal returns of `X ↦ ϕ (X.card)` are antitone on nonempty nested subsets when `ϕ` is
concave on `(0, ∞)`. -/
theorem marginalReturn_antitone_of_concaveOn_Ioi {E : Type*} [DecidableEq E] {ϕ : ℝ → ℝ}
    (hϕ : ConcaveOn ℝ (Set.Ioi 0) ϕ) {S T : Finset E} (hS : S.Nonempty) (hST : S ⊆ T)
    {e : E} (he : e ∉ T) :
    marginalReturn (fun X : Finset E ↦ ϕ (X.card : ℝ)) e T ≤
      marginalReturn (fun X : Finset E ↦ ϕ (X.card : ℝ)) e S := by
  have heS : e ∉ S := fun hm ↦ he (hST hm)
  rw [marginalReturn_def, marginalReturn_def, Finset.card_insert_of_notMem he,
    Finset.card_insert_of_notMem heS, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  exact concaveOn_unitStep_anti hϕ (Nat.cast_le.mpr (Finset.card_le_card hST))
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hS.card_pos)) (Set.mem_Ioi.mpr (by positivity))

/-- Submodular inequality for `X ↦ ϕ (X.card)` on pairs with nonempty intersection when `ϕ` is
concave on `(0, ∞)`. -/
theorem submodular_comp_card_of_concaveOn_Ioi {E : Type*} [DecidableEq E] {ϕ : ℝ → ℝ}
    (hϕ : ConcaveOn ℝ (Set.Ioi 0) ϕ) {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    ϕ ((S ∪ T).card : ℝ) + ϕ ((S ∩ T).card : ℝ) ≤ ϕ (S.card : ℝ) + ϕ (T.card : ℝ) := by
  have hsum : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  exact concaveOn_quad_le hϕ (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hST.card_pos))
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr ((hST.mono Finset.inter_subset_left).mono
      Finset.subset_union_left).card_pos))
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
    (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left))
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
    (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)) hsum

/-- Marginal returns of `X ↦ c' - ψ (X.card)` are antitone on nonempty nested subsets when `ψ`
is convex on `(0, ∞)`. -/
theorem marginalReturn_antitone_const_sub_of_convexOn_Ioi {E : Type*} [DecidableEq E] (c' : ℝ)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Ioi 0) ψ) {S T : Finset E} (hS : S.Nonempty)
    (hST : S ⊆ T) {e : E} (he : e ∉ T) :
    marginalReturn (fun X : Finset E ↦ c' - ψ (X.card : ℝ)) e T ≤
      marginalReturn (fun X : Finset E ↦ c' - ψ (X.card : ℝ)) e S :=
  marginalReturn_antitone_of_concaveOn_Ioi (concaveOn_const_sub c' hψ) hS hST he

/-- Submodular inequality for `X ↦ c' - ψ (X.card)` on pairs with nonempty intersection when `ψ`
is convex on `(0, ∞)`. -/
theorem submodular_const_sub_comp_card_of_convexOn_Ioi {E : Type*} [DecidableEq E] (c' : ℝ)
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Set.Ioi 0) ψ) {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    (c' - ψ ((S ∪ T).card : ℝ)) + (c' - ψ ((S ∩ T).card : ℝ)) ≤
      (c' - ψ (S.card : ℝ)) + (c' - ψ (T.card : ℝ)) :=
  submodular_comp_card_of_concaveOn_Ioi (concaveOn_const_sub c' hψ) hST

/-- If `-g` is submodular on `Finset E`, then `g` is supermodular. -/
theorem supermodular_of_neg_isSubmodular {E : Type*} [DecidableEq E] {g : Finset E → ℝ}
    (hg : TauCeti.IsSubmodular (fun X ↦ -g X)) (S T : Finset E) :
    g S + g T ≤ g (S ∪ T) + g (S ∩ T) := by
  have h := hg.apply S T
  change -g (S ∪ T) + -g (S ∩ T) ≤ -g S + -g T at h
  linarith

/-- Any convex function on `[0, ∞)` composed with cardinality satisfies the supermodular
inequality. -/
theorem supermodular_comp_card_of_convexOn {E : Type*} [DecidableEq E] {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Ici 0) ψ) (S T : Finset E) :
    ψ (S.card : ℝ) + ψ (T.card : ℝ) ≤ ψ ((S ∪ T).card : ℝ) + ψ ((S ∩ T).card : ℝ) := by
  have hsub := (isSubmodular_comp_card_of_concaveOn hψ.neg).apply S T
  simp only [Pi.neg_apply] at hsub
  linarith

/-- Any convex function on `(0, ∞)` composed with cardinality satisfies the supermodular
inequality on pairs with nonempty intersection. -/
theorem supermodular_comp_card_of_convexOn_Ioi {E : Type*} [DecidableEq E] {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ (Set.Ioi 0) ψ) {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    ψ (S.card : ℝ) + ψ (T.card : ℝ) ≤ ψ ((S ∪ T).card : ℝ) + ψ ((S ∩ T).card : ℝ) := by
  have hsub := submodular_comp_card_of_concaveOn_Ioi hψ.neg hST
  simp only [Pi.neg_apply] at hsub
  linarith

/-- Restricting a submodular set function by intersecting with a fixed subset preserves
submodularity. -/
theorem isSubmodular_inter_const {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (D : Finset E) :
    TauCeti.IsSubmodular (fun X : Finset E ↦ f (X ∩ D)) := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  change f ((X ∪ Y) ∩ D) + f ((X ∩ Y) ∩ D) ≤ f (X ∩ D) + f (Y ∩ D)
  rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
  exact hf.apply (X ∩ D) (Y ∩ D)

end ConcaveOfCardinality

/-! ### Chinchilla Scaling Law -/

section Chinchilla

/-- Chinchilla data-scaling loss `c + b * d ^ (-β)`. -/
def chinchillaLoss (c b β d : ℝ) : ℝ := c + b * d ^ (-β)

/-- Definitional formula for `chinchillaLoss`. -/
theorem chinchillaLoss_def (c b β d : ℝ) : chinchillaLoss c b β d = c + b * d ^ (-β) := by rfl

/-- Simplification lemma for `chinchillaLoss`. -/
@[simp] theorem chinchillaLoss_apply (c b β d : ℝ) :
    chinchillaLoss c b β d = c + b * d ^ (-β) := by rfl

/-- Chinchilla data-value set function `c' - b * |D| ^ (-β)`. -/
def chinchillaValue {E : Type*} (c' b β : ℝ) (D : Finset E) : ℝ :=
  c' - b * (D.card : ℝ) ^ (-β)

/-- Definitional formula for `chinchillaValue`. -/
theorem chinchillaValue_def {E : Type*} (c' b β : ℝ) (D : Finset E) :
    chinchillaValue c' b β D = c' - b * (D.card : ℝ) ^ (-β) := by rfl

/-- Simplification lemma for `chinchillaValue`. -/
@[simp] theorem chinchillaValue_apply {E : Type*} (c' b β : ℝ) (D : Finset E) :
    chinchillaValue c' b β D = c' - b * (D.card : ℝ) ^ (-β) := by rfl

/-- Pseudocount-shifted Chinchilla data-value set function `c' - b * (c₀ + |D|) ^ (-β)`. -/
def chinchillaValueShifted {E : Type*} (c' b c₀ β : ℝ) (D : Finset E) : ℝ :=
  c' - b * (c₀ + (D.card : ℝ)) ^ (-β)

/-- Definitional formula for `chinchillaValueShifted`. -/
theorem chinchillaValueShifted_def {E : Type*} (c' b c₀ β : ℝ) (D : Finset E) :
    chinchillaValueShifted c' b c₀ β D = c' - b * (c₀ + (D.card : ℝ)) ^ (-β) := by rfl

/-- Simplification lemma for `chinchillaValueShifted`. -/
@[simp] theorem chinchillaValueShifted_apply {E : Type*} (c' b c₀ β : ℝ) (D : Finset E) :
    chinchillaValueShifted c' b c₀ β D = c' - b * (c₀ + (D.card : ℝ)) ^ (-β) := by rfl

/-- For `β > 0`, `x ↦ x ^ (-β)` is convex on `(0, ∞)`. -/
theorem convexOn_rpow_neg_Ioi {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (-β)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := fun x ↦ (-β) * x ^ (-β - 1))
    (f'' := fun x ↦ (-β) * ((-β - 1) * x ^ (-β - 1 - 1))) ?_ ?_ ?_ ?_
  · exact fun x hx ↦
      (continuousAt_id.rpow_const (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (-β)).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    have hcoeff : 0 ≤ (-β) * (-β - 1) := by nlinarith
    simpa only [← mul_assoc] using mul_nonneg hcoeff (Real.rpow_nonneg hx.le _)

private lemma convexOn_shift_Ioi {f : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ f (c₀ + x)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : c₀ + (a • x + b • y) = a • (c₀ + x) + b • (c₀ + y) := by
    simp only [smul_eq_mul]; linear_combination -c₀ * hab
  dsimp only; rw [hcomb]
  exact hf.2 (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy])) ha hb hab

private lemma convexOn_shift_Ici {f : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f (c₀ + x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : c₀ + (a • x + b • y) = a • (c₀ + x) + b • (c₀ + y) := by
    simp only [smul_eq_mul]; linear_combination -c₀ * hab
  dsimp only; rw [hcomb]
  exact hf.2 (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hy])) ha hb hab

/-- For `c₀ ≥ 0` and `β > 0`, `x ↦ (c₀ + x) ^ (-β)` is convex on `(0, ∞)`. -/
theorem convexOn_add_rpow_neg_Ioi {c₀ β : ℝ} (hc₀ : 0 ≤ c₀) (hβ : 0 < β) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ (c₀ + x) ^ (-β)) :=
  convexOn_shift_Ioi hc₀ (convexOn_rpow_neg_Ioi hβ)

/-- For `c₀ > 0` and `β > 0`, `x ↦ (c₀ + x) ^ (-β)` is convex on `[0, ∞)`. -/
theorem convexOn_add_rpow_neg_Ici {c₀ β : ℝ} (hc₀ : 0 < c₀) (hβ : 0 < β) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ (c₀ + x) ^ (-β)) :=
  convexOn_shift_Ici hc₀ (convexOn_rpow_neg_Ioi hβ)

/-- **Chinchilla Concavity**: for `b ≥ 0` and `β > 0`,
`x ↦ c' - b * x ^ (-β)` is concave on `(0, ∞)`. -/
theorem chinchilla_concaveOn_Ioi (c' : ℝ) {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ c' - b * x ^ (-β)) :=
  concaveOn_const_sub c' ((convexOn_rpow_neg_Ioi hβ).smul hb)

/-- **Chinchilla Diminishing Returns**: marginal returns of
`chinchillaValue` are antitone on nonempty nested sets. -/
theorem chinchillaValue_marginalReturn_antitone {E : Type*} [DecidableEq E] (c' : ℝ)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) {X Y : Finset E} (hX : X.Nonempty) (hXY : X ⊆ Y)
    {e : E} (he : e ∉ Y) :
    marginalReturn (chinchillaValue c' b β) e Y ≤ marginalReturn (chinchillaValue c' b β) e X :=
  marginalReturn_antitone_of_concaveOn_Ioi (chinchilla_concaveOn_Ioi c' hb hβ) hX hXY he

/-- **Chinchilla Submodularity**: `chinchillaValue` satisfies
the submodular inequality on all pairs with nonempty intersection. -/
theorem chinchillaValue_submodular_of_nonempty_inter {E : Type*} [DecidableEq E] (c' : ℝ)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    chinchillaValue c' b β (S ∪ T) + chinchillaValue c' b β (S ∩ T) ≤
      chinchillaValue c' b β S + chinchillaValue c' b β T :=
  submodular_comp_card_of_concaveOn_Ioi (chinchilla_concaveOn_Ioi c' hb hβ) hST

/-- **Chinchilla Loss Supermodularity**: `chinchillaLoss` satisfies the supermodular inequality on
all pairs with nonempty intersection. -/
theorem chinchillaLoss_supermodular_of_nonempty_inter {E : Type*} [DecidableEq E] (c : ℝ)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    chinchillaLoss c b β (S.card : ℝ) + chinchillaLoss c b β (T.card : ℝ) ≤
      chinchillaLoss c b β ((S ∪ T).card : ℝ) + chinchillaLoss c b β ((S ∩ T).card : ℝ) :=
  supermodular_comp_card_of_convexOn_Ioi
    ((convexOn_const c (convex_Ioi 0)).add ((convexOn_rpow_neg_Ioi hβ).smul hb)) hST

/-- Monotonicity of `chinchillaValue` on nonempty subsets for `b ≥ 0`, `β > 0`. -/
theorem chinchillaValue_mono_of_nonempty {E : Type*} (c' : ℝ) {b β : ℝ} (hb : 0 ≤ b)
    (hβ : 0 < β) {X Y : Finset E} (hX : X.Nonempty) (hXY : X ⊆ Y) :
    chinchillaValue c' b β X ≤ chinchillaValue c' b β Y := by
  simp only [chinchillaValue_apply, sub_le_sub_iff_left]
  refine mul_le_mul_of_nonneg_left ?_ hb
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hcard : (X.card : ℝ) ≤ (Y.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hXY)
  rw [Real.rpow_neg hXpos.le, Real.rpow_neg (hXpos.le.trans hcard)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hXpos β) (Real.rpow_le_rpow hXpos.le hcard hβ.le)

/-- **Shifted Chinchilla Submodularity**: with positive
pseudocount `c₀ > 0`, `chinchillaValueShifted` is globally `TauCeti.IsSubmodular` on `Finset E`. -/
theorem chinchillaValueShifted_isSubmodular {E : Type*} [DecidableEq E] (c' : ℝ) {b c₀ β : ℝ}
    (hb : 0 ≤ b) (hc₀ : 0 < c₀) (hβ : 0 < β) :
    TauCeti.IsSubmodular (chinchillaValueShifted (E := E) c' b c₀ β) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ b * (c₀ + x) ^ (-β)) :=
    (convexOn_add_rpow_neg_Ici hc₀ hβ).smul hb
  rw [TauCeti.isSubmodular_def]; intro S T; simp only [chinchillaValueShifted_apply]
  exact (isSubmodular_const_sub_comp_card_of_convexOn c' hconv).apply S T

/-- With positive pseudocount `c₀ > 0`, `chinchillaValueShifted` is globally monotone. -/
theorem chinchillaValueShifted_mono {E : Type*} (c' : ℝ) {b c₀ β : ℝ}
    (hb : 0 ≤ b) (hc₀ : 0 < c₀) (hβ : 0 < β) :
    Monotone (chinchillaValueShifted (E := E) c' b c₀ β) := by
  intro X Y hXY
  simp only [chinchillaValueShifted_apply, sub_le_sub_iff_left]
  refine mul_le_mul_of_nonneg_left ?_ hb
  have hpos : 0 < c₀ + (X.card : ℝ) := by positivity
  have hle : c₀ + (X.card : ℝ) ≤ c₀ + (Y.card : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hXY); linarith
  rw [Real.rpow_neg hpos.le, Real.rpow_neg (hpos.le.trans hle)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos β) (Real.rpow_le_rpow hpos.le hle hβ.le)

/-- Negative log perplexity / negative cross-entropy Chinchilla value (`c' = 0`) is submodular
on pairs with nonempty intersection. -/
theorem chinchillaValue_zero_submodular_of_nonempty_inter {E : Type*} [DecidableEq E]
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    chinchillaValue 0 b β (S ∪ T) + chinchillaValue 0 b β (S ∩ T) ≤
      chinchillaValue 0 b β S + chinchillaValue 0 b β T :=
  chinchillaValue_submodular_of_nonempty_inter 0 hb hβ hST

/-- With positive pseudocount `c₀ > 0`, the negative log perplexity / negative cross-entropy
shifted Chinchilla value (`c' = 0`) is globally `TauCeti.IsSubmodular` on `Finset E`. -/
theorem chinchillaValueShifted_zero_isSubmodular {E : Type*} [DecidableEq E] {b c₀ β : ℝ}
    (hb : 0 ≤ b) (hc₀ : 0 < c₀) (hβ : 0 < β) :
    TauCeti.IsSubmodular (chinchillaValueShifted (E := E) 0 b c₀ β) :=
  chinchillaValueShifted_isSubmodular 0 hb hc₀ hβ

end Chinchilla

/-! ### Cluster-Based Scaling Laws -/

section ClusterScaling

/-- Cluster-based scaling loss `c₀ + ∑ k ∈ K, (c k + |X ∩ D_part k|) ^ (-β k)`. -/
def clusterLoss {κ E : Type*} [DecidableEq E] (K : Finset κ) (c₀ : ℝ) (c β : κ → ℝ)
    (D_part : κ → Finset E) (X : Finset E) : ℝ :=
  c₀ + ∑ k ∈ K, (c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k))

/-- Definitional formula for `clusterLoss`. -/
theorem clusterLoss_def {κ E : Type*} [DecidableEq E] (K : Finset κ) (c₀ : ℝ) (c β : κ → ℝ)
    (D_part : κ → Finset E) (X : Finset E) :
    clusterLoss K c₀ c β D_part X =
      c₀ + ∑ k ∈ K, (c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k)) := by rfl

/-- Simplification lemma for `clusterLoss`. -/
@[simp] theorem clusterLoss_apply {κ E : Type*} [DecidableEq E] (K : Finset κ) (c₀ : ℝ)
    (c β : κ → ℝ) (D_part : κ → Finset E) (X : Finset E) :
    clusterLoss K c₀ c β D_part X =
      c₀ + ∑ k ∈ K, (c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k)) := by rfl

/-- Cluster-based data-value set function `c' - ∑ k ∈ K, (c k + |X ∩ D_part k|) ^ (-β k)`. -/
def clusterValue {κ E : Type*} [DecidableEq E] (K : Finset κ) (c' : ℝ) (c β : κ → ℝ)
    (D_part : κ → Finset E) (X : Finset E) : ℝ :=
  c' - ∑ k ∈ K, (c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k))

/-- Definitional formula for `clusterValue`. -/
theorem clusterValue_def {κ E : Type*} [DecidableEq E] (K : Finset κ) (c' : ℝ) (c β : κ → ℝ)
    (D_part : κ → Finset E) (X : Finset E) :
    clusterValue K c' c β D_part X =
      c' - ∑ k ∈ K, (c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k)) := by rfl

/-- Simplification lemma for `clusterValue`. -/
@[simp] theorem clusterValue_apply {κ E : Type*} [DecidableEq E] (K : Finset κ) (c' : ℝ)
    (c β : κ → ℝ) (D_part : κ → Finset E) (X : Finset E) :
    clusterValue K c' c β D_part X =
      c' - ∑ k ∈ K, (c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k)) := by rfl

/-- **Cluster Scaling Submodularity**: when `c k > 0`
and `β k > 0` for all `k ∈ K`, `clusterValue` is globally `TauCeti.IsSubmodular`. -/
theorem clusterValue_isSubmodular {κ E : Type*} [DecidableEq E] (K : Finset κ) (c' : ℝ)
    {c β : κ → ℝ} (D_part : κ → Finset E) (hK : ∀ k ∈ K, 0 < c k ∧ 0 < β k) :
    TauCeti.IsSubmodular (clusterValue K c' c β D_part) := by
  have hsum_sub :
      TauCeti.IsSubmodular
        (fun X : Finset E ↦ ∑ k ∈ K, -((c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k)))) := by
    classical
    induction K using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using TauCeti.isSubmodular_const (L := Finset E) (0 : ℝ)
    | @insert k K' hk ih =>
      have hk_cond := hK k (Finset.mem_insert_self k K')
      have hterm : TauCeti.IsSubmodular
          (fun X : Finset E ↦ -((c k + ((X ∩ D_part k).card : ℝ)) ^ (-(β k)))) :=
        isSubmodular_inter_const (isSubmodular_comp_card_of_concaveOn
          (convexOn_add_rpow_neg_Ici hk_cond.1 hk_cond.2).neg) (D_part k)
      have hadd := hterm.add (ih fun j hj ↦ hK j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hk] using hadd
  have hconst := (TauCeti.isSubmodular_const (L := Finset E) c').add hsum_sub
  rw [TauCeti.isSubmodular_def]; intro X Y
  have h := hconst.apply X Y
  simpa only [clusterValue_apply, Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-- Monotonicity of `clusterValue` when `c k > 0` and `β k > 0` for all `k ∈ K`. -/
theorem clusterValue_mono {κ E : Type*} [DecidableEq E] (K : Finset κ) (c' : ℝ)
    {c β : κ → ℝ} (D_part : κ → Finset E) (hK : ∀ k ∈ K, 0 < c k ∧ 0 < β k) :
    Monotone (clusterValue K c' c β D_part) := by
  intro X Y hXY
  simp only [clusterValue_apply, sub_le_sub_iff_left]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases hK k hk with ⟨hck, hβk⟩
  have hpos : 0 < c k + ((X ∩ D_part k).card : ℝ) := by positivity
  have hle : c k + ((X ∩ D_part k).card : ℝ) ≤ c k + ((Y ∩ D_part k).card : ℝ) :=
    add_le_add le_rfl
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter hXY (subset_refl _))))
  rw [Real.rpow_neg hpos.le, Real.rpow_neg (hpos.le.trans hle)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos (β k)) (Real.rpow_le_rpow hpos.le hle hβk.le)

/-- Supermodularity of `clusterLoss` when `c k > 0` and `β k > 0` for all `k ∈ K`. -/
theorem clusterLoss_supermodular {κ E : Type*} [DecidableEq E] (K : Finset κ) (c₀ : ℝ)
    {c β : κ → ℝ} (D_part : κ → Finset E) (hK : ∀ k ∈ K, 0 < c k ∧ 0 < β k)
    (S T : Finset E) :
    clusterLoss K c₀ c β D_part S + clusterLoss K c₀ c β D_part T ≤
      clusterLoss K c₀ c β D_part (S ∪ T) + clusterLoss K c₀ c β D_part (S ∩ T) := by
  have h := (clusterValue_isSubmodular K 0 D_part hK).apply S T
  simp only [clusterValue_apply, zero_sub, clusterLoss_apply] at h ⊢
  linarith

/-- Diminishing returns of `clusterValue` when `c k ≥ 0` and `β k > 0`, on sets meeting every
domain `D_part k` nonemptily. -/
theorem clusterValue_marginalReturn_antitone_of_nonempty {κ E : Type*} [DecidableEq E]
    (K : Finset κ) (c' : ℝ) {c β : κ → ℝ} (D_part : κ → Finset E)
    (hK : ∀ k ∈ K, 0 ≤ c k ∧ 0 < β k) {X Y : Finset E}
    (hX : ∀ k ∈ K, (X ∩ D_part k).Nonempty) (hXY : X ⊆ Y) {e : E} (he : e ∉ Y) :
    marginalReturn (clusterValue K c' c β D_part) e Y ≤
      marginalReturn (clusterValue K c' c β D_part) e X := by
  have hdiff : ∀ Z : Finset E,
      marginalReturn (clusterValue K c' c β D_part) e Z =
        ∑ k ∈ K, ((c k + ((Z ∩ D_part k).card : ℝ)) ^ (-(β k)) -
          (c k + (((insert e Z) ∩ D_part k).card : ℝ)) ^ (-(β k))) := by
    intro Z; rw [marginalReturn_def, clusterValue_apply, clusterValue_apply, Finset.sum_sub_distrib]
    ring
  rw [hdiff Y, hdiff X]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases hK k hk with ⟨hck, hβk⟩
  by_cases heD : e ∈ D_part k
  · have hXYk : X ∩ D_part k ⊆ Y ∩ D_part k := Finset.inter_subset_inter hXY subset_rfl
    have heYk : e ∉ Y ∩ D_part k := fun hm ↦ he (Finset.mem_inter.mp hm).1
    have hmr := marginalReturn_antitone_of_concaveOn_Ioi
      (convexOn_add_rpow_neg_Ioi hck hβk).neg (hX k hk) hXYk heYk
    rw [marginalReturn_def, marginalReturn_def] at hmr
    simp only [Pi.neg_apply] at hmr
    rw [Finset.insert_inter_of_mem heD, Finset.insert_inter_of_mem heD]
    linarith
  · rw [Finset.insert_inter_of_notMem heD, Finset.insert_inter_of_notMem heD, sub_self, sub_self]

/-- **Cluster Scaling Submodularity**: when `c k ≥ 0`
and `β k > 0`, `clusterValue` satisfies the submodular inequality whenever `(S ∩ T) ∩ D_part k`
is nonempty for all `k ∈ K`. -/
theorem clusterValue_submodular_of_nonempty_inter {κ E : Type*} [DecidableEq E]
    (K : Finset κ) (c' : ℝ) {c β : κ → ℝ} (D_part : κ → Finset E)
    (hK : ∀ k ∈ K, 0 ≤ c k ∧ 0 < β k) {S T : Finset E}
    (hST : ∀ k ∈ K, ((S ∩ T) ∩ D_part k).Nonempty) :
    clusterValue K c' c β D_part (S ∪ T) + clusterValue K c' c β D_part (S ∩ T) ≤
      clusterValue K c' c β D_part S + clusterValue K c' c β D_part T := by
  simp only [clusterValue_apply]
  suffices hsum :
      ∑ k ∈ K, ((c k + (((S ∪ T) ∩ D_part k).card : ℝ)) ^ (-(β k)) +
        (c k + (((S ∩ T) ∩ D_part k).card : ℝ)) ^ (-(β k))) ≥
      ∑ k ∈ K, ((c k + ((S ∩ D_part k).card : ℝ)) ^ (-(β k)) +
        (c k + ((T ∩ D_part k).card : ℝ)) ^ (-(β k))) by
    linarith [Finset.sum_add_distrib (s := K)
      (f := fun k ↦ (c k + (((S ∪ T) ∩ D_part k).card : ℝ)) ^ (-(β k)))
      (g := fun k ↦ (c k + (((S ∩ T) ∩ D_part k).card : ℝ)) ^ (-(β k))),
      Finset.sum_add_distrib (s := K)
      (f := fun k ↦ (c k + ((S ∩ D_part k).card : ℝ)) ^ (-(β k)))
      (g := fun k ↦ (c k + ((T ∩ D_part k).card : ℝ)) ^ (-(β k)))]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases hK k hk with ⟨hck, hβk⟩
  have hne : ((S ∩ D_part k) ∩ (T ∩ D_part k)).Nonempty := by
    rw [← Finset.inter_inter_distrib_right]; exact hST k hk
  have hquad := supermodular_comp_card_of_convexOn_Ioi (convexOn_add_rpow_neg_Ioi hck hβk) hne
  rwa [← Finset.union_inter_distrib_right, ← Finset.inter_inter_distrib_right] at hquad

/-- Monotonicity of `clusterValue` when `c k ≥ 0` and `β k > 0` on sets meeting every domain
`D_part k` nonemptily. -/
theorem clusterValue_mono_of_nonempty {κ E : Type*} [DecidableEq E] (K : Finset κ) (c' : ℝ)
    {c β : κ → ℝ} (D_part : κ → Finset E) (hK : ∀ k ∈ K, 0 ≤ c k ∧ 0 < β k)
    {X Y : Finset E} (hX : ∀ k ∈ K, (X ∩ D_part k).Nonempty) (hXY : X ⊆ Y) :
    clusterValue K c' c β D_part X ≤ clusterValue K c' c β D_part Y := by
  simp only [clusterValue_apply, sub_le_sub_iff_left]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rcases hK k hk with ⟨hck, hβk⟩
  have hpos : 0 < c k + ((X ∩ D_part k).card : ℝ) := by
    have hx : (0 : ℝ) < (X ∩ D_part k).card := Nat.cast_pos.mpr (hX k hk).card_pos
    linarith
  have hle : c k + ((X ∩ D_part k).card : ℝ) ≤ c k + ((Y ∩ D_part k).card : ℝ) :=
    add_le_add le_rfl
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter hXY (subset_refl _))))
  rw [Real.rpow_neg hpos.le, Real.rpow_neg (hpos.le.trans hle)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos (β k)) (Real.rpow_le_rpow hpos.le hle hβk.le)

end ClusterScaling

/-! ### Epoch-Based Scaling Laws -/

section EpochScaling

/-- Decaying epoch-wise scaling exponent `β_j = β * (1 / 2) ^ ((j - 1) / τ)`. -/
def epochExponent (β τ : ℝ) (j : ℕ) : ℝ := β * (1 / 2 : ℝ) ^ (((j : ℝ) - 1) / τ)

/-- Definitional formula for `epochExponent`. -/
theorem epochExponent_def (β τ : ℝ) (j : ℕ) :
    epochExponent β τ j = β * (1 / 2 : ℝ) ^ (((j : ℝ) - 1) / τ) := by rfl

/-- Simplification lemma for `epochExponent`. -/
@[simp] theorem epochExponent_apply (β τ : ℝ) (j : ℕ) :
    epochExponent β τ j = β * (1 / 2 : ℝ) ^ (((j : ℝ) - 1) / τ) := by rfl

/-- At the first epoch (`j = 1`), the epoch exponent equals `β`. -/
theorem epochExponent_one (β τ : ℝ) : epochExponent β τ 1 = β := by simp

/-- For `β > 0`, every epoch exponent `epochExponent β τ j` is strictly positive. -/
theorem epochExponent_pos {β τ : ℝ} (hβ : 0 < β) (j : ℕ) : 0 < epochExponent β τ j := by
  rw [epochExponent_def]; exact mul_pos hβ (Real.rpow_pos_of_pos (by norm_num) _)

/-- For `β > 0` and `τ > 0`, `j ↦ epochExponent β τ j` is strictly decreasing. -/
theorem epochExponent_strictAnti {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    StrictAnti (epochExponent β τ) := by
  intro i j hij
  rw [epochExponent_def, epochExponent_def]
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_) hβ
  exact div_lt_div_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hij]) hτ

/-- Piecewise-relaxed epoch scaling loss `\hat{\mathscr{L}}_{\mathfrak{c}}(d)` for base
dataset size `d` and compute budget `c`. -/
def epochLossHat (b β τ c d : ℝ) : ℝ :=
  if c ≤ d then b * c ^ (-β)
  else
    let kbar := Nat.floor (c / d)
    b * d ^ (-β + epochExponent β τ (kbar + 1)) *
      (∏ j ∈ Finset.Icc 2 kbar, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
      (c / (kbar : ℝ)) ^ (-epochExponent β τ (kbar + 1))

/-- Definitional formula for `epochLossHat`. -/
theorem epochLossHat_def (b β τ c d : ℝ) :
    epochLossHat b β τ c d =
      if c ≤ d then b * c ^ (-β)
      else
        let kbar := Nat.floor (c / d)
        b * d ^ (-β + epochExponent β τ (kbar + 1)) *
          (∏ j ∈ Finset.Icc 2 kbar, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
          (c / (kbar : ℝ)) ^ (-epochExponent β τ (kbar + 1)) := by rfl

/-- Evaluation of `epochLossHat` in the single-partial-epoch regime `c ≤ d`. -/
theorem epochLossHat_of_le (b β τ : ℝ) {c d : ℝ} (hcd : c ≤ d) :
    epochLossHat b β τ c d = b * c ^ (-β) := by
  rw [epochLossHat_def, ite_eq_left_iff.mpr fun h ↦ absurd hcd h]

/-- Evaluation of `epochLossHat` in the multi-epoch regime `d < c`. -/
theorem epochLossHat_of_lt (b β τ : ℝ) {c d : ℝ} (hdc : d < c) :
    epochLossHat b β τ c d =
      let kbar := Nat.floor (c / d)
      b * d ^ (-β + epochExponent β τ (kbar + 1)) *
        (∏ j ∈ Finset.Icc 2 kbar, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
        (c / (kbar : ℝ)) ^ (-epochExponent β τ (kbar + 1)) := by
  rw [epochLossHat_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdc)]

/-- At `d = 0`, Lean's totalized `epochLossHat b β τ c 0` vanishes (for `c > 0`, `β > 0`), whereas
the mathematical limit as `d → 0+` is `+∞`. -/
theorem epochLossHat_zero (b β τ : ℝ) {c : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    epochLossHat b β τ c 0 = 0 := by
  rw [epochLossHat_of_lt b β τ hc]; simp [hβ.ne']

/-- Epoch-based data-value set function `c' - epochLossHat b β τ c |D|`. -/
def epochScalingValue {E : Type*} (c' b β τ c : ℝ) (D : Finset E) : ℝ :=
  c' - epochLossHat b β τ c (D.card : ℝ)

/-- Definitional formula for `epochScalingValue`. -/
theorem epochScalingValue_def {E : Type*} (c' b β τ c : ℝ) (D : Finset E) :
    epochScalingValue c' b β τ c D = c' - epochLossHat b β τ c (D.card : ℝ) := by rfl

/-- Simplification lemma for `epochScalingValue`. -/
@[simp] theorem epochScalingValue_apply {E : Type*} (c' b β τ c : ℝ) (D : Finset E) :
    epochScalingValue c' b β τ c D = c' - epochLossHat b β τ c (D.card : ℝ) := by rfl

/-- Pseudocount-shifted epoch-based data-value set function `c' - epochLossHat b β τ c (c₀ + |D|)`.
-/
def epochScalingValueShifted {E : Type*} (c' b β τ c c₀ : ℝ) (D : Finset E) : ℝ :=
  c' - epochLossHat b β τ c (c₀ + (D.card : ℝ))

/-- Definitional formula for `epochScalingValueShifted`. -/
theorem epochScalingValueShifted_def {E : Type*} (c' b β τ c c₀ : ℝ) (D : Finset E) :
    epochScalingValueShifted c' b β τ c c₀ D =
      c' - epochLossHat b β τ c (c₀ + (D.card : ℝ)) := by rfl

/-- Simplification lemma for `epochScalingValueShifted`. -/
@[simp] theorem epochScalingValueShifted_apply {E : Type*} (c' b β τ c c₀ : ℝ) (D : Finset E) :
    epochScalingValueShifted c' b β τ c c₀ D =
      c' - epochLossHat b β τ c (c₀ + (D.card : ℝ)) := by rfl

private def epochCoeff (b β τ c : ℝ) (k : ℕ) : ℝ :=
  b * (∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
    (c / (k : ℝ)) ^ (-epochExponent β τ (k + 1))

private def epochPiece (b β τ c : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  if k = 0 then b * c ^ (-β)
  else epochCoeff b β τ c k * d ^ (-β + epochExponent β τ (k + 1))

private def epochPieceDeriv (b β τ c : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  if k = 0 then 0
  else epochCoeff b β τ c k * (-β + epochExponent β τ (k + 1)) *
    d ^ (-β + epochExponent β τ (k + 1) - 1)

private def epochPieceSet (c : ℝ) : ℕ → Set ℝ
  | 0 => Set.Ici c
  | k + 1 => Set.Icc (c / ((k : ℝ) + 2)) (c / ((k : ℝ) + 1))

private def epochPieceIdx (c d : ℝ) : ℕ :=
  if c ≤ d then 0 else Nat.floor (c / d)

private lemma epochPieceSet_succ (c : ℝ) (k : ℕ) :
    epochPieceSet c (k + 1) = Set.Icc (c / ((k : ℝ) + 2)) (c / ((k : ℝ) + 1)) := rfl

private lemma epochPieceSet_of_pos (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    epochPieceSet c k = Set.Icc (c / ((k : ℝ) + 1)) (c / (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [epochPieceSet_succ]; push_cast; ring_nf

private lemma epochPiece_eq_fun (b β τ c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    epochPiece b β τ c k =
      fun d ↦ epochCoeff b β τ c k * d ^ (-β + epochExponent β τ (k + 1)) := by
  ext d; simp [epochPiece, Nat.pos_iff_ne_zero.mp hk]

private lemma epochProd_pos (β τ : ℝ) (k : ℕ) :
    0 < ∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j) := by
  refine Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos ?_ _
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  exact div_pos (by linarith) (by linarith)

private lemma epochCoeff_pos {b β τ c : ℝ} (hb : 0 < b) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    0 < epochCoeff b β τ c k := by
  rw [epochCoeff]
  exact mul_pos (mul_pos hb (epochProd_pos β τ k))
    (Real.rpow_pos_of_pos (div_pos hc (Nat.cast_pos.mpr hk)) _)

private lemma epochPiece_pos {b β τ c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    0 < epochPiece b β τ c k d := by
  cases k with
  | zero => simp only [epochPiece, ↓reduceIte]; exact mul_pos hb (Real.rpow_pos_of_pos hc _)
  | succ m =>
    rw [epochPiece_eq_fun b β τ c (Nat.succ_pos m)]
    exact mul_pos (epochCoeff_pos hb hc (Nat.succ_pos m)) (Real.rpow_pos_of_pos hd _)

private lemma epochPiece_succ_eq_at_knot (b β τ : ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hk : 1 ≤ k) :
    epochPiece b β τ c (k + 1) (c / ((k : ℝ) + 1)) =
      epochPiece b β τ c k (c / ((k : ℝ) + 1)) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdpos : 0 < c / ((k : ℝ) + 1) := div_pos hc hk1pos
  have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : k + 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
  let d : ℝ := c / ((k : ℝ) + 1)
  have hdrpow : d ^ (-β + epochExponent β τ (k + 2)) * d ^ (-epochExponent β τ (k + 2)) =
      d ^ (-β) := by
    rw [← Real.rpow_add hdpos, show (-β + epochExponent β τ (k + 2)) +
      (-epochExponent β τ (k + 2)) = -β by ring]
  have hdrpow' : d ^ (-β + epochExponent β τ (k + 1)) =
      d ^ (-β) * d ^ (epochExponent β τ (k + 1)) := by rw [← Real.rpow_add hdpos]
  have hbridge : (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) ^ (-epochExponent β τ (k + 1)) =
      d ^ (epochExponent β τ (k + 1)) * (c / (k : ℝ)) ^ (-epochExponent β τ (k + 1)) := by
    have hd_inv : d ^ (epochExponent β τ (k + 1)) = (d⁻¹) ^ (-epochExponent β τ (k + 1)) := by
      rw [Real.inv_rpow hdpos.le, Real.rpow_neg hdpos.le, inv_inv]
    rw [hd_inv, ← Real.mul_rpow (inv_nonneg.mpr hdpos.le) (div_pos hc hkpos).le]
    congr 1
    have hsub : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    rw [hsub]; simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hc.ne', hkpos.ne', hk1pos.ne']
  simp only [epochPiece, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk0,
    epochCoeff, Nat.cast_add, Nat.cast_one]
  calc
    b * (∏ j ∈ Finset.Icc 2 (k + 1),
        ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
        d ^ (-epochExponent β τ (k + 1 + 1)) * d ^ (-β + epochExponent β τ (k + 1 + 1))
      = b * (∏ j ∈ Finset.Icc 2 (k + 1),
          ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
          (d ^ (-β + epochExponent β τ (k + 2)) * d ^ (-epochExponent β τ (k + 2))) := by ring
    _ = b * (((((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) ^ (-epochExponent β τ (k + 1))) *
          ∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
          d ^ (-β) := by rw [hdrpow, hIcc, Finset.prod_insert hnotMem]
    _ = b * (∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
          (c / (k : ℝ)) ^ (-epochExponent β τ (k + 1)) *
          (d ^ (-β) * d ^ (epochExponent β τ (k + 1))) := by rw [hbridge]; ring
    _ = b * (∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
          (c / (k : ℝ)) ^ (-epochExponent β τ (k + 1)) * d ^ (-β + epochExponent β τ (k + 1)) := by
        rw [hdrpow']

private lemma epochPiece_one_at_top (b β τ : ℝ) {c : ℝ} (hc : 0 < c) :
    epochPiece b β τ c 1 c = epochPiece b β τ c 0 c := by
  have hIcc : Finset.Icc 2 1 = ∅ := by decide
  simp only [epochPiece, one_ne_zero, ↓reduceIte, epochCoeff, hIcc, Finset.prod_empty, mul_one,
    Nat.cast_one, div_one]
  rw [mul_assoc, ← Real.rpow_add hc, show -epochExponent β τ (1 + 1) +
    (-β + epochExponent β τ (1 + 1)) = -β by ring]

private lemma floor_div_eq_of_mem_Ioc {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    (hlo : c / ((k : ℝ) + 1) < d) (hhi : d ≤ c / (k : ℝ)) : Nat.floor (c / d) = k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine (Nat.floor_eq_iff (div_nonneg hc.le hd.le)).mpr ⟨?_, ?_⟩
  · exact (le_div_iff₀ hd).mpr (by linarith [(le_div_iff₀ hkpos).mp hhi])
  · rw [div_lt_iff₀ hd]
    calc
      c < d * ((k : ℝ) + 1) := (div_lt_iff₀ hk1pos).mp hlo
      _ = ((k : ℝ) + 1) * d := mul_comm _ _

/-- Agreement of `epochLossHat` with the `k`-th smooth piece on `[c / (k + 1), c / k]`. -/
theorem epochLossHat_eq_on_Icc (b β τ : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    {d : ℝ} (hlo : c / ((k : ℝ) + 1) ≤ d) (hhi : d ≤ c / (k : ℝ)) :
    epochLossHat b β τ c d =
      b * d ^ (-β + epochExponent β τ (k + 1)) *
        (∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
        (c / (k : ℝ)) ^ (-epochExponent β τ (k + 1)) := by
  have hd : 0 < d := lt_of_lt_of_le (div_pos hc (by positivity)) hlo
  have hpiece : epochLossHat b β τ c d = epochPiece b β τ c k d := by
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · have hdc : c / ((k : ℝ) + 1) < c :=
        div_lt_self hc (by exact_mod_cast (by omega : 1 < k + 1))
      have hfl : Nat.floor (c / (c / ((k : ℝ) + 1))) = k + 1 := by
        rw [show c / (c / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) by push_cast; field_simp [hc.ne'],
          Nat.floor_natCast]
      rw [epochLossHat_of_lt b β τ hdc, hfl]
      simpa only [epochPiece, epochCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, mul_assoc, mul_left_comm, mul_comm] using
        epochPiece_succ_eq_at_knot b β τ hc k hk
    · by_cases hdc : c ≤ d
      · have hk1 : k = 1 := by
          by_contra hne
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
          linarith [div_lt_self hc (by linarith : (1 : ℝ) < (k : ℝ))]
        subst hk1; obtain rfl : d = c := le_antisymm (by simpa using hhi) hdc
        rw [epochLossHat_of_le b β τ le_rfl]
        simpa only [epochPiece, zero_ne_one, ↓reduceIte] using
          (epochPiece_one_at_top b β τ hc).symm
      · rw [epochLossHat_of_lt b β τ (lt_of_not_ge hdc),
          floor_div_eq_of_mem_Ioc hc hd hk hlt hhi]
        simp only [epochPiece, Nat.pos_iff_ne_zero.mp hk, ↓reduceIte, epochCoeff]; ring
  rw [hpiece, epochPiece_eq_fun b β τ c hk, epochCoeff]; ring

/-- **Integer-Epoch Simplification**: when `c = (k : ℝ) * d` (`1 ≤ k`, `0 < d`), `epochLossHat`
matches the exact discrete epoch product `b * d ^ (-β) * ∏ j ∈ Icc 2 k, (j / (j - 1)) ^ (-β_j)`.
-/
theorem epochLossHat_eq_of_eq_mul (b β τ : ℝ) {c d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    (hcd : c = (k : ℝ) * d) :
    epochLossHat b β τ c d =
      b * d ^ (-β) *
        ∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < c := by rw [hcd]; exact mul_pos hkpos hd
  have hlo : c / ((k : ℝ) + 1) ≤ d := by rw [hcd, div_le_iff₀ (by positivity)]; nlinarith
  have hhi : d ≤ c / (k : ℝ) := by rw [hcd, mul_div_cancel_left₀ _ hkpos.ne']
  rw [epochLossHat_eq_on_Icc b β τ hc hk hlo hhi,
    show c / (k : ℝ) = d by rw [hcd, mul_div_cancel_left₀ _ hkpos.ne']]
  calc
    b * d ^ (-β + epochExponent β τ (k + 1)) *
        (∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j)) *
        d ^ (-epochExponent β τ (k + 1))
      = b * (d ^ (-β + epochExponent β τ (k + 1)) * d ^ (-epochExponent β τ (k + 1))) *
          ∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j) := by ring
    _ = b * d ^ (-β) *
          ∏ j ∈ Finset.Icc 2 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ (-epochExponent β τ j) := by
        rw [← Real.rpow_add hd, show (-β + epochExponent β τ (k + 1)) +
          (-epochExponent β τ (k + 1)) = -β by ring]

/-- Equivalence of `epochLossHat` with the `(d_j / d_{j-1})` token-count product when `d_j = j * d`
and `c = k * d`. -/
theorem epochLossHat_eq_epoch_product (b β τ : ℝ) {c d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k)
    (hcd : c = (k : ℝ) * d) :
    epochLossHat b β τ c d =
      b * ((1 : ℝ) * d) ^ (-epochExponent β τ 1) *
        ∏ j ∈ Finset.Icc 2 k,
          (((j : ℝ) * d) / (((j - 1 : ℕ) : ℝ) * d)) ^ (-epochExponent β τ j) := by
  rw [epochLossHat_eq_of_eq_mul b β τ hd hk hcd, one_mul, epochExponent_one]
  congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    mul_div_mul_right _ _ hd.ne']

private lemma epochLossHat_eq_piece_on_pieceSet (b β τ : ℝ) {c : ℝ} (hc : 0 < c) (m : ℕ)
    {d : ℝ} (hd : d ∈ epochPieceSet c m) :
    epochLossHat b β τ c d = epochPiece b β τ c m d := by
  cases m with
  | zero =>
    rw [epochPieceSet, Set.mem_Ici] at hd
    rw [epochLossHat_of_le b β τ hd]; simp [epochPiece]
  | succ k =>
    rw [epochPieceSet_of_pos c (Nat.succ_pos k), Set.mem_Icc] at hd
    rw [epochLossHat_eq_on_Icc b β τ hc (Nat.succ_pos k) hd.1 hd.2,
      epochPiece_eq_fun b β τ c (Nat.succ_pos k), epochCoeff]; ring

private lemma epochLossHat_eq_piece_of_mem_Ioo (b β τ : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ x ∈ Set.Ioo (c / ((k : ℝ) + 1)) (c / (k : ℝ)),
      epochLossHat b β τ c x = epochPiece b β τ c k x := fun _ hx ↦
  epochLossHat_eq_piece_on_pieceSet b β τ hc k
    ((epochPieceSet_of_pos c hk).symm ▸ ⟨hx.1.le, hx.2.le⟩)

private lemma mem_epochPieceSet_idx {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    d ∈ epochPieceSet c (epochPieceIdx c d) := by
  by_cases hcd : c ≤ d
  · simp [epochPieceIdx, hcd, epochPieceSet, Set.mem_Ici]
  · have hdc : d < c := lt_of_not_ge hcd
    have hfl_ge : 1 ≤ Nat.floor (c / d) :=
      Nat.le_floor (by simpa using (one_le_div hd).mpr hdc.le)
    have hfl_lt : c / ((Nat.floor (c / d) : ℝ) + 1) < d := by
      have h1 := Nat.lt_floor_add_one (c / d); rw [div_lt_iff₀ hd] at h1
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hfl_le : d ≤ c / (Nat.floor (c / d) : ℝ) := by
      have h1 := Nat.floor_le (div_nonneg hc.le hd.le)
      exact (le_div_iff₀ (Nat.cast_pos.mpr hfl_ge)).mpr (by linarith [(le_div_iff₀ hd).mp h1])
    simp only [epochPieceIdx, hcd, ↓reduceIte]
    rw [epochPieceSet_of_pos c hfl_ge]
    exact ⟨hfl_lt.le, hfl_le⟩

private lemma epochPieceIdx_antitone {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    epochPieceIdx c y ≤ epochPieceIdx c x := by
  by_cases hcy : c ≤ y
  · simp [epochPieceIdx, hcy]
  · have hxc : x < c := hxy.trans_lt (lt_of_not_ge hcy)
    simp only [epochPieceIdx, hcy, not_le.mpr hxc, ↓reduceIte]
    exact Nat.floor_mono (div_le_div_of_nonneg_left hc.le hx hxy)

private lemma knot_mem_left (c : ℝ) (hc : 0 < c) (m : ℕ) :
    c / ((m : ℝ) + 1) ∈ epochPieceSet c (m + 1) := by
  rw [epochPieceSet_succ, Set.mem_Icc]
  exact ⟨div_le_div_of_nonneg_left hc.le (by positivity) (by linarith), le_rfl⟩

private lemma knot_mem_right (c : ℝ) (hc : 0 < c) (m : ℕ) :
    c / ((m : ℝ) + 1) ∈ epochPieceSet c m := by
  cases m with
  | zero => simp [epochPieceSet]
  | succ r =>
    rw [epochPieceSet_succ, Set.mem_Icc,
      show c / ((r + 1 : ℕ) + 1 : ℝ) = c / ((r : ℝ) + 2) by push_cast; ring_nf]
    refine ⟨le_rfl, div_le_div_of_nonneg_left hc.le (by positivity) ?_⟩
    linarith

private lemma knot_le_of_mem {c y : ℝ} (hc : 0 < c) {my m : ℕ} (hmy : my ≤ m)
    (hy : y ∈ epochPieceSet c my) : c / ((m : ℝ) + 1) ≤ y := by
  cases my with
  | zero => rw [epochPieceSet, Set.mem_Ici] at hy; exact (div_le_self hc.le (by linarith)).trans hy
  | succ r =>
    rw [epochPieceSet_succ, Set.mem_Icc] at hy
    exact (div_le_div_of_nonneg_left hc.le (by positivity)
      (by exact_mod_cast (by omega : r + 2 ≤ m + 1))).trans hy.1

/-- Strict positivity of `epochLossHat b β τ c d` for `b, c, d > 0`. -/
theorem epochLossHat_pos {b β τ c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < epochLossHat b β τ c d := by
  rw [epochLossHat_eq_piece_on_pieceSet b β τ hc _ (mem_epochPieceSet_idx hc hd)]
  exact epochPiece_pos hb hc hd _

private lemma hasDerivAt_epochPiece {b β τ c d : ℝ} (hd : 0 < d) (m : ℕ) :
    HasDerivAt (epochPiece b β τ c m) (epochPieceDeriv b β τ c m d) d := by
  cases m with
  | zero =>
    have h0 : epochPiece b β τ c 0 = fun _ ↦ b * c ^ (-β) := by ext x; simp [epochPiece]
    rw [h0]; simp only [epochPieceDeriv, ↓reduceIte]; exact hasDerivAt_const d (b * c ^ (-β))
  | succ k =>
    rw [epochPiece_eq_fun b β τ c (Nat.succ_pos k)]
    simp only [epochPieceDeriv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    simpa only [mul_assoc] using
      (Real.hasDerivAt_rpow_const (Or.inl hd.ne')).const_mul (epochCoeff b β τ c (k + 1))

private lemma epochPieceDeriv_eq {b β τ c d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    epochPieceDeriv b β τ c k d =
      ((-β + epochExponent β τ (k + 1)) / d) * epochPiece b β τ c k d := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  simp only [epochPieceDeriv, epochPiece, hk0, ↓reduceIte]; rw [Real.rpow_sub_one hd.ne']; ring

private lemma epochPieceDeriv_knot_lt {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ)
    (hc : 0 < c) (m : ℕ) :
    epochPieceDeriv b β τ c (m + 1) (c / ((m : ℝ) + 1)) <
      epochPieceDeriv b β τ c m (c / ((m : ℝ) + 1)) := by
  have hdpos : 0 < c / ((m : ℝ) + 1) := div_pos hc (by positivity)
  have hzeta : -β + epochExponent β τ (m + 2) < 0 := by
    have hlt := epochExponent_strictAnti hβ hτ (by omega : 1 < m + 2)
    rw [epochExponent_one] at hlt; linarith
  have hLpos := epochPiece_pos (b := b) (β := β) (τ := τ) hb hc hdpos (m + 1)
  rw [epochPieceDeriv_eq hdpos (Nat.succ_pos m)]
  cases m with
  | zero =>
    simp only [epochPieceDeriv, ↓reduceIte]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hzeta hdpos) hLpos
  | succ k =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hknot := epochPiece_succ_eq_at_knot b β τ hc (k + 1) hk1
    push_cast at hdpos hknot ⊢
    rw [epochPieceDeriv_eq hdpos hk1, hknot]
    refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ?_ hdpos)
      (epochPiece_pos (b := b) (β := β) (τ := τ) hb hc hdpos (k + 1))
    linarith [epochExponent_strictAnti hβ hτ (by omega : k + 2 < k + 3)]

/-- Inside each open interval `(c / (k + 1), c / k)` (`k ≥ 1`), `epochLossHat` is differentiable
with derivative `((-β + β_{k+1}) / d) * epochLossHat b β τ c d`. -/
theorem hasDerivAt_epochLossHat_of_mem_Ioo (b β τ : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : 1 ≤ k) {d : ℝ} (hd : d ∈ Set.Ioo (c / ((k : ℝ) + 1)) (c / (k : ℝ))) :
    HasDerivAt (epochLossHat b β τ c)
      (((-β + epochExponent β τ (k + 1)) / d) * epochLossHat b β τ c d) d := by
  have hdpos : 0 < d := lt_trans (div_pos hc (by positivity)) hd.1
  have heq := epochLossHat_eq_piece_of_mem_Ioo b β τ hc hk
  have hderiv := (hasDerivAt_epochPiece hdpos k).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hd) heq)
  rwa [epochPieceDeriv_eq hdpos hk, ← heq d hd] at hderiv

/-- Inside each open interval `(c / (k + 1), c / k)`, the first derivative of `epochLossHat` is
strictly negative. -/
theorem epochLossHat_deriv_neg_of_mem_Ioo {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ)
    (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) {d : ℝ}
    (hd : d ∈ Set.Ioo (c / ((k : ℝ) + 1)) (c / (k : ℝ))) :
    ((-β + epochExponent β τ (k + 1)) / d) * epochLossHat b β τ c d < 0 := by
  have hdpos : 0 < d := lt_trans (div_pos hc (by positivity)) hd.1
  have hzeta : -β + epochExponent β τ (k + 1) < 0 := by
    have hlt := epochExponent_strictAnti hβ hτ (by omega : 1 < k + 1)
    rw [epochExponent_one] at hlt; linarith
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hzeta hdpos) (epochLossHat_pos hb hc hdpos)

/-- Inside each open interval `(c / (k + 1), c / k)` (`k ≥ 1`), `epochLossHat` has positive second
derivative. -/
theorem hasDerivAt_deriv_epochLossHat_of_mem_Ioo {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hτ : 0 < τ) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) {d : ℝ}
    (hd : d ∈ Set.Ioo (c / ((k : ℝ) + 1)) (c / (k : ℝ))) :
    HasDerivAt (deriv (epochLossHat b β τ c))
      (((-β + epochExponent β τ (k + 1)) * (-β + epochExponent β τ (k + 1) - 1) / d ^ 2) *
        epochLossHat b β τ c d) d ∧
      0 < ((-β + epochExponent β τ (k + 1)) * (-β + epochExponent β τ (k + 1) - 1) / d ^ 2) *
        epochLossHat b β τ c d := by
  have hdpos : 0 < d := lt_trans (div_pos hc (by positivity)) hd.1
  have heq := epochLossHat_eq_piece_of_mem_Ioo b β τ hc hk
  have hderiv_eq : ∀ x ∈ Set.Ioo (c / ((k : ℝ) + 1)) (c / (k : ℝ)),
      deriv (epochLossHat b β τ c) x = epochPieceDeriv b β τ c k x := fun x hx ↦
    ((hasDerivAt_epochPiece (lt_trans (div_pos hc (by positivity)) hx.1) k).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) heq)).deriv
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  let ζ := -β + epochExponent β τ (k + 1)
  have h2 : HasDerivAt (epochPieceDeriv b β τ c k)
      (epochCoeff b β τ c k * ζ * ((ζ - 1) * d ^ (ζ - 1 - 1))) d := by
    rw [show epochPieceDeriv b β τ c k = fun x ↦ epochCoeff b β τ c k * ζ * x ^ (ζ - 1) from by
      ext x; simp [epochPieceDeriv, hk0, ζ]]
    exact (Real.hasDerivAt_rpow_const (Or.inl hdpos.ne')).const_mul (epochCoeff b β τ c k * ζ)
  have hval : epochCoeff b β τ c k * ζ * ((ζ - 1) * d ^ (ζ - 1 - 1)) =
      (ζ * (ζ - 1) / d ^ 2) * epochLossHat b β τ c d := by
    rw [heq d hd, epochPiece_eq_fun b β τ c hk, Real.rpow_sub_one hdpos.ne',
      Real.rpow_sub_one hdpos.ne']
    change epochCoeff b β τ c k * ζ * ((ζ - 1) * (d ^ ζ / d / d)) =
      (ζ * (ζ - 1) / d ^ 2) * (epochCoeff b β τ c k * d ^ ζ)
    field_simp [hdpos.ne']
  have hzeta : ζ < 0 := by
    have hlt := epochExponent_strictAnti hβ hτ (by omega : 1 < k + 1)
    rw [epochExponent_one] at hlt; dsimp [ζ]; linarith
  exact ⟨(h2.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hd)
    hderiv_eq)).congr_deriv hval,
    mul_pos (div_pos (by nlinarith) (sq_pos_of_pos hdpos)) (epochLossHat_pos hb hc hdpos)⟩

private lemma epochLossHat_knot_hasDerivWithinAt (b β τ : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : 1 ≤ k) :
    HasDerivWithinAt (epochLossHat b β τ c)
        (((-β + epochExponent β τ (k + 1)) / (c / (k : ℝ))) *
          epochLossHat b β τ c (c / (k : ℝ)))
        (Set.Iic (c / (k : ℝ))) (c / (k : ℝ)) ∧
      HasDerivWithinAt (epochLossHat b β τ c)
        (if k = 1 then 0
         else ((-β + epochExponent β τ k) / (c / (k : ℝ))) *
           epochLossHat b β τ c (c / (k : ℝ)))
        (Set.Ici (c / (k : ℝ))) (c / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdpos : 0 < c / (k : ℝ) := div_pos hc hkpos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hlo : c / ((k : ℝ) + 1) < c / (k : ℝ) := div_lt_div_of_pos_left hc hkpos (by linarith)
  have hleft_nhds : Set.Ioc (c / ((k : ℝ) + 1)) (c / (k : ℝ)) ∈ 𝓝[≤] (c / (k : ℝ)) := by
    rw [← Set.Iic_inter_Ioi]
    exact inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hlo)
  have hleft_eq : ∀ x ∈ Set.Ioc (c / ((k : ℝ) + 1)) (c / (k : ℝ)),
      epochLossHat b β τ c x = epochPiece b β τ c k x := fun x hx ↦
    epochLossHat_eq_piece_on_pieceSet b β τ hc k
      ((epochPieceSet_of_pos c hk).symm ▸ ⟨hx.1.le, hx.2⟩)
  have hleft_val : epochLossHat b β τ c (c / (k : ℝ)) = epochPiece b β τ c k (c / (k : ℝ)) :=
    epochLossHat_eq_piece_on_pieceSet b β τ hc k
      ((epochPieceSet_of_pos c hk).symm ▸ ⟨hlo.le, le_rfl⟩)
  have hleft_d : HasDerivWithinAt (epochLossHat b β τ c)
      (((-β + epochExponent β τ (k + 1)) / (c / (k : ℝ))) * epochLossHat b β τ c (c / (k : ℝ)))
      (Set.Iic (c / (k : ℝ))) (c / (k : ℝ)) := by
    have hd1 := (hasDerivAt_epochPiece (b := b) (β := β) (τ := τ) (c := c) hdpos k).hasDerivWithinAt
      (s := Set.Iic (c / (k : ℝ)))
    have hd2 := hd1.congr_of_eventuallyEq (Filter.eventually_of_mem hleft_nhds hleft_eq) hleft_val
    rwa [epochPieceDeriv_eq hdpos hk, ← hleft_val] at hd2
  refine ⟨hleft_d, ?_⟩
  split_ifs with hk1
  · subst hk1
    simpa using (hasDerivWithinAt_const c (Set.Ici c) (b * c ^ (-β))).congr
      (fun x hx ↦ epochLossHat_of_le b β τ hx) (epochLossHat_of_le b β τ le_rfl)
  · have hm1 : 1 ≤ m := by omega
    have hm_gt : c / (k : ℝ) < c / (m : ℝ) :=
      div_lt_div_of_pos_left hc (Nat.cast_pos.mpr hm1) (by exact_mod_cast (by omega : m < k))
    have hm_set : Set.Icc (c / (k : ℝ)) (c / (m : ℝ)) = epochPieceSet c m := by
      rw [epochPieceSet_of_pos c hm1, hm]; push_cast; rfl
    have hright_nhds : Set.Ico (c / (k : ℝ)) (c / (m : ℝ)) ∈ 𝓝[≥] (c / (k : ℝ)) :=
      inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hm_gt)
    have hright_eq : ∀ x ∈ Set.Ico (c / (k : ℝ)) (c / (m : ℝ)),
        epochLossHat b β τ c x = epochPiece b β τ c m x := fun x hx ↦
      epochLossHat_eq_piece_on_pieceSet b β τ hc m (hm_set ▸ ⟨hx.1, hx.2.le⟩)
    have hright_val : epochLossHat b β τ c (c / (k : ℝ)) = epochPiece b β τ c m (c / (k : ℝ)) :=
      epochLossHat_eq_piece_on_pieceSet b β τ hc m (hm_set ▸ ⟨le_rfl, hm_gt.le⟩)
    have hd1 := (hasDerivAt_epochPiece (b := b) (β := β) (τ := τ) (c := c) hdpos m).hasDerivWithinAt
      (s := Set.Ici (c / (k : ℝ)))
    have hd2 := hd1.congr_of_eventuallyEq (Filter.eventually_of_mem hright_nhds hright_eq)
      hright_val
    rwa [epochPieceDeriv_eq hdpos hm1, show epochExponent β τ (m + 1) = epochExponent β τ k by
      rw [hm], ← hright_val] at hd2

/-- Left derivative of `epochLossHat` at each knot `c / k` (`k ≥ 1`) and strict increase of slope
across the knot. -/
theorem epochLossHat_leftSlope_lt_rightSlope {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ)
    (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    HasDerivWithinAt (epochLossHat b β τ c)
        (((-β + epochExponent β τ (k + 1)) / (c / (k : ℝ))) *
          epochLossHat b β τ c (c / (k : ℝ)))
        (Set.Iic (c / (k : ℝ))) (c / (k : ℝ)) ∧
      (if k = 1 then
        HasDerivWithinAt (epochLossHat b β τ c) 0 (Set.Ici c) c ∧
          ((-β + epochExponent β τ 2) / c) * epochLossHat b β τ c c < 0
      else
        HasDerivWithinAt (epochLossHat b β τ c)
            (((-β + epochExponent β τ k) / (c / (k : ℝ))) *
              epochLossHat b β τ c (c / (k : ℝ)))
            (Set.Ici (c / (k : ℝ))) (c / (k : ℝ)) ∧
          ((-β + epochExponent β τ (k + 1)) / (c / (k : ℝ))) *
              epochLossHat b β τ c (c / (k : ℝ)) <
            ((-β + epochExponent β τ k) / (c / (k : ℝ))) *
              epochLossHat b β τ c (c / (k : ℝ))) := by
  have hkd := epochLossHat_knot_hasDerivWithinAt b β τ hc hk
  have hdpos : 0 < c / (k : ℝ) := div_pos hc (Nat.cast_pos.mpr hk)
  refine ⟨hkd.1, ?_⟩
  split_ifs with hk1
  · subst hk1
    have hLpos := epochLossHat_pos (β := β) (τ := τ) hb hc (by simpa using hdpos)
    have hzeta : -β + epochExponent β τ 2 < 0 := by
      have hlt := epochExponent_strictAnti hβ hτ (by omega : 1 < 2)
      rw [epochExponent_one] at hlt; linarith
    refine ⟨by simpa using hkd.2, mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hzeta
      (by simpa using hdpos)) hLpos⟩
  · refine ⟨by simpa [hk1] using hkd.2, mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right ?_ hdpos) (epochLossHat_pos hb hc hdpos)⟩
    linarith [epochExponent_strictAnti hβ hτ (by omega : k < k + 1)]

/-- **Continuity of `epochLossHat` on `(0, ∞)`**. -/
theorem continuousOn_epochLossHat (b β τ : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (epochLossHat b β τ c) (Set.Ioi 0) := by
  intro d hd
  have hdpos : 0 < d := Set.mem_Ioi.mp hd
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hcd : c < d
  · exact ((hasDerivAt_const d (b * c ^ (-β))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hcd)
        (fun _ hx ↦ epochLossHat_of_le b β τ (Set.mem_Ioi.mp hx).le))).continuousAt
  · by_cases hdc : d = c
    · subst hdc
      have hkd := epochLossHat_knot_hasDerivWithinAt b β τ hc (k := 1) le_rfl
      rw [Nat.cast_one, div_one] at hkd
      have hcw := hkd.1.continuousWithinAt.union (by simpa using hkd.2.continuousWithinAt)
      rw [Set.Iic_union_Ici] at hcw
      exact hcw.continuousAt Filter.univ_mem
    · have hltc : d < c := lt_of_le_of_ne (not_lt.mp hcd) hdc
      let k := Nat.floor (c / d)
      have hk : 1 ≤ k := Nat.le_floor (by simpa using (one_le_div hdpos).mpr hltc.le)
      have hlo : c / ((k : ℝ) + 1) < d := by
        have h1 := Nat.lt_floor_add_one (c / d); rw [div_lt_iff₀ hdpos] at h1
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hhi : d ≤ c / (k : ℝ) := by
        have h1 := Nat.floor_le (div_nonneg hc.le hdpos.le)
        exact (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (by linarith [(le_div_iff₀ hdpos).mp h1])
      rcases eq_or_lt_of_le hhi with heq | hlt
      · have hkd := epochLossHat_knot_hasDerivWithinAt b β τ hc hk
        have hcw := hkd.1.continuousWithinAt.union hkd.2.continuousWithinAt
        rw [Set.Iic_union_Ici] at hcw
        rw [heq]
        exact hcw.continuousAt Filter.univ_mem
      · exact (hasDerivAt_epochLossHat_of_mem_Ioo b β τ hc hk ⟨hlo, hlt⟩).continuousAt

private lemma convexOn_epochPiece {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ)
    (hc : 0 < c) (m : ℕ) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (epochPiece b β τ c m) := by
  cases m with
  | zero =>
    rw [show epochPiece b β τ c 0 = fun _ ↦ b * c ^ (-β) from by ext x; simp [epochPiece]]
    exact convexOn_const _ (convex_Ioi 0)
  | succ k =>
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (f' := epochPieceDeriv b β τ c (k + 1))
      (f'' := fun x ↦ epochCoeff b β τ c (k + 1) * (-β + epochExponent β τ (k + 2)) *
        ((-β + epochExponent β τ (k + 2) - 1) * x ^ (-β + epochExponent β τ (k + 2) - 1 - 1)))
      ?_ ?_ ?_ ?_
    · rw [epochPiece_eq_fun b β τ c (Nat.succ_pos k)]
      exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne')
    · intro x hx; rw [interior_Ioi] at hx; exact (hasDerivAt_epochPiece hx (k + 1)).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      rw [show epochPieceDeriv b β τ c (k + 1) = fun y ↦ epochCoeff b β τ c (k + 1) *
        (-β + epochExponent β τ (k + 2)) * y ^ (-β + epochExponent β τ (k + 2) - 1) from by
          ext y
          simp only [epochPieceDeriv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]]
      exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      have hzeta : -β + epochExponent β τ (k + 2) < 0 := by
        have hlt := epochExponent_strictAnti hβ hτ (by omega : 1 < k + 2)
        rw [epochExponent_one] at hlt; linarith
      have hcoeff : 0 < epochCoeff b β τ c (k + 1) := epochCoeff_pos hb hc (Nat.succ_pos k)
      have hprod : 0 ≤ (-β + epochExponent β τ (k + 2)) *
          ((-β + epochExponent β τ (k + 2)) - 1) := by nlinarith
      simpa only [mul_assoc] using mul_nonneg hcoeff.le
        (mul_nonneg hprod (Real.rpow_nonneg hx.le _))

private lemma slope_convex_comb {L : ℝ → ℝ} {x t y lo hi : ℝ} (hxt : x < t) (hty : t < y)
    (h1lo : lo ≤ (L t - L x) / (t - x)) (h1hi : (L t - L x) / (t - x) ≤ hi)
    (h2lo : lo ≤ (L y - L t) / (y - t)) (h2hi : (L y - L t) / (y - t) ≤ hi) :
    lo ≤ (L y - L x) / (y - x) ∧ (L y - L x) / (y - x) ≤ hi := by
  have hxy : x < y := hxt.trans hty
  have ha : 0 ≤ (t - x) / (y - x) := div_nonneg (sub_pos.mpr hxt).le (sub_pos.mpr hxy).le
  have hb : 0 ≤ (y - t) / (y - x) := div_nonneg (sub_pos.mpr hty).le (sub_pos.mpr hxy).le
  have hab : (t - x) / (y - x) + (y - t) / (y - x) = 1 := by
    field_simp [(sub_ne_zero.mpr hxy.ne')]; ring
  have hcomb : (L y - L x) / (y - x) =
      ((t - x) / (y - x)) * ((L t - L x) / (t - x)) +
        ((y - t) / (y - x)) * ((L y - L t) / (y - t)) := by
    field_simp [(sub_ne_zero.mpr hxt.ne'), (sub_ne_zero.mpr hty.ne'),
      (sub_ne_zero.mpr hxy.ne')]; ring
  rw [hcomb]
  have hlo1 := mul_le_mul_of_nonneg_left h1lo ha
  have hlo2 := mul_le_mul_of_nonneg_left h2lo hb
  have hhi1 := mul_le_mul_of_nonneg_left h1hi ha
  have hhi2 := mul_le_mul_of_nonneg_left h2hi hb
  have hml : ((t - x) / (y - x)) * lo + ((y - t) / (y - x)) * lo = lo := by
    rw [← add_mul, hab, one_mul]
  have hmh : ((t - x) / (y - x)) * hi + ((y - t) / (y - x)) * hi = hi := by
    rw [← add_mul, hab, one_mul]
  exact ⟨by linarith, by linarith⟩

private lemma slope_between_derivs_across_pieces {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hτ : 0 < τ) (hc : 0 < c) :
    ∀ n : ℕ, ∀ (my mx : ℕ), mx = my + n → ∀ {x y : ℝ},
      0 < x → 0 < y → x < y → x ∈ epochPieceSet c mx → y ∈ epochPieceSet c my →
      epochPieceDeriv b β τ c mx x ≤
          (epochLossHat b β τ c y - epochLossHat b β τ c x) / (y - x) ∧
        (epochLossHat b β τ c y - epochLossHat b β τ c x) / (y - x) ≤
          epochPieceDeriv b β τ c my y := by
  intro n
  induction n with
  | zero =>
    intro my mx hmx x y hxpos hypos hxy hxmem hymem
    rw [hmx, add_zero] at hxmem ⊢
    rw [epochLossHat_eq_piece_on_pieceSet b β τ hc my hymem,
      epochLossHat_eq_piece_on_pieceSet b β τ hc my hxmem]
    have hconv := convexOn_epochPiece hb hβ hτ hc my
    have hL := hconv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr hypos)
      hxy (hasDerivAt_epochPiece hxpos my)
    have hR := hconv.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr hypos)
      hxy (hasDerivAt_epochPiece hypos my)
    rw [slope_def_field] at hL hR; exact ⟨hL, hR⟩
  | succ n ih =>
    intro my mx hmx x y hxpos hypos hxy hxmem hymem
    obtain ⟨m, hm⟩ : ∃ m, mx = m + 1 := ⟨my + n, by omega⟩
    let t : ℝ := c / ((m : ℝ) + 1)
    have htpos : 0 < t := div_pos hc (by positivity)
    have hx_le_t : x ≤ t := by rw [hm, epochPieceSet_succ, Set.mem_Icc] at hxmem; exact hxmem.2
    have ht_le_y : t ≤ y := knot_le_of_mem hc (by omega) hymem
    have hknot : epochPieceDeriv b β τ c (m + 1) t ≤ epochPieceDeriv b β τ c m t := by
      simpa [t] using (epochPieceDeriv_knot_lt hb hβ hτ hc m).le
    rcases eq_or_lt_of_le hx_le_t with rfl | hxt
    · have hih := ih my m (by omega) hxpos hypos hxy (knot_mem_right c hc m) hymem
      exact ⟨hm ▸ hknot.trans hih.1, hih.2⟩
    · rcases eq_or_lt_of_le ht_le_y with rfl | hty
      · have hconv := convexOn_epochPiece hb hβ hτ hc (m + 1)
        have hL := hconv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr hypos)
          hxy (hasDerivAt_epochPiece hxpos (m + 1))
        have hR := hconv.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr hypos)
          hxy (hasDerivAt_epochPiece hypos (m + 1))
        rw [slope_def_field,
          ← epochLossHat_eq_piece_on_pieceSet b β τ hc (m + 1) (d := x) (hm ▸ hxmem),
          ← epochLossHat_eq_piece_on_pieceSet b β τ hc (m + 1) (d := t) (knot_mem_left c hc m)]
          at hL hR
        have hmy_eq : m = my := by
          by_contra hne
          cases my with
          | zero =>
            rw [epochPieceSet, Set.mem_Ici] at hymem
            linarith [div_lt_self hc (by exact_mod_cast (by omega : 1 < m + 1) : (1 : ℝ) < m + 1)]
          | succ r =>
            rw [epochPieceSet_succ, Set.mem_Icc] at hymem
            have hlt : t < c / ((r : ℝ) + 2) := div_lt_div_of_pos_left hc (by positivity)
              (by exact_mod_cast (by omega : r + 2 < m + 1))
            linarith
        subst hmy_eq; exact ⟨hm ▸ hL, hR.trans hknot⟩
      · have hconv := convexOn_epochPiece hb hβ hτ hc (m + 1)
        have h1L := hconv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr htpos)
          hxt (hasDerivAt_epochPiece hxpos (m + 1))
        have h1R := hconv.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr htpos)
          hxt (hasDerivAt_epochPiece htpos (m + 1))
        rw [slope_def_field,
          ← epochLossHat_eq_piece_on_pieceSet b β τ hc (m + 1) (d := x) (hm ▸ hxmem),
          ← epochLossHat_eq_piece_on_pieceSet b β τ hc (m + 1) (d := t) (knot_mem_left c hc m)]
          at h1L h1R
        have h2 := ih my m (by omega) htpos hypos hty (knot_mem_right c hc m) hymem
        have hmono_d := hconv.monotoneOn_deriv (fun z hz ↦ (hasDerivAt_epochPiece
          (Set.mem_Ioi.mp hz) (m + 1)).differentiableAt)
          (Set.mem_Ioi.mpr hxpos) (Set.mem_Ioi.mpr htpos) hxt.le
        rw [(hasDerivAt_epochPiece hxpos (m + 1)).deriv,
          (hasDerivAt_epochPiece htpos (m + 1)).deriv] at hmono_d
        exact slope_convex_comb hxt hty (hm ▸ h1L) (h1R.trans (hknot.trans (h2.1.trans h2.2)))
          (hm ▸ (hmono_d.trans hknot).trans h2.1) h2.2

/-- **Convexity of `epochLossHat` on `(0, ∞)`**. -/
theorem convexOn_epochLossHat {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ)
    (hc : 0 < c) : ConvexOn ℝ (Set.Ioi 0) (epochLossHat b β τ c) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ioi 0) ?_
  intro x y z hx hz hxy hyz
  have hxpos : 0 < x := Set.mem_Ioi.mp hx
  have hypos : 0 < y := hxpos.trans hxy
  have hzpos : 0 < z := Set.mem_Ioi.mp hz
  have hidx1 := epochPieceIdx_antitone hc hxpos hxy.le
  have hidx2 := epochPieceIdx_antitone hc hypos hyz.le
  have hleft := slope_between_derivs_across_pieces hb hβ hτ hc
    (epochPieceIdx c x - epochPieceIdx c y) (epochPieceIdx c y) (epochPieceIdx c x) (by omega)
    hxpos hypos hxy (mem_epochPieceSet_idx hc hxpos) (mem_epochPieceSet_idx hc hypos)
  have hright := slope_between_derivs_across_pieces hb hβ hτ hc
    (epochPieceIdx c y - epochPieceIdx c z) (epochPieceIdx c z) (epochPieceIdx c y) (by omega)
    hypos hzpos hyz (mem_epochPieceSet_idx hc hypos) (mem_epochPieceSet_idx hc hzpos)
  exact hleft.2.trans hright.1

/-- **Monotonicity of `epochLossHat` on `(0, ∞)`**. -/
theorem antitoneOn_epochLossHat {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ)
    (hc : 0 < c) : AntitoneOn (epochLossHat b β τ c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · have hxpos : 0 < x := Set.mem_Ioi.mp hx
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hidx := epochPieceIdx_antitone hc hxpos hxy
    have hslope := (slope_between_derivs_across_pieces hb hβ hτ hc
      (epochPieceIdx c x - epochPieceIdx c y) (epochPieceIdx c y) (epochPieceIdx c x) (by omega)
      hxpos hypos hlt (mem_epochPieceSet_idx hc hxpos) (mem_epochPieceSet_idx hc hypos)).2
    have hd_nonpos : epochPieceDeriv b β τ c (epochPieceIdx c y) y ≤ 0 := by
      cases hm : epochPieceIdx c y with
      | zero => simp [epochPieceDeriv]
      | succ k =>
        have hzeta : -β + epochExponent β τ (k + 2) < 0 := by
          have h1 := epochExponent_strictAnti hβ hτ (by omega : 1 < k + 2)
          rw [epochExponent_one] at h1; linarith
        simp only [epochPieceDeriv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (epochCoeff_pos hb hc (Nat.succ_pos k)).le hzeta.le)
          (Real.rpow_nonneg hypos.le _)
    have hdiv : (epochLossHat b β τ c y - epochLossHat b β τ c x) / (y - x) ≤ 0 :=
      hslope.trans hd_nonpos
    have hsub : epochLossHat b β τ c y - epochLossHat b β τ c x ≤ 0 := by
      have hm := mul_nonpos_of_nonpos_of_nonneg hdiv (sub_pos.mpr hlt).le
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hm
    linarith

/-- Monotonicity of `epochScalingValue` on nonempty subsets. -/
theorem epochScalingValue_mono_of_nonempty {E : Type*} (c' : ℝ) {b β τ c : ℝ} (hb : 0 < b)
    (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c) {X Y : Finset E} (hX : X.Nonempty) (hXY : X ⊆ Y) :
    epochScalingValue c' b β τ c X ≤ epochScalingValue c' b β τ c Y := by
  simp only [epochScalingValue_apply, sub_le_sub_iff_left]
  exact antitoneOn_epochLossHat hb hβ hτ hc (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hX.card_pos))
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hX.mono hXY).card_pos))
    (Nat.cast_le.mpr (Finset.card_le_card hXY))

/-- **Epoch-Scaling Diminishing Returns**: marginal returns
of `epochScalingValue` are antitone on nonempty nested sets. -/
theorem epochScalingValue_marginalReturn_antitone {E : Type*} [DecidableEq E] (c' : ℝ)
    {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c)
    {X Y : Finset E} (hX : X.Nonempty) (hXY : X ⊆ Y) {e : E} (he : e ∉ Y) :
    marginalReturn (epochScalingValue c' b β τ c) e Y ≤
      marginalReturn (epochScalingValue c' b β τ c) e X :=
  marginalReturn_antitone_const_sub_of_convexOn_Ioi c' (convexOn_epochLossHat hb hβ hτ hc)
    hX hXY he

/-- **Epoch-Scaling Submodularity**: `epochScalingValue`
satisfies the submodular inequality on pairs with nonempty intersection. -/
theorem epochScalingValue_submodular_of_nonempty_inter {E : Type*} [DecidableEq E] (c' : ℝ)
    {b β τ c : ℝ} (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c)
    {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    epochScalingValue c' b β τ c (S ∪ T) + epochScalingValue c' b β τ c (S ∩ T) ≤
      epochScalingValue c' b β τ c S + epochScalingValue c' b β τ c T :=
  submodular_const_sub_comp_card_of_convexOn_Ioi c' (convexOn_epochLossHat hb hβ hτ hc) hST

/-- **Epoch-Loss Supermodularity**: `epochLossHat` of cardinality satisfies the supermodular
inequality on pairs with nonempty intersection. -/
theorem epochLossHat_supermodular_of_nonempty_inter {E : Type*} [DecidableEq E] {b β τ c : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c)
    {S T : Finset E} (hST : (S ∩ T).Nonempty) :
    epochLossHat b β τ c (S.card : ℝ) + epochLossHat b β τ c (T.card : ℝ) ≤
      epochLossHat b β τ c ((S ∪ T).card : ℝ) + epochLossHat b β τ c ((S ∩ T).card : ℝ) :=
  supermodular_comp_card_of_convexOn_Ioi (convexOn_epochLossHat hb hβ hτ hc) hST

/-- **Shifted Epoch-Scaling Submodularity**: with positive
pseudocount `c₀ > 0`, `epochScalingValueShifted` is globally `TauCeti.IsSubmodular` on
`Finset E`. -/
theorem epochScalingValueShifted_isSubmodular {E : Type*} [DecidableEq E] (c' : ℝ) {b β τ c c₀ : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c) (hc₀ : 0 < c₀) :
    TauCeti.IsSubmodular (epochScalingValueShifted (E := E) c' b β τ c c₀) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ epochLossHat b β τ c (c₀ + x)) :=
    convexOn_shift_Ici hc₀ (convexOn_epochLossHat hb hβ hτ hc)
  rw [TauCeti.isSubmodular_def]; intro S T; simp only [epochScalingValueShifted_apply]
  exact (isSubmodular_const_sub_comp_card_of_convexOn c' hconv).apply S T

/-- With positive pseudocount `c₀ > 0`, `epochScalingValueShifted` is globally monotone. -/
theorem epochScalingValueShifted_mono {E : Type*} (c' : ℝ) {b β τ c c₀ : ℝ} (hb : 0 < b)
    (hβ : 0 < β) (hτ : 0 < τ) (hc : 0 < c) (hc₀ : 0 < c₀) :
    Monotone (epochScalingValueShifted (E := E) c' b β τ c c₀) := by
  intro X Y hXY
  simp only [epochScalingValueShifted_apply, sub_le_sub_iff_left]
  exact antitoneOn_epochLossHat hb hβ hτ hc (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity))
    (add_le_add_right (Nat.cast_le.mpr (Finset.card_le_card hXY)) c₀)

end EpochScaling

end Papers.arxiv_2605_29448
