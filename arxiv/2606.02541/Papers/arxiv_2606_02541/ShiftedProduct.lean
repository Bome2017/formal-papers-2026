module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Shifted Product Constructions

This module formalizes Section 4 (*Random Shifted Product Constructions*) of Jacob Fox and
Zach Hunter, *Three-color van der Waerden numbers grow super-exponentially* (`arXiv:2606.02541`),
proved under standard Lean axioms:

1. **Simple product coloring**: `simpleProductColoring`, `simpleProductColoringFin`, and
   monochromatic-$k$-AP avoidance (`simpleProductColoring_no_mono_ap`,
   `simpleProductColoringFin_no_mono_ap`).
2. **Random shifted product preserving color count and discrepancy**:
   `shiftedProduct_discrepancy_coloring` (and its `Finset.image`/`filter` variant
   `shiftedProduct_discrepancy_coloring_filter`), constructing an $r$-coloring of $H_1 \times H_2$
   with dense distinguished color and $\min(\delta_1 / 3, \delta_2) k$ discrepancy from two
   $r$-colorings with dense distinguished color and discrepancy $\delta_1 k, \delta_2 k$.
3. **Set-coloring-assisted random shifted product**: `shiftedProduct_setColoring_no_mono_ap`
   (and its arbitrary-dense-subset generalization
   `shiftedProduct_setColoring_no_mono_ap_of_subset`), combining an $s$-subset coloring of $H_1$
   with $k'$-element avoidance per progression and a $k$-AP-free $r$-coloring of $H_2$ dense on
   $s$ colors to obtain a $k$-AP-free $r$-coloring of $H_1 \times H_2$.

## Main declarations

- `Papers.arxiv_2606_02541.simpleProductColoring`: Cartesian product of two colorings.
- `Papers.arxiv_2606_02541.simpleProductColoringFin`: `Fin (r₁ * r₂)`-valued product coloring.
- `Papers.arxiv_2606_02541.simpleProductColoring_no_mono_ap`,
  `Papers.arxiv_2606_02541.simpleProductColoringFin_no_mono_ap`: avoidance of monochromatic
  $k$-term arithmetic progressions for product colorings.
- `Papers.arxiv_2606_02541.shiftedProduct_discrepancy_coloring`: random shifted product
  construction preserving $r$ colors, dense top color, and linear avoidance in $k$-APs.
- `Papers.arxiv_2606_02541.shiftedProduct_setColoring_no_mono_ap`: set-coloring-assisted random
  shifted product construction avoiding monochromatic $k$-APs in $r$ colors.

## Source correspondence

- `main_5_.tex` (`\label{sectionrspc}`, L492–548):
  - `\label{simpleproductcoloring}`: `simpleProductColoring_no_mono_ap`,
    `simpleProductColoring_no_mono_ap_color`, `simpleProductColoringFin_no_mono_ap`.
  - `\label{productlemma}`: `shiftedProduct_discrepancy_coloring`,
    `shiftedProduct_discrepancy_coloring_filter`.
  - `\label{productlemma4}`: `shiftedProduct_setColoring_no_mono_ap`,
    `shiftedProduct_setColoring_no_mono_ap_of_subset`,
    `shiftedProduct_setColoring_no_mono_ap_color`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Simple product coloring -/

section SimpleProduct

/-- The product coloring `(x₁, x₂) ↦ (c₁ x₁, c₂ x₂)` on `H₁ × H₂`. -/
def simpleProductColoring {H₁ H₂ κ₁ κ₂ : Type*} (c₁ : H₁ → κ₁) (c₂ : H₂ → κ₂) :
    H₁ × H₂ → κ₁ × κ₂ :=
  fun x ↦ (c₁ x.1, c₂ x.2)

/-- Definitional formula for `simpleProductColoring`. -/
theorem simpleProductColoring_def {H₁ H₂ κ₁ κ₂ : Type*} (c₁ : H₁ → κ₁) (c₂ : H₂ → κ₂) :
    simpleProductColoring c₁ c₂ = fun x ↦ (c₁ x.1, c₂ x.2) := rfl

/-- Evaluation formula for `simpleProductColoring`. -/
@[simp, grind =]
theorem simpleProductColoring_apply {H₁ H₂ κ₁ κ₂ : Type*} (c₁ : H₁ → κ₁) (c₂ : H₂ → κ₂)
    (x : H₁ × H₂) : simpleProductColoring c₁ c₂ x = (c₁ x.1, c₂ x.2) := rfl

/-- The `Fin (r₁ * r₂)`-valued product coloring on `H₁ × H₂` via `finProdFinEquiv`. -/
def simpleProductColoringFin {H₁ H₂ : Type*} {r₁ r₂ : ℕ} (c₁ : H₁ → Fin r₁) (c₂ : H₂ → Fin r₂) :
    H₁ × H₂ → Fin (r₁ * r₂) :=
  fun x ↦ finProdFinEquiv (c₁ x.1, c₂ x.2)

/-- Definitional formula for `simpleProductColoringFin`. -/
theorem simpleProductColoringFin_def {H₁ H₂ : Type*} {r₁ r₂ : ℕ} (c₁ : H₁ → Fin r₁)
    (c₂ : H₂ → Fin r₂) :
    simpleProductColoringFin c₁ c₂ = fun x ↦ finProdFinEquiv (c₁ x.1, c₂ x.2) := rfl

/-- Evaluation formula for `simpleProductColoringFin`. -/
@[simp, grind =]
theorem simpleProductColoringFin_apply {H₁ H₂ : Type*} {r₁ r₂ : ℕ} (c₁ : H₁ → Fin r₁)
    (c₂ : H₂ → Fin r₂) (x : H₁ × H₂) :
    simpleProductColoringFin c₁ c₂ x = finProdFinEquiv (c₁ x.1, c₂ x.2) := rfl

/-- For `1 ≤ k`, having no monochromatic `k`-AP is equivalent to avoiding every fixed color on
every `k`-AP. -/
theorem no_mono_ap_iff_forall_color {G κ : Type*} [AddCommMonoid G] {k : ℕ} (hk : 1 ≤ k)
    (c : G → κ) :
    (∀ a d : G, d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ c a) ↔
      (∀ (i : κ) (a d : G), d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ i) := by
  refine ⟨fun h i a d hd ↦ ?_, fun h a d hd ↦ h (c a) a d hd⟩
  by_cases hca : c a = i
  · obtain ⟨j, hj⟩ := h a d hd
    exact ⟨j, by rwa [hca] at hj⟩
  · exact ⟨⟨0, hk⟩, by simpa using hca⟩

/-- **Simple product coloring**: if `c₁` on `H₁` and `c₂` on `H₂` have no monochromatic `k`-term
arithmetic progressions, then `simpleProductColoring c₁ c₂` on `H₁ × H₂` has no monochromatic
`k`-term arithmetic progression. -/
theorem simpleProductColoring_no_mono_ap {k : ℕ} {H₁ H₂ κ₁ κ₂ : Type*} [AddCommMonoid H₁]
    [AddCommMonoid H₂] (hk : 1 ≤ k) {c₁ : H₁ → κ₁} {c₂ : H₂ → κ₂}
    (hc₁ : ∀ a d : H₁, d ≠ 0 → ∃ j : Fin k, c₁ (a + j.1 • d) ≠ c₁ a)
    (hc₂ : ∀ a d : H₂, d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ c₂ a) :
    ∀ a d : H₁ × H₂, d ≠ 0 →
      ∃ j : Fin k, simpleProductColoring c₁ c₂ (a + j.1 • d) ≠ simpleProductColoring c₁ c₂ a := by
  rw [no_mono_ap_iff_forall_color hk]
  intro ⟨i₁, i₂⟩ a d hd
  have hcomp : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hd (Prod.ext h0.1 h0.2)
  rcases hcomp with hd₁ | hd₂
  · obtain ⟨j, hj⟩ := (no_mono_ap_iff_forall_color hk c₁).mp hc₁ i₁ a.1 d.1 hd₁
    exact ⟨j, fun h ↦ hj (congrArg Prod.fst h)⟩
  · obtain ⟨j, hj⟩ := (no_mono_ap_iff_forall_color hk c₂).mp hc₂ i₂ a.2 d.2 hd₂
    exact ⟨j, fun h ↦ hj (congrArg Prod.snd h)⟩

/-- Color-class form of `simpleProductColoring_no_mono_ap`. -/
theorem simpleProductColoring_no_mono_ap_color {k : ℕ} {H₁ H₂ κ₁ κ₂ : Type*} [AddCommMonoid H₁]
    [AddCommMonoid H₂] (hk : 1 ≤ k) {c₁ : H₁ → κ₁} {c₂ : H₂ → κ₂}
    (hc₁ : ∀ (i : κ₁) (a d : H₁), d ≠ 0 → ∃ j : Fin k, c₁ (a + j.1 • d) ≠ i)
    (hc₂ : ∀ (i : κ₂) (a d : H₂), d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ i) :
    ∀ (i : κ₁ × κ₂) (a d : H₁ × H₂), d ≠ 0 →
      ∃ j : Fin k, simpleProductColoring c₁ c₂ (a + j.1 • d) ≠ i := by
  rw [← no_mono_ap_iff_forall_color hk]
  exact simpleProductColoring_no_mono_ap hk
    ((no_mono_ap_iff_forall_color hk c₁).mpr hc₁)
    ((no_mono_ap_iff_forall_color hk c₂).mpr hc₂)

/-- `Fin (r₁ * r₂)`-valued simple product coloring avoids monochromatic `k`-term arithmetic
progressions. -/
theorem simpleProductColoringFin_no_mono_ap {k r₁ r₂ : ℕ} {H₁ H₂ : Type*} [AddCommMonoid H₁]
    [AddCommMonoid H₂] (hk : 1 ≤ k) {c₁ : H₁ → Fin r₁} {c₂ : H₂ → Fin r₂}
    (hc₁ : ∀ a d : H₁, d ≠ 0 → ∃ j : Fin k, c₁ (a + j.1 • d) ≠ c₁ a)
    (hc₂ : ∀ a d : H₂, d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ c₂ a) :
    ∀ a d : H₁ × H₂, d ≠ 0 →
      ∃ j : Fin k,
        simpleProductColoringFin c₁ c₂ (a + j.1 • d) ≠ simpleProductColoringFin c₁ c₂ a := by
  intro a d hd
  obtain ⟨j, hj⟩ := simpleProductColoring_no_mono_ap hk hc₁ hc₂ a d hd
  exact ⟨j, fun h ↦ hj (finProdFinEquiv.injective h)⟩

/-- Color-class form of `simpleProductColoringFin_no_mono_ap`. -/
theorem simpleProductColoringFin_no_mono_ap_color {k r₁ r₂ : ℕ} {H₁ H₂ : Type*} [AddCommMonoid H₁]
    [AddCommMonoid H₂] (hk : 1 ≤ k) {c₁ : H₁ → Fin r₁} {c₂ : H₂ → Fin r₂}
    (hc₁ : ∀ (i : Fin r₁) (a d : H₁), d ≠ 0 → ∃ j : Fin k, c₁ (a + j.1 • d) ≠ i)
    (hc₂ : ∀ (i : Fin r₂) (a d : H₂), d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ i) :
    ∀ (i : Fin (r₁ * r₂)) (a d : H₁ × H₂), d ≠ 0 →
      ∃ j : Fin k, simpleProductColoringFin c₁ c₂ (a + j.1 • d) ≠ i := by
  rw [← no_mono_ap_iff_forall_color hk]
  exact simpleProductColoringFin_no_mono_ap hk
    ((no_mono_ap_iff_forall_color hk c₁).mpr hc₁)
    ((no_mono_ap_iff_forall_color hk c₂).mpr hc₂)

end SimpleProduct

/-! ### 2. Uniform independent fiber-shift probability helpers -/

section UniformShiftMeasure

private lemma uniformFinPMF_sum (N : ℕ) (hN : 0 < N) :
    ∑ _q : Fin N, (N : ℝ≥0∞)⁻¹ = 1 := by
  have hne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have htop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv_cancel hne htop]

private noncomputable def uniformFinPMF (N : ℕ) (hN : 0 < N) : PMF (Fin N) :=
  PMF.ofFintype (fun _ ↦ (N : ℝ≥0∞)⁻¹) (uniformFinPMF_sum N hN)

private lemma real_uniformFinPMF_eval (N : ℕ) (hN : 0 < N) (p : Fin N → Prop)
    [DecidablePred p] :
    (uniformFinPMF N hN).toMeasure.real {q : Fin N | p q} =
      ((Finset.univ.filter p).card : ℝ) / (N : ℝ) := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype]
  have hsum : (∑ q : Fin N, {q : Fin N | p q}.indicator (uniformFinPMF N hN) q) =
      (((Finset.univ.filter p).card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    have hterm : ∀ q : Fin N,
        {q : Fin N | p q}.indicator (uniformFinPMF N hN) q =
          if p q then (N : ℝ≥0∞)⁻¹ else 0 := fun q ↦ by
      by_cases hq : p q
      · simp only [Set.mem_ofPred_eq, hq, Set.indicator_of_mem, ↓reduceIte,
          uniformFinPMF, PMF.ofFintype_apply]
      · simp only [Set.mem_ofPred_eq, hq, not_false_eq_true, Set.indicator_of_notMem, ↓reduceIte]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma real_infinitePi_uniform_eval_all_le {H₁ H₂ : Type*} [Fintype H₂]
    (hN : 0 < Fintype.card H₂) (e₂ : H₂ ≃ Fin (Fintype.card H₂))
    (T : Finset H₁) (pred : H₁ → H₂ → Prop) [∀ x, DecidablePred (pred x)]
    {ε : ℝ}
    (hbound : ∀ x ∈ T,
      ((Finset.univ.filter fun y : H₂ ↦ pred x y).card : ℝ) ≤ ε * (Fintype.card H₂ : ℝ)) :
    (Measure.infinitePi (fun _ : H₁ ↦ (uniformFinPMF (Fintype.card H₂) hN).toMeasure)).real
        {ω : H₁ → Fin (Fintype.card H₂) | ∀ x ∈ T, pred x (e₂.symm (ω x))} ≤
      ε ^ T.card := by
  classical
  let μ0 : Measure (Fin (Fintype.card H₂)) := (uniformFinPMF (Fintype.card H₂) hN).toMeasure
  let P : Measure (H₁ → Fin (Fintype.card H₂)) := Measure.infinitePi (fun _ : H₁ ↦ μ0)
  let Ξ : H₁ → (H₁ → Fin (Fintype.card H₂)) → Fin (Fintype.card H₂) := fun x ω ↦ ω x
  have hind : iIndepFun Ξ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  let sets : H₁ → Set (Fin (Fintype.card H₂)) := fun x ↦ {q | pred x (e₂.symm q)}
  have hsets : ∀ x, x ∈ T → MeasurableSet (sets x) := fun _ _ ↦ trivial
  have heq : {ω : H₁ → Fin (Fintype.card H₂) | ∀ x ∈ T, pred x (e₂.symm (ω x))} =
      ⋂ x ∈ T, Ξ x ⁻¹' sets x := by
    ext ω
    simp [Ξ, sets]
  rw [measureReal_def, heq, hind.measure_inter_preimage_eq_mul T hsets, ENNReal.toReal_prod]
  have hN_pos : (0 : ℝ) < Fintype.card H₂ := Nat.cast_pos.mpr hN
  have hterm : ∀ x ∈ T, (P (Ξ x ⁻¹' sets x)).toReal ≤ ε := fun x hx ↦ by
    have hmap : P (Ξ x ⁻¹' sets x) = μ0 (sets x) := by
      rw [← Measure.map_apply (measurable_pi_apply x) (hsets x hx), Measure.infinitePi_map_eval]
    rw [hmap, ← measureReal_def]
    have heval := real_uniformFinPMF_eval (Fintype.card H₂) hN (fun q ↦ pred x (e₂.symm q))
    have hcard_eq : (Finset.univ.filter fun q : Fin (Fintype.card H₂) ↦ pred x (e₂.symm q)).card =
        (Finset.univ.filter fun y : H₂ ↦ pred x y).card := by
      refine Finset.card_bij (fun q _ ↦ e₂.symm q) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, hq.2⟩
      · intro q₁ _ q₂ _ hq
        exact e₂.symm.injective hq
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨e₂ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e₂.symm_apply_apply y⟩
        simpa [Equiv.symm_apply_apply] using hy.2
    rw [heval, hcard_eq]
    exact (div_le_iff₀ hN_pos).mpr (hbound x hx)
  have hnonneg : ∀ x ∈ T, 0 ≤ (P (Ξ x ⁻¹' sets x)).toReal := fun _ _ ↦ ENNReal.toReal_nonneg
  calc
    ∏ x ∈ T, (P (Ξ x ⁻¹' sets x)).toReal
      ≤ ∏ _x ∈ T, ε := Finset.prod_le_prod₀ hnonneg hterm
    _ = ε ^ T.card := by rw [Finset.prod_const]

end UniformShiftMeasure

/-! ### 3. Random shifted product coloring with discrepancy -/

section DiscrepancyProduct

private lemma shiftedProduct_top_color_dense
    {r : ℕ} (hr : 1 ≤ r) {ε₁ ε₂ : ℝ} (hε₁1 : ε₁ ≤ 1) (hε₂1 : ε₂ ≤ 1)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (c₁ : H₁ → Fin r) (c₂ : H₂ → Fin r)
    (hc₁_dense : 1 - ε₁ ≤
      ((Finset.univ.filter fun x : H₁ ↦ c₁ x = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
        (Fintype.card H₁ : ℝ))
    (hc₂_dense : 1 - ε₂ ≤
      ((Finset.univ.filter fun y : H₂ ↦ c₂ y = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
        (Fintype.card H₂ : ℝ))
    (yShift : H₁ → H₂) :
    let top : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    let c : H₁ × H₂ → Fin r := fun z ↦ Equiv.swap top (c₁ z.1) (c₂ (z.2 + yShift z.1))
    1 - (ε₁ + ε₂ - ε₁ * ε₂) ≤
      ((Finset.univ.filter fun z : H₁ × H₂ ↦ c z = top).card : ℝ) /
        (Fintype.card (H₁ × H₂) : ℝ) := by
  classical
  intro top c
  let F₁ : Finset H₁ := Finset.univ.filter fun x : H₁ ↦ c₁ x = top
  let F₂ : Finset H₂ := Finset.univ.filter fun y : H₂ ↦ c₂ y = top
  let φ : H₁ × H₂ ↪ H₁ × H₂ :=
    ⟨fun xy ↦ (xy.1, xy.2 - yShift xy.1), by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      subst hx
      exact Prod.ext rfl (sub_left_injective hy)⟩
  have hsub : (F₁ ×ˢ F₂).map φ ⊆ Finset.univ.filter fun z : H₁ × H₂ ↦ c z = top := by
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hx' : c₁ x = top := (Finset.mem_filter.mp hx).2
    have hy' : c₂ y = top := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change Equiv.swap top (c₁ x) (c₂ ((y - yShift x) + yShift x)) = top
    rw [sub_add_cancel, hy', Equiv.swap_apply_left, hx']
  have hcard_le : F₁.card * F₂.card ≤ (Finset.univ.filter fun z : H₁ × H₂ ↦ c z = top).card := by
    calc
      F₁.card * F₂.card = (F₁ ×ˢ F₂).card := (Finset.card_product F₁ F₂).symm
      _ = ((F₁ ×ˢ F₂).map φ).card := (Finset.card_map _).symm
      _ ≤ (Finset.univ.filter fun z : H₁ × H₂ ↦ c z = top).card := Finset.card_le_card hsub
  have hH₁_pos : (0 : ℝ) < Fintype.card H₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hH₂_pos : (0 : ℝ) < Fintype.card H₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hH_pos : (0 : ℝ) < Fintype.card (H₁ × H₂) := Nat.cast_pos.mpr Fintype.card_pos
  have hF₁ : (1 - ε₁) * (Fintype.card H₁ : ℝ) ≤ (F₁.card : ℝ) := (le_div_iff₀ hH₁_pos).mp hc₁_dense
  have hF₂ : (1 - ε₂) * (Fintype.card H₂ : ℝ) ≤ (F₂.card : ℝ) := (le_div_iff₀ hH₂_pos).mp hc₂_dense
  have h1ε₁ : 0 ≤ 1 - ε₁ := sub_nonneg.mpr hε₁1
  have h1ε₂ : 0 ≤ 1 - ε₂ := sub_nonneg.mpr hε₂1
  have hmul : (1 - ε₁) * (1 - ε₂) * (Fintype.card (H₁ × H₂) : ℝ) ≤
      (F₁.card : ℝ) * (F₂.card : ℝ) := by
    have hprod := mul_le_mul hF₁ hF₂ (by positivity) (by positivity)
    rw [Fintype.card_prod, Nat.cast_mul]
    linarith
  have hprod_eq : 1 - (ε₁ + ε₂ - ε₁ * ε₂) = (1 - ε₁) * (1 - ε₂) := by ring
  rw [le_div_iff₀ hH_pos, hprod_eq]
  exact hmul.trans (by exact_mod_cast hcard_le)

private lemma shiftedProduct_fiber_avoid
    {r k : ℕ} (hr : 1 ≤ r) {δ₂ : ℝ}
    {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    (c₁ : H₁ → Fin r) (c₂ : H₂ → Fin r)
    (hc₂_ap : ∀ (a d : H₂) (j : Fin r), d ≠ 0 →
      ∃ S : Finset H₂, (∀ y ∈ S, (∃ u : Fin k, a + u.1 • d = y) ∧ c₂ y ≠ j) ∧
        δ₂ * (k : ℝ) ≤ (S.card : ℝ))
    (yShift : H₁ → H₂)
    {a d : H₁ × H₂} (hd₁ : d.1 = 0) (hd₂ : d.2 ≠ 0) (j : Fin r) :
    let top : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    let c : H₁ × H₂ → Fin r := fun z ↦ Equiv.swap top (c₁ z.1) (c₂ (z.2 + yShift z.1))
    ∃ S : Finset (H₁ × H₂),
      (∀ z ∈ S, (∃ u : Fin k, a + u.1 • d = z) ∧ c z ≠ j) ∧ δ₂ * (k : ℝ) ≤ (S.card : ℝ) := by
  intro top c
  let π := Equiv.swap top (c₁ a.1)
  obtain ⟨S₂, hS₂_mem, hS₂_card⟩ := hc₂_ap (a.2 + yShift a.1) d.2 (π.symm j) hd₂
  let φ : H₂ ↪ H₁ × H₂ :=
    ⟨fun y ↦ (a.1, y - yShift a.1), fun y₁ y₂ h ↦ sub_left_injective (Prod.mk.inj h).2⟩
  refine ⟨S₂.map φ, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨⟨u, hu⟩, hcy⟩ := hS₂_mem y hy
    refine ⟨⟨u, Prod.ext ?_ ?_⟩, ?_⟩
    · change a.1 + u.1 • d.1 = a.1
      simp [hd₁]
    · change a.2 + u.1 • d.2 = y - yShift a.1
      rw [← hu]
      abel
    · intro heq
      apply hcy
      refine (Equiv.eq_symm_apply π).mpr ?_
      change π (c₂ ((y - yShift a.1) + yShift a.1)) = j at heq
      rwa [sub_add_cancel] at heq
  · simpa [Finset.card_map] using hS₂_card

/-- **Random shifted product construction (preserving color count and discrepancy)**: given
$r$-colorings $c_1, c_2$ of finite abelian groups $H_1, H_2$ such that every $k$-AP in $H_i$ has at
least $\delta_i k$ distinct elements avoiding any color and the distinguished top color has density
at least $1 - \varepsilon_i$ (valid for all $\varepsilon_1 \le 1$, $0 < \varepsilon_2 \le 1$,
$0 < \delta_1 \le 1$, $0 < \delta_2$), if
$\varepsilon_2^{-2\delta_1 k / 3} > r 2^k |H_1 \times H_2|^2$, then there exists an $r$-coloring
of $H_1 \times H_2$ in which the top color has density at least
$1 - (\varepsilon_1 + \varepsilon_2 - \varepsilon_1 \varepsilon_2)$ and every $k$-AP has at least
$\min(\delta_1 / 3, \delta_2) k$ distinct elements avoiding any color. -/
theorem shiftedProduct_discrepancy_coloring
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (hδ₂0 : 0 < δ₂)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (c₁ : H₁ → Fin r) (c₂ : H₂ → Fin r)
    (hc₁_ap : ∀ (a d : H₁) (j : Fin r), d ≠ 0 →
      ∃ S : Finset H₁, (∀ x ∈ S, (∃ u : Fin k, a + u.1 • d = x) ∧ c₁ x ≠ j) ∧
        δ₁ * (k : ℝ) ≤ (S.card : ℝ))
    (hc₂_ap : ∀ (a d : H₂) (j : Fin r), d ≠ 0 →
      ∃ S : Finset H₂, (∀ y ∈ S, (∃ u : Fin k, a + u.1 • d = y) ∧ c₂ y ≠ j) ∧
        δ₂ * (k : ℝ) ≤ (S.card : ℝ))
    (hc₁_dense : 1 - ε₁ ≤
      ((Finset.univ.filter fun x : H₁ ↦ c₁ x = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
        (Fintype.card H₁ : ℝ))
    (hc₂_dense : 1 - ε₂ ≤
      ((Finset.univ.filter fun y : H₂ ↦ c₂ y = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
        (Fintype.card H₂ : ℝ))
    (hbound : (r : ℝ) * (2 : ℝ) ^ k * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 <
      ε₂ ^ (-(2 * δ₁ * (k : ℝ) / 3))) :
    ∃ c : H₁ × H₂ → Fin r,
      1 - (ε₁ + ε₂ - ε₁ * ε₂) ≤
        ((Finset.univ.filter fun z : H₁ × H₂ ↦
          c z = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
          (Fintype.card (H₁ × H₂) : ℝ) ∧
      ∀ (a d : H₁ × H₂) (j : Fin r), d ≠ 0 →
        ∃ S : Finset (H₁ × H₂),
          (∀ z ∈ S, (∃ u : Fin k, a + u.1 • d = z) ∧ c z ≠ j) ∧
          min (δ₁ / 3) δ₂ * (k : ℝ) ≤ (S.card : ℝ) := by
  classical
  let N : ℕ := Fintype.card H₂
  have hN : 0 < N := Fintype.card_pos
  let e₂ : H₂ ≃ Fin N := Fintype.equivFin H₂
  let μ0 : Measure (Fin N) := (uniformFinPMF N hN).toMeasure
  let Ω := H₁ → Fin N
  let P : Measure Ω := Measure.infinitePi (fun _ : H₁ ↦ μ0)
  let top : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let coloring : Ω → H₁ × H₂ → Fin r :=
    fun ω z ↦ Equiv.swap top (c₁ z.1) (c₂ (z.2 + e₂.symm (ω z.1)))
  let δ : ℝ := min (δ₁ / 3) δ₂
  have hδ0 : 0 < δ := lt_min (div_pos hδ₁0 (by norm_num)) hδ₂0
  have hδ_le : δ ≤ δ₁ / 3 := min_le_left _ _
  let Bad : (H₁ × H₂) × (H₁ × H₂) → Fin r → Set Ω := fun ad j ↦
    {ω | ad.2 ≠ 0 ∧ ¬ ∃ S : Finset (H₁ × H₂),
      (∀ z ∈ S, (∃ u : Fin k, ad.1 + u.1 • ad.2 = z) ∧ coloring ω z ≠ j) ∧
        δ * (k : ℝ) ≤ (S.card : ℝ)}
  have hc₂_avoid_card : ∀ l : Fin r, l ≠ top →
      ((Finset.univ.filter fun y : H₂ ↦ c₂ y = l).card : ℝ) ≤ ε₂ * (N : ℝ) := by
    intro l hl
    have hsub : Finset.univ.filter (fun y : H₂ ↦ c₂ y = l) ⊆
        Finset.univ \ Finset.univ.filter (fun y : H₂ ↦ c₂ y = top) := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨Finset.mem_univ y, fun htop ↦ hl ?_⟩
      exact ((Finset.mem_filter.mp hy).2).symm.trans htop.2
    have hsum : (Finset.univ \ Finset.univ.filter (fun y : H₂ ↦ c₂ y = top)).card +
        (Finset.univ.filter (fun y : H₂ ↦ c₂ y = top)).card = N := by
      simpa [Finset.card_univ, N] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
          (Finset.univ.filter fun y : H₂ ↦ c₂ y = top))
    have htop_ge : (1 - ε₂) * (N : ℝ) ≤
        ((Finset.univ.filter fun y : H₂ ↦ c₂ y = top).card : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp hc₂_dense
    have hsum_real : ((Finset.univ \ Finset.univ.filter (fun y : H₂ ↦ c₂ y = top)).card : ℝ) +
        ((Finset.univ.filter (fun y : H₂ ↦ c₂ y = top)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum
    have hcard_le : ((Finset.univ.filter fun y : H₂ ↦ c₂ y = l).card : ℝ) ≤
        ((Finset.univ \ Finset.univ.filter (fun y : H₂ ↦ c₂ y = top)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hbad_le : ∀ (ad : (H₁ × H₂) × (H₁ × H₂)) (j : Fin r),
      P.real (Bad ad j) ≤ (2 : ℝ) ^ k * ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := by
    intro ⟨a, d⟩ j
    by_cases hd : d = 0
    · have hempty : Bad (a, d) j = ∅ := by
        ext ω
        simp [Bad, hd]
      rw [hempty, measureReal_empty]
      positivity
    · by_cases hd₁ : d.1 = 0
      · have hd₂ : d.2 ≠ 0 := fun h0 ↦ hd (Prod.ext hd₁ h0)
        have hempty : Bad (a, d) j = ∅ := by
          ext ω
          simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
            not_not]
          intro _
          obtain ⟨S, hS_mem, hS_card⟩ :=
            shiftedProduct_fiber_avoid hr c₁ c₂ hc₂_ap (fun x ↦ e₂.symm (ω x)) hd₁ hd₂ j
          exact ⟨S, hS_mem, le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Nat.cast_nonneg k)) hS_card⟩
        rw [hempty, measureReal_empty]
        positivity
      · obtain ⟨S₁, hS₁_mem, hS₁_card⟩ := hc₁_ap a.1 d.1 j hd₁
        let m : ℕ := Nat.ceil (δ₁ * (k : ℝ))
        have hm_le_S₁ : m ≤ S₁.card := Nat.ceil_le.mpr hS₁_card
        have hm_le_k : m ≤ k := by
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have : δ₁ * (k : ℝ) ≤ (k : ℝ) := mul_le_of_le_one_left hk_nn hδ₁1
          exact Nat.ceil_le.mpr this
        have hm_ge : δ₁ * (k : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
        obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ := Finset.exists_subset_card_eq hm_le_S₁
        let uOf : H₁ → Fin k := fun x ↦
          if hx : x ∈ S₁' then (hS₁_mem x (hS₁'_sub hx)).1.choose else ⟨0, hk⟩
        have huOf_spec : ∀ x ∈ S₁', a.1 + (uOf x).1 • d.1 = x := fun x hx ↦ by
          simp only [uOf, dite_eq_left hx]
          exact (hS₁_mem x (hS₁'_sub hx)).1.choose_spec
        let pt : H₁ → H₁ × H₂ := fun x ↦ (x, a.2 + (uOf x).1 • d.2)
        have hpt_inj : Function.Injective pt := fun x₁ x₂ h ↦ (Prod.mk.inj h).1
        have hpt_ap : ∀ x ∈ S₁', a + (uOf x).1 • d = pt x := fun x hx ↦
          Prod.ext (huOf_spec x hx) rfl
        let b : ℕ := Nat.floor (δ * (k : ℝ))
        have hb_le_real : (b : ℝ) ≤ δ * (k : ℝ) :=
          Nat.floor_le (mul_nonneg hδ0.le (Nat.cast_nonneg k))
        have hb_le_m : b ≤ m := by
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have h1 : (b : ℝ) ≤ (m : ℝ) := by
            calc
              (b : ℝ) ≤ δ * (k : ℝ) := hb_le_real
              _ ≤ (δ₁ / 3) * (k : ℝ) := mul_le_mul_of_nonneg_right hδ_le hk_nn
              _ ≤ δ₁ * (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hk_nn
              _ ≤ (m : ℝ) := hm_ge
          exact_mod_cast h1
        have hsub_ge : 2 * δ₁ * (k : ℝ) / 3 ≤ ((m - b : ℕ) : ℝ) := by
          rw [Nat.cast_sub hb_le_m]
          have h1 : δ * (k : ℝ) ≤ (δ₁ / 3) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg k)
          linarith
        have hBad_sub : Bad (a, d) j ⊆ ⋃ B ∈ S₁'.powersetCard b,
            {ω : Ω | ∀ x ∈ S₁' \ B, coloring ω (pt x) = j} := by
          intro ω hω
          obtain ⟨_, hno⟩ := hω
          let Gω : Finset H₁ := S₁'.filter fun x ↦ coloring ω (pt x) ≠ j
          have hGω_lt : (Gω.card : ℝ) < δ * (k : ℝ) := by
            by_contra hge
            push Not at hge
            apply hno
            refine ⟨Gω.map ⟨pt, hpt_inj⟩, ?_, ?_⟩
            · intro z hz
              obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
              have hx' := Finset.mem_filter.mp hx
              exact ⟨⟨uOf x, hpt_ap x hx'.1⟩, hx'.2⟩
            · simpa [Finset.card_map] using hge
          have hGω_le_b : Gω.card ≤ b := by
            exact_mod_cast (Nat.le_floor_iff (mul_nonneg hδ0.le (Nat.cast_nonneg k))).mpr hGω_lt.le
          have hdiff_ge : b - Gω.card ≤ (S₁' \ Gω).card := by
            have hsub_G : Gω ⊆ S₁' := Finset.filter_subset _ S₁'
            rw [Finset.card_sdiff_of_subset hsub_G, hS₁'_card]
            omega
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff_ge
          have hdisj : Disjoint Gω T :=
            Finset.disjoint_left.mpr fun x hxG hxT ↦ (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxG
          let B := Gω ∪ T
          have hB_sub : B ⊆ S₁' := Finset.union_subset (Finset.filter_subset _ S₁')
            (hT_sub.trans Finset.sdiff_subset)
          have hB_card : B.card = b := by
            rw [Finset.card_union_of_disjoint hdisj, hT_card]
            omega
          refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩) fun x hx ↦ ?_
          obtain ⟨hxS, hxB⟩ := Finset.mem_sdiff.mp hx
          have hxG : x ∉ Gω := fun hm ↦ hxB (Finset.mem_union_left T hm)
          by_contra hne
          exact hxG (Finset.mem_filter.mpr ⟨hxS, hne⟩)
        have hterm : ∀ B ∈ S₁'.powersetCard b,
            P.real {ω : Ω | ∀ x ∈ S₁' \ B, coloring ω (pt x) = j} ≤
              ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := by
          intro B hB
          have hB_mem := Finset.mem_powersetCard.mp hB
          let pred : H₁ → H₂ → Prop := fun x s ↦
            c₂ (a.2 + (uOf x).1 • d.2 + s) = (Equiv.swap top (c₁ x)).symm j
          have hset_eq : {ω : Ω | ∀ x ∈ S₁' \ B, coloring ω (pt x) = j} =
              {ω : Ω | ∀ x ∈ S₁' \ B, pred x (e₂.symm (ω x))} := by
            ext ω
            simp only [Set.mem_ofPred_eq, coloring, pt, pred]
            refine forall₂_congr fun x _ ↦ ?_
            exact (Equiv.eq_symm_apply _).symm
          have hfiber_le : ∀ x ∈ S₁' \ B,
              ((Finset.univ.filter fun s : H₂ ↦ pred x s).card : ℝ) ≤ ε₂ * (N : ℝ) := by
            intro x hx
            have hxS : x ∈ S₁' := (Finset.mem_sdiff.mp hx).1
            have hcx : c₁ x ≠ j := (hS₁_mem x (hS₁'_sub hxS)).2
            have hcol_ne : (Equiv.swap top (c₁ x)).symm j ≠ top := by
              intro heq
              apply hcx
              have h1 := congrArg (Equiv.swap top (c₁ x)) heq
              rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h1
              exact h1.symm
            let z₀ := a.2 + (uOf x).1 • d.2
            have hcard_shift : (Finset.univ.filter fun s : H₂ ↦ pred x s).card =
                (Finset.univ.filter fun y : H₂ ↦ c₂ y = (Equiv.swap top (c₁ x)).symm j).card := by
              refine Finset.card_bij (fun s _ ↦ z₀ + s) ?_ ?_ ?_
              · intro s hs
                rw [Finset.mem_filter] at hs ⊢
                exact ⟨Finset.mem_univ _, hs.2⟩
              · intro s₁ _ s₂ _ h
                exact add_left_cancel h
              · intro y hy
                rw [Finset.mem_filter] at hy
                refine ⟨y - z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel _ _⟩
                simpa [pred, z₀] using hy.2
            rw [hcard_shift]
            exact hc₂_avoid_card _ hcol_ne
          have hpi : P.real {ω : Ω | ∀ x ∈ S₁' \ B, pred x (e₂.symm (ω x))} ≤
              ε₂ ^ (S₁' \ B).card :=
            real_infinitePi_uniform_eval_all_le hN e₂ (S₁' \ B) pred hfiber_le
          have hcard_diff : (S₁' \ B).card = m - b := by
            rw [Finset.card_sdiff_of_subset hB_mem.1, hS₁'_card, hB_mem.2]
          rw [hset_eq]
          have hrpow : ε₂ ^ (m - b) ≤ ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hε₂0 hε₂1 hsub_ge
          exact (hpi.trans_eq (by rw [hcard_diff])).trans hrpow
        have hpow_card : ((S₁'.powersetCard b).card : ℝ) ≤ (2 : ℝ) ^ k := by
          have hsub_pow : S₁'.powersetCard b ⊆ S₁'.powerset := fun B hB ↦
            Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hB).1
          have h1 : (S₁'.powersetCard b).card ≤ 2 ^ k := by
            calc
              (S₁'.powersetCard b).card ≤ S₁'.powerset.card := Finset.card_le_card hsub_pow
              _ = 2 ^ S₁'.card := Finset.card_powerset S₁'
              _ = 2 ^ m := by rw [hS₁'_card]
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hm_le_k
          exact_mod_cast h1
        calc
          P.real (Bad (a, d) j)
            ≤ P.real (⋃ B ∈ S₁'.powersetCard b,
                {ω : Ω | ∀ x ∈ S₁' \ B, coloring ω (pt x) = j}) :=
              measureReal_mono hBad_sub (measure_ne_top P _)
          _ ≤ ∑ B ∈ S₁'.powersetCard b,
                P.real {ω : Ω | ∀ x ∈ S₁' \ B, coloring ω (pt x) = j} :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _B ∈ S₁'.powersetCard b, ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) :=
              Finset.sum_le_sum hterm
          _ = ((S₁'.powersetCard b).card : ℝ) * ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ k * ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hpow_card (Real.rpow_nonneg hε₂0.le _)
  let AllBad : Set Ω := ⋃ ad : (H₁ × H₂) × (H₁ × H₂), ⋃ j : Fin r, Bad ad j
  have hAllBad_lt : P.real AllBad < 1 := by
    have hsum_le : P.real AllBad ≤
        (r : ℝ) * (2 : ℝ) ^ k * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 *
          ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := by
      calc
        P.real AllBad
          ≤ ∑ ad : (H₁ × H₂) × (H₁ × H₂), P.real (⋃ j : Fin r, Bad ad j) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ ad : (H₁ × H₂) × (H₁ × H₂), ∑ j : Fin r, P.real (Bad ad j) :=
            Finset.sum_le_sum fun ad _ ↦ measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ad : (H₁ × H₂) × (H₁ × H₂), ∑ _j : Fin r,
              ((2 : ℝ) ^ k * ε₂ ^ (2 * δ₁ * (k : ℝ) / 3)) :=
            Finset.sum_le_sum fun ad _ ↦ Finset.sum_le_sum fun j _ ↦ hbad_le ad j
        _ = (r : ℝ) * (2 : ℝ) ^ k * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 *
              ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hexp_pos : 0 < ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) := Real.rpow_pos_of_pos hε₂0 _
    have hlt1 : (r : ℝ) * (2 : ℝ) ^ k * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 *
        ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) < 1 := by
      have hmul := mul_lt_mul_of_pos_right hbound hexp_pos
      have hinv : ε₂ ^ (-(2 * δ₁ * (k : ℝ) / 3)) * ε₂ ^ (2 * δ₁ * (k : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hε₂0, neg_add_cancel, Real.rpow_zero]
      exact hmul.trans_eq hinv
    exact hsum_le.trans_lt hlt1
  have hex : ∃ ω : Ω, ω ∉ AllBad := by
    by_contra hall
    push Not at hall
    have huniv : Set.univ ⊆ AllBad := fun ω _ ↦ hall ω
    have h1 : (1 : ℝ) ≤ P.real AllBad := by
      have hmono := measureReal_mono huniv (measure_ne_top P AllBad)
      rwa [measureReal_def, measure_univ, ENNReal.toReal_one] at hmono
    linarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨coloring ω, ?_, ?_⟩
  · exact shiftedProduct_top_color_dense hr hε₁1 hε₂1 c₁ c₂ hc₁_dense hc₂_dense
      (fun x ↦ e₂.symm (ω x))
  · intro a d j hd
    have hnot : ω ∉ Bad (a, d) j := fun hmem ↦
      hω (Set.mem_iUnion.mpr ⟨(a, d), Set.mem_iUnion.mpr ⟨j, hmem⟩⟩)
    simp only [Bad, Set.mem_ofPred_eq, not_and, not_not] at hnot
    exact hnot hd

/-- `Finset.image`/`Finset.filter` variant of `shiftedProduct_discrepancy_coloring` for groups
with `DecidableEq`. -/
theorem shiftedProduct_discrepancy_coloring_filter
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (hδ₂0 : 0 < δ₂)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [DecidableEq H₁]
    [AddCommGroup H₂] [Fintype H₂] [DecidableEq H₂]
    (c₁ : H₁ → Fin r) (c₂ : H₂ → Fin r)
    (hc₁_ap : ∀ (a d : H₁) (j : Fin r), d ≠ 0 →
      δ₁ * (k : ℝ) ≤
        (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c₁ · ≠ j)).card : ℝ))
    (hc₂_ap : ∀ (a d : H₂) (j : Fin r), d ≠ 0 →
      δ₂ * (k : ℝ) ≤
        (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c₂ · ≠ j)).card : ℝ))
    (hc₁_dense : 1 - ε₁ ≤
      ((Finset.univ.filter fun x : H₁ ↦ c₁ x = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
        (Fintype.card H₁ : ℝ))
    (hc₂_dense : 1 - ε₂ ≤
      ((Finset.univ.filter fun y : H₂ ↦ c₂ y = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
        (Fintype.card H₂ : ℝ))
    (hbound : (r : ℝ) * (2 : ℝ) ^ k * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 <
      ε₂ ^ (-(2 * δ₁ * (k : ℝ) / 3))) :
    ∃ c : H₁ × H₂ → Fin r,
      1 - (ε₁ + ε₂ - ε₁ * ε₂) ≤
        ((Finset.univ.filter fun z : H₁ × H₂ ↦
          c z = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).card : ℝ) /
          (Fintype.card (H₁ × H₂) : ℝ) ∧
      ∀ (a d : H₁ × H₂) (j : Fin r), d ≠ 0 →
        min (δ₁ / 3) δ₂ * (k : ℝ) ≤
          (((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · ≠ j)).card : ℝ) := by
  have hc₁' : ∀ (a d : H₁) (j : Fin r), d ≠ 0 →
      ∃ S : Finset H₁, (∀ x ∈ S, (∃ u : Fin k, a + u.1 • d = x) ∧ c₁ x ≠ j) ∧
        δ₁ * (k : ℝ) ≤ (S.card : ℝ) := fun a d j hd ↦ by
    refine ⟨(Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c₁ · ≠ j), fun x hx ↦ ?_,
      hc₁_ap a d j hd⟩
    obtain ⟨hx_img, hx_col⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
    exact ⟨⟨u, rfl⟩, hx_col⟩
  have hc₂' : ∀ (a d : H₂) (j : Fin r), d ≠ 0 →
      ∃ S : Finset H₂, (∀ y ∈ S, (∃ u : Fin k, a + u.1 • d = y) ∧ c₂ y ≠ j) ∧
        δ₂ * (k : ℝ) ≤ (S.card : ℝ) := fun a d j hd ↦ by
    refine ⟨(Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c₂ · ≠ j), fun y hy ↦ ?_,
      hc₂_ap a d j hd⟩
    obtain ⟨hy_img, hy_col⟩ := Finset.mem_filter.mp hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy_img
    exact ⟨⟨u, rfl⟩, hy_col⟩
  obtain ⟨c, hdense, hap⟩ := shiftedProduct_discrepancy_coloring hr hk hε₁1 hε₂0 hε₂1
    hδ₁0 hδ₁1 hδ₂0 c₁ c₂ hc₁' hc₂' hc₁_dense hc₂_dense hbound
  refine ⟨c, hdense, fun a d j hd ↦ ?_⟩
  obtain ⟨S, hS_mem, hS_card⟩ := hap a d j hd
  have hsub : S ⊆ (Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (c · ≠ j) := by
    intro z hz
    obtain ⟨⟨u, hu⟩, hcz⟩ := hS_mem z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩, hcz⟩
  exact hS_card.trans (by exact_mod_cast Finset.card_le_card hsub)

end DiscrepancyProduct

/-! ### 4. Set-coloring-assisted random shifted product -/

section SetColoringProduct

private noncomputable def permOfSubsetEq {r : ℕ} (T S : Finset (Fin r)) (hcard : T.card = S.card) :
    Equiv.Perm (Fin r) :=
  let hT_sub : Fintype.card {i : Fin r // i ∈ T} = Fintype.card {i : Fin r // i ∈ S} := by
    simpa [Fintype.card_coe] using hcard
  let hcompl_card : (Finset.univ \ T).card = (Finset.univ \ S).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    omega
  let hT_compl : Fintype.card {i : Fin r // i ∉ T} = Fintype.card {i : Fin r // i ∉ S} := by
    have hcard_eq : ∀ U : Finset (Fin r),
        Fintype.card {i : Fin r // i ∉ U} = (Finset.univ \ U).card := fun U ↦ by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp
    rw [hcard_eq T, hcard_eq S, hcompl_card]
  (Equiv.sumCompl (fun i : Fin r ↦ i ∈ T)).symm.trans
    ((Equiv.sumCongr (Fintype.equivOfCardEq hT_sub) (Fintype.equivOfCardEq hT_compl)).trans
      (Equiv.sumCompl (fun i : Fin r ↦ i ∈ S)))

private lemma permOfSubsetEq_mem_iff {r : ℕ} (T S : Finset (Fin r)) (hcard : T.card = S.card)
    (i : Fin r) : permOfSubsetEq T S hcard i ∈ S ↔ i ∈ T := by
  dsimp only [permOfSubsetEq, Equiv.trans_apply]
  by_cases hi : i ∈ T
  · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact iff_of_true (Subtype.prop _) hi
  · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]
    refine iff_of_false ?_ hi
    exact (Fintype.equivOfCardEq _ (⟨i, hi⟩ : {x : Fin r // x ∉ T}) : {x : Fin r // x ∉ S}).2

private lemma card_tailFin_eq {r s : ℕ} (hsr : s ≤ r) :
    (Finset.univ.filter fun i : Fin r ↦ r - s ≤ i.1).card = s := by
  conv_rhs => rw [← Finset.card_range s]
  refine Finset.card_bij (fun (i : Fin r) _ ↦ i.1 - (r - s)) ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ := (Finset.mem_filter.mp hi₁).2
    have h₂ := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by omega)
  · intro m hm
    have hm_lt := Finset.mem_range.mp hm
    refine ⟨⟨(r - s) + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by dsimp; omega⟩

/-- Generalization of `shiftedProduct_setColoring_no_mono_ap` where the dense color set in `c₂` is
an arbitrary `s`-element subset `T : Finset (Fin r)`. -/
theorem shiftedProduct_setColoring_no_mono_ap_of_subset
    {r k k' s : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (c₁ : H₁ → {S : Finset (Fin r) // S.card = s})
    (c₂ : H₂ → Fin r)
    (T : Finset (Fin r)) (hT_card : T.card = s)
    (hc₂_ap : ∀ a d : H₂, d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ c₂ a)
    (hc₁_ap : ∀ (a d : H₁) (i : Fin r), d ≠ 0 →
      ∃ S : Finset H₁, (∀ x ∈ S, (∃ u : Fin k, a + u.1 • d = x) ∧ i ∉ (c₁ x).1) ∧
        k' ≤ S.card)
    (hc₂_dense : 1 - ε ≤
      ((Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T).card : ℝ) / (Fintype.card H₂ : ℝ))
    (hbound : (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 < ε ^ (-(k' : ℝ))) :
    ∃ c : H₁ × H₂ → Fin r,
      ∀ a d : H₁ × H₂, d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ c a := by
  classical
  let N : ℕ := Fintype.card H₂
  have hN : 0 < N := Fintype.card_pos
  let e₂ : H₂ ≃ Fin N := Fintype.equivFin H₂
  let μ0 : Measure (Fin N) := (uniformFinPMF N hN).toMeasure
  let Ω := H₁ → Fin N
  let P : Measure Ω := Measure.infinitePi (fun _ : H₁ ↦ μ0)
  let σ : H₁ → Equiv.Perm (Fin r) := fun x ↦
    permOfSubsetEq T (c₁ x).1 (hT_card.trans (c₁ x).2.symm)
  let coloring : Ω → H₁ × H₂ → Fin r := fun ω z ↦ σ z.1 (c₂ (z.2 + e₂.symm (ω z.1)))
  have hnotT_le : ((Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T).card : ℝ) ≤ ε * (N : ℝ) := by
    have hdisj : Disjoint (Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T)
        (Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : (Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T) ∪
        (Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T) = Finset.univ := by
      ext y
      simp [em]
    have hsum_nat : (Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T).card +
        (Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T).card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsum : ((Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T).card : ℝ) +
        ((Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_nat
    have hdense : (1 - ε) * (N : ℝ) ≤
        ((Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T).card : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp hc₂_dense
    linarith
  let Bad : (H₁ × H₂) × (H₁ × H₂) → Fin r → Set Ω := fun ad i ↦
    {ω | ad.2 ≠ 0 ∧ ∀ u : Fin k, coloring ω (ad.1 + u.1 • ad.2) = i}
  have hbad_le : ∀ (ad : (H₁ × H₂) × (H₁ × H₂)) (i : Fin r),
      P.real (Bad ad i) ≤ ε ^ k' := by
    intro ⟨a, d⟩ i
    by_cases hd : d = 0
    · have hempty : Bad (a, d) i = ∅ := by
        ext ω
        simp [Bad, hd]
      rw [hempty, measureReal_empty]
      exact pow_nonneg hε.le k'
    · by_cases hd₁ : d.1 = 0
      · have hd₂ : d.2 ≠ 0 := fun h0 ↦ hd (Prod.ext hd₁ h0)
        have hempty : Bad (a, d) i = ∅ := by
          ext ω
          simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
            not_forall]
          intro _
          obtain ⟨j, hj⟩ := hc₂_ap (a.2 + e₂.symm (ω a.1)) d.2 hd₂
          have hj_ne : coloring ω (a + j.1 • d) ≠ coloring ω a := by
            intro heq
            apply hj
            have hfst : (a + j.1 • d).1 = a.1 := by simp [hd₁]
            simp only [coloring, hfst] at heq
            have h1 := (σ a.1).injective heq
            change c₂ (a.2 + j.1 • d.2 + e₂.symm (ω a.1)) = c₂ (a.2 + e₂.symm (ω a.1)) at h1
            rwa [add_right_comm] at h1
          by_cases h0 : coloring ω a = i
          · exact ⟨j, by rwa [h0] at hj_ne⟩
          · exact ⟨⟨0, hk⟩, by simpa using h0⟩
        rw [hempty, measureReal_empty]
        exact pow_nonneg hε.le k'
      · obtain ⟨S₁, hS₁_mem, hS₁_card⟩ := hc₁_ap a.1 d.1 i hd₁
        obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ := Finset.exists_subset_card_eq hS₁_card
        let uOf : H₁ → Fin k := fun x ↦
          if hx : x ∈ S₁' then (hS₁_mem x (hS₁'_sub hx)).1.choose else ⟨0, hk⟩
        have huOf_spec : ∀ x ∈ S₁', a.1 + (uOf x).1 • d.1 = x := fun x hx ↦ by
          simp only [uOf, dite_eq_left hx]
          exact (hS₁_mem x (hS₁'_sub hx)).1.choose_spec
        let pt : H₁ → H₁ × H₂ := fun x ↦ (x, a.2 + (uOf x).1 • d.2)
        have hpt_ap : ∀ x ∈ S₁', a + (uOf x).1 • d = pt x := fun x hx ↦
          Prod.ext (huOf_spec x hx) rfl
        have hBad_sub : Bad (a, d) i ⊆ {ω : Ω | ∀ x ∈ S₁', coloring ω (pt x) = i} := by
          intro ω hω x hx
          rw [← hpt_ap x hx]
          exact hω.2 (uOf x)
        let pred : H₁ → H₂ → Prop := fun x s ↦ σ x (c₂ (a.2 + (uOf x).1 • d.2 + s)) = i
        have hset_eq : {ω : Ω | ∀ x ∈ S₁', coloring ω (pt x) = i} =
            {ω : Ω | ∀ x ∈ S₁', pred x (e₂.symm (ω x))} := rfl
        have hfiber_le : ∀ x ∈ S₁',
            ((Finset.univ.filter fun s : H₂ ↦ pred x s).card : ℝ) ≤ ε * (N : ℝ) := by
          intro x hx
          have hnot_mem : i ∉ (c₁ x).1 := (hS₁_mem x (hS₁'_sub hx)).2
          let z₀ := a.2 + (uOf x).1 • d.2
          have hsub : (Finset.univ.filter fun s : H₂ ↦ pred x s).image (z₀ + ·) ⊆
              Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T := by
            intro y hy
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
            have hcol : σ x (c₂ (z₀ + s)) = i := (Finset.mem_filter.mp hs).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hT ↦ hnot_mem ?_⟩
            rw [← hcol]
            exact (permOfSubsetEq_mem_iff T (c₁ x).1 (hT_card.trans (c₁ x).2.symm) _).mpr hT
          have hcard_le : (Finset.univ.filter fun s : H₂ ↦ pred x s).card ≤
              (Finset.univ.filter fun y : H₂ ↦ c₂ y ∉ T).card := by
            rw [← Finset.card_image_of_injective _ (add_right_injective z₀)]
            exact Finset.card_le_card hsub
          exact (Nat.cast_le.mpr hcard_le).trans hnotT_le
        have hpi := real_infinitePi_uniform_eval_all_le hN e₂ S₁' pred hfiber_le
        rw [hS₁'_card, ← hset_eq] at hpi
        exact (measureReal_mono hBad_sub (measure_ne_top P _)).trans hpi
  let AllBad : Set Ω := ⋃ ad : (H₁ × H₂) × (H₁ × H₂), ⋃ i : Fin r, Bad ad i
  have hAllBad_lt : P.real AllBad < 1 := by
    have hsum_le : P.real AllBad ≤ (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 * ε ^ k' := by
      calc
        P.real AllBad
          ≤ ∑ ad : (H₁ × H₂) × (H₁ × H₂), P.real (⋃ i : Fin r, Bad ad i) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ ad : (H₁ × H₂) × (H₁ × H₂), ∑ i : Fin r, P.real (Bad ad i) :=
            Finset.sum_le_sum fun ad _ ↦ measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ad : (H₁ × H₂) × (H₁ × H₂), ∑ _i : Fin r, ε ^ k' :=
            Finset.sum_le_sum fun ad _ ↦ Finset.sum_le_sum fun i _ ↦ hbad_le ad i
        _ = (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 * ε ^ k' := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hexp_pos : 0 < ε ^ (k' : ℝ) := Real.rpow_pos_of_pos hε _
    have hlt1 : (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 * ε ^ k' < 1 := by
      have hmul := mul_lt_mul_of_pos_right hbound hexp_pos
      have hinv : ε ^ (-(k' : ℝ)) * ε ^ (k' : ℝ) = 1 := by
        rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
      simpa only [Real.rpow_natCast] using hmul.trans_eq hinv
    exact hsum_le.trans_lt hlt1
  have hex : ∃ ω : Ω, ω ∉ AllBad := by
    by_contra hall
    push Not at hall
    have huniv : Set.univ ⊆ AllBad := fun ω _ ↦ hall ω
    have h1 : (1 : ℝ) ≤ P.real AllBad := by
      have hmono := measureReal_mono huniv (measure_ne_top P AllBad)
      rwa [measureReal_def, measure_univ, ENNReal.toReal_one] at hmono
    linarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨coloring ω, fun a d hd ↦ ?_⟩
  have hnot : ω ∉ Bad (a, d) (coloring ω a) := fun hmem ↦
    hω (Set.mem_iUnion.mpr ⟨(a, d), Set.mem_iUnion.mpr ⟨coloring ω a, hmem⟩⟩)
  simp only [Bad, Set.mem_ofPred_eq, not_and, not_forall] at hnot
  exact hnot hd

/-- **Set-coloring-assisted random shifted product construction**: given an $s$-subset coloring
$c_1$ of $H_1$ avoiding every color at least $k'$ times in every $k$-AP, and a $k$-AP-free
$r$-coloring $c_2$ of $H_2$ whose top $s$ colors (`r - s ≤ (c₂ y).1`) have density at least
$1 - \varepsilon$ (valid for all `1 ≤ k`, `0 < ε`, and arbitrary `r, k', s`), if
$\varepsilon^{-k'} > r |H_1 \times H_2|^2$, then there exists a $k$-AP-free $r$-coloring of
$H_1 \times H_2$. -/
theorem shiftedProduct_setColoring_no_mono_ap
    {r k k' s : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (c₁ : H₁ → {S : Finset (Fin r) // S.card = s})
    (c₂ : H₂ → Fin r)
    (hc₂_ap : ∀ a d : H₂, d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ c₂ a)
    (hc₁_ap : ∀ (a d : H₁) (i : Fin r), d ≠ 0 →
      ∃ S : Finset H₁, (∀ x ∈ S, (∃ u : Fin k, a + u.1 • d = x) ∧ i ∉ (c₁ x).1) ∧
        k' ≤ S.card)
    (hc₂_dense : 1 - ε ≤
      ((Finset.univ.filter fun y : H₂ ↦ r - s ≤ (c₂ y).1).card : ℝ) /
        (Fintype.card H₂ : ℝ))
    (hbound : (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 < ε ^ (-(k' : ℝ))) :
    ∃ c : H₁ × H₂ → Fin r,
      ∀ a d : H₁ × H₂, d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ c a := by
  have hsr : s ≤ r := by
    have h0 := (c₁ 0).2
    have hle := Finset.card_le_univ (c₁ 0).1
    simpa [h0, Fintype.card_fin] using hle
  let T : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ r - s ≤ i.1
  have hc₂_dense' : 1 - ε ≤
      ((Finset.univ.filter fun y : H₂ ↦ c₂ y ∈ T).card : ℝ) / (Fintype.card H₂ : ℝ) := by
    simpa [T] using hc₂_dense
  exact shiftedProduct_setColoring_no_mono_ap_of_subset hk hε c₁ c₂ T
    (card_tailFin_eq hsr) hc₂_ap hc₁_ap hc₂_dense' hbound

/-- Color-class form of `shiftedProduct_setColoring_no_mono_ap`. -/
theorem shiftedProduct_setColoring_no_mono_ap_color
    {r k k' s : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]
    (c₁ : H₁ → {S : Finset (Fin r) // S.card = s})
    (c₂ : H₂ → Fin r)
    (hc₂_ap : ∀ (i : Fin r) (a d : H₂), d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ i)
    (hc₁_ap : ∀ (a d : H₁) (i : Fin r), d ≠ 0 →
      ∃ S : Finset H₁, (∀ x ∈ S, (∃ u : Fin k, a + u.1 • d = x) ∧ i ∉ (c₁ x).1) ∧
        k' ≤ S.card)
    (hc₂_dense : 1 - ε ≤
      ((Finset.univ.filter fun y : H₂ ↦ r - s ≤ (c₂ y).1).card : ℝ) /
        (Fintype.card H₂ : ℝ))
    (hbound : (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 < ε ^ (-(k' : ℝ))) :
    ∃ c : H₁ × H₂ → Fin r,
      ∀ (i : Fin r) (a d : H₁ × H₂), d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ i := by
  obtain ⟨c, hc⟩ := shiftedProduct_setColoring_no_mono_ap hk hε c₁ c₂
    ((no_mono_ap_iff_forall_color hk c₂).mpr hc₂_ap) hc₁_ap hc₂_dense hbound
  exact ⟨c, (no_mono_ap_iff_forall_color hk c).mp hc⟩

/-- `Finset.image`/`Finset.filter` variant of `shiftedProduct_setColoring_no_mono_ap` for groups
with `DecidableEq`. -/
theorem shiftedProduct_setColoring_no_mono_ap_filter
    {r k k' s : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε)
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Fintype H₁] [DecidableEq H₁] [AddCommGroup H₂] [Fintype H₂]
    (c₁ : H₁ → {S : Finset (Fin r) // S.card = s})
    (c₂ : H₂ → Fin r)
    (hc₂_ap : ∀ a d : H₂, d ≠ 0 → ∃ j : Fin k, c₂ (a + j.1 • d) ≠ c₂ a)
    (hc₁_ap : ∀ (a d : H₁) (i : Fin r), d ≠ 0 →
      k' ≤ ((Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (fun x ↦ i ∉ (c₁ x).1)).card)
    (hc₂_dense : 1 - ε ≤
      ((Finset.univ.filter fun y : H₂ ↦ r - s ≤ (c₂ y).1).card : ℝ) /
        (Fintype.card H₂ : ℝ))
    (hbound : (r : ℝ) * (Fintype.card (H₁ × H₂) : ℝ) ^ 2 < ε ^ (-(k' : ℝ))) :
    ∃ c : H₁ × H₂ → Fin r,
      ∀ a d : H₁ × H₂, d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ c a := by
  have hc₁' : ∀ (a d : H₁) (i : Fin r), d ≠ 0 →
      ∃ S : Finset H₁, (∀ x ∈ S, (∃ u : Fin k, a + u.1 • d = x) ∧ i ∉ (c₁ x).1) ∧
        k' ≤ S.card := fun a d i hd ↦ by
    refine ⟨(Finset.univ.image fun u : Fin k ↦ a + u.1 • d).filter (fun x ↦ i ∉ (c₁ x).1),
      fun x hx ↦ ?_, hc₁_ap a d i hd⟩
    obtain ⟨hx_img, hx_col⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
    exact ⟨⟨u, rfl⟩, hx_col⟩
  exact shiftedProduct_setColoring_no_mono_ap hk hε c₁ c₂ hc₂_ap hc₁' hc₂_dense hbound

end SetColoringProduct

end Papers.arxiv_2606_02541
