module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2606_22004.RowExchangeAndBranching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Infinite-Column Branching Limits

This module proves the infinite-column limits for Proposition 2.2 (`thm:branching-rule`,
equations `(2.8)` and `(2.9)`) of `arXiv:2606.22004` under the paper's exact contraction
assumption `(2.6)` (`eq:assumption1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22004.branching_rule_F_tendsto`: infinite-column limit (`N → ∞`) of the
  right-tail Cauchy branching rule for `F` and `G` (`eq:branching-rule`).
* `Papers.arxiv_2606_22004.branching_rule_FT_tendsto`: infinite-column limit (`N₁ → ∞`) of the
  dual left-tail Cauchy branching rule for `G` and `FT` (`eq:branching-rule-T`).

## Source correspondence

* `sections/two.tex` (lines 78-105): Proposition 2.2
  (`thm:branching-rule`) infinite-column limits `(2.8)` and `(2.9)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section AlgebraicBounds

private lemma tendsto_finset_sum_zero {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℕ → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using h1.add h2

private lemma prod_norm_le_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℂ) {B : ℝ}
    (hB : ∀ i ∈ s, ‖f i‖ ≤ B) : (∏ i ∈ s, ‖f i‖) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hB a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        ((norm_nonneg (f a)).trans (hB a (Finset.mem_insert_self a s)))

private lemma sq_sub_mul_sq_ne_zero' {u v r : ℂ} (hv : v ≠ 0)
    (huv : (u / v) ^ 2 - r ^ 2 ≠ 0) : u ^ 2 - r ^ 2 * v ^ 2 ≠ 0 := fun h ↦ huv <| by
  rw [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hv)]; exact sub_eq_zero.mp h

private lemma weight_ratio_eq {r α u z v : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (huv : (u / v) ^ 2 - r ^ 2 ≠ 0) :
    (weightW1 r α ((u / z) ^ 2) / weightW4 α ((u / z) ^ 2)) *
      (weightW4 α ((u / v) ^ 2) / weightW1 r α ((u / v) ^ 2)) =
      (u ^ 2 - r ^ 2 * z ^ 2) / (u ^ 2 - r ^ 2 * v ^ 2) := by
  have huv' := sq_sub_mul_sq_ne_zero' hv huv
  simp only [weightW1_apply, weightW4_apply]; field_simp [hr1, hα, hu, hz, hv, huv, huv']

private lemma contraction_bounds_single {r α u z v : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hu : u ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (hvz : 1 - (v / z) ^ 2 ≠ 0) (huv : (u / v) ^ 2 - r ^ 2 ≠ 0)
    {δ : ℝ} (hδ1 : δ < 1)
    (hA : ‖(weightW1 r α ((u / z) ^ 2) / weightW4 α ((u / z) ^ 2)) *
      (weightW4 α ((u / v) ^ 2) / weightW1 r α ((u / v) ^ 2))‖ ≤ δ) :
    0 ≤ δ ∧
      0 < ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ / (1 + δ) ∧
      ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ / (1 + δ) ≤ ‖u ^ 2 - r ^ 2 * v ^ 2‖ ∧
      ‖u ^ 2‖ ≤ ‖r ^ 2 * v ^ 2‖ + ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ / (1 - δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hA
  rw [weight_ratio_eq hr1 hα hu hz hv huv, norm_div] at hA
  have hden_pos : 0 < ‖u ^ 2 - r ^ 2 * v ^ 2‖ := norm_pos_iff.mpr (sq_sub_mul_sq_ne_zero' hv huv)
  have hnum : ‖u ^ 2 - r ^ 2 * z ^ 2‖ ≤ δ * ‖u ^ 2 - r ^ 2 * v ^ 2‖ := (div_le_iff₀ hden_pos).mp hA
  have hvz' : v ^ 2 - z ^ 2 ≠ 0 := fun h ↦ hvz <| by
    rw [div_pow, sub_eq_zero, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 hz)]; exact sub_eq_zero.mp h
  have hdiff_pos : 0 < ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero 2 hr0) hvz')
  have h1p : 0 < 1 + δ := by linarith
  have h1m : 0 < 1 - δ := by linarith
  have htri1 : ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ ≤ (1 + δ) * ‖u ^ 2 - r ^ 2 * v ^ 2‖ := by
    rw [show r ^ 2 * (v ^ 2 - z ^ 2) = (u ^ 2 - r ^ 2 * z ^ 2) - (u ^ 2 - r ^ 2 * v ^ 2) by ring]
    linarith [norm_sub_le (u ^ 2 - r ^ 2 * z ^ 2) (u ^ 2 - r ^ 2 * v ^ 2)]
  have htri2 : (1 - δ) * ‖u ^ 2 - r ^ 2 * v ^ 2‖ ≤ ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ := by
    have hle := norm_sub_le (u ^ 2 - r ^ 2 * z ^ 2) (r ^ 2 * (v ^ 2 - z ^ 2))
    have heq : (u ^ 2 - r ^ 2 * z ^ 2) - r ^ 2 * (v ^ 2 - z ^ 2) = u ^ 2 - r ^ 2 * v ^ 2 := by ring
    rw [heq] at hle; linarith
  have hden_ub : ‖u ^ 2 - r ^ 2 * v ^ 2‖ ≤ ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ / (1 - δ) :=
    (le_div_iff₀ h1m).mpr (by linarith)
  have hu2 : ‖u ^ 2‖ ≤ ‖r ^ 2 * v ^ 2‖ + ‖r ^ 2 * (v ^ 2 - z ^ 2)‖ / (1 - δ) := by
    rw [show u ^ 2 = (u ^ 2 - r ^ 2 * v ^ 2) + r ^ 2 * v ^ 2 by ring]
    linarith [norm_add_le (u ^ 2 - r ^ 2 * v ^ 2) (r ^ 2 * v ^ 2)]
  exact ⟨hδ0, div_pos hdiff_pos h1p, (div_le_iff₀ h1p).mpr (by linarith), hu2⟩

end AlgebraicBounds

section GaugeRescaledColumn

private noncomputable def lPrimeRescaled (r α u z : ℂ) (l b rt t : Bool) : ℂ :=
  u ^ (2 - boolNat l - boolNat rt) * vertexEntry (lPrimeMatrix r α (u / z)) l b rt t

private noncomputable def lRescaled (r α u v : ℂ) (l b rt t : Bool) : ℂ :=
  (u ^ (boolNat l + boolNat rt))⁻¹ * vertexEntry (lMatrix r α (u / v)) l b rt t

private lemma norm_lPrimeRescaled_le {r α z : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0) (hz : z ≠ 0) (U : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ℂ), u ≠ 0 → ‖u ^ 2‖ ≤ U → ∀ l b rt t : Bool,
      ‖lPrimeRescaled r α u z l b rt t‖ ≤ B := by
  let B : ℝ := max 1 (max ((U + ‖r ^ 2 * z ^ 2‖) / ‖1 - r ^ 2‖)
    (max (U / ‖α ^ 2‖) ‖r * z / α‖))
  refine ⟨B, le_trans zero_le_one (le_max_left _ _), fun u hu huU l b rt t ↦ ?_⟩
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  cases l <;> cases b <;> cases rt <;> cases t <;>
    simp only [lPrimeRescaled, lPrimeMatrix_def, vertexEntry_apply, sixVertexMatrix_apply,
      weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply,
      boolNat_false, boolNat_true, mul_zero, norm_zero] <;>
    try exact hB0
  · have hsimp : u ^ (2 - 0 - 0) * (α * ((u / z) ^ 2 - r ^ 2) / (1 - r ^ 2) /
        (α * (u / z) ^ 2)) = (u ^ 2 - r ^ 2 * z ^ 2) / (1 - r ^ 2) := by
      field_simp [hr1, hα, hu, hz]
    rw [hsimp, norm_div]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    exact div_le_div_of_nonneg_right
      ((norm_sub_le (u ^ 2) (r ^ 2 * z ^ 2)).trans (by linarith)) (norm_nonneg _)
  · have hsimp : u ^ (2 - 0 - 0) * ((u / z) ^ 2 / α / (α * (u / z) ^ 2)) = u ^ 2 / α ^ 2 := by
      field_simp [hα, hu, hz]
    rw [hsimp, norm_div]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact div_le_div_of_nonneg_right huU (norm_nonneg _)
  · have hsimp : u ^ (2 - 0 - 1) * (r * (u / z) / (α * (u / z) ^ 2)) = r * z / α := by
      field_simp [hα, hu, hz]; ring
    rw [hsimp]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hsimp : u ^ (2 - 1 - 0) * (r * (u / z) / (α * (u / z) ^ 2)) = r * z / α := by
      field_simp [hα, hu, hz]; ring
    rw [hsimp]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp only [Nat.sub_self, pow_zero, mul_one, norm_one]; exact le_max_left _ _

private lemma norm_lRescaled_le {r α v : ℂ}
    (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0) (hv : v ≠ 0) {U D : ℝ} (hU : 0 ≤ U) (hD : 0 < D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ℂ), u ≠ 0 → (u / v) ^ 2 - r ^ 2 ≠ 0 →
      ‖u ^ 2‖ ≤ U → D ≤ ‖u ^ 2 - r ^ 2 * v ^ 2‖ → ∀ l b rt t : Bool,
      ‖lRescaled r α u v l b rt t‖ ≤ B := by
  let B : ℝ := max 1 (max (U * ‖1 - r ^ 2‖ / (‖α ^ 2‖ * D))
    (max (‖r * v * (1 - r ^ 2)‖ / (‖α‖ * D)) (‖1 - r ^ 2‖ / D)))
  refine ⟨B, le_trans zero_le_one (le_max_left _ _), fun u hu huv huU huD l b rt t ↦ ?_⟩
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  have huv' : u ^ 2 - r ^ 2 * v ^ 2 ≠ 0 := sq_sub_mul_sq_ne_zero' hv huv
  cases l <;> cases b <;> cases rt <;> cases t <;>
    simp only [lRescaled, lMatrix_def, vertexEntry_apply, sixVertexMatrix_apply,
      weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply,
      boolNat_false, boolNat_true, mul_zero, norm_zero] <;>
    try exact hB0
  · simp only [add_zero, pow_zero, inv_one, mul_one, norm_one]; exact le_max_left _ _
  · have hsimp : (u ^ (0 + 0))⁻¹ * ((u / v) ^ 2 / α /
        (α * ((u / v) ^ 2 - r ^ 2) / (1 - r ^ 2))) =
        u ^ 2 * (1 - r ^ 2) / (α ^ 2 * (u ^ 2 - r ^ 2 * v ^ 2)) := by
      simp only [add_zero, pow_zero, inv_one, one_mul]; field_simp [hr1, hα, hv, huv, huv']
    rw [hsimp, norm_div, norm_mul, norm_mul]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hα2 : 0 < ‖α ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hα)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right huU (norm_nonneg _))
      (mul_pos hα2 hD) (mul_le_mul_of_nonneg_left huD hα2.le)
  · have hsimp : (u ^ (0 + 1))⁻¹ * (r * (u / v) /
        (α * ((u / v) ^ 2 - r ^ 2) / (1 - r ^ 2))) =
        r * v * (1 - r ^ 2) / (α * (u ^ 2 - r ^ 2 * v ^ 2)) := by
      field_simp [hr1, hα, hu, hv, huv, huv']; ring
    rw [hsimp, norm_div, norm_mul α]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hαp hD)
      (mul_le_mul_of_nonneg_left huD hαp.le)
  · have hsimp : (u ^ (1 + 0))⁻¹ * (r * (u / v) /
        (α * ((u / v) ^ 2 - r ^ 2) / (1 - r ^ 2))) =
        r * v * (1 - r ^ 2) / (α * (u ^ 2 - r ^ 2 * v ^ 2)) := by
      field_simp [hr1, hα, hu, hv, huv, huv']; ring
    rw [hsimp, norm_div, norm_mul α]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hαp hD)
      (mul_le_mul_of_nonneg_left huD hαp.le)
  · have hsimp : (u ^ (1 + 1))⁻¹ * (α * (u / v) ^ 2 /
        (α * ((u / v) ^ 2 - r ^ 2) / (1 - r ^ 2))) =
        (1 - r ^ 2) / (u ^ 2 - r ^ 2 * v ^ 2) := by
      field_simp [hr1, hα, hu, hv, huv, huv']
    rw [hsimp, norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hD huD).trans
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private def countTrue {R : ℕ} (h : Fin R → Bool) : ℕ :=
  ∑ i : Fin R, boolNat (h i)

private lemma countTrue_eq_card {R : ℕ} (h : Fin R → Bool) :
    countTrue h = (Finset.univ.filter fun i : Fin R ↦ h i = true).card := by
  simp only [countTrue, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ by cases h i <;> simp

private lemma rowSpecVerts_col_eq {r α : ℂ} {k M N : ℕ} (u : Fin N → ℂ)
    (zRt : Fin k → ℂ) (vRt : Fin M → ℂ) (spec : Fin k ⊕ Fin M) (j : Fin N) :
    rowSpecVerts r α u zRt vRt spec j =
      rowSpecVerts r α (fun _ : Fin 1 ↦ u j) zRt vRt spec 0 := by
  cases spec <;> simp [rowSpecVerts_def]

private lemma rowSpecVerts_particle_conservation {r α : ℂ} {k M N : ℕ} (u : Fin N → ℂ)
    (zRt : Fin k → ℂ) (vRt : Fin M → ℂ) (spec : Fin k ⊕ Fin M) (j : Fin N)
    {l b rt t : Bool} (h : vertexEntry (rowSpecVerts r α u zRt vRt spec j) l b rt t ≠ 0) :
    boolNat l + boolNat b = boolNat rt + boolNat t := by
  have hc : (if l then 1 else 0 : ℕ) + (if b then 1 else 0) =
      (if rt then 1 else 0) + (if t then 1 else 0) := by
    cases spec <;> simp only [rowSpecVerts_def] at h
    · exact lPrimeMatrix_particle_conservation h
    · exact lMatrix_particle_conservation h
  cases l <;> cases b <;> cases rt <;> cases t <;> simp_all

private lemma rowTransfer_one {K : Type*} [Field K]
    (M : Fin 1 → Matrix (Bool × Bool) (Bool × Bool) K) (lBC rBC : Bool) (bot top : Fin 1 → Bool) :
    rowTransfer 1 M lBC rBC bot top = vertexEntry (M 0) lBC (bot 0) rBC (top 0) := by
  rw [rowTransfer_succ]; simp [rowTransfer_zero]

private lemma rectPartition_zero_cols {K : Type*} [Field K] (R : ℕ)
    (verts : Fin R → Fin 0 → Matrix (Bool × Bool) (Bool × Bool) K) (hL hR : Fin R → Bool) :
    rectPartition R 0 verts hL hR (fun _ ↦ false) (fun _ ↦ false) =
      if hL = hR then 1 else 0 := by
  induction R with
  | zero => simp [show hL = hR from funext fun i ↦ i.elim0]
  | succ r ih =>
      simp only [rectPartition_succ, rowTransfer_zero]
      have hmid : (∑ mid : Fin 0 → Bool, (if hL 0 = hR 0 then (1 : K) else 0) *
          rectPartition r 0 (fun i ↦ verts i.succ) (fun i ↦ hL i.succ) (fun i ↦ hR i.succ)
            (fun _ ↦ false) mid) = (if hL 0 = hR 0 then (1 : K) else 0) *
          rectPartition r 0 (fun i ↦ verts i.succ) (fun i ↦ hL i.succ) (fun i ↦ hR i.succ)
            (fun _ ↦ false) (fun _ ↦ false) := by
        rw [Finset.sum_eq_single (fun _ ↦ false)]
        · intro m _ hm; exact absurd (funext fun j ↦ j.elim0) hm
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hmid, ih (fun i ↦ verts i.succ) (fun i ↦ hL i.succ) (fun i ↦ hR i.succ)]
      by_cases h0' : hL 0 = hR 0 <;>
        by_cases ht : (fun i : Fin r ↦ hL i.succ) = (fun i ↦ hR i.succ)
      · have heq : hL = hR := funext (Fin.cases h0' fun i ↦ congr_fun ht i); simp [heq]
      · have hne' : hL ≠ hR := fun h ↦ ht (funext fun i ↦ congr_fun h i.succ)
        simp [h0', ht, hne']
      · have hne' : hL ≠ hR := fun h ↦ h0' (congr_fun h 0); simp [h0', ht, hne']
      · have hne' : hL ≠ hR := fun h ↦ h0' (congr_fun h 0); simp [h0', ht, hne']

private lemma rectPartition_one_col {K : Type*} [Field K] (R : ℕ)
    (colV : Fin R → Matrix (Bool × Bool) (Bool × Bool) K)
    (hL hR : Fin R → Bool) (bot top : Bool) :
    rectPartition R 1 (fun i _ ↦ colV i) hL hR (fun _ ↦ bot) (fun _ ↦ top) =
      ∑ v : Fin (R + 1) → Bool,
        if v 0 = top ∧ v ⟨R, Nat.lt_succ_self R⟩ = bot then
          ∏ i : Fin R, vertexEntry (colV i) (hL i) (v i.succ) (hR i) (v i.castSucc)
        else 0 := by
  induction R generalizing top with
  | zero =>
      simp only [rectPartition_zero]
      have hbt : ((fun _ : Fin 1 ↦ bot) = (fun _ : Fin 1 ↦ top)) ↔ bot = top :=
        ⟨fun h ↦ congr_fun h 0, fun h ↦ by rw [h]⟩
      simp only [hbt]
      let e : (Fin 1 → Bool) ≃ Bool :=
        ⟨fun v ↦ v 0, fun b _ ↦ b, fun v ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e _ (fun b ↦ if b = top ∧ b = bot then (1 : K) else 0)
        (fun v ↦ by have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl; simp [e, h0]),
        Fintype.sum_bool]
      cases bot <;> cases top <;> simp
  | succ r ih =>
      rw [rectPartition_succ]
      let e1 : (Fin 1 → Bool) ≃ Bool :=
        ⟨fun m ↦ m 0, fun b _ ↦ b, fun m ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e1 _ (fun b ↦
        vertexEntry (colV 0) (hL 0) b (hR 0) top *
          rectPartition r 1 (fun i _ ↦ colV i.succ) (fun i ↦ hL i.succ) (fun i ↦ hR i.succ)
            (fun _ ↦ bot) (fun _ ↦ b))
        (fun m ↦ by
          have hm : m = fun _ ↦ e1 m := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
          rw [rowTransfer_one]; conv_lhs => rw [hm]; rfl)]
      simp_rw [ih, Finset.mul_sum]
      let e2 : (Fin (r + 2) → Bool) ≃ Bool × (Fin (r + 1) → Bool) :=
        ⟨fun v ↦ (v 0, Fin.tail v), fun p ↦ Fin.cons p.1 p.2,
         fun v ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun p ↦ by ext <;> simp⟩
      symm
      rw [Fintype.sum_equiv e2 _ (fun p ↦
        if p.1 = top ∧ p.2 ⟨r, Nat.lt_succ_self r⟩ = bot then
          vertexEntry (colV 0) (hL 0) (p.2 0) (hR 0) p.1 *
            ∏ i : Fin r,
              vertexEntry (colV i.succ) (hL i.succ) (p.2 i.succ) (hR i.succ) (p.2 i.castSucc)
        else 0) (fun v ↦ by
          have hlast : v ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ =
              (Fin.tail v) ⟨r, Nat.lt_succ_self r⟩ := rfl
          have h0 : (e2 v).1 = v 0 := rfl; have h2 : (e2 v).2 = Fin.tail v := rfl
          rw [h0, h2, hlast, Fin.prod_univ_succ]; rfl),
        Fintype.sum_prod_type, Finset.sum_eq_single top]
      · simp only [true_and]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single (w 0)]
        · by_cases hw : w ⟨r, Nat.lt_succ_self r⟩ = bot <;> simp [hw]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha; exact Finset.sum_eq_zero fun w _ ↦ by simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma gauge_prod_eq_one {k M : ℕ}
    (xs : List ((Fin k ⊕ Fin M) × Bool × Bool))
    (hLcnt : (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k)
    {u : ℂ} (hu : u ≠ 0) (hL hR : Fin xs.length → Bool)
    (hcL : countTrue hL = k) (hcR : countTrue hR = k) :
    (∏ i : Fin xs.length,
      if xs[i.1].1.isLeft then u ^ (2 - boolNat (hL i) - boolNat (hR i))
      else (u ^ (boolNat (hL i) + boolNat (hR i)))⁻¹) = 1 := by
  let S := Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft
  let T := Finset.univ.filter fun i : Fin xs.length ↦ ¬ xs[i.1].1.isLeft
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin xs.length ↦ xs[i.1].1.isLeft)]
  have h1 : (∏ i ∈ S, if xs[i.1].1.isLeft then u ^ (2 - boolNat (hL i) - boolNat (hR i))
      else (u ^ (boolNat (hL i) + boolNat (hR i)))⁻¹) =
      u ^ (∑ i ∈ S, (2 - boolNat (hL i) - boolNat (hR i))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∏ i ∈ T, if xs[i.1].1.isLeft then u ^ (2 - boolNat (hL i) - boolNat (hR i))
      else (u ^ (boolNat (hL i) + boolNat (hR i)))⁻¹) =
      (u ^ (∑ i ∈ T, (boolNat (hL i) + boolNat (hR i))))⁻¹ := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2]
  have hexp : (∑ i ∈ S, (2 - boolNat (hL i) - boolNat (hR i))) =
      ∑ i ∈ T, (boolNat (hL i) + boolNat (hR i)) := by
    have hS : (∑ i ∈ S, (2 - boolNat (hL i) - boolNat (hR i))) +
        ∑ i ∈ S, (boolNat (hL i) + boolNat (hR i)) = 2 * k := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i ∈ S,
          (2 - boolNat (hL i) - boolNat (hR i)) + (boolNat (hL i) + boolNat (hR i)) = 2 := by
        intro i _; cases hL i <;> cases hR i <;> simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hLcnt, mul_comm]
    have hST : (∑ i ∈ S, (boolNat (hL i) + boolNat (hR i))) +
        ∑ i ∈ T, (boolNat (hL i) + boolNat (hR i)) = 2 * k := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_add_distrib]
      change countTrue hL + countTrue hR = 2 * k; omega
    omega
  rw [hexp, mul_inv_cancel₀ (pow_ne_zero _ hu)]

private lemma single_col_uniform_bound
    {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (zRt : Fin k → ℂ) (vRt : Fin M → ℂ)
    (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    {δ : ℝ} (hδ1 : δ < 1)
    (xs : List ((Fin k ⊕ Fin M) × Bool × Bool))
    (hLcnt : (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℂ), u ≠ 0 →
      (∀ m, (u / vRt m) ^ 2 - r ^ 2 ≠ 0) →
      (∀ a m, ‖(weightW1 r α ((u / zRt a) ^ 2) / weightW4 α ((u / zRt a) ^ 2)) *
        (weightW4 α ((u / vRt m) ^ 2) / weightW1 r α ((u / vRt m) ^ 2))‖ ≤ δ) →
      ∀ (hL hR : Fin xs.length → Bool), countTrue hL = k → countTrue hR = k →
        ‖rectPartition xs.length 1
          (fun i _ ↦ rowSpecVerts r α (fun _ : Fin 1 ↦ u) zRt vRt xs[i.1].1 0)
          hL hR (fun _ ↦ false) (fun _ ↦ false)‖ ≤ C := by
  let a₀ : Fin k := ⟨0, hk⟩; let m₀ : Fin M := ⟨0, hM⟩
  let U : ℝ := ‖r ^ 2 * vRt m₀ ^ 2‖ + ‖r ^ 2 * (vRt m₀ ^ 2 - zRt a₀ ^ 2)‖ / (1 - δ)
  have h1m : 0 < 1 - δ := by linarith
  have hU : 0 ≤ U := add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) h1m.le)
  have hDpos_m : ∀ m : Fin M, 0 < ‖r ^ 2 * (vRt m ^ 2 - zRt a₀ ^ 2)‖ := by
    intro m; refine norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero 2 hr0) ?_)
    intro h; apply hvz m a₀
    rw [div_pow, sub_eq_zero, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 (hz a₀))]
    exact sub_eq_zero.mp h
  let D₀ : ℝ := Finset.univ.inf' ⟨m₀, Finset.mem_univ m₀⟩
    (fun m : Fin M ↦ ‖r ^ 2 * (vRt m ^ 2 - zRt a₀ ^ 2)‖)
  have hD₀ : 0 < D₀ := (Finset.lt_inf'_iff _).mpr fun m _ ↦ hDpos_m m
  let D : ℝ := D₀ / (1 + max 0 δ)
  have hD : 0 < D := div_pos hD₀ (by linarith [le_max_left (0 : ℝ) δ])
  choose Bp hBp0 hBp_le using fun a : Fin k ↦ norm_lPrimeRescaled_le hr1 hα (hz a) U
  choose Bl hBl0 hBl_le using fun m : Fin M ↦ norm_lRescaled_le hr1 hα (hv m) hU hD
  let B : ℝ := max (Finset.univ.sup' ⟨a₀, Finset.mem_univ a₀⟩ Bp)
    (Finset.univ.sup' ⟨m₀, Finset.mem_univ m₀⟩ Bl)
  have hB0 : 0 ≤ B := le_trans (hBp0 a₀)
    (le_trans (Finset.le_sup' Bp (Finset.mem_univ a₀)) (le_max_left _ _))
  refine ⟨(2 : ℝ) ^ (xs.length + 1) * B ^ xs.length, by positivity,
    fun u hu huv hA hL hR hcL hcR ↦ ?_⟩
  have hcb0 := contraction_bounds_single hr1 hr0 hα hu (hz a₀) (hv m₀) (hvz m₀ a₀)
    (huv m₀) hδ1 (hA a₀ m₀)
  have hδ0 : 0 ≤ δ := hcb0.1; have huU : ‖u ^ 2‖ ≤ U := hcb0.2.2.2
  have huD : ∀ m : Fin M, D ≤ ‖u ^ 2 - r ^ 2 * vRt m ^ 2‖ := fun m ↦ by
    have hcbm := contraction_bounds_single hr1 hr0 hα hu (hz a₀) (hv m) (hvz m a₀)
      (huv m) hδ1 (hA a₀ m)
    refine le_trans ?_ hcbm.2.2.1
    rw [show D = D₀ / (1 + δ) by simp [D, max_eq_right hδ0]]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ m)) (by linarith)
  rw [rectPartition_one_col]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ v : Fin (xs.length + 1) → Bool,
      ‖if v 0 = false ∧ v ⟨xs.length, Nat.lt_succ_self xs.length⟩ = false then
        ∏ i : Fin xs.length,
          vertexEntry (rowSpecVerts r α (fun _ : Fin 1 ↦ u) zRt vRt xs[i.1].1 0)
            (hL i) (v i.succ) (hR i) (v i.castSucc)
      else 0‖ ≤ B ^ xs.length := by
    intro v; split_ifs
    · let g (i : Fin xs.length) : ℂ :=
        (if xs[i.1].1.isLeft then u ^ (2 - boolNat (hL i) - boolNat (hR i))
          else (u ^ (boolNat (hL i) + boolNat (hR i)))⁻¹) *
        vertexEntry (rowSpecVerts r α (fun _ : Fin 1 ↦ u) zRt vRt xs[i.1].1 0)
          (hL i) (v i.succ) (hR i) (v i.castSucc)
      have hrew : (∏ i : Fin xs.length,
          vertexEntry (rowSpecVerts r α (fun _ : Fin 1 ↦ u) zRt vRt xs[i.1].1 0)
            (hL i) (v i.succ) (hR i) (v i.castSucc)) = ∏ i : Fin xs.length, g i := by
        simp only [g, Finset.prod_mul_distrib, gauge_prod_eq_one xs hLcnt hu hL hR hcL hcR, one_mul]
      rw [hrew]
      refine (Finset.norm_prod_le _ _).trans ?_
      have hbound : ∀ i ∈ (Finset.univ : Finset (Fin xs.length)), ‖g i‖ ≤ B := by
        intro i _
        cases htag : xs[i.1].1 with
        | inl a =>
            simp only [g, htag, Sum.isLeft_inl, ↓reduceIte, rowSpecVerts_def]
            exact (hBp_le a u hu huU (hL i) (v i.succ) (hR i) (v i.castSucc)).trans
              ((Finset.le_sup' Bp (Finset.mem_univ a)).trans (le_max_left _ _))
        | inr m =>
            simp only [g, htag, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, rowSpecVerts_def]
            exact (hBl_le m u hu (huv m) huU (huD m) (hL i) (v i.succ) (hR i) (v i.castSucc)).trans
              ((Finset.le_sup' Bl (Finset.mem_univ m)).trans (le_max_right _ _))
      simpa using prod_norm_le_pow_card Finset.univ g hbound
    · rw [norm_zero]; positivity
  refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, le_refl]

end GaugeRescaledColumn

section MonotonicityAndContraction

private def prefixCount {R : ℕ} (t : ℕ) (h : Fin R → Bool) : ℕ :=
  ∑ i : Fin R, if i.1 < t then boolNat (h i) else 0

private def potential {R : ℕ} (h : Fin R → Bool) : ℕ :=
  ∑ i : Fin R, i.1 * boolNat (h i)

private lemma sum_fin_lt_succ {R : ℕ} (f : Fin R → ℕ) {t : ℕ} (ht : t < R) :
    (∑ i : Fin R, if i.1 < t + 1 then f i else 0) =
      (∑ i : Fin R, if i.1 < t then f i else 0) + f ⟨t, ht⟩ := by
  have hsplit : ∀ i : Fin R,
      (if i.1 < t + 1 then f i else 0) =
        (if i.1 < t then f i else 0) + if i = ⟨t, ht⟩ then f i else 0 := by
    intro i; by_cases h1 : i.1 < t
    · have hne : i ≠ ⟨t, ht⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : i = ⟨t, ht⟩
      · subst h2; simp
      · have hgt : ¬ i.1 < t + 1 := by
          have : i.1 ≠ t := fun h ↦ h2 (Fin.ext h); omega
        simp [h1, h2, hgt]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma col_v_invariants {R : ℕ} (hL hR : Fin R → Bool) (v : Fin (R + 1) → Bool)
    (hv0 : v 0 = false) (hvR : v ⟨R, Nat.lt_succ_self R⟩ = false)
    (hstep : ∀ i : Fin R,
      boolNat (hL i) + boolNat (v i.succ) = boolNat (hR i) + boolNat (v i.castSucc)) :
    (∀ (t : ℕ) (ht : t ≤ R),
      prefixCount t hL + boolNat (v ⟨t, Nat.lt_succ_of_le ht⟩) = prefixCount t hR) ∧
    (potential hL = potential hR + ∑ i : Fin R, boolNat (v i.succ)) := by
  have hpre : ∀ (t : ℕ) (ht : t ≤ R),
      prefixCount t hL + boolNat (v ⟨t, Nat.lt_succ_of_le ht⟩) = prefixCount t hR := by
    intro t; induction t with
    | zero => intro _; simp [prefixCount, hv0]
    | succ t ih =>
        intro ht
        have hlt : t < R := Nat.lt_of_succ_le ht
        have ih' := ih (Nat.le_of_lt hlt)
        have hs := hstep ⟨t, hlt⟩
        have hc : (⟨t, hlt⟩ : Fin R).castSucc = ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ := rfl
        have hs' : (⟨t, hlt⟩ : Fin R).succ = ⟨t + 1, Nat.lt_succ_of_le ht⟩ := rfl
        rw [hc, hs'] at hs
        simp only [prefixCount] at ih' ⊢
        rw [sum_fin_lt_succ _ hlt, sum_fin_lt_succ _ hlt]; omega
  have hpot_t : ∀ (t : ℕ) (ht : t ≤ R),
      (∑ i : Fin R, if i.1 < t then i.1 * boolNat (hL i) else 0) +
        t * boolNat (v ⟨t, Nat.lt_succ_of_le ht⟩) =
      (∑ i : Fin R, if i.1 < t then i.1 * boolNat (hR i) else 0) +
        ∑ i : Fin R, if i.1 < t then boolNat (v i.succ) else 0 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        have hlt : t < R := Nat.lt_of_succ_le ht
        have ih' := ih (Nat.le_of_lt hlt)
        have hs := congrArg (t * ·) (hstep ⟨t, hlt⟩)
        have hc : (⟨t, hlt⟩ : Fin R).castSucc = ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ := rfl
        have hs' : (⟨t, hlt⟩ : Fin R).succ = ⟨t + 1, Nat.lt_succ_of_le ht⟩ := rfl
        rw [hc, hs'] at hs
        simp only [sum_fin_lt_succ _ hlt]
        have h1 : (t + 1) * boolNat (v ⟨t + 1, Nat.lt_succ_of_le ht⟩) =
            t * boolNat (v ⟨t + 1, Nat.lt_succ_of_le ht⟩) +
              boolNat (v ⟨t + 1, Nat.lt_succ_of_le ht⟩) := by ring
        rw [h1, hs']
        linarith [mul_add t (boolNat (hL ⟨t, hlt⟩)) (boolNat (v ⟨t + 1, Nat.lt_succ_of_le ht⟩)),
          mul_add t (boolNat (hR ⟨t, hlt⟩)) (boolNat (v ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩))]
  have hpotR := hpot_t R le_rfl
  simp only [Fin.is_lt, ↓reduceIte, hvR, boolNat_false, mul_zero, add_zero] at hpotR
  exact ⟨hpre, hpotR⟩

private lemma single_col_nonzero_props {K : Type*} [Field K] {R : ℕ}
    (colV : Fin R → Matrix (Bool × Bool) (Bool × Bool) K)
    (hcons : ∀ (i : Fin R) (l b rt t : Bool), vertexEntry (colV i) l b rt t ≠ 0 →
      boolNat l + boolNat b = boolNat rt + boolNat t)
    (hL hR : Fin R → Bool)
    (hne : rectPartition R 1 (fun i _ ↦ colV i) hL hR (fun _ ↦ false) (fun _ ↦ false) ≠ 0) :
    countTrue hL = countTrue hR ∧
      (∀ t : ℕ, prefixCount t hL ≤ prefixCount t hR) ∧
      potential hR ≤ potential hL ∧
      (hL ≠ hR → potential hR < potential hL) := by
  rw [rectPartition_one_col] at hne
  obtain ⟨v, _, hif⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hif with hv
  · have hstep : ∀ i : Fin R,
        boolNat (hL i) + boolNat (v i.succ) = boolNat (hR i) + boolNat (v i.castSucc) :=
      fun i ↦ hcons i _ _ _ _ (Finset.prod_ne_zero_iff.mp hif i (Finset.mem_univ i))
    obtain ⟨hpre, hpot⟩ := col_v_invariants hL hR v hv.1 hv.2 hstep
    have hcnt : countTrue hL = countTrue hR := by
      have hR' := hpre R le_rfl
      simp only [prefixCount, Fin.is_lt, ↓reduceIte, hv.2, boolNat_false, add_zero] at hR'
      exact hR'
    refine ⟨hcnt, fun t ↦ ?_, by omega, fun hne' ↦ ?_⟩
    · by_cases ht : t ≤ R
      · have := hpre t ht; omega
      · have heq : ∀ h : Fin R → Bool, prefixCount t h = countTrue h := fun h ↦
          Finset.sum_congr rfl fun i _ ↦ by simp [Nat.lt_trans i.isLt (Nat.lt_of_not_ge ht)]
        rw [heq hL, heq hR, hcnt]
    · by_contra hle
      have hsum0 : ∑ i : Fin R, boolNat (v i.succ) = 0 := by omega
      have hv_succ : ∀ i : Fin R, v i.succ = false := fun i ↦ by
        have h0 := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
        cases hv' : v i.succ <;> simp_all
      have hv_all : ∀ j : Fin (R + 1), v j = false := Fin.cases hv.1 hv_succ
      apply hne'; ext i
      have hi := hstep i; rw [hv_all i.succ, hv_all i.castSucc] at hi
      cases h1 : hL i <;> cases h2 : hR i <;> simp_all
  · exact absurd rfl hif

private lemma single_col_diag_eq_prod {K : Type*} [Field K] {R : ℕ}
    (colV : Fin R → Matrix (Bool × Bool) (Bool × Bool) K)
    (hcons : ∀ (i : Fin R) (l b rt t : Bool), vertexEntry (colV i) l b rt t ≠ 0 →
      boolNat l + boolNat b = boolNat rt + boolNat t)
    (h : Fin R → Bool) :
    rectPartition R 1 (fun i _ ↦ colV i) h h (fun _ ↦ false) (fun _ ↦ false) =
      ∏ i : Fin R, vertexEntry (colV i) (h i) false (h i) false := by
  rw [rectPartition_one_col, Finset.sum_eq_single (fun _ ↦ false)]
  · simp
  · intro v _ hne
    split_ifs with hv
    · apply Finset.prod_eq_zero_iff.mpr
      by_contra hall; push Not at hall
      have hstep : ∀ i : Fin R,
          boolNat (h i) + boolNat (v i.succ) = boolNat (h i) + boolNat (v i.castSucc) :=
        fun i ↦ hcons i _ _ _ _ (hall i (Finset.mem_univ i))
      have hpot := (col_v_invariants h h v hv.1 hv.2 hstep).2
      have hsum0 : ∑ i : Fin R, boolNat (v i.succ) = 0 := by omega
      have hv_succ : ∀ i : Fin R, v i.succ = false := fun i ↦ by
        have h0 := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
        cases hv' : v i.succ <;> simp_all
      exact hne (funext (Fin.cases hv.1 hv_succ))
    · rfl
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma rectPartition_multi_potential_le {K : Type*} [Field K] {R : ℕ}
    (n : ℕ) (verts : Fin R → Fin n → Matrix (Bool × Bool) (Bool × Bool) K)
    (hcons : ∀ (i : Fin R) (j : Fin n) (l b rt t : Bool), vertexEntry (verts i j) l b rt t ≠ 0 →
      boolNat l + boolNat b = boolNat rt + boolNat t)
    (hL hR : Fin R → Bool)
    (hne : rectPartition R n verts hL hR (fun _ ↦ false) (fun _ ↦ false) ≠ 0) :
    potential hR ≤ potential hL ∧ countTrue hL = countTrue hR := by
  induction n generalizing hR with
  | zero =>
      rw [rectPartition_zero_cols] at hne
      split_ifs at hne with heq
      · subst heq; exact ⟨le_rfl, rfl⟩
      · exact absurd rfl hne
  | succ m ih =>
      rw [rectPartition_col_add R m 1] at hne
      obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := ih (fun i j ↦ verts i (Fin.castAdd 1 j))
        (fun i j ↦ hcons i (Fin.castAdd 1 j)) mid (mul_ne_zero_iff.mp hmid).1
      have h2 := single_col_nonzero_props (fun i ↦ verts i (Fin.natAdd m 0))
        (fun i ↦ hcons i (Fin.natAdd m 0)) mid hR
        (by
          convert (mul_ne_zero_iff.mp hmid).2 using 1
          exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
            (fun i j ↦ by rw [Fin.eq_zero j]; rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      exact ⟨h2.2.2.1.trans h1.1, h1.2.trans h2.1⟩

private lemma single_col_stationary_contraction
    {r α : ℂ} {k M : ℕ} (zRt : Fin k → ℂ) (vRt : Fin M → ℂ)
    (xs : List ((Fin k ⊕ Fin M) × Bool × Bool))
    (hLcnt : (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k)
    (u : ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hA : ∀ a m, ‖(weightW1 r α ((u / zRt a) ^ 2) / weightW4 α ((u / zRt a) ^ 2)) *
      (weightW4 α ((u / vRt m) ^ 2) / weightW1 r α ((u / vRt m) ^ 2))‖ ≤ δ)
    (h : Fin xs.length → Bool) (hc : countTrue h = k)
    (hex : ∃ i : Fin xs.length, xs[i.1].1.isRight ∧ h i = true) :
    ‖rectPartition xs.length 1
      (fun i _ ↦ rowSpecVerts r α (fun _ : Fin 1 ↦ u) zRt vRt xs[i.1].1 0)
      h h (fun _ ↦ false) (fun _ ↦ false)‖ ≤ δ := by
  let f (i : Fin xs.length) : ℂ :=
    vertexEntry (rowSpecVerts r α (fun _ : Fin 1 ↦ u) zRt vRt xs[i.1].1 0) (h i) false (h i) false
  rw [single_col_diag_eq_prod _ (fun i _ _ _ _ ↦ rowSpecVerts_particle_conservation _ zRt vRt _ 0)]
  change ‖∏ i : Fin xs.length, f i‖ ≤ δ
  let S_L := Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isRight ∧ h i = true
  let S_Lp := Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft ∧ h i = false
  let A := Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft ∧ h i = true
  have hcard : S_L.card = S_Lp.card := by
    have h1 : (A ∪ S_Lp).card = k := by
      refine Eq.trans ?_ hLcnt; congr 1; ext i
      simp only [A, S_Lp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h i <;> simp
    have h2 : (A ∪ S_L).card = k := by
      refine Eq.trans ?_ hc; rw [countTrue_eq_card]; congr 1; ext i
      simp only [A, S_L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases xs[i.1].1 <;> simp
    have hd1 : Disjoint A S_Lp := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
      rw [h1.2] at h2; exact Bool.noConfusion h2.2
    have hd2 : Disjoint A S_L := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
      cases hx : xs[i.1].1 <;> simp_all
    rw [Finset.card_union_of_disjoint hd1] at h1
    rw [Finset.card_union_of_disjoint hd2] at h2; omega
  have hdisj : Disjoint S_L S_Lp := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
    cases hx : xs[i.1].1 <;> simp_all
  have hone : ∀ i ∈ (Finset.univ : Finset (Fin xs.length)), i ∉ S_L ∪ S_Lp → f i = 1 := by
    intro i _ hni
    simp only [S_L, S_Lp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hni
    cases hx : xs[i.1].1 <;> cases hh : h i <;>
      simp_all [f, rowSpecVerts_def, vertexEntry_apply, lPrimeMatrix_def, lMatrix_def,
        sixVertexMatrix_apply]
  let e : S_L ≃ S_Lp := Fintype.equivOfCardEq (by simp [hcard])
  have hprod : (∏ i : Fin xs.length, f i) = ∏ i : S_L, (f i.1 * f (e i).1) := by
    rw [← Finset.prod_subset (Finset.subset_univ _) hone, Finset.prod_union hdisj,
      Finset.prod_mul_distrib, ← Finset.prod_attach S_L, ← Finset.prod_attach S_Lp]
    congr 1; exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  rw [hprod]
  refine (Finset.norm_prod_le _ _).trans ?_
  have hle : ∀ i ∈ (Finset.univ : Finset S_L), ‖f i.1 * f (e i).1‖ ≤ δ := by
    intro i _
    have hi := (Finset.mem_filter.mp i.2).2; have he := (Finset.mem_filter.mp (e i).2).2
    cases hxi : xs[i.1.1].1 with
    | inl a => simp [hxi] at hi
    | inr m =>
      cases hxe : xs[(e i).1.1].1 with
      | inr m' => simp [hxe] at he
      | inl a =>
        simp only [f, hxi, hxe, hi.2, he.2, rowSpecVerts_def,
          vertexEntry_lMatrix_occupied, vertexEntry_lPrimeMatrix_empty]
        rw [mul_comm]; exact hA a m
  have hpow : (∏ i : S_L, ‖f i.1 * f (e i).1‖) ≤ δ ^ S_L.card := by
    simpa using prod_norm_le_pow_card Finset.univ (fun i : S_L ↦ f i.1 * f (e i).1) hle
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 1 ≤ S_L.card := Finset.card_pos.mpr
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  exact hpow.trans (by simpa using pow_le_pow_of_le_one hδ0 hδ1.le hpos)

end MonotonicityAndContraction

section TailBoundAndLimit

private def tailBound (M_step δ : ℝ) (n d : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (d + 1), (n.choose s : ℝ) * M_step ^ s * δ ^ (n - s)

private lemma tailBound_nonneg {M_step δ : ℝ} (hM : 0 ≤ M_step) (hδ : 0 ≤ δ) (n d : ℕ) :
    0 ≤ tailBound M_step δ n d := Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma tailBound_mono {M_step δ : ℝ} (hM : 0 ≤ M_step) (hδ : 0 ≤ δ) (n : ℕ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : tailBound M_step δ n d₁ ≤ tailBound M_step δ n d₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hd))
    fun _ _ _ ↦ by positivity

private lemma tailBound_zero_left (M_step δ : ℝ) (d : ℕ) : tailBound M_step δ 0 d = 1 := by
  simp only [tailBound, Finset.sum_range_succ']; rw [Finset.sum_eq_zero fun k _ ↦ by simp]; simp

private lemma tailBound_step_zero (M_step δ : ℝ) (n : ℕ) :
    δ * tailBound M_step δ n 0 = tailBound M_step δ (n + 1) 0 := by simp [tailBound, pow_succ']

private lemma tailBound_step_succ (M_step δ : ℝ) (n d : ℕ) :
    δ * tailBound M_step δ n (d + 1) + M_step * tailBound M_step δ n d =
      tailBound M_step δ (n + 1) (d + 1) := by
  simp only [tailBound]
  rw [Finset.sum_range_succ' (fun s ↦ (n.choose s : ℝ) * M_step ^ s * δ ^ (n - s)) (d + 1),
    Finset.sum_range_succ' (fun s ↦ ((n + 1).choose s : ℝ) * M_step ^ s * δ ^ (n + 1 - s)) (d + 1),
    mul_add, Finset.mul_sum, Finset.mul_sum]
  have h0 : δ * ((n.choose 0 : ℝ) * M_step ^ 0 * δ ^ (n - 0)) =
      ((n + 1).choose 0 : ℝ) * M_step ^ 0 * δ ^ (n + 1 - 0) := by simp [pow_succ']
  rw [add_assoc, add_comm (δ * _), ← add_assoc, ← Finset.sum_add_distrib, h0]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k + 1 ≤ n
  · rw [Nat.choose_succ_succ, Nat.cast_add, show n - k = n + 1 - (k + 1) by omega,
      show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, pow_succ', pow_succ']; ring
  · by_cases hkn : k = n
    · subst hkn; simp [Nat.choose_succ_self, Nat.choose_self, pow_succ']
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),
        Nat.choose_eq_zero_of_lt (by omega : n < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

private lemma choose_le_pow_self (n s : ℕ) : n.choose s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      have h1 : n.choose (s + 1) * (s + 1) = n.choose s * (n - s) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq n s
      have h2 : n.choose (s + 1) ≤ n.choose s * n := by
        have : n.choose (s + 1) ≤ n.choose (s + 1) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
        calc n.choose (s + 1) ≤ n.choose s * (n - s) := by omega
          _ ≤ n.choose s * n := Nat.mul_le_mul_left _ (Nat.sub_le n s)
      exact h2.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right n ih)

private lemma tendsto_tailBound_zero {M_step δ : ℝ} (hM : 0 ≤ M_step)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ tailBound M_step δ n d) Filter.atTop (nhds 0) := by
  have hterm : ∀ s : ℕ, Filter.Tendsto
      (fun n : ℕ ↦ (n.choose s : ℝ) * M_step ^ s * δ ^ (n - s)) Filter.atTop (nhds 0) := by
    intro s
    by_cases hδz : δ = 0
    · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨s + 1, fun n hn ↦ ?_⟩)
      simp [hδz, zero_pow (by omega : n - s ≠ 0)]
    · have hbase : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * δ ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one s hδ0 hδ1
      have hscaled : Filter.Tendsto
          (fun n : ℕ ↦ (M_step ^ s / δ ^ s) * ((n : ℝ) ^ s * δ ^ n)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hbase.const_mul (M_step ^ s / δ ^ s)
      refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity)
        (Filter.eventually_atTop.mpr ⟨s, fun n hn ↦ ?_⟩) hscaled
      have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast choose_le_pow_self n s
      have hpow : δ ^ (n - s) = δ ^ n / δ ^ s := by
        rw [eq_div_iff (pow_ne_zero s hδz), ← pow_add, Nat.sub_add_cancel hn]
      rw [hpow]
      calc (n.choose s : ℝ) * M_step ^ s * (δ ^ n / δ ^ s)
          ≤ (n : ℝ) ^ s * M_step ^ s * (δ ^ n / δ ^ s) := by gcongr
        _ = (M_step ^ s / δ ^ s) * ((n : ℝ) ^ s * δ ^ n) := by ring
  simpa [tailBound] using tendsto_finset_sum_zero (Finset.range (d + 1)) fun s _ ↦ hterm s

private lemma sum_erase_le_mul_pow {R : ℕ} (h0 : Fin R → Bool) (f : (Fin R → Bool) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ h ∈ Finset.univ.erase h0, f h ≤ B) :
    (∑ h ∈ Finset.univ.erase h0, f h) ≤ (2 : ℝ) ^ R * B := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase h0).card : ℝ) ≤ (2 : ℝ) ^ R := by
    have h1 : (Finset.univ.erase h0).card ≤ (Finset.univ : Finset (Fin R → Bool)).card :=
      Finset.card_erase_le
    have h2 : (Finset.univ : Finset (Fin R → Bool)).card = 2 ^ R := by simp
    exact_mod_cast h1.trans_eq h2
  exact mul_le_mul_of_nonneg_right hcard hB

private lemma rectPartition_tail_norm_le_bwd
    {R : ℕ} (P : (Fin R → Bool) → Prop) {C δ : ℝ} (hC : 0 ≤ C) (hδ0 : 0 ≤ δ)
    (n : ℕ) (verts : Fin R → Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hcons : ∀ (i : Fin R) (j : Fin n) (l b rt t : Bool), vertexEntry (verts i j) l b rt t ≠ 0 →
      boolNat l + boolNat b = boolNat rt + boolNat t)
    (hP_bwd : ∀ (j : Fin n) (hL hR : Fin R → Bool),
      rectPartition R 1 (fun i _ ↦ verts i j) hL hR (fun _ ↦ false) (fun _ ↦ false) ≠ 0 →
      P hR → P hL)
    (hCol_le : ∀ (j : Fin n) (hL hR : Fin R → Bool), P hL → P hR →
      ‖rectPartition R 1 (fun i _ ↦ verts i j) hL hR (fun _ ↦ false) (fun _ ↦ false)‖ ≤ C)
    (hDiag_le : ∀ (j : Fin n) (h : Fin R → Bool), P h →
      ‖rectPartition R 1 (fun i _ ↦ verts i j) h h (fun _ ↦ false) (fun _ ↦ false)‖ ≤ δ)
    (hL hR : Fin R → Bool) (hPR : P hR) :
    ‖rectPartition R n verts hL hR (fun _ ↦ false) (fun _ ↦ false)‖ ≤
      tailBound ((2 : ℝ) ^ R * C) δ n (potential hL - potential hR) := by
  let M_step : ℝ := (2 : ℝ) ^ R * C; have hM0 : 0 ≤ M_step := by positivity
  induction n generalizing hR with
  | zero => rw [rectPartition_zero_cols, tailBound_zero_left]; split_ifs <;> simp
  | succ m ih =>
      rw [rectPartition_col_add R m 1]
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hR)]
      let jLast : Fin (m + 1) := Fin.natAdd m 0
      let Lf (mid : Fin R → Bool) : ℂ := rectPartition R m
        (fun i j ↦ verts i (Fin.castAdd 1 j)) hL mid (fun _ ↦ false) (fun _ ↦ false)
      let Rf (mid : Fin R → Bool) : ℂ := rectPartition R 1
        (fun i j ↦ verts i (Fin.natAdd m j)) mid hR (fun _ ↦ false) (fun _ ↦ false)
      change ‖Lf hR * Rf hR‖ + ∑ mid ∈ Finset.univ.erase hR, ‖Lf mid * Rf mid‖ ≤ _
      have hcol_eq : ∀ mid, Rf mid =
          rectPartition R 1 (fun i _ ↦ verts i jLast) mid hR (fun _ ↦ false) (fun _ ↦ false) :=
        fun mid ↦ rectPartition_colCast rfl _ _ _ _ _ _ _ _
          (fun i j ↦ by rw [Fin.eq_zero j]) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hih : ∀ mid, P mid → ‖Lf mid‖ ≤ tailBound M_step δ m (potential hL - potential mid) :=
        fun mid hPm ↦ ih (fun i j ↦ verts i (Fin.castAdd 1 j)) (fun i j ↦ hcons i _)
          (fun j ↦ hP_bwd (Fin.castAdd 1 j)) (fun j ↦ hCol_le (Fin.castAdd 1 j))
          (fun j ↦ hDiag_le (Fin.castAdd 1 j)) mid hPm
      have hdiag : ‖Lf hR * Rf hR‖ ≤ δ * tailBound M_step δ m (potential hL - potential hR) := by
        rw [norm_mul, mul_comm, hcol_eq hR]
        exact mul_le_mul (hDiag_le jLast hR hPR) (hih hR hPR) (norm_nonneg _) hδ0
      cases hd : potential hL - potential hR with
      | zero =>
          have hrest : (∑ mid ∈ Finset.univ.erase hR, ‖Lf mid * Rf mid‖) = 0 := by
            refine Finset.sum_eq_zero fun mid hmid ↦ ?_
            have hne : mid ≠ hR := (Finset.mem_erase.mp hmid).1
            by_cases h1 : Lf mid = 0
            · simp [h1]
            · by_cases h2 : rectPartition R 1 (fun i _ ↦ verts i jLast) mid hR
                  (fun _ ↦ false) (fun _ ↦ false) = 0
              · rw [hcol_eq mid, h2]; simp
              · have hp1 := (rectPartition_multi_potential_le m _ (fun i j ↦ hcons i _) hL mid h1).1
                have hp2 := (single_col_nonzero_props _ (fun i ↦ hcons i jLast) mid hR h2).2.2.2 hne
                omega
          rw [hrest, add_zero, ← tailBound_step_zero M_step δ m]; simpa [hd] using hdiag
      | succ d' =>
          have hrest : (∑ mid ∈ Finset.univ.erase hR, ‖Lf mid * Rf mid‖) ≤
              M_step * tailBound M_step δ m d' := by
            rw [show M_step * tailBound M_step δ m d' =
                (2 : ℝ) ^ R * (C * tailBound M_step δ m d') by dsimp [M_step]; ring]
            refine sum_erase_le_mul_pow hR _
              (mul_nonneg hC (tailBound_nonneg hM0 hδ0 m d')) fun mid hmid ↦ ?_
            have hne : mid ≠ hR := (Finset.mem_erase.mp hmid).1
            by_cases h2 : rectPartition R 1 (fun i _ ↦ verts i jLast) mid hR
                (fun _ ↦ false) (fun _ ↦ false) = 0
            · rw [hcol_eq mid, h2, mul_zero, norm_zero]
              exact mul_nonneg hC (tailBound_nonneg hM0 hδ0 m d')
            · have hPmid : P mid := hP_bwd jLast mid hR h2 hPR
              have hp2 := (single_col_nonzero_props _ (fun i ↦ hcons i jLast) mid hR h2).2.2.2 hne
              rw [norm_mul, mul_comm, hcol_eq mid]
              exact mul_le_mul (hCol_le jLast mid hR hPmid hPR)
                ((hih mid hPmid).trans (tailBound_mono hM0 hδ0 m (by omega))) (norm_nonneg _) hC
          rw [← tailBound_step_succ M_step δ m d']
          have hdiag' : ‖Lf hR * Rf hR‖ ≤ δ * tailBound M_step δ m (d' + 1) := by
            simpa [hd] using hdiag
          linarith

private lemma rectPartition_tail_norm_le_fwd
    {R : ℕ} (P : (Fin R → Bool) → Prop) {C δ : ℝ} (hC : 0 ≤ C) (hδ0 : 0 ≤ δ)
    (n : ℕ) (verts : Fin R → Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hcons : ∀ (i : Fin R) (j : Fin n) (l b rt t : Bool), vertexEntry (verts i j) l b rt t ≠ 0 →
      boolNat l + boolNat b = boolNat rt + boolNat t)
    (hP_fwd : ∀ (j : Fin n) (hL hR : Fin R → Bool),
      rectPartition R 1 (fun i _ ↦ verts i j) hL hR (fun _ ↦ false) (fun _ ↦ false) ≠ 0 →
      P hL → P hR)
    (hCol_le : ∀ (j : Fin n) (hL hR : Fin R → Bool), P hL → P hR →
      ‖rectPartition R 1 (fun i _ ↦ verts i j) hL hR (fun _ ↦ false) (fun _ ↦ false)‖ ≤ C)
    (hDiag_le : ∀ (j : Fin n) (h : Fin R → Bool), P h →
      ‖rectPartition R 1 (fun i _ ↦ verts i j) h h (fun _ ↦ false) (fun _ ↦ false)‖ ≤ δ)
    (hL hR : Fin R → Bool) (hPL : P hL) :
    ‖rectPartition R n verts hL hR (fun _ ↦ false) (fun _ ↦ false)‖ ≤
      tailBound ((2 : ℝ) ^ R * C) δ n (potential hL - potential hR) := by
  let M_step : ℝ := (2 : ℝ) ^ R * C; have hM0 : 0 ≤ M_step := by positivity
  induction n generalizing hL with
  | zero => rw [rectPartition_zero_cols, tailBound_zero_left]; split_ifs <;> simp
  | succ m ih =>
      have hcast : m + 1 = 1 + m := Nat.add_comm m 1
      let verts' : Fin R → Fin (1 + m) → Matrix (Bool × Bool) (Bool × Bool) ℂ :=
        fun i j ↦ verts i (Fin.cast hcast.symm j)
      have hrew : rectPartition R (m + 1) verts hL hR (fun _ ↦ false) (fun _ ↦ false) =
          rectPartition R (1 + m) verts' hL hR (fun _ ↦ false) (fun _ ↦ false) :=
        rectPartition_colCast hcast verts verts' hL hR _ _ _ _
          (fun _ _ ↦ by simp [verts']) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [hrew, rectPartition_col_add R 1 m]
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hL)]
      let Lf (mid : Fin R → Bool) : ℂ := rectPartition R 1
        (fun i j ↦ verts' i (Fin.castAdd m j)) hL mid (fun _ ↦ false) (fun _ ↦ false)
      let Rf (mid : Fin R → Bool) : ℂ := rectPartition R m
        (fun i j ↦ verts' i (Fin.natAdd 1 j)) mid hR (fun _ ↦ false) (fun _ ↦ false)
      change ‖Lf hL * Rf hL‖ + ∑ mid ∈ Finset.univ.erase hL, ‖Lf mid * Rf mid‖ ≤ _
      have hcol_eq : ∀ mid, Lf mid =
          rectPartition R 1 (fun i _ ↦ verts i 0) hL mid (fun _ ↦ false) (fun _ ↦ false) :=
        fun mid ↦ rectPartition_colCast rfl _ _ _ _ _ _ _ _
          (fun i j ↦ by simp [verts', Fin.eq_zero j]; rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have htail_ih : ∀ mid, P mid →
          ‖Rf mid‖ ≤ tailBound M_step δ m (potential mid - potential hR) := fun mid hPmid ↦
        ih (fun i j ↦ verts' i (Fin.natAdd 1 j))
          (fun i j ↦ hcons i (Fin.cast hcast.symm (Fin.natAdd 1 j)))
          (fun j ↦ hP_fwd (Fin.cast hcast.symm (Fin.natAdd 1 j)))
          (fun j ↦ hCol_le (Fin.cast hcast.symm (Fin.natAdd 1 j)))
          (fun j ↦ hDiag_le (Fin.cast hcast.symm (Fin.natAdd 1 j))) mid hPmid
      have hdiag : ‖Lf hL * Rf hL‖ ≤ δ * tailBound M_step δ m (potential hL - potential hR) := by
        rw [norm_mul, hcol_eq hL]
        exact mul_le_mul (hDiag_le 0 hL hPL) (htail_ih hL hPL) (norm_nonneg _) hδ0
      cases hd : potential hL - potential hR with
      | zero =>
          have hrest : (∑ mid ∈ Finset.univ.erase hL, ‖Lf mid * Rf mid‖) = 0 := by
            refine Finset.sum_eq_zero fun mid hmid ↦ ?_
            have hne : hL ≠ mid := (Finset.mem_erase.mp hmid).1.symm
            by_cases h1 : rectPartition R 1 (fun i _ ↦ verts i 0) hL mid
                (fun _ ↦ false) (fun _ ↦ false) = 0
            · rw [hcol_eq mid, h1]; simp
            · by_cases h2 : Rf mid = 0
              · simp [h2]
              · have hp1 := (single_col_nonzero_props _ (fun i ↦ hcons i 0) hL mid h1).2.2.2 hne
                have hp2 := (rectPartition_multi_potential_le m _ (fun i j ↦ hcons i _)
                  mid hR h2).1
                omega
          rw [hrest, add_zero, ← tailBound_step_zero M_step δ m]; simpa [hd] using hdiag
      | succ d' =>
          have hrest : (∑ mid ∈ Finset.univ.erase hL, ‖Lf mid * Rf mid‖) ≤
              M_step * tailBound M_step δ m d' := by
            rw [show M_step * tailBound M_step δ m d' =
                (2 : ℝ) ^ R * (C * tailBound M_step δ m d') by dsimp [M_step]; ring]
            refine sum_erase_le_mul_pow hL _
              (mul_nonneg hC (tailBound_nonneg hM0 hδ0 m d')) fun mid hmid ↦ ?_
            have hne : hL ≠ mid := (Finset.mem_erase.mp hmid).1.symm
            by_cases h1 : rectPartition R 1 (fun i _ ↦ verts i 0) hL mid
                (fun _ ↦ false) (fun _ ↦ false) = 0
            · rw [hcol_eq mid, h1, zero_mul, norm_zero]
              exact mul_nonneg hC (tailBound_nonneg hM0 hδ0 m d')
            · have hPmid : P mid := hP_fwd 0 hL mid h1 hPL
              have hp1 := (single_col_nonzero_props _ (fun i ↦ hcons i 0) hL mid h1).2.2.2 hne
              rw [norm_mul, hcol_eq mid]
              have hle := (htail_ih mid hPmid).trans
                (tailBound_mono (d₂ := d') hM0 hδ0 m (by omega))
              exact mul_le_mul (hCol_le 0 hL mid hPL hPmid) hle (norm_nonneg _) hC
          rw [← tailBound_step_succ M_step δ m d']
          have hdiag' : ‖Lf hL * Rf hL‖ ≤ δ * tailBound M_step δ m (d' + 1) := by
            simpa [hd] using hdiag
          linarith

end TailBoundAndLimit

section StackCombinatorics

private lemma card_fin_lt_eq {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < a).card = a := by
  let f : Fin a → Fin N := fun j ↦ ⟨j.1, by omega⟩
  have hf : (Finset.univ.filter fun i : Fin N ↦ i.1 < a) = Finset.univ.image f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.isLt⟩
  rw [hf, Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by simpa [f] using h)),
    Finset.card_fin]

private lemma card_fin_three_block {k M : ℕ} (a : Fin k) (p : ℕ)
    (hp1 : a.1 ≤ p) (hp2 : p ≤ a.1 + M) :
    (Finset.univ.filter fun i : Fin (k + M) ↦
      i.1 < a.1 ∨ i.1 = p ∨ a.1 + M + 1 ≤ i.1).card = k := by
  let S1 := Finset.univ.filter fun i : Fin (k + M) ↦ i.1 < a.1
  let S2 := Finset.univ.filter fun i : Fin (k + M) ↦ i.1 = p
  let S3 := Finset.univ.filter fun i : Fin (k + M) ↦ a.1 + M + 1 ≤ i.1
  have hu : (Finset.univ.filter fun i : Fin (k + M) ↦
      i.1 < a.1 ∨ i.1 = p ∨ a.1 + M + 1 ≤ i.1) = (S1 ∪ S2) ∪ S3 := by
    ext i; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun i _ h1 h3 ↦ by omega,
     Finset.disjoint_filter.mpr fun i _ h2 h3 ↦ by omega⟩
  have hc1 : S1.card = a.1 := card_fin_lt_eq (by omega)
  have hc2 : S2.card = 1 := by
    rw [show S2 = {⟨p, by omega⟩} by ext i; simp [S2, Fin.ext_iff], Finset.card_singleton]
  have hc3 : S3.card = k - 1 - a.1 := by
    let f : Fin (k - 1 - a.1) → Fin (k + M) := fun j ↦ ⟨a.1 + M + 1 + j.1, by omega⟩
    have hf : S3 = Finset.univ.image f := by
      ext i; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨i.1 - (a.1 + M + 1), by omega⟩, Fin.ext (by simp [f]; omega)⟩,
        fun ⟨j, hj⟩ ↦ by rw [← hj]; simp [f]⟩
    rw [hf, Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp only [f] at this; omega)), Finset.card_fin]
  rw [hu, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]
  omega

private lemma prefixCount_three_block {k M : ℕ} (a : Fin k) (m : Fin M)
    (h : Fin (k + M) → Bool) (p : ℕ) (hp1 : a.1 ≤ p) (hp2 : p ≤ a.1 + M)
    (hh : ∀ i : Fin (k + M), h i = true ↔ i.1 < a.1 ∨ i.1 = p ∨ a.1 + M + 1 ≤ i.1) :
    countTrue h = k ∧
      prefixCount (a.1 + m.1 + 1) h = if p < a.1 + m.1 + 1 then a.1 + 1 else a.1 := by
  have hc : countTrue h = k := by
    rw [countTrue_eq_card]; convert card_fin_three_block a p hp1 hp2 using 2; ext i; simp [hh i]
  refine ⟨hc, ?_⟩
  have hpre : prefixCount (a.1 + m.1 + 1) h =
      (Finset.univ.filter fun i : Fin (k + M) ↦ i.1 < a.1 + m.1 + 1 ∧ h i = true).card := by
    simp only [prefixCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ by
      by_cases hlt : i.1 < a.1 + m.1 + 1 <;> cases h i <;> simp [hlt]
  rw [hpre]
  let S1 := Finset.univ.filter fun i : Fin (k + M) ↦ i.1 < a.1
  have hc1 : S1.card = a.1 := card_fin_lt_eq (by omega)
  split_ifs with hplt
  · have heq : (Finset.univ.filter fun i : Fin (k + M) ↦ i.1 < a.1 + m.1 + 1 ∧ h i = true) =
        insert ⟨p, by omega⟩ S1 := by
      ext i
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hh i]
      exact ⟨fun ⟨hlt, h'⟩ ↦ by rcases h' with a | b | c; exacts [Or.inr a, Or.inl b, by omega],
        fun h' ↦ by rcases h' with rfl | a; exacts [⟨hplt, .inr (.inl rfl)⟩, ⟨by omega, .inl a⟩]⟩
    have hnot : (⟨p, by omega⟩ : Fin (k + M)) ∉ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, Finset.card_insert_of_notMem hnot, hc1]
  · have heq : (Finset.univ.filter fun i : Fin (k + M) ↦
        i.1 < a.1 + m.1 + 1 ∧ h i = true) = S1 := by
      ext i; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, hh i]
      exact ⟨fun ⟨hlt, h'⟩ ↦ by rcases h' with h1 | h2 | h3; exacts [h1, by omega, by omega],
        fun h1 ↦ ⟨by omega, Or.inl h1⟩⟩
    rw [heq, hc1]

private lemma branchingFStack_length (k M : ℕ) (a : Fin k) (m : Fin M) :
    (branchingFStack k M a m).length = k + M := by
  simp only [branchingFStack_def, List.length_append, List.length_map, List.length_take,
    List.length_drop, List.length_finRange, List.length_cons, List.length_nil]
  have := a.isLt; have := m.isLt; omega

private lemma branchingFTStack_length (k M : ℕ) (a : Fin k) (m : Fin M) :
    (branchingFTStack k M a m).length = k + M := by
  simp only [branchingFTStack_def, List.length_append, List.length_map, List.length_take,
    List.length_drop, List.length_finRange, List.length_cons, List.length_nil]
  have := a.isLt; have := m.isLt; omega

private lemma five_append_getElem {α : Type*} (L1 L2 L3 L4 L5 : List α)
    {n : ℕ} (hn : n < (L1 ++ L2 ++ L3 ++ L4 ++ L5).length) :
    (∃ h : n < L1.length, (L1 ++ L2 ++ L3 ++ L4 ++ L5)[n] = L1[n]) ∨
    (∃ _ : L1.length ≤ n, ∃ h2 : n - L1.length < L2.length,
      (L1 ++ L2 ++ L3 ++ L4 ++ L5)[n] = L2[n - L1.length]) ∨
    (∃ _ : L1.length + L2.length ≤ n, ∃ h2 : n - (L1.length + L2.length) < L3.length,
      (L1 ++ L2 ++ L3 ++ L4 ++ L5)[n] = L3[n - (L1.length + L2.length)]) ∨
    (∃ _ : L1.length + L2.length + L3.length ≤ n,
      ∃ h2 : n - (L1.length + L2.length + L3.length) < L4.length,
      (L1 ++ L2 ++ L3 ++ L4 ++ L5)[n] = L4[n - (L1.length + L2.length + L3.length)]) ∨
    (∃ _ : L1.length + L2.length + L3.length + L4.length ≤ n,
      ∃ h2 : n - (L1.length + L2.length + L3.length + L4.length) < L5.length,
      (L1 ++ L2 ++ L3 ++ L4 ++ L5)[n] =
        L5[n - (L1.length + L2.length + L3.length + L4.length)]) := by
  simp only [List.length_append] at hn
  by_cases c1 : n < L1.length
  · left; exact ⟨c1, by simp only [List.append_assoc]; rw [List.getElem_append_left c1]⟩
  · right; by_cases c2 : n < L1.length + L2.length
    · left; refine ⟨by omega, by omega, ?_⟩
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    · right; by_cases c3 : n < L1.length + L2.length + L3.length
      · left; refine ⟨by omega, by omega, ?_⟩
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_append_left (by omega)]; congr 1; omega
      · right; by_cases c4 : n < L1.length + L2.length + L3.length + L4.length
        · left; refine ⟨by omega, by omega, ?_⟩
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          congr 1; omega
        · right; refine ⟨by omega, by omega, ?_⟩
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          congr 1; omega

private lemma branchingFStack_getElem_props {k M : ℕ} (a : Fin k) (m : Fin M)
    (i : Fin (branchingFStack k M a m).length) :
    ((branchingFStack k M a m)[i.1].1.isLeft = true ↔
      i.1 < a.1 ∨ i.1 = a.1 + m.1 ∨ a.1 + M + 1 ≤ i.1) ∧
    ((branchingFStack k M a m)[i.1].2.2 = true ↔
      i.1 < a.1 ∨ i.1 = a.1 + m.1 + 1 ∨ a.1 + M + 1 ≤ i.1) := by
  have ha := a.isLt; have hm := m.isLt
  let S := (Fin k ⊕ Fin M) × Bool × Bool
  let L1 : List S := ((List.finRange k).take a.1).map fun i ↦ (Sum.inl i, false, true)
  let L2 : List S := ((List.finRange M).take m.1).map fun j ↦ (Sum.inr j, false, false)
  let L3 : List S := [(Sum.inl a, false, false), (Sum.inr m, false, true)]
  let L4 : List S := ((List.finRange M).drop (m.1 + 1)).map fun j ↦ (Sum.inr j, false, false)
  let L5 : List S := ((List.finRange k).drop (a.1 + 1)).map fun i ↦ (Sum.inl i, false, true)
  have hl1 : L1.length = a.1 := by simp [L1, Nat.le_of_lt ha]
  have hl2 : L2.length = m.1 := by simp [L2, Nat.le_of_lt hm]
  have hl3 : L3.length = 2 := rfl; have hl4 : L4.length = M - (m.1 + 1) := by simp [L4]
  have hdef : branchingFStack k M a m = L1 ++ L2 ++ L3 ++ L4 ++ L5 := branchingFStack_def k M a m
  suffices h : ∀ hlt : i.1 < (L1 ++ L2 ++ L3 ++ L4 ++ L5).length,
      ((L1 ++ L2 ++ L3 ++ L4 ++ L5)[i.1].1.isLeft = true ↔
        i.1 < a.1 ∨ i.1 = a.1 + m.1 ∨ a.1 + M + 1 ≤ i.1) ∧
      ((L1 ++ L2 ++ L3 ++ L4 ++ L5)[i.1].2.2 = true ↔
        i.1 < a.1 ∨ i.1 = a.1 + m.1 + 1 ∨ a.1 + M + 1 ≤ i.1) by
    simpa [hdef] using h (by simpa [hdef] using i.isLt)
  intro hlt
  rcases five_append_getElem L1 L2 L3 L4 L5 hlt with
    ⟨h1, hget⟩ | ⟨h1, h2, hget⟩ | ⟨h1, h2, hget⟩ | ⟨h1, h2, hget⟩ | ⟨h1, h2, hget⟩
  · rw [hget]; simp only [L1, List.getElem_map, Sum.isLeft_inl]; constructor <;> (simp; omega)
  · rw [hget]; simp only [L2, List.getElem_map, Sum.isLeft_inr]; constructor <;> (simp; omega)
  · rw [hget]
    rcases show i.1 - (L1.length + L2.length) = 0 ∨ i.1 - (L1.length + L2.length) = 1 by omega with
      hidx | hidx
    · simp only [hidx, L3, List.getElem_cons_zero, Sum.isLeft_inl]; constructor <;> (simp; omega)
    · simp only [hidx, L3, List.getElem_cons_succ, List.getElem_cons_zero, Sum.isLeft_inr]
      constructor <;> (simp; omega)
  · rw [hget]; simp only [L4, List.getElem_map, Sum.isLeft_inr]; constructor <;> (simp; omega)
  · rw [hget]; simp only [L5, List.getElem_map, Sum.isLeft_inl]; constructor <;> (simp; omega)

private lemma branchingFTStack_getElem_props {k M : ℕ} (a : Fin k) (m : Fin M)
    (i : Fin (branchingFTStack k M a m).length) :
    ((branchingFTStack k M a m)[i.1].1.isLeft = true ↔
      i.1 < a.1 ∨ i.1 = a.1 + m.1 + 1 ∨ a.1 + M + 1 ≤ i.1) ∧
    ((branchingFTStack k M a m)[i.1].2.1 = true ↔
      i.1 < a.1 ∨ i.1 = a.1 + m.1 ∨ a.1 + M + 1 ≤ i.1) := by
  have ha := a.isLt; have hm := m.isLt
  let S := (Fin k ⊕ Fin M) × Bool × Bool
  let L1 : List S := ((List.finRange k).take a.1).map fun i ↦ (Sum.inl i, true, false)
  let L2 : List S := ((List.finRange M).take m.1).map fun j ↦ (Sum.inr j, false, false)
  let L3 : List S := [(Sum.inr m, true, false), (Sum.inl a, false, false)]
  let L4 : List S := ((List.finRange M).drop (m.1 + 1)).map fun j ↦ (Sum.inr j, false, false)
  let L5 : List S := ((List.finRange k).drop (a.1 + 1)).map fun i ↦ (Sum.inl i, true, false)
  have hl1 : L1.length = a.1 := by simp [L1, Nat.le_of_lt ha]
  have hl2 : L2.length = m.1 := by simp [L2, Nat.le_of_lt hm]
  have hl3 : L3.length = 2 := rfl; have hl4 : L4.length = M - (m.1 + 1) := by simp [L4]
  have hdef : branchingFTStack k M a m = L1 ++ L2 ++ L3 ++ L4 ++ L5 := branchingFTStack_def k M a m
  suffices h : ∀ hlt : i.1 < (L1 ++ L2 ++ L3 ++ L4 ++ L5).length,
      ((L1 ++ L2 ++ L3 ++ L4 ++ L5)[i.1].1.isLeft = true ↔
        i.1 < a.1 ∨ i.1 = a.1 + m.1 + 1 ∨ a.1 + M + 1 ≤ i.1) ∧
      ((L1 ++ L2 ++ L3 ++ L4 ++ L5)[i.1].2.1 = true ↔
        i.1 < a.1 ∨ i.1 = a.1 + m.1 ∨ a.1 + M + 1 ≤ i.1) by
    simpa [hdef] using h (by simpa [hdef] using i.isLt)
  intro hlt
  rcases five_append_getElem L1 L2 L3 L4 L5 hlt with
    ⟨h1, hget⟩ | ⟨h1, h2, hget⟩ | ⟨h1, h2, hget⟩ | ⟨h1, h2, hget⟩ | ⟨h1, h2, hget⟩
  · rw [hget]; simp only [L1, List.getElem_map, Sum.isLeft_inl]; constructor <;> (simp; omega)
  · rw [hget]; simp only [L2, List.getElem_map, Sum.isLeft_inr]; constructor <;> (simp; omega)
  · rw [hget]
    rcases show i.1 - (L1.length + L2.length) = 0 ∨ i.1 - (L1.length + L2.length) = 1 by omega with
      hidx | hidx
    · simp only [hidx, L3, List.getElem_cons_zero, Sum.isLeft_inr]; constructor <;> (simp; omega)
    · simp only [hidx, L3, List.getElem_cons_succ, List.getElem_cons_zero, Sum.isLeft_inl]
      constructor <;> (simp; omega)
  · rw [hget]; simp only [L4, List.getElem_map, Sum.isLeft_inr]; constructor <;> (simp; omega)
  · rw [hget]; simp only [L5, List.getElem_map, Sum.isLeft_inl]; constructor <;> (simp; omega)

private lemma eq_isLeft_of_no_right_true {k M : ℕ}
    (xs : List ((Fin k ⊕ Fin M) × Bool × Bool))
    (hLcnt : (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k)
    (h : Fin xs.length → Bool) (hc : countTrue h = k)
    (hnone : ∀ i : Fin xs.length, xs[i.1].1.isRight → h i ≠ true) :
    h = fun i : Fin xs.length ↦ xs[i.1].1.isLeft := by
  have hsub : (Finset.univ.filter fun i : Fin xs.length ↦ h i = true) ⊆
      Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases htag : xs[i.1].1
    · rfl
    · exact absurd hi (hnone i (by simp [htag]))
  have heq_set : (Finset.univ.filter fun i : Fin xs.length ↦ h i = true) =
      Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← countTrue_eq_card h, hc, hLcnt])
  ext i; rw [Bool.eq_iff_iff]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq_set i

private lemma branchingFStack_combinatorics {k M : ℕ} (a : Fin k) (m : Fin M) :
    let xs := branchingFStack k M a m
    (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k ∧
    countTrue (fun i : Fin xs.length ↦ xs[i.1].2.2) = k ∧
    prefixCount (a.1 + m.1 + 1) (fun i : Fin xs.length ↦ xs[i.1].2.2) ≤ a.1 ∧
    (∀ h : Fin xs.length → Bool, countTrue h = k → prefixCount (a.1 + m.1 + 1) h ≤ a.1 →
      ∃ i : Fin xs.length, xs[i.1].1.isRight ∧ h i = true) := by
  intro xs
  let e : Fin xs.length ≃ Fin (k + M) := finCongr (branchingFStack_length k M a m)
  have hpreL := prefixCount_three_block a m (fun i ↦ xs[(e.symm i).1].1.isLeft)
    (a.1 + m.1) (by omega) (by omega) fun i ↦ by
      simpa [e] using (branchingFStack_getElem_props a m (e.symm i)).1
  have hpreR := prefixCount_three_block a m (fun i ↦ xs[(e.symm i).1].2.2)
    (a.1 + m.1 + 1) (by omega) (by omega) fun i ↦ by
      simpa [e] using (branchingFStack_getElem_props a m (e.symm i)).2
  have hLcnt : (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k := by
    rw [← countTrue_eq_card (fun i : Fin xs.length ↦ xs[i.1].1.isLeft)]
    exact (Fintype.sum_equiv e _ _ fun i ↦ by simp [e]).trans hpreL.1
  have hRcnt : countTrue (fun i : Fin xs.length ↦ xs[i.1].2.2) = k :=
    (Fintype.sum_equiv e _ _ fun i ↦ by simp [e]).trans hpreR.1
  have hRpre : prefixCount (a.1 + m.1 + 1) (fun i : Fin xs.length ↦ xs[i.1].2.2) ≤ a.1 := by
    have hrew : prefixCount (a.1 + m.1 + 1) (fun i : Fin xs.length ↦ xs[i.1].2.2) =
        prefixCount (a.1 + m.1 + 1) (fun i : Fin (k + M) ↦ xs[(e.symm i).1].2.2) :=
      Fintype.sum_equiv e _ _ fun i ↦ by simp [e]
    rw [hrew, hpreR.2]; simp
  refine ⟨hLcnt, hRcnt, hRpre, fun h hc hle ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hfun := eq_isLeft_of_no_right_true xs hLcnt h hc hnone
  have hpre_eq : prefixCount (a.1 + m.1 + 1) h =
      prefixCount (a.1 + m.1 + 1) (fun i : Fin (k + M) ↦ xs[(e.symm i).1].1.isLeft) := by
    rw [hfun]; exact Fintype.sum_equiv e _ _ fun i ↦ by simp [e]
  rw [hpre_eq, hpreL.2] at hle; simp at hle

private lemma branchingFTStack_combinatorics {k M : ℕ} (a : Fin k) (m : Fin M) :
    let xs := branchingFTStack k M a m
    (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k ∧
    countTrue (fun i : Fin xs.length ↦ xs[i.1].2.1) = k ∧
    a.1 + 1 ≤ prefixCount (a.1 + m.1 + 1) (fun i : Fin xs.length ↦ xs[i.1].2.1) ∧
    (∀ h : Fin xs.length → Bool, countTrue h = k → a.1 + 1 ≤ prefixCount (a.1 + m.1 + 1) h →
      ∃ i : Fin xs.length, xs[i.1].1.isRight ∧ h i = true) := by
  intro xs
  let e : Fin xs.length ≃ Fin (k + M) := finCongr (branchingFTStack_length k M a m)
  have hpreL := prefixCount_three_block a m (fun i ↦ xs[(e.symm i).1].1.isLeft)
    (a.1 + m.1 + 1) (by omega) (by omega) fun i ↦ by
      simpa [e] using (branchingFTStack_getElem_props a m (e.symm i)).1
  have hpreB := prefixCount_three_block a m (fun i ↦ xs[(e.symm i).1].2.1)
    (a.1 + m.1) (by omega) (by omega) fun i ↦ by
      simpa [e] using (branchingFTStack_getElem_props a m (e.symm i)).2
  have hLcnt : (Finset.univ.filter fun i : Fin xs.length ↦ xs[i.1].1.isLeft).card = k := by
    rw [← countTrue_eq_card (fun i : Fin xs.length ↦ xs[i.1].1.isLeft)]
    exact (Fintype.sum_equiv e _ _ fun i ↦ by simp [e]).trans hpreL.1
  have hBcnt : countTrue (fun i : Fin xs.length ↦ xs[i.1].2.1) = k :=
    (Fintype.sum_equiv e _ _ fun i ↦ by simp [e]).trans hpreB.1
  have hBpre : a.1 + 1 ≤ prefixCount (a.1 + m.1 + 1) (fun i : Fin xs.length ↦ xs[i.1].2.1) := by
    have hrew : prefixCount (a.1 + m.1 + 1) (fun i : Fin xs.length ↦ xs[i.1].2.1) =
        prefixCount (a.1 + m.1 + 1) (fun i : Fin (k + M) ↦ xs[(e.symm i).1].2.1) :=
      Fintype.sum_equiv e _ _ fun i ↦ by simp [e]
    rw [hrew, hpreB.2]; simp
  refine ⟨hLcnt, hBcnt, hBpre, fun h hc hge ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hfun := eq_isLeft_of_no_right_true xs hLcnt h hc hnone
  have hpre_eq : prefixCount (a.1 + m.1 + 1) h =
      prefixCount (a.1 + m.1 + 1) (fun i : Fin (k + M) ↦ xs[(e.symm i).1].1.isLeft) := by
    rw [hfun]; exact Fintype.sum_equiv e _ _ fun i ↦ by simp [e]
  rw [hpre_eq, hpreL.2] at hge; simp at hge

end StackCombinatorics

section MainLimits

/-- **Proposition 2.2 (infinite-column right-tail branching rule, `thm:branching-rule`,
`eq:branching-rule`)**: under the contraction assumption `(2.6)`, the finite-width branching sum
for `F` and `G` converges as `N → ∞` to the factorized product times `F_y(U_+ | Z)`. -/
theorem branching_rule_F_tendsto
    {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N₀ : ℕ} (uRt : ℕ → ℂ) (zRt : Fin k → ℂ) (vRt : Fin M → ℂ)
    (hu : ∀ j, uRt (j + 1) ≠ 0) (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j m, (uRt (j + 1) / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (y : Fin k → ℕ) (hy : IsBoundedPos N₀ y)
    (δ : ℝ) (hδ1 : δ < 1)
    (hAssump : ∀ j, N₀ ≤ j → ∀ a m,
      ‖(weightW1 r α ((uRt (j + 1) / zRt a) ^ 2) /
          weightW4 α ((uRt (j + 1) / zRt a) ^ 2)) *
        (weightW4 α ((uRt (j + 1) / vRt m) ^ 2) /
          weightW1 r α ((uRt (j + 1) / vRt m) ^ 2))‖ ≤ δ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ x ∈ boundedPosFinset k N,
        partitionF r α uRt zRt x *
          partitionG r α (fun j : Fin N ↦ uRt (j.1 + 1)) vRt x y)
      Filter.atTop
      (nhds ((∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        partitionF r α uRt zRt y)) := by
  let L : ℂ := (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
    partitionF r α uRt zRt y
  let rem : ℕ → ℂ := fun N ↦
    ∑ a : Fin k, ∑ m : Fin M,
      (∏ a' : Fin k, if a.1 < a'.1 then
          ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
        (∏ m' : Fin M, if m'.1 ≤ m.1 then
            couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
        (vRt m / zRt a) *
        stackPartition r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt vRt
          (branchingFStack k M a m) (posIndicator N y) (fun _ ↦ false)
  have hrem0 : Filter.Tendsto rem Filter.atTop (nhds 0) := by
    by_cases hkM : 0 < k ∧ 0 < M
    · obtain ⟨hk, hM⟩ := hkM
      have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hAssump N₀ le_rfl ⟨0, hk⟩ ⟨0, hM⟩)
      have hterm : ∀ (a : Fin k) (m : Fin M),
          Filter.Tendsto
            (fun N : ℕ ↦ stackPartition r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt vRt
              (branchingFStack k M a m) (posIndicator N y) (fun _ ↦ false))
            Filter.atTop (nhds 0) := by
        intro a m
        let xs := branchingFStack k M a m
        obtain ⟨hLcnt, hRcnt, hRpre, hex⟩ := branchingFStack_combinatorics a m
        obtain ⟨C, hC0, hC⟩ := single_col_uniform_bound hr1 hr0 hα hk hM zRt vRt hz hv hvz
          hδ1 xs hLcnt
        let P : (Fin xs.length → Bool) → Prop :=
          fun h ↦ countTrue h = k ∧ prefixCount (a.1 + m.1 + 1) h ≤ a.1
        have hPR : P (fun i ↦ xs[i.1].2.2) := ⟨hRcnt, hRpre⟩
        let leftF (mid : Fin xs.length → Bool) : ℂ :=
          rectPartition xs.length N₀
            (fun i j ↦ rowSpecVerts r α (fun j : Fin N₀ ↦ uRt (j.1 + 1)) zRt vRt xs[i.1].1 j)
            (fun i ↦ xs[i.1].2.1) mid (posIndicator N₀ y) (fun _ ↦ false)
        let tailF (mid : Fin xs.length → Bool) (N : ℕ) : ℂ :=
          rectPartition xs.length (N - N₀)
            (fun i j ↦ rowSpecVerts r α (fun j : Fin (N - N₀) ↦ uRt (N₀ + j.1 + 1))
              zRt vRt xs[i.1].1 j)
            mid (fun i ↦ xs[i.1].2.2) (fun _ ↦ false) (fun _ ↦ false)
        have hmid_zero : ∀ mid : Fin xs.length → Bool,
            Filter.Tendsto (fun N : ℕ ↦ leftF mid * tailF mid N) Filter.atTop (nhds 0) := by
          intro mid
          have htail0 : Filter.Tendsto (tailF mid) Filter.atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have htb := (tendsto_tailBound_zero (M_step := (2 : ℝ) ^ xs.length * C)
              (by positivity) hδ0 hδ1
              (potential mid - potential (fun i : Fin xs.length ↦ xs[i.1].2.2))).comp
              (Filter.tendsto_sub_atTop_nat N₀)
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htb
            refine rectPartition_tail_norm_le_bwd P hC0 hδ0 (N - N₀) _
              (fun i j _ _ _ _ ↦ rowSpecVerts_particle_conservation _ zRt vRt xs[i.1].1 j)
              ?_ ?_ ?_ mid _ hPR
            · intro j hL' hR' hne' hPR'
              have hp := single_col_nonzero_props _
                (fun i _ _ _ _ ↦ rowSpecVerts_particle_conservation _ zRt vRt xs[i.1].1 j)
                hL' hR' hne'
              exact ⟨hp.1.trans hPR'.1, (hp.2.1 _).trans hPR'.2⟩
            · intro j hL' hR' hPL' hPR'
              simpa [rowSpecVerts_col_eq] using hC (uRt (N₀ + j.1 + 1)) (hu (N₀ + j.1))
                (huv (N₀ + j.1)) (hAssump (N₀ + j.1) (Nat.le_add_right N₀ j.1))
                hL' hR' hPL'.1 hPR'.1
            · intro j h' hP'
              simpa [rowSpecVerts_col_eq] using single_col_stationary_contraction zRt vRt xs hLcnt
                (uRt (N₀ + j.1 + 1)) hδ0 hδ1 (hAssump (N₀ + j.1) (Nat.le_add_right N₀ j.1))
                h' hP'.1 (hex h' hP'.1 hP'.2)
          simpa [mul_zero] using htail0.const_mul (leftF mid)
        have hsum0 := tendsto_finset_sum_zero (Finset.univ : Finset (Fin xs.length → Bool))
          fun mid _ ↦ hmid_zero mid
        refine hsum0.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
        dsimp only []
        have hadd : N₀ + (N - N₀) = N := Nat.add_sub_of_le hN
        rw [stackPartition_def]
        have hcast := rectPartition_colCast hadd.symm
          (fun i (j : Fin N) ↦ rowSpecVerts r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt vRt xs[i.1].1 j)
          (fun i (j : Fin (N₀ + (N - N₀))) ↦ rowSpecVerts r α
            (fun j : Fin (N₀ + (N - N₀)) ↦ uRt (j.1 + 1)) zRt vRt xs[i.1].1 j)
          (fun i ↦ xs[i.1].2.1) (fun i ↦ xs[i.1].2.2)
          (posIndicator N y) (fun _ ↦ false)
          (posIndicator (N₀ + (N - N₀)) y) (fun _ ↦ false)
          (fun i j ↦ by cases xs[i.1].1 <;> simp [rowSpecVerts_def])
          (fun j ↦ by simp [posIndicator_apply]) (fun _ ↦ rfl)
        rw [hcast, rectPartition_col_add xs.length N₀ (N - N₀)]
        symm; refine Finset.sum_congr rfl fun mid _ ↦ ?_
        congr 1
        · exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
            (fun i j ↦ by cases xs[i.1].1 <;> simp [rowSpecVerts_def])
            (fun j ↦ by simp [posIndicator_apply]) (fun _ ↦ rfl)
        · exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
            (fun i j ↦ by cases xs[i.1].1 <;> simp [rowSpecVerts_def])
            (fun j ↦ by
              simp only [posIndicator_apply, Fin.val_natAdd, decide_eq_false_iff_not, not_exists]
              intro i h; have := ((isBoundedPos_iff N₀ y).mp hy).2 i; omega)
            (fun _ ↦ rfl)
      exact tendsto_finset_sum_zero Finset.univ fun a _ ↦
        tendsto_finset_sum_zero Finset.univ fun m _ ↦ by
          simpa [mul_zero] using (hterm a m).const_mul _
    · have hzero : rem = fun _ ↦ 0 := funext fun N ↦ by
        simp only [rem]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hM0 : M = 0 := by omega
          subst hM0; simp
      rw [hzero]; exact tendsto_const_nhds
  refine (by simpa [sub_zero] using tendsto_const_nhds.sub hrem0 :
    Filter.Tendsto (fun N : ℕ ↦ L - rem N) Filter.atTop (nhds L)).congr'
    (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  exact (branching_rule_F_finite hr1 hr0 hα hN uRt zRt vRt
    (fun j _ ↦ hu j) hz hv hvz (fun j _ m ↦ huv j m) y hy).symm

/-- **Proposition 2.2 (infinite-column dual left-tail branching rule, `thm:branching-rule`,
`eq:branching-rule-T`)**: under the contraction assumption `(2.6)`, the finite-width dual
branching sum for `G` and `FT` converges as `N₁ → ∞` to the factorized product times
`FT_x(U_0 | Z)`. -/
theorem branching_rule_FT_tendsto
    {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N₀ : ℕ} (uLeft : ℕ → ℂ) (u₀ : Fin N₀ → ℂ) (zRt : Fin k → ℂ) (vRt : Fin M → ℂ)
    (huL : ∀ j, uLeft j ≠ 0) (hu0 : ∀ j, u₀ j ≠ 0)
    (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huvL : ∀ j m, (uLeft j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (huv0 : ∀ j m, (u₀ j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (x : Fin k → ℕ) (hx : IsBoundedPos N₀ x)
    (δ : ℝ) (hδ1 : δ < 1)
    (hAssump : ∀ j a m,
      ‖(weightW1 r α ((uLeft j / zRt a) ^ 2) / weightW4 α ((uLeft j / zRt a) ^ 2)) *
        (weightW4 α ((uLeft j / vRt m) ^ 2) / weightW1 r α ((uLeft j / vRt m) ^ 2))‖ ≤ δ) :
    Filter.Tendsto
      (fun N₁ : ℕ ↦
        let uL : Fin N₁ → ℂ := fun j ↦ uLeft (N₁ - 1 - j.1)
        ∑ y ∈ boundedPosFinset k (N₁ + N₀),
          partitionG r α (Fin.append uL u₀) vRt (fun i ↦ N₁ + x i) y *
            partitionFTFinite r α (Fin.append uL u₀) zRt y)
      Filter.atTop
      (nhds ((∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        partitionFTFinite r α u₀ zRt x)) := by
  let L : ℂ := (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
    partitionFTFinite r α u₀ zRt x
  let rem : ℕ → ℂ := fun N₁ ↦
    let uL : Fin N₁ → ℂ := fun j ↦ uLeft (N₁ - 1 - j.1)
    ∑ a : Fin k, ∑ m : Fin M,
      (∏ a' : Fin k, if a'.1 < a.1 then
          ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
        (∏ m' : Fin M, if m.1 ≤ m'.1 then
            couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
        (vRt m / zRt a) *
        stackPartition r α (Fin.append uL u₀) zRt vRt
          (branchingFTStack k M a m) (fun _ ↦ false)
          (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i))
  have hrem0 : Filter.Tendsto rem Filter.atTop (nhds 0) := by
    by_cases hkM : 0 < k ∧ 0 < M
    · obtain ⟨hk, hM⟩ := hkM
      have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hAssump 0 ⟨0, hk⟩ ⟨0, hM⟩)
      have hterm : ∀ (a : Fin k) (m : Fin M),
          Filter.Tendsto
            (fun N₁ : ℕ ↦
              let uL : Fin N₁ → ℂ := fun j ↦ uLeft (N₁ - 1 - j.1)
              stackPartition r α (Fin.append uL u₀) zRt vRt
                (branchingFTStack k M a m) (fun _ ↦ false)
                (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i)))
            Filter.atTop (nhds 0) := by
        intro a m
        let xs := branchingFTStack k M a m
        obtain ⟨hLcnt, hBcnt, hBpre, hex⟩ := branchingFTStack_combinatorics a m
        obtain ⟨C, hC0, hC⟩ := single_col_uniform_bound hr1 hr0 hα hk hM zRt vRt hz hv hvz
          hδ1 xs hLcnt
        let P : (Fin xs.length → Bool) → Prop :=
          fun h ↦ countTrue h = k ∧ a.1 + 1 ≤ prefixCount (a.1 + m.1 + 1) h
        have hPL : P (fun i ↦ xs[i.1].2.1) := ⟨hBcnt, hBpre⟩
        let rightF (mid : Fin xs.length → Bool) : ℂ :=
          rectPartition xs.length N₀
            (fun i j ↦ rowSpecVerts r α u₀ zRt vRt xs[i.1].1 j)
            mid (fun i ↦ xs[i.1].2.2) (fun _ ↦ false) (posIndicator N₀ x)
        let tailF (mid : Fin xs.length → Bool) (N₁ : ℕ) : ℂ :=
          let uL : Fin N₁ → ℂ := fun j ↦ uLeft (N₁ - 1 - j.1)
          rectPartition xs.length N₁ (fun i j ↦ rowSpecVerts r α uL zRt vRt xs[i.1].1 j)
            (fun i ↦ xs[i.1].2.1) mid (fun _ ↦ false) (fun _ ↦ false)
        have hmid_zero : ∀ mid : Fin xs.length → Bool,
            Filter.Tendsto (fun N₁ : ℕ ↦ tailF mid N₁ * rightF mid) Filter.atTop (nhds 0) := by
          intro mid
          have htail0 : Filter.Tendsto (tailF mid) Filter.atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have htb := tendsto_tailBound_zero (M_step := (2 : ℝ) ^ xs.length * C)
              (by positivity) hδ0 hδ1
              (potential (fun i : Fin xs.length ↦ xs[i.1].2.1) - potential mid)
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N₁ ↦ ?_) htb
            let uL : Fin N₁ → ℂ := fun j ↦ uLeft (N₁ - 1 - j.1)
            refine rectPartition_tail_norm_le_fwd P hC0 hδ0 N₁ _
              (fun i j _ _ _ _ ↦ rowSpecVerts_particle_conservation uL zRt vRt xs[i.1].1 j)
              ?_ ?_ ?_ _ mid hPL
            · intro j hL' hR' hne' hPL'
              have hp := single_col_nonzero_props _
                (fun i _ _ _ _ ↦ rowSpecVerts_particle_conservation uL zRt vRt xs[i.1].1 j)
                hL' hR' hne'
              exact ⟨hp.1.symm.trans hPL'.1, hPL'.2.trans (hp.2.1 _)⟩
            · intro j hL' hR' hPL' hPR'
              simpa [rowSpecVerts_col_eq] using hC (uL j) (huL _) (huvL _) (hAssump _)
                hL' hR' hPL'.1 hPR'.1
            · intro j h' hP'
              simpa [rowSpecVerts_col_eq] using single_col_stationary_contraction zRt vRt xs hLcnt
                (uL j) hδ0 hδ1 (hAssump _) h' hP'.1 (hex h' hP'.1 hP'.2)
          simpa [zero_mul] using htail0.mul_const (rightF mid)
        have hsum0 := tendsto_finset_sum_zero (Finset.univ : Finset (Fin xs.length → Bool))
          fun mid _ ↦ hmid_zero mid
        refine hsum0.congr (fun N₁ ↦ ?_)
        dsimp only []
        rw [stackPartition_def, rectPartition_col_add xs.length N₁ N₀]
        symm; refine Finset.sum_congr rfl fun mid _ ↦ ?_
        congr 1
        · exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
            (fun i j ↦ by cases xs[i.1].1 <;> simp [rowSpecVerts_def]) (fun _ ↦ rfl)
            (fun j ↦ by
              simp only [posIndicator_apply, Fin.val_castAdd, decide_eq_false_iff_not, not_exists]
              intro i h; have := ((isBoundedPos_iff N₀ x).mp hx).1.1 i; have := j.isLt; omega)
        · exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
            (fun i j ↦ by cases xs[i.1].1 <;> simp [rowSpecVerts_def]) (fun _ ↦ rfl)
            (fun j ↦ by
              simp only [posIndicator_apply, Fin.val_natAdd, Fin.val_cast, decide_eq_decide]
              exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩)
      exact tendsto_finset_sum_zero Finset.univ fun a _ ↦
        tendsto_finset_sum_zero Finset.univ fun m _ ↦ by
          simpa [mul_zero] using (hterm a m).const_mul _
    · have hzero : rem = fun _ ↦ 0 := funext fun N₁ ↦ by
        simp only [rem]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hM0 : M = 0 := by omega
          subst hM0; simp
      rw [hzero]; exact tendsto_const_nhds
  refine (by simpa [sub_zero] using tendsto_const_nhds.sub hrem0 :
    Filter.Tendsto (fun N₁ : ℕ ↦ L - rem N₁) Filter.atTop (nhds L)).congr (fun N₁ ↦ ?_)
  exact (branching_rule_FT_finite hr1 hr0 hα (fun j : Fin N₁ ↦ uLeft (N₁ - 1 - j.1)) u₀ zRt vRt
    (fun j ↦ huL _) hu0 hz hv hvz (fun j m ↦ huvL _ m) huv0 x hx).symm

end MainLimits

end Papers.arxiv_2606_22004

end
