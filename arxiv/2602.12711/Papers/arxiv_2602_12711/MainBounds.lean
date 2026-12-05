module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitatsu Tomita, Tomohiro I, "Another Way to
   Lower the Bound for Distinct Squares", arXiv:2602.12711, https://arxiv.org/abs/2602.12711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12711.CircuitSets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Distinct Squares Bound via Rauzy-Graph Circuit Loads

This module formalizes the charging analysis and main distinct-squares upper bounds from Section 3
of Eitatsu Tomita and Tomohiro I, *"Another Way to Lower the Bound for Distinct Squares"*
(`arXiv:2602.12711`):

- `avgLoad` (`main.tex:410-416`) and `circuitLoad`, assigning each circuit in `CS_w(z)` the load
  `|SQ_w(z)| / |CS_w(z)|`.
- `avgLoad_le` (Lemma `lemma:avg`, `main.tex:423-450`): `avg_w(z) ≤ |z| / (|z| + 1)`.
- `circuitLoad_le_of_order` (Lemma `lemma:sqload`, `main.tex:454-459`): every circuit in
  `Γ_w(ℓ)` is loaded with at most `(ℓ + 1) / (ℓ + 2)` squares.
- `lemma_sqs_short_counterexample` together with sharp repairs `sqs_short_bound`,
  `sqs_short_bound_natSqrt`, `sqs_short_le_sub_sqrt`, and `sqs_short_le_sub_sqrt_of_sq` for
  Lemma `lemma:sqs_short` (`main.tex:463-475`).
- `sqs_long_harmonic_bound`, `sqs_long_log_bound`, and `sqs_long_theta_log`
  (Lemma `lemma:sqs_long`, `main.tex:478-501`).
- `distinct_squares_le_sub_log` and `distinct_squares_le_sub_theta_log`
  (Theorem `theo:n-thetan`, `main.tex:505-508`): `|SQ_w| ≤ n - (1/4) * log n` and
  `|SQ_w| ≤ n - Θ(log n)` for every word `w` of length `n` over any alphabet with `[DecidableEq α]`.
- Intended-domain non-vacuity witnesses (`witness_aabaabaa`, `witness_sqs_short`,
  `witness_sqs_short_perfect_square`).
-/

public section

namespace Papers.arxiv_2602_12711

section CircuitLoads

variable {α : Type*} [LinearOrder α]

/-- **Average square load `avg_w(z) = |SQ_w(z)| / |CS_w(z)|`** (`main.tex:410-416`). -/
noncomputable def avgLoad (w z : List α) : ℝ :=
  ((squaresWithRoot w z).card : ℝ) / ((circuitSet w z).card : ℝ)

theorem avgLoad_nonneg (w z : List α) : 0 ≤ avgLoad w z := by
  unfold avgLoad
  positivity

/-- **Lemma `lemma:avg` (`main.tex:423-450`)**: for any word `w` and `z ∈ Lyn_w` with
`|CS_w(z)| ≥ 1`, `avg_w(z) ≤ |z| / (|z| + 1)`. -/
theorem avgLoad_le {w z : List α} (hz : z ∈ lyndonFactors w)
    (hcs : 1 ≤ (circuitSet w z).card) :
    avgLoad w z ≤ (z.length : ℝ) / ((z.length : ℝ) + 1) := by
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hcs_pos : (0 : ℝ) < (circuitSet w z).card := Nat.cast_pos.mpr (by omega)
  have hz_pos : (0 : ℝ) < (z.length : ℝ) + 1 := by positivity
  by_cases hsq0 : (squaresWithRoot w z).card = 0
  · simp only [avgLoad, hsq0, Nat.cast_zero, zero_div]
    positivity
  · have hpos : 1 ≤ (squaresWithRoot w z).card := by omega
    have hsq_eq := card_squaresWithRoot_eq hz hpos
    have hcs_ge := card_circuitSet_ge hz hpos
    have hs_le := maxMultRootCount_le_length (w := w) hl
    have hz1 : 1 ≤ z.length := hl.length_pos
    have hnat :
        (squaresWithRoot w z).card * (z.length + 1) ≤ z.length * (circuitSet w z).card := by
      rw [hsq_eq]
      set k := maxSquareHalfMult w z - 1
      set s := maxMultRootCount w z
      set L := z.length
      have hLk : L * k ≤ L * L * k := by
        have h1 : k ≤ L * k := Nat.le_mul_of_pos_left k hz1
        nlinarith
      have h1 : (L * k + s) * (L + 1) ≤ L * (2 * L * k + s + 1) := by nlinarith
      exact le_trans h1 (Nat.mul_le_mul_left L hcs_ge)
    have hreal :
        ((squaresWithRoot w z).card : ℝ) * ((z.length : ℝ) + 1) ≤
          (z.length : ℝ) * ((circuitSet w z).card : ℝ) := by
      exact_mod_cast hnat
    rw [avgLoad, div_le_div_iff₀ hcs_pos hz_pos]
    exact hreal

/-- The square load assigned to an elementary directed circuit `C` in `Γ_w` (`main.tex:415`):
`avg_w(z)` for the unique `z ∈ Lyn_w` with `C ∈ CS_w(z)`, and `0` outside `⋃_{z ∈ Lyn_w} CS_w(z)`.
-/
noncomputable def circuitLoad (w : List α)
    (C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) : ℝ := by
  classical
  exact if hC : C ∈ unionCircuitSet w then
    avgLoad w (mem_unionCircuitSet_iff.mp hC).choose
  else 0

theorem circuitLoad_nonneg (w : List α)
    (C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)) :
    0 ≤ circuitLoad w C := by
  classical
  unfold circuitLoad
  split_ifs
  · exact avgLoad_nonneg _ _
  · exact le_rfl

theorem circuitLoad_eq_avgLoad {w z : List α} (hz : z ∈ lyndonFactors w)
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (hC : C ∈ circuitSet w z) :
    circuitLoad w C = avgLoad w z := by
  classical
  have hCu : C ∈ unionCircuitSet w := mem_unionCircuitSet_iff.mpr ⟨z, hz, hC⟩
  simp only [circuitLoad, dite_eq_left hCu]
  set z' := (mem_unionCircuitSet_iff.mp hCu).choose
  have hz'_spec : z' ∈ lyndonFactors w ∧ C ∈ circuitSet w z' :=
    (mem_unionCircuitSet_iff.mp hCu).choose_spec
  have heq : z' = z := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (circuitSet_pairwiseDisjoint w (Finset.mem_coe.mpr hz'_spec.1) (Finset.mem_coe.mpr hz) hne)
      hz'_spec.2 hC
  rw [heq]

theorem circuitLoad_eq_zero_of_notMem {w : List α}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (hC : C ∉ unionCircuitSet w) :
    circuitLoad w C = 0 := by
  classical
  simp [circuitLoad, dite_eq_right hC]

private theorem div_succ_le_div_succ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + 1) ≤ b / (b + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

/-- **Lemma `lemma:sqload` (`main.tex:454-459`)**: every circuit `C ∈ ⋃_{z ∈ Lyn_w} CS_w(z)` lying
in `Γ_w(ℓ)` is loaded with at most `(ℓ + 1) / (ℓ + 2)` squares. -/
theorem circuitLoad_le_of_order {w : List α} {ℓ : ℕ}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (hC : C ∈ unionCircuitSetAtOrder w ℓ) :
    circuitLoad w C ≤ ((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2) := by
  obtain ⟨hCu, hord⟩ := mem_unionCircuitSetAtOrder_iff.mp hC
  obtain ⟨z, hz, hCz⟩ := mem_unionCircuitSet_iff.mp hCu
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  have hcs : 1 ≤ (circuitSet w z).card := Finset.card_pos.mpr ⟨C, hCz⟩
  obtain ⟨m, hm, harc⟩ := isInCircuitSet_iff.mp ((mem_circuitSet_iff hl).mp hCz)
  have hm_ord : circuitOrder w C = m - 1 := circuitOrder_eq_of_arcSet hz hm harc
  have hz_le : z.length ≤ ℓ + 1 := by
    have := hl.length_pos
    omega
  rw [circuitLoad_eq_avgLoad hz hCz]
  calc avgLoad w z
      ≤ (z.length : ℝ) / ((z.length : ℝ) + 1) := avgLoad_le hz hcs
    _ ≤ ((ℓ : ℝ) + 1) / (((ℓ : ℝ) + 1) + 1) :=
        div_succ_le_div_succ (Nat.cast_nonneg _) (by exact_mod_cast hz_le)
    _ = ((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2) := by ring

/-- General form of Lemma `lemma:sqload`: any circuit `C` whose order (when loaded) is `ℓ` has
load at most `(ℓ + 1) / (ℓ + 2)`. -/
theorem circuitLoad_le_of_order_general {w : List α} {ℓ : ℕ}
    {C : ElementaryCircuit (fullRauzyGraph w) (fullRauzyOrientation w)}
    (hord : C ∈ unionCircuitSet w → circuitOrder w C = ℓ) :
    circuitLoad w C ≤ ((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2) := by
  by_cases hCu : C ∈ unionCircuitSet w
  · exact circuitLoad_le_of_order (mem_unionCircuitSetAtOrder_iff.mpr ⟨hCu, hord hCu⟩)
  · rw [circuitLoad_eq_zero_of_notMem hCu]
    positivity

/-- The sum of `circuitLoad` over all circuits in `⋃_{z ∈ Lyn_w} CS_w(z)` equals `|SQ_w|`. -/
theorem sum_circuitLoad_unionCircuitSet (w : List α) :
    ∑ C ∈ unionCircuitSet w, circuitLoad w C = ((squares w).card : ℝ) := by
  classical
  have hunion : unionCircuitSet w = (lyndonFactors w).biUnion (circuitSet w) := by
    ext C
    simp [mem_unionCircuitSet_iff]
  rw [hunion, Finset.sum_biUnion (circuitSet_pairwiseDisjoint w),
    card_squares_eq_sum_squaresWithRoot w, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hconst : ∑ C ∈ circuitSet w z, circuitLoad w C =
      ∑ _C ∈ circuitSet w z, avgLoad w z :=
    Finset.sum_congr rfl fun C hC ↦ circuitLoad_eq_avgLoad hz hC
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  by_cases hsq0 : (squaresWithRoot w z).card = 0
  · simp [avgLoad, hsq0]
  · have hcs_pos : 1 ≤ (circuitSet w z).card := by
      have hge := card_circuitSet_ge hz (by omega)
      omega
    have hcs_ne : ((circuitSet w z).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [avgLoad, mul_div_cancel₀ _ hcs_ne]

/-- Grouping the total square load by Rauzy-graph order `ℓ ∈ [0..|w|]` recovers `|SQ_w|`. -/
theorem sum_circuitLoad_by_order (w : List α) :
    ∑ ℓ ∈ Finset.range (w.length + 1),
      ∑ C ∈ unionCircuitSetAtOrder w ℓ, circuitLoad w C = ((squares w).card : ℝ) := by
  classical
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (w.length + 1) : Set ℕ) (unionCircuitSetAtOrder w) := by
    intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint (unionCircuitSetAtOrder w ℓ₁) (unionCircuitSetAtOrder w ℓ₂)
    rw [Finset.disjoint_left]
    intro C h1 h2
    exact hne ((mem_unionCircuitSetAtOrder_iff.mp h1).2.symm.trans
      (mem_unionCircuitSetAtOrder_iff.mp h2).2)
  have hunion :
      (Finset.range (w.length + 1)).biUnion (unionCircuitSetAtOrder w) = unionCircuitSet w := by
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_unionCircuitSetAtOrder_iff]
    constructor
    · rintro ⟨_, _, hCu, _⟩; exact hCu
    · intro hCu
      exact ⟨circuitOrder w C, Nat.lt_succ_of_lt (circuitOrder_lt_length hCu), hCu, rfl⟩
  rw [← Finset.sum_biUnion hdisj, hunion, sum_circuitLoad_unionCircuitSet]

/-- Core charging bound: if every Lyndon root `z ∈ Lyn_w` with `SQ_w(z) ≠ ∅` satisfies
`|z| ≤ B` (`0 ≤ B`), then `|SQ_w| ≤ |w| - |w| / (B + 1)`. -/
private theorem card_squares_le_of_lyndonRoot_le (w : List α) {B : ℝ} (hB : 0 ≤ B)
    (hroot : ∀ z ∈ lyndonFactors w, 1 ≤ (squaresWithRoot w z).card → (z.length : ℝ) ≤ B) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - (w.length : ℝ) / (B + 1) := by
  have hB1 : 0 < B + 1 := by linarith
  have hsum :
      ((squares w).card : ℝ) ≤
        (B / (B + 1)) * ∑ z ∈ lyndonFactors w, ((circuitSet w z).card : ℝ) := by
    rw [card_squares_eq_sum_squaresWithRoot w, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    by_cases hsq0 : (squaresWithRoot w z).card = 0
    · rw [hsq0, Nat.cast_zero]
      positivity
    · have hpos : 1 ≤ (squaresWithRoot w z).card := by omega
      have hcs_pos : 1 ≤ (circuitSet w z).card := by
        have hge := card_circuitSet_ge hz hpos
        omega
      have hcs_ne : ((circuitSet w z).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have havg : avgLoad w z ≤ B / (B + 1) :=
        le_trans (avgLoad_le hz hcs_pos)
          (div_succ_le_div_succ (Nat.cast_nonneg _) (hroot z hz hpos))
      calc ((squaresWithRoot w z).card : ℝ)
          = avgLoad w z * ((circuitSet w z).card : ℝ) := by
            rw [avgLoad, div_mul_cancel₀ _ hcs_ne]
        _ ≤ (B / (B + 1)) * ((circuitSet w z).card : ℝ) :=
            mul_le_mul_of_nonneg_right havg (Nat.cast_nonneg _)
  have hcs_sum :
      ∑ z ∈ lyndonFactors w, ((circuitSet w z).card : ℝ) ≤ (w.length : ℝ) := by
    rw [← Nat.cast_sum, ← card_unionCircuitSet_eq_sum]
    exact_mod_cast card_unionCircuitSet_le w
  have hmul :
      ((squares w).card : ℝ) ≤ (B / (B + 1)) * (w.length : ℝ) :=
    le_trans hsum (mul_le_mul_of_nonneg_left hcs_sum (by positivity))
  have hident : (B / (B + 1)) * (w.length : ℝ) = (w.length : ℝ) - (w.length : ℝ) / (B + 1) := by
    field_simp
    ring
  linarith

/-- Ordered-alphabet harmonic bound (core of Lemma `lemma:sqs_long`, `main.tex:478-501`): if `w`
contains a square of length `2 * M`, then `|SQ_w| ≤ |w| - ∑ m ∈ [1..M], 1 / (m + 1)`. -/
private theorem sqs_long_harmonic_bound_ordered {w : List α} {s : List α} {M : ℕ}
    (hs : s ∈ squares w) (hlen : s.length = 2 * M) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) + 1) := by
  have hs_bi : s ∈ (lyndonFactors w).biUnion (squaresWithRoot w) := by
    rwa [← squares_eq_biUnion_squaresWithRoot]
  obtain ⟨z, hz, hsz⟩ := Finset.mem_biUnion.mp hs_bi
  have hl : IsLyndon z := (mem_lyndonFactors_iff.mp hz).2
  obtain ⟨_, x, hx, r, hr, hs_eq⟩ := mem_squaresWithRoot_iff.mp hsz
  have hx_len : x.length = z.length := length_eq_of_mem_conjClass hx
  have hx_ne : x ≠ [] := List.ne_nil_of_length_pos (hx_len ▸ hl.length_pos)
  have hM_eq : M = r * z.length := by
    have h1 := congrArg List.length hs_eq
    rw [hlen, length_wordPow, hx_len, mul_assoc] at h1
    omega
  have hM_le_w : M ≤ w.length := by
    have := length_le_of_mem_factors (mem_squares_iff.mp hs).1
    omega
  have hM_sub : conjPowers z M ⊆ factors w := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_conjPowers_iff.mp hu
    have hy_in_x : y ∈ conjClass x := by rwa [conjClass_eq_of_mem hx]
    obtain ⟨δ, hδ, hrot⟩ := mem_conjClass_iff.mp hy_in_x
    have hbound : δ % x.length + M ≤ (2 * r) * x.length := by
      rw [Nat.mod_eq_of_lt hδ, hM_eq, hx_len, mul_assoc]
      have : z.length ≤ r * z.length := by nlinarith [hl.length_pos]
      omega
    have hinf : fracPow y M <:+: wordPow x (2 * r) := by
      rw [← hrot]
      exact fracPow_rotate_isInfix_wordPow hx_ne hbound
    exact isInfix_trans_mem_factors (hs_eq ▸ hinf) (mem_squares_iff.mp hs).1
  have hnu_pos : ∀ ℓ < M, 1 ≤ (rauzyGraph w ℓ).cyclomaticNumber := by
    intro ℓ hℓ
    have hsub : conjPowers z (ℓ + 1) ⊆ factors w :=
      conjPowers_subset_factors_of_le hz (by omega) hM_sub
    have h1 := one_le_cyclomaticNumber_rauzyGraph_of_conjPowers hz (Nat.succ_pos ℓ) hsub
    rwa [Nat.succ_sub_one] at h1
  let pen : ℕ → ℝ := fun ℓ ↦ if ℓ < M then (1 : ℝ) / ((ℓ : ℝ) + 2) else 0
  have hslice : ∀ ℓ ∈ Finset.range (w.length + 1),
      ∑ C ∈ unionCircuitSetAtOrder w ℓ, circuitLoad w C ≤
        ((rauzyGraph w ℓ).cyclomaticNumber : ℝ) - pen ℓ := by
    intro ℓ _
    have hle_sum :
        ∑ C ∈ unionCircuitSetAtOrder w ℓ, circuitLoad w C ≤
          ((unionCircuitSetAtOrder w ℓ).card : ℝ) * (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) := by
      calc ∑ C ∈ unionCircuitSetAtOrder w ℓ, circuitLoad w C
          ≤ ∑ _C ∈ unionCircuitSetAtOrder w ℓ, (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) :=
            Finset.sum_le_sum fun C hC ↦ circuitLoad_le_of_order hC
        _ = ((unionCircuitSetAtOrder w ℓ).card : ℝ) * (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((unionCircuitSetAtOrder w ℓ).card : ℝ) ≤
        ((rauzyGraph w ℓ).cyclomaticNumber : ℝ) := by
      exact_mod_cast card_unionCircuitSetAtOrder_le w ℓ
    have hden_pos : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
    have hfrac_le1 : ((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    dsimp only [pen]
    split_ifs with hℓM
    · have hnu1 : (1 : ℝ) ≤ ((rauzyGraph w ℓ).cyclomaticNumber : ℝ) := by
        exact_mod_cast hnu_pos ℓ hℓM
      by_cases hc0 : (unionCircuitSetAtOrder w ℓ).card = 0
      · rw [hc0, Nat.cast_zero, zero_mul] at hle_sum
        have h1_le : (1 : ℝ) / ((ℓ : ℝ) + 2) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith
        linarith
      · have hc1 : (1 : ℝ) ≤ ((unionCircuitSetAtOrder w ℓ).card : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ (unionCircuitSetAtOrder w ℓ).card)
        have hsplit :
            ((unionCircuitSetAtOrder w ℓ).card : ℝ) * (((ℓ : ℝ) + 1) / ((ℓ : ℝ) + 2)) =
              ((unionCircuitSetAtOrder w ℓ).card : ℝ) -
                ((unionCircuitSetAtOrder w ℓ).card : ℝ) / ((ℓ : ℝ) + 2) := by
          field_simp; ring
        have hdiv_ge :
            (1 : ℝ) / ((ℓ : ℝ) + 2) ≤
              ((unionCircuitSetAtOrder w ℓ).card : ℝ) / ((ℓ : ℝ) + 2) :=
          div_le_div_of_nonneg_right hc1 (le_of_lt hden_pos)
        linarith
    · calc ∑ C ∈ unionCircuitSetAtOrder w ℓ, circuitLoad w C
          ≤ ((unionCircuitSetAtOrder w ℓ).card : ℝ) * 1 :=
            le_trans hle_sum (mul_le_mul_of_nonneg_left hfrac_le1 (Nat.cast_nonneg _))
        _ ≤ ((rauzyGraph w ℓ).cyclomaticNumber : ℝ) - 0 := by linarith
  have htotal := Finset.sum_le_sum hslice
  rw [sum_circuitLoad_by_order, Finset.sum_sub_distrib, ← Nat.cast_sum,
    sum_rauzyGraph_cyclomaticNumber] at htotal
  have hpen_eq :
      ∑ ℓ ∈ Finset.range (w.length + 1), pen ℓ =
        ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) + 1) := by
    have hfilt :
        ∑ ℓ ∈ Finset.range (w.length + 1), pen ℓ =
          ∑ ℓ ∈ (Finset.range (w.length + 1)).filter (· < M), (1 : ℝ) / ((ℓ : ℝ) + 2) := by
      simp only [pen, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hrange_eq : (Finset.range (w.length + 1)).filter (· < M) = Finset.range M := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, hrange_eq]
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ + 1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_range] at hℓ
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro ℓ₁ _ ℓ₂ _ heq; omega
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro ℓ _
      push_cast
      ring
  linarith

end CircuitLoads

section OrderFreeTransfer

/-- Encoding a word `w : List α` over `[DecidableEq α]` into `List ℕ` via `w.dedup.idxOf`
preserves length, squares (bijectively), and square lengths. -/
private theorem exists_nat_word_equiv_squares {α : Type*} [DecidableEq α] (w : List α) :
    ∃ w' : List ℕ,
      w'.length = w.length ∧
      (squares w').card = (squares w).card ∧
      (∀ s ∈ squares w, ∃ s' ∈ squares w', s'.length = s.length) ∧
      (∀ s' ∈ squares w', ∃ s ∈ squares w, s.length = s'.length) := by
  let enc : α → ℕ := fun a ↦ w.dedup.idxOf a
  let w' : List ℕ := w.map enc
  have henc_inj : ∀ a ∈ w, ∀ b ∈ w, enc a = enc b → a = b := by
    intro a ha b hb heq
    have ha' : a ∈ w.dedup := List.mem_dedup.mpr ha
    have hb' : b ∈ w.dedup := List.mem_dedup.mpr hb
    have hlt_a : enc a < w.dedup.length := List.idxOf_lt_length_of_mem ha'
    have hlt_b : enc b < w.dedup.length := List.idxOf_lt_length_of_mem hb'
    have hga : w.dedup[enc a]'hlt_a = a := List.getElem_idxOf hlt_a
    have hgb : w.dedup[enc b]'hlt_b = b := List.getElem_idxOf hlt_b
    rw [← hga, ← hgb]
    congr 1
  have hmap_inj : Set.InjOn (List.map enc) (factors w : Set (List α)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hsub₁ : ∀ a ∈ u₁, a ∈ w := (mem_factors_iff.mp (Finset.mem_coe.mp hu₁)).subset
    have hsub₂ : ∀ a ∈ u₂, a ∈ w := (mem_factors_iff.mp (Finset.mem_coe.mp hu₂)).subset
    have hlen : u₁.length = u₂.length := by
      have := congrArg List.length heq
      simpa using this
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hgi : (u₁.map enc)[i]'(by simpa using hi₁) = (u₂.map enc)[i]'(by simpa using hi₂) := by
      congr 1
    rw [List.getElem_map, List.getElem_map] at hgi
    exact henc_inj _ (hsub₁ _ (List.getElem_mem hi₁)) _ (hsub₂ _ (List.getElem_mem hi₂)) hgi
  have hsq_eq : squares w' = (squares w).image (List.map enc) := by
    ext t
    rw [Finset.mem_image]
    constructor
    · intro ht
      obtain ⟨ht_fac, ht_sq⟩ := mem_squares_iff.mp ht
      obtain ⟨x, hx_ne, rfl⟩ := (isSquare_iff _).mp ht_sq
      obtain ⟨p, q, hpq⟩ := mem_factors_iff.mp ht_fac
      let s := (w.drop p.length).take (x ++ x).length
      have hs_inf : s <:+: w :=
        (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      have hs_map : s.map enc = x ++ x := by
        dsimp only [s]
        rw [List.map_take, List.map_drop]
        change (w'.drop p.length).take (x ++ x).length = x ++ x
        rw [← hpq, List.append_assoc, List.drop_left, List.take_left]
      have hs_len : s.length = 2 * x.length := by
        have := congrArg List.length hs_map
        rw [List.length_map, List.length_append] at this
        omega
      let x₁ := s.take x.length
      let x₂ := s.drop x.length
      have hx₁_fac : x₁ ∈ factors w :=
        mem_factors_iff.mpr ((List.take_prefix _ _).isInfix.trans hs_inf)
      have hx₂_fac : x₂ ∈ factors w :=
        mem_factors_iff.mpr ((List.drop_suffix _ _).isInfix.trans hs_inf)
      have hx₁_map : x₁.map enc = x := by
        dsimp only [x₁]
        rw [List.map_take, hs_map, List.take_left]
      have hx₂_map : x₂.map enc = x := by
        dsimp only [x₂]
        rw [List.map_drop, hs_map, List.drop_left]
      have hx₁_eq : x₁ = x₂ := hmap_inj hx₁_fac hx₂_fac (hx₁_map.trans hx₂_map.symm)
      have hs_sq : IsSquare s := by
        refine (isSquare_iff s).mpr ⟨x₁, ?_, ?_⟩
        · intro h0
          exact hx_ne (by simpa [h0] using hx₁_map.symm)
        · conv_lhs => rw [← List.take_append_drop x.length s]
          change x₁ ++ x₂ = x₁ ++ x₁
          rw [hx₁_eq]
      exact ⟨s, mem_squares_iff.mpr ⟨mem_factors_iff.mpr hs_inf, hs_sq⟩, hs_map⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs_fac, hs_sq⟩ := mem_squares_iff.mp hs
      obtain ⟨x, hx_ne, rfl⟩ := (isSquare_iff _).mp hs_sq
      refine mem_squares_iff.mpr ⟨mem_factors_iff.mpr ?_,
        (isSquare_iff _).mpr ⟨x.map enc, ?_, List.map_append⟩⟩
      · exact (mem_factors_iff.mp hs_fac).map enc
      · intro h0
        exact hx_ne (List.map_eq_nil_iff.mp h0)
  have hcard : (squares w').card = (squares w).card := by
    rw [hsq_eq, Finset.card_image_of_injOn]
    exact hmap_inj.mono fun s hs ↦ Finset.mem_coe.mpr (mem_squares_iff.mp hs).1
  refine ⟨w', List.length_map enc, hcard, ?_, ?_⟩
  · intro s hs
    exact ⟨s.map enc, by rw [hsq_eq]; exact Finset.mem_image_of_mem _ hs, List.length_map enc⟩
  · intro s' hs'
    rw [hsq_eq] at hs'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
    exact ⟨s, hs, (List.length_map enc).symm⟩

end OrderFreeTransfer

section MainTheorems

/-- **Counterexample to the literal inequality in Lemma `lemma:sqs_short` (`main.tex:463-475`)**:
for `w = aa` (`n = 2`), every square in `w` has length `2 < 2√2`, yet
`|SQ_w| = 1 > 2 - √2`. -/
theorem lemma_sqs_short_counterexample :
    let w : List Bool := [false, false]
    w.length = 2 ∧
    (∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) ∧
    (w.length : ℝ) - Real.sqrt w.length < ((squares w).card : ℝ) := by
  dsimp only
  let w : List Bool := [false, false]
  have hsq_set : squares w = {w} := by
    ext s
    rw [mem_squares_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hs_fac, hs_sq⟩
      obtain ⟨x, hx_ne, rfl⟩ := (isSquare_iff _).mp hs_sq
      have hle : (x ++ x).length ≤ 2 := length_le_of_mem_factors hs_fac
      have hx_pos : 0 < x.length := List.length_pos_iff.mpr hx_ne
      rw [List.length_append] at hle
      have hx_len : x.length = 1 := by omega
      have hlen2 : (x ++ x).length = 2 := by rw [List.length_append]; omega
      obtain ⟨p, q, hpq⟩ := mem_factors_iff.mp hs_fac
      have hpl := congrArg List.length hpq
      have hwlen : w.length = 2 := rfl
      rw [List.length_append, List.length_append, hlen2, hwlen] at hpl
      have hp0 : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hq0 : q = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [hp0, hq0] using hpq
    · rintro rfl
      exact ⟨mem_factors_iff.mpr List.infix_rfl, (isSquare_iff _).mpr ⟨[false], by decide, rfl⟩⟩
  have hcard : (squares w).card = 1 := by rw [hsq_set, Finset.card_singleton]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨rfl, ?_, ?_⟩
  · intro s hs
    rw [hsq_set, Finset.mem_singleton] at hs
    subst hs
    change ((2 : ℕ) : ℝ) < 2 * Real.sqrt ((2 : ℕ) : ℝ)
    push_cast
    linarith
  · rw [hcard]
    change ((2 : ℕ) : ℝ) - Real.sqrt ((2 : ℕ) : ℝ) < ((1 : ℕ) : ℝ)
    push_cast
    linarith

/-- If `SQ_{w'}(z)` is nonempty and squares of `w'` pull back to equal-length squares of `w`,
then `w` contains a square of length at least `2 * |z|`. -/
private theorem exists_square_ge_two_mul_length {α : Type*} [DecidableEq α]
    {w : List α} {w' : List ℕ}
    (hback : ∀ s' ∈ squares w', ∃ s ∈ squares w, s.length = s'.length)
    {z : List ℕ} (hpos : 1 ≤ (squaresWithRoot w' z).card) :
    ∃ s ∈ squares w, 2 * z.length ≤ s.length := by
  obtain ⟨s', hs'⟩ := Finset.card_pos.mp hpos
  obtain ⟨hs'_sq, x, hx, r, hr, hs'_eq⟩ := mem_squaresWithRoot_iff.mp hs'
  obtain ⟨s, hs, hslen⟩ := hback s' hs'_sq
  refine ⟨s, hs, ?_⟩
  rw [hslen, hs'_eq, length_wordPow, length_eq_of_mem_conjClass hx]
  nlinarith

/-- **Sharp repair of Lemma `lemma:sqs_short` (`main.tex:463-475`, original hypothesis)**:
for any word `w` of length `n` containing no square of length `≥ 2√n`,
`|SQ_w| ≤ n - n / (√n + 1)`. -/
theorem sqs_short_bound {α : Type*} [DecidableEq α] (w : List α)
    (hshort : ∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - (w.length : ℝ) / (Real.sqrt w.length + 1) := by
  obtain ⟨w', hlen, hcard, _, hback⟩ := exists_nat_word_equiv_squares w
  rw [← hcard, ← hlen]
  refine card_squares_le_of_lyndonRoot_le w' (Real.sqrt_nonneg _) ?_
  intro z _ hpos
  obtain ⟨s, hs, h2z_nat⟩ := exists_square_ge_two_mul_length hback hpos
  have hs_lt : (s.length : ℝ) < 2 * Real.sqrt w'.length := hlen ▸ hshort s hs
  have h2z : (2 : ℝ) * (z.length : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast h2z_nat
  linarith

/-- **Integer-floor sharp repair of Lemma `lemma:sqs_short` (`main.tex:463-475`)**:
for any nonempty word `w` of length `n ≥ 1` containing no square of length `≥ 2√n`,
`|SQ_w| ≤ n - n / (⌊√(n - 1)⌋ + 1)` (recovering `n - √n` whenever `n` is a perfect square). -/
theorem sqs_short_bound_natSqrt {α : Type*} [DecidableEq α] (w : List α) (hw : 1 ≤ w.length)
    (hshort : ∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) :
    ((squares w).card : ℝ) ≤
      (w.length : ℝ) - (w.length : ℝ) / ((Nat.sqrt (w.length - 1) : ℝ) + 1) := by
  obtain ⟨w', hlen, hcard, _, hback⟩ := exists_nat_word_equiv_squares w
  rw [← hcard, ← hlen]
  refine card_squares_le_of_lyndonRoot_le w' (Nat.cast_nonneg _) ?_
  intro z _ hpos
  obtain ⟨s, hs, h2z_nat⟩ := exists_square_ge_two_mul_length hback hpos
  have hs_lt : (s.length : ℝ) < 2 * Real.sqrt w'.length := hlen ▸ hshort s hs
  have hz_lt_sqrt : (z.length : ℝ) < Real.sqrt w'.length := by
    have h2z : (2 : ℝ) * (z.length : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast h2z_nat
    linarith
  have hz_sq_lt : ((z.length * z.length : ℕ) : ℝ) < (w'.length : ℝ) := by
    have hsq : (z.length : ℝ) ^ 2 < (Real.sqrt w'.length) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (w'.length : ℝ)]) hz_lt_sqrt
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    simpa [pow_two] using hsq
  have hz_sq_nat : z.length * z.length ≤ w'.length - 1 := by
    have hlt : z.length * z.length < w'.length := by exact_mod_cast hz_sq_lt
    omega
  have hz_le_nat : z.length ≤ Nat.sqrt (w'.length - 1) := Nat.le_sqrt.mpr hz_sq_nat
  exact_mod_cast hz_le_nat

/-- **Sharp repair of Lemma `lemma:sqs_short` (`main.tex:463-475`, original conclusion `n - √n`)**:
if `w` contains no square of length `> 2(√n - 1)`, then `|SQ_w| ≤ n - √n`. -/
theorem sqs_short_le_sub_sqrt {α : Type*} [DecidableEq α] (w : List α)
    (hshort : ∀ s ∈ squares w, (s.length : ℝ) ≤ 2 * (Real.sqrt w.length - 1)) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - Real.sqrt w.length := by
  by_cases hw0 : w.length = 0
  · have hnil : w = [] := List.length_eq_zero_iff.mp hw0
    subst hnil
    have hsq0 : squares ([] : List α) = ∅ := by
      ext s
      simp only [mem_squares_iff, Finset.notMem_empty, iff_false, not_and]
      intro hfac hsq
      have hlen := length_le_of_mem_factors hfac
      obtain ⟨x, hx_ne, rfl⟩ := (isSquare_iff _).mp hsq
      have := List.length_pos_iff.mpr hx_ne
      rw [List.length_append] at hlen
      omega
    simp [hsq0]
  · obtain ⟨w', hlen, hcard, _, hback⟩ := exists_nat_word_equiv_squares w
    have hw'_pos : 1 ≤ w'.length := by omega
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt w'.length := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hw'_pos)
    have hB : 0 ≤ Real.sqrt w'.length - 1 := by linarith
    have hbound := card_squares_le_of_lyndonRoot_le w' hB fun z _ hpos ↦ by
      obtain ⟨s, hs, h2z_nat⟩ := exists_square_ge_two_mul_length hback hpos
      have hs_le : (s.length : ℝ) ≤ 2 * (Real.sqrt w'.length - 1) := hlen ▸ hshort s hs
      have h2z : (2 : ℝ) * (z.length : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast h2z_nat
      linarith
    have hdiv : (w'.length : ℝ) / ((Real.sqrt w'.length - 1) + 1) = Real.sqrt w'.length := by
      have hpos : (0 : ℝ) < Real.sqrt w'.length := by linarith
      rw [sub_add_cancel, div_eq_iff (ne_of_gt hpos), Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hdiv] at hbound
    simpa [hcard, hlen] using hbound

/-- **Perfect-square case of Lemma `lemma:sqs_short` (`main.tex:463-475`)**: when `n = k²` is a
perfect square and `w` contains no square of length `≥ 2√n`, the literal bound `|SQ_w| ≤ n - √n`
holds verbatim. -/
theorem sqs_short_le_sub_sqrt_of_sq {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk : w.length = k * k)
    (hshort : ∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - Real.sqrt w.length := by
  refine sqs_short_le_sub_sqrt w fun s hs ↦ ?_
  have hsqrt : Real.sqrt (w.length : ℝ) = (k : ℝ) := by
    rw [hk, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
  have hlt := hshort s hs
  rw [hsqrt] at hlt ⊢
  obtain ⟨_, hs_sq⟩ := mem_squares_iff.mp hs
  obtain ⟨x, _, rfl⟩ := (isSquare_iff _).mp hs_sq
  have hx_lt : x.length < k := by
    have h1 : ((2 * x.length : ℕ) : ℝ) < 2 * (k : ℝ) := by
      simpa [List.length_append, two_mul] using hlt
    push_cast at h1
    have h2 : (x.length : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast h2
  have hx_le : (x.length : ℝ) ≤ (k : ℝ) - 1 := by
    have : x.length + 1 ≤ k := hx_lt
    have : (x.length : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  rw [List.length_append]
  push_cast
  linarith

private theorem quarter_log_le_div_sqrt_add_one (n : ℕ) :
    (1 / 4 : ℝ) * Real.log n ≤ (n : ℝ) / (Real.sqrt n + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set x := Real.sqrt (n : ℝ)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hn_pos
    have hx_sq : x * x = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
    have hlog : Real.log (n : ℝ) = 2 * Real.log x := by
      rw [← hx_sq, Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hx_pos)]
      ring
    have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have h1 : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (x - 1) / 2 := by
      rw [hlog]; linarith
    have h2 : (x - 1) / 2 ≤ (x * x) / (x + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    rw [hx_sq] at h2
    linarith

/-- Logarithmic consequence of `sqs_short_bound`: if `w` contains no square of length `≥ 2√n`,
then `|SQ_w| ≤ n - (1/4) * log n`. -/
theorem sqs_short_log_bound {α : Type*} [DecidableEq α] (w : List α)
    (hshort : ∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - (1 / 4 : ℝ) * Real.log w.length :=
  le_trans (sqs_short_bound w hshort) (by linarith [quarter_log_le_div_sqrt_add_one w.length])

private theorem log_le_harmonic_from_two (M : ℕ) :
    Real.log (((M : ℝ) + 2) / 2) ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hM2_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
    have hM3_pos : (0 : ℝ) < (M : ℝ) + 3 := by positivity
    have hstep :
        Real.log ((((M + 1 : ℕ) : ℝ) + 2) / 2) - Real.log (((M : ℝ) + 2) / 2) ≤
          (1 : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) := by
      have hdiv :
          ((((M + 1 : ℕ) : ℝ) + 2) / 2) / (((M : ℝ) + 2) / 2) =
            1 + (1 : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        field_simp
        ring
      rw [← Real.log_div (by positivity) (by positivity), hdiv]
      have hpos : (0 : ℝ) < 1 + (1 : ℝ) / (((M + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    linarith

/-- **Harmonic form of Lemma `lemma:sqs_long` (`main.tex:478-501`)**: for any word `w` over any
alphabet `[DecidableEq α]` containing a square of length `2 * M`,
`|SQ_w| ≤ |w| - ∑_{m=1}^M 1 / (m + 1)`. -/
theorem sqs_long_harmonic_bound {α : Type*} [DecidableEq α] {w s : List α} {M : ℕ}
    (hs : s ∈ squares w) (hlen : s.length = 2 * M) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) + 1) := by
  obtain ⟨w', hlen_w, hcard, hfwd, _⟩ := exists_nat_word_equiv_squares w
  obtain ⟨s', hs', hs'_len⟩ := hfwd s hs
  rw [← hcard, ← hlen_w]
  exact sqs_long_harmonic_bound_ordered hs' (hs'_len.trans hlen)

/-- **Explicit logarithmic form of Lemma `lemma:sqs_long` (`main.tex:478-501`)**: if `w` contains
a square of length `≥ 2√n`, then `|SQ_w| ≤ n - (1/4) * log n`. -/
theorem sqs_long_log_bound {α : Type*} [DecidableEq α] (w : List α)
    (hlong : ∃ s ∈ squares w, 2 * Real.sqrt w.length ≤ s.length) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - (1 / 4 : ℝ) * Real.log w.length := by
  obtain ⟨s, hs, hslen⟩ := hlong
  obtain ⟨_, hs_sq⟩ := mem_squares_iff.mp hs
  obtain ⟨x, hx_ne, hs_eq⟩ := (isSquare_iff _).mp hs_sq
  set M := x.length
  have hM : 1 ≤ M := List.length_pos_iff.mpr hx_ne
  have hs_len : s.length = 2 * M := by rw [hs_eq, List.length_append]; omega
  have hharm := sqs_long_harmonic_bound hs hs_len
  have hlog_M := log_le_harmonic_from_two M
  have hquarter : (1 / 4 : ℝ) * Real.log w.length ≤ Real.log (((M : ℝ) + 2) / 2) := by
    by_cases hw0 : w.length = 0
    · rw [hw0, Nat.cast_zero, Real.log_zero, mul_zero]
      have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact Real.log_nonneg (by linarith)
    · have hw_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
      have hsqrt_pos : 0 < Real.sqrt (w.length : ℝ) := Real.sqrt_pos.mpr hw_pos
      have hsqrt_le_M : Real.sqrt (w.length : ℝ) ≤ (M : ℝ) := by
        rw [hs_len] at hslen
        push_cast at hslen
        linarith
      have hM_le_sq : (M : ℝ) ≤ (((M : ℝ) + 2) / 2) ^ 2 := by nlinarith
      have hlog_le := Real.log_le_log hsqrt_pos (le_trans hsqrt_le_M hM_le_sq)
      rw [Real.log_sqrt (le_of_lt hw_pos), Real.log_pow] at hlog_le
      push_cast at hlog_le
      linarith
  linarith

/-- **Asymptotic form of Lemma `lemma:sqs_long` (`main.tex:478-501`)**: there exists a nonnegative
function `g(n) = Θ(log n)` such that every word `w` of length `n` containing a square of length
`≥ 2√n` satisfies `|SQ_w| ≤ n - g(n)`. -/
theorem sqs_long_theta_log :
    ∃ g : ℕ → ℝ,
      (∀ n, 0 ≤ g n) ∧
      g =Θ[Filter.atTop] (fun n : ℕ ↦ Real.log n) ∧
      ∀ {α : Type*} [DecidableEq α] (w : List α),
        (∃ s ∈ squares w, 2 * Real.sqrt w.length ≤ s.length) →
        ((squares w).card : ℝ) ≤ (w.length : ℝ) - g w.length := by
  refine ⟨fun n ↦ (1 / 4 : ℝ) * Real.log n, fun n ↦ ?_, ?_,
    fun w hlong ↦ sqs_long_log_bound w hlong⟩
  · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)
  · exact Asymptotics.IsTheta.const_mul_left (by norm_num : (1 / 4 : ℝ) ≠ 0) Asymptotics.isTheta_rfl

/-- **Theorem `theo:n-thetan` (`main.tex:505-508`, explicit form)**: for any word `w` of length
`n` over any alphabet with `[DecidableEq α]`, `|SQ_w| ≤ n - (1/4) * log n`. -/
theorem distinct_squares_le_sub_log {α : Type*} [DecidableEq α] (w : List α) :
    ((squares w).card : ℝ) ≤ (w.length : ℝ) - (1 / 4 : ℝ) * Real.log w.length := by
  by_cases hlong : ∃ s ∈ squares w, 2 * Real.sqrt w.length ≤ s.length
  · exact sqs_long_log_bound w hlong
  · push Not at hlong
    exact sqs_short_log_bound w hlong

/-- **Theorem `theo:n-thetan` (`main.tex:505-508`, asymptotic form)**: there exists a nonnegative
function `g(n) = Θ(log n)` such that every word `w` of length `n` over any alphabet
`[DecidableEq α]` satisfies `|SQ_w| ≤ n - g(n)`. -/
theorem distinct_squares_le_sub_theta_log :
    ∃ g : ℕ → ℝ,
      (∀ n, 0 ≤ g n) ∧
      g =Θ[Filter.atTop] (fun n : ℕ ↦ Real.log n) ∧
      ∀ {α : Type*} [DecidableEq α] (w : List α),
        ((squares w).card : ℝ) ≤ (w.length : ℝ) - g w.length := by
  refine ⟨fun n ↦ (1 / 4 : ℝ) * Real.log n, fun n ↦ ?_, ?_,
    fun w ↦ distinct_squares_le_sub_log w⟩
  · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)
  · exact Asymptotics.IsTheta.const_mul_left (by norm_num : (1 / 4 : ℝ) ≠ 0) Asymptotics.isTheta_rfl

end MainTheorems

section Witnesses

/-- Non-degenerate intended-domain witness for Lemma `lemma:sqs_long` and Theorem `theo:n-thetan`:
the Figure 1 binary word `w = aabaabaa` of length `8` contains the square `aabaab` of length
`6 ≥ 2√8`, with `1 ≤ |SQ_w|`. -/
theorem witness_aabaabaa :
    let w : List Bool := [false, false, true, false, false, true, false, false]
    let s : List Bool := [false, false, true, false, false, true]
    w.length = 8 ∧ s ∈ squares w ∧ 2 * Real.sqrt w.length ≤ s.length ∧
      1 ≤ (squares w).card := by
  dsimp only
  let w : List Bool := [false, false, true, false, false, true, false, false]
  let s : List Bool := [false, false, true, false, false, true]
  have hs : s ∈ squares w := by
    refine mem_squares_iff.mpr ⟨mem_factors_iff.mpr ?_,
      (isSquare_iff _).mpr ⟨[false, false, true], by decide, rfl⟩⟩
    exact ⟨[], [false, false], rfl⟩
  have hge : 2 * Real.sqrt (8 : ℝ) ≤ (6 : ℝ) := by
    have hsq : (2 * Real.sqrt (8 : ℝ)) ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (8 : ℝ)]
  refine ⟨rfl, hs, ?_, Finset.card_pos.mpr ⟨s, hs⟩⟩
  simpa using hge

/-- Non-degenerate intended-domain witness for both sharp repairs of Lemma `lemma:sqs_short`
(`sqs_short_bound` and `sqs_short_le_sub_sqrt`): the binary word `w = abaab` of length `5` has
a square (`aa`) and every square in `w` has length `≤ 2 ≤ 2(√5 - 1) < 2√5`. -/
theorem witness_sqs_short :
    let w : List Bool := [false, true, false, false, true]
    w.length = 5 ∧ 1 ≤ (squares w).card ∧
    (∀ s ∈ squares w, (s.length : ℝ) ≤ 2 * (Real.sqrt w.length - 1)) ∧
    (∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) := by
  dsimp only
  let w : List Bool := [false, true, false, false, true]
  have hsq_mem : [false, false] ∈ squares w :=
    mem_squares_iff.mpr ⟨mem_factors_iff.mpr ⟨[false, true], [true], rfl⟩,
      (isSquare_iff _).mpr ⟨[false], by decide, rfl⟩⟩
  have hlen_le2 : ∀ s ∈ squares w, s.length ≤ 2 := by
    intro s hs
    obtain ⟨hs_fac, hs_sq⟩ := mem_squares_iff.mp hs
    obtain ⟨x, hx_ne, rfl⟩ := (isSquare_iff _).mp hs_sq
    have hle5 : (x ++ x).length ≤ 5 := length_le_of_mem_factors hs_fac
    rw [List.length_append] at hle5
    by_contra hgt
    have hx_len : x.length = 2 := by rw [List.length_append] at hgt; omega
    obtain ⟨p, q, hpq⟩ := mem_factors_iff.mp hs_fac
    have hpl := congrArg List.length hpq
    have hwlen : w.length = 5 := rfl
    rw [List.length_append, List.length_append, List.length_append, hx_len, hwlen] at hpl
    have hp_le : p.length ≤ 1 := by omega
    have hx_eq : x ++ x = (w.drop p.length).take 4 := by
      rw [← hpq, List.append_assoc, List.drop_left]
      have : (x ++ x).length = 4 := by rw [List.length_append]; omega
      rw [← this, List.take_left]
    have hcases : p.length = 0 ∨ p.length = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0] at hx_eq
      have htake : x = [false, true] := by
        have := congrArg (List.take 2) hx_eq
        rw [List.take_left' hx_len] at this
        simpa [w] using this
      rw [htake] at hx_eq
      exact absurd hx_eq (by decide)
    · rw [h1] at hx_eq
      have htake : x = [true, false] := by
        have := congrArg (List.take 2) hx_eq
        rw [List.take_left' hx_len] at this
        simpa [w] using this
      rw [htake] at hx_eq
      exact absurd hx_eq (by decide)
  have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  refine ⟨rfl, Finset.card_pos.mpr ⟨_, hsq_mem⟩, ?_, ?_⟩
  · intro s hs
    have h2 : (s.length : ℝ) ≤ 2 := by exact_mod_cast hlen_le2 s hs
    change (s.length : ℝ) ≤ 2 * (Real.sqrt ((5 : ℕ) : ℝ) - 1)
    push_cast
    linarith
  · intro s hs
    have h2 : (s.length : ℝ) ≤ 2 := by exact_mod_cast hlen_le2 s hs
    change (s.length : ℝ) < 2 * Real.sqrt ((5 : ℕ) : ℝ)
    push_cast
    linarith

/-- Non-degenerate witness for the perfect-square case `sqs_short_le_sub_sqrt_of_sq`: the binary
word `w = abaa` of length `4 = 2²` has a square (`aa`) and no square of length `≥ 2√4 = 4`. -/
theorem witness_sqs_short_perfect_square :
    let w : List Bool := [false, true, false, false]
    w.length = 2 * 2 ∧ 1 ≤ (squares w).card ∧
    (∀ s ∈ squares w, (s.length : ℝ) < 2 * Real.sqrt w.length) := by
  dsimp only
  let w : List Bool := [false, true, false, false]
  have hsq_mem : [false, false] ∈ squares w :=
    mem_squares_iff.mpr ⟨mem_factors_iff.mpr ⟨[false, true], [], rfl⟩,
      (isSquare_iff _).mpr ⟨[false], by decide, rfl⟩⟩
  have hlen_lt4 : ∀ s ∈ squares w, s.length < 4 := by
    intro s hs
    obtain ⟨hs_fac, hs_sq⟩ := mem_squares_iff.mp hs
    obtain ⟨x, hx_ne, rfl⟩ := (isSquare_iff _).mp hs_sq
    have hle4 : (x ++ x).length ≤ 4 := length_le_of_mem_factors hs_fac
    by_contra hge
    have heq4 : (x ++ x).length = 4 := by omega
    obtain ⟨p, q, hpq⟩ := mem_factors_iff.mp hs_fac
    have hpl := congrArg List.length hpq
    have hwlen : w.length = 4 := rfl
    rw [List.length_append, List.length_append, heq4, hwlen] at hpl
    have hp0 : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hq0 : q = [] := List.length_eq_zero_iff.mp (by omega)
    have hxx : x ++ x = w := by simpa [hp0, hq0] using hpq
    have hx_len : x.length = 2 := by rw [List.length_append] at heq4; omega
    have hx_eq : x = [false, true] := by
      have := congrArg (List.take 2) hxx
      rw [List.take_left' hx_len] at this
      simpa [w] using this
    rw [hx_eq] at hxx
    exact absurd hxx (by decide)
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  refine ⟨rfl, Finset.card_pos.mpr ⟨_, hsq_mem⟩, ?_⟩
  intro s hs
  have hlt : (s.length : ℝ) < 4 := by exact_mod_cast hlen_lt4 s hs
  change (s.length : ℝ) < 2 * Real.sqrt ((4 : ℕ) : ℝ)
  push_cast
  rw [hsqrt4]
  linarith

end Witnesses

end Papers.arxiv_2602_12711
