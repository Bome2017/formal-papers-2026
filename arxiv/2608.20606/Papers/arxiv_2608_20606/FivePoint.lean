module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.TwoAnchor
public import PaperLib.Combinatorics.MatroidHodge.TriangularThreshold

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-Point Ptolemaic Negative Type and the Value `q(6)`

Formalization of Section 6 (`thm:five-point`, `thm:five-point-stability`,
`\eqref{eq:equality-system}`, and `cor:q6`) from Eren Ercan, "Ptolemaic negative type and the
values q(6) and q(7)" (`arXiv:2608.20606`), under standard Lean axioms.

## Main declarations
- `fivePoint_hasNegType`, `completeSplit_two_three_weights_eq`, `completeSplit_two_three_ineq_iff`,
  `fivePoint_completeSplit_sharp`, `universalPtolemaicNegTypeExp_five`: five-point `q_*`-negative
  type, sharpness on `Metric.CompleteSplit 2 3`, and `P(5) = log_2(9 / 4)` (`thm:five-point`).
- `fivePoint_strictNegType_of_lt_qstar`, `fivePoint_qstar_null_signPattern`,
  `fivePoint_qstar_equality_system_iff`, `completeSplit_two_three_equality_system`: strictness on
  `[1, q_*)`, `2 + 3` null-vector sign pattern at `q_*`, equality system characterization
  `\eqref{eq:equality-system}`, and realization by `Metric.CompleteSplit 2 3`
  (`thm:five-point-stability`).
- `unifTwoThreshold_six`: `q(6) = log_2(9 / 4)` (`cor:q6`).

## Source correspondence
- `thm:five-point`: `fivePoint_hasNegType`, `fivePoint_completeSplit_sharp`,
  `universalPtolemaicNegTypeExp_five`.
- `thm:five-point-stability`, `\eqref{eq:equality-system}`: `fivePoint_strictNegType_of_lt_qstar`,
  `fivePoint_qstar_null_signPattern`, `fivePoint_qstar_equality_system_iff`,
  `completeSplit_two_three_equality_system`.
- `cor:q6`: `unifTwoThreshold_six`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Support-decomposition and strict-negativity helpers -/

private lemma posCount_add_negCount_le {X : Type*} [Fintype X] (c : X → ℝ) :
    posCount c + negCount c ≤ Fintype.card X := by
  classical
  let P : Finset X := Finset.univ.filter fun x ↦ 0 < c x
  let N : Finset X := Finset.univ.filter fun x ↦ c x < 0
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun x hxP hxN ↦ by
    linarith [(Finset.mem_filter.mp hxP).2, (Finset.mem_filter.mp hxN).2]
  rw [posCount_def, negCount_def, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ (P ∪ N)

private lemma negTypeFormSelf_pos_neg_eq {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    {c : X → ℝ} (hc_sum : ∑ x, c x = 0) (hc_ne : c ≠ 0) :
    ∃ (xPos : Fin (posCount c) → X) (y : Fin (negCount c) → X)
      (M : ℝ) (a : Fin (posCount c) → ℝ) (c' : Fin (negCount c) → ℝ),
      1 ≤ negCount c ∧ Function.Injective (Sum.elim xPos y) ∧ 0 < M ∧
        (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ (∀ j, 0 < c' j) ∧ ∑ j, c' j = 1 ∧
        Metric.negTypeForm d q id c =
          M ^ 2 * Metric.negTypeForm d q (Sum.elim xPos y) (Sum.elim a (-c')) := by
  classical
  let P : Finset X := Finset.univ.filter fun x ↦ 0 < c x
  let N : Finset X := Finset.univ.filter fun x ↦ c x < 0
  have hP_pos : 0 < P.card := by
    rw [← posCount_def]
    exact Nat.pos_of_ne_zero fun h0 ↦ hc_ne (eq_zero_of_posCount_eq_zero hc_sum h0)
  have hN_pos : 1 ≤ negCount c :=
    Nat.pos_of_ne_zero fun h0 ↦ hc_ne (eq_zero_of_negCount_eq_zero hc_sum h0)
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun x hxP hxN ↦ by
    linarith [(Finset.mem_filter.mp hxP).2, (Finset.mem_filter.mp hxN).2]
  have hzero_out : ∀ x ∉ P ∪ N, c x = 0 := fun x hx ↦ by
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hx
    linarith
  let eP : Fin (posCount c) ≃ {x : X // x ∈ P} :=
    ((Fintype.equivFin {x : X // x ∈ P}).trans
      (finCongr (by rw [posCount_def, Fintype.card_coe]))).symm
  let eN : Fin (negCount c) ≃ {x : X // x ∈ N} :=
    ((Fintype.equivFin {x : X // x ∈ N}).trans
      (finCongr (by rw [negCount_def, Fintype.card_coe]))).symm
  let xPos : Fin (posCount c) → X := fun i ↦ (eP i).1
  let y : Fin (negCount c) → X := fun j ↦ (eN j).1
  let M : ℝ := ∑ i : Fin (posCount c), c (xPos i)
  have hxPos_pos (i : Fin (posCount c)) : 0 < c (xPos i) := (Finset.mem_filter.mp (eP i).2).2
  have hy_neg (j : Fin (negCount c)) : c (y j) < 0 := (Finset.mem_filter.mp (eN j).2).2
  have hM_pos : 0 < M := by
    let i₀ : Fin (posCount c) := ⟨0, by rw [posCount_def]; exact hP_pos⟩
    exact lt_of_lt_of_le (hxPos_pos i₀)
      (Finset.single_le_sum (fun i _ ↦ (hxPos_pos i).le) (Finset.mem_univ i₀))
  let a : Fin (posCount c) → ℝ := fun i ↦ c (xPos i) / M
  let c' : Fin (negCount c) → ℝ := fun j ↦ -(c (y j)) / M
  have ha_sum : ∑ i, a i = 1 := by
    simp only [a, ← Finset.sum_div]; exact div_self hM_pos.ne'
  have hinj : Function.Injective (Sum.elim xPos y) := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (eP.injective (Subtype.ext h))
    · exfalso; simp only [Sum.elim_inl, Sum.elim_inr] at h
      linarith [h ▸ hxPos_pos i₁, hy_neg j₂]
    · exfalso; simp only [Sum.elim_inl, Sum.elim_inr] at h
      linarith [h ▸ hy_neg j₁, hxPos_pos i₂]
    · exact congrArg Sum.inr (eN.injective (Subtype.ext h))
  have hsum_c (g : X → ℝ) :
      ∑ x : X, c x * g x = M * ∑ u, Sum.elim a (-c') u * g (Sum.elim xPos y u) := by
    have hsub : ∑ x : X, c x * g x = ∑ x ∈ P ∪ N, c x * g x :=
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
        rw [hzero_out x hx, zero_mul]).symm
    have hPsum : ∑ x ∈ P, c x * g x = ∑ i, M * (a i * g (xPos i)) := by
      rw [← Finset.sum_coe_sort P (fun x ↦ c x * g x), ← Fintype.sum_equiv eP
        (fun i ↦ c (xPos i) * g (xPos i)) (fun x ↦ c x.1 * g x.1) fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; field_simp [hM_pos.ne']
    have hNsum : ∑ x ∈ N, c x * g x = ∑ j, M * (-c' j * g (y j)) := by
      rw [← Finset.sum_coe_sort N (fun x ↦ c x * g x), ← Fintype.sum_equiv eN
        (fun j ↦ c (y j) * g (y j)) (fun x ↦ c x.1 * g x.1) fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [c']; field_simp [hM_pos.ne']
    rw [hsub, Finset.sum_union hdisj, hPsum, hNsum, Fintype.sum_sum_type, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  have hc'_sum : ∑ j, c' j = 1 := by
    have h1 := hsum_c (fun _ ↦ (1 : ℝ))
    simp only [mul_one, hc_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Finset.sum_neg_distrib, ha_sum] at h1
    linarith [(mul_eq_zero.mp h1.symm).resolve_left hM_pos.ne']
  have hform : Metric.negTypeForm d q id c =
      M ^ 2 * Metric.negTypeForm d q (Sum.elim xPos y) (Sum.elim a (-c')) := by
    simp only [Metric.negTypeForm_def, id_eq]
    simp_rw [show ∀ x z, c x * c z * d x z ^ q = c x * (c z * d x z ^ q)
      from fun _ _ ↦ by ring, ← Finset.mul_sum, hsum_c (fun z ↦ d _ z ^ q)]
    simp_rw [show ∀ x, c x * (M * ∑ v, Sum.elim a (-c') v * d x (Sum.elim xPos y v) ^ q) =
      M * (c x * ∑ v, Sum.elim a (-c') v * d x (Sum.elim xPos y v) ^ q) from fun _ ↦ by ring,
      ← Finset.mul_sum, hsum_c (fun x ↦ ∑ v, Sum.elim a (-c') v * d x (Sum.elim xPos y v) ^ q),
      ← mul_assoc, ← sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨xPos, y, M, a, c', hN_pos, hinj, hM_pos, fun i ↦ div_pos (hxPos_pos i) hM_pos,
    ha_sum, fun j ↦ div_pos (neg_pos.mpr (hy_neg j)) hM_pos, hc'_sum, hform⟩

private lemma hq_le_quarter_of_le_qstar {q : ℝ} (hle : q ≤ qstar) : hq q ≤ 1 / 4 := by
  have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ qstar :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  rw [qstar_def, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)] at hpow
  rw [hq_def]; linarith

private lemma kappaQ_lt_half_of_lt_qstar {q : ℝ} (hlt : q < qstar) : kappaQ q < 1 / 2 := by
  have hpow : (2 : ℝ) ^ (q + 1) < (2 : ℝ) ^ (qstar + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one, qstar_def,
    Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)] at hpow
  rw [kappaQ_def, Real.rpow_add zero_lt_two, Real.rpow_one]; linarith

private lemma oneAnchor_strict_of_le_qstar {X : Type*} [MetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq_le : q ≤ qstar) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (o : X)
    {y : Fin r → X} (hy : ∀ j, o ≠ y j) {c : Fin r → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hc_sum : ∑ j, c j = 1) :
    Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c)) < 0 := by
  have hq2 : q ≤ 2 := hq_le.trans (qstar_lt_log2_three.trans log2_three_lt_two).le
  have hstab := oneAnchor_gap_stability hq1 hq2 o y (fun j ↦ (hc_pos j).le) hc_sum
  have hhq_nn : 0 ≤ hq q := hq_nonneg hq1
  have hhq_le : hq q ≤ 1 / 4 := hq_le_quarter_of_le_qstar hq_le
  have hr1' : (0 : ℝ) ≤ (r : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hr1)
  have hr4' : (r : ℝ) - 1 ≤ 3 := by linarith [show (r : ℝ) ≤ 4 by exact_mod_cast hr4]
  have hcoeff : 5 / 8 ≤ 1 - ((r : ℝ) - 1) * hq q / 2 := by nlinarith
  let j₀ : Fin r := ⟨0, hr1⟩
  have hterm_pos : 0 < (c j₀ * dist o (y j₀) ^ (q / 2)) ^ 2 :=
    sq_pos_of_pos (mul_pos (hc_pos j₀) (Real.rpow_pos_of_pos (dist_pos.mpr (hy j₀)) _))
  have hsum1_pos : 0 < ∑ j : Fin r, (c j * dist o (y j) ^ (q / 2)) ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun j ↦
      (c j * dist o (y j) ^ (q / 2)) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  have hprod_pos : 0 < (1 - ((r : ℝ) - 1) * hq q / 2) *
      ∑ j : Fin r, (c j * dist o (y j) ^ (q / 2)) ^ 2 :=
    mul_pos (lt_of_lt_of_le (by norm_num) hcoeff) hsum1_pos
  have hsum2_nn : 0 ≤ (hq q / 4) * ∑ i, ∑ j,
      (c i * dist o (y i) ^ (q / 2) - c j * dist o (y j) ^ (q / 2)) ^ 2 :=
    mul_nonneg (div_nonneg hhq_nn (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma twoAnchor_strict_of_mul_lt_one {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) {r : ℕ} (hr1 : 1 ≤ r)
    (hmul : ((r : ℝ) - 1) * kappaQ q < 1) {A B : X} {y : Fin r → X}
    (hinj : Function.Injective (Sum.elim ![A, B] y)) (b : ℝ) {c : Fin r → ℝ}
    (hc_pos : ∀ j, 0 < c j) (hc_sum : ∑ j, c j = 1) :
    Metric.negTypeForm dist q (Sum.elim ![A, B] y) (Sum.elim ![1 - b, b] (-c)) < 0 := by
  have hAB : A ≠ B := by simpa using hinj.ne (mt Sum.inl.inj (by decide : (0 : Fin 2) ≠ 1))
  obtain ⟨heq, _, heps⟩ :=
    twoAnchor_gap_stability hq1 hq3 hAB y b (fun j ↦ (hc_pos j).le) hc_sum
  have hD_nn : 0 ≤ (b * dist A B ^ q - ∑ j, schoenbergEntry dist q A B (y j) * c j) ^ 2 /
      dist A B ^ q := div_nonneg (sq_nonneg _) (Real.rpow_nonneg dist_nonneg q)
  have h2_nn : 0 ≤ kappaQ q * ∑ j, ∑ k ∈ Finset.Ioi j,
      (c j * Real.sqrt (schurEntry dist q A B (y j) (y j)) -
        c k * Real.sqrt (schurEntry dist q A B (y k) (y k))) ^ 2 :=
    mul_nonneg (kappaQ_nonneg hq1)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let j₀ : Fin r := ⟨0, hr1⟩
  have hAy : A ≠ y j₀ := by simpa using hinj.ne (Sum.inl_ne_inr (a := (0 : Fin 2)) (b := j₀))
  have hyB : y j₀ ≠ B := by
    simpa using hinj.ne (Sum.inl_ne_inr (a := (1 : Fin 2)) (b := j₀)).symm
  have hSpos : 0 < schurEntry dist q A B (y j₀) (y j₀) := schurEntry_pos_of_lt_two hAy hAB hyB
    (lt_of_lt_of_le zero_lt_one hq1) (lt_of_le_of_lt hq3 log2_three_lt_two)
  have hterm_pos : 0 < (c j₀ * Real.sqrt (schurEntry dist q A B (y j₀) (y j₀))) ^ 2 :=
    sq_pos_of_pos (mul_pos (hc_pos j₀) (Real.sqrt_pos.mpr hSpos))
  have hsum_pos : 0 < ∑ j : Fin r, (c j * Real.sqrt (schurEntry dist q A B (y j) (y j))) ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun j ↦
      (c j * Real.sqrt (schurEntry dist q A B (y j) (y j))) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  have h1_pos : 0 < (1 - ((r : ℝ) - 1) * kappaQ q) *
      ∑ j : Fin r, (c j * Real.sqrt (schurEntry dist q A B (y j) (y j))) ^ 2 :=
    mul_pos (sub_pos.mpr hmul) hsum_pos
  linarith

private lemma fivePoint_strict_of_signPattern {X : Type*} [Fintype X] [MetricSpace X]
    [Metric.IsPtolemaic X] (hcard : Fintype.card X ≤ 5) {q : ℝ} (hq1 : 1 ≤ q)
    (hq_le : q ≤ qstar) {c : X → ℝ} (hc_sum : ∑ x, c x = 0) (hc_ne : c ≠ 0)
    (hopt : q < qstar ∨ ¬ ((posCount c = 2 ∧ negCount c = 3) ∨
      (posCount c = 3 ∧ negCount c = 2))) :
    Metric.negTypeFormSelf X q c < 0 := by
  suffices h : ∀ z : X → ℝ, ∑ x, z x = 0 → z ≠ 0 → posCount z ≤ negCount z →
      (q < qstar ∨ ¬ ((posCount z = 2 ∧ negCount z = 3) ∨
        (posCount z = 3 ∧ negCount z = 2))) →
      Metric.negTypeFormSelf X q z < 0 by
    by_cases hle : posCount c ≤ negCount c
    · exact h c hc_sum hc_ne hle hopt
    · rw [← Metric.negTypeFormSelf_neg]
      refine h (-c) (by simp [hc_sum]) (by simpa using hc_ne)
        (by simpa using (Nat.not_le.mp hle).le) ?_
      rcases hopt with hlt | hpat
      · exact Or.inl hlt
      · exact Or.inr fun h' ↦ hpat (by simpa [or_comm, and_comm] using h')
  intro z hz_sum hz_ne hle hz_opt
  have hpos_ne0 : posCount z ≠ 0 := fun h0 ↦ hz_ne (eq_zero_of_posCount_eq_zero hz_sum h0)
  have hsum_le := posCount_add_negCount_le z
  obtain ⟨xPos, y, M, a, c', hr', hinj, hM, _, ha_sum, hc'_pos, hc'_sum, hform⟩ :=
    negTypeFormSelf_pos_neg_eq dist q hz_sum hz_ne
  rw [Metric.negTypeFormSelf_eq_negTypeForm, hform]
  have hpos_cases : posCount z = 1 ∨ posCount z = 2 := by omega
  rcases hpos_cases with h1 | h2
  · let eP : Unit ≃ Fin (posCount z) := (Equiv.ofUnique Unit (Fin 1)).trans (finCongr h1.symm)
    let e : Unit ⊕ Fin (negCount z) ≃ Fin (posCount z) ⊕ Fin (negCount z) :=
      Equiv.sumCongr eP (Equiv.refl _)
    have ha0 : a (eP ()) = 1 := by
      simpa [ha_sum] using Fintype.sum_equiv eP (fun u ↦ a (eP u)) a fun _ ↦ rfl
    have hpts : Sum.elim xPos y ∘ e = Sum.elim (fun _ : Unit ↦ xPos (eP ())) y := by
      ext u; cases u <;> simp [e]
    have hwts : Sum.elim a (-c') ∘ e = Sum.elim (fun _ ↦ (1 : ℝ)) (-c') := by
      ext u; cases u with | inl _ => simp [e, ha0] | inr _ => simp [e]
    have hoy (j : Fin (negCount z)) : xPos (eP ()) ≠ y j :=
      hinj.ne (by simp : Sum.inl (eP ()) ≠ Sum.inr j)
    rw [← Metric.negTypeForm_equiv dist q (Sum.elim xPos y) (Sum.elim a (-c')) e, hpts, hwts]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hM)
      (oneAnchor_strict_of_le_qstar hq1 hq_le hr' (by omega) _ hoy hc'_pos hc'_sum)
  · let eP : Fin 2 ≃ Fin (posCount z) := finCongr h2.symm
    let e : Fin 2 ⊕ Fin (negCount z) ≃ Fin (posCount z) ⊕ Fin (negCount z) :=
      Equiv.sumCongr eP (Equiv.refl _)
    have hab : a (eP 0) + a (eP 1) = 1 := by
      have h := Fintype.sum_equiv eP (fun u ↦ a (eP u)) a fun _ ↦ rfl
      rw [Fin.sum_univ_two, ha_sum] at h; exact h
    have hpts : Sum.elim xPos y ∘ e = Sum.elim ![xPos (eP 0), xPos (eP 1)] y := by
      ext u; cases u with | inl i => fin_cases i <;> rfl | inr _ => simp [e]
    have hwts : Sum.elim a (-c') ∘ e = Sum.elim ![1 - a (eP 1), a (eP 1)] (-c') := by
      have ha0 : a (eP 0) = 1 - a (eP 1) := by linarith
      ext u; cases u with | inl i => fin_cases i <;> simp [e, ha0] | inr _ => simp [e]
    have hinj' : Function.Injective (Sum.elim ![xPos (eP 0), xPos (eP 1)] y) := by
      rw [← hpts]; exact hinj.comp e.injective
    have hmul : ((negCount z : ℝ) - 1) * kappaQ q < 1 := by
      rcases eq_or_lt_of_le hq_le with rfl | hlt
      · have hpat := hz_opt.resolve_left (lt_irrefl _)
        have hn2 : negCount z = 2 := by omega
        rw [hn2, kappaQ_qstar]; norm_num
      · have hk_lt : kappaQ q < 1 / 2 := kappaQ_lt_half_of_lt_qstar hlt
        have hk_nn : 0 ≤ kappaQ q := kappaQ_nonneg hq1
        have hn3 : (negCount z : ℝ) - 1 ≤ 2 := by
          linarith [show (negCount z : ℝ) ≤ 3 by exact_mod_cast (by omega : negCount z ≤ 3)]
        nlinarith
    rw [← Metric.negTypeForm_equiv dist q (Sum.elim xPos y) (Sum.elim a (-c')) e, hpts, hwts]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hM)
      (twoAnchor_strict_of_mul_lt_one hq1 (hq_le.trans qstar_lt_log2_three.le) hr' hmul hinj'
        (a (eP 1)) hc'_pos hc'_sum)

/-! ### Five-point Ptolemaic negative type (`thm:five-point`) -/

/-- Every Ptolemaic metric space on at most `5` points has `q_*`-negative type
(`thm:five-point`). -/
theorem fivePoint_hasNegType {X : Type*} [Fintype X] [MetricSpace X] [Metric.IsPtolemaic X]
    (hcard : Fintype.card X ≤ 5) : Metric.HasNegType X qstar := by
  classical
  rw [Metric.hasNegType_iff_forall_fintype]
  suffices h : ∀ c : X → ℝ, ∑ x, c x = 0 → posCount c ≤ negCount c →
      Metric.negTypeFormSelf X qstar c ≤ 0 by
    intro c hc
    by_cases hle : posCount c ≤ negCount c
    · exact h c hc hle
    · rw [← Metric.negTypeFormSelf_neg]
      exact h (-c) (by simp [hc]) (by simpa using (Nat.not_le.mp hle).le)
  intro c hc hle
  by_cases hpos0 : posCount c = 0
  · rw [eq_zero_of_posCount_eq_zero hc hpos0, Metric.negTypeFormSelf_zero]
  have hsum_le := posCount_add_negCount_le c
  have hpos_cases : posCount c = 1 ∨ posCount c = 2 := by omega
  rw [Metric.negTypeFormSelf_eq_negTypeForm]
  rcases hpos_cases with h1 | h2
  · exact oneAnchor_ineq one_lt_qstar.le (qstar_lt_log2_three.trans log2_three_lt_two).le
      (r := 4) (by omega) (by rw [hq_qstar]; norm_num) id hc (by simpa [posCount_def] using h1)
      (by simpa [negCount_def] using (by omega : negCount c ≤ 4))
  · exact twoAnchor_ineq one_lt_qstar.le qstar_lt_log2_three.le (r := 3) (by omega)
      (by rw [kappaQ_qstar]; norm_num) id hc h2 (by omega)

/-- Explicit negative-type quadratic form on `Metric.CompleteSplit 2 3` for balanced weights
`1/2, 1/2` and `-1/3, -1/3, -1/3` (`q ≠ 0`). -/
theorem completeSplit_two_three_weights_eq {q : ℝ} (hq0 : q ≠ 0) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 2 3) q (Metric.completeSplitWeights 2 3) =
      (2 / 3 : ℝ) * (2 : ℝ) ^ q - 3 / 2 := by
  rw [twoAnchor_split_weights_eq (r := 3) (by omega) hq0]
  norm_num; ring

/-- Equivalence `(1 / 4) + (1 / 3) * 2 ^ q ≤ 1 ↔ q ≤ q_*` from the proof of `thm:five-point`. -/
theorem completeSplit_two_three_ineq_iff (q : ℝ) :
    (1 / 4 : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ q ≤ 1 ↔ q ≤ qstar := by
  have h := twoAnchor_split_weights_ineq_iff (r := 3) (by omega) q
  rw [twoAnchor_split_exp_three.1] at h
  convert h using 2
  norm_num

/-- Sharpness of `thm:five-point` on the complete split metric `Metric.CompleteSplit 2 3`:
it is a `5`-point Ptolemaic metric space whose balanced weights yield `(2 / 3) * 2 ^ q - 3 / 2`
(nonpositive iff `q ≤ q_*`), and `Metric.CompleteSplit 2 3` fails to have `q`-negative type for
every `q > q_*`. -/
theorem fivePoint_completeSplit_sharp :
    Fintype.card (Metric.CompleteSplit 2 3) = 5 ∧
      Metric.IsPtolemaic (Metric.CompleteSplit 2 3) ∧
      (∀ {q : ℝ}, q ≠ 0 →
        Metric.negTypeFormSelf (Metric.CompleteSplit 2 3) q (Metric.completeSplitWeights 2 3) =
          (2 / 3 : ℝ) * (2 : ℝ) ^ q - 3 / 2) ∧
      (∀ q : ℝ, (1 / 4 : ℝ) + (1 / 3 : ℝ) * (2 : ℝ) ^ q ≤ 1 ↔ q ≤ qstar) ∧
      (∀ q : ℝ, qstar < q → ¬ Metric.HasNegType (Metric.CompleteSplit 2 3) q) := by
  refine ⟨by simp, inferInstance, fun hq0 ↦ completeSplit_two_three_weights_eq hq0,
    completeSplit_two_three_ineq_iff, fun q hq ↦ ?_⟩
  rw [← twoAnchor_split_exp_three.1] at hq
  exact twoAnchor_split_sharp (r := 3) (by omega) hq

/-- Universal Ptolemaic negative-type exponent at cardinality `5`: `P(5) = log_2(9 / 4)`
(`thm:five-point`). -/
theorem universalPtolemaicNegTypeExp_five : Metric.universalPtolemaicNegTypeExp 5 = qstar := by
  have hle : Metric.universalPtolemaicNegTypeExp 5 ≤ qstar := by
    have h := Metric.universalPtolemaicNegTypeExp_le_logb_completeSplit (p := 2) (r := 3)
      (by omega) (by omega)
    norm_num at h
    rwa [← qstar_def] at h
  have hmem : qstar ∈ Metric.ptolemaicNegTypeExpSet 5 :=
    Metric.mem_ptolemaicNegTypeExpSet_iff.mpr
      ⟨lt_trans zero_lt_one one_lt_qstar, fun _ _ _ _ hcard ↦ fivePoint_hasNegType hcard.le⟩
  rw [Metric.universalPtolemaicNegTypeExp_def] at hle ⊢
  exact le_antisymm hle (le_csSup (Metric.ptolemaicNegTypeExpSet_bddAbove (by omega)) hmem)

/-! ### Strictness below `q_*` and equality system at `q_*` (`thm:five-point-stability`) -/

/-- Every Ptolemaic metric space on at most `5` points has strict `q`-negative type for every
`1 ≤ q < q_*` (`thm:five-point-stability`). -/
theorem fivePoint_strictNegType_of_lt_qstar {X : Type*} [Fintype X] [MetricSpace X]
    [Metric.IsPtolemaic X] (hcard : Fintype.card X ≤ 5) {q : ℝ} (hq1 : 1 ≤ q) (hq : q < qstar) :
    Metric.HasStrictNegType X q := by
  rw [Metric.hasStrictNegType_iff_forall_fintype]
  intro c hc_sum hc_ne
  exact fivePoint_strict_of_signPattern hcard hq1 hq.le hc_sum hc_ne (Or.inl hq)

/-- At `q = q_*`, any nonzero zero-sum null vector on a `5`-point Ptolemaic metric space has sign
pattern `2 + 3` or `3 + 2` (`thm:five-point-stability`). -/
theorem fivePoint_qstar_null_signPattern {X : Type*} [Fintype X] [MetricSpace X]
    [Metric.IsPtolemaic X] (hcard : Fintype.card X = 5) {c : X → ℝ}
    (hc_sum : ∑ x, c x = 0) (hc_ne : c ≠ 0) (hzero : Metric.negTypeFormSelf X qstar c = 0) :
    (posCount c = 2 ∧ negCount c = 3) ∨ (posCount c = 3 ∧ negCount c = 2) := by
  by_contra hnot
  have hneg := fivePoint_strict_of_signPattern hcard.le one_lt_qstar.le le_rfl hc_sum hc_ne
    (Or.inr hnot)
  linarith

/-- Characterization of equality at `q = q_*` for a `2 + 3` configuration of `5` distinct points
(`thm:five-point-stability`, `\eqref{eq:equality-system}`). -/
theorem fivePoint_qstar_equality_system_iff {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B : X} {y : Fin 3 → X} (hinj : Function.Injective (Sum.elim ![A, B] y))
    {a b : ℝ} (hab : a + b = 1) {c : Fin 3 → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hc_sum : ∑ j, c j = 1) :
    Metric.negTypeForm dist qstar (Sum.elim ![A, B] y) (Sum.elim ![a, b] (-c)) = 0 ↔
      b * dist A B ^ qstar = ∑ j : Fin 3, schoenbergEntry dist qstar A B (y j) * c j ∧
      (c 0 * Real.sqrt (schurEntry dist qstar A B (y 0) (y 0)) =
          c 1 * Real.sqrt (schurEntry dist qstar A B (y 1) (y 1)) ∧
        c 1 * Real.sqrt (schurEntry dist qstar A B (y 1) (y 1)) =
          c 2 * Real.sqrt (schurEntry dist qstar A B (y 2) (y 2))) ∧
      ∀ j k : Fin 3, j < k →
        schurEntry dist qstar A B (y j) (y k) =
          -(1 / 2 : ℝ) * Real.sqrt (schurEntry dist qstar A B (y j) (y j) *
            schurEntry dist qstar A B (y k) (y k)) := by
  have hAB : A ≠ B := hinj.ne (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1)
  have hD_pos : 0 < dist A B ^ qstar := Real.rpow_pos_of_pos (dist_pos.mpr hAB) _
  obtain ⟨hgap, heps_nn, heps_sum_nn⟩ := twoAnchor_gap_stability one_lt_qstar.le
    qstar_lt_log2_three.le hAB y b (fun j ↦ (hc_pos j).le) hc_sum
  rw [kappaQ_qstar] at hgap heps_nn heps_sum_nn
  rw [show a = 1 - b by linarith, show (Metric.negTypeForm dist qstar (Sum.elim ![A, B] y)
      (Sum.elim ![1 - b, b] (-c)) = 0) ↔ -(1 / 2 : ℝ) * Metric.negTypeForm dist qstar
      (Sum.elim ![A, B] y) (Sum.elim ![1 - b, b] (-c)) = 0 from ⟨fun h ↦ by linarith,
      fun h ↦ by linarith⟩, hgap, show (1 - (((3 : ℕ) : ℝ) - 1) * (1 / 2 : ℝ)) = 0 by norm_num,
    zero_mul, add_zero]
  let x : Fin 3 → ℝ := fun j ↦ c j * Real.sqrt (schurEntry dist qstar A B (y j) (y j))
  let ε : Fin 3 → Fin 3 → ℝ := fun j k ↦ schurEntry dist qstar A B (y j) (y k) +
    (1 / 2 : ℝ) * Real.sqrt (schurEntry dist qstar A B (y j) (y j) *
      schurEntry dist qstar A B (y k) (y k))
  have hT1_nn : 0 ≤ (b * dist A B ^ qstar - ∑ j, schoenbergEntry dist qstar A B (y j) * c j) ^ 2 /
      dist A B ^ qstar := div_nonneg (sq_nonneg _) hD_pos.le
  have hT2_nn : 0 ≤ (1 / 2 : ℝ) * ∑ j, ∑ k ∈ Finset.Ioi j, (x j - x k) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_zero :
      ((b * dist A B ^ qstar - ∑ j, schoenbergEntry dist qstar A B (y j) * c j) ^ 2 /
            dist A B ^ qstar + (1 / 2 : ℝ) * ∑ j, ∑ k ∈ Finset.Ioi j, (x j - x k) ^ 2 +
          2 * ∑ j, ∑ k ∈ Finset.Ioi j, c j * c k * ε j k = 0) ↔
        ((b * dist A B ^ qstar - ∑ j, schoenbergEntry dist qstar A B (y j) * c j) ^ 2 /
            dist A B ^ qstar = 0 ∧ (1 / 2 : ℝ) * ∑ j, ∑ k ∈ Finset.Ioi j, (x j - x k) ^ 2 = 0 ∧
          2 * ∑ j, ∑ k ∈ Finset.Ioi j, c j * c k * ε j k = 0) :=
    ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ by linarith⟩
  have hT1_iff : ((b * dist A B ^ qstar - ∑ j, schoenbergEntry dist qstar A B (y j) * c j) ^ 2 /
      dist A B ^ qstar = 0) ↔
      b * dist A B ^ qstar = ∑ j, schoenbergEntry dist qstar A B (y j) * c j := by
    rw [div_eq_zero_iff, or_iff_left hD_pos.ne', sq_eq_zero_iff, sub_eq_zero]
  have hT2_eq : (∑ j : Fin 3, ∑ k ∈ Finset.Ioi j, (x j - x k) ^ 2) =
      (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
    rw [Fin.sum_univ_three, show (Finset.Ioi (0 : Fin 3)) = {1, 2} from by decide,
      show (Finset.Ioi (1 : Fin 3)) = {2} from by decide,
      show (Finset.Ioi (2 : Fin 3)) = ∅ from by decide]
    simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), add_assoc]
  have hT2_iff : ((1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k ∈ Finset.Ioi j, (x j - x k) ^ 2 = 0) ↔
      (x 0 = x 1 ∧ x 1 = x 2) := by
    rw [hT2_eq]
    refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ ↦ by rw [h01, h12]; ring⟩
    have h01 : (x 0 - x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
    have h12 : (x 1 - x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h01), sub_eq_zero.mp (sq_eq_zero_iff.mp h12)⟩
  have hT3_iff : (2 * ∑ j : Fin 3, ∑ k ∈ Finset.Ioi j, c j * c k * ε j k = 0) ↔
      ∀ j k : Fin 3, j < k → schurEntry dist qstar A B (y j) (y k) =
        -(1 / 2 : ℝ) * Real.sqrt (schurEntry dist qstar A B (y j) (y j) *
          schurEntry dist qstar A B (y k) (y k)) := by
    have hsum_iff : (2 * ∑ j : Fin 3, ∑ k ∈ Finset.Ioi j, c j * c k * ε j k = 0) ↔
        ∀ j : Fin 3, ∀ k ∈ Finset.Ioi j, c j * c k * ε j k = 0 := by
      rw [mul_eq_zero, or_iff_right two_ne_zero, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hc_pos j).le (hc_pos k).le)
          (heps_nn j k))]
      exact ⟨fun h j k hk ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg
        (mul_nonneg (hc_pos j).le (hc_pos k).le) (heps_nn j k))).mp
          (h j (Finset.mem_univ j)) k hk,
        fun h j _ ↦ Finset.sum_eq_zero fun k hk ↦ h j k hk⟩
    rw [hsum_iff]
    refine ⟨fun h j k hjk ↦ ?_, fun h j k hk ↦ ?_⟩
    · have he : ε j k = 0 := (mul_eq_zero.mp (h j k (Finset.mem_Ioi.mpr hjk))).resolve_left
        (mul_pos (hc_pos j) (hc_pos k)).ne'
      dsimp only [ε] at he; linarith
    · have he : ε j k = 0 := by dsimp only [ε]; rw [h j k (Finset.mem_Ioi.mp hk)]; ring
      rw [he, mul_zero]
  change _ + _ + _ = 0 ↔ _
  rw [hsum_zero, hT1_iff, hT2_iff, hT3_iff]

/-- Realization of the equality system `\eqref{eq:equality-system}` on `Metric.CompleteSplit 2 3`
with clique anchors `inl 0`, `inl 1`, independent points `inr j`, and balanced weights
`a = b = 1 / 2`, `c j = 1 / 3` (`thm:five-point-stability`). -/
theorem completeSplit_two_three_equality_system :
    let A : Metric.CompleteSplit 2 3 := ⟨Sum.inl 0⟩
    let B : Metric.CompleteSplit 2 3 := ⟨Sum.inl 1⟩
    let y : Fin 3 → Metric.CompleteSplit 2 3 := fun j ↦ ⟨Sum.inr j⟩
    let a : ℝ := 1 / 2
    let b : ℝ := 1 / 2
    let c : Fin 3 → ℝ := fun _ ↦ 1 / 3
    dist A B ^ qstar = 1 ∧
      (∀ j : Fin 3, schurEntry dist qstar A B (y j) (y j) = 3 / 4) ∧
      (∀ j k : Fin 3, j ≠ k → schurEntry dist qstar A B (y j) (y k) = -(3 / 8 : ℝ)) ∧
      b * dist A B ^ qstar = ∑ j : Fin 3, schoenbergEntry dist qstar A B (y j) * c j ∧
      (c 0 * Real.sqrt (schurEntry dist qstar A B (y 0) (y 0)) =
          c 1 * Real.sqrt (schurEntry dist qstar A B (y 1) (y 1)) ∧
        c 1 * Real.sqrt (schurEntry dist qstar A B (y 1) (y 1)) =
          c 2 * Real.sqrt (schurEntry dist qstar A B (y 2) (y 2))) ∧
      (∀ j k : Fin 3, j < k →
        schurEntry dist qstar A B (y j) (y k) =
          -(1 / 2 : ℝ) * Real.sqrt (schurEntry dist qstar A B (y j) (y j) *
            schurEntry dist qstar A B (y k) (y k))) ∧
      Metric.negTypeForm dist qstar (Sum.elim ![A, B] y) (Sum.elim ![a, b] (-c)) = 0 := by
  intro A B y a b c
  have hq0 : qstar ≠ 0 := (lt_trans zero_lt_one one_lt_qstar).ne'
  have hdAB : dist A B = 1 := by simp [A, B]
  have hdAy (j : Fin 3) : dist A (y j) = 1 := by simp [A, y]
  have hdBy (j : Fin 3) : dist B (y j) = 1 := by simp [B, y]
  have hdyy {j k : Fin 3} (hjk : j ≠ k) : dist (y j) (y k) = 2 := by simp [y, hjk]
  have h2q : (2 : ℝ) ^ qstar = 9 / 4 := by
    rw [qstar_def, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)]
  have hD : dist A B ^ qstar = 1 := by rw [hdAB, Real.one_rpow]
  have hGdiag : schoenbergEntry dist qstar A B B = 1 := by rw [schoenbergEntry_diag hq0, hD]
  have hg (j : Fin 3) : schoenbergEntry dist qstar A B (y j) = 1 / 2 := by
    rw [schoenbergEntry_def, hdAy, hdAB, hdBy, Real.one_rpow]; norm_num
  have hSdiag (j : Fin 3) : schurEntry dist qstar A B (y j) (y j) = 3 / 4 := by
    rw [schurEntry_def, hGdiag, schoenbergEntry_diag hq0, schoenbergEntry_symm, hg, hdAy,
      Real.one_rpow]; norm_num
  have hSoff (j k : Fin 3) (hjk : j ≠ k) :
      schurEntry dist qstar A B (y j) (y k) = -(3 / 8 : ℝ) := by
    rw [schurEntry_def, hGdiag, schoenbergEntry_def, schoenbergEntry_symm qstar A (y j) B,
      hg j, hg k, hdAy j, hdAy k, hdyy hjk, Real.one_rpow, h2q]; norm_num
  have h1 : b * dist A B ^ qstar = ∑ j : Fin 3, schoenbergEntry dist qstar A B (y j) * c j := by
    simp only [Fin.sum_univ_three, hD, hg, b, c]; norm_num
  have h2 : c 0 * Real.sqrt (schurEntry dist qstar A B (y 0) (y 0)) =
      c 1 * Real.sqrt (schurEntry dist qstar A B (y 1) (y 1)) ∧
    c 1 * Real.sqrt (schurEntry dist qstar A B (y 1) (y 1)) =
      c 2 * Real.sqrt (schurEntry dist qstar A B (y 2) (y 2)) := by
    simp only [hSdiag, c, and_self]
  have h3 : ∀ j k : Fin 3, j < k →
      schurEntry dist qstar A B (y j) (y k) =
        -(1 / 2 : ℝ) * Real.sqrt (schurEntry dist qstar A B (y j) (y j) *
          schurEntry dist qstar A B (y k) (y k)) := fun j k hjk ↦ by
    rw [hSoff j k hjk.ne, hSdiag j, hSdiag k, Real.sqrt_mul_self (by norm_num)]; norm_num
  have hinj : Function.Injective (Sum.elim ![A, B] y) := by
    rintro (i | j) (i' | j') h
    · fin_cases i <;> fin_cases i' <;> simp [A, B] at h ⊢
    · fin_cases i <;> simp [A, B, y] at h
    · fin_cases i' <;> simp [A, B, y] at h
    · simp only [Sum.elim_inr, y, Metric.CompleteSplit.mk.injEq, Sum.inr.injEq] at h
      exact congrArg Sum.inr h
  exact ⟨hD, hSdiag, hSoff, h1, h2, h3, (fivePoint_qstar_equality_system_iff hinj
    (by norm_num : a + b = 1) (fun _ ↦ by norm_num : ∀ j, 0 < c j)
    (by simp [c])).mpr ⟨h1, h2, h3⟩⟩

/-! ### Six-element triangular-hyperfield threshold (`cor:q6`) -/

/-- Exact value of the Baker–Huh–Kummer–Lorscheid triangular-hyperfield threshold for `U_{2,6}`:
`q(6) = log_2(9 / 4)` (`cor:q6`). -/
theorem unifTwoThreshold_six : Matroid.unifTwoThreshold 6 = qstar := by
  rw [Matroid.unifTwoThreshold_eq_universalPtolemaicNegTypeExp (by omega)]
  exact universalPtolemaicNegTypeExp_five

end Papers.arxiv_2608_20606
