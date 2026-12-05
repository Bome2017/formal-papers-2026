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

public import PaperLib.Geometry.Metric.PtolemaicNegativeType
public import Papers.arxiv_2608_20606.TwoSummandAndCube

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Anchor Negative Type Inequalities and Copositive Schur Closure

This module formalizes the one-anchor negative-type results (Section 3) and the ordered
copositive Schur-closure lemmas (Section 5) from Eren Ercan, "Ptolemaic negative type and the
values q(6) and q(7)" (`arXiv:2608.20606`), under standard Lean axioms.

## Main declarations
- `hq_le_two_div_iff`, `one_lt_logb_two_mul_div`, `logb_two_mul_div_le_two`: equivalence between
  the defect threshold $h_q \le 2/(r - 1)$ and $q \le \log_2(2r/(r - 1))$ for $r \ge 2$.
- `oneAnchor_gap_stability`, `oneAnchor_gap_stability_sum`, `oneAnchor_gap_stability_ordered`:
  quantitative one-anchor stability inequalities for $1 \le q \le 2$ in any pseudo-metric space.
- `oneAnchor_normalized`, `oneAnchor_normalized_of_le_logb`, `oneAnchor_ineq`,
  `oneAnchor_ineq_of_le_logb`, `oneAnchor_ineq_of_pos_le_logb`: normalized and general zero-sum
  one-anchor negative-type inequalities (`thm:one-anchor`).
- `oneAnchor_sharp_completeSplit`, `oneAnchor_sharp_completeSplit_pos`,
  `oneAnchor_sharp_completeSplit_eq`, `oneAnchor_gap_stability_completeSplit_eq`: sharpness of the
  one-anchor exponent on the equal-edge $r$-leaf star `Metric.CompleteSplit 1 r`.
- `oneAnchor_subunit_ordered`, `oneAnchor_subunit_sum`, `oneAnchor_subunit_normalized`,
  `oneAnchor_subunit`, `oneAnchor_subunit_of_card_le_one`: unconditional one-anchor negative type
  for $0 < q \le 1$ (`prop:one-anchor-subunit`).
- `copositive_schur_identity_ordered`, `copositive_schur_closure`,
  `copositive_schur_closure_of_mul_le`, `three_variable_copositive_id`: ordered copositive Schur
  closure (`lem:copositive-closure`) and the three-variable copositivity identity.

## Source correspondence
- `hq_le_two_div_iff`, `oneAnchor_gap_stability`, `oneAnchor_ineq`,
  `oneAnchor_sharp_completeSplit`: `thm:one-anchor`, `\eqref{eq:one-condition}`,
  `\eqref{eq:one-stability}`.
- `oneAnchor_subunit`, `oneAnchor_subunit_ordered`: `prop:one-anchor-subunit`.
- `copositive_schur_identity_ordered`, `copositive_schur_closure`: `lem:copositive-closure`,
  `\eqref{eq:copositive-stability}`.
- `three_variable_copositive_id`: `\eqref{eq:three-variable-copositive}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Summation helpers -/

private lemma sum_symm_eq_two_mul_sum_Ioi {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (f : ι → ι → ℝ) (hsym : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  classical
  have hlt (i : ι) : (∑ j : ι, if i < j then f i j else 0) = ∑ j ∈ Finset.Ioi i, f i j := by
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp, Finset.sum_filter]
  have hgt : (∑ i : ι, ∑ j : ι, if j < i then f i j else 0) =
      ∑ i : ι, ∑ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hlt j]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [exact hsym i j; rfl]
  have hsplit (i j : ι) :
      f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        if j < i then f i j else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.asymm]
    · simp
    · simp [h, h.ne', h.asymm]
  have h0 : (∑ i : ι, ∑ j : ι, if i = j then f i j else 0) = 0 := by simp [hdiag]
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
          if j < i then f i j else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i, ∑ j, if i = j then f i j else 0) + (∑ i, ∑ j, if i < j then f i j else 0) +
          ∑ i, ∑ j, if j < i then f i j else 0 := by simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
        rw [h0, Finset.sum_congr rfl fun i _ ↦ hlt i, hgt]; ring

private lemma sum_sq_sub_eq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 =
      2 * (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 - 2 * (∑ i, u i) ^ 2 := by
  simp_rw [show ∀ i j : ι, (u i - u j) ^ 2 = u i ^ 2 + u j ^ 2 - 2 * (u i * u j)
    from fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ∑ _j : ι, u i ^ 2) = (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 := by
    simp [Finset.mul_sum]
  have h2 : (∑ _i : ι, ∑ j : ι, u j ^ 2) = (Fintype.card ι : ℝ) * ∑ j : ι, u j ^ 2 := by
    simp
  have h3 : (∑ i : ι, ∑ j : ι, 2 * (u i * u j)) = 2 * (∑ i : ι, u i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [h1, h2, h3]; ring

private lemma sum_offDiag_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else f i j) = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  have hterm (i j : ι) :
      (if i = j then (0 : ℝ) else f i j) = f i j - if j = i then f i j else 0 := by
    by_cases hij : i = j <;> simp [hij, eq_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_weighted_add {r : ℕ} {c a : Fin r → ℝ} (hc : ∑ i, c i = 1) :
    ∑ i, ∑ j, c i * c j * (a i + a j) = 2 * ∑ i, c i * a i := by
  have h1 : (∑ i, ∑ j, c i * c j * a i) = ∑ i, c i * a i := by
    simp_rw [show ∀ i j, c i * c j * a i = (c i * a i) * c j from fun _ _ ↦ by ring,
      ← Finset.mul_sum, hc, mul_one]
  have h2 : (∑ i, ∑ j, c i * c j * a j) = ∑ j, c j * a j := by
    simp_rw [show ∀ i j, c i * c j * a j = c i * (c j * a j) from fun _ _ ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, hc, one_mul]
  simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
  ring

private lemma negTypeForm_one_pos_eq {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (q : ℝ) (x : ι → X) {z : ι → ℝ}
    [DecidablePred fun i ↦ 0 < z i] [DecidablePred fun i ↦ z i < 0]
    (hz_sum : ∑ i, z i = 0)
    (hpos : (Finset.univ.filter fun i ↦ 0 < z i).card = 1) :
    ∃ (r' : ℕ) (_ : 1 ≤ r')
      (_ : r' = (Finset.univ.filter fun i ↦ z i < 0).card)
      (M : ℝ) (_ : 0 < M) (o : X) (y : Fin r' → X) (c : Fin r' → ℝ),
      (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1 ∧
        Metric.negTypeForm dist q x z =
          M ^ 2 * Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
            (Sum.elim (fun _ ↦ 1) (-c)) := by
  let P : Finset ι := Finset.univ.filter fun i ↦ 0 < z i
  let N : Finset ι := Finset.univ.filter fun i ↦ z i < 0
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hpos
  have hi₀_mem : i₀ ∈ P := by dsimp [P]; rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
  have hi₀_pos : 0 < z i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_not_N : i₀ ∉ N := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
  classical
  have hzero_outside : ∀ i ∉ insert i₀ N, z i = 0 := by
    intro i hi
    rw [Finset.mem_insert, not_or] at hi
    have hle : z i ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      dsimp [P] at hmem
      rw [hi₀_eq, Finset.mem_singleton] at hmem
      exact hi.1 hmem
    have hge : 0 ≤ z i := by
      by_contra hneg
      push Not at hneg
      exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩)
    linarith
  let eN : Fin N.card ≃ {i : ι // i ∈ N} :=
    ((Fintype.equivFin {i : ι // i ∈ N}).trans (finCongr (Fintype.card_coe N))).symm
  let yIdx : Fin N.card → ι := fun j ↦ (eN j).1
  let M : ℝ := z i₀
  let c : Fin N.card → ℝ := fun j ↦ -(z (yIdx j)) / M
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦
    div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp (eN j).2).2.le) hi₀_pos.le
  let w : Unit ⊕ Fin N.card → ℝ := Sum.elim (fun _ ↦ 1) (-c)
  let pts : Unit ⊕ Fin N.card → X := Sum.elim (fun _ : Unit ↦ x i₀) (x ∘ yIdx)
  have helim (v : Unit ⊕ Fin N.card) : x (Sum.elim (fun _ ↦ i₀) yIdx v) = pts v := by
    cases v <;> rfl
  have hsum_z (g : ι → ℝ) :
      ∑ i : ι, z i * g i = M * ∑ u, w u * g (Sum.elim (fun _ ↦ i₀) yIdx u) := by
    have hsub : ∑ i : ι, z i * g i = ∑ i ∈ insert i₀ N, z i * g i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [hzero_outside i hi, zero_mul]).symm
    have hNsum : ∑ i ∈ N, z i * g i = ∑ j : Fin N.card, z (yIdx j) * g (yIdx j) := by
      rw [← Finset.sum_coe_sort N (fun i ↦ z i * g i)]
      exact (Fintype.sum_equiv eN (fun j ↦ z (yIdx j) * g (yIdx j))
        (fun i ↦ z i.1 * g i.1) fun _ ↦ rfl).symm
    rw [hsub, Finset.sum_insert hi₀_not_N, hNsum, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit)]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, one_mul, mul_add, Finset.mul_sum]
    have hterm : (∑ j : Fin N.card, z (yIdx j) * g (yIdx j)) =
        ∑ j : Fin N.card, M * (-c j * g (yIdx j)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [c, M]; field_simp [hi₀_pos.ne']
    rw [hterm]
  have hc_sum : ∑ j : Fin N.card, c j = 1 := by
    have h1 := hsum_z (fun _ ↦ (1 : ℝ))
    simp only [w, mul_one, hz_sum, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Finset.sum_neg_distrib] at h1
    linarith [(mul_eq_zero.mp h1.symm).resolve_left hi₀_pos.ne']
  have hr'_pos : 1 ≤ N.card := by
    by_contra hlt
    have h0 : N.card = 0 := by omega
    have hzero : ∑ j : Fin N.card, c j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (h0 ▸ j)
    linarith
  have hform : Metric.negTypeForm dist q x z = M ^ 2 * Metric.negTypeForm dist q pts w := by
    simp only [Metric.negTypeForm_def]
    simp_rw [show ∀ i j, z i * z j * dist (x i) (x j) ^ q = z i * (z j * dist (x i) (x j) ^ q)
      from fun _ _ ↦ by ring, ← Finset.mul_sum]
    have hinner (i : ι) :
        ∑ j : ι, z j * dist (x i) (x j) ^ q = M * ∑ v, w v * dist (x i) (pts v) ^ q := by
      rw [hsum_z (fun j ↦ dist (x i) (x j) ^ q)]
      exact congrArg (M * ·) (Finset.sum_congr rfl fun v _ ↦ by rw [helim v])
    simp_rw [hinner, show ∀ i, z i * (M * ∑ v, w v * dist (x i) (pts v) ^ q) =
        M * (z i * ∑ v, w v * dist (x i) (pts v) ^ q) from fun _ ↦ by ring, ← Finset.mul_sum,
      hsum_z (fun i ↦ ∑ v, w v * dist (x i) (pts v) ^ q), ← mul_assoc, ← sq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [helim u]; ring
  exact ⟨N.card, hr'_pos, rfl, M, hi₀_pos, x i₀, x ∘ yIdx, c, hc_nonneg, hc_sum, hform⟩

/-! ### Exponent threshold and one-anchor stability -/

/-- For `r ≥ 2`, the defect condition `h_q ≤ 2 / (r - 1)` is equivalent to
`q ≤ log_2(2r / (r - 1))`. -/
theorem hq_le_two_div_iff {q : ℝ} {r : ℕ} (hr : 2 ≤ r) :
    hq q ≤ 2 / ((r : ℝ) - 1) ↔ q ≤ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hsum : (2 : ℝ) + 2 / ((r : ℝ) - 1) = 2 * (r : ℝ) / ((r : ℝ) - 1) := by
    field_simp [hr1.ne']; ring
  have hpos : 0 < 2 * (r : ℝ) / ((r : ℝ) - 1) := by positivity
  rw [hq_def]
  constructor
  · intro h
    have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) := by
      rw [Real.rpow_logb zero_lt_two (by norm_num) hpos]
      linarith
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow
  · intro h
    have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [Real.rpow_logb zero_lt_two (by norm_num) hpos] at hpow
    linarith

/-- For `r ≥ 2`, the one-anchor threshold exponent strictly exceeds `1`. -/
theorem one_lt_logb_two_mul_div {r : ℕ} (hr : 2 ≤ r) :
    1 < Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hgt : (2 : ℝ) < 2 * (r : ℝ) / ((r : ℝ) - 1) := by rw [lt_div_iff₀ hr1]; linarith
  conv_lhs => rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_lt_logb one_lt_two zero_lt_two hgt

/-- For `r ≥ 2`, the one-anchor threshold exponent is at most `2`. -/
theorem logb_two_mul_div_le_two {r : ℕ} (hr : 2 ≤ r) :
    Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) ≤ 2 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hle : 2 * (r : ℝ) / ((r : ℝ) - 1) ≤ 4 := by rw [div_le_iff₀ hr1]; linarith
  have hpos : 0 < 2 * (r : ℝ) / ((r : ℝ) - 1) := by positivity
  have h2 : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow zero_lt_two (by norm_num)]
  conv_rhs => rw [h2]
  exact (Real.logb_le_logb one_lt_two hpos (by norm_num)).mpr hle

/-- Normalized one-anchor gap rewritten as the unweighted double sum over `y`. -/
theorem oneAnchor_gap_eq_sum {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : q ≠ 0)
    {r : ℕ} (o : X) (y : Fin r → X) (c : Fin r → ℝ) :
    -(Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c))) / 2 =
      ∑ i, c i * dist o (y i) ^ q -
        (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ q := by
  have hgap := Metric.negTypeForm_bipartite_gap (d := (dist : X → X → ℝ))
    (fun u v ↦ dist_comm u v) q (fun _ : Unit ↦ o) y (fun _ ↦ 1) c
  simp only [Fintype.sum_unique, one_mul, dist_self, Real.zero_rpow hq0, mul_zero,
    sub_zero] at hgap
  linarith

/-- Normalized one-anchor gap rewritten in ordered-pair (`i < j`) form. -/
theorem oneAnchor_gap_eq_ordered {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : q ≠ 0)
    {r : ℕ} (o : X) (y : Fin r → X) (c : Fin r → ℝ) :
    -(Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c))) / 2 =
      ∑ i, c i * dist o (y i) ^ q -
        ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * dist (y i) (y j) ^ q := by
  rw [oneAnchor_gap_eq_sum hq0 o y c]
  have hsym := sum_symm_eq_two_mul_sum_Ioi
    (fun i j : Fin r ↦ c i * c j * dist (y i) (y j) ^ q)
    (fun i j ↦ by rw [dist_comm (y i) (y j)]; ring)
    (fun i ↦ by simp [Real.zero_rpow hq0])
  rw [hsym]
  ring

/-- Quantitative one-anchor stability inequality in double-sum form for `1 ≤ q ≤ 2`. -/
theorem oneAnchor_gap_stability_sum {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {r : ℕ} (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    (1 - ((r : ℝ) - 1) * hq q / 2) * ∑ i, (c i * dist o (y i) ^ (q / 2)) ^ 2 +
        (hq q / 4) * ∑ i, ∑ j,
          (c i * dist o (y i) ^ (q / 2) - c j * dist o (y j) ^ (q / 2)) ^ 2 ≤
      ∑ i, c i * dist o (y i) ^ q -
        (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ q := by
  have hq0 : q ≠ 0 := by linarith
  let u : Fin r → ℝ := fun i ↦ c i * dist o (y i) ^ (q / 2)
  have hu_sq (i : Fin r) : u i ^ 2 = c i * c i * dist o (y i) ^ q := by
    have hpow : (dist o (y i) ^ (q / 2)) ^ 2 = dist o (y i) ^ q := by
      rw [← Real.rpow_two, ← Real.rpow_mul dist_nonneg, show q / 2 * 2 = q by ring]
    dsimp [u]; rw [mul_pow, hpow]; ring
  have hpair (i j : Fin r) : c i * c j * dist (y i) (y j) ^ q ≤ if i = j then 0
      else c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) + hq q * (u i * u j) := by
    by_cases hij : i = j
    · subst hij; simp [Real.zero_rpow hq0]
    · simp only [hij, ↓reduceIte]
      have htri : dist (y i) (y j) ≤ dist o (y i) + dist o (y j) := by
        simpa only [dist_comm (y i) o] using dist_triangle (y i) o (y j)
      have hpow1 := Real.rpow_le_rpow dist_nonneg htri (by linarith : 0 ≤ q)
      have hpow2 := two_summand_ineq (dist_nonneg : 0 ≤ dist o (y i))
        (dist_nonneg : 0 ≤ dist o (y j)) hq1 hq2
      rw [Real.mul_rpow dist_nonneg dist_nonneg] at hpow2
      have hscaled := mul_le_mul_of_nonneg_left (hpow1.trans hpow2)
        (mul_nonneg (hc_nonneg i) (hc_nonneg j))
      have hid : c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q +
            hq q * (dist o (y i) ^ (q / 2) * dist o (y j) ^ (q / 2))) =
          c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) + hq q * (u i * u j) := by
        dsimp [u]; ring
      linarith
  have hsum_le : ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ q ≤
      (∑ i, ∑ j, (c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) + hq q * (u i * u j))) -
        ∑ i, (c i * c i * (dist o (y i) ^ q + dist o (y i) ^ q) + hq q * (u i * u i)) := by
    rw [← sum_offDiag_ite]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
  have hdouble1 :
      (∑ i, ∑ j, (c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) + hq q * (u i * u j))) =
        2 * ∑ i, c i * dist o (y i) ^ q + hq q * (∑ i, u i) ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    have ha := sum_weighted_add (a := fun i ↦ dist o (y i) ^ q) hc_sum
    have hcu : (∑ i, ∑ j, hq q * (u i * u j)) = hq q * (∑ i, u i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [ha, hcu]
  have hdiag1 :
      ∑ i, (c i * c i * (dist o (y i) ^ q + dist o (y i) ^ q) + hq q * (u i * u i)) =
        (2 + hq q) * ∑ i, u i ^ 2 := by
    simp_rw [show ∀ i, c i * c i * (dist o (y i) ^ q + dist o (y i) ^ q) + hq q * (u i * u i) =
      (2 + hq q) * u i ^ 2 from fun i ↦ by rw [← sq (u i), hu_sq i]; ring, ← Finset.mul_sum]
  have hdiff : ∑ i, ∑ j, (u i - u j) ^ 2 =
      2 * (r : ℝ) * ∑ i, u i ^ 2 - 2 * (∑ i, u i) ^ 2 := by
    simpa only [Fintype.card_fin] using sum_sq_sub_eq u
  change (1 - ((r : ℝ) - 1) * hq q / 2) * ∑ i, u i ^ 2 +
      (hq q / 4) * ∑ i, ∑ j, (u i - u j) ^ 2 ≤ _
  rw [hdiff]
  linarith [hsum_le, hdouble1, hdiag1]

/-- Quantitative one-anchor stability inequality in negative-type form
(`\eqref{eq:one-stability}`) for `1 ≤ q ≤ 2`. -/
theorem oneAnchor_gap_stability {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {r : ℕ} (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    (1 - ((r : ℝ) - 1) * hq q / 2) * ∑ i, (c i * dist o (y i) ^ (q / 2)) ^ 2 +
        (hq q / 4) * ∑ i, ∑ j,
          (c i * dist o (y i) ^ (q / 2) - c j * dist o (y j) ^ (q / 2)) ^ 2 ≤
      -(Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
        (Sum.elim (fun _ ↦ 1) (-c))) / 2 := by
  rw [oneAnchor_gap_eq_sum (by linarith)]
  exact oneAnchor_gap_stability_sum hq1 hq2 o y hc_nonneg hc_sum

/-- Quantitative one-anchor stability inequality in ordered-pair (`i < j`) form matching
`\eqref{eq:one-stability}`. -/
theorem oneAnchor_gap_stability_ordered {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {r : ℕ} (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    (1 - ((r : ℝ) - 1) * hq q / 2) * ∑ i, (c i * dist o (y i) ^ (q / 2)) ^ 2 +
        (hq q / 2) * ∑ i, ∑ j ∈ Finset.Ioi i,
          (c i * dist o (y i) ^ (q / 2) - c j * dist o (y j) ^ (q / 2)) ^ 2 ≤
      ∑ i, c i * dist o (y i) ^ q -
        ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * dist (y i) (y j) ^ q := by
  have hstab := oneAnchor_gap_stability hq1 hq2 o y hc_nonneg hc_sum
  rw [oneAnchor_gap_eq_ordered (by linarith)] at hstab
  have hord := sum_symm_eq_two_mul_sum_Ioi
    (fun i j : Fin r ↦ (c i * dist o (y i) ^ (q / 2) - c j * dist o (y j) ^ (q / 2)) ^ 2)
    (fun i j ↦ by ring) (fun i ↦ by ring)
  rw [hord] at hstab
  linarith

/-! ### One-anchor theorem and sharpness on complete split stars -/

private lemma oneAnchor_normalized_of_le_mul {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {r' : ℕ} (hmul : ((r' : ℝ) - 1) * hq q ≤ 2)
    (o : X) (y : Fin r' → X) {c : Fin r' → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hc_sum : ∑ i, c i = 1) :
    Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c)) ≤ 0 := by
  have hstab := oneAnchor_gap_stability hq1 hq2 o y hc_nonneg hc_sum
  have h1 : 0 ≤ 1 - ((r' : ℝ) - 1) * hq q / 2 := by linarith
  have h2 : 0 ≤ hq q / 4 := div_nonneg (hq_nonneg hq1) (by norm_num)
  have hsum1 : 0 ≤ ∑ i, (c i * dist o (y i) ^ (q / 2)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum2 : 0 ≤ ∑ i, ∑ j,
      (c i * dist o (y i) ^ (q / 2) - c j * dist o (y j) ^ (q / 2)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgap : 0 ≤ -(Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c))) / 2 :=
    le_trans (add_nonneg (mul_nonneg h1 hsum1) (mul_nonneg h2 hsum2)) hstab
  linarith

/-- Normalized one-anchor inequality (`thm:one-anchor`) under `h_q ≤ 2 / (r - 1)`. -/
theorem oneAnchor_normalized {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {r : ℕ} (hr : 2 ≤ r)
    (hcond : hq q ≤ 2 / ((r : ℝ) - 1)) (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c)) ≤ 0 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  exact oneAnchor_normalized_of_le_mul hq1 hq2 ((le_div_iff₀' hr1).mp hcond) o y
    hc_nonneg hc_sum

/-- Normalized one-anchor inequality (`thm:one-anchor`) under
`1 ≤ q ≤ log_2(2r / (r - 1))`. -/
theorem oneAnchor_normalized_of_le_logb {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq1 : 1 ≤ q) {r : ℕ} (hr : 2 ≤ r)
    (hq_le : q ≤ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1))) (o : X) (y : Fin r → X)
    {c : Fin r → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c)) ≤ 0 :=
  oneAnchor_normalized hq1 (hq_le.trans (logb_two_mul_div_le_two hr)) hr
    ((hq_le_two_div_iff hr).mpr hq_le) o y hc_nonneg hc_sum

/-- General zero-sum vector form of the one-anchor inequality (`thm:one-anchor`) under
`h_q ≤ 2 / (r - 1)`. Handles the degenerate `1 + 1` case cleanly when `card {z < 0} = 1`. -/
theorem oneAnchor_ineq {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {r : ℕ} (hr : 2 ≤ r)
    (hcond : hq q ≤ 2 / ((r : ℝ) - 1)) (x : ι → X) {z : ι → ℝ}
    [DecidablePred fun i ↦ 0 < z i] [DecidablePred fun i ↦ z i < 0]
    (hz_sum : ∑ i, z i = 0)
    (hpos : (Finset.univ.filter fun i ↦ 0 < z i).card = 1)
    (hneg : (Finset.univ.filter fun i ↦ z i < 0).card ≤ r) :
    Metric.negTypeForm dist q x z ≤ 0 := by
  obtain ⟨r', _, hr'_eq, M, _, o, y, c, hc_nonneg, hc_sum, hform⟩ :=
    negTypeForm_one_pos_eq q x hz_sum hpos
  have hr'r : (r' : ℝ) ≤ r := by exact_mod_cast (hr'_eq ▸ hneg)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hmul_r : ((r : ℝ) - 1) * hq q ≤ 2 := (le_div_iff₀' hr1).mp hcond
  have hmul_r' : ((r' : ℝ) - 1) * hq q ≤ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) (hq_nonneg hq1)).trans hmul_r
  rw [hform]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M)
    (oneAnchor_normalized_of_le_mul hq1 hq2 hmul_r' o y hc_nonneg hc_sum)

/-- General zero-sum vector form of the one-anchor inequality (`thm:one-anchor`) under
`1 ≤ q ≤ log_2(2r / (r - 1))`. -/
theorem oneAnchor_ineq_of_le_logb {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {q : ℝ}
    (hq1 : 1 ≤ q) {r : ℕ} (hr : 2 ≤ r)
    (hq_le : q ≤ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1))) (x : ι → X) {z : ι → ℝ}
    [DecidablePred fun i ↦ 0 < z i] [DecidablePred fun i ↦ z i < 0]
    (hz_sum : ∑ i, z i = 0)
    (hpos : (Finset.univ.filter fun i ↦ 0 < z i).card = 1)
    (hneg : (Finset.univ.filter fun i ↦ z i < 0).card ≤ r) :
    Metric.negTypeForm dist q x z ≤ 0 :=
  oneAnchor_ineq hq1 (hq_le.trans (logb_two_mul_div_le_two hr)) hr
    ((hq_le_two_div_iff hr).mpr hq_le) x hz_sum hpos hneg

/-- The canonical weight vector `Metric.completeSplitWeights 1 r` on the $r$-leaf star has
exactly one positive entry. -/
theorem completeSplitWeights_one_pos_card (r : ℕ)
    [DecidablePred fun u : Metric.CompleteSplit 1 r ↦
      0 < Metric.completeSplitWeights 1 r u] :
    (Finset.univ.filter fun u : Metric.CompleteSplit 1 r ↦
      0 < Metric.completeSplitWeights 1 r u).card = 1 := by
  have heq :
      (Finset.univ.filter fun u : Metric.CompleteSplit 1 r ↦
        0 < Metric.completeSplitWeights 1 r u) =
      {Metric.CompleteSplit.mk (Sum.inl 0)} := by
    ext u
    rcases u with ⟨s | t⟩
    · have hs : s = 0 := Subsingleton.elim s 0
      subst hs; simp
    · simp only [Finset.mem_filter, Finset.mem_univ, Metric.completeSplitWeights_inr, true_and,
        Finset.mem_singleton, Metric.CompleteSplit.mk.injEq, reduceCtorEq, iff_false, not_lt]
      have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
      linarith
  rw [heq, Finset.card_singleton]

/-- For `1 ≤ r`, the canonical weight vector `Metric.completeSplitWeights 1 r` on the $r$-leaf
star has exactly `r` negative entries. -/
theorem completeSplitWeights_one_neg_card {r : ℕ} (hr : 1 ≤ r)
    [DecidablePred fun u : Metric.CompleteSplit 1 r ↦
      Metric.completeSplitWeights 1 r u < 0] :
    (Finset.univ.filter fun u : Metric.CompleteSplit 1 r ↦
      Metric.completeSplitWeights 1 r u < 0).card = r := by
  have hrpos : (0 : ℝ) < r := by positivity
  let S : Finset (Metric.CompleteSplit 1 r) :=
    Finset.univ.image (fun j : Fin r ↦ Metric.CompleteSplit.mk (Sum.inr j))
  have heq :
      (Finset.univ.filter fun u : Metric.CompleteSplit 1 r ↦
        Metric.completeSplitWeights 1 r u < 0) = S := by
    ext u
    rcases u with ⟨s | t⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, Metric.completeSplitWeights_inl,
        Nat.cast_one, div_one, true_and, Finset.mem_image, Metric.CompleteSplit.mk.injEq,
        reduceCtorEq, and_false, exists_false, iff_false, not_lt]
      norm_num
    · have hlt : -((1 : ℝ) / r) < 0 := neg_lt_zero.mpr (div_pos zero_lt_one hrpos)
      simp only [S, Finset.mem_filter, Finset.mem_univ, Metric.completeSplitWeights_inr,
        true_and, Finset.mem_image, Metric.CompleteSplit.mk.injEq, Sum.inr.injEq]
      exact ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ hlt⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- For `r ≥ 2` and `q > log_2(2r / (r - 1))`, the canonical star weights give strictly positive
`Metric.negTypeFormSelf` on `Metric.CompleteSplit 1 r`. -/
theorem oneAnchor_sharp_completeSplit_pos {r : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) < q) :
    0 < Metric.negTypeFormSelf (Metric.CompleteSplit 1 r) q
      (Metric.completeSplitWeights 1 r) := by
  have hq0 : q ≠ 0 :=
    ((lt_trans zero_lt_one (one_lt_logb_two_mul_div hr)).trans hq).ne'
  rw [Metric.completeSplit_negTypeForm_weights le_rfl (by omega) hq0]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hA_pos : 0 < 2 * (r : ℝ) / ((r : ℝ) - 1) := by positivity
  have hpow : 2 * (r : ℝ) / ((r : ℝ) - 1) < (2 : ℝ) ^ q := by
    calc 2 * (r : ℝ) / ((r : ℝ) - 1)
        = (2 : ℝ) ^ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) :=
          (Real.rpow_logb zero_lt_two (by norm_num) hA_pos).symm
      _ < (2 : ℝ) ^ q := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq
  have hmul : ((r : ℝ) - 1) / r * (2 * (r : ℝ) / ((r : ℝ) - 1)) = ((1 : ℝ) + 1) / 1 := by
    field_simp [hr_pos.ne', hr1_pos.ne']; ring
  nlinarith [div_pos hr1_pos hr_pos]

/-- Sharpness of `thm:one-anchor` on the equal-edge `r`-leaf star `Metric.CompleteSplit 1 r`:
for `r ≥ 2` and `q > log_2(2r / (r - 1))`, `Metric.CompleteSplit 1 r` fails to have `q`-negative
type. -/
theorem oneAnchor_sharp_completeSplit {r : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) < q) :
    ¬ Metric.HasNegType (Metric.CompleteSplit 1 r) q := by
  have hq' : Real.logb 2 ((((1 : ℕ) : ℝ) + 1) * r / ((1 : ℕ) * (r - 1))) < q := by
    simpa only [Nat.cast_one, one_add_one_eq_two, one_mul] using hq
  exact Metric.not_hasNegType_completeSplit_of_gt le_rfl hr hq'

/-- At the threshold exponent `q = log_2(2r / (r - 1))`, `Metric.completeSplitWeights 1 r`
attains exact equality `0` on `Metric.CompleteSplit 1 r`. -/
theorem oneAnchor_sharp_completeSplit_eq {r : ℕ} (hr : 2 ≤ r) :
    Metric.negTypeFormSelf (Metric.CompleteSplit 1 r)
      (Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1))) (Metric.completeSplitWeights 1 r) = 0 := by
  have hq0 : Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) ≠ 0 :=
    (lt_trans zero_lt_one (one_lt_logb_two_mul_div hr)).ne'
  rw [Metric.completeSplit_negTypeForm_weights le_rfl (by omega) hq0]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hA_pos : 0 < 2 * (r : ℝ) / ((r : ℝ) - 1) := by positivity
  rw [Real.rpow_logb zero_lt_two (by norm_num) hA_pos]
  field_simp [hr_pos.ne', hr1_pos.ne']; ring

/-- At the threshold exponent `q = log_2(2r / (r - 1))` on the equal-edge `r`-leaf star
`Metric.CompleteSplit 1 r` with uniform weights `c j = 1 / r`, the gap and both stability terms
in `\eqref{eq:one-stability}` vanish identically. -/
theorem oneAnchor_gap_stability_completeSplit_eq {r : ℕ} (hr : 2 ≤ r) :
    let q : ℝ := Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1));
    let o : Metric.CompleteSplit 1 r := Metric.CompleteSplit.mk (Sum.inl 0);
    let y : Fin r → Metric.CompleteSplit 1 r := fun j ↦ Metric.CompleteSplit.mk (Sum.inr j);
    let c : Fin r → ℝ := fun _ ↦ (1 : ℝ) / r;
    let u : Fin r → ℝ := fun i ↦ c i * dist o (y i) ^ (q / 2);
    -(Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c))) / 2 = 0 ∧
      (1 - ((r : ℝ) - 1) * hq q / 2) * ∑ i, u i ^ 2 = 0 ∧
      (hq q / 4) * ∑ i, ∑ j, (u i - u j) ^ 2 = 0 := by
  intro q o y c u
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hA : 0 < 2 * (r : ℝ) / ((r : ℝ) - 1) := by positivity
  have hhq : hq q = 2 / ((r : ℝ) - 1) := by
    rw [hq_def, show q = Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1)) from rfl,
      Real.rpow_logb zero_lt_two (by norm_num) hA]
    field_simp [hr1.ne']; ring
  have hterm1 : (1 - ((r : ℝ) - 1) * hq q / 2) * ∑ i, u i ^ 2 = 0 := by
    rw [hhq]
    have hcoeff : 1 - ((r : ℝ) - 1) * (2 / ((r : ℝ) - 1)) / 2 = 0 := by
      field_simp [hr1.ne']; ring
    rw [hcoeff, zero_mul]
  have hu_const (i : Fin r) : u i = (1 : ℝ) / r := by
    dsimp [u, c]; rw [show dist o (y i) = 1 by simp [o, y]]; simp
  have hterm2 : (hq q / 4) * ∑ i, ∑ j, (u i - u j) ^ 2 = 0 := by simp [hu_const]
  let e : Unit ⊕ Fin r ≃ Metric.CompleteSplit 1 r :=
    (Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl (Fin r))).trans
      (Metric.completeSplitEquiv 1 r).symm
  have hpt : Sum.elim (fun _ : Unit ↦ o) y = id ∘ e := by
    ext s; cases s <;> simp [e, o, y]
  have hwt : Sum.elim (fun _ ↦ (1 : ℝ)) (-c) = Metric.completeSplitWeights 1 r ∘ e := by
    ext s; cases s <;> simp [e, c]
  have hgap : -(Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c))) / 2 = 0 := by
    rw [hpt, hwt, Metric.negTypeForm_equiv, ← Metric.negTypeFormSelf_eq_negTypeForm,
      oneAnchor_sharp_completeSplit_eq hr]
    ring
  exact ⟨hgap, hterm1, hterm2⟩

/-! ### One-positive sign patterns below exponent one -/

/-- Ordered-pair subunit estimate (`prop:one-anchor-subunit`) for `0 < q ≤ 1`. -/
theorem oneAnchor_subunit_ordered {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {r : ℕ} (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * dist (y i) (y j) ^ q ≤
        ∑ i, c i * (1 - c i) * dist o (y i) ^ q ∧
      ∑ i, c i * (1 - c i) * dist o (y i) ^ q ≤ ∑ i, c i * dist o (y i) ^ q := by
  have hpair (i j : Fin r) :
      c i * c j * dist (y i) (y j) ^ q ≤
        c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) := by
    have htri : dist (y i) (y j) ≤ dist o (y i) + dist o (y j) := by
      simpa only [dist_comm (y i) o] using dist_triangle (y i) o (y j)
    have hpow := (Real.rpow_le_rpow dist_nonneg htri hq0.le).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hq0.le hq1)
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (hc_nonneg i) (hc_nonneg j))
  have hsum_Ioi :
      ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * dist (y i) (y j) ^ q ≤
        ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
  have hsym_id := sum_symm_eq_two_mul_sum_Ioi
    (fun i j : Fin r ↦ if i = j then 0 else c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q))
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]; ring)
    (fun i ↦ by simp)
  rw [sum_offDiag_ite] at hsym_id
  have hsym_Ioi :
      (∑ i, ∑ j ∈ Finset.Ioi i,
          if i = j then 0 else c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q)) =
        ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * (dist o (y i) ^ q + dist o (y j) ^ q) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp [(Finset.mem_Ioi.mp hj).ne]
  rw [hsym_Ioi] at hsym_id
  have ha := sum_weighted_add (a := fun i ↦ dist o (y i) ^ q) hc_sum
  have hdiag : ∑ i, c i * c i * (dist o (y i) ^ q + dist o (y i) ^ q) =
      2 * ∑ i, c i ^ 2 * dist o (y i) ^ q := by
    simp_rw [show ∀ i, c i * c i * (dist o (y i) ^ q + dist o (y i) ^ q) =
      2 * (c i ^ 2 * dist o (y i) ^ q) from fun _ ↦ by ring, ← Finset.mul_sum]
  have hrhs_eq : ∑ i, c i * (1 - c i) * dist o (y i) ^ q =
      (∑ i, c i * dist o (y i) ^ q) - ∑ i, c i ^ 2 * dist o (y i) ^ q := by
    simp_rw [show ∀ i, c i * (1 - c i) * dist o (y i) ^ q =
      c i * dist o (y i) ^ q - c i ^ 2 * dist o (y i) ^ q from fun _ ↦ by ring,
      Finset.sum_sub_distrib]
  have hsq_nonneg : 0 ≤ ∑ i, c i ^ 2 * dist o (y i) ^ q :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg dist_nonneg q)
  exact ⟨by linarith, by linarith⟩

/-- Double-sum subunit inequality for `0 < q ≤ 1` (`prop:one-anchor-subunit`). -/
theorem oneAnchor_subunit_sum {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {r : ℕ} (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ q ≤ 2 * ∑ i, c i * dist o (y i) ^ q := by
  have hord := oneAnchor_subunit_ordered hq0 hq1 o y hc_nonneg hc_sum
  have hsym := sum_symm_eq_two_mul_sum_Ioi
    (fun i j : Fin r ↦ c i * c j * dist (y i) (y j) ^ q)
    (fun i j ↦ by rw [dist_comm (y i) (y j)]; ring)
    (fun i ↦ by simp [Real.zero_rpow hq0.ne'])
  linarith [hord.1, hord.2]

/-- Normalized one-anchor inequality below exponent `1` (`prop:one-anchor-subunit`). -/
theorem oneAnchor_subunit_normalized {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {r : ℕ} (o : X) (y : Fin r → X) {c : Fin r → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    Metric.negTypeForm dist q (Sum.elim (fun _ : Unit ↦ o) y)
      (Sum.elim (fun _ ↦ 1) (-c)) ≤ 0 := by
  have hgap := oneAnchor_gap_eq_sum hq0.ne' o y c
  have hle := oneAnchor_subunit_sum hq0 hq1 o y hc_nonneg hc_sum
  linarith

/-- One-positive sign patterns satisfy the $q$-negative-type inequality unconditionally for
`0 < q ≤ 1` (`prop:one-anchor-subunit`). -/
theorem oneAnchor_subunit {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (x : ι → X) {z : ι → ℝ}
    [DecidablePred fun i ↦ 0 < z i]
    (hz_sum : ∑ i, z i = 0)
    (hpos : (Finset.univ.filter fun i ↦ 0 < z i).card = 1) :
    Metric.negTypeForm dist q x z ≤ 0 := by
  classical
  obtain ⟨r', _, _, M, _, o, y, c, hc_nonneg, hc_sum, hform⟩ :=
    negTypeForm_one_pos_eq q x hz_sum hpos
  rw [hform]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M)
    (oneAnchor_subunit_normalized hq0 hq1 o y hc_nonneg hc_sum)

/-- Generalization of `oneAnchor_subunit` allowing at most one positive weight (`card ≤ 1`). -/
theorem oneAnchor_subunit_of_card_le_one {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : ι → X) {z : ι → ℝ}
    [DecidablePred fun i ↦ 0 < z i]
    (hz_sum : ∑ i, z i = 0)
    (hpos : (Finset.univ.filter fun i ↦ 0 < z i).card ≤ 1) :
    Metric.negTypeForm dist q x z ≤ 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpos with h0 | h1
  · have hnonpos : ∀ i : ι, z i ≤ 0 := by
      intro i; by_contra hlt; push Not at hlt
      have hmem : i ∈ Finset.univ.filter fun j ↦ 0 < z j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty i hmem
    have hz0 : ∀ i : ι, z i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.mpr (hnonpos i)).mp
        (by simp [hz_sum] : ∑ i : ι, (-z i) = 0)
      exact fun i ↦ by linarith [h i (Finset.mem_univ i)]
    simp [Metric.negTypeForm_def, hz0]
  · exact oneAnchor_subunit hq0 hq1 x hz_sum h1

/-- General zero-sum vector form of the one-anchor inequality covering the full range
`0 < q ≤ log_2(2r / (r - 1))`. -/
theorem oneAnchor_ineq_of_pos_le_logb {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {q : ℝ}
    (hq0 : 0 < q) {r : ℕ} (hr : 2 ≤ r)
    (hq_le : q ≤ Real.logb 2 (2 * (r : ℝ) / ((r : ℝ) - 1))) (x : ι → X) {z : ι → ℝ}
    [DecidablePred fun i ↦ 0 < z i] [DecidablePred fun i ↦ z i < 0]
    (hz_sum : ∑ i, z i = 0)
    (hpos : (Finset.univ.filter fun i ↦ 0 < z i).card = 1)
    (hneg : (Finset.univ.filter fun i ↦ z i < 0).card ≤ r) :
    Metric.negTypeForm dist q x z ≤ 0 := by
  rcases le_or_gt q 1 with hq1 | hq1
  · exact oneAnchor_subunit hq0 hq1 x hz_sum hpos
  · exact oneAnchor_ineq_of_le_logb hq1.le hr hq_le x hz_sum hpos hneg

/-! ### Copositive Schur closure -/

/-- Ordered-pair form of the copositive Schur-closure identity (`\eqref{eq:copositive-stability}`)
for symmetric matrices `S : Fin r → Fin r → ℝ` with nonnegative diagonal. -/
theorem copositive_schur_identity_ordered {r : ℕ} (S : Fin r → Fin r → ℝ)
    (hsym : ∀ i j, S i j = S j i) (θ : ℝ) (c : Fin r → ℝ) (hdiag : ∀ i, 0 ≤ S i i) :
    ∑ i, ∑ j, c i * c j * S i j =
      (1 - ((r : ℝ) - 1) * θ) * ∑ i, (c i * Real.sqrt (S i i)) ^ 2 +
        θ * ∑ i, ∑ j ∈ Finset.Ioi i,
          (c i * Real.sqrt (S i i) - c j * Real.sqrt (S j j)) ^ 2 +
        2 * ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * (S i j + θ * Real.sqrt (S i i * S j j)) := by
  have hid := Metric.copositive_schur_identity S θ c hdiag
  rw [Fintype.card_fin] at hid
  have h1 := sum_symm_eq_two_mul_sum_Ioi
    (fun i j : Fin r ↦ (c i * Real.sqrt (S i i) - c j * Real.sqrt (S j j)) ^ 2)
    (fun i j ↦ by ring) (fun i ↦ by ring)
  have h2 := sum_symm_eq_two_mul_sum_Ioi
    (fun i j : Fin r ↦
      if i = j then 0 else c i * c j * (S i j + θ * Real.sqrt (S i i * S j j)))
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        rw [hsym i j, mul_comm (S i i) (S j j)]; ring)
    (fun i ↦ by simp)
  have h2_Ioi :
      (∑ i, ∑ j ∈ Finset.Ioi i,
          if i = j then 0 else c i * c j * (S i j + θ * Real.sqrt (S i i * S j j))) =
        ∑ i, ∑ j ∈ Finset.Ioi i, c i * c j * (S i j + θ * Real.sqrt (S i i * S j j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp [(Finset.mem_Ioi.mp hj).ne]
  rw [h2_Ioi] at h2
  rw [hid, h1, h2]
  ring

/-- Copositive Schur closure (`lem:copositive-closure`): if `r ≥ 2`, `0 ≤ S i i`,
`S i j ≥ -θ * √(S i i * S j j)` off the diagonal, and `0 ≤ θ ≤ 1 / (r - 1)`, then
`0 ≤ c^T S c` for all `c ≥ 0`. -/
theorem copositive_schur_closure {r : ℕ} (hr : 2 ≤ r) {S : Fin r → Fin r → ℝ} {θ : ℝ}
    (hdiag : ∀ i, 0 ≤ S i i)
    (hoff : ∀ i j, i ≠ j → -θ * Real.sqrt (S i i * S j j) ≤ S i j)
    (hθ : 0 ≤ θ) (hrθ : θ ≤ 1 / ((r : ℝ) - 1))
    {c : Fin r → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∑ i, ∑ j, c i * c j * S i j := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hmul : ((Fintype.card (Fin r) : ℝ) - 1) * θ ≤ 1 := by
    rw [Fintype.card_fin]
    exact (le_div_iff₀' hr1).mp hrθ
  exact Metric.copositive_of_schur_bound hdiag hoff hθ hmul hc

/-- Copositive Schur closure under `((Fintype.card ι : ℝ) - 1) * θ ≤ 1`. -/
theorem copositive_schur_closure_of_mul_le {ι : Type*} [Fintype ι] {S : ι → ι → ℝ} {θ : ℝ}
    (hdiag : ∀ i, 0 ≤ S i i)
    (hoff : ∀ i j, i ≠ j → -θ * Real.sqrt (S i i * S j j) ≤ S i j)
    (hθ : 0 ≤ θ) (hrθ : ((Fintype.card ι : ℝ) - 1) * θ ≤ 1)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∑ i, ∑ j, c i * c j * S i j :=
  Metric.copositive_of_schur_bound hdiag hoff hθ hrθ hc

/-- Three-variable copositivity identity (`\eqref{eq:three-variable-copositive}`):
`∑_{j=1}^3 x_j^2 - ∑_{j<k} x_j x_k = (1/2) ∑_{j<k} (x_j - x_k)^2`. -/
theorem three_variable_copositive_id (x : Fin 3 → ℝ) :
    ∑ j : Fin 3, x j ^ 2 - ∑ j : Fin 3, ∑ k ∈ Finset.Ioi j, x j * x k =
      (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k ∈ Finset.Ioi j, (x j - x k) ^ 2 := by
  have hIoi0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hIoi2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
  simp only [Fin.sum_univ_three, hIoi0, hIoi1, hIoi2,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton, Finset.sum_empty,
    add_zero]
  ring

end Papers.arxiv_2608_20606
