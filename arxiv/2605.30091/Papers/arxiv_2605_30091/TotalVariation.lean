module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper De Bock, "Computing lower
   expectations with respect to total variation distance and chi-squared divergence balls",
   arXiv:2605.30091, https://arxiv.org/abs/2605.30091. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import Papers.arxiv_2605_30091.Setting

/-!
# Lower Expectations with Respect to Total Variation Distance Balls

This module formalizes Section 3 (`Total variation balls`) and Appendix A of Jasper De Bock,
*"Computing lower expectations with respect to total variation distance and chi-squared
divergence balls"* (`arXiv:2605.30091`).

Using the canonical finite discrete total variation distance `ProbabilityTheory.finTvDist`
(bridged via `PMF.tvDist_toMeasure_eq_two_mul_finTvDist` to `MeasureTheory.tvDist`), we show
that `divergenceBall ProbabilityTheory.finTvDist p δ` equals
`ProbabilityTheory.tvAmbiguitySet p δ`, define the threshold index $r$ and worst-case distribution
$q_{\mathrm{TV}}$ relative to any monotone ordering $e : \mathrm{Fin}\,|\mathcal{X}| \simeq
\mathcal{X}$ with $f \circ e$ monotone, and prove the closed-form lower expectation theorem
`lowerExpectation_tv_eq_expectation_qTV`, together with non-vacuity and concrete finite witnesses.

## Main declarations

- `Papers.arxiv_2605_30091.tvBall`: total variation ball $B_{\mathrm{TV}}(p, \delta)$ as
  `ProbabilityTheory.tvAmbiguitySet p δ`.
- `Papers.arxiv_2605_30091.tvLowerExpectation`:
  $\underline{E}^{\mathrm{TV}}_{p,\delta}(f) = \underline{E}_{B_{\mathrm{TV}}(p, \delta)}(f)$.
- `Papers.arxiv_2605_30091.tvCutoffIndex`: smallest $0$-based index $r$ such that
  $\sum_{i > r} p(x_i) \le \delta$.
- `Papers.arxiv_2605_30091.qTV`: extremal distribution attaining the total-variation lower
  expectation.
- `Papers.arxiv_2605_30091.lowerExpectation_tv_eq_expectation_qTV`: exact closed-form theorem
  $\underline{E}^{\mathrm{TV}}_{p,\delta}(f) = E_{q_{\mathrm{TV}}}(f)$.
- `Papers.arxiv_2605_30091.tvBall_witness_fin3`: non-degenerate three-state concrete witness.

## Source correspondence

Corresponds to Section 3 and Appendix A of
`lowerexpectations.tex` (`arXiv:2605.30091`). Note that `Fin n` is $0$-indexed, so index $1$ in
the preprint corresponds to `0 : Fin n` and $r \in \{1, \dots, n\}$ corresponds to
`tvCutoffIndex` in `Fin n`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_30091

section TotalVariationDefs

variable {X : Type*} [Fintype X]

/-- Total variation divergence ball $B_{\mathrm{TV}}(p, \delta)$ around $p$ of radius $\delta$,
matching `divergenceBall ProbabilityTheory.finTvDist p δ` and
`ProbabilityTheory.tvAmbiguitySet p δ`. -/
noncomputable def tvBall (p : X → ℝ) (δ : ℝ) : Set (X → ℝ) :=
  ProbabilityTheory.tvAmbiguitySet p δ

/-- Unfolding formula for `tvBall`. -/
lemma tvBall_def (p : X → ℝ) (δ : ℝ) :
    tvBall p δ = ProbabilityTheory.tvAmbiguitySet p δ :=
  rfl

/-- Bridge identifying `tvBall p δ` with `divergenceBall ProbabilityTheory.finTvDist p δ`. -/
@[simp, grind =]
lemma tvBall_eq_divergenceBall (p : X → ℝ) (δ : ℝ) :
    tvBall p δ = divergenceBall ProbabilityTheory.finTvDist p δ :=
  rfl

/-- Measure-theoretic bridge: for any `p, q : X → ℝ` satisfying `ProbabilityTheory.IsProbDist`,
`ProbabilityTheory.finTvDist q p` equals one half of `MeasureTheory.tvDist` between their
induced `PMF` measures. -/
lemma finTvDist_eq_half_measureTvDist [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : X → ℝ} (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ProbabilityTheory.finTvDist q p =
      (1 / 2 : ℝ) * MeasureTheory.tvDist hq.toPMF.toMeasure hp.toPMF.toMeasure := by
  have h := ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist hq.toPMF hp.toPMF
  simpa only [ProbabilityTheory.IsProbDist.toProbDist_toPMF] using h

/-- Lower expectation $\underline{E}^{\mathrm{TV}}_{p,\delta}(f)$ over the total variation
ball $B_{\mathrm{TV}}(p, \delta)$. -/
noncomputable def tvLowerExpectation (p : X → ℝ) (δ : ℝ) (f : X → ℝ) : ℝ :=
  lowerExpectation (tvBall p δ) f

/-- Unfolding formula for `tvLowerExpectation`. -/
lemma tvLowerExpectation_def (p : X → ℝ) (δ : ℝ) (f : X → ℝ) :
    tvLowerExpectation p δ f = lowerExpectation (tvBall p δ) f :=
  rfl

/-- Bridge connecting `tvLowerExpectation p δ f` with `-ProbabilityTheory.tvRisk p δ (-f)`
for $\delta \in [0, 1]$ on a nonempty finite type. -/
theorem tvLowerExpectation_eq_neg_tvRisk [Nonempty X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : X → ℝ) :
    tvLowerExpectation p δ f = -ProbabilityTheory.tvRisk p δ (-f) := by
  have hgreat := ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hp ⟨hδ0, hδ1⟩ (-f)
  have heq : tvLowerExpectation p δ f =
      sInf ((fun q ↦ -∑ x : X, q x * (-f x)) '' tvBall p δ) := by
    rw [tvLowerExpectation_def, lowerExpectation_def]
    congr 2
    ext q
    simp [expectation_apply]
  have himg : ((fun q : X → ℝ ↦ -∑ x : X, q x * (-f x)) '' tvBall p δ) =
      Neg.neg '' ((fun q : X → ℝ ↦ ∑ x : X, q x * (-f x)) ''
        ProbabilityTheory.tvAmbiguitySet p δ) := by
    ext y
    simp
  rw [heq, himg, Set.image_neg_eq_neg, Real.sInf_neg, ← hgreat.csSup_eq]
  rfl

end TotalVariationDefs

section CutoffAndQTV

variable {X : Type*} [Fintype X] [Nonempty X]

private lemma sum_ite_val_zero {n : ℕ} [NeZero n] (c : ℝ) :
    ∑ i : Fin n, (if i.1 = 0 then c else 0) = c := by
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp
  · intro i _ hi
    have hiv : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hiv]
  · simp

private lemma exists_tail_sum_le (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∃ r : Fin (Fintype.card X),
      ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ := by
  let last : Fin (Fintype.card X) := ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨last, ?_⟩
  have hflt : (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ last < i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact Nat.le_sub_one_of_lt i.isLt
  rw [hflt, Finset.sum_empty]
  exact hδ0

/-- The smallest $0$-based index $r \in \mathrm{Fin}\,|\mathcal{X}|$ such that
$\sum_{i > r} p(e(i)) \le \delta$, where $e : \mathrm{Fin}\,|\mathcal{X}| \simeq \mathcal{X}$
enumerates $\mathcal{X}$. In $1$-based indexing, this corresponds to the smallest
$r \in \{1, \dots, n\}$ such that $\delta \ge \sum_{i = r + 1}^n p(x_i)$. -/
noncomputable def tvCutoffIndex (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) :
    Fin (Fintype.card X) := by
  classical
  exact if h : ∃ r : Fin (Fintype.card X),
      ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ then
    Finset.min'
      (Finset.univ.filter fun r : Fin (Fintype.card X) ↦
        ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ)
      (by
        obtain ⟨r, hr⟩ := h
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
  else ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Unfolding formula for `tvCutoffIndex`. -/
lemma tvCutoffIndex_def (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) :
    tvCutoffIndex p e δ =
      (by
        classical
        exact if h : ∃ r : Fin (Fintype.card X),
            ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ then
          Finset.min'
            (Finset.univ.filter fun r : Fin (Fintype.card X) ↦
              ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ)
            (by
              obtain ⟨r, hr⟩ := h
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
        else ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  rfl

/-- Defining tail-sum upper bound at `r = tvCutoffIndex p e δ` when `δ ≥ 0`. -/
lemma sum_gt_tvCutoffIndex_le (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∑ i : Fin (Fintype.card X) with tvCutoffIndex p e δ < i, p (e i) ≤ δ := by
  classical
  have hex := exists_tail_sum_le p e hδ0
  rw [tvCutoffIndex_def, dite_eq_left hex]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun r : Fin (Fintype.card X) ↦
      ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ)
    ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩)).2

/-- Minimality of `tvCutoffIndex p e δ`: for every $j < r$, the tail sum strictly above $j$
exceeds $\delta$. -/
lemma lt_sum_gt_of_lt_tvCutoffIndex (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) {δ : ℝ}
    (hδ0 : 0 ≤ δ) {j : Fin (Fintype.card X)} (hj : j < tvCutoffIndex p e δ) :
    δ < ∑ i : Fin (Fintype.card X) with j < i, p (e i) := by
  classical
  have hex := exists_tail_sum_le p e hδ0
  rw [tvCutoffIndex_def, dite_eq_left hex] at hj
  by_contra! hle
  have hmem : j ∈ Finset.univ.filter fun r : Fin (Fintype.card X) ↦
      ∑ i : Fin (Fintype.card X) with r < i, p (e i) ≤ δ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
  exact hj.not_ge (Finset.min'_le _ _ hmem)

/-- In the case $r > 0$ (i.e. $r > 1$ in $1$-based indexing), the inclusive tail sum
$\sum_{i \ge r} p(e(i))$ strictly exceeds $\delta$. -/
lemma lt_sum_ge_tvCutoffIndex (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hr : 0 < (tvCutoffIndex p e δ : ℕ)) :
    δ < ∑ i : Fin (Fintype.card X) with tvCutoffIndex p e δ ≤ i, p (e i) := by
  classical
  let r := tvCutoffIndex p e δ
  let prev : Fin (Fintype.card X) := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.isLt⟩
  have hprev_lt : prev < r := by
    simp only [Fin.lt_def, prev]
    omega
  have hflt : (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ r ≤ i) =
      (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ prev < i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, prev]
    omega
  rw [hflt]
  exact lt_sum_gt_of_lt_tvCutoffIndex p e hδ0 hprev_lt

/-- The extremal distribution $q_{\mathrm{TV}}$ relative to an enumeration
$e : \mathrm{Fin}\,|\mathcal{X}| \simeq \mathcal{X}$: when $r = 0$ (corresponding to $r = 1$ in
$1$-based indexing), it places mass $1$ on $e(0)$ and $0$ elsewhere; when $r > 0$, it assigns
$p(e(0)) + \delta$ at $0$, $p(e(i))$ for $0 < i < r$, $\sum_{j \ge r} p(e(j)) - \delta$ at $r$,
and $0$ for $i > r$. -/
noncomputable def qTV (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) (x : X) : ℝ :=
  if (tvCutoffIndex p e δ).1 = 0 then
    if (e.symm x).1 = 0 then 1 else 0
  else
    if (e.symm x).1 = 0 then p (e 0) + δ
    else if e.symm x < tvCutoffIndex p e δ then p (e (e.symm x))
    else if e.symm x = tvCutoffIndex p e δ then
      (∑ j : Fin (Fintype.card X) with tvCutoffIndex p e δ ≤ j, p (e j)) - δ
    else 0

/-- Unfolding formula for `qTV`. -/
lemma qTV_def (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) (x : X) :
    qTV p e δ x =
      (if (tvCutoffIndex p e δ).1 = 0 then
         if (e.symm x).1 = 0 then 1 else 0
       else
         if (e.symm x).1 = 0 then p (e 0) + δ
         else if e.symm x < tvCutoffIndex p e δ then p (e (e.symm x))
         else if e.symm x = tvCutoffIndex p e δ then
           (∑ j : Fin (Fintype.card X) with tvCutoffIndex p e δ ≤ j, p (e j)) - δ
         else 0) :=
  rfl

/-- Evaluation of `qTV` at `e i` in terms of `i : Fin (Fintype.card X)`. -/
lemma qTV_apply_equiv (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (i : Fin (Fintype.card X)) :
    qTV p e δ (e i) =
      if (tvCutoffIndex p e δ).1 = 0 then
        if i.1 = 0 then 1 else 0
      else
        if i.1 = 0 then p (e 0) + δ
        else if i < tvCutoffIndex p e δ then p (e i)
        else if i = tvCutoffIndex p e δ then
          (∑ j : Fin (Fintype.card X) with tvCutoffIndex p e δ ≤ j, p (e j)) - δ
        else 0 := by
  simp [qTV_def]

/-- When `tvCutoffIndex = 0` (`r = 1` in $1$-based indexing), `qTV` places all mass on `e 0`. -/
lemma qTV_apply_of_cutoff_eq_zero (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (hr : (tvCutoffIndex p e δ).1 = 0) (i : Fin (Fintype.card X)) :
    qTV p e δ (e i) = if i.1 = 0 then 1 else 0 := by
  rw [qTV_apply_equiv, ite_eq_left hr]

/-- When `0 < tvCutoffIndex` (`r > 1` in $1$-based indexing), `qTV` follows the piecewise
mass-moving formula for total-variation lower expectations. -/
lemma qTV_apply_of_cutoff_pos (p : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (hr : 0 < (tvCutoffIndex p e δ).1) (i : Fin (Fintype.card X)) :
    qTV p e δ (e i) =
      if i.1 = 0 then p (e 0) + δ
      else if i < tvCutoffIndex p e δ then p (e i)
      else if i = tvCutoffIndex p e δ then
        (∑ j : Fin (Fintype.card X) with tvCutoffIndex p e δ ≤ j, p (e j)) - δ
      else 0 := by
  rw [qTV_apply_equiv, ite_eq_right hr.ne']

/-- Membership of `qTV` in the total variation ball `tvBall p δ`. -/
theorem qTV_mem_tvBall {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (e : Fin (Fintype.card X) ≃ X) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    qTV p e δ ∈ tvBall p δ := by
  classical
  have hsum_pe : ∑ i : Fin (Fintype.card X), p (e i) = 1 := by
    rw [Equiv.sum_comp e p]
    exact hp.sum_eq_one
  let r := tvCutoffIndex p e δ
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · have htail : ∑ i : Fin (Fintype.card X) with (0 : ℕ) < i.1, p (e i) ≤ δ := by
      have h := sum_gt_tvCutoffIndex_le p e hδ0
      have hflt : (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ (0 : ℕ) < i.1) =
          (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ tvCutoffIndex p e δ < i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨fun hi ↦ by omega, fun hi ↦ by omega⟩
      rw [hflt]
      exact h
    have hq_prob : ProbabilityTheory.IsProbDist (qTV p e δ) := by
      refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
      · rw [← e.apply_symm_apply x, qTV_apply_of_cutoff_eq_zero p e δ hr0]
        split_ifs <;> norm_num
      · rw [← Equiv.sum_comp e (qTV p e δ)]
        simp_rw [qTV_apply_of_cutoff_eq_zero p e δ hr0]
        exact sum_ite_val_zero 1
    refine ⟨hq_prob, ?_⟩
    rw [ProbabilityTheory.finTvDist_eq_sum_max_sub hq_prob hp,
      ← Equiv.sum_comp e fun x ↦ max (qTV p e δ x - p x) 0]
    simp_rw [qTV_apply_of_cutoff_eq_zero p e δ hr0]
    have hterm : ∀ i : Fin (Fintype.card X),
        max ((if i.1 = 0 then (1 : ℝ) else 0) - p (e i)) 0 =
          if i.1 = 0 then 1 - p (e 0) else 0 := fun i ↦ by
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simp [max_eq_left (sub_nonneg.mpr (hp.le_one _))]
      · simp [hi, max_eq_right (neg_nonpos.mpr (hp.nonneg _))]
    simp_rw [hterm, sum_ite_val_zero]
    have hcomp : 1 - p (e 0) =
        ∑ i : Fin (Fintype.card X) with (0 : ℕ) < i.1, p (e i) := by
      have huniv : Finset.univ =
          insert (0 : Fin (Fintype.card X))
            (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ (0 : ℕ) < i.1) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr hpos
      have hnotmem : (0 : Fin (Fintype.card X)) ∉
          Finset.univ.filter fun i : Fin (Fintype.card X) ↦ (0 : ℕ) < i.1 := by
        simp
      have h0 := hsum_pe
      conv_lhs at h0 => rw [huniv, Finset.sum_insert hnotmem]
      linarith
    linarith
  · have hpos : ∀ i : Fin (Fintype.card X), 0 ≤ qTV p e δ (e i) := fun i ↦ by
      rw [qTV_apply_of_cutoff_pos p e δ hrpos]
      split_ifs
      · exact add_nonneg (hp.nonneg _) hδ0
      · exact hp.nonneg _
      · exact (sub_pos.mpr (lt_sum_ge_tvCutoffIndex p e hδ0 hrpos)).le
      · exact le_rfl
    have hr0_ne : r ≠ 0 := fun h ↦ hrpos.ne' (congrArg Fin.val h)
    have hsum_q : ∑ i : Fin (Fintype.card X), qTV p e δ (e i) = 1 := by
      have hdiff : ∀ i : Fin (Fintype.card X),
          qTV p e δ (e i) - p (e i) =
            (if i.1 = 0 then δ else 0) -
              (if i = r then δ - ∑ j : Fin (Fintype.card X) with r < j, p (e j)
               else if r < i then p (e i) else 0) := fun i ↦ by
        rw [qTV_apply_of_cutoff_pos p e δ hrpos]
        change (if i.1 = 0 then p (e 0) + δ else if i < r then p (e i)
          else if i = r then (∑ j : Fin (Fintype.card X) with r ≤ j, p (e j)) - δ
          else 0) - p (e i) = _
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          have hir : i ≠ r := fun h ↦ hr0_ne (hi_eq ▸ h).symm
          have hnotlt : ¬ r < i := fun h ↦ by
            have h' : r.1 < i.1 := h
            omega
          rw [ite_eq_left hi0, ite_eq_left hi0, ite_eq_right hir, ite_eq_right hnotlt, hi_eq,
            sub_zero, add_sub_cancel_left]
        · by_cases hilt : i < r
          · have hne : i ≠ r := hilt.ne
            have hnotgt : ¬ r < i := hilt.not_gt
            simp [hi0, hilt, hne, hnotgt]
          · by_cases hir : i = r
            · have hsplit :
                  (∑ j : Fin (Fintype.card X) with r ≤ j, p (e j)) =
                    p (e r) + ∑ j : Fin (Fintype.card X) with r < j, p (e j) := by
                have heq : (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ r ≤ j) =
                    insert r (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ r < j) := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  exact le_iff_eq_or_lt.trans (by tauto)
                rw [heq, Finset.sum_insert (by simp)]
              rw [hir, ite_eq_right (fun h ↦ hrpos.ne' h), ite_eq_right (lt_irrefl r),
                ite_eq_left rfl, ite_eq_left rfl, hsplit, ite_eq_right (fun h ↦ hrpos.ne' h)]
              ring
            · have hgt : r < i := lt_of_le_of_ne (not_lt.mp hilt) (Ne.symm hir)
              simp [hi0, hilt, hir, hgt]
      have hzero : ∑ i : Fin (Fintype.card X), (qTV p e δ (e i) - p (e i)) = 0 := by
        simp_rw [hdiff, Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin (Fintype.card X), (if i.1 = 0 then δ else 0) = δ :=
          sum_ite_val_zero δ
        have h2 :
            ∑ i : Fin (Fintype.card X),
              (if i = r then δ - ∑ j : Fin (Fintype.card X) with r < j, p (e j)
               else if r < i then p (e i) else 0) = δ := by
          have hsplit : ∀ i : Fin (Fintype.card X),
              (if i = r then δ - ∑ j : Fin (Fintype.card X) with r < j, p (e j)
               else if r < i then p (e i) else 0) =
                (if i = r then δ - ∑ j : Fin (Fintype.card X) with r < j, p (e j) else 0) +
                  (if r < i then p (e i) else 0) := fun i ↦ by
            by_cases hir : i = r
            · subst hir
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero]
            · rw [ite_eq_right hir, ite_eq_right hir, zero_add]
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            Finset.sum_ite, Finset.sum_const_zero, add_zero]
          simp only [ite_true]
          ring
        rw [h1, h2, sub_self]
      rw [Finset.sum_sub_distrib, hsum_pe, sub_eq_zero] at hzero
      exact hzero
    have hq_prob : ProbabilityTheory.IsProbDist (qTV p e δ) :=
      ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ by
        rw [← e.apply_symm_apply x]
        exact hpos (e.symm x), by rw [← Equiv.sum_comp e (qTV p e δ), hsum_q]⟩
    refine ⟨hq_prob, ?_⟩
    rw [ProbabilityTheory.finTvDist_eq_sum_max_sub hq_prob hp,
      ← Equiv.sum_comp e fun x ↦ max (qTV p e δ x - p x) 0]
    have hterm : ∀ i : Fin (Fintype.card X),
        max (qTV p e δ (e i) - p (e i)) 0 = if i.1 = 0 then δ else 0 := fun i ↦ by
      rw [qTV_apply_of_cutoff_pos p e δ hrpos]
      change max ((if i.1 = 0 then p (e 0) + δ else if i < r then p (e i)
        else if i = r then (∑ j : Fin (Fintype.card X) with r ≤ j, p (e j)) - δ
        else 0) - p (e i)) 0 = if i.1 = 0 then δ else 0
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [ite_eq_left hi0, ite_eq_left hi0, hi_eq, add_sub_cancel_left, max_eq_left hδ0]
      · by_cases hilt : i < r
        · simp [hi0, hilt]
        · by_cases hir : i = r
          · have hle : (∑ j : Fin (Fintype.card X) with r ≤ j, p (e j)) - δ - p (e r) ≤ 0 := by
              have hsplit :
                  (∑ j : Fin (Fintype.card X) with r ≤ j, p (e j)) =
                    p (e r) + ∑ j : Fin (Fintype.card X) with r < j, p (e j) := by
                have heq : (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ r ≤ j) =
                    insert r (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ r < j) := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  exact le_iff_eq_or_lt.trans (by tauto)
                rw [heq, Finset.sum_insert (by simp)]
              have htail := sum_gt_tvCutoffIndex_le p e hδ0
              linarith
            rw [hir, ite_eq_right (fun h ↦ hrpos.ne' h), ite_eq_right (lt_irrefl r),
              ite_eq_left rfl, ite_eq_right (fun h ↦ hrpos.ne' h), max_eq_right hle]
          · simp [hi0, hilt, hir, max_eq_right (neg_nonpos.mpr (hp.nonneg _))]
    simp_rw [hterm]
    exact (sum_ite_val_zero δ).le

end CutoffAndQTV

section TheoremTV

variable {X : Type*} [Fintype X] [Nonempty X]

/-- **Closed-form total-variation lower expectation:**
Given any finite nonempty space $\mathcal{X}$, probability distribution $p$ on $\mathcal{X}$,
cost function $f : \mathcal{X} \to \mathbb{R}$, sorting equivalence
$e : \mathrm{Fin}\,|\mathcal{X}| \simeq \mathcal{X}$ with $f \circ e$ monotone, and radius
$\delta \ge 0$, the total-variation lower expectation equals the expectation under
$q_{\mathrm{TV}}$:
$\underline{E}^{\mathrm{TV}}_{p,\delta}(f) = E_{q_{\mathrm{TV}}}(f)$. -/
theorem lowerExpectation_tv_eq_expectation_qTV {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (he : Monotone (f ∘ e))
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    tvLowerExpectation p δ f = expectation (qTV p e δ) f := by
  classical
  have hmem : qTV p e δ ∈ tvBall p δ := qTV_mem_tvBall hp e hδ0
  have hmem_le : ∀ q ∈ tvBall p δ, ProbabilityTheory.IsProbDist q := fun _ hq ↦ hq.1
  refine lowerExpectation_eq_expectation_of_isMinOn hmem_le hmem f fun q hq ↦ ?_
  change expectation (qTV p e δ) f ≤ expectation q f
  let r := tvCutoffIndex p e δ
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · have hqtv_exp : expectation (qTV p e δ) f = f (e 0) := by
      rw [expectation_eq_sum_comp e]
      simp_rw [qTV_apply_of_cutoff_eq_zero p e δ hr0, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (0 : Fin (Fintype.card X))]
      · simp
      · intro i _ hi
        have hiv : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hiv]
      · simp
    have hmin_f : f (e 0) ≤ Finset.univ.inf' Finset.univ_nonempty f := by
      refine Finset.le_inf' Finset.univ_nonempty f fun x _ ↦ ?_
      rw [← e.apply_symm_apply x]
      exact he (Fin.zero_le (e.symm x))
    exact hqtv_exp.trans_le (hmin_f.trans (inf'_le_expectation hq.1 f))
  · rw [expectation_eq_sum_comp e (qTV p e δ) f, expectation_eq_sum_comp e q f,
      ← sub_nonneg, ← Finset.sum_sub_distrib]
    have hdiff :
        ∑ i : Fin (Fintype.card X), (q (e i) * f (e i) - qTV p e δ (e i) * f (e i)) =
          ∑ i : Fin (Fintype.card X), (q (e i) - qTV p e δ (e i)) * f (e i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdiff]
    refine abel_sum_nonneg ?_ ?_ he
    · rw [Finset.sum_sub_distrib, Equiv.sum_comp e q, hq.1.sum_eq_one,
        Equiv.sum_comp e (qTV p e δ), hmem.1.sum_eq_one, sub_self]
    · intro k
      rw [Finset.sum_sub_distrib, sub_nonpos]
      by_cases hklt : k < r
      · have hsum_qtv_pref :
            ∑ j : Fin (Fintype.card X) with j ≤ k, qTV p e δ (e j) =
              (∑ j : Fin (Fintype.card X) with j ≤ k, p (e j)) + δ := by
          have hpt : ∀ j : Fin (Fintype.card X), j ≤ k →
              qTV p e δ (e j) = p (e j) + (if j.1 = 0 then δ else 0) := fun j hjk ↦ by
            have hjlt : j < r := hjk.trans_lt hklt
            rw [qTV_apply_of_cutoff_pos p e δ hrpos]
            change (if j.1 = 0 then p (e 0) + δ else if j < r then p (e j)
              else if j = r then (∑ l : Fin (Fintype.card X) with r ≤ l, p (e l)) - δ
              else 0) = p (e j) + if j.1 = 0 then δ else 0
            by_cases hj0 : j.1 = 0
            · have hj_eq : j = 0 := Fin.ext hj0
              rw [ite_eq_left hj0, ite_eq_left hj0, hj_eq]
            · rw [ite_eq_right hj0, ite_eq_left hjlt, ite_eq_right hj0, add_zero]
          calc
            ∑ j : Fin (Fintype.card X) with j ≤ k, qTV p e δ (e j)
              = ∑ j : Fin (Fintype.card X) with j ≤ k,
                  (p (e j) + if j.1 = 0 then δ else 0) :=
                    Finset.sum_congr rfl fun j hj ↦ hpt j (Finset.mem_filter.mp hj).2
            _ = (∑ j : Fin (Fintype.card X) with j ≤ k, p (e j)) +
                  ∑ j : Fin (Fintype.card X) with j ≤ k, (if j.1 = 0 then δ else 0) :=
                    Finset.sum_add_distrib
            _ = (∑ j : Fin (Fintype.card X) with j ≤ k, p (e j)) + δ := by
                  have h0_mem : (0 : Fin (Fintype.card X)) ∈
                      Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ k :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.zero_le k⟩
                  have hsum_d :
                      (∑ j : Fin (Fintype.card X) with j ≤ k, (if j.1 = 0 then δ else 0)) = δ := by
                    rw [Finset.sum_eq_single (0 : Fin (Fintype.card X))]
                    · simp
                    · intro j _ hj
                      have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
                      simp [hjv]
                    · intro hbad
                      exact absurd h0_mem hbad
                  rw [hsum_d]
        rw [hsum_qtv_pref]
        have htv : ∑ j : Fin (Fintype.card X) with j ≤ k, (q (e j) - p (e j)) ≤
            ProbabilityTheory.finTvDist q p := by
          have h1 := ProbabilityTheory.finTvDist_eq_sum_max_sub hq.1 hp
          rw [h1, ← Equiv.sum_comp e fun x ↦ max (q x - p x) 0]
          calc
            ∑ j : Fin (Fintype.card X) with j ≤ k, (q (e j) - p (e j))
              ≤ ∑ j : Fin (Fintype.card X) with j ≤ k, max (q (e j) - p (e j)) 0 :=
                  Finset.sum_le_sum fun j _ ↦ le_max_left _ _
            _ ≤ ∑ j : Fin (Fintype.card X), max (q (e j) - p (e j)) 0 :=
                  Finset.sum_le_univ_sum_of_nonneg fun j ↦ le_max_right _ _
        have htv' : ∑ j : Fin (Fintype.card X) with j ≤ k, q (e j) -
            ∑ j : Fin (Fintype.card X) with j ≤ k, p (e j) ≤ δ := by
          rw [← Finset.sum_sub_distrib]
          exact htv.trans hq.2
        linarith
      · have hrk : r ≤ k := not_lt.mp hklt
        have hsum_qtv_pref :
            ∑ j : Fin (Fintype.card X) with j ≤ k, qTV p e δ (e j) = 1 := by
          have huniv :
              (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ k) ∪
                (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ k < j) = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact le_or_gt j k
          have hdisj :
              Disjoint (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ k)
                (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ k < j) := by
            rw [Finset.disjoint_filter]
            intro j _ h1 h2
            exact h1.not_gt h2
          have htail0 : ∑ j : Fin (Fintype.card X) with k < j, qTV p e δ (e j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hkj : k < j := (Finset.mem_filter.mp hj).2
            have hrj : r < j := hrk.trans_lt hkj
            rw [qTV_apply_of_cutoff_pos p e δ hrpos]
            change (if j.1 = 0 then p (e 0) + δ else if j < r then p (e j)
              else if j = r then (∑ l : Fin (Fintype.card X) with r ≤ l, p (e l)) - δ
              else 0) = 0
            have hj0 : j.1 ≠ 0 := by
              have hlt' : r.1 < j.1 := hrj
              omega
            rw [ite_eq_right hj0, ite_eq_right hrj.not_gt, ite_eq_right hrj.ne']
          have htot : ∑ j : Fin (Fintype.card X), qTV p e δ (e j) = 1 := by
            rw [Equiv.sum_comp e (qTV p e δ)]
            exact hmem.1.sum_eq_one
          have hsum_split :
              (∑ j : Fin (Fintype.card X) with j ≤ k, qTV p e δ (e j)) +
                ∑ j : Fin (Fintype.card X) with k < j, qTV p e δ (e j) =
                  ∑ j : Fin (Fintype.card X), qTV p e δ (e j) := by
            rw [← Finset.sum_union hdisj, huniv]
          linarith
        rw [hsum_qtv_pref, ← hq.1.sum_eq_one, ← Equiv.sum_comp e q]
        exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ hq.1.nonneg (e j)

/-- Specialization of `lowerExpectation_tv_eq_expectation_qTV` using the canonical sorting
equivalence `sortedEquiv f`. -/
theorem lowerExpectation_tv_eq_expectation_qTV_sorted {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (f : X → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    tvLowerExpectation p δ f = expectation (qTV p (sortedEquiv f) δ) f :=
  lowerExpectation_tv_eq_expectation_qTV hp f (sortedEquiv f) (monotone_comp_sortedEquiv f) hδ0

end TheoremTV

section WitnessesTV

/-- Concrete three-state non-vacuity witness on `Fin 3` (`r > 0` branch): for
$p = (1/2, 1/3, 1/6)$, $f = (1, 2, 5)$, and $\delta = 1/4$, the cutoff index is $r = 1$
($2$ in $1$-based indexing), $q_{\mathrm{TV}} = (3/4, 1/4, 0)$, and
$\underline{E}^{\mathrm{TV}}_{p,\delta}(f) = 5/4$. -/
theorem tvBall_witness_fin3 :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let f : Fin 3 → ℝ := ![1, 2, 5]
    let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    ProbabilityTheory.IsProbDist p ∧
      Monotone (f ∘ e) ∧
      tvCutoffIndex p e (1 / 4) = 1 ∧
      tvLowerExpectation p (1 / 4) f = 5 / 4 := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let f : Fin 3 → ℝ := ![1, 2, 5]
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [p]
    · simp [Fin.sum_univ_three, p]
      norm_num
  have hf : Monotone (f ∘ e) := by
    intro i j hij
    have he0 : e ⟨0, by decide⟩ = 0 := by decide
    have he1 : e ⟨1, by decide⟩ = 1 := by decide
    have he2 : e ⟨2, by decide⟩ = 2 := by decide
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change f (e ⟨0, by decide⟩) ≤ f (e ⟨1, by decide⟩)
      rw [he0, he1]; norm_num [f]
    · change f (e ⟨0, by decide⟩) ≤ f (e ⟨2, by decide⟩)
      rw [he0, he2]; norm_num [f]
    · exact absurd hij (by decide)
    · exact le_rfl
    · change f (e ⟨1, by decide⟩) ≤ f (e ⟨2, by decide⟩)
      rw [he1, he2]; norm_num [f]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hr : tvCutoffIndex p e (1 / 4) = 1 := by
    classical
    have hex : ∃ r : Fin (Fintype.card (Fin 3)),
        ∑ i : Fin (Fintype.card (Fin 3)) with r < i, p (e i) ≤ 1 / 4 :=
      ⟨1, by
        have hflt :
            (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ (1 : Fin _) < i) =
              {2} := by
          ext i
          fin_cases i <;> decide
        rw [hflt, Finset.sum_singleton]
        have he2 : e 2 = 2 := by decide
        rw [he2]
        norm_num [p]⟩
    rw [tvCutoffIndex_def, dite_eq_left hex]
    refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hflt :
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ (1 : Fin _) < i) = {2} := by
        ext i
        fin_cases i <;> decide
      rw [hflt, Finset.sum_singleton]
      have he2 : e 2 = 2 := by decide
      rw [he2]
      norm_num [p]
    · refine Finset.le_min' _ _ _ fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      fin_cases j
      · have hflt :
            (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ (0 : Fin _) < i) =
              {1, 2} := by
          ext i
          fin_cases i <;> decide
        have hsum :
            ∑ i : Fin (Fintype.card (Fin 3)) with (0 : Fin _) < i, p (e i) = 1 / 2 := by
          rw [hflt, Finset.sum_pair (by decide)]
          have he1 : e 1 = 1 := by decide
          have he2 : e 2 = 2 := by decide
          rw [he1, he2]
          norm_num [p]
        have hle : ∑ i : Fin (Fintype.card (Fin 3)) with (0 : Fin _) < i, p (e i) ≤ 1 / 4 :=
          hj.2
        linarith
      · exact le_rfl
      · decide
  have hval : tvLowerExpectation p (1 / 4) f = 5 / 4 := by
    have hthm := lowerExpectation_tv_eq_expectation_qTV hp f e hf
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [hthm, expectation_apply, Fin.sum_univ_three]
    have h0 : qTV p e (1 / 4) 0 = 3 / 4 := by
      have he0 : e 0 = 0 := by decide
      rw [← he0, qTV_apply_equiv, hr]
      have hr0_ne : ((1 : Fin (Fintype.card (Fin 3))).1 ≠ 0) := by decide
      have h0_eq : ((0 : Fin (Fintype.card (Fin 3))).1 = 0) := rfl
      rw [ite_eq_right hr0_ne, ite_eq_left h0_eq, he0]
      norm_num [p]
    have h1 : qTV p e (1 / 4) 1 = 1 / 4 := by
      have he1 : e 1 = 1 := by decide
      rw [← he1, qTV_apply_equiv, hr]
      have hflt :
          (Finset.univ.filter fun j : Fin (Fintype.card (Fin 3)) ↦ (1 : Fin _) ≤ j) =
            {1, 2} := by
        ext j
        fin_cases j <;> decide
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl, hflt, Finset.sum_pair (by decide)]
      have he2 : e 2 = 2 := by decide
      rw [he1, he2]
      norm_num [p]
    have h2 : qTV p e (1 / 4) 2 = 0 := by
      have he2 : e 2 = 2 := by decide
      rw [← he2, qTV_apply_equiv, hr]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide)]
    rw [h0, h1, h2]
    norm_num [f]
  exact ⟨hp, hf, hr, hval⟩

/-- Concrete three-state witness on `Fin 3` for the boundary branch `r = 0` (`1` in $1$-based
indexing): for $p = (1/2, 1/3, 1/6)$, $f = (1, 2, 5)$, and $\delta = 2/3$, all non-minimal mass
moves onto the minimizer so `tvCutoffIndex = 0` and `tvLowerExpectation = 1`. -/
theorem tvBall_witness_cutoff_zero_fin3 :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let f : Fin 3 → ℝ := ![1, 2, 5]
    let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    tvCutoffIndex p e (2 / 3) = 0 ∧ tvLowerExpectation p (2 / 3) f = 1 := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let f : Fin 3 → ℝ := ![1, 2, 5]
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [p]
    · simp [Fin.sum_univ_three, p]
      norm_num
  have hf : Monotone (f ∘ e) := by
    intro i j hij
    have he0 : e ⟨0, by decide⟩ = 0 := by decide
    have he1 : e ⟨1, by decide⟩ = 1 := by decide
    have he2 : e ⟨2, by decide⟩ = 2 := by decide
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change f (e ⟨0, by decide⟩) ≤ f (e ⟨1, by decide⟩)
      rw [he0, he1]; norm_num [f]
    · change f (e ⟨0, by decide⟩) ≤ f (e ⟨2, by decide⟩)
      rw [he0, he2]; norm_num [f]
    · exact absurd hij (by decide)
    · exact le_rfl
    · change f (e ⟨1, by decide⟩) ≤ f (e ⟨2, by decide⟩)
      rw [he1, he2]; norm_num [f]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hr : tvCutoffIndex p e (2 / 3) = 0 := by
    classical
    have hex : ∃ r : Fin (Fintype.card (Fin 3)),
        ∑ i : Fin (Fintype.card (Fin 3)) with r < i, p (e i) ≤ 2 / 3 :=
      ⟨0, by
        have hflt :
            (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ (0 : Fin _) < i) =
              {1, 2} := by
          ext i
          fin_cases i <;> decide
        rw [hflt, Finset.sum_pair (by decide)]
        have he1 : e 1 = 1 := by decide
        have he2 : e 2 = 2 := by decide
        rw [he1, he2]
        norm_num [p]⟩
    rw [tvCutoffIndex_def, dite_eq_left hex]
    refine le_antisymm ?_ (Fin.zero_le _)
    have h0_mem : (0 : Fin (Fintype.card (Fin 3))) ∈
        Finset.univ.filter fun r : Fin (Fintype.card (Fin 3)) ↦
          ∑ i : Fin (Fintype.card (Fin 3)) with r < i, p (e i) ≤ 2 / 3 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hflt :
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ (0 : Fin _) < i) =
            {1, 2} := by
        ext i
        fin_cases i <;> decide
      rw [hflt, Finset.sum_pair (by decide)]
      have he1 : e 1 = 1 := by decide
      have he2 : e 2 = 2 := by decide
      rw [he1, he2]
      norm_num [p]
    exact Finset.min'_le _ _ h0_mem
  refine ⟨hr, ?_⟩
  have hthm := lowerExpectation_tv_eq_expectation_qTV hp f e hf
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [hthm, expectation_apply, Fin.sum_univ_three]
  have hr0 : (tvCutoffIndex p e (2 / 3)).1 = 0 := congrArg Fin.val hr
  have h0 : qTV p e (2 / 3) 0 = 1 := by
    have he0 : e 0 = 0 := by decide
    rw [← he0, qTV_apply_of_cutoff_eq_zero p e (2 / 3) hr0, ite_eq_left (by decide)]
  have h1 : qTV p e (2 / 3) 1 = 0 := by
    have he1 : e 1 = 1 := by decide
    rw [← he1, qTV_apply_of_cutoff_eq_zero p e (2 / 3) hr0, ite_eq_right (by decide)]
  have h2 : qTV p e (2 / 3) 2 = 0 := by
    have he2 : e 2 = 2 := by decide
    rw [← he2, qTV_apply_of_cutoff_eq_zero p e (2 / 3) hr0, ite_eq_right (by decide)]
  rw [h0, h1, h2]
  norm_num [f]

end WitnessesTV

end Papers.arxiv_2605_30091
