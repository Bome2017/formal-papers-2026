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

public import Papers.arxiv_2605_30091.ChiSqFoundations

/-!
# Closed-Form Lower Expectations for Chi-Squared Divergence Balls

This module completes Section 4 and Appendix B of Jasper De Bock,
*"Computing lower expectations with respect to total variation distance and chi-squared divergence
balls"* (`arXiv:2605.30091`).

Specifically, we define the cutoff index $r = \mathrm{chiSqCutoffIndex}\,p\,f\,e\,\delta$, prove
the mass-transfer perturbation lemma (`lemma_movemasschi2`) and maximal-support minimizer lemma
(`lemma_maxsupportchi2`), establish the general closed-form lower expectation theorem
(`lowerExpectation_chiSq_eq`, Theorem 2), derive the closed-form specializations for
$|\mathcal{X}| = 3$ (`lowerExpectation_chiSq_card_three`, Eq. (3)) and $|\mathcal{X}| = 2$
(`lowerExpectation_chiSq_card_two`, Eq. (4)), and provide concrete non-degenerate finite
witnesses on `Fin 2`, `Fin 3`, and `Fin 4`.

## Main declarations

- `Papers.arxiv_2605_30091.chiSqCutoffIndex`: largest $0$-based index $r \ge \ell$ with
  $(\delta : \mathrm{WithTop}\,\mathbb{R}) < \delta_r$.
- `Papers.arxiv_2605_30091.lemma_movemasschi2`: mass-transfer perturbation lemma (Lemma 3).
- `Papers.arxiv_2605_30091.lemma_maxsupportchi2`: maximal-support minimizer lemma (Lemma 4).
- `Papers.arxiv_2605_30091.lowerExpectation_chiSq_eq`: closed-form formula for
  $\underline{E}^{\chi^2}_{p, \delta}(f)$ (Theorem 2).
- `Papers.arxiv_2605_30091.lowerExpectation_chiSq_card_three`: $|\mathcal{X}| = 3$ case
  distinction (Eq. (3)).
- `Papers.arxiv_2605_30091.lowerExpectation_chiSq_card_two`: $|\mathcal{X}| = 2$ case
  distinction (Eq. (4)).
- `Papers.arxiv_2605_30091.chiSqBall_witness_fin2`,
  `Papers.arxiv_2605_30091.chiSqBall_witness_fin3_tied`,
  `Papers.arxiv_2605_30091.chiSqBall_witness_fin4`: concrete finite-state witnesses.

## Source correspondence

Corresponds to Section 4 and Appendix B of `lowerexpectations.tex`
(`arXiv:2605.30091`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_30091

section ChiSqCutoff

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The largest $0$-based index $r \in \mathrm{Fin}\,|\mathcal{X}|$ (automatically satisfying
$\ell \le r$ since $\delta_\ell = +\infty > \delta$) such that
$(\delta : \mathrm{WithTop}\,\mathbb{R}) < \delta_r = \mathrm{chiSqCritRadius}\,p\,f\,e\,r$. -/
noncomputable def chiSqCutoffIndex (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) :
    Fin (Fintype.card X) := by
  classical
  exact if h : ∃ r : Fin (Fintype.card X), (δ : WithTop ℝ) < chiSqCritRadius p f e r then
    Finset.max'
      (Finset.univ.filter fun r : Fin (Fintype.card X) ↦
        (δ : WithTop ℝ) < chiSqCritRadius p f e r)
      (by
        obtain ⟨r, hr⟩ := h
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
  else ⟨0, Fintype.card_pos⟩

/-- Unfolding formula for `chiSqCutoffIndex`. -/
lemma chiSqCutoffIndex_def (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) :
    chiSqCutoffIndex p f e δ =
      (by
        classical
        exact if h : ∃ r : Fin (Fintype.card X),
            (δ : WithTop ℝ) < chiSqCritRadius p f e r then
          Finset.max'
            (Finset.univ.filter fun r : Fin (Fintype.card X) ↦
              (δ : WithTop ℝ) < chiSqCritRadius p f e r)
            (by
              obtain ⟨r, hr⟩ := h
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
        else ⟨0, Fintype.card_pos⟩) :=
  rfl

private lemma exists_lt_chiSqCritRadius (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) :
    ∃ r : Fin (Fintype.card X), (δ : WithTop ℝ) < chiSqCritRadius p f e r :=
  ⟨minSetEndIndex f e, by
    rw [chiSqCritRadius_of_le p f e le_rfl]
    exact WithTop.coe_lt_top δ⟩

/-- Ordering and critical-radius bounds for `r = chiSqCutoffIndex p f e δ`: we always have
`minSetEndIndex f e ≤ r`, `(δ : WithTop ℝ) < chiSqCritRadius p f e r`, and for every `k > r`,
`chiSqCritRadius p f e k ≤ (δ : WithTop ℝ)`. -/
lemma chiSqCutoffIndex_spec (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ) :
    let r := chiSqCutoffIndex p f e δ
    minSetEndIndex f e ≤ r ∧
      (δ : WithTop ℝ) < chiSqCritRadius p f e r ∧
      (∀ k : Fin (Fintype.card X), r < k → chiSqCritRadius p f e k ≤ (δ : WithTop ℝ)) := by
  classical
  have hex := exists_lt_chiSqCritRadius p f e δ
  let s := Finset.univ.filter fun r : Fin (Fintype.card X) ↦
    (δ : WithTop ℝ) < chiSqCritRadius p f e r
  have hne : s.Nonempty :=
    ⟨minSetEndIndex f e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [chiSqCritRadius_of_le p f e le_rfl]
      exact WithTop.coe_lt_top δ⟩⟩
  have hdef : chiSqCutoffIndex p f e δ = Finset.max' s hne := by
    rw [chiSqCutoffIndex_def, dite_eq_left hex]
  have hmem_l : minSetEndIndex f e ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [chiSqCritRadius_of_le p f e le_rfl]
      exact WithTop.coe_lt_top δ⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hdef]
    exact Finset.le_max' s _ hmem_l
  · rw [hdef]
    exact (Finset.mem_filter.mp (Finset.max'_mem s hne)).2
  · intro k hk
    by_contra! hgt
    have hkm : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
    have hle : k ≤ chiSqCutoffIndex p f e δ := by
      rw [hdef]
      exact Finset.le_max' s k hkm
    exact hk.not_ge hle

/-- Unique characterization of `chiSqCutoffIndex p f e δ`: an index `k ≥ minSetEndIndex f e`
equals `chiSqCutoffIndex p f e δ` iff `(δ : WithTop ℝ) < δ_k` and every `j > k` satisfies
`δ_j ≤ (δ : WithTop ℝ)`. -/
lemma chiSqCutoffIndex_eq_iff (p f : X → ℝ) (e : Fin (Fintype.card X) ≃ X) (δ : ℝ)
    (k : Fin (Fintype.card X)) :
    k = chiSqCutoffIndex p f e δ ↔
      (δ : WithTop ℝ) < chiSqCritRadius p f e k ∧
        ∀ j : Fin (Fintype.card X), k < j → chiSqCritRadius p f e j ≤ (δ : WithTop ℝ) := by
  have hspec := chiSqCutoffIndex_spec p f e δ
  constructor
  · rintro rfl
    exact ⟨hspec.2.1, hspec.2.2⟩
  · rintro ⟨hk_lt, hk_ge⟩
    rcases lt_trichotomy k (chiSqCutoffIndex p f e δ) with hlt | rfl | hgt
    · exact absurd hspec.2.1 (not_lt_of_ge (hk_ge _ hlt))
    · rfl
    · exact absurd hk_lt (not_lt_of_ge (hspec.2.2 _ hgt))

end ChiSqCutoff

section LemmaThreeAndFour

variable {X : Type*} [Fintype X]

/-- **Mass-transfer perturbation lemma for chi-squared balls:**
Given $q \in B_{\chi^2}(p, \delta)$ with $p$ strictly positive, and indices $i, j$ such that
$q(e(i)) = 0$ and $q(e(j)) > 0$, there exists $\varepsilon \in (0, q(e(j)))$ such that the mass
transfer $q'$ moving $\varepsilon$ from $e(j)$ to $e(i)$ remains in $B_{\chi^2}(p, \delta)$ and has
expectation $E_{q'}(f) = E_q(f) + \varepsilon (f(e(i)) - f(e(j)))$. -/
theorem lemma_movemasschi2 {p q : X → ℝ} (hp_pos : ∀ x, 0 < p x) {δ : ℝ}
    (hq : q ∈ chiSqBall p δ) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    {i j : Fin (Fintype.card X)} (hqi : q (e i) = 0) (hqj : 0 < q (e j)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < q (e j) ∧
      let q' : X → ℝ := by
        classical
        exact fun x ↦ if x = e i then ε else if x = e j then q (e j) - ε else q x
      q' ∈ chiSqBall p δ ∧ expectation q' f = expectation q f + ε * (f (e i) - f (e j)) := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    linarith
  have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
  let c : ℝ := 1 / p (e i) + 1 / p (e j)
  have hc_pos : 0 < c := add_pos (one_div_pos.mpr (hp_pos (e i))) (one_div_pos.mpr (hp_pos (e j)))
  let b : ℝ := 2 * (q (e j) / p (e j))
  have hb_pos : 0 < b := mul_pos two_pos (div_pos hqj (hp_pos (e j)))
  let ε : ℝ := min (q (e j) / 2) (b / (2 * c))
  have hε_pos : 0 < ε := lt_min (half_pos hqj) (div_pos hb_pos (mul_pos two_pos hc_pos))
  have hε_lt : ε < q (e j) := (min_le_left _ _).trans_lt (half_lt_self hqj)
  have hε_lt_bc : ε < b / c := by
    refine (min_le_right _ _).trans_lt ?_
    have hpos : 0 < b / c := div_pos hb_pos hc_pos
    calc
      b / (2 * c) = (b / c) / 2 := by rw [div_div, mul_comm c 2]
      _ < b / c := half_lt_self hpos
  let q' : X → ℝ := fun x ↦ if x = e i then ε else if x = e j then q (e j) - ε else q x
  refine ⟨ε, hε_pos, hε_lt, ?_, ?_⟩
  · have hq'_nn : ∀ x : X, 0 ≤ q' x := fun x ↦ by
      dsimp only [q']
      split_ifs
      · exact hε_pos.le
      · exact (sub_pos.mpr hε_lt).le
      · exact hq.1.nonneg x
    have hq'_pt : ∀ x : X,
        q' x = q x + (if x = e i then ε else 0) - (if x = e j then ε else 0) := fun x ↦ by
      dsimp only [q']
      by_cases hxi : x = e i
      · subst hxi
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right heij, hqi, zero_add, sub_zero]
      · by_cases hxj : x = e j
        · subst hxj
          rw [ite_eq_right hxi, ite_eq_left rfl, ite_eq_right hxi, ite_eq_left rfl, add_zero]
        · rw [ite_eq_right hxi, ite_eq_right hxj, ite_eq_right hxi, ite_eq_right hxj,
            add_zero, sub_zero]
    have hq'_sum : ∑ x : X, q' x = 1 := by
      simp_rw [hq'_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hq.1.sum_eq_one]
      ring
    have hq'_prob : ProbabilityTheory.IsProbDist q' := ⟨hq'_nn, hq'_sum⟩
    have hdiff_chi :
        finChiSqDiv q' p =
          finChiSqDiv q p + ε * (ε * c - b) := by
      have hterm : ∀ x : X,
          (q' x - p x) ^ 2 / p x - (q x - p x) ^ 2 / p x =
            if x = e i then (ε ^ 2 - 2 * ε * p (e i)) / p (e i)
            else if x = e j then (ε ^ 2 - 2 * ε * (q (e j) - p (e j))) / p (e j)
            else 0 := fun x ↦ by
        dsimp only [q']
        by_cases hxi : x = e i
        · subst hxi
          rw [ite_eq_left rfl, ite_eq_left rfl, hqi]
          ring
        · by_cases hxj : x = e j
          · subst hxj
            rw [ite_eq_right hxi, ite_eq_left rfl, ite_eq_right hxi, ite_eq_left rfl]
            ring
          · rw [ite_eq_right hxi, ite_eq_right hxj, ite_eq_right hxi, ite_eq_right hxj, sub_self]
      have hsum_diff :
          finChiSqDiv q' p - finChiSqDiv q p =
            (ε ^ 2 - 2 * ε * p (e i)) / p (e i) +
              (ε ^ 2 - 2 * ε * (q (e j) - p (e j))) / p (e j) := by
        rw [finChiSqDiv_apply, finChiSqDiv_apply, ← Finset.sum_sub_distrib]
        simp_rw [hterm]
        have hsplit : ∀ x : X,
            (if x = e i then (ε ^ 2 - 2 * ε * p (e i)) / p (e i)
             else if x = e j then (ε ^ 2 - 2 * ε * (q (e j) - p (e j))) / p (e j)
             else 0) =
              (if x = e i then (ε ^ 2 - 2 * ε * p (e i)) / p (e i) else 0) +
                (if x = e j then (ε ^ 2 - 2 * ε * (q (e j) - p (e j))) / p (e j) else 0) :=
          fun x ↦ by
            by_cases hxi : x = e i
            · subst hxi
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right heij, add_zero]
            · rw [ite_eq_right hxi, ite_eq_right hxi, zero_add]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hpi : p (e i) ≠ 0 := (hp_pos (e i)).ne'
      have hpj : p (e j) ≠ 0 := (hp_pos (e j)).ne'
      have halg :
          (ε ^ 2 - 2 * ε * p (e i)) / p (e i) +
              (ε ^ 2 - 2 * ε * (q (e j) - p (e j))) / p (e j) =
            ε * (ε * c - b) := by
        dsimp only [c, b]
        field_simp [hpi, hpj]
        ring
      linarith
    have hterm_neg : ε * (ε * c - b) < 0 := by
      have hcb : ε * c - b < 0 := by
        rw [sub_neg, ← lt_div_iff₀ hc_pos]
        exact hε_lt_bc
      exact mul_neg_of_pos_of_neg hε_pos hcb
    refine ⟨hq'_prob, ?_⟩
    change finChiSqDiv q' p ≤ δ
    linarith [hq.2]
  · have hq'_pt : ∀ x : X,
        q' x * f x = q x * f x + (if x = e i then ε * f (e i) else 0) -
          (if x = e j then ε * f (e j) else 0) := fun x ↦ by
      dsimp only [q']
      by_cases hxi : x = e i
      · subst hxi
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right heij, hqi, zero_mul, zero_add, sub_zero]
      · by_cases hxj : x = e j
        · subst hxj
          rw [ite_eq_right hxi, ite_eq_left rfl, ite_eq_right hxi, ite_eq_left rfl, add_zero]
          ring
        · rw [ite_eq_right hxi, ite_eq_right hxj, ite_eq_right hxi, ite_eq_right hxj,
            add_zero, sub_zero]
    change expectation q' f = expectation q f + ε * (f (e i) - f (e j))
    rw [expectation_apply, expectation_apply]
    simp_rw [hq'_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring

/-- **Maximal-support minimizer on chi-squared balls:**
Given strictly positive $p$, $\delta \ge 0$, and $f$ with monotone sorting equivalence $e$, there
exist $q^* \in B_{\chi^2}(p, \delta)$ and an index $k^* \ge \ell = \mathrm{minSetEndIndex}\,f\,e$
such that $q^*(e(i)) > 0$ for all $i \le k^*$, $q^*(e(i)) = 0$ for all $i > k^*$, and
$E_{q^*}(f) = \underline{E}^{\chi^2}_{p, \delta}(f)$. -/
theorem lemma_maxsupportchi2 [Nonempty X] {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∃ qstar ∈ chiSqBall p δ, ∃ kstar : Fin (Fintype.card X),
      minSetEndIndex f e ≤ kstar ∧
      (∀ i : Fin (Fintype.card X), i ≤ kstar → 0 < qstar (e i)) ∧
      (∀ i : Fin (Fintype.card X), kstar < i → qstar (e i) = 0) ∧
      expectation qstar f = chiSqLowerExpectation p δ f := by
  classical
  let supportCard : (X → ℝ) → ℕ := fun q ↦
    (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ 0 < q (e i)).card
  have hcard_bdd : ∀ q : X → ℝ, supportCard q ≤ Fintype.card X := fun q ↦ by
    dsimp only [supportCard]
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card X)))
      (fun i ↦ 0 < q (e i))
    simpa only [Finset.card_univ, Fintype.card_fin] using hle
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
    exists_isMinOn_expectation_of_isCompact (isCompact_chiSqBall p δ)
      (chiSqBall_nonempty hp hδ0) f
  have hM_prob : ∀ q ∈ chiSqBall p δ, ProbabilityTheory.IsProbDist q := fun _ hq ↦ hq.1
  have hq₀_val : expectation q₀ f = chiSqLowerExpectation p δ f :=
    (lowerExpectation_eq_expectation_of_isMinOn hM_prob hq₀_mem f hq₀_min).symm
  let S : Finset ℕ := (Finset.range (Fintype.card X + 1)).filter fun c ↦
    ∃ q ∈ chiSqBall p δ, expectation q f = chiSqLowerExpectation p δ f ∧ supportCard q = c
  have hS_ne : S.Nonempty :=
    ⟨supportCard q₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_bdd q₀)),
        q₀, hq₀_mem, hq₀_val, rfl⟩⟩
  let maxCard : ℕ := Finset.max' S hS_ne
  have hmax_mem : maxCard ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨qstar, hqs_mem, hqs_val, hqs_card⟩ := (Finset.mem_filter.mp hmax_mem).2
  have hqs_pos_ne :
      (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ 0 < qstar (e i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ i : Fin (Fintype.card X), qstar (e i) = 0 := fun i ↦ by
      have hnot : i ∉ Finset.univ.filter fun j : Fin (Fintype.card X) ↦ 0 < qstar (e j) := by
        rw [hemp]
        exact Finset.notMem_empty i
      rw [Finset.mem_filter] at hnot
      have hle : qstar (e i) ≤ 0 := by
        by_contra! hpos
        exact hnot ⟨Finset.mem_univ i, hpos⟩
      exact le_antisymm hle (hqs_mem.1.nonneg (e i))
    have hsum0 : ∑ i : Fin (Fintype.card X), qstar (e i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hzero i
    rw [Equiv.sum_comp e qstar, hqs_mem.1.sum_eq_one] at hsum0
    norm_num at hsum0
  let kstar : Fin (Fintype.card X) :=
    Finset.max' (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ 0 < qstar (e i)) hqs_pos_ne
  have hkstar_pos : 0 < qstar (e kstar) :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hqs_pos_ne)).2
  have hqs_gt_zero : ∀ i : Fin (Fintype.card X), kstar < i → qstar (e i) = 0 := fun i hi ↦ by
    have hnot : i ∉ Finset.univ.filter fun j : Fin (Fintype.card X) ↦ 0 < qstar (e j) := fun hm ↦
      hi.not_ge (Finset.le_max' _ i hm)
    rw [Finset.mem_filter] at hnot
    have hle : qstar (e i) ≤ 0 := by
      by_contra! hpos
      exact hnot ⟨Finset.mem_univ i, hpos⟩
    exact le_antisymm hle (hqs_mem.1.nonneg (e i))
  have hinc_card :
      ∀ {i : Fin (Fintype.card X)}, qstar (e i) = 0 →
        f (e i) ≤ f (e kstar) → False := by
    intro i hqi hfle
    obtain ⟨ε, hε0, hεlt, hq'_mem, hq'_exp⟩ :=
      lemma_movemasschi2 hp_pos hqs_mem f e hqi hkstar_pos
    let q' : X → ℝ := fun x ↦
      if x = e i then ε else if x = e kstar then qstar (e kstar) - ε else qstar x
    change q' ∈ chiSqBall p δ at hq'_mem
    change expectation q' f = expectation qstar f + ε * (f (e i) - f (e kstar)) at hq'_exp
    have hq'_le : expectation q' f ≤ chiSqLowerExpectation p δ f := by
      have hsub : f (e i) - f (e kstar) ≤ 0 := sub_nonpos.mpr hfle
      nlinarith
    have hq'_ge : chiSqLowerExpectation p δ f ≤ expectation q' f :=
      lowerExpectation_le_expectation hM_prob hq'_mem f
    have hq'_eq : expectation q' f = chiSqLowerExpectation p δ f := le_antisymm hq'_le hq'_ge
    have hsub_flt :
        (Finset.univ.filter fun m : Fin (Fintype.card X) ↦ 0 < qstar (e m)) ⊂
          (Finset.univ.filter fun m : Fin (Fintype.card X) ↦ 0 < q' (e m)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun m hm ↦ ?_, fun heq ↦ ?_⟩
      · have hqm : 0 < qstar (e m) := (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
        dsimp only [q']
        split_ifs
        · exact hε0
        · exact sub_pos.mpr hεlt
        · exact hqm
      · have hi_mem : i ∈ Finset.univ.filter fun m : Fin (Fintype.card X) ↦ 0 < q' (e m) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          dsimp only [q']
          rw [ite_eq_left rfl]
          exact hε0
        rw [← heq, Finset.mem_filter] at hi_mem
        linarith [hi_mem.2]
    have hcard_lt : supportCard qstar < supportCard q' := Finset.card_lt_card hsub_flt
    have hq'_in_S : supportCard q' ∈ S :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_bdd q')),
          q', hq'_mem, hq'_eq, rfl⟩
    have hle_max : supportCard q' ≤ maxCard := Finset.le_max' S _ hq'_in_S
    omega
  have hkstar_ge : minSetEndIndex f e ≤ kstar := by
    by_contra! hlt
    have hk_eq : f (e kstar) = f (e ⟨0, Fintype.card_pos⟩) :=
      apply_eq_zero_of_le_minSetEndIndex f e he hlt.le
    have hl_zero : qstar (e (minSetEndIndex f e)) = 0 := hqs_gt_zero _ hlt
    have hfle : f (e (minSetEndIndex f e)) ≤ f (e kstar) := by
      rw [apply_minSetEndIndex f e, hk_eq]
    exact hinc_card hl_zero hfle
  have hqs_le_pos : ∀ i : Fin (Fintype.card X), i ≤ kstar → 0 < qstar (e i) := fun i hi ↦ by
    by_contra! hle
    have hqi : qstar (e i) = 0 := le_antisymm hle (hqs_mem.1.nonneg (e i))
    exact hinc_card hqi (he hi)
  exact ⟨qstar, hqs_mem, kstar, hkstar_ge, hqs_le_pos, hqs_gt_zero, hqs_val⟩

end LemmaThreeAndFour

section TheoremChiSq

variable {X : Type*} [Fintype X] [Nonempty X]

/-- **Closed-form chi-squared lower expectation:**
For any finite nonempty space $\mathcal{X}$, strictly positive probability distribution $p$,
function $f : \mathcal{X} \to \mathbb{R}$, monotone enumeration $e : \mathrm{Fin}\,|\mathcal{X}|
\simeq \mathcal{X}$, and radius $\delta \ge 0$, let $r = \mathrm{chiSqCutoffIndex}\,p\,f\,e\,\delta$
and $\ell = \mathrm{minSetEndIndex}\,f\,e$. Then:
$$
\underline{E}^{\chi^2}_{p, \delta}(f) =
\begin{cases}
\mu_r - \sigma_r \sqrt{m_r \delta - (1 - m_r)} & \text{if } r > \ell,\\
f(e(0)) & \text{if } r = \ell.
\end{cases}
$$ -/
theorem lowerExpectation_chiSq_eq {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) (e : Fin (Fintype.card X) ≃ X)
    (he : Monotone (f ∘ e)) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let r := chiSqCutoffIndex p f e δ
    chiSqLowerExpectation p δ f =
      if minSetEndIndex f e < r then
        prefixMean p f e r -
          prefixStd p f e r * Real.sqrt (prefixMass p e r * δ - (1 - prefixMass p e r))
      else f (e ⟨0, Fintype.card_pos⟩) := by
  classical
  let r := chiSqCutoffIndex p f e δ
  have hr_spec := chiSqCutoffIndex_spec p f e δ
  have hr_ge : minSetEndIndex f e ≤ r := hr_spec.1
  have hr_lt_crit : (δ : WithTop ℝ) < chiSqCritRadius p f e r := hr_spec.2.1
  have hk_crit_le : ∀ k : Fin (Fintype.card X), r < k →
      chiSqCritRadius p f e k ≤ (δ : WithTop ℝ) := hr_spec.2.2
  obtain ⟨qstar, hqs_mem, kstar, hks_ge, hqs_pos, hqs_zero, hqs_val⟩ :=
    lemma_maxsupportchi2 hp hp_pos f e he hδ0
  have hM_prob : ∀ q ∈ chiSqBall p δ, ProbabilityTheory.IsProbDist q := fun _ hq ↦ hq.1
  have hqs_in_pref : ∀ k : Fin (Fintype.card X), kstar ≤ k →
      qstar ∈ chiSqPrefixSet p e δ k := fun k hk ↦
    mem_chiSqPrefixSet_of_mem_chiSqBall hqs_mem fun i hi ↦ hqs_zero i (hk.trans_lt hi)
  have hr_ge_kstar : kstar ≤ r := by
    by_contra! hlt
    have hk_gt_l : minSetEndIndex f e < kstar := hr_ge.trans_lt hlt
    have hk_crit_le_d : chiSqCritRadius p f e kstar ≤ (δ : WithTop ℝ) := hk_crit_le kstar hlt
    have hk_ne : (chiSqPrefixSet p e δ kstar).Nonempty := ⟨qstar, hqs_in_pref kstar le_rfl⟩
    have hk_feas : 0 ≤ prefixMass p e kstar * δ - (1 - prefixMass p e kstar) :=
      (chiSqPrefixSet_nonempty_iff hp hp_pos e δ kstar).1.mp hk_ne
    have hlem := lemma_lowerexpectationchi2 hp hp_pos f e he δ hk_gt_l hk_feas
    have hqk_kstar_nonpos : chiSqOptVec p f e δ kstar (e kstar) ≤ 0 := by
      by_contra! hpos
      have hbad := hlem.2.1.1.mp hpos
      exact absurd hbad (not_lt_of_ge hk_crit_le_d)
    have hq_exp_lt : expectation (chiSqOptVec p f e δ kstar) f < expectation qstar f := by
      have hopt := hlem.1.2.2 qstar (hqs_in_pref kstar le_rfl)
      have hne_q : qstar ≠ chiSqOptVec p f e δ kstar := fun heq ↦ by
        have hval := congrFun heq (e kstar)
        linarith [hqs_pos kstar le_rfl]
      have hne_exp :
          prefixMean p f e kstar -
              prefixStd p f e kstar *
                Real.sqrt (prefixMass p e kstar * δ - (1 - prefixMass p e kstar)) ≠
            expectation qstar f := fun heq ↦ hne_q (hopt.2 heq.symm)
      rw [hlem.1.2.1]
      exact lt_of_le_of_ne hopt.1 hne_exp
    let m : Fin (Fintype.card X) → ℝ := fun i ↦
      chiSqOptVec p f e δ kstar (e i) - qstar (e i)
    have hex_lam : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        ∀ i : Fin (Fintype.card X), i ≤ kstar →
          0 ≤ (1 - t) * qstar (e i) + t * chiSqOptVec p f e δ kstar (e i) := by
      let s := Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i ≤ kstar
      have hs_ne : s.Nonempty := ⟨kstar, Finset.mem_filter.mpr ⟨Finset.mem_univ kstar, le_rfl⟩⟩
      let ratios := s.image fun i ↦ qstar (e i) / (1 + |m i|)
      have hratios_ne : ratios.Nonempty := hs_ne.image _
      let t := min (1 / 2) (ratios.min' hratios_ne)
      have ht_pos : 0 < t := by
        refine lt_min (by norm_num) ?_
        rw [Finset.lt_min'_iff]
        rintro _ hmem
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
        exact div_pos (hqs_pos i (Finset.mem_filter.mp hi).2) (by positivity)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨t, ht_pos, ht_lt1, fun i hi ↦ ?_⟩
      have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have ht_le : t ≤ qstar (e i) / (1 + |m i|) :=
        (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi_mem))
      have h1 : t * (1 + |m i|) ≤ qstar (e i) := (le_div_iff₀ (by positivity)).mp ht_le
      have h2 : t * (-m i) ≤ t * |m i| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) ht_pos.le
      have h3 : qstar (e i) + t * m i =
          (1 - t) * qstar (e i) + t * chiSqOptVec p f e δ kstar (e i) := by
        dsimp only [m]
        ring
      linarith [hqs_pos i hi]
    obtain ⟨t, ht0, ht1, ht_pref_nn⟩ := hex_lam
    let q' : X → ℝ := fun x ↦ (1 - t) * qstar x + t * chiSqOptVec p f e δ kstar x
    have hq'_in_pref : q' ∈ chiSqPrefixSet p e δ kstar :=
      (convex_chiSqPrefixSet hp_pos e δ kstar) (hqs_in_pref kstar le_rfl) hlem.1.1
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have hq'_nn : ∀ x : X, 0 ≤ q' x := fun x ↦ by
      rw [← e.apply_symm_apply x]
      set i := e.symm x
      by_cases hik : i ≤ kstar
      · exact ht_pref_nn i hik
      · have hgt : kstar < i := lt_of_not_ge hik
        dsimp only [q']
        rw [hqs_zero i hgt, chiSqOptVec_apply_gt p f e δ hgt]
        simp
    have hq'_ball : q' ∈ chiSqBall p δ := mem_chiSqBall_of_mem_chiSqPrefixSet hq'_in_pref hq'_nn
    have hq'_exp : expectation q' f = (1 - t) * expectation qstar f +
        t * expectation (chiSqOptVec p f e δ kstar) f := by
      rw [expectation_apply, expectation_apply, expectation_apply]
      have hpt : ∀ x : X,
          q' x * f x = (1 - t) * (qstar x * f x) + t * (chiSqOptVec p f e δ kstar x * f x) :=
        fun x ↦ by dsimp only [q']; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hq'_lt : expectation q' f < chiSqLowerExpectation p δ f := by
      rw [hq'_exp, ← hqs_val]
      nlinarith
    have hq'_ge : chiSqLowerExpectation p δ f ≤ expectation q' f :=
      lowerExpectation_le_expectation hM_prob hq'_ball f
    linarith
  by_cases hrl : minSetEndIndex f e < r
  · change _ = if minSetEndIndex f e < r then _ else _
    rw [ite_eq_left hrl]
    have hr_in_pref : (chiSqPrefixSet p e δ r).Nonempty := ⟨qstar, hqs_in_pref r hr_ge_kstar⟩
    have hr_feas : 0 ≤ prefixMass p e r * δ - (1 - prefixMass p e r) :=
      (chiSqPrefixSet_nonempty_iff hp hp_pos e δ r).1.mp hr_in_pref
    have hlem := lemma_lowerexpectationchi2 hp hp_pos f e he δ hrl hr_feas
    have hlb :
        prefixMean p f e r -
            prefixStd p f e r * Real.sqrt (prefixMass p e r * δ - (1 - prefixMass p e r)) ≤
          chiSqLowerExpectation p δ f := by
      rw [← hqs_val]
      exact (hlem.1.2.2 qstar (hqs_in_pref r hr_ge_kstar)).1
    have hqr_r_pos : 0 < chiSqOptVec p f e δ r (e r) := hlem.2.1.1.mpr hr_lt_crit
    have hqr_nn : ∀ x : X, 0 ≤ chiSqOptVec p f e δ r x := fun x ↦ by
      rw [← e.apply_symm_apply x]
      set i := e.symm x
      by_cases hir : i ≤ r
      · exact (hlem.2.1.2 hqr_r_pos i hir).le
      · rw [chiSqOptVec_apply_gt p f e δ (lt_of_not_ge hir)]
    have hqr_ball : chiSqOptVec p f e δ r ∈ chiSqBall p δ :=
      mem_chiSqBall_of_mem_chiSqPrefixSet hlem.1.1 hqr_nn
    have hub :
        chiSqLowerExpectation p δ f ≤
          prefixMean p f e r -
            prefixStd p f e r * Real.sqrt (prefixMass p e r * δ - (1 - prefixMass p e r)) := by
      rw [← hlem.1.2.1]
      exact lowerExpectation_le_expectation hM_prob hqr_ball f
    exact le_antisymm hub hlb
  · change _ = if minSetEndIndex f e < r then _ else _
    rw [ite_eq_right hrl]
    have hr_eq : r = minSetEndIndex f e := le_antisymm (not_lt.mp hrl) hr_ge
    have hk_le_l : kstar ≤ minSetEndIndex f e := hr_eq ▸ hr_ge_kstar
    have hk_eq_l : kstar = minSetEndIndex f e := le_antisymm hk_le_l hks_ge
    rw [← hqs_val, expectation_eq_sum_comp e]
    have hpt : ∀ i : Fin (Fintype.card X),
        qstar (e i) * f (e i) = qstar (e i) * f (e ⟨0, Fintype.card_pos⟩) := fun i ↦ by
      by_cases hil : i ≤ minSetEndIndex f e
      · rw [apply_eq_zero_of_le_minSetEndIndex f e he hil]
      · have hgt : kstar < i := hk_eq_l.symm ▸ (lt_of_not_ge hil)
        rw [hqs_zero i hgt, zero_mul, zero_mul]
    simp_rw [hpt, ← Finset.sum_mul, Equiv.sum_comp e qstar, hqs_mem.1.sum_eq_one, one_mul]

/-- Canonical sorting-equivalence specialization of `lowerExpectation_chiSq_eq` using
`sortedEquiv f`. -/
theorem lowerExpectation_chiSq_eq_sorted {p : X → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hp_pos : ∀ x, 0 < p x) (f : X → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let r := chiSqCutoffIndex p f (sortedEquiv f) δ
    chiSqLowerExpectation p δ f =
      if minSetEndIndex f (sortedEquiv f) < r then
        prefixMean p f (sortedEquiv f) r -
          prefixStd p f (sortedEquiv f) r *
            Real.sqrt (prefixMass p (sortedEquiv f) r * δ -
              (1 - prefixMass p (sortedEquiv f) r))
      else f (sortedEquiv f ⟨0, Fintype.card_pos⟩) :=
  lowerExpectation_chiSq_eq hp hp_pos f (sortedEquiv f) (monotone_comp_sortedEquiv f) hδ0

end TheoremChiSq

section SpecializationsChiSq

variable {X : Type*} [Fintype X] [Nonempty X]

/-- **Three-state chi-squared lower expectation:**
Specialization of `lowerExpectation_chiSq_eq` to $|\mathcal{X}| = 3$. Using `chiSqCritRadius` in
`WithTop ℝ` handles both non-tied ($f(e(0)) < f(e(1))$) and tied ($f(e(0)) = f(e(1)) < f(e(2))$
or constant $f$) cases uniformly: when $f(e(0)) = f(e(1)) < f(e(2))$, $\delta_2 = \top$ and
$\delta_3 = (1 - m_2) / m_2$, so $m_2 \delta - (1 - m_2) \ge 0$ and $\sigma_2 = 0$,
$\mu_2 = f(e(0))$ across the middle branch. -/
theorem lowerExpectation_chiSq_card_three (hcard : Fintype.card X = 3) {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hp_pos : ∀ x, 0 < p x) (f : X → ℝ)
    (e : Fin (Fintype.card X) ≃ X) (he : Monotone (f ∘ e)) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let i0 : Fin (Fintype.card X) := ⟨0, by omega⟩
    let i1 : Fin (Fintype.card X) := ⟨1, by omega⟩
    let i2 : Fin (Fintype.card X) := ⟨2, by omega⟩
    chiSqLowerExpectation p δ f =
      if (δ : WithTop ℝ) < chiSqCritRadius p f e i2 then
        prefixMean p f e i2 - prefixStd p f e i2 * Real.sqrt δ
      else if (δ : WithTop ℝ) < chiSqCritRadius p f e i1 then
        prefixMean p f e i1 -
          prefixStd p f e i1 * Real.sqrt (prefixMass p e i1 * δ - (1 - prefixMass p e i1))
      else f (e i0) := by
  classical
  let i0 : Fin (Fintype.card X) := ⟨0, by omega⟩
  let i1 : Fin (Fintype.card X) := ⟨1, by omega⟩
  let i2 : Fin (Fintype.card X) := ⟨2, by omega⟩
  have h0_eq : i0 = ⟨0, Fintype.card_pos⟩ := rfl
  have hi2_last : i2 = ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    apply Fin.ext
    simp [i2, hcard]
  have hm2 : prefixMass p e i2 = 1 := hi2_last ▸ prefixMass_last hp e
  have hthm := lowerExpectation_chiSq_eq hp hp_pos f e he hδ0
  have hgt_all : ∀ j : Fin (Fintype.card X), ¬ i2 < j := fun j hj ↦ by
    have hjlt : j.1 < 3 := hcard ▸ j.isLt
    have : (2 : ℕ) < j.1 := hj
    omega
  have hl_le : minSetEndIndex f e = i0 ∨ minSetEndIndex f e = i1 ∨ minSetEndIndex f e = i2 := by
    have hlt : (minSetEndIndex f e).1 < 3 := hcard ▸ (minSetEndIndex f e).isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt2 | h2
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with hlt1 | h1
      · left; exact Fin.ext (Nat.lt_one_iff.mp hlt1)
      · right; left; exact Fin.ext h1
    · right; right; exact Fin.ext h2
  rw [hthm]
  by_cases h2 : (δ : WithTop ℝ) < chiSqCritRadius p f e i2
  · change _ = if (δ : WithTop ℝ) < chiSqCritRadius p f e i2 then _ else _
    rw [ite_eq_left h2]
    have hr2 : chiSqCutoffIndex p f e δ = i2 :=
      ((chiSqCutoffIndex_eq_iff p f e δ i2).mpr ⟨h2, fun j hj ↦ absurd hj (hgt_all j)⟩).symm
    change (if minSetEndIndex f e < chiSqCutoffIndex p f e δ then _ else _) = _
    rw [hr2]
    rcases hl_le with hl0 | hl1 | hl2
    · have hl_lt : minSetEndIndex f e < i2 := by
        rw [hl0]
        simp [Fin.lt_def, i0, i2]
      rw [ite_eq_left hl_lt, hm2, one_mul, sub_self, sub_zero]
    · have hl_lt : minSetEndIndex f e < i2 := by
        rw [hl1]
        simp [Fin.lt_def, i1, i2]
      rw [ite_eq_left hl_lt, hm2, one_mul, sub_self, sub_zero]
    · have hnotlt : ¬ minSetEndIndex f e < i2 := by
        rw [hl2]
        exact lt_irrefl _
      rw [ite_eq_right hnotlt]
      have hmv := prefixMean_prefixVar_of_le_minSetEndIndex hp hp_pos f e he hl2.ge
      change f (e ⟨0, Fintype.card_pos⟩) =
        prefixMean p f e i2 - prefixStd p f e i2 * Real.sqrt δ
      rw [hmv.1, prefixStd_def, hmv.2, Real.sqrt_zero, zero_mul, sub_zero]
  · change _ = if (δ : WithTop ℝ) < chiSqCritRadius p f e i2 then _ else _
    rw [ite_eq_right h2]
    have h2_le : chiSqCritRadius p f e i2 ≤ (δ : WithTop ℝ) := not_lt.mp h2
    by_cases h1 : (δ : WithTop ℝ) < chiSqCritRadius p f e i1
    · rw [ite_eq_left h1]
      have hr1 : chiSqCutoffIndex p f e δ = i1 := by
        refine ((chiSqCutoffIndex_eq_iff p f e δ i1).mpr ⟨h1, fun j hj ↦ ?_⟩).symm
        have hj2 : j = i2 := by
          apply Fin.ext
          have hj1 : j.1 < 3 := hcard ▸ j.isLt
          have hi1j : (1 : ℕ) < j.1 := hj
          change j.1 = 2
          omega
        exact hj2 ▸ h2_le
      change (if minSetEndIndex f e < chiSqCutoffIndex p f e δ then _ else _) = _
      rw [hr1]
      rcases hl_le with hl0 | hl1 | hl2
      · have hl_lt : minSetEndIndex f e < i1 := by
          rw [hl0]
          simp [Fin.lt_def, i0, i1]
        rw [ite_eq_left hl_lt]
      · have hnotlt : ¬ minSetEndIndex f e < i1 := by
          rw [hl1]
          exact lt_irrefl _
        rw [ite_eq_right hnotlt]
        have hmv := prefixMean_prefixVar_of_le_minSetEndIndex hp hp_pos f e he hl1.ge
        change f (e ⟨0, Fintype.card_pos⟩) =
          prefixMean p f e i1 -
            prefixStd p f e i1 * Real.sqrt (prefixMass p e i1 * δ - (1 - prefixMass p e i1))
        rw [hmv.1, prefixStd_def, hmv.2, Real.sqrt_zero, zero_mul, sub_zero]
      · have hnotlt : ¬ minSetEndIndex f e < i1 := by
          rw [hl2]
          simp [Fin.lt_def, i1, i2]
        rw [ite_eq_right hnotlt]
        have hl1_le : i1 ≤ minSetEndIndex f e := by
          rw [hl2]
          simp [Fin.le_def, i1, i2]
        have hmv := prefixMean_prefixVar_of_le_minSetEndIndex hp hp_pos f e he hl1_le
        change f (e ⟨0, Fintype.card_pos⟩) =
          prefixMean p f e i1 -
            prefixStd p f e i1 * Real.sqrt (prefixMass p e i1 * δ - (1 - prefixMass p e i1))
        rw [hmv.1, prefixStd_def, hmv.2, Real.sqrt_zero, zero_mul, sub_zero]
    · rw [ite_eq_right h1]
      have h1_le : chiSqCritRadius p f e i1 ≤ (δ : WithTop ℝ) := not_lt.mp h1
      have hr0 : chiSqCutoffIndex p f e δ = i0 := by
        refine ((chiSqCutoffIndex_eq_iff p f e δ i0).mpr ⟨?_, fun j hj ↦ ?_⟩).symm
        · have hl_ge : i0 ≤ minSetEndIndex f e := Fin.zero_le _
          rw [chiSqCritRadius_of_le p f e hl_ge]
          exact WithTop.coe_lt_top δ
        · have hj12 : j = i1 ∨ j = i2 := by
            have hj_lt : j.1 < 3 := hcard ▸ j.isLt
            have h0j : (0 : ℕ) < j.1 := hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj2 | h2'
            · left; exact Fin.ext (by change j.1 = 1; omega)
            · right; exact Fin.ext h2'
          rcases hj12 with rfl | rfl
          · exact h1_le
          · exact h2_le
      change (if minSetEndIndex f e < chiSqCutoffIndex p f e δ then _ else _) = _
      rw [hr0]
      have hnotlt : ¬ minSetEndIndex f e < i0 := by
        simp [i0]
      rw [ite_eq_right hnotlt]

/-- **Two-state chi-squared lower expectation:**
Specialization of `lowerExpectation_chiSq_eq` to $|\mathcal{X}| = 2$:
$$
\underline{E}^{\chi^2}_{p, \delta}(f) =
\begin{cases}
p(e(0)) f(e(0)) + p(e(1)) f(e(1)) - \sqrt{\delta\, p(e(0)) p(e(1))}\, |f(e(1)) - f(e(0))|
  & \text{if } \delta < p(e(1)) / p(e(0)),\\
f(e(0)) & \text{if } \delta \ge p(e(1)) / p(e(0)).
\end{cases}
$$ -/
theorem lowerExpectation_chiSq_card_two (hcard : Fintype.card X = 2) {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hp_pos : ∀ x, 0 < p x) (f : X → ℝ)
    (e : Fin (Fintype.card X) ≃ X) (he : Monotone (f ∘ e)) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let i0 : Fin (Fintype.card X) := ⟨0, by omega⟩
    let i1 : Fin (Fintype.card X) := ⟨1, by omega⟩
    chiSqLowerExpectation p δ f =
      if δ < p (e i1) / p (e i0) then
        (p (e i0) * f (e i0) + p (e i1) * f (e i1)) -
          Real.sqrt (δ * p (e i0) * p (e i1)) * |f (e i1) - f (e i0)|
      else f (e i0) := by
  classical
  let i0 : Fin (Fintype.card X) := ⟨0, by omega⟩
  let i1 : Fin (Fintype.card X) := ⟨1, by omega⟩
  have h0_eq : i0 = ⟨0, Fintype.card_pos⟩ := rfl
  have hi1_last : i1 = ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    apply Fin.ext
    simp [i1, hcard]
  have hm1 : prefixMass p e i1 = 1 := hi1_last ▸ prefixMass_last hp e
  have huniv2 : Finset.univ = ({i0, i1} : Finset (Fin (Fintype.card X))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hilt : i.1 < 2 := hcard ▸ i.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with h0' | h1'
    · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
    · right; exact Fin.ext h1'
  have hne01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hflt1 : (Finset.univ.filter fun j : Fin (Fintype.card X) ↦ j ≤ i1) = {i0, i1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hjlt : j.1 < 2 := hcard ▸ j.isLt
    constructor
    · intro _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with h0' | h1'
      · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
      · right; exact Fin.ext h1'
    · rintro (rfl | rfl) <;> simp [i0, i1]
  have hp_sum2 : p (e i0) + p (e i1) = 1 := by
    have h := hp.sum_eq_one
    rw [← Equiv.sum_comp e p, huniv2, Finset.sum_pair hne01] at h
    exact h
  have hmu1 : prefixMean p f e i1 = p (e i0) * f (e i0) + p (e i1) * f (e i1) := by
    rw [prefixMean_def, hm1, div_one, hflt1, Finset.sum_pair hne01]
  have hthm := lowerExpectation_chiSq_eq hp hp_pos f e he hδ0
  rw [hthm]
  have hle_01 : f (e i0) ≤ f (e i1) := he (by simp [i0, i1])
  rcases hle_01.eq_or_lt with hfeq | hflt
  · have hl1 : minSetEndIndex f e = i1 := by
      refine le_antisymm ?_ ?_
      · have hilt : (minSetEndIndex f e).1 < 2 := hcard ▸ (minSetEndIndex f e).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with h0' | h1'
        · exact (Fin.ext (Nat.lt_one_iff.mp h0') : minSetEndIndex f e = i0).symm ▸
            (by simp [i0, i1])
        · exact (Fin.ext h1' : minSetEndIndex f e = i1).le
      · rw [minSetEndIndex_def]
        exact Finset.le_max' _ i1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hfeq.symm⟩)
    have hr1 : chiSqCutoffIndex p f e δ = i1 := by
      refine ((chiSqCutoffIndex_eq_iff p f e δ i1).mpr ⟨?_, fun j hj ↦ ?_⟩).symm
      · rw [chiSqCritRadius_of_le p f e hl1.ge]
        exact WithTop.coe_lt_top δ
      · exfalso
        have hjlt : j.1 < 2 := hcard ▸ j.isLt
        have : (1 : ℕ) < j.1 := hj
        omega
    change (if minSetEndIndex f e < chiSqCutoffIndex p f e δ then _ else _) = _
    rw [hl1, hr1, ite_eq_right (lt_irrefl _)]
    split_ifs
    · rw [hfeq, sub_self, abs_zero, mul_zero, sub_zero, ← add_mul, hp_sum2, one_mul]
    · rfl
  · have hl0 : minSetEndIndex f e = i0 := by
      refine le_antisymm ?_ (Fin.zero_le _)
      by_contra! hgt
      have h1_eq : minSetEndIndex f e = i1 := by
        apply Fin.ext
        have h1 : (0 : ℕ) < (minSetEndIndex f e).1 := hgt
        have h2 : (minSetEndIndex f e).1 < 2 := hcard ▸ (minSetEndIndex f e).isLt
        omega
      have hbad := apply_minSetEndIndex f e
      rw [h1_eq, ← h0_eq] at hbad
      linarith
    have hi01 : minSetEndIndex f e < i1 := by
      rw [hl0]
      simp [Fin.lt_def, i0, i1]
    have hp0_ne : p (e i0) ≠ 0 := (hp_pos (e i0)).ne'
    have hfdiff_pos : 0 < f (e i1) - f (e i0) := sub_pos.mpr hflt
    have hfdiff_ne : f (e i1) - f (e i0) ≠ 0 := hfdiff_pos.ne'
    have hvar1 : prefixVar p f e i1 = p (e i0) * p (e i1) * (f (e i1) - f (e i0)) ^ 2 := by
      rw [prefixVar_def, hm1, div_one, hflt1, Finset.sum_pair hne01, hmu1]
      have hd0 : f (e i0) - (p (e i0) * f (e i0) + p (e i1) * f (e i1)) =
          p (e i1) * (f (e i0) - f (e i1)) := by
        calc
          f (e i0) - (p (e i0) * f (e i0) + p (e i1) * f (e i1))
            = (p (e i0) + p (e i1)) * f (e i0) - (p (e i0) * f (e i0) + p (e i1) * f (e i1)) := by
                rw [hp_sum2, one_mul]
          _ = p (e i1) * (f (e i0) - f (e i1)) := by ring
      have hd1 : f (e i1) - (p (e i0) * f (e i0) + p (e i1) * f (e i1)) =
          p (e i0) * (f (e i1) - f (e i0)) := by
        calc
          f (e i1) - (p (e i0) * f (e i0) + p (e i1) * f (e i1))
            = (p (e i0) + p (e i1)) * f (e i1) - (p (e i0) * f (e i0) + p (e i1) * f (e i1)) := by
                rw [hp_sum2, one_mul]
          _ = p (e i0) * (f (e i1) - f (e i0)) := by ring
      rw [hd0, hd1]
      calc
        p (e i0) * (p (e i1) * (f (e i0) - f (e i1))) ^ 2 +
            p (e i1) * (p (e i0) * (f (e i1) - f (e i0))) ^ 2
          = p (e i0) * p (e i1) * (p (e i0) + p (e i1)) * (f (e i1) - f (e i0)) ^ 2 := by ring
        _ = p (e i0) * p (e i1) * (f (e i1) - f (e i0)) ^ 2 := by rw [hp_sum2, mul_one]
    have hstd1 : prefixStd p f e i1 =
        Real.sqrt (p (e i0) * p (e i1)) * |f (e i1) - f (e i0)| := by
      rw [prefixStd_def, hvar1, Real.sqrt_mul (mul_nonneg (hp_pos _).le (hp_pos _).le),
        Real.sqrt_sq_eq_abs]
    have hcrit1 : chiSqCritRadiusReal p f e i1 = p (e i1) / p (e i0) := by
      rw [chiSqCritRadiusReal_def, hm1, div_one, one_mul, add_sub_cancel_right, hvar1, hmu1]
      have hd1 : f (e i1) - (p (e i0) * f (e i0) + p (e i1) * f (e i1)) =
          p (e i0) * (f (e i1) - f (e i0)) := by
        calc
          f (e i1) - (p (e i0) * f (e i0) + p (e i1) * f (e i1))
            = (p (e i0) + p (e i1)) * f (e i1) - (p (e i0) * f (e i0) + p (e i1) * f (e i1)) := by
                rw [hp_sum2, one_mul]
          _ = p (e i0) * (f (e i1) - f (e i0)) := by ring
      rw [hd1]
      field_simp [hp0_ne, hfdiff_ne]
    by_cases hδlt : δ < p (e i1) / p (e i0)
    · change _ = if δ < p (e i1) / p (e i0) then _ else _
      rw [ite_eq_left hδlt]
      have hcrit_lt : (δ : WithTop ℝ) < chiSqCritRadius p f e i1 := by
        rw [chiSqCritRadius_of_lt p f e hi01, WithTop.coe_lt_coe, hcrit1]
        exact hδlt
      have hr1 : chiSqCutoffIndex p f e δ = i1 := by
        refine ((chiSqCutoffIndex_eq_iff p f e δ i1).mpr ⟨hcrit_lt, fun j hj ↦ ?_⟩).symm
        exfalso
        have hjlt : j.1 < 2 := hcard ▸ j.isLt
        have : (1 : ℕ) < j.1 := hj
        omega
      change (if minSetEndIndex f e < chiSqCutoffIndex p f e δ then _ else _) = _
      rw [hr1, ite_eq_left hi01, hm1, hmu1, hstd1]
      have hsqeq :
          Real.sqrt (p (e i0) * p (e i1)) * |f (e i1) - f (e i0)| * Real.sqrt (1 * δ - (1 - 1)) =
            Real.sqrt (δ * p (e i0) * p (e i1)) * |f (e i1) - f (e i0)| := by
        have h1 : 1 * δ - (1 - 1) = δ := by ring
        have hsq' : Real.sqrt (δ * p (e i0) * p (e i1)) =
            Real.sqrt δ * Real.sqrt (p (e i0) * p (e i1)) := by
          rw [mul_assoc δ, Real.sqrt_mul hδ0]
        rw [h1, hsq']
        ring
      rw [hsqeq]
    · change _ = if δ < p (e i1) / p (e i0) then _ else _
      rw [ite_eq_right hδlt]
      have hcrit_le : chiSqCritRadius p f e i1 ≤ (δ : WithTop ℝ) := by
        rw [chiSqCritRadius_of_lt p f e hi01, WithTop.coe_le_coe, hcrit1]
        exact not_lt.mp hδlt
      have hr0 : chiSqCutoffIndex p f e δ = i0 := by
        refine ((chiSqCutoffIndex_eq_iff p f e δ i0).mpr ⟨?_, fun j hj ↦ ?_⟩).symm
        · rw [← hl0, chiSqCritRadius_of_le p f e le_rfl]
          exact WithTop.coe_lt_top δ
        · have hj1 : j = i1 := by
            apply Fin.ext
            have hjlt : j.1 < 2 := hcard ▸ j.isLt
            have h0j : (0 : ℕ) < j.1 := hj
            change j.1 = 1
            omega
          exact hj1 ▸ hcrit_le
      change (if minSetEndIndex f e < chiSqCutoffIndex p f e δ then _ else _) = _
      rw [hr0, hl0, ite_eq_right (lt_irrefl _)]

end SpecializationsChiSq

section WitnessesChiSq

/-- Concrete two-state non-vacuity witness on `Fin 2`: with $p = (1/3, 2/3)$,
$f = (1, 4)$, and $\delta = 1/2 < p(1)/p(0) = 2$, $\underline{E}^{\chi^2}_{p, \delta}(f) =
2$. -/
theorem chiSqBall_witness_fin2 :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let f : Fin 2 → ℝ := ![1, 4]
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
    ProbabilityTheory.IsProbDist p ∧
      (∀ i, 0 < p i) ∧
      Monotone (f ∘ e) ∧
      chiSqLowerExpectation p (1 / 2) f = 2 := by
  let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let f : Fin 2 → ℝ := ![1, 4]
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (hp_pos i).le, ?_⟩
    simp [Fin.sum_univ_two, p]
    norm_num
  have hf : Monotone (f ∘ e) := by
    intro i j hij
    have he0 : e 0 = 0 := by decide
    have he1 : e 1 = 1 := by decide
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change f (e 0) ≤ f (e 1); rw [he0, he1]; norm_num [f]
    · exact absurd hij (by decide)
    · exact le_rfl
  refine ⟨hp, hp_pos, hf, ?_⟩
  have hthm := lowerExpectation_chiSq_card_two (Fintype.card_fin 2) hp hp_pos f e hf
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hthm]
  have he0 : e ⟨0, by decide⟩ = 0 := by decide
  have he1 : e ⟨1, by decide⟩ = 1 := by decide
  change (if (1 / 2 : ℝ) < p (e ⟨1, _⟩) / p (e ⟨0, _⟩) then _ else _) = 2
  rw [he0, he1]
  have hlt : (1 / 2 : ℝ) < p 1 / p 0 := by norm_num [p]
  rw [ite_eq_left hlt]
  have hdiff : |f 1 - f 0| = 3 := by norm_num [f]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * p 0 * p 1) = 1 / 3 := by
    have heq : (1 / 2 : ℝ) * p 0 * p 1 = (1 / 3 : ℝ) ^ 2 := by norm_num [p]
    rw [heq, Real.sqrt_sq (by norm_num)]
  rw [hdiff, hsqrt]
  norm_num [p, f]

/-- Concrete three-state non-vacuity witness on `Fin 3` in the tied-minimum regime
$f(0) = f(1) < f(2)$: with $p = (1/4, 1/4, 1/2)$, $f = (1, 1, 3)$, and $\delta = 2$,
$\delta_3 = 1$, $\delta_2 = \top$, and $\underline{E}^{\chi^2}_{p, 2}(f) = 1$. -/
theorem chiSqBall_witness_fin3_tied :
    let p : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    let f : Fin 3 → ℝ := ![1, 1, 3]
    let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    ProbabilityTheory.IsProbDist p ∧
      (∀ i, 0 < p i) ∧
      Monotone (f ∘ e) ∧
      chiSqCritRadius p f e 2 = (1 : ℝ) ∧
      chiSqCritRadius p f e 1 = ⊤ ∧
      chiSqLowerExpectation p 2 f = 1 := by
  let p : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  let f : Fin 3 → ℝ := ![1, 1, 3]
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (hp_pos i).le, ?_⟩
    simp [Fin.sum_univ_three, p]
    norm_num
  have he0 : e 0 = 0 := by decide
  have he1 : e 1 = 1 := by decide
  have he2 : e 2 = 2 := by decide
  have hf : Monotone (f ∘ e) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change f (e 0) ≤ f (e 1); rw [he0, he1]; norm_num [f]
    · change f (e 0) ≤ f (e 2); rw [he0, he2]; norm_num [f]
    · exact absurd hij (by decide)
    · exact le_rfl
    · change f (e 1) ≤ f (e 2); rw [he1, he2]; norm_num [f]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hl1 : minSetEndIndex f e = 1 := by
    classical
    rw [minSetEndIndex_def]
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      fin_cases j
      · decide
      · exact le_rfl
      · exfalso
        have hbad : f (e 2) = f (e 0) := hj.2
        rw [he0, he2] at hbad
        norm_num [f] at hbad
    · refine Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ?_⟩)
      have he0' : e ⟨0, Fintype.card_pos⟩ = 0 := by decide
      rw [he0', he1]
      norm_num [f]
  have hcrit1 : chiSqCritRadius p f e 1 = ⊤ := chiSqCritRadius_of_le p f e hl1.ge
  have hl2 : minSetEndIndex f e < 2 := by
    rw [hl1]
    decide
  have hsum_pe : ∑ i : Fin (Fintype.card (Fin 3)), p (e i) = 1 := by
    have huniv3 : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) = {0, 1, 2} := by
      ext i; fin_cases i <;> decide
    simp [huniv3, he0, he1, he2, p]
    norm_num
  have hsum_pfe : ∑ i : Fin (Fintype.card (Fin 3)), p (e i) * f (e i) = 2 := by
    have huniv3 : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) = {0, 1, 2} := by
      ext i; fin_cases i <;> decide
    simp [huniv3, he0, he1, he2, p, f]
    norm_num
  have hsum_var : ∑ i : Fin (Fintype.card (Fin 3)), p (e i) * (f (e i) - 2) ^ 2 = 1 := by
    have huniv3 : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) = {0, 1, 2} := by
      ext i; fin_cases i <;> decide
    simp [huniv3, he0, he1, he2, p, f]
    norm_num
  have hflt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ i ≤ 2) = Finset.univ := by
    ext i
    fin_cases i <;> decide
  have hm2 : prefixMass p e 2 = 1 := by
    rw [prefixMass_def, hflt, hsum_pe]
  have hmu2 : prefixMean p f e 2 = 2 := by
    rw [prefixMean_def, hm2, div_one, hflt, hsum_pfe]
  have hvar2 : prefixVar p f e 2 = 1 := by
    rw [prefixVar_def, hm2, div_one, hmu2, hflt, hsum_var]
  have hcrit2 : chiSqCritRadius p f e 2 = (1 : ℝ) := by
    rw [chiSqCritRadius_of_lt p f e hl2, chiSqCritRadiusReal_def, hm2, hmu2, hvar2, he2]
    norm_num [f]
  refine ⟨hp, hp_pos, hf, hcrit2, hcrit1, ?_⟩
  have hthm := lowerExpectation_chiSq_card_three (Fintype.card_fin 3) hp hp_pos f e hf
    (by norm_num : (0 : ℝ) ≤ 2)
  change chiSqLowerExpectation p 2 f = _ at hthm
  have hi1 : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))) = 1 := rfl
  have hi2 : (⟨2, by decide⟩ : Fin (Fintype.card (Fin 3))) = 2 := rfl
  rw [hthm, hi1, hi2, hcrit2, hcrit1]
  have hnot2 : ¬ ((2 : ℝ) : WithTop ℝ) < (1 : ℝ) := by norm_num
  have hlt1 : ((2 : ℝ) : WithTop ℝ) < ⊤ := WithTop.coe_lt_top 2
  rw [ite_eq_right hnot2, ite_eq_left hlt1]
  have hmv := prefixMean_prefixVar_of_le_minSetEndIndex hp hp_pos f e hf hl1.ge
  have he0' : e ⟨0, Fintype.card_pos⟩ = 0 := by decide
  rw [hmv.1, prefixStd_def, hmv.2, Real.sqrt_zero, zero_mul, sub_zero, he0']
  norm_num [f]

/-- Concrete four-state non-vacuity witness on `Fin 4`: with $p = (1/4, 1/4, 1/4,
1/4)$, $f = (0, 2, 4, 10)$, and $\delta = 1/2$, we have $m_2 = 3/4$, $\mu_2 = 2$,
$\sigma_2^2 = 8/3$, $\delta_2 = 11/9 > 1/2$, while $m_3 = 1$, $\mu_3 = 4$, $\sigma_3^2 = 14$, and
$\delta_3 = 7/18 < 1/2$. Hence the cutoff index is $r = 2$ ($3$ in $1$-based indexing) and
$\underline{E}^{\chi^2}_{p, 1/2}(f) = 2 - \sqrt{8/3}\sqrt{1/8} = 2 - \sqrt{3}/3$. -/
theorem chiSqBall_witness_fin4 :
    let p : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let f : Fin 4 → ℝ := ![0, 2, 4, 10]
    let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
    ProbabilityTheory.IsProbDist p ∧
      (∀ i, 0 < p i) ∧
      Monotone (f ∘ e) ∧
      chiSqCutoffIndex p f e (1 / 2) = 2 ∧
      chiSqLowerExpectation p (1 / 2) f = 2 - Real.sqrt 3 / 3 := by
  let p : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  let f : Fin 4 → ℝ := ![0, 2, 4, 10]
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  have hp_pos : ∀ i : Fin 4, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ (hp_pos i).le, ?_⟩
    simp [Fin.sum_univ_four, p]
    norm_num
  have he0 : e 0 = 0 := by decide
  have he1 : e 1 = 1 := by decide
  have he2 : e 2 = 2 := by decide
  have he3 : e 3 = 3 := by decide
  have hf : Monotone (f ∘ e) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change f (e 0) ≤ f (e 1); rw [he0, he1]; norm_num [f]
    · change f (e 0) ≤ f (e 2); rw [he0, he2]; norm_num [f]
    · change f (e 0) ≤ f (e 3); rw [he0, he3]; norm_num [f]
    · exact absurd hij (by decide)
    · exact le_rfl
    · change f (e 1) ≤ f (e 2); rw [he1, he2]; norm_num [f]
    · change f (e 1) ≤ f (e 3); rw [he1, he3]; norm_num [f]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
    · change f (e 2) ≤ f (e 3); rw [he2, he3]; norm_num [f]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hl0 : minSetEndIndex f e = 0 := by
    classical
    rw [minSetEndIndex_def]
    refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) (Fin.zero_le _)
    rw [Finset.mem_filter] at hj
    fin_cases j
    · exact le_rfl
    · exfalso
      have h : f (e 1) = f (e 0) := hj.2
      rw [he1, he0] at h; norm_num [f] at h
    · exfalso
      have h : f (e 2) = f (e 0) := hj.2
      rw [he2, he0] at h; norm_num [f] at h
    · exfalso
      have h : f (e 3) = f (e 0) := hj.2
      rw [he3, he0] at h; norm_num [f] at h
  have hl2 : minSetEndIndex f e < 2 := by rw [hl0]; decide
  have hl3 : minSetEndIndex f e < 3 := by rw [hl0]; decide
  have hflt2 :
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦ i ≤ 2) = {0, 1, 2} := by
    ext i
    fin_cases i <;> decide
  have hflt3 :
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦ i ≤ 3) = Finset.univ := by
    ext i
    fin_cases i <;> decide
  have hm2 : prefixMass p e 2 = 3 / 4 := by
    rw [prefixMass_def, hflt2]
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin (Fintype.card (Fin 4)))), p (e i) =
        p (e 0) + p (e 1) + p (e 2) := by
      simp [Finset.sum_insert, add_assoc]
    rw [hsum, he0, he1, he2]
    norm_num [p]
  have hmu2 : prefixMean p f e 2 = 2 := by
    rw [prefixMean_def, hm2, hflt2]
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin (Fintype.card (Fin 4)))), p (e i) * f (e i) =
        p (e 0) * f (e 0) + p (e 1) * f (e 1) + p (e 2) * f (e 2) := by
      simp [Finset.sum_insert, add_assoc]
    rw [hsum, he0, he1, he2]
    norm_num [p, f]
  have hvar2 : prefixVar p f e 2 = 8 / 3 := by
    rw [prefixVar_def, hm2, hmu2, hflt2]
    have hsum :
        ∑ i ∈ ({0, 1, 2} : Finset (Fin (Fintype.card (Fin 4)))),
            p (e i) * (f (e i) - 2) ^ 2 =
          p (e 0) * (f (e 0) - 2) ^ 2 + p (e 1) * (f (e 1) - 2) ^ 2 +
            p (e 2) * (f (e 2) - 2) ^ 2 := by
      simp [Finset.sum_insert, add_assoc]
    rw [hsum, he0, he1, he2]
    norm_num [p, f]
  have huniv4 : (Finset.univ : Finset (Fin (Fintype.card (Fin 4)))) = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> decide
  have hsum_pe : ∑ i : Fin (Fintype.card (Fin 4)), p (e i) = 1 := by
    simp [huniv4, he0, he1, he2, he3, p]
    norm_num
  have hsum_pfe : ∑ i : Fin (Fintype.card (Fin 4)), p (e i) * f (e i) = 4 := by
    simp [huniv4, he0, he1, he2, he3, p, f]
    norm_num
  have hsum_var : ∑ i : Fin (Fintype.card (Fin 4)), p (e i) * (f (e i) - 4) ^ 2 = 14 := by
    simp [huniv4, he0, he1, he2, he3, p, f]
    norm_num
  have hm3 : prefixMass p e 3 = 1 := by
    rw [prefixMass_def, hflt3, hsum_pe]
  have hmu3 : prefixMean p f e 3 = 4 := by
    rw [prefixMean_def, hm3, div_one, hflt3, hsum_pfe]
  have hvar3 : prefixVar p f e 3 = 14 := by
    rw [prefixVar_def, hm3, div_one, hmu3, hflt3, hsum_var]
  have hcrit2 : chiSqCritRadius p f e 2 = (11 / 9 : ℝ) := by
    rw [chiSqCritRadius_of_lt p f e hl2, chiSqCritRadiusReal_def, hm2, hmu2, hvar2, he2]
    norm_num [f]
  have hcrit3 : chiSqCritRadius p f e 3 = (7 / 18 : ℝ) := by
    rw [chiSqCritRadius_of_lt p f e hl3, chiSqCritRadiusReal_def, hm3, hmu3, hvar3, he3]
    norm_num [f]
  have hr2 : chiSqCutoffIndex p f e (1 / 2) = 2 := by
    refine ((chiSqCutoffIndex_eq_iff p f e (1 / 2) 2).mpr ⟨?_, fun j hj ↦ ?_⟩).symm
    · rw [hcrit2]
      norm_num
    · have hj3 : j = 3 := by
        apply Fin.ext
        have hjlt : j.1 < 4 := j.isLt
        have h2j : (2 : ℕ) < j.1 := hj
        change j.1 = 3
        omega
      rw [hj3, hcrit3]
      norm_num
  refine ⟨hp, hp_pos, hf, hr2, ?_⟩
  have hthm := lowerExpectation_chiSq_eq hp hp_pos f e hf (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change chiSqLowerExpectation p (1 / 2) f = _ at hthm
  rw [hthm, hr2, ite_eq_left hl2, hmu2, prefixStd_def, hvar2, hm2]
  have hrad : (3 / 4 : ℝ) * (1 / 2) - (1 - 3 / 4) = 1 / 8 := by norm_num
  rw [hrad, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 / 3)]
  have hprod : (8 / 3 : ℝ) * (1 / 8) = (1 / 3 : ℝ) := by norm_num
  have hsqrt3 : Real.sqrt (1 / 3) = Real.sqrt 3 / 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hmul : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 := by
      have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hpos]
      rw [Real.sq_sqrt (by norm_num)]
    exact hmul
  rw [hprod, hsqrt3]

end WitnessesChiSq

end Papers.arxiv_2605_30091
