module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Papers.arxiv_2605_18885.Preisach
public import Papers.arxiv_2605_18885.Sufficiency

/-!
# Minimality of the Extremum Stack and Kolmogorov Query Complexity Characterisation

This module formalizes Section 4 of Piotr Frydrych,
*The Extremum Stack is a Minimal Sufficient Statistic for Rate-Independent Functionals:
A Kolmogorov Complexity Characterisation* (`arXiv:2605.18885v1`):

- **Indicator functional family and true relay separation** (Section 4.1, Remark 11):
  `indicatorFunctionalBool`, `indicatorFunctionalRat`,
  `indicatorFunctional`, membership in $\mathcal{R}_{\mathbb{Q}}$ and $\mathcal{R}$
  (`indicatorFunctionalRat_isInClassRRat`, `indicatorFunctional_isInClassR`), the index finset
  `indicatorPairsFinset` of exact cardinality `(L + 1) * (L + 2) / 2` (documenting the Lemma 12
  $\binom{L}{2} + L$ count discrepancy in `card_indicatorPairsFinset_gt_choose_add`), and separation
  from the genuine sequential Preisach relay (`indicatorFunctional_ne_seqPreisachRelay`).
- **Canonical ordering and stack reconstruction** (Section 4.2):
  `validGridPairsDesc`, `filter_validGridPairsDesc_eq_of_isValid`, `reconstructStack`, rational and
  real stack reconstruction (`stack_reconstruction`, `stack_reconstruction_real`, using
  `Computability.computablePred_rat_lt`), and `stackComplexity_le_of_representation`.
- **Minimality theorem** (Section 4.2):
  proved in both the Kleene-code `queryComplexityR` model (`extremumStack_minimal_sufficient`,
  `extremumStack_minimal_sufficient_int`, `asymptoticEq_queryComplexityR_stackComplexity`) and the
  Cauchy real-approximator `queryComplexityRealR` model (`extremumStack_minimal_sufficient_realR`,
  `asymptoticEq_queryComplexityRealR_stackComplexity`).

## Main declarations

- `Papers.arxiv_2605_18885.indicatorFunctionalBool`,
  `Papers.arxiv_2605_18885.indicatorFunctionalRat`,
  `Papers.arxiv_2605_18885.indicatorFunctional`,
  `Papers.arxiv_2605_18885.indicatorFunctionalRat_isInClassRRat`,
  `Papers.arxiv_2605_18885.indicatorFunctional_isInClassR`,
  `Papers.arxiv_2605_18885.indicatorPairsFinset`,
  `Papers.arxiv_2605_18885.card_indicatorPairsFinset_eq`,
  `Papers.arxiv_2605_18885.card_indicatorPairsFinset_gt_choose_add`,
  `Papers.arxiv_2605_18885.indicatorFunctional_ne_seqPreisachRelay`.
- `Papers.arxiv_2605_18885.validGridPairsDesc`, `Papers.arxiv_2605_18885.reconstructStack`,
  `Papers.arxiv_2605_18885.reconstructStack_indicatorFunctionalRat`,
  `Papers.arxiv_2605_18885.stack_reconstruction`,
  `Papers.arxiv_2605_18885.stack_reconstruction_real`,
  `Papers.arxiv_2605_18885.stackComplexity_le_of_representation`.
- `Papers.arxiv_2605_18885.reconPrefixMachine`,
  `Papers.arxiv_2605_18885.stackComplexity_le_queryComplexityR_add`,
  `Papers.arxiv_2605_18885.extremumStack_minimal_sufficient`,
  `Papers.arxiv_2605_18885.extremumStack_minimal_sufficient_int`,
  `Papers.arxiv_2605_18885.asymptoticEq_queryComplexityR_stackComplexity`.
- `Papers.arxiv_2605_18885.reconRealPrefixMachine`,
  `Papers.arxiv_2605_18885.stackComplexity_le_queryComplexityRealR_add`,
  `Papers.arxiv_2605_18885.extremumStack_minimal_sufficient_realR`,
  `Papers.arxiv_2605_18885.asymptoticEq_queryComplexityRealR_stackComplexity`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  `\label{eq:indicator}` (lines 352–356), `\label{lem:ri}` (lines 358–368), Remark 11
  (lines 370–379), `\label{lem:recon}` (lines 383–409), `\label{thm:main}` and `\label{eq:main}`
  (lines 411–443).
-/

public section

namespace Papers.arxiv_2605_18885

open scoped KolmogorovComplexity

/-! ### Part 1: Section 4.1 — Indicator Family and
Relay Separation -/

section IndicatorFamily

/-- Boolean stack-entry indicator functional
$F_{(M, m)}^{\mathrm{Bool}}[u](n) = \mathrm{decide}((M, m) \in \Pi_n(u))$. -/
@[expose]
def indicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L) (u : GridSeq L) : Bool :=
  decide (p ∈ extremumStack u)

/-- Definitional characterization of `indicatorFunctionalBool`. -/
lemma indicatorFunctionalBool_def {L : ℕ} (p : GridPoint L × GridPoint L) (u : GridSeq L) :
    indicatorFunctionalBool p u = decide (p ∈ extremumStack u) := rfl

/-- `indicatorFunctionalBool p u` is `true` if and only if `p ∈ extremumStack u`. -/
@[simp, grind =]
lemma indicatorFunctionalBool_eq_true_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    indicatorFunctionalBool p u = true ↔ p ∈ extremumStack u := by
  rw [indicatorFunctionalBool_def, decide_eq_true_eq]

/-- `indicatorFunctionalBool p u` is `false` if and only if `p ∉ extremumStack u`. -/
lemma indicatorFunctionalBool_eq_false_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    indicatorFunctionalBool p u = false ↔ p ∉ extremumStack u := by
  rw [indicatorFunctionalBool_def, decide_eq_false_iff_not]

/-- Rational stack-entry indicator functional
$F_{(M, m)}^{\mathbb{Q}}[u](n) = \mathbf{1}[(M, m) \in \Pi_n(u)] \in \{0, 1\} \subset
\mathbb{Q}$. -/
@[expose]
def indicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) (u : GridSeq L) : ℚ :=
  if p ∈ extremumStack u then 1 else 0

/-- Definitional characterization of `indicatorFunctionalRat`. -/
lemma indicatorFunctionalRat_def {L : ℕ} (p : GridPoint L × GridPoint L) (u : GridSeq L) :
    indicatorFunctionalRat p u = if p ∈ extremumStack u then 1 else 0 := rfl

/-- `indicatorFunctionalRat p u = 1` if and only if `p ∈ extremumStack u`. -/
lemma indicatorFunctionalRat_eq_one_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    indicatorFunctionalRat p u = 1 ↔ p ∈ extremumStack u := by
  rw [indicatorFunctionalRat_def]
  split_ifs with h <;> simp [h]

/-- `indicatorFunctionalRat p u = 0` if and only if `p ∉ extremumStack u`. -/
lemma indicatorFunctionalRat_eq_zero_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    indicatorFunctionalRat p u = 0 ↔ p ∉ extremumStack u := by
  rw [indicatorFunctionalRat_def]
  split_ifs with h <;> simp [h]

/-- Real-valued stack-entry indicator functional
$F_{(M, m)}[u](n) = \mathbf{1}[(M, m) \in \Pi_n(u)] \in \{0, 1\} \subset \mathbb{R}$. -/
@[expose]
noncomputable def indicatorFunctional {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) : ℝ :=
  if p ∈ extremumStack u then 1 else 0

/-- Definitional characterization of `indicatorFunctional`. -/
lemma indicatorFunctional_def {L : ℕ} (p : GridPoint L × GridPoint L) (u : GridSeq L) :
    indicatorFunctional p u = if p ∈ extremumStack u then 1 else 0 := rfl

/-- Casting `indicatorFunctionalRat p u` to `ℝ` yields `indicatorFunctional p u`. -/
@[simp, grind =]
lemma coe_indicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) (u : GridSeq L) :
    (indicatorFunctionalRat p u : ℝ) = indicatorFunctional p u := by
  rw [indicatorFunctionalRat_def, indicatorFunctional_def]
  split_ifs <;> simp

/-- For every grid pair `p`, `indicatorFunctionalBool p` is rate-independent. -/
theorem isRateIndependent_indicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L) :
    IsRateIndependent (indicatorFunctionalBool p) :=
  isRateIndependent_iff.mpr fun u v huv ↦ by
    rw [indicatorFunctionalBool_def, indicatorFunctionalBool_def, huv]

/-- For every grid pair `p`, `indicatorFunctionalRat p` is rate-independent. -/
theorem isRateIndependent_indicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) :
    IsRateIndependent (indicatorFunctionalRat p) :=
  isRateIndependent_iff.mpr fun u v huv ↦ by
    rw [indicatorFunctionalRat_def, indicatorFunctionalRat_def, huv]

/-- For every grid pair `p`, `indicatorFunctional p` is rate-independent. -/
theorem isRateIndependent_indicatorFunctional {L : ℕ} (p : GridPoint L × GridPoint L) :
    IsRateIndependent (indicatorFunctional p) :=
  isRateIndependent_iff.mpr fun u v huv ↦ by
    rw [indicatorFunctional_def, indicatorFunctional_def, huv]

/-- For every grid pair `p`, `indicatorFunctionalBool p` is primitive recursive. -/
theorem primrec_indicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L) :
    Primrec (indicatorFunctionalBool p) := by
  have hmem : PrimrecPred (fun u : GridSeq L ↦ p ∈ extremumStack u) :=
    (((Primrec.eq.comp Primrec.id (Primrec.const p)).exists_mem_list).comp
      (primrec_extremumStack L)).of_eq fun _ ↦ by simp
  exact hmem.decide.of_eq fun _ ↦ rfl

/-- For every grid pair `p`, `indicatorFunctionalBool p` is computable. -/
theorem computable_indicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L) :
    Computable (indicatorFunctionalBool p) :=
  (primrec_indicatorFunctionalBool p).to_comp

/-- For every grid pair `p`, `indicatorFunctionalRat p` is primitive recursive. -/
theorem primrec_indicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) :
    Primrec (indicatorFunctionalRat p) := by
  refine (Primrec.cond (primrec_indicatorFunctionalBool p)
    (Primrec.const (1 : ℚ)) (Primrec.const (0 : ℚ))).of_eq fun u ↦ ?_
  rw [indicatorFunctionalRat_def, indicatorFunctionalBool_def]
  by_cases h : p ∈ extremumStack u <;> simp [h]

/-- For every grid pair `p`, `indicatorFunctionalRat p` is computable. -/
theorem computable_indicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) :
    Computable (indicatorFunctionalRat p) :=
  (primrec_indicatorFunctionalRat p).to_comp

/-- Lemma (`\label{lem:ri}`, rational form): every rational indicator functional
`indicatorFunctionalRat p` belongs to $\mathcal{R}_{\mathbb{Q}}$. -/
theorem indicatorFunctionalRat_isInClassRRat {L : ℕ} (p : GridPoint L × GridPoint L) :
    IsInClassRRat L (indicatorFunctionalRat p) :=
  (isInClassRRat_iff L).mpr
    ⟨isRateIndependent_indicatorFunctionalRat p, computable_indicatorFunctionalRat p⟩

/-- Lemma (`\label{lem:ri}`, real form): every indicator functional `indicatorFunctional p`
defined in `\label{eq:indicator}` belongs to $\mathcal{R}$. -/
theorem indicatorFunctional_isInClassR {L : ℕ} (p : GridPoint L × GridPoint L) :
    IsInClassR L (indicatorFunctional p) := by
  have h := (indicatorFunctionalRat_isInClassRRat p).toReal
  have heq : (fun u : GridSeq L ↦ (indicatorFunctionalRat p u : ℝ)) = indicatorFunctional p :=
    funext (coe_indicatorFunctionalRat p)
  rwa [heq] at h

/-- Finite set $\{(M, m) \in \mathcal{G}_L^2 : m \le M\}$ indexing the indicator family
$\mathcal{F} = \{F_{(M, m)}\}_{M \ge m}$ (Section 4.1–4.2). -/
@[expose]
def indicatorPairsFinset (L : ℕ) : Finset (GridPoint L × GridPoint L) :=
  Finset.univ.filter (fun p : GridPoint L × GridPoint L ↦ p.2 ≤ p.1)

/-- Definitional characterization of `indicatorPairsFinset`. -/
lemma indicatorPairsFinset_def (L : ℕ) :
    indicatorPairsFinset L =
      Finset.univ.filter (fun p : GridPoint L × GridPoint L ↦ p.2 ≤ p.1) := rfl

/-- Membership characterization for `indicatorPairsFinset`. -/
@[simp, grind =]
lemma mem_indicatorPairsFinset {L : ℕ} {p : GridPoint L × GridPoint L} :
    p ∈ indicatorPairsFinset L ↔ p.2 ≤ p.1 := by
  rw [indicatorPairsFinset_def, Finset.mem_filter]
  simp

/-- The indicator index family `indicatorPairsFinset L` has cardinality at most
$(L + 1)^2 = O(L^2)$. -/
theorem card_indicatorPairsFinset_le (L : ℕ) :
    (indicatorPairsFinset L).card ≤ (L + 1) ^ 2 := by
  rw [indicatorPairsFinset_def]
  calc
    (Finset.univ.filter (fun p : GridPoint L × GridPoint L ↦ p.2 ≤ p.1)).card
      ≤ (Finset.univ : Finset (GridPoint L × GridPoint L)).card := Finset.card_filter_le _ _
    _ = Fintype.card (GridPoint L × GridPoint L) := Finset.card_univ
    _ = (L + 1) ^ 2 := by rw [Fintype.card_prod, card_gridPoint, sq]

/-- Exact cardinality of the indicator index set $\{(M, m) \in \mathcal{G}_L^2 : M \ge m\}$:
$(L + 1)(L + 2) / 2$. -/
theorem card_indicatorPairsFinset_eq (L : ℕ) :
    (indicatorPairsFinset L).card = (L + 1) * (L + 2) / 2 := by
  have hbij : (indicatorPairsFinset L).card =
      (Finset.univ.sigma fun i : Fin (L + 1) ↦ Finset.Iic i).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1.index, p.2.index⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iic, true_and]
      exact mem_indicatorPairsFinset.mp hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨⟨i₁⟩, ⟨j₁⟩⟩
      rcases p₂ with ⟨⟨i₂⟩, ⟨j₂⟩⟩
      simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, h2⟩
      simp only [heq_eq_eq] at h2
      subst h2
      rfl
    · intro q hq
      rcases q with ⟨i, j⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iic, true_and] at hq
      exact ⟨(⟨i⟩, ⟨j⟩), mem_indicatorPairsFinset.mpr hq, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hIic : ∀ i : Fin (L + 1), (Finset.Iic i).card = i.1 + 1 := by
    intro i
    have hb : (Finset.Iic i).card = (Finset.range (i.1 + 1)).card := by
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (show j ≤ i from Finset.mem_Iic.mp hj)
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, hk.trans_le (Nat.succ_le_of_lt i.isLt)⟩,
          Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hk), rfl⟩
    rw [hb, Finset.card_range]
  have hsum : ∑ i : Fin (L + 1), (Finset.Iic i).card = ∑ k ∈ Finset.range (L + 1), (k + 1) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hIic i]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 1) (L + 1)
  rw [hsum]
  have h2 : ∀ N : ℕ, 2 * ∑ k ∈ Finset.range (N + 1), (k + 1) = (N + 1) * (N + 2) := by
    intro N
    induction N with
    | zero => norm_num [Finset.sum_range_succ]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  exact Nat.eq_div_of_mul_eq_right (by norm_num) (h2 L)

/-- **Lemma 12 cardinality erratum**: because $\mathcal{G}_L$ has $L + 1$
points, the number of pairs $(M, m) \in \mathcal{G}_L^2$ with $M \ge m$ is
$(L + 1)(L + 2)/2 = \binom{L + 1}{2} + (L + 1)$, which is strictly larger than the paper's
stated count $\binom{L}{2} + L$ for every $L \in \mathbb{N}$ (differing by $L + 1$). -/
theorem card_indicatorPairsFinset_gt_choose_add (L : ℕ) :
    Nat.choose L 2 + L < (indicatorPairsFinset L).card := by
  rw [card_indicatorPairsFinset_eq]
  have h2 : 2 * (Nat.choose L 2 + L) ≤ L * (L - 1) + 2 * L := by
    rw [Nat.choose_two_right]
    have hm := Nat.mul_div_le (L * (L - 1)) 2
    omega
  have h1 : L * (L - 1) + 2 * L < (L + 1) * (L + 2) := by
    cases L with
    | zero => norm_num
    | succ k =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have heven : 2 * ((L + 1) * (L + 2) / 2) = (L + 1) * (L + 2) := by
    have hd : 2 ∣ (L + 1) * (L + 2) := by
      rcases Nat.even_or_odd' (L + 1) with ⟨m, hm | hm⟩
      · exact ⟨m * (L + 2), by rw [hm]; ring⟩
      · refine ⟨(L + 1) * (m + 1), ?_⟩
        have h2' : L + 2 = 2 * (m + 1) := by omega
        rw [h2']
        ring
    exact Nat.mul_div_cancel' hd
  omega

/-- Witness sequence $u = [1, 1/2] \in \mathcal{G}_2^2$ at resolution $L = 2$ separating the
stack indicator functional $F_{(1/2, 0)}$ from the genuine sequential Preisach relay
$\hat{\gamma}_{1/2, 0}$ (Section 4.1, Remark 11). -/
@[expose]
def relaySeparationSeq : GridSeq 2 :=
  ⟨[⟨⟨2, by omega⟩⟩, ⟨⟨1, by omega⟩⟩], by simp⟩

/-- Definitional characterization of `relaySeparationSeq`. -/
lemma relaySeparationSeq_def :
    relaySeparationSeq = ⟨[⟨⟨2, by omega⟩⟩, ⟨⟨1, by omega⟩⟩], by simp⟩ := rfl

/-- Remark 11 (Section 4.1, lines 370–379): at resolution $L = 2$, for threshold pair
$(M, m) = (1/2, 0)$ and sequence $u = [1, 1/2]$ (`relaySeparationSeq`), the extremum stack is
$\Pi_1(u) = [(1, 1/2)]$, so the stack indicator functional evaluates to
$F_{(1/2, 0)}[u](1) = 0$ whereas the genuine sequential Preisach relay evaluates to
$\hat{\gamma}_{1/2, 0}[u](1) = 1$; hence
`indicatorFunctional (1/2, 0) ≠ seqPreisachRelay (1/2) 0`. -/
theorem indicatorFunctional_ne_seqPreisachRelay :
    extremumStack relaySeparationSeq = [(⟨⟨2, by omega⟩⟩, ⟨⟨1, by omega⟩⟩)] ∧
      indicatorFunctional ((⟨⟨1, by omega⟩⟩ : GridPoint 2), (⟨⟨0, by omega⟩⟩ : GridPoint 2))
        relaySeparationSeq = 0 ∧
      seqPreisachRelay (L := 2) (1 / 2 : ℝ) (0 : ℝ) relaySeparationSeq = 1 ∧
      indicatorFunctional ((⟨⟨1, by omega⟩⟩ : GridPoint 2), (⟨⟨0, by omega⟩⟩ : GridPoint 2)) ≠
        seqPreisachRelay (L := 2) (1 / 2 : ℝ) (0 : ℝ) := by
  have hlt : (⟨⟨1, by omega⟩⟩ : GridPoint 2) < ⟨⟨2, by omega⟩⟩ := by
    rw [GridPoint.lt_iff_index]; decide
  have hne : (⟨⟨1, by omega⟩⟩ : GridPoint 2) ≠ ⟨⟨2, by omega⟩⟩ := ne_of_lt hlt
  have hnlt : ¬ ((⟨⟨2, by omega⟩⟩ : GridPoint 2) < ⟨⟨1, by omega⟩⟩) := not_lt_of_gt hlt
  have hstack : extremumStack relaySeparationSeq = [(⟨⟨2, by omega⟩⟩, ⟨⟨1, by omega⟩⟩)] := by
    rw [extremumStack_def, runStack_def, relaySeparationSeq_def, GridSeq.head_def, GridSeq.tail_def]
    simp only [List.head_cons, List.tail_cons, List.foldl_cons, List.foldl_nil, stackStep_def, hne,
      hnlt, ↓reduceIte, finalizeStack_def, popWhileMin_nil, List.reverse_singleton]
  have hnotmem :
      ((⟨⟨1, by omega⟩⟩ : GridPoint 2), (⟨⟨0, by omega⟩⟩ : GridPoint 2)) ∉
        extremumStack relaySeparationSeq := by
    rw [hstack, List.mem_singleton]
    intro heq
    have hfst := congrArg (fun p : GridPoint 2 × GridPoint 2 ↦ p.1.index.1) heq
    simp at hfst
  have hind :
      indicatorFunctional ((⟨⟨1, by omega⟩⟩ : GridPoint 2), (⟨⟨0, by omega⟩⟩ : GridPoint 2))
        relaySeparationSeq = 0 := by
    rw [indicatorFunctional_def, ite_eq_right_iff]
    exact fun h ↦ absurd h hnotmem
  have hrel : seqPreisachRelay (L := 2) (1 / 2 : ℝ) (0 : ℝ) relaySeparationSeq = 1 := by
    have h2 : (⟨⟨2, by omega⟩⟩ : GridPoint 2).toReal = 1 := by
      rw [GridPoint.toReal_def]; norm_num
    have h1 : (⟨⟨1, by omega⟩⟩ : GridPoint 2).toReal = 1 / 2 := by
      rw [GridPoint.toReal_def]; norm_num
    rw [seqPreisachRelay_def, seqPreisachRelayBool_def, relaySeparationSeq_def]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h2, h1]
    rw [seqRelayStep_def, seqRelayStep_def]
    norm_num
  refine ⟨hstack, hind, hrel, fun h ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := by
    calc
      (0 : ℝ) =
          indicatorFunctional ((⟨⟨1, by omega⟩⟩ : GridPoint 2), (⟨⟨0, by omega⟩⟩ : GridPoint 2))
            relaySeparationSeq := hind.symm
      _ = seqPreisachRelay (L := 2) (1 / 2 : ℝ) (0 : ℝ) relaySeparationSeq :=
          congr_fun h relaySeparationSeq
      _ = 1 := hrel
  norm_num at h01

end IndicatorFamily

/-! ### Part 2: Section 4.2 — Stack Reconstruction -/

section StackReconstruction

/-- All grid points of $\mathcal{G}_L$ listed in strictly decreasing order
$[1, (L-1)/L, \ldots, 0]$. -/
@[expose]
def gridPointsDesc (L : ℕ) : List (GridPoint L) :=
  ((List.finRange (L + 1)).reverse).map GridPoint.mk

/-- Definitional characterization of `gridPointsDesc`. -/
lemma gridPointsDesc_def (L : ℕ) :
    gridPointsDesc L = ((List.finRange (L + 1)).reverse).map GridPoint.mk := rfl

/-- All grid points of $\mathcal{G}_L$ listed in strictly increasing order
$[0, 1/L, \ldots, 1]$. -/
@[expose]
def gridPointsAsc (L : ℕ) : List (GridPoint L) :=
  (List.finRange (L + 1)).map GridPoint.mk

/-- Definitional characterization of `gridPointsAsc`. -/
lemma gridPointsAsc_def (L : ℕ) :
    gridPointsAsc L = (List.finRange (L + 1)).map GridPoint.mk := rfl

/-- Lexicographic enumeration of all grid pairs `(M, m) : GridPoint L × GridPoint L` ordered by
strictly decreasing first coordinate `M` and strictly increasing second coordinate `m`. -/
@[expose]
def allGridPairsDesc (L : ℕ) : List (GridPoint L × GridPoint L) :=
  (gridPointsDesc L).flatMap (fun M ↦ (gridPointsAsc L).map (fun m ↦ (M, m)))

/-- Definitional characterization of `allGridPairsDesc`. -/
lemma allGridPairsDesc_def (L : ℕ) :
    allGridPairsDesc L =
      (gridPointsDesc L).flatMap (fun M ↦ (gridPointsAsc L).map (fun m ↦ (M, m))) := rfl

/-- Canonical ordered list of all grid pairs `(M, m) : GridPoint L × GridPoint L` with `m ≤ M`,
ordered by strictly decreasing `M` and strictly increasing `m`. -/
@[expose]
def validGridPairsDesc (L : ℕ) : List (GridPoint L × GridPoint L) :=
  (allGridPairsDesc L).filter (fun p ↦ decide (p.2 ≤ p.1))

/-- Definitional characterization of `validGridPairsDesc`. -/
lemma validGridPairsDesc_def (L : ℕ) :
    validGridPairsDesc L = (allGridPairsDesc L).filter (fun p ↦ decide (p.2 ≤ p.1)) := rfl

/-- Every grid point `x : GridPoint L` belongs to `gridPointsAsc L`. -/
@[simp]
lemma mem_gridPointsAsc {L : ℕ} (x : GridPoint L) : x ∈ gridPointsAsc L := by
  rw [gridPointsAsc_def, List.mem_map]
  exact ⟨x.index, List.mem_finRange x.index, rfl⟩

/-- Every grid point `x : GridPoint L` belongs to `gridPointsDesc L`. -/
@[simp]
lemma mem_gridPointsDesc {L : ℕ} (x : GridPoint L) : x ∈ gridPointsDesc L := by
  rw [gridPointsDesc_def, List.mem_map]
  exact ⟨x.index, List.mem_reverse.mpr (List.mem_finRange x.index), rfl⟩

/-- Every pair `p : GridPoint L × GridPoint L` belongs to `allGridPairsDesc L`. -/
@[simp]
lemma mem_allGridPairsDesc {L : ℕ} (p : GridPoint L × GridPoint L) :
    p ∈ allGridPairsDesc L := by
  rw [allGridPairsDesc_def, List.mem_flatMap]
  refine ⟨p.1, mem_gridPointsDesc p.1, List.mem_map.mpr ⟨p.2, mem_gridPointsAsc p.2, ?_⟩⟩
  cases p
  rfl

/-- A pair `p : GridPoint L × GridPoint L` belongs to `validGridPairsDesc L` if and only if
`p.2 ≤ p.1`. -/
@[simp, grind =]
lemma mem_validGridPairsDesc {L : ℕ} {p : GridPoint L × GridPoint L} :
    p ∈ validGridPairsDesc L ↔ p.2 ≤ p.1 := by
  rw [validGridPairsDesc_def, List.mem_filter, decide_eq_true_eq]
  simp

/-- `gridPointsAsc L` is strictly increasing. -/
lemma pairwise_gridPointsAsc (L : ℕ) : List.Pairwise (· < ·) (gridPointsAsc L) := by
  rw [gridPointsAsc_def, List.pairwise_map]
  exact List.pairwise_lt_finRange (L + 1)

/-- `gridPointsDesc L` is strictly decreasing. -/
lemma pairwise_gridPointsDesc (L : ℕ) : List.Pairwise (· > ·) (gridPointsDesc L) := by
  rw [gridPointsDesc_def, List.pairwise_map, List.pairwise_reverse]
  exact List.pairwise_lt_finRange (L + 1)

private lemma pairwise_flatMap_pairs {L : ℕ} (l₁ l₂ : List (GridPoint L))
    (hl₁ : List.Pairwise (· > ·) l₁) (hl₂ : List.Pairwise (· < ·) l₂) :
    List.Pairwise (fun a b : GridPoint L × GridPoint L ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))
      (l₁.flatMap (fun M ↦ l₂.map (fun m ↦ (M, m)))) := by
  induction l₁ with
  | nil => simp
  | cons M rest ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hl₁.tail, ?_⟩
    · rw [List.pairwise_map]
      exact hl₂.imp fun h ↦ Or.inr ⟨rfl, h⟩
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨m₁, _, rfl⟩
      rcases List.mem_flatMap.mp hb with ⟨M', hM', hb'⟩
      rcases List.mem_map.mp hb' with ⟨m₂, _, rfl⟩
      exact Or.inl ((List.pairwise_cons.mp hl₁).1 M' hM')

/-- `allGridPairsDesc L` is pairwise ordered by decreasing first coordinate and increasing second
coordinate. -/
lemma pairwise_allGridPairsDesc (L : ℕ) :
    List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) (allGridPairsDesc L) := by
  rw [allGridPairsDesc_def]
  exact pairwise_flatMap_pairs (gridPointsDesc L) (gridPointsAsc L)
    (pairwise_gridPointsDesc L) (pairwise_gridPointsAsc L)

/-- `validGridPairsDesc L` is pairwise ordered by decreasing first coordinate and increasing
second coordinate. -/
theorem pairwise_validGridPairsDesc (L : ℕ) :
    List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) (validGridPairsDesc L) := by
  rw [validGridPairsDesc_def]
  exact (pairwise_allGridPairsDesc L).filter _

private lemma gridPairsOrder_irrefl {L : ℕ} (a : GridPoint L × GridPoint L) :
    ¬ (a.1 < a.1 ∨ (a.1 = a.1 ∧ a.2 < a.2)) := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma gridPairsOrder_asymm {L : ℕ} {a b : GridPoint L × GridPoint L}
    (hab : b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) :
    ¬ (a.1 < b.1 ∨ (b.1 = a.1 ∧ b.2 < a.2)) := by
  rintro (hba | ⟨heq, hba⟩)
  · rcases hab with hab | ⟨heq, _⟩
    · exact lt_asymm hab hba
    · rw [heq] at hba
      exact lt_irrefl _ hba
  · rcases hab with hab | ⟨_, hab⟩
    · rw [heq] at hab
      exact lt_irrefl _ hab
    · exact lt_asymm hab hba

/-- Any two lists `l₁ l₂ : List (GridPoint L × GridPoint L)` satisfying
`List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))` with the same elements are
equal. -/
theorem eq_of_pairwise_gridPairsDesc {L : ℕ} {l₁ l₂ : List (GridPoint L × GridPoint L)}
    (h₁ : List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) l₁)
    (h₂ : List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) l₂)
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b ys =>
      have hb : b ∈ ([] : List (GridPoint L × GridPoint L)) := (hmem b).mpr (by simp)
      cases hb
  | cons a xs ih =>
    cases l₂ with
    | nil =>
      have ha : a ∈ ([] : List (GridPoint L × GridPoint L)) := (hmem a).mp (by simp)
      cases ha
    | cons b ys =>
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (by simp)) with rfl | ha_ys
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with rfl | hb_xs
          · rfl
          · exfalso
            exact gridPairsOrder_asymm ((List.pairwise_cons.mp h₁).1 b hb_xs)
              ((List.pairwise_cons.mp h₂).1 a ha_ys)
      subst hab
      refine congrArg (List.cons a) (ih h₁.tail h₂.tail fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)
      · have hpne : p ≠ a := by
          rintro rfl
          exact gridPairsOrder_irrefl p ((List.pairwise_cons.mp h₁).1 p hp)
        rcases List.mem_cons.mp ((hmem p).mp (List.mem_cons_of_mem a hp)) with rfl | hp_ys
        · exact False.elim (hpne rfl)
        · exact hp_ys
      · have hpne : p ≠ a := by
          rintro rfl
          exact gridPairsOrder_irrefl p ((List.pairwise_cons.mp h₂).1 p hp)
        rcases List.mem_cons.mp ((hmem p).mpr (List.mem_cons_of_mem a hp)) with rfl | hp_xs
        · exact False.elim (hpne rfl)
        · exact hp_xs

/-- Filtering `validGridPairsDesc L` by any Boolean predicate `P` that agrees with membership in
a valid extremum stack `s` on all pairs `p` with `p.2 ≤ p.1` recovers `s` exactly. -/
theorem filter_validGridPairsDesc_eq_of_isValid {L : ℕ}
    {s : List (GridPoint L × GridPoint L)} (hs : IsValidExtremumStack s)
    (P : GridPoint L × GridPoint L → Bool)
    (hP : ∀ p, p.2 ≤ p.1 → (P p = true ↔ p ∈ s)) :
    (validGridPairsDesc L).filter P = s := by
  rcases isValidExtremumStack_iff.mp hs with ⟨hmax, _, hlt⟩
  have hs_pair : List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) s :=
    (List.pairwise_map.mp hmax).imp Or.inl
  refine eq_of_pairwise_gridPairsDesc ((pairwise_validGridPairsDesc L).filter P) hs_pair fun p ↦ ?_
  rw [List.mem_filter, mem_validGridPairsDesc]
  refine ⟨fun ⟨hle, hPp⟩ ↦ (hP p hle).mp hPp, fun hps ↦ ?_⟩
  have hle : p.2 ≤ p.1 := (hlt p hps).le
  exact ⟨hle, (hP p hle).mpr hps⟩

/-- Reconstructs an extremum stack from its rational indicator table
`ind : GridPoint L × GridPoint L → ℚ` by filtering `validGridPairsDesc L` for pairs with
`ind p = 1`. -/
@[expose]
def reconstructStack {L : ℕ} (ind : GridPoint L × GridPoint L → ℚ) :
    List (GridPoint L × GridPoint L) :=
  (validGridPairsDesc L).filter (fun p ↦ decide (ind p = 1))

/-- Definitional characterization of `reconstructStack`. -/
lemma reconstructStack_def {L : ℕ} (ind : GridPoint L × GridPoint L → ℚ) :
    reconstructStack ind = (validGridPairsDesc L).filter (fun p ↦ decide (ind p = 1)) := rfl

/-- For every grid sequence `u : GridSeq L`, `reconstructStack` applied to the rational indicator
family `p ↦ indicatorFunctionalRat p u` recovers `extremumStack u`. -/
@[simp]
theorem reconstructStack_indicatorFunctionalRat {L : ℕ} (u : GridSeq L) :
    reconstructStack (fun p ↦ indicatorFunctionalRat p u) = extremumStack u := by
  rw [reconstructStack_def]
  refine filter_validGridPairsDesc_eq_of_isValid (extremumStack_isValid u) _ fun p _ ↦ ?_
  rw [decide_eq_true_eq, indicatorFunctionalRat_eq_one_iff]

/-- Total computability of filtering a fixed list by a family of computable predicates. -/
lemma computable_filter_list {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → α → Bool} (hP : ∀ x : β, Computable (P x)) (l : List β) :
    Computable (fun a : α ↦ l.filter (fun x ↦ P x a)) := by
  induction l with
  | nil => exact Computable.const []
  | cons x rest ih =>
    refine (Computable.cond (hP x)
      (Primrec.list_cons.to_comp.comp (Computable.const x) ih) ih).of_eq fun a ↦ ?_
    rw [List.filter_cons]
    cases P x a <;> rfl

/-- Lemma (`\label{lem:recon}`, rational form): if a representation `R : GridSeq L → S` into a
`Primcodable` carrier `S` suffices to compute every rational rate-independent functional
$F \in \mathcal{R}_{\mathbb{Q}}$, then there exists a total computable function
$\Phi : S \to \mathrm{List}(\mathcal{G}_L \times \mathcal{G}_L)$ such that
$\Phi(R(u)) = \Pi_n(u)$ for all $u \in \mathcal{G}_L^+$. -/
theorem stack_reconstruction {L : ℕ} {S : Type*} [Primcodable S] (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℚ, IsInClassRRat L F →
      ∃ g : S → ℚ, Computable g ∧ ∀ u : GridSeq L, F u = g (R u)) :
    ∃ Φ : S → List (GridPoint L × GridPoint L),
      Computable Φ ∧ ∀ u : GridSeq L, Φ (R u) = extremumStack u := by
  choose g hg_comp hg_eq using fun p : GridPoint L × GridPoint L ↦
    hR (indicatorFunctionalRat p) (indicatorFunctionalRat_isInClassRRat p)
  refine ⟨fun s ↦ reconstructStack (fun p ↦ g p s), ?_, fun u ↦ ?_⟩
  · have hP : ∀ p : GridPoint L × GridPoint L,
        Computable (fun s : S ↦ decide (g p s = 1)) := by
      intro p
      have hdec : Primrec (fun q : ℚ ↦ decide (q = 1)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℚ))).decide
      exact hdec.to_comp.comp (hg_comp p)
    exact computable_filter_list hP (validGridPairsDesc L)
  · dsimp only
    have hfun : (fun p ↦ g p (R u)) = (fun p ↦ indicatorFunctionalRat p u) :=
      funext fun p ↦ (hg_eq p u).symm
    rw [hfun, reconstructStack_indicatorFunctionalRat]

/-- Computable threshold predicate `decide ((1 / 2 : ℚ) < q)` reusing
`Computability.computablePred_rat_lt`. -/
@[expose]
def ratGtHalfBool (q : ℚ) : Bool := decide ((1 / 2 : ℚ) < q)

/-- `ratGtHalfBool` is computable via `Computability.computablePred_rat_lt`. -/
lemma computable_ratGtHalfBool : Computable ratGtHalfBool := by
  obtain ⟨hdec, hlt⟩ := Computability.computablePred_rat_lt
  have hcomp : Computable (fun q : ℚ ↦ @decide ((1 / 2 : ℚ) < q) (hdec ((1 / 2 : ℚ), q))) :=
    hlt.comp ((Computable.const (1 / 2 : ℚ)).pair Computable.id)
  refine hcomp.of_eq fun q ↦ ?_
  rw [ratGtHalfBool]
  congr 1

/-- If `q` approximates `1 : ℝ` within `2^(-2) = 1/4`, then `ratGtHalfBool q = true`. -/
lemma ratGtHalfBool_eq_true_of_near_one {q : ℚ}
    (hq : |(1 : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-(2 : ℤ))) :
    ratGtHalfBool q = true := by
  have hquarter : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
  rw [hquarter] at hq
  have hgt_real : ((1 / 2 : ℚ) : ℝ) < (q : ℝ) := by
    push_cast
    linarith [(abs_le.mp hq).2]
  have hgt_rat : (1 / 2 : ℚ) < q := Rat.cast_lt.mp hgt_real
  rw [ratGtHalfBool, decide_eq_true_eq]
  exact hgt_rat

/-- If `q` approximates `0 : ℝ` within `2^(-2) = 1/4`, then `ratGtHalfBool q = false`. -/
lemma ratGtHalfBool_eq_false_of_near_zero {q : ℚ}
    (hq : |(0 : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-(2 : ℤ))) :
    ratGtHalfBool q = false := by
  have hquarter : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
  rw [hquarter] at hq
  have hle_real : (q : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp hq).1]
  have hle_rat : q ≤ (1 / 2 : ℚ) := Rat.cast_le.mp hle_real
  rw [ratGtHalfBool, decide_eq_false_iff_not]
  exact not_lt_of_ge hle_rat

/-- Lemma (`\label{lem:recon}`, real form): if a representation `R : GridSeq L → S` into a
`Primcodable` carrier `S` suffices to compute every real-valued rate-independent functional
$F \in \mathcal{R}$ (to precision $2^{-k}$ for all $k \in \mathbb{N}$), then there exists a total
computable function $\Phi : S \to \mathrm{List}(\mathcal{G}_L \times \mathcal{G}_L)$ such that
$\Phi(R(u)) = \Pi_n(u)$ for all $u \in \mathcal{G}_L^+$. -/
theorem stack_reconstruction_real {L : ℕ} {S : Type*} [Primcodable S] (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℝ, IsInClassR L F →
      ∃ g : S → ℕ → ℚ, Computable₂ g ∧
        ∀ (u : GridSeq L) (k : ℕ), |F u - (g (R u) k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ Φ : S → List (GridPoint L × GridPoint L),
      Computable Φ ∧ ∀ u : GridSeq L, Φ (R u) = extremumStack u := by
  choose g hg_comp hg_approx using fun p : GridPoint L × GridPoint L ↦
    hR (indicatorFunctional p) (indicatorFunctional_isInClassR p)
  let P (p : GridPoint L × GridPoint L) (s : S) : Bool := ratGtHalfBool (g p s 2)
  have hP_comp : ∀ p : GridPoint L × GridPoint L, Computable (P p) := fun p ↦
    computable_ratGtHalfBool.comp ((hg_comp p).comp Computable.id (Computable.const 2))
  refine ⟨fun s ↦ (validGridPairsDesc L).filter (fun p ↦ P p s),
    computable_filter_list hP_comp (validGridPairsDesc L), fun u ↦ ?_⟩
  refine filter_validGridPairsDesc_eq_of_isValid (extremumStack_isValid u)
    (fun p ↦ P p (R u)) fun p _ ↦ ?_
  dsimp only [P]
  have hap := hg_approx p u 2
  rw [indicatorFunctional_def] at hap
  by_cases hmem : p ∈ extremumStack u
  · simp only [hmem, ↓reduceIte] at hap
    simp [hmem, ratGtHalfBool_eq_true_of_near_one hap]
  · simp only [hmem, ↓reduceIte] at hap
    simp [hmem, ratGtHalfBool_eq_false_of_near_zero hap]

/-- Prefix-free Kolmogorov complexity lower bound for any sufficient representation `R`: under
the hypothesis of `stack_reconstruction`,
there exists a constant `C : ℕ` such that $K(\Pi_n(u)) \le K(R(u)) + C$. -/
theorem stackComplexity_le_of_representation {L : ℕ} {S : Type*} [Primcodable S]
    (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℚ, IsInClassRRat L F →
      ∃ g : S → ℚ, Computable g ∧ ∀ u : GridSeq L, F u = g (R u)) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (extremumStack u) ≤ prefixComplexityEnc (R u) + C := by
  obtain ⟨Φ, hΦ_comp, hΦ_eq⟩ := stack_reconstruction R hR
  obtain ⟨C, hC⟩ := prefixComplexityEnc_map_le hΦ_comp
  refine ⟨C, fun u ↦ ?_⟩
  rw [stackComplexity_def, ← hΦ_eq u]
  exact hC (R u)

/-- Prefix-free Kolmogorov complexity lower bound for any representation `R` sufficient for real
computable rate-independent functionals `F ∈ IsInClassR L`. -/
theorem stackComplexity_le_of_representation_real {L : ℕ} {S : Type*} [Primcodable S]
    (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℝ, IsInClassR L F →
      ∃ g : S → ℕ → ℚ, Computable₂ g ∧
        ∀ (u : GridSeq L) (k : ℕ), |F u - (g (R u) k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (extremumStack u) ≤ prefixComplexityEnc (R u) + C := by
  obtain ⟨Φ, hΦ_comp, hΦ_eq⟩ := stack_reconstruction_real R hR
  obtain ⟨C, hC⟩ := prefixComplexityEnc_map_le hΦ_comp
  refine ⟨C, fun u ↦ ?_⟩
  rw [stackComplexity_def, ← hΦ_eq u]
  exact hC (R u)

end StackReconstruction

/-! ### Part 3: Section 4.2 — Minimality Theorem -/

section MinimalityTheorem

/-- Chosen rate-independent Kleene code computing `indicatorFunctionalBool q` on `GridSeq L`. -/
noncomputable def indicatorCode (L : ℕ) (q : GridPoint L × GridPoint L) : Nat.Partrec.Code :=
  Classical.choose
    (exists_isRateIndependentCode_of_computable
      (isRateIndependent_indicatorFunctionalBool q)
      (computable_indicatorFunctionalBool q))

/-- `indicatorCode L q` is a rate-independent Kleene code on `GridSeq L`. -/
lemma isRateIndependentCode_indicatorCode (L : ℕ) (q : GridPoint L × GridPoint L) :
    IsRateIndependentCode L (indicatorCode L q) :=
  (Classical.choose_spec
    (exists_isRateIndependentCode_of_computable
      (isRateIndependent_indicatorFunctionalBool q)
      (computable_indicatorFunctionalBool q))).1

/-- Evaluating `indicatorCode L q` on `@Encodable.encode (GridSeq L) Primcodable.toEncodable u`
returns `Part.some (@Encodable.encode Bool Primcodable.toEncodable (indicatorFunctionalBool q u))`.
-/
lemma eval_indicatorCode (L : ℕ) (q : GridPoint L × GridPoint L) (u : GridSeq L) :
    (indicatorCode L q).eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
      Part.some (@Encodable.encode Bool Primcodable.toEncodable (indicatorFunctionalBool q u)) :=
  (Classical.choose_spec
    (exists_isRateIndependentCode_of_computable
      (isRateIndependent_indicatorFunctionalBool q)
      (computable_indicatorFunctionalBool q))).2 u

/-- Sequentially queries a universal $\mathcal{R}$-query program `p : List Bool` on the indicator
codes `indicatorCode L q` across a list of grid pairs `qs`, collecting those pairs `q` whose
decoded Boolean response is `some true`. -/
@[expose]
noncomputable def evalIndicatorsMachine (L : ℕ) (p : List Bool) :
    List (GridPoint L × GridPoint L) → Part (List (GridPoint L × GridPoint L))
  | [] => Part.some []
  | q :: rest =>
    (Computability.univPrefixMachine p (encodeWord (indicatorCode L q))).bind fun w ↦
      (evalIndicatorsMachine L p rest).map fun tail ↦
        if decodeWord Bool w = some true then q :: tail else tail

/-- `evalIndicatorsMachine` on `q :: rest`. -/
@[simp, grind =]
lemma evalIndicatorsMachine_cons (L : ℕ) (p : List Bool) (q : GridPoint L × GridPoint L)
    (rest : List (GridPoint L × GridPoint L)) :
    evalIndicatorsMachine L p (q :: rest) =
      (Computability.univPrefixMachine p (encodeWord (indicatorCode L q))).bind fun w ↦
        (evalIndicatorsMachine L p rest).map fun tail ↦
          if decodeWord Bool w = some true then q :: tail else tail := rfl

private lemma partrec_evalIndicatorsMachine (L : ℕ)
    (qs : List (GridPoint L × GridPoint L)) :
    Partrec (fun p : List Bool ↦ evalIndicatorsMachine L p qs) := by
  induction qs with
  | nil => exact (Computable.const ([] : List (GridPoint L × GridPoint L))).partrec
  | cons q rest ih =>
    have hq : Partrec (fun p : List Bool ↦
        Computability.univPrefixMachine p (encodeWord (indicatorCode L q))) :=
      Partrec₂.comp
        (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
        Computable.id (Computable.const (encodeWord (indicatorCode L q)))
    have hrest : Partrec (fun pw : List Bool × List Bool ↦
        evalIndicatorsMachine L pw.1 rest) :=
      ih.comp Computable.fst
    have hcond : Primrec (fun x : (List Bool × List Bool) × List (GridPoint L × GridPoint L) ↦
        decide (decodeWord Bool x.1.2 = some true)) :=
      (Primrec.eq.comp
        ((primrec_decodeWord Bool).comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const (some true))).decide
    have hcomb : Computable₂ (fun (pw : List Bool × List Bool)
        (tail : List (GridPoint L × GridPoint L)) ↦
        if decodeWord Bool pw.2 = some true then q :: tail else tail) := by
      have hcomb1 : Primrec (fun x : (List Bool × List Bool) ×
          List (GridPoint L × GridPoint L) ↦
          if decodeWord Bool x.1.2 = some true then q :: x.2 else x.2) :=
        (Primrec.cond hcond
          (Primrec.list_cons.comp (Primrec.const q) Primrec.snd) Primrec.snd).of_eq fun x ↦ by
          by_cases h : decodeWord Bool x.1.2 = some true <;> simp [h]
      exact hcomb1.to_comp.to₂
    exact (Partrec.bind hq (Partrec.map hrest hcomb).to₂).of_eq fun p ↦ by
      rw [evalIndicatorsMachine_cons]

private lemma evalIndicatorsMachine_of_answersAllRQueries {L : ℕ} {u : GridSeq L}
    {p : List Bool} (hp : AnswersAllRQueries L u p)
    (qs : List (GridPoint L × GridPoint L)) :
    evalIndicatorsMachine L p qs =
      Part.some (qs.filter (fun q ↦ indicatorFunctionalBool q u)) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    rw [evalIndicatorsMachine_cons,
      answersAllRQueries_iff.mp hp (indicatorCode L q) (isRateIndependentCode_indicatorCode L q),
      eval_indicatorCode, Part.map_some, ← encodeWord_def, Part.bind_some, ih, Part.map_some,
      decodeWord_encodeWord, List.filter_cons]
    cases indicatorFunctionalBool q u <;> simp

/-- Prefix-free stack reconstruction machine for Theorem `\label{thm:main}`: runs
`Computability.univPrefixMachine p (encodeWord (indicatorCode L (⊥, ⊥)))` to enforce prefix-freeness
of halting programs `p`, then queries `evalIndicatorsMachine L p (validGridPairsDesc L)` and encodes
the reconstructed extremum stack via `encodeWord`. -/
@[expose]
noncomputable def reconPrefixMachine (L : ℕ) (p _ : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine p (encodeWord (indicatorCode L (⊥, ⊥)))).bind fun _ ↦
    (evalIndicatorsMachine L p (validGridPairsDesc L)).map encodeWord

/-- Definitional characterization of `reconPrefixMachine`. -/
lemma reconPrefixMachine_def (L : ℕ) (p y : List Bool) :
    reconPrefixMachine L p y =
      (Computability.univPrefixMachine p (encodeWord (indicatorCode L (⊥, ⊥)))).bind fun _ ↦
        (evalIndicatorsMachine L p (validGridPairsDesc L)).map encodeWord := rfl

/-- For every grid resolution `L`, `reconPrefixMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_reconPrefixMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (reconPrefixMachine L) := by
  have h0 : Partrec (fun py : List Bool × List Bool ↦
      Computability.univPrefixMachine py.1 (encodeWord (indicatorCode L (⊥, ⊥)))) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const (encodeWord (indicatorCode L (⊥, ⊥))))
  have h1 : Partrec (fun pyw : (List Bool × List Bool) × List Bool ↦
      (evalIndicatorsMachine L pyw.1.1 (validGridPairsDesc L)).map encodeWord) :=
    Partrec.map
      ((partrec_evalIndicatorsMachine L (validGridPairsDesc L)).comp
        (Computable.fst.comp Computable.fst))
      (computable_encodeWord.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (reconPrefixMachine L) :=
    Computability.isPlainMachine_iff.mpr ((Partrec.bind h0 h1.to₂).of_eq fun _ ↦ rfl)
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ p₁ hp₁ p₂ hp₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
        (encodeWord (indicatorCode L (⊥, ⊥))) p₁ hp₁.fst p₂ hp₂.fst hpref⟩

/-- Whenever `p` answers all $\mathcal{R}$-queries for `u : GridSeq L`,
`reconPrefixMachine L p y` outputs `encodeWord (extremumStack u)`. -/
theorem reconPrefixMachine_of_answersAllRQueries {L : ℕ} {u : GridSeq L} {p : List Bool}
    (hp : AnswersAllRQueries L u p) (y : List Bool) :
    reconPrefixMachine L p y = Part.some (encodeWord (extremumStack u)) := by
  rw [reconPrefixMachine_def,
    answersAllRQueries_iff.mp hp (indicatorCode L (⊥, ⊥))
      (isRateIndependentCode_indicatorCode L (⊥, ⊥)),
    eval_indicatorCode, Part.map_some, Part.bind_some,
    evalIndicatorsMachine_of_answersAllRQueries hp (validGridPairsDesc L), Part.map_some,
    filter_validGridPairsDesc_eq_of_isValid (extremumStack_isValid u)
      (fun q ↦ indicatorFunctionalBool q u) (fun q _ ↦ indicatorFunctionalBool_eq_true_iff)]

/-- Lower bound of Theorem `\label{thm:main}`:
$K(\Pi_n(u)) \le K_{\mathcal{R}}(u_{0:n}) + O(1)$. -/
theorem stackComplexity_le_queryComplexityR_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (extremumStack u) ≤ queryComplexityR L u + C := by
  obtain ⟨C, hC⟩ :=
    Computability.prefixComplexity_le_of_isPrefixFreeMachine
      (isPrefixFreeMachine_reconPrefixMachine L)
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨p, hp_len, hp_ans⟩ := exists_prog_queryComplexityR L u
  have hmem : encodeWord (extremumStack u) ∈ reconPrefixMachine L p [] := by
    rw [reconPrefixMachine_of_answersAllRQueries hp_ans []]
    exact Part.mem_some _
  have hle := hC p (encodeWord (extremumStack u)) hmem
  rw [stackComplexity_def, prefixComplexityEnc_def, ← hp_len]
  exact hle

/-- Asymptotic form of the lower bound in Theorem `\label{thm:main}`:
$K(\Pi_n(u)) \le^+ K_{\mathcal{R}}(u_{0:n})$ on `GridSeq L`. -/
theorem asymptoticLe_stackComplexity_queryComplexityR (L : ℕ) :
    (fun u : GridSeq L ↦ stackComplexity (extremumStack u)) ≤⁺ queryComplexityR L :=
  Computability.asymptoticLe_iff.mpr (stackComplexity_le_queryComplexityR_add L)

/-- Theorem: the extremum stack $\Pi_n(u)$ is a minimal
sufficient statistic for the class $\mathcal{R}$ of computable rate-independent functionals in the
sense of Kolmogorov complexity; there exists a uniform constant $C \in \mathbb{N}$ (depending only
on the grid resolution `L`) such that
$K(\Pi_n(u)) \le K_{\mathcal{R}}(u_{0:n}) + C$ and
$K_{\mathcal{R}}(u_{0:n}) \le K(\Pi_n(u)) + C$ for every $u \in \mathcal{G}_L^+$. -/
theorem extremumStack_minimal_sufficient (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (extremumStack u) ≤ queryComplexityR L u + C ∧
        queryComplexityR L u ≤ stackComplexity (extremumStack u) + C := by
  obtain ⟨C₁, hC₁⟩ := stackComplexity_le_queryComplexityR_add L
  obtain ⟨C₂, hC₂⟩ := queryComplexityR_le_stackComplexity_add L
  refine ⟨max C₁ C₂, fun u ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ u).trans (Nat.add_le_add_left (le_max_left C₁ C₂) _)
  · exact (hC₂ u).trans (Nat.add_le_add_left (le_max_right C₁ C₂) _)

/-- Verbatim two-sided integer inequality form of Theorem `\label{thm:main}`:
$K(\Pi_n(u)) - C \le K_{\mathcal{R}}(u_{0:n}) \le K(\Pi_n(u)) + C$ in $\mathbb{Z}$. -/
theorem extremumStack_minimal_sufficient_int (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      (stackComplexity (extremumStack u) : ℤ) - (C : ℤ) ≤ (queryComplexityR L u : ℤ) ∧
        (queryComplexityR L u : ℤ) ≤ (stackComplexity (extremumStack u) : ℤ) + (C : ℤ) := by
  obtain ⟨C, hC⟩ := extremumStack_minimal_sufficient L
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC u
  omega

/-- Asymptotic equality form of Theorem `\label{thm:main}`:
$K_{\mathcal{R}}(u_{0:n}) =^+ K(\Pi_n(u))$ on `GridSeq L`. -/
theorem asymptoticEq_queryComplexityR_stackComplexity (L : ℕ) :
    queryComplexityR L =⁺ (fun u : GridSeq L ↦ stackComplexity (extremumStack u)) :=
  Computability.asymptoticEq_iff.mpr
    ⟨asymptoticLe_queryComplexityR_stackComplexity L,
      asymptoticLe_stackComplexity_queryComplexityR L⟩

/-! #### Cauchy Real-Approximator Minimality Theorem -/

/-- Chosen Cauchy real-approximator code `IsRealClassRCode L` for `indicatorFunctional q`. -/
noncomputable def indicatorRealCode (L : ℕ) (q : GridPoint L × GridPoint L) : Nat.Partrec.Code :=
  Classical.choose (exists_isRealClassRCode_of_isInClassR (indicatorFunctional_isInClassR q))

/-- `indicatorRealCode L q` satisfies `IsRealClassRCode L`. -/
lemma isRealClassRCode_indicatorRealCode (L : ℕ) (q : GridPoint L × GridPoint L) :
    IsRealClassRCode L (indicatorRealCode L q) :=
  (Classical.choose_spec
    (exists_isRealClassRCode_of_isInClassR (indicatorFunctional_isInClassR q))).1

/-- Querying `indicatorRealCode L q` on `(u, 2)` halts at a rational within `2^(-2) = 1/4` of
`indicatorFunctional q u`, so `ratGtHalfBool` recovers `indicatorFunctionalBool q u`. -/
lemma eval_indicatorRealCode_two (L : ℕ) (q : GridPoint L × GridPoint L) (u : GridSeq L) :
    ∃ r : ℚ,
      (indicatorRealCode L q).eval
          (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, 2)) =
        Part.some (@Encodable.encode ℚ Primcodable.toEncodable r) ∧
      ratGtHalfBool r = indicatorFunctionalBool q u := by
  let hspec := (isRealClassRCode_indicatorRealCode L q).2
  let F' := hspec.choose
  obtain ⟨r, hr_eval, hr_approx⟩ := hspec.choose_spec.2 u 2
  have hind : F' u = indicatorFunctional q u := by
    obtain ⟨_, g, _, hg_approx, hg_eval⟩ :=
      Classical.choose_spec
        (exists_isRealClassRCode_of_isInClassR (indicatorFunctional_isInClassR q))
    change ∀ u k,
        (indicatorRealCode L q).eval
            (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
          Part.some (@Encodable.encode ℚ Primcodable.toEncodable (g u k)) at hg_eval
    by_contra hne
    have hpos : (0 : ℝ) < |F' u - indicatorFunctional q u| / 2 :=
      div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨q', hq'1, hq'2⟩ := hspec.choose_spec.2 u k
    rw [hg_eval u k, Part.some_inj] at hq'1
    have hrat_eq : q' = g u k :=
      ((@Encodable.encode_injective ℚ Primcodable.toEncodable).eq_iff.mp hq'1).symm
    rw [hrat_eq] at hq'2
    have h2' := hg_approx u k
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [hpow] at hq'2 h2'
    have htri : |F' u - indicatorFunctional q u| ≤
        |F' u - (g u k : ℝ)| + |(g u k : ℝ) - indicatorFunctional q u| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (g u k : ℝ)] at htri
    linarith
  change |F' u - (r : ℝ)| ≤ (2 : ℝ) ^ (-(2 : ℤ)) at hr_approx
  rw [hind, indicatorFunctional_def] at hr_approx
  refine ⟨r, hr_eval, ?_⟩
  by_cases hmem : q ∈ extremumStack u
  · simp only [hmem, ↓reduceIte] at hr_approx
    simp [hmem, ratGtHalfBool_eq_true_of_near_one hr_approx]
  · simp only [hmem, ↓reduceIte] at hr_approx
    rw [ratGtHalfBool_eq_false_of_near_zero hr_approx,
      indicatorFunctionalBool_eq_false_iff.mpr hmem]

/-- Sequentially queries a universal Cauchy real $\mathcal{R}$-query program `p : List Bool` on
`(indicatorRealCode L q, 2)` across `qs`, retaining pairs whose rational approximation exceeds
`1/2`. -/
@[expose]
noncomputable def evalRealIndicatorsMachine (L : ℕ) (p : List Bool) :
    List (GridPoint L × GridPoint L) → Part (List (GridPoint L × GridPoint L))
  | [] => Part.some []
  | q :: rest =>
    (Computability.univPrefixMachine p (encodeWord (indicatorRealCode L q, (2 : ℕ)))).bind
      fun w ↦ (evalRealIndicatorsMachine L p rest).map fun tail ↦
        match decodeWord ℚ w with
        | some r => if ratGtHalfBool r then q :: tail else tail
        | none => tail

private def decodeRatGtHalf (w : List Bool) : Bool :=
  match decodeWord ℚ w with
  | some r => ratGtHalfBool r
  | none => false

private lemma computable_decodeRatGtHalf : Computable decodeRatGtHalf :=
  (Computable.option_casesOn (computable_decodeWord ℚ) (Computable.const false)
    (computable_ratGtHalfBool.comp Computable.snd).to₂).of_eq fun w ↦ by
    dsimp only [decodeRatGtHalf]
    cases decodeWord ℚ w <;> rfl

private lemma partrec_evalRealIndicatorsMachine (L : ℕ)
    (qs : List (GridPoint L × GridPoint L)) :
    Partrec (fun p : List Bool ↦ evalRealIndicatorsMachine L p qs) := by
  induction qs with
  | nil => exact (Computable.const ([] : List (GridPoint L × GridPoint L))).partrec
  | cons q rest ih =>
    have hq : Partrec (fun p : List Bool ↦
        Computability.univPrefixMachine p (encodeWord (indicatorRealCode L q, (2 : ℕ)))) :=
      Partrec₂.comp
        (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
        Computable.id (Computable.const (encodeWord (indicatorRealCode L q, (2 : ℕ))))
    have hrest : Partrec (fun pw : List Bool × List Bool ↦
        evalRealIndicatorsMachine L pw.1 rest) :=
      ih.comp Computable.fst
    have hcomb : Computable₂ (fun (pw : List Bool × List Bool)
        (tail : List (GridPoint L × GridPoint L)) ↦
        match decodeWord ℚ pw.2 with
        | some r => if ratGtHalfBool r then q :: tail else tail
        | none => tail) := by
      have hcond : Computable (fun x : (List Bool × List Bool) ×
          List (GridPoint L × GridPoint L) ↦ decodeRatGtHalf x.1.2) :=
        computable_decodeRatGtHalf.comp (Computable.snd.comp Computable.fst)
      have hite : Computable (fun x : (List Bool × List Bool) ×
          List (GridPoint L × GridPoint L) ↦
          bif decodeRatGtHalf x.1.2 then q :: x.2 else x.2) :=
        Computable.cond hcond
          (Primrec.list_cons.to_comp.comp (Computable.const q) Computable.snd)
          Computable.snd
      refine Computable₂.mk (hite.of_eq fun x ↦ ?_)
      dsimp only [decodeRatGtHalf]
      cases decodeWord ℚ x.1.2 with
      | none => rfl
      | some r =>
        dsimp only
        cases ratGtHalfBool r <;> rfl
    exact (Partrec.bind hq (Partrec.map hrest hcomb).to₂).of_eq fun _ ↦ rfl

private lemma evalRealIndicatorsMachine_of_answersAllRealRQueries {L : ℕ} {u : GridSeq L}
    {p : List Bool} (hp : AnswersAllRealRQueries L u p)
    (qs : List (GridPoint L × GridPoint L)) :
    evalRealIndicatorsMachine L p qs =
      Part.some (qs.filter (fun q ↦ indicatorFunctionalBool q u)) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨r, hr_eval, hr_bool⟩ := eval_indicatorRealCode_two L q u
    rw [evalRealIndicatorsMachine, hp (indicatorRealCode L q) 2
      (isRealClassRCode_indicatorRealCode L q), hr_eval, Part.map_some, ← encodeWord_def,
      Part.bind_some, ih, Part.map_some, decodeWord_encodeWord, List.filter_cons]
    dsimp only
    rw [hr_bool]

/-- Prefix-free stack reconstruction machine for Cauchy real $\mathcal{R}$-query complexity
(`queryComplexityRealR`). -/
@[expose]
noncomputable def reconRealPrefixMachine (L : ℕ) (p _ : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine p (encodeWord (indicatorRealCode L (⊥, ⊥), (2 : ℕ)))).bind
    fun _ ↦ (evalRealIndicatorsMachine L p (validGridPairsDesc L)).map encodeWord

/-- Definitional characterization of `reconRealPrefixMachine`. -/
lemma reconRealPrefixMachine_def (L : ℕ) (p y : List Bool) :
    reconRealPrefixMachine L p y =
      (Computability.univPrefixMachine p
        (encodeWord (indicatorRealCode L (⊥, ⊥), (2 : ℕ)))).bind fun _ ↦
        (evalRealIndicatorsMachine L p (validGridPairsDesc L)).map encodeWord := rfl

/-- `reconRealPrefixMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_reconRealPrefixMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (reconRealPrefixMachine L) := by
  have h0 : Partrec (fun py : List Bool × List Bool ↦
      Computability.univPrefixMachine py.1
        (encodeWord (indicatorRealCode L (⊥, ⊥), (2 : ℕ)))) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const (encodeWord (indicatorRealCode L (⊥, ⊥), (2 : ℕ))))
  have h1 : Partrec (fun pyw : (List Bool × List Bool) × List Bool ↦
      (evalRealIndicatorsMachine L pyw.1.1 (validGridPairsDesc L)).map encodeWord) :=
    Partrec.map
      ((partrec_evalRealIndicatorsMachine L (validGridPairsDesc L)).comp
        (Computable.fst.comp Computable.fst))
      (computable_encodeWord.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (reconRealPrefixMachine L) :=
    Computability.isPlainMachine_iff.mpr ((Partrec.bind h0 h1.to₂).of_eq fun _ ↦ rfl)
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ p₁ hp₁ p₂ hp₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
        (encodeWord (indicatorRealCode L (⊥, ⊥), (2 : ℕ))) p₁ hp₁.fst p₂ hp₂.fst hpref⟩

/-- Whenever `p` answers all Cauchy real $\mathcal{R}$-queries for `u`,
`reconRealPrefixMachine L p y` outputs `encodeWord (extremumStack u)`. -/
theorem reconRealPrefixMachine_of_answersAllRealRQueries {L : ℕ} {u : GridSeq L}
    {p : List Bool} (hp : AnswersAllRealRQueries L u p) (y : List Bool) :
    reconRealPrefixMachine L p y = Part.some (encodeWord (extremumStack u)) := by
  obtain ⟨r, hr_eval, _⟩ := eval_indicatorRealCode_two L (⊥, ⊥) u
  rw [reconRealPrefixMachine_def,
    hp (indicatorRealCode L (⊥, ⊥)) 2 (isRealClassRCode_indicatorRealCode L (⊥, ⊥)),
    hr_eval, Part.map_some, Part.bind_some,
    evalRealIndicatorsMachine_of_answersAllRealRQueries hp (validGridPairsDesc L), Part.map_some,
    filter_validGridPairsDesc_eq_of_isValid (extremumStack_isValid u)
      (fun q ↦ indicatorFunctionalBool q u) (fun q _ ↦ indicatorFunctionalBool_eq_true_iff)]

/-- Lower bound for Cauchy real $\mathcal{R}$-query complexity:
$K(\Pi_n(u)) \le K_{\mathcal{R}}^{\mathbb{R}}(u_{0:n}) + O(1)$. -/
theorem stackComplexity_le_queryComplexityRealR_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (extremumStack u) ≤ queryComplexityRealR L u + C := by
  obtain ⟨C, hC⟩ :=
    Computability.prefixComplexity_le_of_isPrefixFreeMachine
      (isPrefixFreeMachine_reconRealPrefixMachine L)
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨p, hp_len, hp_ans⟩ := exists_prog_queryComplexityRealR L u
  have hmem : encodeWord (extremumStack u) ∈ reconRealPrefixMachine L p [] := by
    rw [reconRealPrefixMachine_of_answersAllRealRQueries hp_ans []]
    exact Part.mem_some _
  have hle := hC p (encodeWord (extremumStack u)) hmem
  rw [stackComplexity_def, prefixComplexityEnc_def, ← hp_len]
  exact hle

/-- Two-sided minimality theorem in the Cauchy real
$\mathcal{R}$-query complexity model:
$K(\Pi_n(u)) - C \le K_{\mathcal{R}}^{\mathbb{R}}(u_{0:n}) \le K(\Pi_n(u)) + C$. -/
theorem extremumStack_minimal_sufficient_realR (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (extremumStack u) ≤ queryComplexityRealR L u + C ∧
        queryComplexityRealR L u ≤ stackComplexity (extremumStack u) + C := by
  obtain ⟨C₁, hC₁⟩ := stackComplexity_le_queryComplexityRealR_add L
  obtain ⟨C₂, hC₂⟩ := queryComplexityRealR_le_stackComplexity_add L
  refine ⟨max C₁ C₂, fun u ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ u).trans (Nat.add_le_add_left (le_max_left C₁ C₂) _)
  · exact (hC₂ u).trans (Nat.add_le_add_left (le_max_right C₁ C₂) _)

/-- Asymptotic equality form of Theorem `\label{thm:main}` in the Cauchy real query model:
$K_{\mathcal{R}}^{\mathbb{R}}(u_{0:n}) =^+ K(\Pi_n(u))$. -/
theorem asymptoticEq_queryComplexityRealR_stackComplexity (L : ℕ) :
    queryComplexityRealR L =⁺ (fun u : GridSeq L ↦ stackComplexity (extremumStack u)) :=
  Computability.asymptoticEq_iff.mpr
    ⟨asymptoticLe_queryComplexityRealR_stackComplexity L,
      Computability.asymptoticLe_iff.mpr (stackComplexity_le_queryComplexityRealR_add L)⟩

end MinimalityTheorem

end Papers.arxiv_2605_18885

end
