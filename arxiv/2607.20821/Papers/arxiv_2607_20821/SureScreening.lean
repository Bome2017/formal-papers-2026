module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2607_20821.BallCodifference
public import Papers.arxiv_2607_20821.NumericalDesigns

/-!
# Sure Independence Screening Consistency and Ranking Diagnostics (`BCodifCor-SIS`)

Lean 4 formalization of the threshold and top-$d_n$ screening selection sets from Subsection
3.1, Theorem `\label{thm:sure_screening}` and Appendix C,
utility specializations to `ballCodiffAbsSq` and `ballCodiffAbsCorSq`, and the Section 5 ranking
diagnostics $p_a(d)$ and $p_m(j)$ from Mohsen Rezapour and Vahed Maroufy, *Ball-Codifference
Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`), under
`namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.thresholdSelectedSet`, `Papers.arxiv_2607_20821.scoreRank0`,
  `Papers.arxiv_2607_20821.scoreRank`, `Papers.arxiv_2607_20821.strictScoreRank0`,
  `Papers.arxiv_2607_20821.topSelectedSet`, `Papers.arxiv_2607_20821.strictTopSelectedSet`,
  `Papers.arxiv_2607_20821.card_topSelectedSet`: threshold and top-$d$ selection rules and rank
  orderings.
* `Papers.arxiv_2607_20821.active_gt_inactive_of_sep`,
  `Papers.arxiv_2607_20821.thresholdSelectedSet_eq_of_sep`,
  `Papers.arxiv_2607_20821.subset_topSelectedSet_of_sep`,
  `Papers.arxiv_2607_20821.topSelectedSet_eq_of_sep`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_thresholdSelectedSet_eq_active`,
  `Papers.arxiv_2607_20821.exists_threshold_sureScreening`,
  `Papers.arxiv_2607_20821.exists_threshold_sureScreening_of_inf'_sub_sup'_ge`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_topSelectedSet_sure_screening`: deterministic
  Appendix C separation lemmas and probabilistic sure-screening / model-selection consistency
  theorems.
* `Papers.arxiv_2607_20821.tendsto_measureReal_ballCodiffAbsSq_sure_screening`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_ballCodiffAbsCorSq_sure_screening`: specialization
  to inactive predictors via `activePredictors`.
* `Papers.arxiv_2607_20821.retentionProp`, `Papers.arxiv_2607_20821.averageRetentionProp`,
  `Papers.arxiv_2607_20821.expectedRetentionProp`,
  `Papers.arxiv_2607_20821.exactRankRecoveryProb`: Section 5 ranking diagnostics $p_a(d)$ and
  $p_m(j)$ together with $[0, 1]$ bounds and strict-antitone exact recovery theorems.

## Source correspondence

* `ball_codifference.tex`: Subsection `\label{sec:sis}`,
  Theorem `\label{thm:sure_screening}`, Appendix C, and Section 5
  (`\label{sec:numerical}`, diagnostics $p_a(d)$ and $p_m(j)$).

## Formalization Notes

None. Theorem `\label{thm:sure_screening}` uses exact finite-set separation (`Finset.inf'` and
`Finset.sup'` on nonempty active and inactive index sets, or direct pairwise separation when
either set may be empty).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2607_20821

/-! ### 1. Selection Rules and Predictor Rankings -/

section SelectionSets

variable {p : ℕ}

/-- Threshold-selected active predictor set
`\{r : \mathrm{Fin}\,p \mid \eta \le \widehat{\omega}_r\}`. -/
def thresholdSelectedSet (score : Fin p → ℝ) (η : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun r ↦ η ≤ score r

lemma thresholdSelectedSet_def (score : Fin p → ℝ) (η : ℝ) :
    thresholdSelectedSet score η = Finset.univ.filter fun r ↦ η ≤ score r := rfl

@[simp, grind =]
theorem mem_thresholdSelectedSet_iff {score : Fin p → ℝ} {η : ℝ} {r : Fin p} :
    r ∈ thresholdSelectedSet score η ↔ η ≤ score r := by
  simp [thresholdSelectedSet_def]

/-- Zero-based descending rank of predictor `r` under `score`, breaking score ties deterministically
by smaller coordinate index (`s < r`). -/
def scoreRank0 (score : Fin p → ℝ) (r : Fin p) : ℕ :=
  (Finset.univ.filter fun s : Fin p ↦ score r < score s ∨ (score s = score r ∧ s < r)).card

lemma scoreRank0_def (score : Fin p → ℝ) (r : Fin p) :
    scoreRank0 score r =
      (Finset.univ.filter fun s : Fin p ↦ score r < score s ∨ (score s = score r ∧ s < r)).card :=
  rfl

/-- One-based descending rank `rank(X_r) = scoreRank0 score r + 1 ∈ \{1, \dots, p\}`. -/
def scoreRank (score : Fin p → ℝ) (r : Fin p) : ℕ :=
  scoreRank0 score r + 1

lemma scoreRank_def (score : Fin p → ℝ) (r : Fin p) :
    scoreRank score r = scoreRank0 score r + 1 := rfl

/-- Tie-unbroken strict zero-based rank: number of predictors with strictly larger score
than `r`. -/
def strictScoreRank0 (score : Fin p → ℝ) (r : Fin p) : ℕ :=
  (Finset.univ.filter fun s : Fin p ↦ score r < score s).card

lemma strictScoreRank0_def (score : Fin p → ℝ) (r : Fin p) :
    strictScoreRank0 score r = (Finset.univ.filter fun s : Fin p ↦ score r < score s).card := rfl

/-- Top-`d` selected predictor set `\{r : \mathrm{Fin}\,p \mid \mathrm{scoreRank0}\,r < d\}`
having exact cardinality `min d p`. -/
def topSelectedSet (score : Fin p → ℝ) (d : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun r ↦ scoreRank0 score r < d

lemma topSelectedSet_def (score : Fin p → ℝ) (d : ℕ) :
    topSelectedSet score d = Finset.univ.filter fun r ↦ scoreRank0 score r < d := rfl

@[simp, grind =]
theorem mem_topSelectedSet_iff {score : Fin p → ℝ} {d : ℕ} {r : Fin p} :
    r ∈ topSelectedSet score d ↔ scoreRank0 score r < d := by
  simp [topSelectedSet_def]

/-- Tie-unbroken top-`d` selected set
`\{r : \mathrm{Fin}\,p \mid \mathrm{strictScoreRank0}\,r < d\}`. -/
def strictTopSelectedSet (score : Fin p → ℝ) (d : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun r ↦ strictScoreRank0 score r < d

lemma strictTopSelectedSet_def (score : Fin p → ℝ) (d : ℕ) :
    strictTopSelectedSet score d = Finset.univ.filter fun r ↦ strictScoreRank0 score r < d := rfl

@[simp, grind =]
theorem mem_strictTopSelectedSet_iff {score : Fin p → ℝ} {d : ℕ} {r : Fin p} :
    r ∈ strictTopSelectedSet score d ↔ strictScoreRank0 score r < d := by
  simp [strictTopSelectedSet_def]

private def scoreLt (score : Fin p → ℝ) (a b : Fin p) : Prop :=
  score b < score a ∨ (score a = score b ∧ a < b)

private lemma scoreLt_trans (score : Fin p → ℝ) {a b c : Fin p}
    (hab : scoreLt score a b) (hbc : scoreLt score b c) : scoreLt score a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩

private lemma scoreLt_trichotomous (score : Fin p → ℝ) (a b : Fin p) :
    scoreLt score a b ∨ a = b ∨ scoreLt score b a := by
  rcases lt_trichotomy (score b) (score a) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl (Or.inr ⟨h.symm, hab⟩)
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr (Or.inr ⟨h, hab⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private lemma scoreLt_irrefl (score : Fin p → ℝ) (a : Fin p) : ¬ scoreLt score a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma scoreLt_ssubset {score : Fin p → ℝ} {a b : Fin p} (hab : scoreLt score a b) :
    (Finset.univ.filter fun s : Fin p ↦ score a < score s ∨ (score s = score a ∧ s < a)) ⊂
      (Finset.univ.filter fun s : Fin p ↦ score b < score s ∨ (score s = score b ∧ s < b)) := by
  rw [Finset.ssubset_iff_of_subset fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact scoreLt_trans score hs hab]
  refine ⟨a, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hab
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, or_self,
      not_false_eq_true]

theorem scoreRank0_lt_of_score_lt {score : Fin p → ℝ} {r₁ r₂ : Fin p}
    (h : score r₁ < score r₂) : scoreRank0 score r₂ < scoreRank0 score r₁ := by
  simpa only [scoreRank0_def] using
    Finset.card_lt_card (scoreLt_ssubset (score := score) (Or.inl h))

theorem scoreRank0_lt_of_lt_of_eq {score : Fin p → ℝ} {r₁ r₂ : Fin p}
    (heq : score r₁ = score r₂) (h : r₁ < r₂) : scoreRank0 score r₁ < scoreRank0 score r₂ := by
  simpa only [scoreRank0_def] using
    Finset.card_lt_card (scoreLt_ssubset (score := score) (Or.inr ⟨heq, h⟩))

theorem scoreRank0_injective (score : Fin p → ℝ) : Function.Injective (scoreRank0 score) := by
  intro a b hab
  rcases scoreLt_trichotomous score a b with h | rfl | h
  · exact absurd hab (Finset.card_lt_card (scoreLt_ssubset h)).ne
  · rfl
  · exact absurd hab.symm (Finset.card_lt_card (scoreLt_ssubset h)).ne

theorem scoreRank_injective (score : Fin p → ℝ) : Function.Injective (scoreRank score) :=
  fun _ _ h ↦ scoreRank0_injective score (Nat.succ.inj h)

theorem scoreRank0_lt (score : Fin p → ℝ) (r : Fin p) : scoreRank0 score r < p := by
  rw [scoreRank0_def]
  have hsub : (Finset.univ.filter fun s : Fin p ↦
      score r < score s ∨ (score s = score r ∧ s < r)) ⊆ Finset.univ.erase r := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine Finset.mem_erase.mpr ⟨fun hsr ↦ ?_, Finset.mem_univ s⟩
    subst hsr; exact scoreLt_irrefl score s hs
  have hlt : (Finset.univ.erase r : Finset (Fin p)).card < p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    exact Nat.pred_lt r.pos.ne'
  exact (Finset.card_le_card hsub).trans_lt hlt

theorem strictScoreRank0_le_scoreRank0 (score : Fin p → ℝ) (r : Fin p) :
    strictScoreRank0 score r ≤ scoreRank0 score r :=
  Finset.card_le_card fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact Or.inl hs

theorem topSelectedSet_subset_strictTopSelectedSet (score : Fin p → ℝ) (d : ℕ) :
    topSelectedSet score d ⊆ strictTopSelectedSet score d := fun r hr ↦ by
  rw [mem_strictTopSelectedSet_iff]
  exact (strictScoreRank0_le_scoreRank0 score r).trans_lt (mem_topSelectedSet_iff.mp hr)

/-- Exact cardinality of `topSelectedSet score d`: `min d p`. -/
theorem card_topSelectedSet (score : Fin p → ℝ) (d : ℕ) :
    (topSelectedSet score d).card = min d p := by
  have himg : (Finset.univ.image (scoreRank0 score) : Finset ℕ) = Finset.range p := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (scoreRank0_lt score r)
    · rw [Finset.card_image_of_injective _ (scoreRank0_injective score), Finset.card_univ,
        Fintype.card_fin, Finset.card_range]
  have hmap : (topSelectedSet score d).image (scoreRank0 score) = Finset.range (min d p) := by
    ext k
    rw [Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [mem_topSelectedSet_iff] at hr
      exact Finset.mem_range.mpr (lt_min hr (scoreRank0_lt score r))
    · intro hk
      rw [Finset.mem_range] at hk
      have hk_range : k ∈ Finset.range p :=
        Finset.mem_range.mpr (lt_of_lt_of_le hk (min_le_right _ _))
      rw [← himg, Finset.mem_image] at hk_range
      obtain ⟨r, _, rfl⟩ := hk_range
      exact ⟨r, mem_topSelectedSet_iff.mpr (lt_of_lt_of_le hk (min_le_left _ _)), rfl⟩
  rw [← Finset.card_image_of_injective (topSelectedSet score d) (scoreRank0_injective score), hmap,
    Finset.card_range]

end SelectionSets

/-! ### 2. Deterministic Separation and Theorem `\label{thm:sure_screening}` -/

section SureScreeningTheorem

/-- Deterministic Appendix C separation: under population separation `ω s + 2 * c ≤ ω r` for
all active `r ∈ A` and inactive `s ∉ A`, uniform estimation error `|ω_hat r - ω r| ≤ ε`, and
`ε < c`, every active predictor strictly outscores every inactive predictor. -/
theorem active_gt_inactive_of_sep {p : ℕ} {A : Finset (Fin p)} {ω ω_hat : Fin p → ℝ}
    {c ε : ℝ} (hsep : ∀ r ∈ A, ∀ s ∉ A, ω s + 2 * c ≤ ω r)
    (herr : ∀ r : Fin p, |ω_hat r - ω r| ≤ ε) (hec : ε < c) :
    ∀ r ∈ A, ∀ s ∉ A, ω_hat s < ω_hat r := by
  intro r hr s hs
  have hr_lo : ω r - ε ≤ ω_hat r := by linarith [(abs_le.mp (herr r)).1]
  have hs_hi : ω_hat s ≤ ω s + ε := by linarith [(abs_le.mp (herr s)).2]
  linarith [hsep r hr s hs]

/-- Deterministic threshold screening and exact active-set recovery. -/
theorem thresholdSelectedSet_eq_of_sep {p : ℕ} {A : Finset (Fin p)} {ω ω_hat : Fin p → ℝ}
    {ε η : ℝ} (herr : ∀ r : Fin p, |ω_hat r - ω r| ≤ ε)
    (hlo : ∀ s ∉ A, ω s + ε < η) (hhi : ∀ r ∈ A, η ≤ ω r - ε) :
    thresholdSelectedSet ω_hat η = A := by
  ext r
  rw [mem_thresholdSelectedSet_iff]
  constructor
  · intro hη
    by_contra hrA
    have hs_hi : ω_hat r ≤ ω r + ε := by linarith [(abs_le.mp (herr r)).2]
    linarith [hlo r hrA]
  · intro hrA
    have hr_lo : ω r - ε ≤ ω_hat r := by linarith [(abs_le.mp (herr r)).1]
    exact (hhi r hrA).trans hr_lo

/-- Deterministic top-`d` sure screening: if every active predictor strictly outscores every
inactive predictor and `A.card ≤ d`, then `A ⊆ topSelectedSet ω_hat d`. -/
theorem subset_topSelectedSet_of_sep {p : ℕ} {A : Finset (Fin p)} {ω_hat : Fin p → ℝ}
    {d : ℕ} (hgt : ∀ r ∈ A, ∀ s ∉ A, ω_hat s < ω_hat r) (hAd : A.card ≤ d) :
    A ⊆ topSelectedSet ω_hat d := by
  intro r hrA
  rw [mem_topSelectedSet_iff, scoreRank0_def]
  have hsub : (Finset.univ.filter fun s : Fin p ↦
      ω_hat r < ω_hat s ∨ (ω_hat s = ω_hat r ∧ s < r)) ⊆ A.erase r := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine Finset.mem_erase.mpr ⟨fun hsr ↦ ?_, ?_⟩
    · subst hsr; exact scoreLt_irrefl ω_hat s hs
    · by_contra hsA
      have hlt : ω_hat s < ω_hat r := hgt r hrA s hsA
      rcases hs with h1 | ⟨h1, _⟩ <;> linarith
  have hcard : (A.erase r).card < d := by
    rw [Finset.card_erase_of_mem hrA]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨r, hrA⟩
    omega
  exact (Finset.card_le_card hsub).trans_lt hcard

/-- Deterministic top-`d` exact recovery when `d = A.card`. -/
theorem topSelectedSet_eq_of_sep {p : ℕ} {A : Finset (Fin p)} {ω_hat : Fin p → ℝ}
    (hgt : ∀ r ∈ A, ∀ s ∉ A, ω_hat s < ω_hat r) :
    topSelectedSet ω_hat A.card = A := by
  have hsub := subset_topSelectedSet_of_sep hgt le_rfl
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_topSelectedSet]
  exact min_le_left A.card p

/-- Equivalence between `Finset.inf'`/`Finset.sup'` separation on nonempty active/inactive sets and
pairwise separation. -/
theorem inf'_sub_sup'_ge_iff_forall {p : ℕ} {A : Finset (Fin p)}
    (hA : A.Nonempty) (hM : (Finset.univ \ A).Nonempty) (ω : Fin p → ℝ) (t : ℝ) :
    t ≤ A.inf' hA ω - (Finset.univ \ A).sup' hM ω ↔
      ∀ r ∈ A, ∀ s ∉ A, ω s + t ≤ ω r := by
  constructor
  · intro h r hr s hs
    have hr_ge : A.inf' hA ω ≤ ω r := Finset.inf'_le ω hr
    have hs_le : ω s ≤ (Finset.univ \ A).sup' hM ω :=
      Finset.le_sup' ω (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
    linarith
  · intro h
    refine le_sub_iff_add_le.mpr ?_
    rw [Finset.le_inf'_iff]
    intro r hr
    have hsup : (Finset.univ \ A).sup' hM ω ≤ ω r - t := by
      rw [Finset.sup'_le_iff]
      intro s hs
      linarith [h r hr s (Finset.mem_sdiff.mp hs).2]
    linarith

/-- **Threshold Sure-Screening and Model-Selection Consistency**:
under threshold `η n` eventually satisfying `ω n s + ε n < η n ≤ ω n r - ε n` and uniform
estimation `max_r |ω_hat n r ω - ω n r| ≤ ε n` with probability tending to `1`, the threshold
selected set equals `A n` (in particular contains `A n`) with probability tending to `1`. -/
theorem tendsto_measureReal_thresholdSelectedSet_eq_active
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ → ℕ} {A : ∀ n, Finset (Fin (p n))}
    {ω : ∀ n, Fin (p n) → ℝ} {ω_hat : ∀ n, Fin (p n) → Ω n → ℝ}
    {ε η : ℕ → ℝ}
    (hη_lo : ∀ᶠ n in atTop, ∀ s ∉ A n, ω n s + ε n < η n)
    (hη_hi : ∀ᶠ n in atTop, ∀ r ∈ A n, η n ≤ ω n r - ε n)
    (herr : Tendsto (fun n ↦ (P n).real {ω₀ | ∀ r : Fin (p n),
      |ω_hat n r ω₀ - ω n r| ≤ ε n}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω₀ |
      thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n) = A n}) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (P n).real {ω₀ |
      A n ⊆ thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n)}) atTop (𝓝 1) := by
  have heq : Tendsto (fun n ↦ (P n).real {ω₀ |
      thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n) = A n}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ measureReal_le_one)
    filter_upwards [hη_lo, hη_hi] with n hn_lo hn_hi
    refine measureReal_mono fun ω₀ hω₀ ↦ ?_
    exact thresholdSelectedSet_eq_of_sep hω₀ hn_lo hn_hi
  have hsub : Tendsto (fun n ↦ (P n).real {ω₀ |
      A n ⊆ thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n)}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' heq tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono fun ω₀ (hω₀ :
        thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n) = A n) ↦ by
        simp [hω₀])
      (Eventually.of_forall fun n ↦ measureReal_le_one)
  exact ⟨heq, hsub⟩

/-- **Threshold Sure Screening (general active/inactive sets with automatic threshold)**: under
pairwise population separation `ω n s + 2 * c n ≤ ω n r`, `ε n = o(c n)`, and uniform estimation
at probability `→ 1`, there exists a threshold sequence `η n` achieving exact recovery
`P(thresholdSelectedSet = A n) → 1`. -/
theorem exists_threshold_sureScreening
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ → ℕ} {A : ∀ n, Finset (Fin (p n))}
    {ω : ∀ n, Fin (p n) → ℝ} {ω_hat : ∀ n, Fin (p n) → Ω n → ℝ}
    {c ε : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hoc : Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0))
    (hsep : ∀ n, ∀ r ∈ A n, ∀ s ∉ A n, ω n s + 2 * c n ≤ ω n r)
    (herr : Tendsto (fun n ↦ (P n).real {ω₀ | ∀ r : Fin (p n),
      |ω_hat n r ω₀ - ω n r| ≤ ε n}) atTop (𝓝 1)) :
    ∃ η : ℕ → ℝ,
      (∀ᶠ n in atTop, (∀ s ∉ A n, ω n s + ε n < η n) ∧ (∀ r ∈ A n, η n ≤ ω n r - ε n)) ∧
      Tendsto (fun n ↦ (P n).real {ω₀ |
        thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n) = A n}) atTop (𝓝 1) := by
  classical
  let η : ℕ → ℝ := fun n ↦
    if hA : (A n).Nonempty then
      if hM : (Finset.univ \ A n).Nonempty then
        ((Finset.univ \ A n).sup' hM (ω n) + (A n).inf' hA (ω n)) / 2
      else (A n).inf' hA (ω n) - c n
    else if hM : (Finset.univ \ A n).Nonempty then
      (Finset.univ \ A n).sup' hM (ω n) + c n
    else 0
  have hev_lt : ∀ᶠ n in atTop, ε n < c n :=
    ((tendsto_order.mp hoc).2 1 zero_lt_one).mono fun n hn ↦
      (div_lt_one (hc_pos n)).mp hn
  have hmid : ∀ᶠ n in atTop,
      (∀ s ∉ A n, ω n s + ε n < η n) ∧ (∀ r ∈ A n, η n ≤ ω n r - ε n) := by
    filter_upwards [hev_lt] with n hlt
    dsimp only [η]
    split_ifs with hA hM hM'
    · have hgap : 2 * c n ≤ (A n).inf' hA (ω n) - (Finset.univ \ A n).sup' hM (ω n) :=
        (inf'_sub_sup'_ge_iff_forall hA hM (ω n) (2 * c n)).mpr (hsep n)
      refine ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩
      · have hs_le := Finset.le_sup' (ω n) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
        linarith
      · have hr_ge := Finset.inf'_le (ω n) hr
        linarith
    · refine ⟨fun s hs ↦ absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
        (fun hm ↦ hM ⟨s, hm⟩), fun r hr ↦ ?_⟩
      have hr_ge := Finset.inf'_le (ω n) hr
      linarith
    · refine ⟨fun s hs ↦ ?_, fun r hr ↦ absurd ⟨r, hr⟩ hA⟩
      have hs_le := Finset.le_sup' (ω n) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
      linarith
    · refine ⟨fun s hs ↦ ?_, fun r hr ↦ absurd ⟨r, hr⟩ hA⟩
      exact absurd ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩ hM'
  refine ⟨η, hmid, ?_⟩
  exact (tendsto_measureReal_thresholdSelectedSet_eq_active
    (hmid.mono fun _ h ↦ h.1) (hmid.mono fun _ h ↦ h.2) herr).1

/-- **Threshold Sure Screening (`Finset.inf'` / `Finset.sup'` form with automatic midpoint
existence)**: when active and inactive sets are nonempty with `min_{r ∈ A n} ω_r - max_{s ∈ M n}
ω_s ≥ 2 c n`, any sequence `ε n = o(c n)` with uniform estimation at probability `→ 1` admits an
intervening threshold sequence `η n` achieving `P(thresholdSelectedSet = A n) → 1`. -/
theorem exists_threshold_sureScreening_of_inf'_sub_sup'_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ → ℕ} {A : ∀ n, Finset (Fin (p n))}
    (hA : ∀ n, (A n).Nonempty) (hM : ∀ n, (Finset.univ \ A n).Nonempty)
    {ω : ∀ n, Fin (p n) → ℝ} {ω_hat : ∀ n, Fin (p n) → Ω n → ℝ}
    {c ε : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hoc : Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0))
    (hsep : ∀ n, 2 * c n ≤ (A n).inf' (hA n) (ω n) - (Finset.univ \ A n).sup' (hM n) (ω n))
    (herr : Tendsto (fun n ↦ (P n).real {ω₀ | ∀ r : Fin (p n),
      |ω_hat n r ω₀ - ω n r| ≤ ε n}) atTop (𝓝 1)) :
    ∃ η : ℕ → ℝ,
      (∀ᶠ n in atTop, (Finset.univ \ A n).sup' (hM n) (ω n) + ε n < η n ∧
        η n < (A n).inf' (hA n) (ω n) - ε n) ∧
      Tendsto (fun n ↦ (P n).real {ω₀ |
        thresholdSelectedSet (fun r ↦ ω_hat n r ω₀) (η n) = A n}) atTop (𝓝 1) := by
  let η : ℕ → ℝ := fun n ↦
    ((Finset.univ \ A n).sup' (hM n) (ω n) + (A n).inf' (hA n) (ω n)) / 2
  have hev_lt : ∀ᶠ n in atTop, ε n < c n :=
    ((tendsto_order.mp hoc).2 1 zero_lt_one).mono fun n hn ↦
      (div_lt_one (hc_pos n)).mp hn
  have hmid : ∀ᶠ n in atTop, (Finset.univ \ A n).sup' (hM n) (ω n) + ε n < η n ∧
      η n < (A n).inf' (hA n) (ω n) - ε n := by
    filter_upwards [hev_lt] with n hlt
    have hn_sep := hsep n
    dsimp only [η]
    exact ⟨by linarith, by linarith⟩
  refine ⟨η, hmid, ?_⟩
  have hlo : ∀ᶠ n in atTop, ∀ s ∉ A n, ω n s + ε n < η n := hmid.mono fun n hn s hs ↦ by
    have hs_le := Finset.le_sup' (ω n) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
    linarith [hn.1]
  have hhi : ∀ᶠ n in atTop, ∀ r ∈ A n, η n ≤ ω n r - ε n := hmid.mono fun n hn r hr ↦ by
    have hr_ge := Finset.inf'_le (ω n) hr
    linarith [hn.2]
  exact (tendsto_measureReal_thresholdSelectedSet_eq_active hlo hhi herr).1

/-- **Top-`d_n` Sure Screening**: under population separation
`ω n s + 2 * c n ≤ ω n r`, `ε n = o(c n)`, `A n.card ≤ d n` eventually, and uniform estimation at
probability `→ 1`, `topSelectedSet` (and `strictTopSelectedSet`) contains `A n` with probability
tending to `1`. -/
theorem tendsto_measureReal_topSelectedSet_sure_screening
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ → ℕ} {A : ∀ n, Finset (Fin (p n))} {d : ℕ → ℕ}
    {ω : ∀ n, Fin (p n) → ℝ} {ω_hat : ∀ n, Fin (p n) → Ω n → ℝ}
    {c ε : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hoc : Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0))
    (hsep : ∀ n, ∀ r ∈ A n, ∀ s ∉ A n, ω n s + 2 * c n ≤ ω n r)
    (hAd : ∀ᶠ n in atTop, (A n).card ≤ d n)
    (herr : Tendsto (fun n ↦ (P n).real {ω₀ | ∀ r : Fin (p n),
      |ω_hat n r ω₀ - ω n r| ≤ ε n}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω₀ |
      A n ⊆ topSelectedSet (fun r ↦ ω_hat n r ω₀) (d n)}) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (P n).real {ω₀ |
      A n ⊆ strictTopSelectedSet (fun r ↦ ω_hat n r ω₀) (d n)}) atTop (𝓝 1) := by
  have hev_lt : ∀ᶠ n in atTop, ε n < c n :=
    ((tendsto_order.mp hoc).2 1 zero_lt_one).mono fun n hn ↦
      (div_lt_one (hc_pos n)).mp hn
  have h1 : Tendsto (fun n ↦ (P n).real {ω₀ |
      A n ⊆ topSelectedSet (fun r ↦ ω_hat n r ω₀) (d n)}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ measureReal_le_one)
    filter_upwards [hev_lt, hAd] with n hlt hdn
    refine measureReal_mono fun ω₀ hω₀ ↦ ?_
    exact subset_topSelectedSet_of_sep (active_gt_inactive_of_sep (hsep n) hω₀ hlt) hdn
  have h2 : Tendsto (fun n ↦ (P n).real {ω₀ |
      A n ⊆ strictTopSelectedSet (fun r ↦ ω_hat n r ω₀) (d n)}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono fun ω₀ hω₀ ↦
        hω₀.trans (topSelectedSet_subset_strictTopSelectedSet _ _))
      (Eventually.of_forall fun n ↦ measureReal_le_one)
  exact ⟨h1, h2⟩

end SureScreeningTheorem

/-! ### 3. Specializations to Ball-Codifference Utilities -/

section BallCodifferenceSpecializations

/-- **Sure screening for `ballCodiffAbsSq`**: because `ballCodiffAbsSq` vanishes on every predictor
outside `activePredictors`, active-set signal lower bounds `2 * c n ≤ ballCodiffAbsSq(X_r, Y)`
for `r ∈ activePredictors` together with uniform empirical concentration yield
`P(activePredictors ⊆ topSelectedSet) → 1`. -/
theorem tendsto_measureReal_ballCodiffAbsSq_sure_screening
    {Ω_pop : ℕ → Type*} [∀ n, MeasurableSpace (Ω_pop n)]
    {P_pop : ∀ n, Measure (Ω_pop n)} [∀ n, IsProbabilityMeasure (P_pop n)]
    {Ω_samp : ℕ → Type*} [∀ n, MeasurableSpace (Ω_samp n)]
    {P_samp : ∀ n, Measure (Ω_samp n)} [∀ n, IsProbabilityMeasure (P_samp n)]
    {p m : ℕ → ℕ} {X : ∀ n, Ω_pop n → Fin (p n) → ℝ} {Y : ∀ n, Ω_pop n → ℝ}
    (hX : ∀ n r, Measurable fun ω ↦ X n ω r) (hY : ∀ n, Measurable (Y n))
    {X_samp : ∀ n, Fin (m n) → Ω_samp n → Fin (p n) → ℝ}
    {Y_samp : ∀ n, Fin (m n) → Ω_samp n → ℝ}
    {d : ℕ → ℕ} {c ε : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hoc : Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0))
    (hsig : ∀ n, ∀ r : Fin (p n), r ∈ activePredictors (P_pop n) (X n) (Y n) →
      2 * c n ≤ ballCodiffAbsSq ((P_pop n).map fun ω ↦ (X n ω r, Y n ω)))
    (hAd : ∀ᶠ n in atTop,
      (activePredictors (P_pop n) (X n) (Y n)).ncard ≤ d n)
    (herr : Tendsto (fun n ↦ (P_samp n).real {ω₀ | ∀ r : Fin (p n),
      |empBallCodiffAbsSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
        ballCodiffAbsSq ((P_pop n).map fun ω ↦ (X n ω r, Y n ω))| ≤ ε n}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P_samp n).real {ω₀ |
      activePredictors (P_pop n) (X n) (Y n) ⊆
        (topSelectedSet
          (fun r ↦ empBallCodiffAbsSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀))
          (d n) : Set (Fin (p n)))}) atTop (𝓝 1) := by
  classical
  let A : ∀ n, Finset (Fin (p n)) := fun n ↦
    Finset.univ.filter fun r : Fin (p n) ↦ r ∈ activePredictors (P_pop n) (X n) (Y n)
  have hA_coe (n : ℕ) : (A n : Set (Fin (p n))) = activePredictors (P_pop n) (X n) (Y n) := by
    ext r; simp [A]
  have hAd_fin : ∀ᶠ n in atTop, (A n).card ≤ d n := hAd.mono fun n hn ↦ by
    rwa [← Set.ncard_coe_finset, hA_coe n]
  have hmain := (tendsto_measureReal_topSelectedSet_sure_screening hc_pos hoc (A := A)
    (fun n r hr s hs ↦ by
      have hrA : r ∈ activePredictors (P_pop n) (X n) (Y n) := (Finset.mem_filter.mp hr).2
      have hsA : s ∉ activePredictors (P_pop n) (X n) (Y n) := fun h ↦
        hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
      rw [ballCodiffAbsSq_eq_zero_of_not_mem_activePredictors (P_pop n) (hX n s) (hY n) hsA,
        zero_add]
      exact hsig n r hrA) hAd_fin herr).1
  simpa only [← hA_coe, Finset.coe_subset] using hmain

/-- **Sure screening for `ballCodiffAbsCorSq`**: normalized counterpart where every inactive
predictor has population utility `0`. -/
theorem tendsto_measureReal_ballCodiffAbsCorSq_sure_screening
    {Ω_pop : ℕ → Type*} [∀ n, MeasurableSpace (Ω_pop n)]
    {P_pop : ∀ n, Measure (Ω_pop n)} [∀ n, IsProbabilityMeasure (P_pop n)]
    {Ω_samp : ℕ → Type*} [∀ n, MeasurableSpace (Ω_samp n)]
    {P_samp : ∀ n, Measure (Ω_samp n)} [∀ n, IsProbabilityMeasure (P_samp n)]
    {p m : ℕ → ℕ} {X : ∀ n, Ω_pop n → Fin (p n) → ℝ} {Y : ∀ n, Ω_pop n → ℝ}
    (hX : ∀ n r, Measurable fun ω ↦ X n ω r) (hY : ∀ n, Measurable (Y n))
    {X_samp : ∀ n, Fin (m n) → Ω_samp n → Fin (p n) → ℝ}
    {Y_samp : ∀ n, Fin (m n) → Ω_samp n → ℝ}
    {d : ℕ → ℕ} {c ε : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (hoc : Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0))
    (hsig : ∀ n, ∀ r : Fin (p n), r ∈ activePredictors (P_pop n) (X n) (Y n) →
      2 * c n ≤ ballCodiffAbsCorSq ((P_pop n).map fun ω ↦ (X n ω r, Y n ω)))
    (hAd : ∀ᶠ n in atTop,
      (activePredictors (P_pop n) (X n) (Y n)).ncard ≤ d n)
    (herr : Tendsto (fun n ↦ (P_samp n).real {ω₀ | ∀ r : Fin (p n),
      |empBallCodiffAbsCorSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
        ballCodiffAbsCorSq ((P_pop n).map fun ω ↦ (X n ω r, Y n ω))| ≤ ε n}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P_samp n).real {ω₀ |
      activePredictors (P_pop n) (X n) (Y n) ⊆
        (topSelectedSet
          (fun r ↦ empBallCodiffAbsCorSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀))
          (d n) : Set (Fin (p n)))}) atTop (𝓝 1) := by
  classical
  let A : ∀ n, Finset (Fin (p n)) := fun n ↦
    Finset.univ.filter fun r : Fin (p n) ↦ r ∈ activePredictors (P_pop n) (X n) (Y n)
  have hA_coe (n : ℕ) : (A n : Set (Fin (p n))) = activePredictors (P_pop n) (X n) (Y n) := by
    ext r; simp [A]
  have hAd_fin : ∀ᶠ n in atTop, (A n).card ≤ d n := hAd.mono fun n hn ↦ by
    rwa [← Set.ncard_coe_finset, hA_coe n]
  have hmain := (tendsto_measureReal_topSelectedSet_sure_screening hc_pos hoc (A := A)
    (fun n r hr s hs ↦ by
      have hrA : r ∈ activePredictors (P_pop n) (X n) (Y n) := (Finset.mem_filter.mp hr).2
      have hsA : s ∉ activePredictors (P_pop n) (X n) (Y n) := fun h ↦
        hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
      rw [ballCodiffAbsCorSq_eq_zero_of_not_mem_activePredictors (P_pop n) (hX n s) (hY n) hsA,
        zero_add]
      exact hsig n r hrA) hAd_fin herr).1
  simpa only [← hA_coe, Finset.coe_subset] using hmain

end BallCodifferenceSpecializations

/-! ### 4. Section 5 Ranking Diagnostics ($p_a(d)$ and $p_m(j)$) -/

section RankingDiagnostics

/-- Single-replicate top-`d` retention proportion of the first `d` coordinates `{r | r.1 < d}`:
`#{r | r.1 < d ∧ r ∈ topSelectedSet score d} / d` (guarded to `0` when `d = 0`). -/
def retentionProp {p : ℕ} (score : Fin p → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else (((Finset.univ.filter fun r : Fin p ↦ r.1 < d) ∩ topSelectedSet score d).card : ℝ) /
    (d : ℝ)

lemma retentionProp_def {p : ℕ} (score : Fin p → ℝ) (d : ℕ) :
    retentionProp score d =
      if d = 0 then 0
      else (((Finset.univ.filter fun r : Fin p ↦ r.1 < d) ∩ topSelectedSet score d).card : ℝ) /
        (d : ℝ) := rfl

@[simp]
lemma retentionProp_zero {p : ℕ} (score : Fin p → ℝ) : retentionProp score 0 = 0 := by
  simp [retentionProp_def]

theorem retentionProp_nonneg {p : ℕ} (score : Fin p → ℝ) (d : ℕ) :
    0 ≤ retentionProp score d := by
  rw [retentionProp_def]
  split_ifs
  · exact le_rfl
  · positivity

theorem retentionProp_le_one {p : ℕ} (score : Fin p → ℝ) (d : ℕ) :
    retentionProp score d ≤ 1 := by
  rw [retentionProp_def]
  split_ifs with hd
  · norm_num
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hcard : ((Finset.univ.filter fun r : Fin p ↦ r.1 < d) ∩ topSelectedSet score d).card ≤
        d := by
      calc _ ≤ (topSelectedSet score d).card := Finset.card_le_card Finset.inter_subset_right
        _ = min d p := card_topSelectedSet score d
        _ ≤ d := min_le_left d p
    exact (div_le_one hd_pos).mpr (by exact_mod_cast hcard)

/-- Sample-average retention proportion $p_a(d)$ across `m` replications (`0` when `m = 0`). -/
def averageRetentionProp {m p : ℕ} (scores : Fin m → Fin p → ℝ) (d : ℕ) : ℝ :=
  if m = 0 then 0 else (m : ℝ)⁻¹ * ∑ k : Fin m, retentionProp (scores k) d

lemma averageRetentionProp_def {m p : ℕ} (scores : Fin m → Fin p → ℝ) (d : ℕ) :
    averageRetentionProp scores d =
      if m = 0 then 0 else (m : ℝ)⁻¹ * ∑ k : Fin m, retentionProp (scores k) d := rfl

theorem averageRetentionProp_nonneg {m p : ℕ} (scores : Fin m → Fin p → ℝ) (d : ℕ) :
    0 ≤ averageRetentionProp scores d := by
  rw [averageRetentionProp_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ retentionProp_nonneg (scores k) d)

theorem averageRetentionProp_le_one {m p : ℕ} (scores : Fin m → Fin p → ℝ) (d : ℕ) :
    averageRetentionProp scores d ≤ 1 := by
  rw [averageRetentionProp_def]
  split_ifs with hm
  · norm_num
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hsum : ∑ k : Fin m, retentionProp (scores k) d ≤ (m : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ retentionProp_le_one (scores k) d).trans_eq
        (by simp [Finset.sum_const])
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
      (inv_mul_cancel₀ hm_pos.ne')

/-- Population expected retention proportion $\mathbb{E}[p_a(d)]$. -/
def expectedRetentionProp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (score : Fin p → Ω → ℝ) (d : ℕ) : ℝ :=
  ∫ ω, retentionProp (fun r ↦ score r ω) d ∂P

lemma expectedRetentionProp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (score : Fin p → Ω → ℝ) (d : ℕ) :
    expectedRetentionProp P score d = ∫ ω, retentionProp (fun r ↦ score r ω) d ∂P := rfl

/-- Exact-rank recovery probability $p_m(j) = \mathbb{P}\{\mathrm{rank}(X_j) = j + 1\}$ for
0-indexed predictor `r : Fin p`. -/
def exactRankRecoveryProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (score : Fin p → Ω → ℝ) (r : Fin p) : ℝ :=
  P.real {ω | scoreRank (fun s ↦ score s ω) r = r.1 + 1}

lemma exactRankRecoveryProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (score : Fin p → Ω → ℝ) (r : Fin p) :
    exactRankRecoveryProb P score r = P.real {ω | scoreRank (fun s ↦ score s ω) r = r.1 + 1} := rfl

theorem exactRankRecoveryProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (score : Fin p → Ω → ℝ) (r : Fin p) : 0 ≤ exactRankRecoveryProb P score r :=
  measureReal_nonneg

theorem exactRankRecoveryProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : ℕ} (score : Fin p → Ω → ℝ) (r : Fin p) :
    exactRankRecoveryProb P score r ≤ 1 :=
  measureReal_le_one

/-- When `score : Fin p → ℝ` is strictly antitone (matching decreasing Toeplitz association),
every coordinate `r` has exact 1-based rank `r.1 + 1`. -/
theorem scoreRank_eq_of_strictAnti {p : ℕ} {score : Fin p → ℝ} (hanti : StrictAnti score)
    (r : Fin p) : scoreRank score r = r.1 + 1 := by
  rw [scoreRank_def, scoreRank0_def]
  congr 1
  have hfilt : (Finset.univ.filter fun s : Fin p ↦
      score r < score s ∨ (score s = score r ∧ s < r)) =
      Finset.univ.filter fun s : Fin p ↦ s.1 < r.1 := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hlt | ⟨heq, hs⟩)
      · exact (hanti.lt_iff_gt.mp hlt : s < r)
      · exact absurd (hanti.injective heq) hs.ne
    · intro hsr
      exact Or.inl (hanti (show s < r from hsr))
  rw [hfilt]
  have hcard : (Finset.univ.filter fun s : Fin p ↦ s.1 < r.1).card = (Finset.range r.1).card :=
    Finset.card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) r.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  rw [hcard, Finset.card_range]

/-- When `score : Fin p → ℝ` is strictly antitone and `0 < d ≤ p`, `retentionProp score d = 1`. -/
theorem retentionProp_eq_one_of_strictAnti {p : ℕ} {score : Fin p → ℝ} (hanti : StrictAnti score)
    {d : ℕ} (hd0 : 0 < d) (hdp : d ≤ p) : retentionProp score d = 1 := by
  rw [retentionProp_def, ite_eq_right hd0.ne']
  have hsub : (Finset.univ.filter fun r : Fin p ↦ r.1 < d) ⊆ topSelectedSet score d := by
    intro r hr
    rw [mem_topSelectedSet_iff]
    have hrank : scoreRank0 score r = r.1 :=
      Nat.succ.inj (by simpa only [scoreRank_def] using scoreRank_eq_of_strictAnti hanti r)
    rw [hrank]
    exact (Finset.mem_filter.mp hr).2
  rw [Finset.inter_eq_left.mpr hsub]
  have hcard : (Finset.univ.filter fun r : Fin p ↦ r.1 < d).card = (Finset.range d).card :=
    Finset.card_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hdp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  rw [hcard, Finset.card_range]
  exact div_self (Nat.cast_ne_zero.mpr hd0.ne')

/-- If `fun r ↦ score r ω` is `P`-almost surely strictly antitone, then
`exactRankRecoveryProb P score r = 1` for every `r : Fin p`. -/
theorem exactRankRecoveryProb_eq_one_of_ae_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ} (score : Fin p → Ω → ℝ)
    (hanti : ∀ᵐ ω ∂P, StrictAnti fun r ↦ score r ω) (r : Fin p) :
    exactRankRecoveryProb P score r = 1 := by
  rw [exactRankRecoveryProb_def]
  refine le_antisymm measureReal_le_one ?_
  have hsub : {ω | StrictAnti fun s ↦ score s ω} ⊆
      {ω | scoreRank (fun s ↦ score s ω) r = r.1 + 1} :=
    fun _ hω ↦ scoreRank_eq_of_strictAnti hω r
  have hae : (P {ω | StrictAnti fun s ↦ score s ω}ᶜ) = 0 := ae_iff.mp hanti
  have huniv : P.real {ω | StrictAnti fun s ↦ score s ω} = 1 := by
    have hcomp := measureReal_add_measureReal_compl₀ (μ := P)
      (NullMeasurableSet.of_null (s := {ω | StrictAnti fun s ↦ score s ω}ᶜ) hae).compl
    have hc : P.real {ω | StrictAnti fun s ↦ score s ω}ᶜ = 0 := by
      simp [measureReal_def, hae]
    rw [compl_compl, hc, add_zero, probReal_univ] at hcomp
    exact hcomp
  calc (1 : ℝ) = P.real {ω | StrictAnti fun s ↦ score s ω} := huniv.symm
    _ ≤ P.real {ω | scoreRank (fun s ↦ score s ω) r = r.1 + 1} := measureReal_mono hsub

end RankingDiagnostics

end Papers.arxiv_2607_20821
