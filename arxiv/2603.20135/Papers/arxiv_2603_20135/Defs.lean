module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Classifier Confusion Distributions, Separability Margins, Permutations, and Tie-Broken Argmax

Core classifier confusion laws, pairwise and null-vs-alternative separability margins,
distinguishable distribution families, label-permutation actions, and deterministic smallest-index
tie-broken `argmax` selection from Sections 2 and 3.1.1 of Chia-Yu Hsu and Shubhanshu Shekhar,
*Classifier-Based Nonparametric Sequential Hypothesis Testing* (`arXiv:2603.20135v1`).

## Main declarations

* Confusion laws, separability, and permutations:
  `Papers.arxiv_2603_20135.confusionMeasure`, `Papers.arxiv_2603_20135.confusionProb`,
  `Papers.arxiv_2603_20135.confusionPairGap`, `Papers.arxiv_2603_20135.confusionLabelNullDiff`,
  `Papers.arxiv_2603_20135.confusionNullGap`, `Papers.arxiv_2603_20135.IsSeparableClassifier`,
  `Papers.arxiv_2603_20135.minSeparabilityGap`, `Papers.arxiv_2603_20135.distinguishableSet`,
  `Papers.arxiv_2603_20135.permuteTuple`,
  `Papers.arxiv_2603_20135.isSeparableClassifier_permuteTuple_comp`,
  `Papers.arxiv_2603_20135.mem_distinguishableSet_permuteTuple_of_closed`.
* Deterministic smallest-index tie-broken maximizer:
  `Papers.arxiv_2603_20135.smallestArgmax`,
  `Papers.arxiv_2603_20135.apply_smallestArgmax_eq_sup'`,
  `Papers.arxiv_2603_20135.smallestArgmax_eq_iff`,
  `Papers.arxiv_2603_20135.smallestArgmax_eq_of_gt_all`.

## Source correspondence

* Section 2:
  `confusionMeasure`, `confusionProb`, `IsSeparableClassifier`, `distinguishableSet`,
  `permuteTuple`, `isSeparableClassifier_permuteTuple_comp`,
  `mem_distinguishableSet_permuteTuple_of_closed`.
* Section 3.1.1: `smallestArgmax` and its tie-breaking API.

## Formalization Notes

* Remark 2.1 (`\label{remark:permutation}`, `arXiv:2603.20135v1`) states that permuting a tuple in
  $\mathcal{P}_{\mathrm{sep}}$ preserves the same separable classifier $g$; in fact relabeling the
  tuple by $\sigma$ requires post-composing $g$ with $\sigma^{-1}$
  (`isSeparableClassifier_permuteTuple_comp`), so $\mathcal{P}_{\mathrm{sep}}(\mathcal{G})$ is
  permutation-invariant when $\mathcal{G}$ is closed under post-composition by permutations
  (`mem_distinguishableSet_permuteTuple_of_closed`).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory Set

/-! ### Confusion distributions, separability gaps, and label permutations -/

section ConfusionAndSeparability
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

section ExplicitPG
variable (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1))

/-- Pushforward distribution of $g(X)$ on `Fin (L + 1)` when $X \sim P_\theta$. -/
noncomputable def confusionMeasure (θ : Fin (L + 1)) : Measure (Fin (L + 1)) := (P θ).map g
theorem confusionMeasure_def (θ : Fin (L + 1)) : confusionMeasure P g θ = (P θ).map g := rfl

/-- Confusion probability $\mathbf{p}_\theta[m] = \mathbb{P}_{X \sim P_\theta}(g(X) = m)$. -/
noncomputable def confusionProb (θ m : Fin (L + 1)) : ℝ := (P θ).real {x | g x = m}
theorem confusionProb_def (θ m : Fin (L + 1)) :
    confusionProb P g θ m = (P θ).real {x | g x = m} := rfl

/-- `confusionMeasure P g θ` is a probability measure whenever `P θ` is. -/
instance instIsProbabilityMeasureConfusionMeasure (θ : Fin (L + 1))
    [IsProbabilityMeasure (P θ)] : IsProbabilityMeasure (confusionMeasure P g θ) := by
  rw [confusionMeasure_def]; infer_instance

/-- Confusion probabilities are nonnegative. -/
theorem confusionProb_nonneg (θ m : Fin (L + 1)) : 0 ≤ confusionProb P g θ m := measureReal_nonneg

/-- Under a probability measure `P θ`, every confusion probability is at most `1`. -/
theorem confusionProb_le_one (θ m : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    confusionProb P g θ m ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Pairwise margin $\Delta_{\theta, m} = \mathbf{p}_\theta[\theta] - \mathbf{p}_\theta[m]$. -/
noncomputable def confusionPairGap (θ m : Fin (L + 1)) : ℝ :=
  confusionProb P g θ θ - confusionProb P g θ m
theorem confusionPairGap_def (θ m : Fin (L + 1)) :
    confusionPairGap P g θ m = confusionProb P g θ θ - confusionProb P g θ m := rfl
@[simp, grind =] theorem confusionPairGap_self (θ : Fin (L + 1)) : confusionPairGap P g θ θ = 0 :=
  sub_self _

/-- Difference $\Delta_\theta[j] = \mathbf{p}_\theta[j] - \mathbf{p}_\theta[0]$ against `0`. -/
noncomputable def confusionLabelNullDiff (θ j : Fin (L + 1)) : ℝ :=
  confusionProb P g θ j - confusionProb P g θ 0
theorem confusionLabelNullDiff_def (θ j : Fin (L + 1)) :
    confusionLabelNullDiff P g θ j = confusionProb P g θ j - confusionProb P g θ 0 := rfl
@[simp, grind =] theorem confusionLabelNullDiff_zero (θ : Fin (L + 1)) :
    confusionLabelNullDiff P g θ 0 = 0 := sub_self _

/-- Null-vs-true margin $\Delta_\theta = \mathbf{p}_\theta[\theta] - \mathbf{p}_\theta[0]$. -/
noncomputable def confusionNullGap (θ : Fin (L + 1)) : ℝ :=
  confusionProb P g θ θ - confusionProb P g θ 0
theorem confusionNullGap_def (θ : Fin (L + 1)) :
    confusionNullGap P g θ = confusionProb P g θ θ - confusionProb P g θ 0 := rfl
@[simp, grind =] theorem confusionNullGap_zero : confusionNullGap P g 0 = 0 := sub_self _
theorem confusionNullGap_eq_confusionPairGap_zero (θ : Fin (L + 1)) :
    confusionNullGap P g θ = confusionPairGap P g θ 0 := rfl
theorem confusionNullGap_eq_confusionLabelNullDiff_self (θ : Fin (L + 1)) :
    confusionNullGap P g θ = confusionLabelNullDiff P g θ θ := rfl

/-- Separability condition: under every $P_\theta$, the true label $\theta$ is strictly more likely
under $g$ than every other label $m \neq \theta$. -/
def IsSeparableClassifier : Prop :=
  ∀ θ m : Fin (L + 1), m ≠ θ → confusionProb P g θ m < confusionProb P g θ θ
theorem isSeparableClassifier_def : IsSeparableClassifier P g =
    (∀ θ m : Fin (L + 1), m ≠ θ → confusionProb P g θ m < confusionProb P g θ θ) := rfl

/-- Minimum off-diagonal separability margin $\Delta^*(g)$ (`0` when $L = 0$). -/
noncomputable def minSeparabilityGap : ℝ :=
  if h : (Finset.univ : Finset (Fin (L + 1))).offDiag.Nonempty then
    (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' h (fun p ↦ confusionPairGap P g p.1 p.2)
  else 0
theorem minSeparabilityGap_def : minSeparabilityGap P g =
    if h : (Finset.univ : Finset (Fin (L + 1))).offDiag.Nonempty then
      (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' h (fun p ↦ confusionPairGap P g p.1 p.2)
    else 0 := rfl
end ExplicitPG

/-- Singleton real mass of `confusionMeasure P g θ` equals `confusionProb P g θ m`. -/
@[simp, grind =] theorem confusionMeasure_real_singleton (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (θ m : Fin (L + 1)) :
    (confusionMeasure P g θ).real {m} = confusionProb P g θ m := by
  rw [confusionMeasure_def, confusionProb_def, map_measureReal_apply hg (measurableSet_singleton m)]
  rfl

/-- Under a probability measure `P θ` and measurable $g$, confusion probabilities sum to `1`. -/
theorem sum_confusionProb_eq_one (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (θ : Fin (L + 1)) [IsProbabilityMeasure (P θ)] :
    ∑ m : Fin (L + 1), confusionProb P g θ m = 1 := by
  simp_rw [← confusionMeasure_real_singleton P hg θ]; simp

@[grind =] theorem isSeparableClassifier_iff {P : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} :
    IsSeparableClassifier P g ↔
      ∀ θ m : Fin (L + 1), m ≠ θ → confusionProb P g θ m < confusionProb P g θ θ := Iff.rfl

/-- For $1 \le L$, deleting any single label from `Fin (L + 1)` leaves a nonempty finset. -/
theorem univ_erase_nonempty_of_one_le (hL : 1 ≤ L) (θ : Fin (L + 1)) :
    (Finset.univ.erase θ).Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ, Fintype.card_fin]; omega

/-- For $1 \le L$, `IsSeparableClassifier P g` is equivalent to $\mathbf{p}_\theta[\theta]$ strictly
exceeding the maximum over $m \in \mathcal{L} \setminus \{\theta\}$. -/
theorem isSeparableClassifier_iff_sup'_erase_lt (hL : 1 ≤ L) (P : Fin (L + 1) → Measure 𝒳)
    (g : 𝒳 → Fin (L + 1)) : IsSeparableClassifier P g ↔ ∀ θ : Fin (L + 1),
      (Finset.univ.erase θ).sup' (univ_erase_nonempty_of_one_le hL θ) (confusionProb P g θ) <
        confusionProb P g θ θ := by
  simp_rw [isSeparableClassifier_iff, Finset.sup'_lt_iff, Finset.mem_erase, Finset.mem_univ,
    and_true]

section ImplicitPG
variable {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)}

/-- A separable classifier has strictly positive pairwise margin $\Delta_{\theta, m} > 0$. -/
theorem IsSeparableClassifier.confusionPairGap_pos (h : IsSeparableClassifier P g)
    {θ m : Fin (L + 1)} (hm : m ≠ θ) : 0 < confusionPairGap P g θ m := sub_pos.mpr (h θ m hm)

/-- Separable classifiers have positive null gap $\Delta_\theta > 0$ for $\theta \neq 0$. -/
theorem IsSeparableClassifier.confusionNullGap_pos (h : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) : 0 < confusionNullGap P g θ := h.confusionPairGap_pos hθ.symm

/-- Under `IsSeparableClassifier P g`, the row-$\theta$ maximum probability is at $\theta$. -/
theorem IsSeparableClassifier.sup'_confusionProb_eq (h : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) :
    Finset.univ.sup' Finset.univ_nonempty (confusionProb P g θ) = confusionProb P g θ θ := by
  refine le_antisymm (Finset.sup'_le _ _ fun m _ ↦ ?_)
    (Finset.le_sup' (confusionProb P g θ) (Finset.mem_univ θ))
  rcases eq_or_ne m θ with rfl | hm <;> [exact le_rfl; exact (h θ m hm).le]

/-- Under `IsSeparableClassifier P g`, $\max_m \mathbf{p}_\theta[m] - \mathbf{p}_\theta[0]$ equals
`confusionNullGap P g θ`. -/
theorem IsSeparableClassifier.sup_confusionProb_sub_zero_eq (h : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) :
    Finset.univ.sup' Finset.univ_nonempty (confusionProb P g θ) - confusionProb P g θ 0 =
      confusionNullGap P g θ := by rw [h.sup'_confusionProb_eq θ, confusionNullGap_def]

/-- Distinct component measures of a tuple admitting a separable classifier cannot be equal. -/
theorem IsSeparableClassifier.measure_ne (h : IsSeparableClassifier P g) {m θ : Fin (L + 1)}
    (hm : m ≠ θ) : P m ≠ P θ := fun heq ↦ by
  have h1 := h θ m hm; have h2 := h m θ hm.symm
  simp only [confusionProb_def, heq] at h1 h2; exact lt_asymm h1 h2
end ImplicitPG

/-- For $1 \le L$, the off-diagonal finset of `Fin (L + 1)` is nonempty. -/
theorem offDiag_fin_nonempty (hL : 1 ≤ L) :
    (Finset.univ : Finset (Fin (L + 1))).offDiag.Nonempty :=
  ⟨(0, ⟨1, by omega⟩), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩

/-- Explicit `Finset.inf'` representation of `minSeparabilityGap` when $1 \le L$. -/
theorem minSeparabilityGap_eq_inf' (hL : 1 ≤ L) (P : Fin (L + 1) → Measure 𝒳)
    (g : 𝒳 → Fin (L + 1)) : minSeparabilityGap P g =
      (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' (offDiag_fin_nonempty hL)
        (fun p ↦ confusionPairGap P g p.1 p.2) :=
  dite_eq_left_of_eq_true (eq_true (offDiag_fin_nonempty hL))

/-- `minSeparabilityGap P g` bounds every off-diagonal pairwise gap `confusionPairGap P g θ m`. -/
theorem minSeparabilityGap_le_confusionPairGap (P : Fin (L + 1) → Measure 𝒳)
    (g : 𝒳 → Fin (L + 1)) {θ m : Fin (L + 1)} (hm : m ≠ θ) :
    minSeparabilityGap P g ≤ confusionPairGap P g θ m := by
  have hmv : m.val ≠ θ.val := Fin.val_ne_of_ne hm
  rw [minSeparabilityGap_eq_inf' (by omega)]
  exact Finset.inf'_le _
    ((Finset.mem_offDiag (x := (θ, m))).mpr ⟨Finset.mem_univ θ, Finset.mem_univ m, hm.symm⟩)

/-- Strict lower-bound characterization of `minSeparabilityGap` for $1 \le L$. -/
theorem lt_minSeparabilityGap_iff (hL : 1 ≤ L) {P : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} {c : ℝ} :
    c < minSeparabilityGap P g ↔ ∀ θ m : Fin (L + 1), m ≠ θ → c < confusionPairGap P g θ m := by
  rw [minSeparabilityGap_eq_inf' hL, Finset.lt_inf'_iff]
  exact ⟨fun h θ m hm ↦
      h (θ, m) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ θ, Finset.mem_univ m, hm.symm⟩),
    fun h ⟨θ, m⟩ hmem ↦ h θ m (Finset.mem_offDiag.mp hmem).2.2.symm⟩

/-- Non-strict lower-bound characterization of `minSeparabilityGap` for $1 \le L$. -/
theorem le_minSeparabilityGap_iff (hL : 1 ≤ L) {P : Fin (L + 1) → Measure 𝒳}
    {g : 𝒳 → Fin (L + 1)} {c : ℝ} :
    c ≤ minSeparabilityGap P g ↔ ∀ θ m : Fin (L + 1), m ≠ θ → c ≤ confusionPairGap P g θ m := by
  rw [minSeparabilityGap_eq_inf' hL, Finset.le_inf'_iff]
  exact ⟨fun h θ m hm ↦
      h (θ, m) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ θ, Finset.mem_univ m, hm.symm⟩),
    fun h ⟨θ, m⟩ hmem ↦ h θ m (Finset.mem_offDiag.mp hmem).2.2.symm⟩

/-- For $1 \le L$, some off-diagonal pair $(\theta, m)$ attains `minSeparabilityGap P g`. -/
theorem exists_confusionPairGap_eq_minSeparabilityGap (hL : 1 ≤ L) (P : Fin (L + 1) → Measure 𝒳)
    (g : 𝒳 → Fin (L + 1)) :
    ∃ θ m : Fin (L + 1), m ≠ θ ∧ confusionPairGap P g θ m = minSeparabilityGap P g := by
  rw [minSeparabilityGap_eq_inf' hL]
  obtain ⟨⟨θ, m⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf' (offDiag_fin_nonempty hL) (fun p ↦ confusionPairGap P g p.1 p.2)
  exact ⟨θ, m, (Finset.mem_offDiag.mp hmem).2.2.symm, heq.symm⟩

/-- For $1 \le L$, $g$ is separable for $P$ iff `0 < minSeparabilityGap P g`. -/
theorem isSeparableClassifier_iff_minSeparabilityGap_pos (hL : 1 ≤ L)
    (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) :
    IsSeparableClassifier P g ↔ 0 < minSeparabilityGap P g := by
  rw [lt_minSeparabilityGap_iff hL, isSeparableClassifier_iff]
  simp_rw [confusionPairGap_def, sub_pos]

/-- Distinguishable set $\mathcal{P}_{\mathrm{sep}}(\mathcal{G})$ of probability-measure tuples
admitting a measurable separable classifier in $\mathcal{G}$. -/
def distinguishableSet (𝒢 : Set (𝒳 → Fin (L + 1))) : Set (Fin (L + 1) → Measure 𝒳) :=
  {P | (∀ θ, IsProbabilityMeasure (P θ)) ∧ ∃ g ∈ 𝒢, Measurable g ∧ IsSeparableClassifier P g}
theorem distinguishableSet_def (𝒢 : Set (𝒳 → Fin (L + 1))) : distinguishableSet 𝒢 =
    {P | (∀ θ, IsProbabilityMeasure (P θ)) ∧
      ∃ g ∈ 𝒢, Measurable g ∧ IsSeparableClassifier P g} := rfl
@[simp, grind =] theorem mem_distinguishableSet_iff {𝒢 : Set (𝒳 → Fin (L + 1))}
    {P : Fin (L + 1) → Measure 𝒳} : P ∈ distinguishableSet 𝒢 ↔
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ ∃ g ∈ 𝒢, Measurable g ∧ IsSeparableClassifier P g :=
  Iff.rfl

/-- Any tuple in `distinguishableSet 𝒢` has pairwise distinct component distributions. -/
theorem ne_of_mem_distinguishableSet {𝒢 : Set (𝒳 → Fin (L + 1))} {P : Fin (L + 1) → Measure 𝒳}
    (hP : P ∈ distinguishableSet 𝒢) {m θ : Fin (L + 1)} (hm : m ≠ θ) : P m ≠ P θ :=
  let ⟨_, _, _, _, hsep⟩ := hP; hsep.measure_ne hm
end ConfusionAndSeparability

section PermuteTuple
/-- Action of a label permutation $\sigma \in S_{L+1}$ sending $\theta$ to $P_{\sigma(\theta)}$. -/
def permuteTuple {α : Type*} {L : ℕ} (σ : Equiv.Perm (Fin (L + 1))) (P : Fin (L + 1) → α) :
    Fin (L + 1) → α := fun θ ↦ P (σ θ)
theorem permuteTuple_def {α : Type*} {L : ℕ} (σ : Equiv.Perm (Fin (L + 1)))
    (P : Fin (L + 1) → α) : permuteTuple σ P = fun θ ↦ P (σ θ) := rfl
@[simp, grind =] theorem permuteTuple_apply {α : Type*} {L : ℕ} (σ : Equiv.Perm (Fin (L + 1)))
    (P : Fin (L + 1) → α) (θ : Fin (L + 1)) : permuteTuple σ P θ = P (σ θ) := rfl
@[simp, grind =] theorem permuteTuple_refl {α : Type*} {L : ℕ} (P : Fin (L + 1) → α) :
    permuteTuple (Equiv.refl (Fin (L + 1))) P = P := rfl
theorem permuteTuple_trans {α : Type*} {L : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (L + 1)))
    (P : Fin (L + 1) → α) :
    permuteTuple (σ₁.trans σ₂) P = permuteTuple σ₁ (permuteTuple σ₂ P) := rfl
@[simp, grind =] theorem confusionProb_permuteTuple {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    (σ : Equiv.Perm (Fin (L + 1))) (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1))
    (θ m : Fin (L + 1)) :
    confusionProb (permuteTuple σ P) g θ m = confusionProb P g (σ θ) m := rfl

/-- Relabeling a classifier by $\sigma^{-1}$ preserves separability under `permuteTuple σ P`. -/
theorem isSeparableClassifier_permuteTuple_comp {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    (σ : Equiv.Perm (Fin (L + 1))) (P : Fin (L + 1) → Measure 𝒳) (g : 𝒳 → Fin (L + 1)) :
    IsSeparableClassifier (permuteTuple σ P) (σ.symm ∘ g) ↔ IsSeparableClassifier P g := by
  have hprob (θ m : Fin (L + 1)) :
      confusionProb (permuteTuple σ P) (σ.symm ∘ g) θ m = confusionProb P g (σ θ) (σ m) := by
    simp only [confusionProb_def, permuteTuple_apply, Function.comp_apply, Equiv.symm_apply_eq]
  simp_rw [isSeparableClassifier_iff, hprob]
  exact ⟨fun h θ m hm ↦ by
      simpa using h (σ.symm θ) (σ.symm m) (σ.symm.injective.ne_iff.mpr hm),
    fun h θ m hm ↦ h (σ θ) (σ m) (σ.injective.ne_iff.mpr hm)⟩

/-- If $\mathcal{G}$ is closed under post-composition by $\sigma^{-1}$, then
`P ∈ distinguishableSet 𝒢` implies `permuteTuple σ P ∈ distinguishableSet 𝒢`. -/
theorem mem_distinguishableSet_permuteTuple_of_closed {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    {𝒢 : Set (𝒳 → Fin (L + 1))} {σ : Equiv.Perm (Fin (L + 1))} (hclosed : ∀ g ∈ 𝒢, σ.symm ∘ g ∈ 𝒢)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢) :
    permuteTuple σ P ∈ distinguishableSet 𝒢 := by
  obtain ⟨hprob, g, hg_mem, hg_meas, hg_sep⟩ := hP
  exact ⟨fun θ ↦ hprob (σ θ), σ.symm ∘ g, hclosed g hg_mem,
    (measurable_of_countable _).comp hg_meas,
    (isSeparableClassifier_permuteTuple_comp σ P g).mpr hg_sep⟩
end PermuteTuple

/-! ### Deterministic smallest-index argmax -/

section SmallestArgmax
variable {L : ℕ}

/-- Smallest index in `Fin (L + 1)` attaining $\max_{j \in \mathcal{L}} f(j)$. -/
noncomputable def smallestArgmax (f : Fin (L + 1) → ℝ) : Fin (L + 1) :=
  let s := @Finset.filter (Fin (L + 1))
    (fun j ↦ f j = Finset.univ.sup' Finset.univ_nonempty f) (Classical.decPred _) Finset.univ
  have hs : s.Nonempty := by
    obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hfj.symm⟩⟩
  s.min' hs
theorem smallestArgmax_def (f : Fin (L + 1) → ℝ) : smallestArgmax f =
    let s := @Finset.filter (Fin (L + 1))
      (fun j ↦ f j = Finset.univ.sup' Finset.univ_nonempty f) (Classical.decPred _) Finset.univ
    have hs : s.Nonempty := by
      obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hfj.symm⟩⟩
    s.min' hs := rfl

/-- `smallestArgmax f` attains `Finset.univ.sup' Finset.univ_nonempty f`. -/
theorem apply_smallestArgmax_eq_sup' (f : Fin (L + 1) → ℝ) :
    f (smallestArgmax f) = Finset.univ.sup' Finset.univ_nonempty f := by
  let dec := Classical.decPred (fun j : Fin (L + 1) ↦
    f j = Finset.univ.sup' Finset.univ_nonempty f)
  let s := @Finset.filter (Fin (L + 1)) _ dec Finset.univ
  have hs : s.Nonempty := by
    obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨j, (@Finset.mem_filter _ _ dec _ _).mpr ⟨hj, hfj.symm⟩⟩
  exact ((@Finset.mem_filter _ _ dec _ _).mp (Finset.min'_mem s hs)).2

/-- Every value `f m` is bounded above by `f (smallestArgmax f)`. -/
theorem le_apply_smallestArgmax (f : Fin (L + 1) → ℝ) (m : Fin (L + 1)) :
    f m ≤ f (smallestArgmax f) := by
  rw [apply_smallestArgmax_eq_sup' f]; exact Finset.le_sup' f (Finset.mem_univ m)

/-- Any index strictly smaller than `smallestArgmax f` has strictly smaller value under `f`. -/
theorem apply_lt_apply_smallestArgmax_of_lt {f : Fin (L + 1) → ℝ} {m : Fin (L + 1)}
    (hm : m < smallestArgmax f) : f m < f (smallestArgmax f) := by
  refine (le_apply_smallestArgmax f m).lt_of_ne fun heq ↦ ?_
  let dec := Classical.decPred (fun j : Fin (L + 1) ↦
    f j = Finset.univ.sup' Finset.univ_nonempty f)
  let s := @Finset.filter (Fin (L + 1)) _ dec Finset.univ
  have hm_mem : m ∈ s := (@Finset.mem_filter _ _ dec _ _).mpr
    ⟨Finset.mem_univ m, heq.trans (apply_smallestArgmax_eq_sup' f)⟩
  exact not_le_of_gt hm (Finset.min'_le s m hm_mem)

/-- Unique characterization of `smallestArgmax f` as the lexicographically first maximizer. -/
theorem smallestArgmax_eq_iff {f : Fin (L + 1) → ℝ} {j : Fin (L + 1)} :
    smallestArgmax f = j ↔ (∀ m, f m ≤ f j) ∧ ∀ m, m < j → f m < f j := by
  refine ⟨fun h ↦ h ▸ ⟨le_apply_smallestArgmax f,
      fun _ hm ↦ apply_lt_apply_smallestArgmax_of_lt hm⟩, fun ⟨hle, hlt⟩ ↦ ?_⟩
  rcases lt_trichotomy (smallestArgmax f) j with h1 | h1 | h1
  · exact absurd (hlt _ h1) (not_lt_of_ge (le_apply_smallestArgmax f j))
  · exact h1
  · exact absurd (apply_lt_apply_smallestArgmax_of_lt h1) (not_lt_of_ge (hle _))

@[simp] theorem smallestArgmax_const (c : ℝ) : smallestArgmax (fun _ : Fin (L + 1) ↦ c) = 0 :=
  smallestArgmax_eq_iff.mpr ⟨fun _ ↦ le_rfl, fun m hm ↦ absurd hm (Fin.not_lt_zero m)⟩

/-- If `f θ` strictly exceeds `f m` for every `m ≠ θ`, then `smallestArgmax f = θ`. -/
theorem smallestArgmax_eq_of_gt_all {f : Fin (L + 1) → ℝ} {θ : Fin (L + 1)}
    (h : ∀ m, m ≠ θ → f m < f θ) : smallestArgmax f = θ :=
  smallestArgmax_eq_iff.mpr
    ⟨fun m ↦ if hm : m = θ then hm ▸ le_rfl else (h m hm).le, fun m hm ↦ h m (ne_of_lt hm)⟩
end SmallestArgmax

end Papers.arxiv_2603_20135
