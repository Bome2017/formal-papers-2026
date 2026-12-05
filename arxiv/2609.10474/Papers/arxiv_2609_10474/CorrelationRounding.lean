module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "MaxCut for $\mathrm{MTP}_2$
   Covariances", arXiv:2609.10474, https://arxiv.org/abs/2609.10474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10474.MainTheorem

import Mathlib.Data.Finset.Sort

/-!
# Correlation Rounding and the Conjecture of Allen, O'Donnell, and Zhou

For a Boolean random vector $X = (X_0, \dots, X_{n-1}) \in \{0, 1\}^n$ and a conditioning size
$t \in \mathbb{N}$ with $t + 2 \le n$, the **average $t$-pinned conditional covariance** is
\[
  \mathrm{avgCov}_{\mid t}(X)
  := \frac{1}{\binom{n}{t}} \sum_{\substack{J \subseteq [n] \\ |J| = t}}
     \frac{1}{(n - t)(n - t - 1)} \sum_{\substack{i, j \in [n] \setminus J \\ i \ne j}}
       \mathbb{E}\!\left[\left|\mathrm{Cov}(X_i, X_j \mid X_J)\right|\right].
\]
This module formalizes Section 4 of Gleb Smirnov, *MaxCut for $\mathrm{MTP}_2$ Covariances*
(`main.tex`, lines 718–820), establishing the sharp bound
$\mathrm{avgCov}_{\mid t}(X) \le 1 / (t + 1)$ and confirming Conjecture A of Allen, O'Donnell, and
Zhou ($t = O(1 / \varepsilon)$) for all $\mathrm{MTP}_2$ and signed $\mathrm{MTP}_2$ laws:

1. **Average $t$-pinned conditional covariance and denominator guards**:
   definition `avgCovGivenCard`, nonnegativity, law invariance, coordinate-flip invariance, and
   positivity of both outer $\binom{n}{t}$ and inner $(n - t)(n - t - 1)$ denominators whenever
   $t + 2 \le n$.
2. **Combinatorial $(t + 2)$-subset re-indexing identity**:
   double-counting identity `avgCovGivenCard_eq_avg_powersetCard_add_two` rewriting
   $\mathrm{avgCov}_{\mid t}(X)$ via $U = J \cup \{i, j\}$ as the uniform average over
   $(t + 2)$-element subsets $U \subseteq [n]$ and distinct ordered pairs $(i, j) \in U$ of
   $\mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_{U \setminus \{i, j\}})|]$.
3. **Marginal $(t + 2)$-subset MaxCut bound and $1 / (t + 1)$ decay**:
   restricting $X$ to each $(t + 2)$-subset $U$ via `Finset.orderEmbOfFin`, applying subvector
   closure of signed $\mathrm{MTP}_2$ laws and the complete-graph bound $\sum_{i < j} C_{ij} \le
   (t + 2) / 2$, and averaging over ordered pairs and subsets to prove
   $\mathrm{avgCov}_{\mid t}(X) \le 1 / (t + 1)$.
4. **Confirmation of Allen–O'Donnell–Zhou Conjecture A**:
   explicit $t = \lfloor 1 / \varepsilon \rfloor$ threshold bound and uniform $O(1 / \varepsilon)$
   theorem (`C = 1`) for both signed $\mathrm{MTP}_2$ and $\mathrm{MTP}_2$ laws, together with a
   concrete $4$-variable negatively correlated signed-$\mathrm{MTP}_2$ non-vacuity witness.

## Main declarations

* `Papers.arxiv_2609_10474.avgCovGivenCard`, `Papers.arxiv_2609_10474.avgCovGivenCard_def`,
  `Papers.arxiv_2609_10474.avgCovGivenCard_nonneg`,
  `Papers.arxiv_2609_10474.avgCovGivenCard_eq_map`,
  `Papers.arxiv_2609_10474.avgCovGivenCard_coordFlip`: average $t$-pinned conditional covariance
  $\mathrm{avgCov}_{\mid t}(X)$ and its basic properties.
* `Papers.arxiv_2609_10474.card_powersetCard_pos_of_add_two_le`,
  `Papers.arxiv_2609_10474.card_compl_offDiag_pos_of_mem_powersetCard`: non-vanishing denominator
  guards when $t + 2 \le n$.
* `Papers.arxiv_2609_10474.avgCovGivenCard_eq_avg_powersetCard_add_two`: combinatorial
  re-indexing identity over $(t + 2)$-element subsets $U = J \cup \{i, j\}$.
* `Papers.arxiv_2609_10474.sum_upper_subset_avgAbsCondCovGiven_le_half`,
  `Papers.arxiv_2609_10474.sum_upper_subset_avgAbsCondCovGiven_le_half_of_hasMtp2Law`,
  `Papers.arxiv_2609_10474.avg_offDiag_subset_avgAbsCondCovGiven_le`,
  `Papers.arxiv_2609_10474.avg_offDiag_subset_avgAbsCondCovGiven_le_of_hasMtp2Law`: per-subset
  upper-triangular $(t + 2) / 2$ bound and off-diagonal average $1 / (t + 1)$ bound.
* `Papers.arxiv_2609_10474.avgCovGivenCard_le_one_div_add_one_of_hasSignedMtp2Law`,
  `Papers.arxiv_2609_10474.avgCovGivenCard_le_one_div_add_one_of_hasMtp2Law`: sharp global decay
  bound $\mathrm{avgCov}_{\mid t}(X) \le 1 / (t + 1)$.
* `Papers.arxiv_2609_10474.exists_avgCovGivenCard_le_of_hasSignedMtp2Law`,
  `Papers.arxiv_2609_10474.exists_avgCovGivenCard_le_of_hasMtp2Law`,
  `Papers.arxiv_2609_10474.allen_odonnell_zhou_conjecture_a_signed_mtp2`,
  `Papers.arxiv_2609_10474.allen_odonnell_zhou_conjecture_a_mtp2`: confirmation of Conjecture A
  of Allen, O'Donnell, and Zhou with explicit constant $C = 1$.
* `Papers.arxiv_2609_10474.antiferromagneticQuadMeasure`,
  `Papers.arxiv_2609_10474.antiferromagneticQuadMeasure_conjecture_a_witness`: concrete
  $4$-variable signed $\mathrm{MTP}_2$ (non-$\mathrm{MTP}_2$) witness with strictly positive
  unpinned average covariance.

## Source correspondence

* Section 4, `main.tex` (lines 721–736):
  `avgCovGivenCard`, `card_powersetCard_pos_of_add_two_le`,
  `card_compl_offDiag_pos_of_mem_powersetCard`.
* Section 4, `main.tex`
  (lines 737–755, 818): `exists_avgCovGivenCard_le_of_hasSignedMtp2Law`,
  `exists_avgCovGivenCard_le_of_hasMtp2Law`, `allen_odonnell_zhou_conjecture_a_signed_mtp2`,
  `allen_odonnell_zhou_conjecture_a_mtp2`.
* Section 4, `main.tex` (lines 757–775):
  `avgCovGivenCard_eq_avg_powersetCard_add_two`.
* Section 4, `main.tex` (lines 777–817):
  `sum_upper_subset_avgAbsCondCovGiven_le_half`, `avg_offDiag_subset_avgAbsCondCovGiven_le`,
  `avgCovGivenCard_le_one_div_add_one_of_hasSignedMtp2Law`,
  `avgCovGivenCard_le_one_div_add_one_of_hasMtp2Law`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2609_10474

/-! ### 1. Average $t$-Pinned Conditional Covariance and Denominator Guards -/

section AvgCovGivenCard

/-- The **average $t$-pinned conditional covariance** $\mathrm{avgCov}_{\mid t}(X)$ of a Boolean
random vector $X : \Omega \to \mathrm{Fin}\,n \to \mathrm{Bool}$ under $\mu$, defined as the
uniform average over $t$-element subsets $J \subseteq \mathrm{Fin}\,n$ and ordered pairs of
distinct unpinned coordinates $(i, j) \in J^c$ of
$\mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_J)|]$. -/
def avgCovGivenCard {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (t : ℕ)
    (X : Ω → Fin n → Bool) (μ : Measure Ω) : ℝ :=
  (((Finset.powersetCard t (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹) *
    ∑ J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
      ((Jᶜ.offDiag.card : ℝ)⁻¹) *
        ∑ ij ∈ Jᶜ.offDiag, avgAbsCondCovGiven J ij.1 ij.2 X μ

/-- Definitional unfolding of `avgCovGivenCard`. -/
theorem avgCovGivenCard_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (t : ℕ)
    (X : Ω → Fin n → Bool) (μ : Measure Ω) :
    avgCovGivenCard t X μ =
      (((Finset.powersetCard t (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹) *
        ∑ J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          ((Jᶜ.offDiag.card : ℝ)⁻¹) *
            ∑ ij ∈ Jᶜ.offDiag, avgAbsCondCovGiven J ij.1 ij.2 X μ := by
  rfl

/-- `avgCovGivenCard t X μ` is nonnegative. -/
theorem avgCovGivenCard_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (t : ℕ)
    (X : Ω → Fin n → Bool) (μ : Measure Ω) :
    0 ≤ avgCovGivenCard t X μ := by
  rw [avgCovGivenCard_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun J _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun ij _ ↦ avgAbsCondCovGiven_nonneg J ij.1 ij.2 X μ)

/-- `avgCovGivenCard t X μ` depends on `(X, μ)` solely through the pushforward law `μ.map X`. -/
theorem avgCovGivenCard_eq_map {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (t : ℕ) {X : Ω → Fin n → Bool} (hX : Measurable X) :
    avgCovGivenCard t X μ = avgCovGivenCard t id (μ.map X) := by
  simp only [avgCovGivenCard_def, avgAbsCondCovGiven_eq_map _ _ _ hX]

/-- Coordinate-flip invariance of `avgCovGivenCard`. -/
theorem avgCovGivenCard_coordFlip {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (t : ℕ) (ε : Fin n → Bool)
    {X : Ω → Fin n → Bool} (hX : Measurable X) :
    avgCovGivenCard t (fun ω ↦ coordFlip ε (X ω)) μ = avgCovGivenCard t X μ := by
  simp only [avgCovGivenCard_def, avgAbsCondCovGiven_coordFlip _ _ _ ε hX]

/-- When $t + 2 \le n$, the family of $t$-element subsets of $\mathrm{Fin}\,n$ has strictly positive
cardinality $\binom{n}{t} > 0$. -/
theorem card_powersetCard_pos_of_add_two_le {n t : ℕ} (ht : t + 2 ≤ n) :
    0 < (Finset.powersetCard t (Finset.univ : Finset (Fin n))).card := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos (by omega)

private lemma nat_sq_sub_self_eq_mul_pred (k : ℕ) : k * k - k = k * (k - 1) := by
  cases k with
  | zero => rfl
  | succ m => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- When $t + 2 \le n$ and $|J| = t$, the set $J^c.\mathrm{offDiag}$ of ordered distinct pairs in
$\mathrm{Fin}\,n \setminus J$ has strictly positive cardinality $(n - t)(n - t - 1) > 0$. -/
theorem card_compl_offDiag_pos_of_mem_powersetCard {n t : ℕ} (ht : t + 2 ≤ n)
    {J : Finset (Fin n)}
    (hJ : J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n))) :
    0 < Jᶜ.offDiag.card := by
  have hJ_card : J.card = t := (Finset.mem_powersetCard.mp hJ).2
  have hc : Jᶜ.card = n - t := by
    rw [Finset.card_compl, Fintype.card_fin, hJ_card]
  rw [Finset.offDiag_card, hc, nat_sq_sub_self_eq_mul_pred]
  exact Nat.mul_pos (by omega) (by omega)

end AvgCovGivenCard

/-! ### 2. Combinatorial $(t + 2)$-Subset Re-Indexing Identity -/

section ReindexingIdentity

private lemma choose_mul_offDiag_compl_eq (n t : ℕ) :
    n.choose (t + 2) * ((t + 2) * (t + 1)) = n.choose t * ((n - t) * (n - t - 1)) := by
  have h1 : n.choose (t + 2) * (t + 2) = n.choose (t + 1) * (n - (t + 1)) :=
    Nat.choose_succ_right_eq n (t + 1)
  have h2 : n.choose (t + 1) * (t + 1) = n.choose t * (n - t) :=
    Nat.choose_succ_right_eq n t
  have hsub : n - (t + 1) = n - t - 1 := by omega
  calc n.choose (t + 2) * ((t + 2) * (t + 1))
      = (n.choose (t + 2) * (t + 2)) * (t + 1) := by ring
    _ = (n.choose (t + 1) * (n - (t + 1))) * (t + 1) := by rw [h1]
    _ = (n.choose (t + 1) * (t + 1)) * (n - t - 1) := by rw [hsub]; ring
    _ = (n.choose t * (n - t)) * (n - t - 1) := by rw [h2]
    _ = n.choose t * ((n - t) * (n - t - 1)) := by ring

private lemma insert_pair_sdiff_eq {n : ℕ} {J : Finset (Fin n)} {i j : Fin n}
    (hiJ : i ∉ J) (hjJ : j ∉ J) :
    insert i (insert j J) \ {i, j} = J := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun h1 ↦ absurd (Or.inl h1) hne)
    (fun h' ↦ h'.elim (fun h2 ↦ absurd (Or.inr h2) hne) id),
    fun hxJ ↦ ⟨Or.inr (Or.inr hxJ), fun h ↦ h.elim (fun hxi ↦ hiJ (hxi ▸ hxJ))
      (fun hxj ↦ hjJ (hxj ▸ hxJ))⟩⟩

/-- **$(t + 2)$-subset re-indexing identity for $\mathrm{avgCov}_{\mid t}(X)$.** Setting
$U = J \cup \{i, j\}$ identifies the average over $|J| = t$ and distinct $i, j \notin J$ with the
average over $|U| = t + 2$ and distinct $i, j \in U$ conditioned on $X_{U \setminus \{i, j\}}$. -/
theorem avgCovGivenCard_eq_avg_powersetCard_add_two {Ω : Type*} [MeasurableSpace Ω]
    {n t : ℕ} (ht : t + 2 ≤ n) (X : Ω → Fin n → Bool) (μ : Measure Ω) :
    avgCovGivenCard t X μ =
      (((Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹) *
        ∑ U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n)),
          ((U.offDiag.card : ℝ)⁻¹) *
            ∑ ij ∈ U.offDiag, avgAbsCondCovGiven (U \ {ij.1, ij.2}) ij.1 ij.2 X μ := by
  have hL_inner : ∀ J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
      Jᶜ.offDiag.card = (n - t) * (n - t - 1) := fun J hJ ↦ by
    have hJc : Jᶜ.card = n - t := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).2]
    rw [Finset.offDiag_card, hJc, nat_sq_sub_self_eq_mul_pred]
  have hR_inner : ∀ U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n)),
      U.offDiag.card = (t + 2) * (t + 1) := fun U hU ↦ by
    rw [Finset.offDiag_card, (Finset.mem_powersetCard.mp hU).2, nat_sq_sub_self_eq_mul_pred]
    rfl
  have hsum_L :
      (∑ J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        ((Jᶜ.offDiag.card : ℝ)⁻¹) *
          ∑ ij ∈ Jᶜ.offDiag, avgAbsCondCovGiven J ij.1 ij.2 X μ) =
      (((n - t) * (n - t - 1) : ℕ) : ℝ)⁻¹ *
        ∑ J ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          ∑ ij ∈ Jᶜ.offDiag, avgAbsCondCovGiven J ij.1 ij.2 X μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [hL_inner J hJ]
  have hsum_R :
      (∑ U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n)),
        ((U.offDiag.card : ℝ)⁻¹) *
          ∑ ij ∈ U.offDiag, avgAbsCondCovGiven (U \ {ij.1, ij.2}) ij.1 ij.2 X μ) =
      (((t + 2) * (t + 1) : ℕ) : ℝ)⁻¹ *
        ∑ U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n)),
          ∑ ij ∈ U.offDiag, avgAbsCondCovGiven (U \ {ij.1, ij.2}) ij.1 ij.2 X μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [hR_inner U hU]
  rw [avgCovGivenCard_def, hsum_L, hsum_R, ← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv]
  have hcard_L : (Finset.powersetCard t (Finset.univ : Finset (Fin n))).card = n.choose t := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_R :
      (Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))).card = n.choose (t + 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hden_pos : 0 < n.choose (t + 2) * ((t + 2) * (t + 1)) :=
    Nat.mul_pos (Nat.choose_pos ht) (by positivity)
  have hden_ne : (((n.choose (t + 2) * ((t + 2) * (t + 1)) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr hden_pos.ne'
  rw [hcard_L, hcard_R, ← Nat.cast_mul, ← Nat.cast_mul, ← choose_mul_offDiag_compl_eq n t,
    inv_mul_eq_iff_eq_mul₀ hden_ne, ← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul,
    Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨insert p.2.1 (insert p.2.2 p.1), p.2⟩)
    (fun q ↦ ⟨q.1 \ {q.2.1, q.2.2}, q.2⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · rcases p with ⟨J, ⟨i, j⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_offDiag, Finset.mem_compl] at hp ⊢
    obtain ⟨hJ_card, hiJ, hjJ, hij⟩ := hp
    have hi_ins : i ∉ insert j J := by simp [hij, hiJ]
    refine ⟨?_, by simp, by simp, hij⟩
    rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjJ, hJ_card]
  · rcases q with ⟨U, ⟨i, j⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_offDiag, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hq ⊢
    obtain ⟨hU_card, hiU, hjU, hij⟩ := hq
    have hsub : ({i, j} : Finset (Fin n)) ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiU
      · rw [Finset.mem_singleton.mp hx']
        exact hjU
    refine ⟨?_, by simp, by simp, hij⟩
    rw [Finset.card_sdiff_of_subset hsub, hU_card, Finset.card_pair hij]
    omega
  · rcases p with ⟨J, ⟨i, j⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_compl] at hp
    exact Sigma.ext (insert_pair_sdiff_eq hp.2.1 hp.2.2.1) HEq.rfl
  · rcases q with ⟨U, ⟨i, j⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_offDiag] at hq
    obtain ⟨_, hiU, hjU, _⟩ := hq
    refine Sigma.ext ?_ HEq.rfl
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hxi : x = i
    · subst hxi; simp [hiU]
    · by_cases hxj : x = j
      · subst hxj; simp [hjU]
      · simp [hxi, hxj]
  · rcases p with ⟨J, ⟨i, j⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_compl] at hp
    rw [insert_pair_sdiff_eq hp.2.1 hp.2.2.1]

end ReindexingIdentity

/-! ### 3. Marginal $(t + 2)$-Subset MaxCut Bound and Sharp $1 / (t + 1)$ Decay -/

section SubsetBound

private lemma sum_offDiag_eq_two_mul_sum_upper {n : ℕ} (U : Finset (Fin n))
    {g : Fin n → Fin n → ℝ} (hg : ∀ i j, g i j = g j i) :
    (∑ ij ∈ U.offDiag, g ij.1 ij.2) =
      2 * ∑ i ∈ U, ∑ j ∈ U.filter (i < ·), g i j := by
  let S_lt : Finset (Fin n × Fin n) := (U ×ˢ U).filter fun ij ↦ ij.1 < ij.2
  let S_gt : Finset (Fin n × Fin n) := (U ×ˢ U).filter fun ij ↦ ij.2 < ij.1
  have hoff : U.offDiag = S_lt ∪ S_gt := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product, S_lt,
      S_gt, ne_iff_lt_or_gt]
    tauto
  have hdisj : Disjoint S_lt S_gt := by
    refine Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, S_lt, S_gt] at h₁ h₂
    exact lt_asymm h₁.2 h₂.2
  have hswap : (∑ ij ∈ S_gt, g ij.1 ij.2) = ∑ ij ∈ S_lt, g ij.1 ij.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun ⟨i, j⟩ h ↦ ?_) (fun ⟨i, j⟩ h ↦ ?_)
      (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _) (fun ⟨i, j⟩ _ ↦ hg i j)
    · simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk, S_gt, S_lt] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk, S_gt, S_lt] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have hupper : (∑ ij ∈ S_lt, g ij.1 ij.2) = ∑ i ∈ U, ∑ j ∈ U.filter (i < ·), g i j := by
    rw [Finset.sum_filter, Finset.sum_product]
    simp only [Finset.sum_filter]
  rw [hoff, Finset.sum_union hdisj, hswap, hupper, two_mul]

/-- **Upper-triangular $(t + 2)$-subset covariance bound for signed $\mathrm{MTP}_2$ laws.** For
any $(t + 2)$-element subset $U \subseteq \mathrm{Fin}\,n$, the sum over $i < j$ in $U$ of
$\mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_{U \setminus \{i, j\}})|]$ is at most $(t + 2) / 2$. -/
theorem sum_upper_subset_avgAbsCondCovGiven_le_half {Ω : Type*} [MeasurableSpace Ω]
    {n t : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasSignedMtp2Law X μ)
    {U : Finset (Fin n)}
    (hU : U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))) :
    (∑ i ∈ U, ∑ j ∈ U.filter (i < ·), avgAbsCondCovGiven (U \ {i, j}) i j X μ) ≤
      ((t : ℝ) + 2) / 2 := by
  have hU_card : U.card = t + 2 := (Finset.mem_powersetCard.mp hU).2
  let e : Fin (t + 2) ↪o Fin n := U.orderEmbOfFin hU_card
  let f : Fin (t + 2) ↪ Fin n := e.toEmbedding
  have hmap_univ : Finset.univ.map f = U := Finset.map_orderEmbOfFin_univ U hU_card
  let Y : Ω → Fin (t + 2) → Bool := fun ω r ↦ X ω (f r)
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun r ↦ (measurable_pi_apply (f r)).comp hX
  have hY_law : HasSignedMtp2Law Y μ := h.comp_embedding hX f
  have hmain := sum_fullCondCovMatrix_le_half_of_hasSignedMtp2Law hY_meas hY_law
  have hcast : ((t + 2 : ℕ) : ℝ) / 2 = ((t : ℝ) + 2) / 2 := by push_cast; rfl
  rw [hcast] at hmain
  have hlhs :
      (∑ i ∈ U, ∑ j ∈ U.filter (i < ·), avgAbsCondCovGiven (U \ {i, j}) i j X μ) =
        ∑ r₁ : Fin (t + 2), ∑ r₂ ∈ Finset.univ.filter (r₁ < ·), fullCondCovMatrix Y μ r₁ r₂ := by
    calc (∑ i ∈ U, ∑ j ∈ U.filter (i < ·), avgAbsCondCovGiven (U \ {i, j}) i j X μ)
        = ∑ i ∈ Finset.univ.map f,
            ∑ j ∈ U.filter (i < ·), avgAbsCondCovGiven (U \ {i, j}) i j X μ := by
          rw [hmap_univ]
      _ = ∑ r₁ : Fin (t + 2),
            ∑ j ∈ U.filter (f r₁ < ·), avgAbsCondCovGiven (U \ {f r₁, j}) (f r₁) j X μ :=
          Finset.sum_map _ _ _
      _ = ∑ r₁ : Fin (t + 2),
            ∑ r₂ ∈ Finset.univ.filter (r₁ < ·), fullCondCovMatrix Y μ r₁ r₂ := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          have hfilt : U.filter (f r₁ < ·) = (Finset.univ.filter (r₁ < ·)).map f := by
            rw [← hmap_univ]
            ext x
            simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · rintro ⟨⟨r₂, rfl⟩, hlt⟩
              exact ⟨r₂, e.lt_iff_lt.mp hlt, rfl⟩
            · rintro ⟨r₂, hlt, rfl⟩
              exact ⟨⟨r₂, rfl⟩, e.lt_iff_lt.mpr hlt⟩
          rw [hfilt, Finset.sum_map]
          refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
          have hr₁₂ : r₁ ≠ r₂ := ne_of_lt (Finset.mem_filter.mp hr₂).2
          have hsdiff : (({r₁, r₂}ᶜ : Finset (Fin (t + 2)))).map f = U \ {f r₁, f r₂} := by
            rw [← hmap_univ]
            ext x
            simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_sdiff, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · rintro ⟨r, hr, rfl⟩
              exact ⟨⟨r, rfl⟩, fun h_or ↦ hr (h_or.imp (fun h1 ↦ f.injective h1)
                (fun h2 ↦ f.injective h2))⟩
            · rintro ⟨⟨r, rfl⟩, hx⟩
              exact ⟨r, fun h_or ↦ hx (h_or.imp (congrArg f) (congrArg f)), rfl⟩
          rw [fullCondCovMatrix_of_ne Y μ hr₁₂,
            avgAbsCondCovGiven_comp_embedding ({r₁, r₂}ᶜ) r₁ r₂ hX f, hsdiff]
  rwa [hlhs]

/-- $\mathrm{MTP}_2$ specialization of `sum_upper_subset_avgAbsCondCovGiven_le_half`. -/
theorem sum_upper_subset_avgAbsCondCovGiven_le_half_of_hasMtp2Law {Ω : Type*}
    [MeasurableSpace Ω] {n t : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ)
    {U : Finset (Fin n)}
    (hU : U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))) :
    (∑ i ∈ U, ∑ j ∈ U.filter (i < ·), avgAbsCondCovGiven (U \ {i, j}) i j X μ) ≤
      ((t : ℝ) + 2) / 2 :=
  sum_upper_subset_avgAbsCondCovGiven_le_half hX h.hasSignedMtp2Law hU

/-- **Off-diagonal average covariance bound on a $(t + 2)$-element subset for signed
$\mathrm{MTP}_2$ laws.** On every $U \subseteq \mathrm{Fin}\,n$ with $|U| = t + 2$, the average
over distinct ordered pairs $(i, j) \in U$ of
$\mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_{U \setminus \{i, j\}})|]$ is at most $1 / (t + 1)$. -/
theorem avg_offDiag_subset_avgAbsCondCovGiven_le {Ω : Type*} [MeasurableSpace Ω]
    {n t : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasSignedMtp2Law X μ)
    {U : Finset (Fin n)}
    (hU : U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))) :
    ((U.offDiag.card : ℝ)⁻¹) *
        (∑ ij ∈ U.offDiag, avgAbsCondCovGiven (U \ {ij.1, ij.2}) ij.1 ij.2 X μ) ≤
      1 / ((t : ℝ) + 1) := by
  have hU_card : U.card = t + 2 := (Finset.mem_powersetCard.mp hU).2
  have hoff_card : (U.offDiag.card : ℝ) = ((t : ℝ) + 2) * ((t : ℝ) + 1) := by
    rw [Finset.offDiag_card, hU_card, nat_sq_sub_self_eq_mul_pred]
    push_cast
    ring
  have hsymm : ∀ i j : Fin n,
      avgAbsCondCovGiven (U \ {i, j}) i j X μ = avgAbsCondCovGiven (U \ {j, i}) j i X μ :=
    fun i j ↦ by rw [Finset.pair_comm i j, avgAbsCondCovGiven_comm]
  rw [hoff_card, sum_offDiag_eq_two_mul_sum_upper U hsymm]
  have hupper := sum_upper_subset_avgAbsCondCovGiven_le_half hX h hU
  have hinv_nonneg : 0 ≤ (((t : ℝ) + 2) * ((t : ℝ) + 1))⁻¹ := by positivity
  calc (((t : ℝ) + 2) * ((t : ℝ) + 1))⁻¹ *
        (2 * ∑ i ∈ U, ∑ j ∈ U.filter (i < ·), avgAbsCondCovGiven (U \ {i, j}) i j X μ)
      ≤ (((t : ℝ) + 2) * ((t : ℝ) + 1))⁻¹ * (2 * (((t : ℝ) + 2) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupper zero_le_two) hinv_nonneg
    _ = 1 / ((t : ℝ) + 1) := by
        have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
        have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
        field_simp

/-- $\mathrm{MTP}_2$ specialization of `avg_offDiag_subset_avgAbsCondCovGiven_le`. -/
theorem avg_offDiag_subset_avgAbsCondCovGiven_le_of_hasMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n t : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ)
    {U : Finset (Fin n)}
    (hU : U ∈ Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))) :
    ((U.offDiag.card : ℝ)⁻¹) *
        (∑ ij ∈ U.offDiag, avgAbsCondCovGiven (U \ {ij.1, ij.2}) ij.1 ij.2 X μ) ≤
      1 / ((t : ℝ) + 1) :=
  avg_offDiag_subset_avgAbsCondCovGiven_le hX h.hasSignedMtp2Law hU

/-- **Sharp $1 / (t + 1)$ Pinned Covariance Bound for Signed $\mathrm{MTP}_2$ Laws.** For every
signed $\mathrm{MTP}_2$ random vector $X$ on $\{0, 1\}^n$ and every $t \in \mathbb{N}$ with
$t + 2 \le n$, $\mathrm{avgCov}_{\mid t}(X) \le 1 / (t + 1)$. -/
theorem avgCovGivenCard_le_one_div_add_one_of_hasSignedMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n t : ℕ} (ht : t + 2 ≤ n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasSignedMtp2Law X μ) :
    avgCovGivenCard t X μ ≤ 1 / ((t : ℝ) + 1) := by
  rw [avgCovGivenCard_eq_avg_powersetCard_add_two ht X μ]
  let S := Finset.powersetCard (t + 2) (Finset.univ : Finset (Fin n))
  have hS_pos : 0 < S.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos ht
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  calc ((S.card : ℝ)⁻¹) *
        ∑ U ∈ S, ((U.offDiag.card : ℝ)⁻¹) *
          ∑ ij ∈ U.offDiag, avgAbsCondCovGiven (U \ {ij.1, ij.2}) ij.1 ij.2 X μ
      ≤ ((S.card : ℝ)⁻¹) * ∑ _ ∈ S, (1 / ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun U hU ↦ avg_offDiag_subset_avgAbsCondCovGiven_le hX h hU)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 / ((t : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hS_ne]

/-- **Sharp $1 / (t + 1)$ Pinned Covariance Bound for $\mathrm{MTP}_2$ Laws.** For every
$\mathrm{MTP}_2$ random vector $X$ on $\{0, 1\}^n$ and every $t \in \mathbb{N}$ with
$t + 2 \le n$, $\mathrm{avgCov}_{\mid t}(X) \le 1 / (t + 1)$. -/
theorem avgCovGivenCard_le_one_div_add_one_of_hasMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n t : ℕ} (ht : t + 2 ≤ n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ) :
    avgCovGivenCard t X μ ≤ 1 / ((t : ℝ) + 1) :=
  avgCovGivenCard_le_one_div_add_one_of_hasSignedMtp2Law ht hX h.hasSignedMtp2Law

end SubsetBound

/-! ### 4. Confirmation of Conjecture A of Allen, O'Donnell, and Zhou -/

section ConjectureA

/-- **Explicit $t = \lfloor 1 / \varepsilon \rfloor$ Correlation Rounding Bound for Signed
$\mathrm{MTP}_2$ Laws.** Whenever $\varepsilon > 0$ and $\lfloor 1 / \varepsilon \rfloor + 2 \le n$,
there exists $t \le 1 / \varepsilon$ with $t + 2 \le n$ and $\mathrm{avgCov}_{\mid t}(X) \le
\varepsilon$. -/
theorem exists_avgCovGivenCard_le_of_hasSignedMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasSignedMtp2Law X μ)
    {ε : ℝ} (hε : 0 < ε) (hn : Nat.floor (1 / ε) + 2 ≤ n) :
    ∃ t : ℕ, t + 2 ≤ n ∧ (t : ℝ) ≤ 1 / ε ∧ avgCovGivenCard t X μ ≤ ε := by
  refine ⟨Nat.floor (1 / ε), hn, Nat.floor_le (by positivity), ?_⟩
  refine (avgCovGivenCard_le_one_div_add_one_of_hasSignedMtp2Law hn hX h).trans ?_
  have hlt : 1 / ε < (Nat.floor (1 / ε) : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
  calc 1 / ((Nat.floor (1 / ε) : ℝ) + 1)
      ≤ 1 / (1 / ε) := one_div_le_one_div_of_le (one_div_pos.mpr hε) hlt.le
    _ = ε := one_div_one_div ε

/-- **Explicit $t = \lfloor 1 / \varepsilon \rfloor$ Correlation Rounding Bound for $\mathrm{MTP}_2$
Laws.** -/
theorem exists_avgCovGivenCard_le_of_hasMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ)
    {ε : ℝ} (hε : 0 < ε) (hn : Nat.floor (1 / ε) + 2 ≤ n) :
    ∃ t : ℕ, t + 2 ≤ n ∧ (t : ℝ) ≤ 1 / ε ∧ avgCovGivenCard t X μ ≤ ε :=
  exists_avgCovGivenCard_le_of_hasSignedMtp2Law hX h.hasSignedMtp2Law hε hn

/-- **Confirmation of Conjecture A of Allen, O'Donnell, and Zhou for Signed $\mathrm{MTP}_2$ Laws.**
There exists an absolute constant $C > 0$ (namely $C = 1$) such that for every signed
$\mathrm{MTP}_2$ Boolean vector $X \in \{0, 1\}^n$ and every $\varepsilon > 0$ with
$C / \varepsilon + 2 \le n$, some conditioning size $t \le C / \varepsilon$ with $t + 2 \le n$
achieves $\mathrm{avgCov}_{\mid t}(X) \le \varepsilon$. -/
theorem allen_odonnell_zhou_conjecture_a_signed_mtp2.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}
        (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Fin n → Bool),
        Measurable X → HasSignedMtp2Law X μ →
        ∀ ε : ℝ, 0 < ε → C / ε + 2 ≤ (n : ℝ) →
        ∃ t : ℕ, t + 2 ≤ n ∧ (t : ℝ) ≤ C / ε ∧ avgCovGivenCard t X μ ≤ ε := by
  refine ⟨1, zero_lt_one, fun {Ω} _ {n} μ _ X hX h ε hε hn ↦ ?_⟩
  have hfloor_le : (Nat.floor (1 / ε) : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hn_cast : ((Nat.floor (1 / ε) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact exists_avgCovGivenCard_le_of_hasSignedMtp2Law hX h hε (Nat.cast_le.mp hn_cast)

/-- **Confirmation of Conjecture A of Allen, O'Donnell, and Zhou for $\mathrm{MTP}_2$ Laws.** -/
theorem allen_odonnell_zhou_conjecture_a_mtp2.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}
        (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Fin n → Bool),
        Measurable X → HasMtp2Law X μ →
        ∀ ε : ℝ, 0 < ε → C / ε + 2 ≤ (n : ℝ) →
        ∃ t : ℕ, t + 2 ≤ n ∧ (t : ℝ) ≤ C / ε ∧ avgCovGivenCard t X μ ≤ ε := by
  refine ⟨1, zero_lt_one, fun {Ω} _ {n} μ _ X hX h ε hε hn ↦ ?_⟩
  have hfloor_le : (Nat.floor (1 / ε) : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hn_cast : ((Nat.floor (1 / ε) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact exists_avgCovGivenCard_le_of_hasMtp2Law hX h hε (Nat.cast_le.mp hn_cast)

end ConjectureA

/-! ### 5. Non-Degenerate $4$-Variable Signed-$\mathrm{MTP}_2$ Correlation Rounding Witness -/

section QuadWitness

private lemma fin_four_ext_iff {α : Type*} {x y : Fin 4 → α} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact ⟨h0, h1, h2, h3⟩

private lemma two_atom_quad_real_singleton (u v x : Fin 4 → Bool) :
    (((2 : ℝ≥0∞)⁻¹) • Measure.dirac u + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac v).real {x} =
      (if x = u then (1 / 2 : ℝ) else 0) + (if x = v then (1 / 2 : ℝ) else 0) := by
  rw [measureReal_def]
  simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h1 : (if u = x then (2 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := by split_ifs <;> simp
  have h2 : (if v = x then (2 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := by split_ifs <;> simp
  rw [ENNReal.toReal_add h1 h2]
  congr 1
  · by_cases hxu : x = u
    · subst hxu; norm_num
    · simp [hxu, Ne.symm hxu]
  · by_cases hxv : x = v
    · subst hxv; norm_num
    · simp [hxv, Ne.symm hxv]

/-- Concrete negatively correlated $4$-variable signed-$\mathrm{MTP}_2$ probability measure on
$\mathrm{Fin}\,4 \to \mathrm{Bool}$, supported with equal weight $1 / 2$ on
`![false, true, false, false]` and `![true, false, false, false]`. -/
def antiferromagneticQuadMeasure : Measure (Fin 4 → Bool) :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.dirac ![false, true, false, false] +
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac ![true, false, false, false]

/-- Explicit two-atom Dirac formula for `antiferromagneticQuadMeasure`. -/
theorem antiferromagneticQuadMeasure_def :
    antiferromagneticQuadMeasure =
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac ![false, true, false, false] +
        ((2 : ℝ≥0∞)⁻¹) • Measure.dirac ![true, false, false, false] := by
  rfl

/-- `antiferromagneticQuadMeasure` is a probability measure on `Fin 4 → Bool`. -/
instance isProbabilityMeasure_antiferromagneticQuadMeasure :
    IsProbabilityMeasure antiferromagneticQuadMeasure := by
  refine ⟨?_⟩
  rw [antiferromagneticQuadMeasure_def]
  simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.inv_two_add_inv_two]

/-- The canonical coordinate vector `id` under `antiferromagneticQuadMeasure` has a signed
$\mathrm{MTP}_2$ law (via flipping coordinate `1`). -/
theorem hasSignedMtp2Law_antiferromagneticQuadMeasure :
    HasSignedMtp2Law id antiferromagneticQuadMeasure := by
  rw [hasSignedMtp2Law_iff]
  let ε : Fin 4 → Bool := ![false, true, false, false]
  let u₀ : Fin 4 → Bool := ![false, false, false, false]
  let u₁ : Fin 4 → Bool := ![true, true, false, false]
  refine ⟨ε, ?_⟩
  rw [hasMtp2Law_iff]
  change ProbabilityTheory.IsLogSupermodularMeasure (antiferromagneticQuadMeasure.map (coordFlip ε))
  have hf : Measurable (coordFlip ε) := measurable_coordFlip ε
  have hmap : antiferromagneticQuadMeasure.map (coordFlip ε) =
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac u₀ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac u₁ := by
    have h0 : coordFlip ε ![false, true, false, false] = u₀ := by
      simp [ε, u₀, fin_four_ext_iff, coordFlip_apply]
    have h1 : coordFlip ε ![true, false, false, false] = u₁ := by
      simp [ε, u₁, fin_four_ext_iff, coordFlip_apply]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hf hs, antiferromagneticQuadMeasure_def]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hf hs),
      Measure.dirac_apply' _ hs, smul_eq_mul]
    congr 2
    · by_cases hs0 : u₀ ∈ s
      · have hp0 : (![false, true, false, false] : Fin 4 → Bool) ∈ coordFlip ε ⁻¹' s := by
          simpa only [Set.mem_preimage, h0] using hs0
        rw [Set.indicator_of_mem hp0, Set.indicator_of_mem hs0]
        rfl
      · have hp0 : (![false, true, false, false] : Fin 4 → Bool) ∉ coordFlip ε ⁻¹' s := by
          simpa only [Set.mem_preimage, h0] using hs0
        rw [Set.indicator_of_notMem hp0, Set.indicator_of_notMem hs0]
    · by_cases hs1 : u₁ ∈ s
      · have hp1 : (![true, false, false, false] : Fin 4 → Bool) ∈ coordFlip ε ⁻¹' s := by
          simpa only [Set.mem_preimage, h1] using hs1
        rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hs1]
        rfl
      · have hp1 : (![true, false, false, false] : Fin 4 → Bool) ∉ coordFlip ε ⁻¹' s := by
          simpa only [Set.mem_preimage, h1] using hs1
        rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hs1]
  rw [ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal]
  have hreal : ∀ z : Fin 4 → Bool,
      (antiferromagneticQuadMeasure.map (coordFlip ε)).real {z} =
        (if z = u₀ then (1 / 2 : ℝ) else 0) + (if z = u₁ then (1 / 2 : ℝ) else 0) :=
    fun z ↦ by rw [hmap]; exact two_atom_quad_real_singleton u₀ u₁ z
  have hle : u₀ ≤ u₁ := by
    rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_one]
    decide
  intro x y
  by_cases hx : x = u₀ ∨ x = u₁
  · by_cases hy : y = u₀ ∨ y = u₁
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp
      · rw [inf_eq_left.mpr hle, sup_eq_right.mpr hle]
      · rw [inf_eq_right.mpr hle, sup_eq_left.mpr hle, mul_comm]
      · simp
    · simp only [not_or] at hy
      have hy0 : (antiferromagneticQuadMeasure.map (coordFlip ε)).real {y} = 0 := by
        simp [hreal, hy.1, hy.2]
      rw [hy0, mul_zero]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · simp only [not_or] at hx
    have hx0 : (antiferromagneticQuadMeasure.map (coordFlip ε)).real {x} = 0 := by
      simp [hreal, hx.1, hx.2]
    rw [hx0, zero_mul]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- `antiferromagneticQuadMeasure` does **not** have an unsigned $\mathrm{MTP}_2$ law. -/
theorem not_hasMtp2Law_antiferromagneticQuadMeasure :
    ¬ HasMtp2Law id antiferromagneticQuadMeasure := by
  rw [hasMtp2Law_id_iff, ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal]
  intro h
  have hbad := h ![false, true, false, false] ![true, false, false, false]
  have hinf :
      (![false, true, false, false] : Fin 4 → Bool) ⊓ ![true, false, false, false] =
        ![false, false, false, false] := by
    rw [fin_four_ext_iff]; decide
  have hsup :
      (![false, true, false, false] : Fin 4 → Bool) ⊔ ![true, false, false, false] =
        ![true, true, false, false] := by
    rw [fin_four_ext_iff]; decide
  rw [hinf, hsup, antiferromagneticQuadMeasure_def] at hbad
  simp only [two_atom_quad_real_singleton, fin_four_ext_iff] at hbad
  norm_num at hbad

/-- At $t = 0$, `antiferromagneticQuadMeasure` has strictly positive average unpinned covariance
$\mathrm{avgCov}_{\mid 0}(X) > 0$. -/
theorem avgCovGivenCard_zero_antiferromagneticQuadMeasure_pos :
    0 < avgCovGivenCard 0 id antiferromagneticQuadMeasure := by
  rw [avgCovGivenCard_def, Finset.powersetCard_zero, Finset.card_singleton, Nat.cast_one, inv_one,
    one_mul, Finset.sum_singleton]
  have hoff_pos : 0 < ((∅ : Finset (Fin 4))ᶜ.offDiag.card : ℝ) := by
    exact_mod_cast card_compl_offDiag_pos_of_mem_powersetCard (t := 0) (by decide)
      (by simp : (∅ : Finset (Fin 4)) ∈ Finset.powersetCard 0 Finset.univ)
  refine mul_pos (inv_pos.mpr hoff_pos) ?_
  have hmem : ((0 : Fin 4), (1 : Fin 4)) ∈ (∅ : Finset (Fin 4))ᶜ.offDiag := by decide
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun ij _ ↦ avgAbsCondCovGiven_nonneg ∅ ij.1 ij.2 id _) hmem)
  rw [avgAbsCondCovGiven_eq_sum_fiberCondCovVal ∅ 0 1 measurable_id, Measure.map_id]
  let z₀ : (∅ : Finset (Fin 4)) → Bool := fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)
  have huniv : (Finset.univ : Finset ((∅ : Finset (Fin 4)) → Bool)) = {z₀} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext k
    exact False.elim (Finset.notMem_empty k.1 k.2)
  rw [huniv, Finset.sum_singleton]
  have hres : ∀ x : Fin 4 → Bool, coordRestrict ∅ x = z₀ := fun x ↦ by
    ext k
    exact False.elim (Finset.notMem_empty k.1 k.2)
  have hjoint_val : ∀ a b : Bool,
      fiberJointProb antiferromagneticQuadMeasure ∅ 0 1 z₀ a b =
        (if a = false ∧ b = true then (1 / 2 : ℝ) else 0) +
          (if a = true ∧ b = false then (1 / 2 : ℝ) else 0) := fun a b ↦ by
    rw [fiberJointProb_def, antiferromagneticQuadMeasure_def, measureReal_def]
    have hset : {x : Fin 4 → Bool | x 0 = a ∧ x 1 = b ∧ coordRestrict ∅ x = z₀} =
        {x : Fin 4 → Bool | x 0 = a ∧ x 1 = b} := by
      ext x; simp [hres x]
    have hmeas : MeasurableSet {x : Fin 4 → Bool | x 0 = a ∧ x 1 = b} :=
      MeasurableSet.of_discrete
    rw [hset, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
    cases a <;> cases b <;>
      simp [Set.mem_ofPred_eq, ENNReal.toReal_inv]
  have hmarg : fiberMarginalProb antiferromagneticQuadMeasure ∅ z₀ = 1 := by
    rw [fiberMarginalProb_eq_sum_four antiferromagneticQuadMeasure ∅ 0 1 z₀]
    simp only [hjoint_val]
    norm_num
  have hcov : fiberCondCovVal antiferromagneticQuadMeasure ∅ 0 1 z₀ = -1 / 4 := by
    rw [fiberCondCovVal_def, hmarg]
    simp only [one_ne_zero, ↓reduceIte, hjoint_val]
    norm_num
  rw [hmarg, hcov]
  norm_num

/-- **Joint Non-Vacuity Witness for Signed-$\mathrm{MTP}_2$ Correlation Rounding.** On $n = 4$
coordinates at accuracy $\varepsilon = 1 / 2$, `antiferromagneticQuadMeasure` simultaneously
satisfies `HasSignedMtp2Law`, fails `HasMtp2Law`, has strictly positive unpinned covariance
$\mathrm{avgCov}_{\mid 0}(X) > 0$, and admits a valid conditioning size $t \le 2$ with $t + 2 \le 4$
and $\mathrm{avgCov}_{\mid t}(X) \le 1 / 2$. -/
theorem antiferromagneticQuadMeasure_conjecture_a_witness :
    HasSignedMtp2Law id antiferromagneticQuadMeasure ∧
      ¬ HasMtp2Law id antiferromagneticQuadMeasure ∧
      0 < avgCovGivenCard 0 id antiferromagneticQuadMeasure ∧
      ∃ t : ℕ, t + 2 ≤ 4 ∧ (t : ℝ) ≤ 2 ∧
        avgCovGivenCard t id antiferromagneticQuadMeasure ≤ 1 / 2 := by
  refine ⟨hasSignedMtp2Law_antiferromagneticQuadMeasure,
    not_hasMtp2Law_antiferromagneticQuadMeasure,
    avgCovGivenCard_zero_antiferromagneticQuadMeasure_pos, ?_⟩
  have hfloor : Nat.floor (1 / (1 / 2 : ℝ)) + 2 ≤ 4 := by norm_num
  obtain ⟨t, ht4, htle, hcov⟩ := exists_avgCovGivenCard_le_of_hasSignedMtp2Law
    measurable_id hasSignedMtp2Law_antiferromagneticQuadMeasure
    (by norm_num : (0 : ℝ) < 1 / 2) hfloor
  refine ⟨t, ht4, ?_, hcov⟩
  linarith

end QuadWitness

end Papers.arxiv_2609_10474
