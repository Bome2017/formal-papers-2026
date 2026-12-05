module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Thinning

/-!
# Subset-Selection Channel, Four-Type Pairwise Chi-Square Budget, and Inverse Estimator

Formalizes the channel construction, pairwise $\chi^2$ budget, and coordinate-inclusion inverse
estimator from Section 12 of Alex Shvets, *"Growing Alphabets in Canonical
Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`) under standard Lean axioms:

1. Subset-selection output alphabet `SubsetAlphabet d s` and channel `subsetSelChannel`, with
Markov kernel, full-support, and $\varepsilon_0$-LDP proofs.
2. Exact four-type combinatorial count and pairwise $\chi^2$ divergence `ssBudget`, giving
`pairwiseChiSq_subsetSelChannel` and
   `maxPairwiseChiSq_subsetSelChannel`.
3. Coordinate-inclusion inverse estimator `subsetSelEstimator` and exact projected fixed-composition
   risk `ssRisk` (`\label{eq:ss-pr}`–`\label{eq:ss-risk}`), proved in
   `subsetSelEstimator_properties`.

## Main declarations

- `Papers.arxiv_2603_18080.SubsetAlphabet`, `Papers.arxiv_2603_18080.subsetSelChannel`,
  `Papers.arxiv_2603_18080.ssBudget`, `Papers.arxiv_2603_18080.pairwiseChiSq_subsetSelChannel`,
  `Papers.arxiv_2603_18080.maxPairwiseChiSq_subsetSelChannel`
- `Papers.arxiv_2603_18080.ssInclusionCount`, `Papers.arxiv_2603_18080.ssHitProb`,
  `Papers.arxiv_2603_18080.ssMissProb`, `Papers.arxiv_2603_18080.subsetSelEstimator`,
  `Papers.arxiv_2603_18080.ssRisk`, `Papers.arxiv_2603_18080.subsetSelEstimator_properties`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`), `\label{eq:ss-risk}`.
-/

public section

open ProbabilityTheory InformationTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2603_18080

/-! ### Subset-Selection Channel and Four-Type Pairwise Chi-Square Budget -/

section SubsetChannel

/-- Output alphabet $\binom{[d]}{s} = \{S \subseteq \mathrm{Fin}\,d : |S| = s\}$. -/
abbrev SubsetAlphabet (d s : ℕ) : Type := {S : Finset (Fin d) // S.card = s}

/-- Cardinality of `SubsetAlphabet d s` equals $\binom{d}{s}$. -/
lemma card_subsetAlphabet (d s : ℕ) : Fintype.card (SubsetAlphabet d s) = d.choose s := by
  rw [Fintype.card_subtype, show Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = s) =
    Finset.powersetCard s Finset.univ by ext; simp, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_subsetAlphabet_mem (d s : ℕ) (hs : 1 ≤ s) (a : Fin d) :
    (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1)).card = (d - 1).choose (s - 1) := by
  refine (Finset.card_bij (t := ((Finset.univ : Finset (Fin d)).erase a).powersetCard (s - 1))
    (fun S _ ↦ S.1.erase a)
    (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
      by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2, S.2]⟩)
    (fun S₁ hS₁ S₂ hS₂ h ↦ Subtype.ext <| by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h])
    (fun T hT ↦ by
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have haT : a ∉ T := fun ha ↦ (Finset.mem_erase.mp (hTsub ha)).1 rfl
      refine ⟨⟨insert a T, by rw [Finset.card_insert_of_notMem haT, hTcard]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert haT⟩)).trans ?_
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

private lemma card_subsetAlphabet_mem_notMem (d s : ℕ) (hs : 1 ≤ s) {a b : Fin d} (hab : a ≠ b) :
    (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1 ∧ b ∉ S.1)).card =
      (d - 2).choose (s - 1) := by
  refine (Finset.card_bij
    (t := (((Finset.univ : Finset (Fin d)).erase a).erase b).powersetCard (s - 1))
    (fun S _ ↦ S.1.erase a)
    (fun S hS ↦ by
      rcases (Finset.mem_filter.mp hS).2 with ⟨haS, hbS⟩
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem haS, S.2]⟩
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨fun hxb ↦ hbS (hxb ▸ hx.2), Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩⟩)
    (fun S₁ hS₁ S₂ hS₂ h ↦ Subtype.ext <| by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2.1,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2.1, h])
    (fun T hT ↦ by
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have haT : a ∉ T := fun ha ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub ha)).2).1 rfl
      have hbT : b ∉ T := fun hb ↦ (Finset.mem_erase.mp (hTsub hb)).1 rfl
      refine ⟨⟨insert a T, by rw [Finset.card_insert_of_notMem haT, hTcard]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
          fun hb ↦ (Finset.mem_insert.mp hb).elim (fun h ↦ hab h.symm) hbT⟩,
        Finset.erase_insert haT⟩)).trans ?_
  have hb_in : b ∈ (Finset.univ : Finset (Fin d)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem hb_in,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    show d - 1 - 1 = d - 2 by omega]

private lemma card_subsetAlphabet_mem_mem (d s : ℕ) {a b : Fin d} (hab : a ≠ b) :
    (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1 ∧ b ∈ S.1)).card =
      if s ≤ 1 then 0 else (d - 2).choose (s - 2) := by
  split_ifs with hs1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro S _ ⟨haS, hbS⟩
    have hsub : ({a, b} : Finset (Fin d)) ⊆ S.1 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact haS
      · rwa [Finset.mem_singleton.mp hz]
    have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hab, S.2] at hcard; omega
  · have hs2 : 2 ≤ s := by omega
    refine (Finset.card_bij
      (t := (((Finset.univ : Finset (Fin d)).erase a).erase b).powersetCard (s - 2))
      (fun S _ ↦ (S.1.erase a).erase b)
      (fun S hS ↦ by
        rcases (Finset.mem_filter.mp hS).2 with ⟨haS, hbS⟩
        have hb_in : b ∈ S.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
          rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haS, S.2]; omega⟩
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx.2).1, Finset.mem_univ _⟩⟩)
      (fun S₁ hS₁ S₂ hS₂ h ↦ Subtype.ext <| by
        rcases (Finset.mem_filter.mp hS₁).2 with ⟨ha₁, hb₁⟩
        rcases (Finset.mem_filter.mp hS₂).2 with ⟨ha₂, hb₂⟩
        have hb₁' : b ∈ S₁.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb₁⟩
        have hb₂' : b ∈ S₂.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb₂⟩
        have heq : S₁.1.erase a = S₂.1.erase a := by
          rw [← Finset.insert_erase hb₁', ← Finset.insert_erase hb₂', h]
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq])
      (fun T hT ↦ by
        rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have haT : a ∉ T := fun ha ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub ha)).2).1 rfl
        have hbT : b ∉ T := fun hb ↦ (Finset.mem_erase.mp (hTsub hb)).1 rfl
        have ha_ins : a ∉ insert b T := fun ha ↦ (Finset.mem_insert.mp ha).elim hab haT
        refine ⟨⟨insert a (insert b T), by
            rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hTcard]
            omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
        rw [Finset.erase_insert ha_ins, Finset.erase_insert hbT])).trans ?_
    have hb_in : b ∈ (Finset.univ : Finset (Fin d)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hb_in,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      show d - 1 - 1 = d - 2 by omega]

private lemma choose_one_sub_nat {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    d * (d - 1).choose (s - 1) = s * d.choose s := by
  have h := Nat.add_one_mul_choose_eq (d - 1) (s - 1)
  rw [show d - 1 + 1 = d by omega, show s - 1 + 1 = s by omega] at h; linarith

private lemma choose_two_sub_one_real {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1) :
    (d : ℝ) * ((d : ℝ) - 1) * ((d - 2).choose (s - 1) : ℝ) =
      (s : ℝ) * ((d : ℝ) - (s : ℝ)) * (d.choose s : ℝ) := by
  have hsymm₁ : (d - 2).choose (s - 1) = (d - 2).choose (d - 1 - s) := by
    rw [← Nat.choose_symm (by omega : s - 1 ≤ d - 2)]; congr 1; omega
  have hsymm₂ : (d - 1).choose (s - 1) = (d - 1).choose (d - s) := by
    rw [← Nat.choose_symm (by omega : s - 1 ≤ d - 1)]; congr 1; omega
  have h2 := Nat.add_one_mul_choose_eq (d - 2) (d - 1 - s)
  rw [show d - 2 + 1 = d - 1 by omega, show d - 1 - s + 1 = d - s by omega] at h2
  have hnat : d * (d - 1) * (d - 2).choose (s - 1) = s * (d - s) * d.choose s := by
    calc d * (d - 1) * (d - 2).choose (s - 1)
        = d * ((d - 1) * (d - 2).choose (d - 1 - s)) := by rw [hsymm₁]; ring
      _ = (d - s) * (d * (d - 1).choose (s - 1)) := by rw [h2, ← hsymm₂]; ring
      _ = s * (d - s) * d.choose s := by rw [choose_one_sub_nat (by omega) hs]; ring
  have hcast : ((d * (d - 1) * (d - 2).choose (s - 1) : ℕ) : ℝ) =
      ((s * (d - s) * d.choose s : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : s ≤ d)] at hcast
  exact hcast

private lemma card_mem_mem_real {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1) {a b : Fin d}
    (hab : a ≠ b) :
    (d : ℝ) * ((d : ℝ) - 1) *
        ((Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1 ∧ b ∈ S.1)).card : ℝ) =
      (s : ℝ) * ((s : ℝ) - 1) * (d.choose s : ℝ) := by
  rw [card_subsetAlphabet_mem_mem d s hab]; split_ifs with hs1
  · have hseq : s = 1 := by omega
    subst hseq; norm_num
  · have hs2 : 2 ≤ s := by omega
    have h1 := Nat.add_one_mul_choose_eq (d - 2) (s - 2)
    rw [show d - 2 + 1 = d - 1 by omega, show s - 2 + 1 = s - 1 by omega] at h1
    have hnat : d * (d - 1) * (d - 2).choose (s - 2) = s * (s - 1) * d.choose s := by
      calc d * (d - 1) * (d - 2).choose (s - 2)
          = (s - 1) * (d * (d - 1).choose (s - 1)) := by rw [mul_assoc, h1]; ring
        _ = s * (s - 1) * d.choose s := by rw [choose_one_sub_nat (by omega) hs]; ring
    have hcast : ((d * (d - 1) * (d - 2).choose (s - 2) : ℕ) : ℝ) =
        ((s * (s - 1) * d.choose s : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hs] at hcast; exact hcast

/-- Subset-selection channel $SS(d, s, \lambda)$. -/
noncomputable def subsetSelChannel (d s : ℕ) (lam : ℝ) (x : Fin d)
    (S : SubsetAlphabet d s) : ℝ :=
  ((d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))) *
    (if x ∈ S.1 then lam else 1)

/-- Unapplied unfolding formula for `subsetSelChannel`. -/
lemma subsetSelChannel_def (d s : ℕ) (lam : ℝ) :
    subsetSelChannel d s lam = fun x S ↦
      ((d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))) *
        (if x ∈ S.1 then lam else 1) := by rfl

/-- Pointwise evaluation of `subsetSelChannel`. -/
@[simp, grind =]
lemma subsetSelChannel_apply (d s : ℕ) (lam : ℝ) (x : Fin d) (S : SubsetAlphabet d s) :
    subsetSelChannel d s lam x S =
      ((d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))) *
        (if x ∈ S.1 then lam else 1) := by rfl

/-- Strict positivity of the normalizing denominator $\lambda s + d - s$ for
$1 \le s \le d - 1$ and $\lambda \ge 0$. -/
lemma ssDenom_pos {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < lam * (s : ℝ) + (d : ℝ) - (s : ℝ) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsd' : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ d)
  nlinarith

private lemma ssChoose_pos {d s : ℕ} (hsd : s ≤ d) : (0 : ℝ) < (d.choose s : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos hsd)

/-- Strict positivity of $d - 1$ in `ℝ` for $2 \le d$. -/
lemma ssDim_sub_one_pos {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Strict positivity of $d - s$ in `ℝ` for $1 \le s \le d - 1$. -/
lemma ssSub_pos {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1) : (0 : ℝ) < (d : ℝ) - (s : ℝ) := by
  have hsd' : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ d)
  linarith

/-- `subsetSelChannel d s lam` is a discrete Markov kernel for $1 \le s \le d - 1$ and
$\lambda \ge 0$. -/
theorem isDiscreteMarkovKernel_subsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 ≤ lam) : IsDiscreteMarkovKernel (subsetSelChannel d s lam) := by
  have hden := ssDenom_pos hs hsd hlam
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x S ↦ mul_nonneg (div_nonneg hd_pos.le (mul_pos hch hden).le)
    (by split_ifs <;> linarith), fun x ↦ ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : SubsetAlphabet d s ↦ x ∈ S.1)]
  have hnat : (d : ℝ) * ((d - 1).choose (s - 1) : ℝ) = (s : ℝ) * (d.choose s : ℝ) := by
    exact_mod_cast choose_one_sub_nat (by omega) hs
  let den : ℝ := (d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ))
  have hden0 : den ≠ 0 := (mul_pos hch hden).ne'
  have h1 : ∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ x ∈ S.1),
      subsetSelChannel d s lam x S = ((d.choose s : ℝ) * (lam * (s : ℝ))) / den := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ((d : ℝ) / den) * lam)
        fun S hS ↦ by simp [subsetSelChannel_apply, den, (Finset.mem_filter.mp hS).2],
      Finset.sum_const, card_subsetAlphabet_mem d s hs x, nsmul_eq_mul]
    field_simp [hden0]; rw [mul_comm ((d - 1).choose (s - 1) : ℝ) (d : ℝ), hnat]; ring
  have hcompl_card : (d - 1).choose (s - 1) +
      (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ x ∉ S.1)).card = d.choose s := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun S : SubsetAlphabet d s ↦ x ∈ S.1)
    rwa [card_subsetAlphabet_mem d s hs x, Finset.card_univ, card_subsetAlphabet] at h
  have h2 : ∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ x ∉ S.1),
      subsetSelChannel d s lam x S = ((d.choose s : ℝ) * ((d : ℝ) - (s : ℝ))) / den := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ((d : ℝ) / den) * 1)
        fun S hS ↦ by simp [subsetSelChannel_apply, den, (Finset.mem_filter.mp hS).2],
      Finset.sum_const, nsmul_eq_mul]
    have hcast : ((d - 1).choose (s - 1) : ℝ) +
        ((Finset.univ.filter (fun S : SubsetAlphabet d s ↦ x ∉ S.1)).card : ℝ) =
        (d.choose s : ℝ) := by exact_mod_cast hcompl_card
    have hc : ((Finset.univ.filter (fun S : SubsetAlphabet d s ↦ x ∉ S.1)).card : ℝ) * (d : ℝ) =
        ((d : ℝ) - (s : ℝ)) * (d.choose s : ℝ) := by nlinarith [hcast, hnat]
    field_simp [hden0]; rw [hc]; ring
  rw [h1, h2, ← add_div, show (d.choose s : ℝ) * (lam * (s : ℝ)) +
    (d.choose s : ℝ) * ((d : ℝ) - (s : ℝ)) = den by dsimp [den]; ring, div_self hden0]

/-- `subsetSelChannel d s lam` has full support for $1 \le s \le d - 1$ and $\lambda > 0$. -/
theorem hasFullSupport_subsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 < lam) : HasFullSupport (subsetSelChannel d s lam) := by
  have hden := ssDenom_pos hs hsd hlam.le
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine hasFullSupport_iff.mpr fun x S ↦ mul_pos (div_pos hd_pos (mul_pos hch hden)) ?_
  split_ifs <;> linarith

/-- `subsetSelChannel d s (Real.exp ε₀)` is $\varepsilon_0$-LDP for $1 \le s \le d - 1$ and
$\varepsilon_0 \ge 0$. -/
theorem isLDP_subsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : IsLDP (subsetSelChannel d s (Real.exp ε₀)) ε₀ := by
  have hlam : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hden := ssDenom_pos hs hsd (Real.exp_pos ε₀).le
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine ⟨isDiscreteMarkovKernel_subsetSelChannel hs hsd (Real.exp_pos ε₀).le, fun x x' S ↦ ?_⟩
  simp only [subsetSelChannel_apply]; rw [mul_left_comm (Real.exp ε₀)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hd_pos.le (mul_pos hch hden).le)
  split_ifs <;> nlinarith [Real.exp_pos ε₀]

/-- Canonical pairwise $\chi^2$ budget:
$C_{d,s}(\lambda) := \frac{s(d - s)(\lambda - 1)^2(\lambda + 1)}
{\lambda(d - 1)(\lambda s + d - s)}$. -/
noncomputable def ssBudget (d : ℕ) (s lam : ℝ) : ℝ :=
  s * ((d : ℝ) - s) * (lam - 1) ^ 2 * (lam + 1) /
    (lam * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s))

/-- Unfolding formula for `ssBudget`. -/
lemma ssBudget_def (d : ℕ) (s lam : ℝ) :
    ssBudget d s lam = s * ((d : ℝ) - s) * (lam - 1) ^ 2 * (lam + 1) /
      (lam * ((d : ℝ) - 1) * (lam * s + (d : ℝ) - s)) := by rfl

/-- Exact pairwise $\chi^2$ divergence of `subsetSelChannel d s lam`,
proved via the four-type count. -/
theorem pairwiseChiSq_subsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 < lam) {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq (subsetSelChannel d s lam) a b = ssBudget d (s : ℝ) lam := by
  have hd : 2 ≤ d := by omega
  have hden := ssDenom_pos hs hsd hlam.le
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos := ssDim_sub_one_pos hd
  let c : ℝ := (d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))
  have hc_pos : 0 < c := div_pos hd_pos (mul_pos hch hden)
  let f : SubsetAlphabet d s → ℝ := fun S ↦
    (subsetSelChannel d s lam b S - subsetSelChannel d s lam a S) ^ 2 /
      subsetSelChannel d s lam a S
  have hf_split : ∑ S : SubsetAlphabet d s, f S =
      (∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1 ∧ b ∉ S.1), f S) +
      (∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ b ∈ S.1 ∧ a ∉ S.1), f S) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : SubsetAlphabet d s ↦ a ∈ S.1),
      ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1)) (fun S ↦ b ∈ S.1),
      ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∉ S.1)) (fun S ↦ b ∈ S.1)]
    have h11 : ∑ S ∈ (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1)).filter
        (fun S ↦ b ∈ S.1), f S = 0 := Finset.sum_eq_zero fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨hS1, hb⟩
      simp [f, subsetSelChannel_apply, (Finset.mem_filter.mp hS1).2, hb]
    have h00 : ∑ S ∈ (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∉ S.1)).filter
        (fun S ↦ b ∉ S.1), f S = 0 := Finset.sum_eq_zero fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨hS1, hb⟩
      simp [f, subsetSelChannel_apply, (Finset.mem_filter.mp hS1).2, hb]
    rw [h11, zero_add, h00, add_zero]
    congr 1 <;> refine Finset.sum_congr (by ext S; simp [Finset.mem_filter, and_comm])
      fun _ _ ↦ rfl
  have h10 : ∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ a ∈ S.1 ∧ b ∉ S.1), f S =
      ((d - 2).choose (s - 1) : ℝ) * (c * (lam - 1) ^ 2 / lam) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c * (lam - 1) ^ 2 / lam) fun S hS ↦ by
        rcases (Finset.mem_filter.mp hS).2 with ⟨ha, hb⟩
        simp only [f, subsetSelChannel_apply, ha, hb, ↓reduceIte]
        change (c * 1 - c * lam) ^ 2 / (c * lam) = c * (lam - 1) ^ 2 / lam
        field_simp [hc_pos.ne', hlam.ne']; ring,
      Finset.sum_const, card_subsetAlphabet_mem_notMem d s hs hab, nsmul_eq_mul]
  have h01 : ∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ b ∈ S.1 ∧ a ∉ S.1), f S =
      ((d - 2).choose (s - 1) : ℝ) * (c * (lam - 1) ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c * (lam - 1) ^ 2) fun S hS ↦ by
        rcases (Finset.mem_filter.mp hS).2 with ⟨hb, ha⟩
        simp only [f, subsetSelChannel_apply, ha, hb, ↓reduceIte]
        change (c * lam - c * 1) ^ 2 / (c * 1) = c * (lam - 1) ^ 2
        field_simp [hc_pos.ne'],
      Finset.sum_const, card_subsetAlphabet_mem_notMem d s hs hab.symm, nsmul_eq_mul]
  rw [pairwiseChiSq_def]; change ∑ S : SubsetAlphabet d s, f S = ssBudget d (s : ℝ) lam
  rw [hf_split, h10, h01, ssBudget_def]; have hratio := choose_two_sub_one_real hs hsd; dsimp [c]
  field_simp [hd_pos.ne', hd1_pos.ne', hch.ne', hden.ne', hlam.ne']
  rw [show ((d - 2).choose (s - 1) : ℝ) * (d : ℝ) * (lam - 1) ^ 2 * (1 + lam) * ((d : ℝ) - 1) =
    ((d : ℝ) * ((d : ℝ) - 1) * ((d - 2).choose (s - 1) : ℝ)) * (lam - 1) ^ 2 * (lam + 1) by ring,
    hratio]; ring

/-- Worst-case pairwise $\chi^2$ divergence of `subsetSelChannel d s lam` equals
`ssBudget d s lam`. -/
theorem maxPairwiseChiSq_subsetSelChannel {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 < lam) :
    maxPairwiseChiSq (subsetSelChannel d s lam) = ssBudget d (s : ℝ) lam := by
  have hd : 2 ≤ d := by omega
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  refine le_antisymm (maxPairwiseChiSq_le_iff.mpr fun a b hab ↦
    (pairwiseChiSq_subsetSelChannel hs hsd hlam hab).le) ?_
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [← pairwiseChiSq_subsetSelChannel hs hsd hlam hne]
  exact pairwiseChiSq_le_maxPairwiseChiSq _ hne

end SubsetChannel

/-! ### Coordinate-Inclusion Inverse Estimator and Fixed-Composition Risk -/

section SubsetEstimator

/-- Coordinate-inclusion counts $C_j(N) := \sum_{S : j \in S} N_S$. -/
def ssInclusionCount (d s : ℕ) {n : ℕ} (N : ValidHist (Y := SubsetAlphabet d s) n)
    (j : Fin d) : ℕ :=
  ∑ S : SubsetAlphabet d s, if j ∈ S.1 then N.1 S else 0

/-- Unapplied unfolding formula for `ssInclusionCount`. -/
lemma ssInclusionCount_def (d s : ℕ) {n : ℕ} (N : ValidHist (Y := SubsetAlphabet d s) n) :
    ssInclusionCount d s N = fun j ↦ ∑ S : SubsetAlphabet d s, if j ∈ S.1 then N.1 S else 0 :=
  by rfl

/-- Pointwise evaluation of `ssInclusionCount`. -/
@[simp, grind =]
lemma ssInclusionCount_apply (d s : ℕ) {n : ℕ} (N : ValidHist (Y := SubsetAlphabet d s) n)
    (j : Fin d) :
    ssInclusionCount d s N j = ∑ S : SubsetAlphabet d s, if j ∈ S.1 then N.1 S else 0 := by rfl

/-- Total sum of coordinate-inclusion counts equals $n s$. -/
lemma sum_ssInclusionCount (d s : ℕ) {n : ℕ} (N : ValidHist (Y := SubsetAlphabet d s) n) :
    ∑ j : Fin d, ssInclusionCount d s N j = n * s := by
  simp_rw [ssInclusionCount_apply]; rw [Finset.sum_comm]
  have hS : ∀ S : SubsetAlphabet d s,
      (∑ j : Fin d, if j ∈ S.1 then N.1 S else 0) = s * N.1 S := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      show Finset.univ.filter (fun j : Fin d ↦ j ∈ S.1) = S.1 by ext; simp, S.2]
  simp_rw [hS, ← Finset.mul_sum, N.2, mul_comm]

/-- Inclusion probability $p_s = \frac{\lambda s}{d + s(\lambda - 1)}$. -/
noncomputable def ssHitProb (d : ℕ) (s lam : ℝ) : ℝ := lam * s / ((d : ℝ) + s * (lam - 1))

/-- Unfolding formula for `ssHitProb`. -/
lemma ssHitProb_def (d : ℕ) (s lam : ℝ) :
    ssHitProb d s lam = lam * s / ((d : ℝ) + s * (lam - 1)) := by rfl

/-- Non-target inclusion probability. -/
noncomputable def ssMissProb (d : ℕ) (s lam : ℝ) : ℝ :=
  s * (lam * (s - 1) + (d : ℝ) - s) / (((d : ℝ) - 1) * ((d : ℝ) + s * (lam - 1)))

/-- Unfolding formula for `ssMissProb`. -/
lemma ssMissProb_def (d : ℕ) (s lam : ℝ) :
    ssMissProb d s lam =
      s * (lam * (s - 1) + (d : ℝ) - s) / (((d : ℝ) - 1) * ((d : ℝ) + s * (lam - 1))) := by rfl

/-- Exact difference `ssHitProb d s lam - ssMissProb d s lam`. -/
lemma ssHitProb_sub_ssMissProb {d : ℕ} (hd : 2 ≤ d) (s lam : ℝ)
    (hden : (d : ℝ) + s * (lam - 1) ≠ 0) :
    ssHitProb d s lam - ssMissProb d s lam =
      s * ((d : ℝ) - s) * (lam - 1) / (((d : ℝ) - 1) * ((d : ℝ) + s * (lam - 1))) := by
  have hd1 := (ssDim_sub_one_pos hd).ne'
  rw [ssHitProb_def, ssMissProb_def]; field_simp [hd1, hden]; ring

/-- Identity $p_s + (d - 1) r_s = s$. -/
lemma ssHitProb_add_mul_ssMissProb {d : ℕ} (hd : 2 ≤ d) (s lam : ℝ)
    (hden : (d : ℝ) + s * (lam - 1) ≠ 0) :
    ssHitProb d s lam + ((d : ℝ) - 1) * ssMissProb d s lam = s := by
  have hd1 := (ssDim_sub_one_pos hd).ne'
  rw [ssHitProb_def, ssMissProb_def]; field_simp [hd1, hden]; ring

/-- Nonzeroness of the affine denominator $d + s(\lambda - 1)$ for $1 \le s \le d - 1$ and
$\lambda \ge 0$. -/
lemma ssDenom_add_ne_zero {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 ≤ lam) : (d : ℝ) + (s : ℝ) * (lam - 1) ≠ 0 := by
  rw [show (d : ℝ) + (s : ℝ) * (lam - 1) = lam * (s : ℝ) + (d : ℝ) - (s : ℝ) by ring]
  exact (ssDenom_pos hs hsd hlam).ne'

/-- Nonzeroness of $p_s - r_s$ for $1 \le s \le d - 1$, $\lambda \ge 0$, and $\lambda \ne 1$. -/
lemma ssHitProb_sub_ssMissProb_ne_zero {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1) :
    ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam ≠ 0 := by
  have hd : 2 ≤ d := by omega
  have hden' := ssDenom_add_ne_zero hs hsd hlam0
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hds_pos := ssSub_pos hs hsd
  have hd1_pos := ssDim_sub_one_pos hd
  rw [ssHitProb_sub_ssMissProb hd _ _ hden']
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs_pos.ne' hds_pos.ne') (sub_ne_zero.mpr hlam1))
    (mul_ne_zero hd1_pos.ne' hden')

/-- Target inclusion probability under `subsetSelChannel d s lam`. -/
lemma sum_subsetSelChannel_mem_self {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin d) :
    (∑ S : SubsetAlphabet d s, if x ∈ S.1 then subsetSelChannel d s lam x S else 0) =
      ssHitProb d (s : ℝ) lam := by
  have hden := ssDenom_pos hs hsd hlam
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ ↦
      ((d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))) * lam)
      fun S hS ↦ by simp [subsetSelChannel_apply, (Finset.mem_filter.mp hS).2],
    Finset.sum_const, card_subsetAlphabet_mem d s hs x, nsmul_eq_mul, ssHitProb_def]
  have hnat : (d : ℝ) * ((d - 1).choose (s - 1) : ℝ) = (s : ℝ) * (d.choose s : ℝ) := by
    exact_mod_cast choose_one_sub_nat (by omega) hs
  rw [show (d : ℝ) + (s : ℝ) * (lam - 1) = lam * (s : ℝ) + (d : ℝ) - (s : ℝ) by ring]
  field_simp [hd_pos.ne', hch.ne', hden.ne']
  rw [show ((d - 1).choose (s - 1) : ℝ) * (d : ℝ) * lam =
    lam * ((d : ℝ) * ((d - 1).choose (s - 1) : ℝ)) by ring, hnat]; ring

/-- Non-target inclusion probability under `subsetSelChannel d s lam`. -/
lemma sum_subsetSelChannel_mem_ne {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 ≤ lam) {x j : Fin d} (hxj : j ≠ x) :
    (∑ S : SubsetAlphabet d s, if j ∈ S.1 then subsetSelChannel d s lam x S else 0) =
      ssMissProb d (s : ℝ) lam := by
  have hd : 2 ≤ d := by omega
  have hden := ssDenom_pos hs hsd hlam
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos := ssDim_sub_one_pos hd
  rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun S : SubsetAlphabet d s ↦ j ∈ S.1)) (fun S ↦ x ∈ S.1),
    Finset.filter_filter, Finset.filter_filter]
  let c : ℝ := (d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))
  have hin : ∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ j ∈ S.1 ∧ x ∈ S.1),
      subsetSelChannel d s lam x S =
      ((Finset.univ.filter (fun S : SubsetAlphabet d s ↦ j ∈ S.1 ∧ x ∈ S.1)).card : ℝ) *
        (c * lam) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c * lam) fun S hS ↦ by
        simp [subsetSelChannel_apply, (Finset.mem_filter.mp hS).2.2, c],
      Finset.sum_const, nsmul_eq_mul]
  have hout : ∑ S ∈ Finset.univ.filter (fun S : SubsetAlphabet d s ↦ j ∈ S.1 ∧ x ∉ S.1),
      subsetSelChannel d s lam x S = ((d - 2).choose (s - 1) : ℝ) * c := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ c) fun S hS ↦ by
        simp [subsetSelChannel_apply, (Finset.mem_filter.mp hS).2.2, c],
      Finset.sum_const, card_subsetAlphabet_mem_notMem d s hs hxj, nsmul_eq_mul]
  rw [hin, hout, ssMissProb_def]
  have h1 := card_mem_mem_real hs hsd hxj
  have h2 := choose_two_sub_one_real hs hsd
  rw [show (d : ℝ) + (s : ℝ) * (lam - 1) = lam * (s : ℝ) + (d : ℝ) - (s : ℝ) by ring]
  dsimp [c]; field_simp [hd_pos.ne', hd1_pos.ne', hch.ne', hden.ne']
  rw [show (d : ℝ) *
        (((Finset.univ.filter (fun S : SubsetAlphabet d s ↦ j ∈ S.1 ∧ x ∈ S.1)).card : ℝ) *
          lam + ((d - 2).choose (s - 1) : ℝ)) * ((d : ℝ) - 1) =
      lam * ((d : ℝ) * ((d : ℝ) - 1) *
        ((Finset.univ.filter (fun S : SubsetAlphabet d s ↦ j ∈ S.1 ∧ x ∈ S.1)).card : ℝ)) +
      ((d : ℝ) * ((d : ℝ) - 1) * ((d - 2).choose (s - 1) : ℝ)) by ring, h1, h2]; ring

/-- Coordinate-inclusion inverse estimator
$\widehat{\theta}_j(N) := \frac{C_j(N)/n - r_s}{p_s - r_s}$. -/
noncomputable def subsetSelEstimator (d s : ℕ) (lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := SubsetAlphabet d s) n) (j : Fin d) : ℝ :=
  ((ssInclusionCount d s N j : ℝ) / (n : ℝ) - ssMissProb d (s : ℝ) lam) /
    (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)

/-- Unapplied unfolding formula for `subsetSelEstimator`. -/
lemma subsetSelEstimator_def (d s : ℕ) (lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := SubsetAlphabet d s) n) :
    subsetSelEstimator d s lam N = fun j ↦
      ((ssInclusionCount d s N j : ℝ) / (n : ℝ) - ssMissProb d (s : ℝ) lam) /
        (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam) := by rfl

/-- Pointwise evaluation of `subsetSelEstimator`. -/
@[simp, grind =]
lemma subsetSelEstimator_apply (d s : ℕ) (lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := SubsetAlphabet d s) n) (j : Fin d) :
    subsetSelEstimator d s lam N j =
      ((ssInclusionCount d s N j : ℝ) / (n : ℝ) - ssMissProb d (s : ℝ) lam) /
        (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam) := by rfl

/-- Exact projected fixed-composition risk $R^{\mathrm{fc}}_{d,s}(\lambda)$. -/
noncomputable def ssRisk (d n : ℕ) (s lam : ℝ) : ℝ :=
  (((d : ℝ) - 1) / (n : ℝ)) *
    ((lam ^ 2 * s * (s - 1) + 2 * lam * s * ((d : ℝ) - s) +
      ((d : ℝ) - s) * ((d : ℝ) - s - 1)) /
      (s * ((d : ℝ) - s) * (lam - 1) ^ 2))

/-- Unfolding formula for `ssRisk`. -/
lemma ssRisk_def (d n : ℕ) (s lam : ℝ) :
    ssRisk d n s lam = (((d : ℝ) - 1) / (n : ℝ)) *
      ((lam ^ 2 * s * (s - 1) + 2 * lam * s * ((d : ℝ) - s) +
        ((d : ℝ) - s) * ((d : ℝ) - s - 1)) /
        (s * ((d : ℝ) - s) * (lam - 1) ^ 2)) := by rfl

private noncomputable def ssUserScore (d s : ℕ) (lam : ℝ) (S : SubsetAlphabet d s)
    (j : Fin d) : ℝ :=
  ((if j ∈ S.1 then (1 : ℝ) else 0) - ssMissProb d (s : ℝ) lam) /
    (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)

private lemma ssInclusionCount_tupleToHist (d s : ℕ) {n : ℕ}
    (y : Fin n → SubsetAlphabet d s) (j : Fin d) :
    (ssInclusionCount d s (tupleToHist y) j : ℝ) =
      ∑ i : Fin n, if j ∈ (y i).1 then (1 : ℝ) else 0 := by
  have h := sum_tuple_eq_sum_tupleToHist y (fun S : SubsetAlphabet d s ↦
    if j ∈ S.1 then (1 : ℝ) else 0)
  rw [h, ssInclusionCount_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp

private lemma subsetSelEstimator_tupleToHist (d s : ℕ) (lam : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (y : Fin n → SubsetAlphabet d s) (j : Fin d) :
    subsetSelEstimator d s lam (tupleToHist y) j =
      (1 / (n : ℝ)) * ∑ i : Fin n, ssUserScore d s lam (y i) j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [subsetSelEstimator_apply, ssUserScore, ssInclusionCount_tupleToHist,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

private lemma ssUserScore_unbiased {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1) (u j : Fin d) :
    ∑ S : SubsetAlphabet d s,
      subsetSelChannel d s lam u S * ssUserScore d s lam S j = if u = j then 1 else 0 := by
  have hgap_ne := ssHitProb_sub_ssMissProb_ne_zero hs hsd hlam0 hlam1
  have hK := isDiscreteMarkovKernel_subsetSelChannel hs hsd hlam0
  simp_rw [ssUserScore, mul_div_assoc']; rw [← Finset.sum_div]
  have hmul : ∑ S : SubsetAlphabet d s,
      subsetSelChannel d s lam u S * ((if j ∈ S.1 then (1 : ℝ) else 0) - ssMissProb d (s : ℝ) lam) =
      (∑ S : SubsetAlphabet d s, if j ∈ S.1 then subsetSelChannel d s lam u S else 0) -
        ssMissProb d (s : ℝ) lam := by
    have hterm : ∀ S : SubsetAlphabet d s,
        subsetSelChannel d s lam u S *
            ((if j ∈ S.1 then (1 : ℝ) else 0) - ssMissProb d (s : ℝ) lam) =
          (if j ∈ S.1 then subsetSelChannel d s lam u S else 0) -
            subsetSelChannel d s lam u S * ssMissProb d (s : ℝ) lam := fun S ↦ by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hK.sum_eq_one u, one_mul]
  rw [hmul]; split_ifs with h
  · subst h; rw [sum_subsetSelChannel_mem_self hs hsd hlam0 u, div_self hgap_ne]
  · rw [sum_subsetSelChannel_mem_ne hs hsd hlam0 (Ne.symm h), sub_self, zero_div]

private lemma ssUserScore_sq_sum {d s n : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1) (hn : 1 ≤ n)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1) (S : SubsetAlphabet d s) :
    (∑ j : Fin d, ssUserScore d s lam S j ^ 2) - 1 = (n : ℝ) * ssRisk d n (s : ℝ) lam := by
  have hd : 2 ≤ d := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' := ssDenom_add_ne_zero hs hsd hlam0
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hds_pos := ssSub_pos hs hsd
  have hd1_pos := ssDim_sub_one_pos hd
  have hl1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j ∈ S.1)]
  have hflt : Finset.univ.filter (fun j : Fin d ↦ j ∈ S.1) = S.1 := by ext; simp
  have hin : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ∈ S.1), ssUserScore d s lam S j ^ 2 =
      (s : ℝ) * ((1 - ssMissProb d (s : ℝ) lam) /
        (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)) ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ((1 - ssMissProb d (s : ℝ) lam) /
          (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)) ^ 2)
        fun j hj ↦ by simp [ssUserScore, (Finset.mem_filter.mp hj).2],
      Finset.sum_const, hflt, S.2, nsmul_eq_mul]
  have hout : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ∉ S.1),
      ssUserScore d s lam S j ^ 2 = ((d : ℝ) - (s : ℝ)) * ((-ssMissProb d (s : ℝ) lam) /
        (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)) ^ 2 := by
    have hcard : (Finset.univ.filter (fun j : Fin d ↦ j ∉ S.1)).card = d - s := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun j : Fin d ↦ j ∈ S.1)
      rw [hflt, S.2, Finset.card_univ, Fintype.card_fin] at h; omega
    rw [Finset.sum_congr rfl (g := fun _ ↦ ((-ssMissProb d (s : ℝ) lam) /
          (ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam)) ^ 2)
        fun j hj ↦ by simp [ssUserScore, (Finset.mem_filter.mp hj).2],
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : s ≤ d)]
  rw [hin, hout, ssHitProb_sub_ssMissProb hd _ _ hden', ssMissProb_def, ssRisk_def]
  field_simp [hn0, hs_pos.ne', hds_pos.ne', hd1_pos.ne', hden', hl1]; ring

/-- **Subset-selection inverse estimator properties**: sums to $1$, is unbiased for
`empiricalComp x`, and attains exact risk
`ssRisk d n s lam`. -/
theorem subsetSelEstimator_properties {d s n : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1) (hn : 1 ≤ n)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≠ 1) (x : Fin n → Fin d) :
    (∀ N : ValidHist (Y := SubsetAlphabet d s) n,
      (∑ j : Fin d, subsetSelEstimator d s lam N j = 1) ∧
        (subsetSelEstimator d s lam N - empiricalComp x ∈ SimplexTangent d)) ∧
    (∀ j : Fin d,
      fixedCompMean (subsetSelChannel d s lam) x (subsetSelEstimator d s lam) j =
        empiricalComp x j) ∧
    fixedCompSqRisk (subsetSelChannel d s lam) x (subsetSelEstimator d s lam) =
      ssRisk d n (s : ℝ) lam := by
  have hd : 2 ≤ d := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' := ssDenom_add_ne_zero hs hsd hlam0
  have hgap_ne := ssHitProb_sub_ssMissProb_ne_zero hs hsd hlam0 hlam1
  have hsum_one : ∀ N : ValidHist (Y := SubsetAlphabet d s) n,
      ∑ j : Fin d, subsetSelEstimator d s lam N j = 1 := fun N ↦ by
    simp_rw [subsetSelEstimator_apply, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcnt : ∑ j : Fin d, (ssInclusionCount d s N j : ℝ) = (n : ℝ) * (s : ℝ) := by
      exact_mod_cast sum_ssInclusionCount d s N
    have hid := ssHitProb_add_mul_ssMissProb hd (s : ℝ) lam hden'
    rw [hcnt, mul_div_cancel_left₀ _ hn0,
      show (s : ℝ) - (d : ℝ) * ssMissProb d (s : ℝ) lam =
        ssHitProb d (s : ℝ) lam - ssMissProb d (s : ℝ) lam by linarith, div_self hgap_ne]
  have hK := isDiscreteMarkovKernel_subsetSelChannel hs hsd hlam0
  refine ⟨fun N ↦ ⟨hsum_one N, ?_⟩, fun j ↦ ?_, ?_⟩
  · rw [mem_simplexTangent_iff]; simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_one N,
      (empiricalComp_mem_simplexSet hn x).2, sub_self]
  · exact fixedCompMean_additive hK x (subsetSelEstimator d s lam) (ssUserScore d s lam)
      (fun y b ↦ subsetSelEstimator_tupleToHist d s lam hn y b)
      (fun u b ↦ ssUserScore_unbiased hs hsd hlam0 hlam1 u b) j
  · rw [fixedCompSqRisk_additive hK x (subsetSelEstimator d s lam) (ssUserScore d s lam)
        (fun y b ↦ subsetSelEstimator_tupleToHist d s lam hn y b)
        (fun u b ↦ ssUserScore_unbiased hs hsd hlam0 hlam1 u b)]
    have hterm : ∀ i : Fin n,
        (∑ S : SubsetAlphabet d s,
          subsetSelChannel d s lam (x i) S * ∑ j : Fin d, ssUserScore d s lam S j ^ 2) - 1 =
          (n : ℝ) * ssRisk d n (s : ℝ) lam := fun i ↦ by
      have hS : ∀ S : SubsetAlphabet d s,
          ∑ j : Fin d, ssUserScore d s lam S j ^ 2 = (n : ℝ) * ssRisk d n (s : ℝ) lam + 1 :=
        fun S ↦ by linarith [ssUserScore_sq_sum (n := n) hs hsd hn hlam0 hlam1 S]
      simp_rw [hS, ← Finset.sum_mul, hK.sum_eq_one (x i), one_mul]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]

end SubsetEstimator

end Papers.arxiv_2603_18080
