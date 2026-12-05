module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02229.Addition
public import Papers.arxiv_2601_02229.Cuts
public import Papers.arxiv_2601_02229.InteriorOperators
public import Papers.arxiv_2601_02229.Order
public import Papers.arxiv_2601_02229.Residuation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes Counterexamples and Sharp Repairs

This module formalizes compiling Lean 4 counterexamples and sharp repairs for the four
compiled-source mathematical discrepancies in Andreas H. Hamel, *Extended real number arithmetics
via Dedekind cuts* (`arXiv:2601.02229`, `ExtendedDedekind01-26.tex`):

1. **Supremum and infimum formulas on $(\mathcal{U}, \supseteq)$ (Remark 4.3, Eq.
`\eqref{EqExtendedUp}`, lines 327–331)**: the raw intersection
   of upper cuts can acquire a least element (violating (B3)), so the Kuratowski interior operator
   $J$ applies to the intersection (supremum in $(\mathcal{U}, \supseteq)$) rather than to the
   union (infimum in $(\mathcal{U}, \supseteq)$).
2. **Counterexample to inf-additivity of $(\mathcal{L}, +, \subseteq)$ (Section 5, lines 401–402)**:
   the family $A_n = \{q \in \mathbb{Q} \mid q < -1/(n+1)\}$ is increasing, so
   $\inf \mathcal{A} = \{q \in \mathbb{Q} \mid q < -1\} \ne \emptyset$ and inf-additivity holds
   on $(\mathcal{A}, \{\mathbb{Q}\})$, whereas $A_n = \{q \in \mathbb{Q} \mid q < -(n+1)\}$ gives
   $\inf \mathcal{A} = \emptyset$ and the desired failure (`lowerCut_not_sInf_additive`).
3. **Extended-real infinity pseudodifference table (Section 5, lines 521–530)**: the displayed
   table swaps $\idif$ and $\sdif$ between the $\mathcal{L}$-case and $\mathcal{U}$-case columns
   and inverts the signs of $(+\infty) \idif (+\infty)$ and $(-\infty) \idif (-\infty)$ relative to
   `\eqref{EqInfinityDiffL}` and `\eqref{EqInfinityDiffU}` (`ereal_infinity_diff_table`).
4. **Lower positive multiplication formula at $S = A = N_L$ (Section 7, lines 590–598)**: the
   set-builder formula $\{sa \mid s \in S,\ a \in A \text{ and } (s \ge 0, a \ge 0 \text{ or }
   sa < 0)\}$ evaluates to $\emptyset$ rather than $N_L$ when $S = A = N_L$; taking the union
   with $N_L = \{q \in \mathbb{Q} \mid q < 0\}$ repairs $N_L \cdot N_L = N_L$ while agreeing with
   the source formula whenever $S \ne N_L$ or $A \ne N_L$.

## Main declarations

- `Papers.arxiv_2601_02229.erratum_upperCut_sSup_no_least_counterexample`
- `Papers.arxiv_2601_02229.erratum_lowerCut_inf_one_div_n_counterexample`
- `Papers.arxiv_2601_02229.erratum_ereal_infinity_table_counterexample`
- `Papers.arxiv_2601_02229.rawSourceLowerPosMul`,
  `Papers.arxiv_2601_02229.repairedLowerPosMulSet`,
  `Papers.arxiv_2601_02229.erratum_lower_posMul_zero_self_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

noncomputable section

/-! ### Erratum 1: Supremum and infimum formulas on $(\mathcal{U}, \supseteq)$ -/

section Erratum1

/-- Counterexample and repair for Remark `\label{RemUpperSetsOrder}`, Eq. `\eqref{EqExtendedUp}`
(lines 327–331): for $\mathcal{X} = \{B_n \mid n \in \mathbb{N}\}$ with
$B_n = \{q \in \mathbb{Q} \mid -1/(n+1) < q\} \in \mathcal{U}$, the raw intersection
$\bigcap_{B \in \mathcal{X}} B$ equals $\{q \in \mathbb{Q} \mid 0 \le q\}$, which has $0$ as a
least element (violating (B3), so it does not belong to $\mathcal{U}$), whereas applying $J$
(`upperInterior`) yields $\sup \mathcal{X} = N_U = \{q \in \mathbb{Q} \mid 0 < q\} \in \mathcal{U}$
(`UpperCut.sSup_eq`). -/
theorem erratum_upperCut_sSup_no_least_counterexample :
    let 𝒳 : Set UpperCut := {B | ∃ n : ℕ, B = UpperCut.ofRat (-1 / ((n : ℚ) + 1))}
    let rawInter : Set ℚ := ⋂ B ∈ 𝒳, (B : Set ℚ)
    rawInter = {q : ℚ | 0 ≤ q} ∧
      (0 ∈ rawInter ∧ ∀ q ∈ rawInter, (0 : ℚ) ≤ q) ∧
      (¬∃ C : UpperCut, (C : Set ℚ) = rawInter) ∧
      sSup 𝒳 = UpperCut.zero ∧
      ((sSup 𝒳 : UpperCut) : Set ℚ) = {q : ℚ | 0 < q} := by
  intro 𝒳 rawInter
  have hraw : rawInter = {q : ℚ | 0 ≤ q} := by
    ext q
    simp only [rawInter, 𝒳, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hq ↦ ?_, fun hq B ⟨n, hB⟩ ↦ ?_⟩
    · by_contra! hq_neg
      have hr_pos : 0 < -q := neg_pos.2 hq_neg
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-q))
      have h1 : 1 < (n : ℚ) * (-q) := (div_lt_iff₀ hr_pos).1 hn
      have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      have h2 : 1 < ((n : ℚ) + 1) * (-q) := by nlinarith
      have hmem := hq (UpperCut.ofRat (-1 / ((n : ℚ) + 1))) ⟨n, rfl⟩
      change -1 / ((n : ℚ) + 1) < q at hmem
      have h3 : -1 < ((n : ℚ) + 1) * q := by
        have := mul_lt_mul_of_pos_left hmem hn1_pos
        rwa [mul_div_cancel₀ (-1 : ℚ) hn1_pos.ne'] at this
      linarith
    · subst hB
      change -1 / ((n : ℚ) + 1) < q
      have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      have hneg : -1 / ((n : ℚ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hn1_pos
      exact lt_of_lt_of_le hneg hq
  have hleast : 0 ∈ rawInter ∧ ∀ q ∈ rawInter, (0 : ℚ) ≤ q := by
    rw [hraw]
    exact ⟨(le_rfl : (0 : ℚ) ≤ 0), fun _ hq ↦ hq⟩
  have hnotU : ¬∃ C : UpperCut, (C : Set ℚ) = rawInter := by
    rintro ⟨C, hC⟩
    have h0C : (0 : ℚ) ∈ C := by
      change (0 : ℚ) ∈ (C : Set ℚ)
      rw [hC]
      exact hleast.1
    obtain ⟨b', hb'C, hb'0⟩ := C.no_least 0 h0C
    have hb'_raw : b' ∈ rawInter := hC ▸ hb'C
    exact not_lt_of_ge (hleast.2 b' hb'_raw) hb'0
  have hsup : sSup 𝒳 = UpperCut.zero := by
    rw [UpperCut.sSup_eq]
    refine SetLike.ext fun q ↦ ?_
    change q ∈ upperInterior _ ↔ 0 < q
    rw [mem_upperInterior]
    change (∃ b ∈ rawInter, b < q) ↔ 0 < q
    rw [hraw]
    refine ⟨?_, fun hq ↦ ⟨0, (le_rfl : (0 : ℚ) ≤ 0), hq⟩⟩
    rintro ⟨b, hb0, hbq⟩
    exact lt_of_le_of_lt hb0 hbq
  have hsup_coe : ((sSup 𝒳 : UpperCut) : Set ℚ) = {q : ℚ | 0 < q} := by
    rw [hsup]
    rfl
  exact ⟨hraw, hleast, hnotU, hsup, hsup_coe⟩

end Erratum1

/-! ### Erratum 2: Section 5 counterexample to inf-additivity of $(\mathcal{L}, +, \subseteq)$ -/

section Erratum2

/-- Counterexample and repair for the Section 5 inf-additivity example (lines 401–402):
taking $\mathcal{A} = \{A_n \mid n \in \mathbb{N}\}$ with
$A_n = \{q \in \mathbb{Q} \mid q < -1/(n+1)\}$ and $\mathcal{A}' = \{\mathbb{Q}\}$, the chain
$A_0 \subset A_1 \subset \cdots$ increases to $\sup \mathcal{A} = N_L$, so
$\inf \mathcal{A} = \{q \in \mathbb{Q} \mid q < -1\} \ne \emptyset$ and
$\inf \mathcal{A} + \inf \mathcal{A}' = \mathbb{Q} = \inf(\mathcal{A} + \mathcal{A}')$ (equality
holds rather than failing). Replacing $-1/(n+1)$ by $-(n+1)$ yields
`lowerCut_not_sInf_additive`. -/
theorem erratum_lowerCut_inf_one_div_n_counterexample :
    let 𝒜 : Set LowerCut := {A | ∃ n : ℕ, A = LowerCut.ofRat (-1 / ((n : ℚ) + 1))}
    let 𝒜' : Set LowerCut := {⊤}
    sInf 𝒜 = LowerCut.ofRat (-1) ∧
      sInf 𝒜 ≠ ⊥ ∧
      sSup 𝒜 = LowerCut.zero ∧
      sInf 𝒜 + sInf 𝒜' = ⊤ ∧
      sInf (𝒜 + 𝒜') = ⊤ ∧
      sInf 𝒜 + sInf 𝒜' = sInf (𝒜 + 𝒜') := by
  intro 𝒜 𝒜'
  have hmem0 : LowerCut.ofRat (-1) ∈ 𝒜 := ⟨0, by norm_num⟩
  have hle_all : ∀ A ∈ 𝒜, LowerCut.ofRat (-1) ≤ A := by
    rintro A ⟨n, rfl⟩ q hq
    change q < -1 at hq
    change q < -1 / ((n : ℚ) + 1)
    have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have h1 : -1 ≤ -1 / ((n : ℚ) + 1) := by
      rw [le_div_iff₀ hn1_pos]
      linarith
    exact lt_of_lt_of_le hq h1
  have hinf𝒜 : sInf 𝒜 = LowerCut.ofRat (-1) :=
    le_antisymm (sInf_le hmem0) (le_sInf hle_all)
  have hne_bot : sInf 𝒜 ≠ ⊥ := by
    intro hbot
    have hm2 : (-2 : ℚ) ∈ sInf 𝒜 := by
      rw [hinf𝒜]
      change (-2 : ℚ) < -1
      norm_num
    rw [hbot] at hm2
    exact hm2.elim
  have hsup𝒜 : sSup 𝒜 = LowerCut.zero := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro A ⟨n, rfl⟩ q hq
      change q < -1 / ((n : ℚ) + 1) at hq
      change q < 0
      have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      have hneg : -1 / ((n : ℚ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hn1_pos
      exact lt_trans hq hneg
    · intro q hq
      change q < 0 at hq
      have hr_pos : 0 < -q := neg_pos.2 hq
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-q))
      have h1 : 1 < (n : ℚ) * (-q) := (div_lt_iff₀ hr_pos).1 hn
      have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      have h2 : 1 < ((n : ℚ) + 1) * (-q) := by nlinarith
      have hq_mem : q ∈ LowerCut.ofRat (-1 / ((n : ℚ) + 1)) := by
        change q < -1 / ((n : ℚ) + 1)
        rw [lt_div_iff₀ hn1_pos]
        linarith
      exact le_sSup (show LowerCut.ofRat (-1 / ((n : ℚ) + 1)) ∈ 𝒜 from ⟨n, rfl⟩) hq_mem
  have hsum_set : 𝒜 + 𝒜' = {⊤} := by
    ext S
    simp only [𝒜, 𝒜', Set.mem_add, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, ⟨n, rfl⟩, B, rfl, rfl⟩
      apply lowerCut_add_top_of_ne_bot
      intro hbot
      have hmem : -1 / ((n : ℚ) + 1) - 1 ∈ LowerCut.ofRat (-1 / ((n : ℚ) + 1)) := by
        change -1 / ((n : ℚ) + 1) - 1 < -1 / ((n : ℚ) + 1)
        linarith
      rw [hbot] at hmem
      exact hmem.elim
    · rintro rfl
      refine ⟨LowerCut.ofRat (-1), ⟨0, by norm_num⟩, ⊤, rfl, ?_⟩
      apply lowerCut_add_top_of_ne_bot
      rw [← hinf𝒜]
      exact hne_bot
  have hleft : sInf 𝒜 + sInf 𝒜' = ⊤ := by
    rw [sInf_singleton]
    exact lowerCut_add_top_of_ne_bot hne_bot
  have hright : sInf (𝒜 + 𝒜') = ⊤ := by
    rw [hsum_set, sInf_singleton]
  exact ⟨hinf𝒜, hne_bot, hsup𝒜, hleft, hright, hleft.trans hright.symm⟩

end Erratum2

/-! ### Erratum 3: Extended-real infinity pseudodifference table -/

section Erratum3

/-- Witness for the Section 5 extended-real infinity pseudodifference table discrepancy
(lines 521–530): under the identifications $\emptyset \leftrightarrow -\infty, \mathbb{Q}
\leftrightarrow +\infty$ in $\mathcal{L}$ and $\mathbb{Q} \leftrightarrow -\infty, \emptyset
\leftrightarrow +\infty$ in $\mathcal{U}$ together with `\eqref{EqInfinityDiffL}` and
`\eqref{EqInfinityDiffU}`, one has $(+\infty) \idif (+\infty) = -\infty \ne +\infty$,
$(-\infty) \idif (-\infty) = -\infty \ne +\infty$,
$(+\infty) \sdif (+\infty) = +\infty \ne -\infty$, and
$(-\infty) \sdif (-\infty) = +\infty \ne -\infty$ (see `ereal_infinity_diff_table` for the
complete corrected 8-entry table). -/
theorem erratum_ereal_infinity_table_counterexample :
    (erealInfDiff ⊤ ⊤ = ⊥ ∧ erealInfDiff ⊤ ⊤ ≠ ⊤) ∧
      (erealInfDiff ⊥ ⊥ = ⊥ ∧ erealInfDiff ⊥ ⊥ ≠ ⊤) ∧
      (erealSupDiff ⊤ ⊤ = ⊤ ∧ erealSupDiff ⊤ ⊤ ≠ ⊥) ∧
      (erealSupDiff ⊥ ⊥ = ⊤ ∧ erealSupDiff ⊥ ⊥ ≠ ⊥) ∧
      (erealInfDiff ⊤ ⊤ ≠ erealSupDiff ⊤ ⊤) ∧
      (erealInfDiff ⊥ ⊥ ≠ erealSupDiff ⊥ ⊥) := by
  have htbl := ereal_infinity_diff_table
  obtain ⟨_, _, hss_tt, _, _, hss_bb, hii_tt, _, _, hii_bb⟩ := htbl
  refine ⟨⟨hii_tt, ?_⟩, ⟨hii_bb, ?_⟩, ⟨hss_tt, ?_⟩, ⟨hss_bb, ?_⟩, ?_, ?_⟩
  · rw [hii_tt]
    exact bot_ne_top
  · rw [hii_bb]
    exact bot_ne_top
  · rw [hss_tt]
    exact top_ne_bot
  · rw [hss_bb]
    exact top_ne_bot
  · rw [hii_tt, hss_tt]
    exact bot_ne_top
  · rw [hii_bb, hss_bb]
    exact bot_ne_top

end Erratum3

/-! ### Erratum 4: Section 7 lower positive multiplication formula at $S = A = N_L$ -/

section Erratum4

/-- Raw set-builder expression for lower positive multiplication from Section 7 (lines 590–593):
$\{sa \mid s \in S,\ a \in A \text{ and } (s \ge 0, a \ge 0 \text{ or } sa < 0)\}$. -/
def rawSourceLowerPosMul (S A : LowerCut) : Set ℚ :=
  {q : ℚ | ∃ s ∈ S, ∃ a ∈ A, s * a = q ∧ ((0 ≤ s ∧ 0 ≤ a) ∨ s * a < 0)}

/-- Definitional unfolding of `rawSourceLowerPosMul`. -/
theorem rawSourceLowerPosMul_def (S A : LowerCut) :
    rawSourceLowerPosMul S A =
      {q : ℚ | ∃ s ∈ S, ∃ a ∈ A, s * a = q ∧ ((0 ≤ s ∧ 0 ≤ a) ∨ s * a < 0)} :=
  rfl

/-- Membership characterization for `rawSourceLowerPosMul`. -/
@[simp, grind =]
theorem mem_rawSourceLowerPosMul (S A : LowerCut) (q : ℚ) :
    q ∈ rawSourceLowerPosMul S A ↔
      ∃ s ∈ S, ∃ a ∈ A, s * a = q ∧ ((0 ≤ s ∧ 0 ≤ a) ∨ s * a < 0) :=
  Iff.rfl

/-- Repaired lower positive multiplication carrier on $\mathcal{L}_+' \times \mathcal{L}_+$:
$N_L \cup \{sa \mid s \in S,\ a \in A,\ 0 \le s,\ 0 \le a\}$. -/
def repairedLowerPosMulSet (S A : LowerCut) : Set ℚ :=
  {q : ℚ | q < 0} ∪ {q : ℚ | ∃ s ∈ S, ∃ a ∈ A, 0 ≤ s ∧ 0 ≤ a ∧ s * a = q}

/-- Definitional unfolding of `repairedLowerPosMulSet`. -/
theorem repairedLowerPosMulSet_def (S A : LowerCut) :
    repairedLowerPosMulSet S A =
      {q : ℚ | q < 0} ∪ {q : ℚ | ∃ s ∈ S, ∃ a ∈ A, 0 ≤ s ∧ 0 ≤ a ∧ s * a = q} :=
  rfl

/-- Membership characterization for `repairedLowerPosMulSet`. -/
@[simp, grind =]
theorem mem_repairedLowerPosMulSet (S A : LowerCut) (q : ℚ) :
    q ∈ repairedLowerPosMulSet S A ↔
      q < 0 ∨ ∃ s ∈ S, ∃ a ∈ A, 0 ≤ s ∧ 0 ≤ a ∧ s * a = q :=
  Iff.rfl

/-- Counterexample and repair for the Section 7 lower positive multiplication formula
(lines 590–598): at $S = N_L$ and $A = N_L$, `rawSourceLowerPosMul LowerCut.zero LowerCut.zero`
evaluates to $\emptyset \ne N_L$, contradicting the claim $N_L \cdot A = N_L$ for all
$A \in \mathcal{L}_+$. By contrast, `repairedLowerPosMulSet S A` equals $N_L$ when
$S = A = N_L$ and coincides with `rawSourceLowerPosMul S A` for every $(S, A) \in \mathcal{L}_+'
\times \mathcal{L}_+$ with $S \ne N_L$ or $A \ne N_L$. -/
theorem erratum_lower_posMul_zero_self_counterexample :
    rawSourceLowerPosMul LowerCut.zero LowerCut.zero = ∅ ∧
      rawSourceLowerPosMul LowerCut.zero LowerCut.zero ≠ (LowerCut.zero : Set ℚ) ∧
      repairedLowerPosMulSet LowerCut.zero LowerCut.zero = (LowerCut.zero : Set ℚ) ∧
      ∀ S A : LowerCut,
        LowerCut.zero ≤ S → S ≠ ⊤ → LowerCut.zero ≤ A →
        (S ≠ LowerCut.zero ∨ A ≠ LowerCut.zero) →
        repairedLowerPosMulSet S A = rawSourceLowerPosMul S A := by
  have hraw_empty : rawSourceLowerPosMul LowerCut.zero LowerCut.zero = ∅ := by
    ext q
    simp only [mem_rawSourceLowerPosMul, LowerCut.mem_zero, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, a, ha, _, ⟨hs0, _⟩ | hsa_neg⟩
    · exact not_lt_of_ge hs0 hs
    · exact not_lt_of_gt (mul_pos_of_neg_of_neg hs ha) hsa_neg
  have hraw_ne : rawSourceLowerPosMul LowerCut.zero LowerCut.zero ≠ (LowerCut.zero : Set ℚ) := by
    rw [hraw_empty]
    intro heq
    have hm1 : (-1 : ℚ) ∈ (LowerCut.zero : Set ℚ) := by
      change (-1 : ℚ) < 0
      norm_num
    rw [← heq] at hm1
    exact hm1.elim
  have hrep_zero :
      repairedLowerPosMulSet LowerCut.zero LowerCut.zero = (LowerCut.zero : Set ℚ) := by
    ext q
    simp only [mem_repairedLowerPosMulSet, LowerCut.mem_zero]
    refine ⟨?_, fun hq ↦ Or.inl hq⟩
    rintro (hq | ⟨s, hs, _, _, hs0, _, _⟩)
    · exact hq
    · exact (not_lt_of_ge hs0 hs).elim
  refine ⟨hraw_empty, hraw_ne, hrep_zero, fun S A hS0 _ hA0 hne ↦ ?_⟩
  ext q
  simp only [mem_repairedLowerPosMulSet, mem_rawSourceLowerPosMul]
  refine ⟨?_, ?_⟩
  · rintro (hq | ⟨s, hs, a, ha, hs0, ha0, rfl⟩)
    · rcases hne with hSne | hAne
      · obtain ⟨s₀, hs₀S, hs₀_not⟩ : ∃ s₀ ∈ S, s₀ ∉ LowerCut.zero := by
          by_contra! hall
          exact hSne (le_antisymm (fun x hx ↦ hall x hx) hS0)
        have hs₀_nonneg : 0 ≤ s₀ := not_lt.1 hs₀_not
        obtain ⟨s, hsS, hs₀s⟩ := S.no_greatest s₀ hs₀S
        have hs_pos : 0 < s := lt_of_le_of_lt hs₀_nonneg hs₀s
        have ha_neg : q / s < 0 := div_neg_of_neg_of_pos hq hs_pos
        have haA : q / s ∈ A := hA0 ha_neg
        have hsa : s * (q / s) = q := mul_div_cancel₀ q hs_pos.ne'
        exact ⟨s, hsS, q / s, haA, hsa, Or.inr (hsa.symm ▸ hq)⟩
      · obtain ⟨a₀, ha₀A, ha₀_not⟩ : ∃ a₀ ∈ A, a₀ ∉ LowerCut.zero := by
          by_contra! hall
          exact hAne (le_antisymm (fun x hx ↦ hall x hx) hA0)
        have ha₀_nonneg : 0 ≤ a₀ := not_lt.1 ha₀_not
        obtain ⟨a, haA, ha₀a⟩ := A.no_greatest a₀ ha₀A
        have ha_pos : 0 < a := lt_of_le_of_lt ha₀_nonneg ha₀a
        have hs_neg : q / a < 0 := div_neg_of_neg_of_pos hq ha_pos
        have hsS : q / a ∈ S := hS0 hs_neg
        have hsa : (q / a) * a = q := div_mul_cancel₀ q ha_pos.ne'
        exact ⟨q / a, hsS, a, haA, hsa, Or.inr (hsa.symm ▸ hq)⟩
    · exact ⟨s, hs, a, ha, rfl, Or.inl ⟨hs0, ha0⟩⟩
  · rintro ⟨s, hs, a, ha, rfl, ⟨hs0, ha0⟩ | hsa_neg⟩
    · exact Or.inr ⟨s, hs, a, ha, hs0, ha0, rfl⟩
    · exact Or.inl hsa_neg

end Erratum4

end

end Papers.arxiv_2601_02229
