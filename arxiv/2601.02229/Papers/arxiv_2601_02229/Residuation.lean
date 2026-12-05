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

public import PaperLib.Data.EReal.Residuation
public import Papers.arxiv_2601_02229.Addition
public import Papers.arxiv_2601_02229.Cuts
public import Papers.arxiv_2601_02229.InteriorOperators
public import Papers.arxiv_2601_02229.Order

import Mathlib.Tactic.Linarith

/-!
# Sup/Inf-Additivity and Pseudodifferences on Extended Dedekind Cuts

This module formalizes the second half of Section 5 of Andreas H. Hamel, *Extended real number
arithmetics via Dedekind cuts* (`arXiv:2601.02229`):

- **Sup-additivity and inf-additivity (Theorem 5.5)**: $(\mathcal{L}, +, \subseteq)$ is
  sup-additive ($\sup(\mathcal{A} + \mathcal{A}') = \sup \mathcal{A} + \sup \mathcal{A}'$) and
  $(\mathcal{U}, +, \supseteq)$ is inf-additive ($\inf(\mathcal{B} + \mathcal{B}') =
  \inf \mathcal{B} + \inf \mathcal{B}'$), whereas $(\mathcal{L}, +, \subseteq)$ fails to be
  inf-additive.
- **Characterization via ordinary cuts (Theorem 5.6 and Remark 5.7)**: expressing $A + C$ on
  $\mathcal{L}$ as the supremum of sums of ordinary lower cuts below $A$ and $C$, and $B + D$ on
  $\mathcal{U}$ as the infimum of sums of ordinary upper cuts above $B$ and $D$.
- **Pseudodifferences and residuation (Definition 5.8, Corollaries 5.9–5.10)**: the lower
  pseudodifference $A \sdif C = \sup \{U \in \mathcal{L} \mid C + U \leq A\}$ on $\mathcal{L}$,
  the upper pseudodifference $B \idif D = \inf \{X \in \mathcal{U} \mid B \leq D + X\}$ on
  $\mathcal{U}$, their Galois residuation adjunctions, boundary evaluations on $A$, $\emptyset$,
  $\mathbb{Q}$, and the induced pseudodifference table at $\pm\infty$ in $\overline{\mathbb{R}}$.

## Main declarations

- `Papers.arxiv_2601_02229.lowerCut_sSup_add_sSup`,
  `Papers.arxiv_2601_02229.upperCut_sInf_add_sInf`,
  `Papers.arxiv_2601_02229.lowerCut_not_sInf_additive`
- `Papers.arxiv_2601_02229.lowerCut_add_eq_sSup_ordinary`,
  `Papers.arxiv_2601_02229.upperCut_add_eq_sInf_ordinary`
- `Papers.arxiv_2601_02229.LowerCut.supDiff`, `Papers.arxiv_2601_02229.UpperCut.infDiff`,
  `Papers.arxiv_2601_02229.LowerCut.add_le_iff_le_supDiff`,
  `Papers.arxiv_2601_02229.UpperCut.le_add_iff_infDiff_le`
- `Papers.arxiv_2601_02229.LowerCut.supDiff_self_of_isOrdinary`,
  `Papers.arxiv_2601_02229.LowerCut.supDiff_infinity_table`,
  `Papers.arxiv_2601_02229.UpperCut.infDiff_self_of_isOrdinary`,
  `Papers.arxiv_2601_02229.UpperCut.infDiff_infinity_table`
- `Papers.arxiv_2601_02229.erealSupDiff`, `Papers.arxiv_2601_02229.erealInfDiff`,
  `Papers.arxiv_2601_02229.ereal_infinity_diff_table`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- `\label{ThmSupInfAdditivity}`: `lowerCut_sSup_add_sSup`, `upperCut_sInf_add_sInf`,
  `lowerCut_not_sInf_additive`
- Section 5 (Theorem after `\label{ThmSupInfAdditivity}`) & `\label{RemInfSupAddition}`:
  `lowerCut_add_eq_sSup_ordinary`, `upperCut_add_eq_sInf_ordinary`
- `\label{DefPseudodifferences}`: `LowerCut.supDiff`, `UpperCut.infDiff`,
  `LowerCut.add_le_iff_le_supDiff`, `UpperCut.le_add_iff_infDiff_le`
- `\label{CorSupRes}`, `\label{EqInfinityDiffL}`: `LowerCut.supDiff_self_of_isOrdinary`,
  `LowerCut.supDiff_bot`, `LowerCut.bot_supDiff`, `LowerCut.top_supDiff`,
  `LowerCut.supDiff_top`, `LowerCut.supDiff_infinity_table`
- `\label{CorInfRes}`, `\label{EqInfinityDiffU}`: `UpperCut.infDiff_self_of_isOrdinary`,
  `UpperCut.infDiff_top`, `UpperCut.top_infDiff`, `UpperCut.bot_infDiff`,
  `UpperCut.infDiff_bot`, `UpperCut.infDiff_infinity_table`
- Section 5 (Extended-real infinity table, repaired): `erealSupDiff`, `erealInfDiff`,
  `ereal_infinity_diff_table`

## Formalization Notes

1. In Section 5 (counterexample after `\label{ThmSupInfAdditivity}`), the source takes
   $A_n = \{q \in \mathbb{Q} \mid q < -1/n\}$, whose intersection is
   $\{q \in \mathbb{Q} \mid q \le 0\}$ (giving $\inf \mathcal{A} = N_L$ rather than $\emptyset$);
   taking $A_n = \{q \in \mathbb{Q} \mid q < -n\}$ gives $\inf \mathcal{A} = \emptyset$ and
   $\inf \mathcal{A} + \inf \{\mathbb{Q}\} = \emptyset \ne \mathbb{Q} =
   \inf (\mathcal{A} + \{\mathbb{Q}\})$.
2. In Section 5 (extended-real table after `\label{EqInfinityDiffU}`), the source swaps `\idif`
   and `\sdif` between the $\mathcal{L}$-case and $\mathcal{U}$-case columns and inverts two
   signs in the $\mathcal{U}$-case column relative to `\eqref{EqInfinityDiffL}` and
   `\eqref{EqInfinityDiffU}`; see `ErrataWitnesses.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

noncomputable section

/-! ### Sup-additivity and inf-additivity -/

section SupInfAdditivity

/-- Theorem `\label{ThmSupInfAdditivity}` ($\mathcal{L}$-case): $(\mathcal{L}, +, \subseteq)$ is
sup-additive, i.e., $\sup (\mathcal{A} + \mathcal{A}') = \sup \mathcal{A} + \sup \mathcal{A}'$
for all $\mathcal{A}, \mathcal{A}' \subseteq \mathcal{L}$. -/
theorem lowerCut_sSup_add_sSup (𝒜 𝒜' : Set LowerCut) :
    sSup (𝒜 + 𝒜') = sSup 𝒜 + sSup 𝒜' := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜
  · rw [Set.empty_add, sSup_empty, lowerCut_bot_add]
  rcases 𝒜'.eq_empty_or_nonempty with rfl | h𝒜'
  · rw [Set.add_empty, sSup_empty, lowerCut_add_bot]
  refine SetLike.ext fun q ↦ ?_
  change q ∈ ⋃ S ∈ 𝒜 + 𝒜', (S : Set ℚ) ↔
    q ∈ (⋃ A ∈ 𝒜, (A : Set ℚ)) + (⋃ A' ∈ 𝒜', (A' : Set ℚ))
  simp only [Set.mem_iUnion, exists_prop, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, ⟨A, hA, A', hA', rfl⟩, a, ha, a', ha', rfl⟩
    exact ⟨a, ⟨A, hA, ha⟩, a', ⟨A', hA', ha'⟩, rfl⟩
  · rintro ⟨a, ⟨A, hA, ha⟩, a', ⟨A', hA', ha'⟩, rfl⟩
    exact ⟨A + A', ⟨A, hA, A', hA', rfl⟩, a, ha, a', ha', rfl⟩

/-- Theorem `\label{ThmSupInfAdditivity}` ($\mathcal{U}$-case): $(\mathcal{U}, +, \supseteq)$ is
inf-additive, i.e., $\inf (\mathcal{B} + \mathcal{B}') = \inf \mathcal{B} + \inf \mathcal{B}'$
for all $\mathcal{B}, \mathcal{B}' \subseteq \mathcal{U}$. -/
theorem upperCut_sInf_add_sInf (ℬ ℬ' : Set UpperCut) :
    sInf (ℬ + ℬ') = sInf ℬ + sInf ℬ' := by
  rcases ℬ.eq_empty_or_nonempty with rfl | hℬ
  · rw [Set.empty_add, sInf_empty, upperCut_top_add]
  rcases ℬ'.eq_empty_or_nonempty with rfl | hℬ'
  · rw [Set.add_empty, sInf_empty, upperCut_add_top]
  refine SetLike.ext fun q ↦ ?_
  change q ∈ ⋃ S ∈ ℬ + ℬ', (S : Set ℚ) ↔
    q ∈ (⋃ B ∈ ℬ, (B : Set ℚ)) + (⋃ B' ∈ ℬ', (B' : Set ℚ))
  simp only [Set.mem_iUnion, exists_prop, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, ⟨B, hB, B', hB', rfl⟩, b, hb, b', hb', rfl⟩
    exact ⟨b, ⟨B, hB, hb⟩, b', ⟨B', hB', hb'⟩, rfl⟩
  · rintro ⟨b, ⟨B, hB, hb⟩, b', ⟨B', hB', hb'⟩, rfl⟩
    exact ⟨B + B', ⟨B, hB, B', hB', rfl⟩, b, hb, b', hb', rfl⟩

/-- Counterexample from Section 5: $(\mathcal{L}, +, \subseteq)$ is not inf-additive. Taking
$\mathcal{A} = \{A_n \mid n \ge 1\}$ with $A_n = \{q \in \mathbb{Q} \mid q < -n\}$ and
$\mathcal{A}' = \{\mathbb{Q}\}$, one has $\inf \mathcal{A} + \inf \mathcal{A}' = \emptyset$
whereas $\inf (\mathcal{A} + \mathcal{A}') = \mathbb{Q}$. -/
theorem lowerCut_not_sInf_additive :
    let 𝒜 : Set LowerCut := {A | ∃ n : ℕ, A = LowerCut.ofRat (-((n : ℚ) + 1))}
    let 𝒜' : Set LowerCut := {⊤}
    sInf 𝒜 + sInf 𝒜' ≠ sInf (𝒜 + 𝒜') := by
  intro 𝒜 𝒜'
  have htop : (⊤ : LowerCut) ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℚ) ∈ (⊤ : LowerCut) := Set.mem_univ 0
    rw [h] at h0
    exact h0.elim
  have hinf𝒜 : sInf 𝒜 = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    change p ∈ lowerInterior _ at hp
    obtain ⟨a, ha, _⟩ := (mem_lowerInterior _ p).1 hp
    change a ∈ ⋂ A ∈ 𝒜, (A : Set ℚ) at ha
    simp only [Set.mem_iInter] at ha
    obtain ⟨n, hn⟩ := exists_nat_gt (-a)
    have ha_mem := ha (LowerCut.ofRat (-((n : ℚ) + 1))) ⟨n, rfl⟩
    change a < -((n : ℚ) + 1) at ha_mem
    linarith
  have hsum_set : 𝒜 + 𝒜' = {⊤} := by
    ext S
    simp only [𝒜, 𝒜', Set.mem_add, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, ⟨n, rfl⟩, B, rfl, rfl⟩
      apply lowerCut_add_top_of_ne_bot
      intro hbot
      have hmem : -((n : ℚ) + 1) - 1 ∈ LowerCut.ofRat (-((n : ℚ) + 1)) := by
        change -((n : ℚ) + 1) - 1 < -((n : ℚ) + 1)
        linarith
      rw [hbot] at hmem
      exact hmem.elim
    · rintro rfl
      refine ⟨LowerCut.ofRat (-1), ⟨0, by norm_num⟩, ⊤, rfl, ?_⟩
      apply lowerCut_add_top_of_ne_bot
      intro hbot
      have hmem : (-2 : ℚ) ∈ LowerCut.ofRat (-1) := by change (-2 : ℚ) < -1; norm_num
      rw [hbot] at hmem
      exact hmem.elim
  rw [hinf𝒜, lowerCut_bot_add, hsum_set, sInf_singleton]
  exact htop.symm

end SupInfAdditivity

/-! ### Characterization of addition via ordinary cuts -/

section OrdinaryApproximation

private lemma lowerCut_ofRat_isOrdinary (q : ℚ) : (LowerCut.ofRat q).IsOrdinary := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : q - 1 ∈ LowerCut.ofRat q := by change q - 1 < q; linarith
    rw [hbot] at hmem
    exact hmem.elim
  · have hmem : q ∈ (LowerCut.univ : Set ℚ) := Set.mem_univ q
    rw [← htop] at hmem
    exact lt_irrefl q hmem

private lemma upperCut_ofRat_isOrdinary (q : ℚ) : (UpperCut.ofRat q).IsOrdinary := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : q ∈ (UpperCut.univ : Set ℚ) := Set.mem_univ q
    rw [← hbot] at hmem
    exact lt_irrefl q hmem
  · have hmem : q + 1 ∈ UpperCut.ofRat q := by change q < q + 1; linarith
    rw [htop] at hmem
    exact hmem.elim

/-- Theorem (Section 5): for all $A, C \in \mathcal{L}$,
$A + C = \sup \{U + X \mid U, X \in \mathcal{L} \setminus \{\emptyset, \mathbb{Q}\},\
U \leq A,\ X \leq C\}$. -/
theorem lowerCut_add_eq_sSup_ordinary (A C : LowerCut) :
    A + C =
      sSup {S : LowerCut | ∃ U X : LowerCut,
        U.IsOrdinary ∧ X.IsOrdinary ∧ U ≤ A ∧ X ≤ C ∧ S = U + X} := by
  apply le_antisymm
  · rcases eq_or_ne A ⊥ with rfl | hA
    · rw [lowerCut_bot_add]
      exact bot_le
    rcases eq_or_ne C ⊥ with rfl | hC
    · rw [lowerCut_add_bot]
      exact bot_le
    have hAne : (A : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hA (SetLike.coe_injective h))
    have hCne : (C : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hC (SetLike.coe_injective h))
    rcases eq_or_ne A ⊤ with rfl | hAtop
    · rw [lowerCut_top_add_of_ne_bot hC]
      intro q _
      obtain ⟨c, hcC⟩ := hCne
      obtain ⟨c', hc'C, hcc'⟩ := C.no_greatest c hcC
      set U := LowerCut.ofRat (q - c + 1)
      set X := LowerCut.ofRat c'
      have hUord : U.IsOrdinary := lowerCut_ofRat_isOrdinary _
      have hXord : X.IsOrdinary := lowerCut_ofRat_isOrdinary _
      have hXC : X ≤ C := fun x hx ↦ C.downward hx hc'C
      have hqUX : q ∈ ((U + X : LowerCut) : Set ℚ) := by
        refine Set.mem_add.2 ⟨q - c, ?_, c, ?_, sub_add_cancel q c⟩
        · change q - c < q - c + 1
          linarith
        · exact hcc'
      change q ∈ ⋃ S ∈ {S : LowerCut | ∃ U X : LowerCut,
        U.IsOrdinary ∧ X.IsOrdinary ∧ U ≤ ⊤ ∧ X ≤ C ∧ S = U + X}, (S : Set ℚ)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨U + X, ⟨U, X, hUord, hXord, le_top, hXC, rfl⟩, hqUX⟩
    rcases eq_or_ne C ⊤ with rfl | hCtop
    · rw [lowerCut_add_top_of_ne_bot hA]
      intro q _
      obtain ⟨a, haA⟩ := hAne
      obtain ⟨a', ha'A, haa'⟩ := A.no_greatest a haA
      set U := LowerCut.ofRat a'
      set X := LowerCut.ofRat (q - a + 1)
      have hUord : U.IsOrdinary := lowerCut_ofRat_isOrdinary _
      have hXord : X.IsOrdinary := lowerCut_ofRat_isOrdinary _
      have hUA : U ≤ A := fun x hx ↦ A.downward hx ha'A
      have hqUX : q ∈ ((U + X : LowerCut) : Set ℚ) := by
        refine Set.mem_add.2 ⟨a, haa', q - a, ?_, add_sub_cancel a q⟩
        change q - a < q - a + 1
        linarith
      change q ∈ ⋃ S ∈ {S : LowerCut | ∃ U X : LowerCut,
        U.IsOrdinary ∧ X.IsOrdinary ∧ U ≤ A ∧ X ≤ ⊤ ∧ S = U + X}, (S : Set ℚ)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨U + X, ⟨U, X, hUord, hXord, hUA, le_top, rfl⟩, hqUX⟩
    exact le_sSup ⟨A, C, ⟨hA, hAtop⟩, ⟨hC, hCtop⟩, le_rfl, le_rfl, rfl⟩
  · refine sSup_le ?_
    rintro S ⟨U, X, _, _, hUA, hXC, rfl⟩
    exact add_le_add hUA hXC

/-- Remark `\label{RemInfSupAddition}`: for all $B, D \in \mathcal{U}$,
$B + D = \inf \{V + Y \mid V, Y \in \mathcal{U} \setminus \{\emptyset, \mathbb{Q}\},\
B \leq V,\ D \leq Y\}$. -/
theorem upperCut_add_eq_sInf_ordinary (B D : UpperCut) :
    B + D =
      sInf {S : UpperCut | ∃ V Y : UpperCut,
        V.IsOrdinary ∧ Y.IsOrdinary ∧ B ≤ V ∧ D ≤ Y ∧ S = V + Y} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro S ⟨V, Y, _, _, hBV, hDY, rfl⟩
    exact add_le_add hBV hDY
  · rcases eq_or_ne B ⊤ with rfl | hB
    · rw [upperCut_top_add]
      exact le_top
    rcases eq_or_ne D ⊤ with rfl | hD
    · rw [upperCut_add_top]
      exact le_top
    have hBne : (B : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hB (SetLike.coe_injective h))
    have hDne : (D : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hD (SetLike.coe_injective h))
    rcases eq_or_ne B ⊥ with rfl | hBbot
    · rw [upperCut_bot_add_of_ne_top hD]
      intro q _
      obtain ⟨d, hdD⟩ := hDne
      obtain ⟨d', hd'D, hd'd⟩ := D.no_least d hdD
      set V := UpperCut.ofRat (q - d - 1)
      set Y := UpperCut.ofRat d'
      have hVord : V.IsOrdinary := upperCut_ofRat_isOrdinary _
      have hYord : Y.IsOrdinary := upperCut_ofRat_isOrdinary _
      have hDY : D ≤ Y := fun y hy ↦ D.upward hy hd'D
      have hqVY : q ∈ ((V + Y : UpperCut) : Set ℚ) := by
        refine Set.mem_add.2 ⟨q - d, ?_, d, hd'd, sub_add_cancel q d⟩
        change q - d - 1 < q - d
        linarith
      change q ∈ ⋃ S ∈ {S : UpperCut | ∃ V Y : UpperCut,
        V.IsOrdinary ∧ Y.IsOrdinary ∧ ⊥ ≤ V ∧ D ≤ Y ∧ S = V + Y}, (S : Set ℚ)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨V + Y, ⟨V, Y, hVord, hYord, bot_le, hDY, rfl⟩, hqVY⟩
    rcases eq_or_ne D ⊥ with rfl | hDbot
    · rw [upperCut_add_bot_of_ne_top hB]
      intro q _
      obtain ⟨b, hbB⟩ := hBne
      obtain ⟨b', hb'B, hb'b⟩ := B.no_least b hbB
      set V := UpperCut.ofRat b'
      set Y := UpperCut.ofRat (q - b - 1)
      have hVord : V.IsOrdinary := upperCut_ofRat_isOrdinary _
      have hYord : Y.IsOrdinary := upperCut_ofRat_isOrdinary _
      have hBV : B ≤ V := fun v hv ↦ B.upward hv hb'B
      have hqVY : q ∈ ((V + Y : UpperCut) : Set ℚ) := by
        refine Set.mem_add.2 ⟨b, hb'b, q - b, ?_, add_sub_cancel b q⟩
        change q - b - 1 < q - b
        linarith
      change q ∈ ⋃ S ∈ {S : UpperCut | ∃ V Y : UpperCut,
        V.IsOrdinary ∧ Y.IsOrdinary ∧ B ≤ V ∧ ⊥ ≤ Y ∧ S = V + Y}, (S : Set ℚ)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨V + Y, ⟨V, Y, hVord, hYord, hBV, bot_le, rfl⟩, hqVY⟩
    exact sInf_le ⟨B, D, ⟨hBbot, hB⟩, ⟨hDbot, hD⟩, le_rfl, le_rfl, rfl⟩

end OrdinaryApproximation

/-! ### Pseudodifferences and residuation -/

section Pseudodifferences

/-- Definition `\label{DefPseudodifferences}` (lower pseudodifference):
$A \sdif C = \sup \{U \in \mathcal{L} \mid C + U \leq A\}$ for $A, C \in \mathcal{L}$. -/
def LowerCut.supDiff (A C : LowerCut) : LowerCut :=
  sSup {U : LowerCut | C + U ≤ A}

/-- Definition `\label{DefPseudodifferences}` (upper pseudodifference):
$B \idif D = \inf \{X \in \mathcal{U} \mid B \leq D + X\}$ for $B, D \in \mathcal{U}$. -/
def UpperCut.infDiff (B D : UpperCut) : UpperCut :=
  sInf {X : UpperCut | B ≤ D + X}

/-- Residuation adjunction on $(\mathcal{L}, +, \leq)$: $C + U \leq A \iff U \leq A \sdif C$. -/
theorem LowerCut.add_le_iff_le_supDiff (A C U : LowerCut) :
    C + U ≤ A ↔ U ≤ A.supDiff C := by
  refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
  have hsup : C + A.supDiff C ≤ A := by
    have hsing : C + A.supDiff C = sSup ({C} + {U : LowerCut | C + U ≤ A}) := by
      rw [lowerCut_sSup_add_sSup, sSup_singleton, LowerCut.supDiff]
    rw [hsing]
    refine sSup_le ?_
    rintro S ⟨C', hC', U', hU', rfl⟩
    rw [Set.mem_singleton_iff] at hC'
    subst hC'
    exact hU'
  exact (add_le_add_right h C).trans hsup

/-- Residuation adjunction on $(\mathcal{U}, +, \geq)$: $B \leq D + X \iff B \idif D \leq X$. -/
theorem UpperCut.le_add_iff_infDiff_le (B D X : UpperCut) :
    B ≤ D + X ↔ B.infDiff D ≤ X := by
  refine ⟨fun h ↦ sInf_le h, fun h ↦ ?_⟩
  have hinf : B ≤ D + B.infDiff D := by
    have hsing : D + B.infDiff D = sInf ({D} + {X : UpperCut | B ≤ D + X}) := by
      rw [upperCut_sInf_add_sInf, sInf_singleton, UpperCut.infDiff]
    rw [hsing]
    refine le_sInf ?_
    rintro S ⟨D', hD', X', hX', rfl⟩
    rw [Set.mem_singleton_iff] at hD'
    subst hD'
    exact hX'
  exact hinf.trans (add_le_add_right h D)

/-- Corollary `\label{CorSupRes}` (a): $A \sdif A = N_L$ for every ordinary $A \in \mathcal{L}$. -/
theorem LowerCut.supDiff_self_of_isOrdinary {A : LowerCut} (hA : A.IsOrdinary) :
    A.supDiff A = LowerCut.zero := by
  apply le_antisymm
  · refine sSup_le fun U hU ↦ ?_
    change A + U ≤ A at hU
    have hnonpos : ∀ u ∈ U, u ≤ 0 := by
      intro u hu
      by_contra! hu_pos
      have hAne : (A : Set ℚ).Nonempty :=
        Set.nonempty_iff_ne_empty.2 (fun h ↦ hA.1 (SetLike.coe_injective h))
      obtain ⟨a, haA⟩ := hAne
      obtain ⟨b, hb_not⟩ : ∃ b : ℚ, b ∉ A := by
        by_contra! hall
        exact hA.2 (SetLike.ext fun x ↦ ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hall x⟩)
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / u)
      have hstep : ∀ k : ℕ, a + (k : ℚ) * u ∈ A := by
        intro k
        induction k with
        | zero => simpa using haA
        | succ k ih =>
          have hsum : a + ((k + 1 : ℕ) : ℚ) * u = (a + (k : ℚ) * u) + u := by
            push_cast
            ring
          rw [hsum]
          exact hU (Set.mem_add.2 ⟨a + (k : ℚ) * u, ih, u, hu, rfl⟩)
      have hnu : b < a + (n : ℚ) * u := by
        have h1 : b - a < (n : ℚ) * u := (div_lt_iff₀ hu_pos).1 hn
        linarith
      exact hb_not (A.downward hnu (hstep n))
    intro q hq
    obtain ⟨q', hq'U, hqq'⟩ := U.no_greatest q hq
    change q < 0
    exact lt_of_lt_of_le hqq' (hnonpos q' hq'U)
  · rw [← LowerCut.add_le_iff_le_supDiff, ← LowerCut.zero_eq, add_zero]

/-- Corollary `\label{CorSupRes}` (b₁): $A \sdif \emptyset = \mathbb{Q}$ for all
$A \in \mathcal{L}$. -/
theorem LowerCut.supDiff_bot (A : LowerCut) : A.supDiff ⊥ = ⊤ :=
  top_unique ((LowerCut.add_le_iff_le_supDiff A ⊥ ⊤).1 (by rw [lowerCut_bot_add]; exact bot_le))

/-- Corollary `\label{CorSupRes}` (b₂): $\emptyset \sdif A = \mathbb{Q}$ if $A = \emptyset$ and
$\emptyset$ otherwise. -/
theorem LowerCut.bot_supDiff (A : LowerCut) :
    (⊥ : LowerCut).supDiff A = if A = ⊥ then ⊤ else ⊥ := by
  split_ifs with hA
  · subst hA
    exact LowerCut.supDiff_bot ⊥
  · apply le_antisymm _ bot_le
    refine sSup_le ?_
    rintro U hU
    change A + U ≤ ⊥ at hU
    by_contra! hUbot
    have hAne : (A : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hA (SetLike.coe_injective h))
    have hUne : (U : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ (ne_of_gt hUbot) (SetLike.coe_injective h))
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨u, hu⟩ := hUne
    have hmem : a + u ∈ ((A + U : LowerCut) : Set ℚ) := Set.mem_add.2 ⟨a, ha, u, hu, rfl⟩
    exact (hU hmem).elim

/-- Corollary `\label{CorSupRes}` (c₁): $\mathbb{Q} \sdif A = \mathbb{Q}$ for all
$A \in \mathcal{L}$. -/
theorem LowerCut.top_supDiff (A : LowerCut) : (⊤ : LowerCut).supDiff A = ⊤ :=
  top_unique ((LowerCut.add_le_iff_le_supDiff ⊤ A ⊤).1 le_top)

/-- Corollary `\label{CorSupRes}` (c₂): $A \sdif \mathbb{Q} = \mathbb{Q}$ if $A = \mathbb{Q}$ and
$\emptyset$ otherwise. -/
theorem LowerCut.supDiff_top (A : LowerCut) :
    A.supDiff ⊤ = if A = ⊤ then ⊤ else ⊥ := by
  split_ifs with hA
  · subst hA
    exact LowerCut.top_supDiff ⊤
  · apply le_antisymm _ bot_le
    refine sSup_le ?_
    rintro U hU
    change (⊤ : LowerCut) + U ≤ A at hU
    by_contra! hUbot
    have hU_ne : U ≠ ⊥ := ne_of_gt hUbot
    rw [lowerCut_top_add_of_ne_bot hU_ne] at hU
    exact hA (top_unique hU)

/-- Equation `\eqref{EqInfinityDiffL}`:
$\emptyset \sdif \emptyset = \mathbb{Q} \sdif \emptyset = \mathbb{Q} \sdif \mathbb{Q} = \mathbb{Q}$
and $\emptyset \sdif \mathbb{Q} = \emptyset$. -/
theorem LowerCut.supDiff_infinity_table :
    (⊥ : LowerCut).supDiff ⊥ = ⊤ ∧
      (⊤ : LowerCut).supDiff ⊥ = ⊤ ∧
      (⊤ : LowerCut).supDiff ⊤ = ⊤ ∧
      (⊥ : LowerCut).supDiff ⊤ = ⊥ := by
  refine ⟨LowerCut.supDiff_bot ⊥, LowerCut.supDiff_bot ⊤, LowerCut.top_supDiff ⊤, ?_⟩
  have htop : (⊤ : LowerCut) ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℚ) ∈ (⊤ : LowerCut) := Set.mem_univ 0
    rw [h] at h0
    exact h0.elim
  rw [LowerCut.bot_supDiff, ite_eq_right htop]

/-- Corollary `\label{CorInfRes}` (a): $B \idif B = N_U$ for every ordinary $B \in \mathcal{U}$. -/
theorem UpperCut.infDiff_self_of_isOrdinary {B : UpperCut} (hB : B.IsOrdinary) :
    B.infDiff B = UpperCut.zero := by
  apply le_antisymm
  · rw [← UpperCut.le_add_iff_infDiff_le, ← UpperCut.zero_eq, add_zero]
  · refine le_sInf fun X hX ↦ ?_
    change B ≤ B + X at hX
    have hnonneg : ∀ x ∈ X, 0 ≤ x := by
      intro x hx
      by_contra! hx_neg
      have hBne : (B : Set ℚ).Nonempty :=
        Set.nonempty_iff_ne_empty.2 (fun h ↦ hB.2 (SetLike.coe_injective h))
      obtain ⟨b, hbB⟩ := hBne
      obtain ⟨c, hc_not⟩ : ∃ c : ℚ, c ∉ B := by
        by_contra! hall
        exact hB.1 (SetLike.ext fun y ↦ ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ hall y⟩)
      have hmx_pos : 0 < -x := neg_pos.2 hx_neg
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - c) / (-x))
      have hstep : ∀ k : ℕ, b + (k : ℚ) * x ∈ B := by
        intro k
        induction k with
        | zero => simpa using hbB
        | succ k ih =>
          have hsum : b + ((k + 1 : ℕ) : ℚ) * x = (b + (k : ℚ) * x) + x := by
            push_cast
            ring
          rw [hsum]
          exact hX (Set.mem_add.2 ⟨b + (k : ℚ) * x, ih, x, hx, rfl⟩)
      have hnx : b + (n : ℚ) * x < c := by
        have h1 : b - c < (n : ℚ) * (-x) := (div_lt_iff₀ hmx_pos).1 hn
        linarith
      exact hc_not (B.upward hnx (hstep n))
    intro q hq
    obtain ⟨q', hq'X, hq'q⟩ := X.no_least q hq
    change 0 < q
    exact lt_of_le_of_lt (hnonneg q' hq'X) hq'q

/-- Corollary `\label{CorInfRes}` (b₁): $B \idif \emptyset = \mathbb{Q}$ for all
$B \in \mathcal{U}$ (in order notation, $B \idif \top = \bot$). -/
theorem UpperCut.infDiff_top (B : UpperCut) : B.infDiff ⊤ = ⊥ :=
  bot_unique ((UpperCut.le_add_iff_infDiff_le B ⊤ ⊥).1 (by rw [upperCut_top_add]; exact le_top))

/-- Corollary `\label{CorInfRes}` (b₂): $\emptyset \idif B = \mathbb{Q}$ if $B = \emptyset$ and
$\emptyset$ otherwise (in order notation, $\top \idif B = \bot$ if $B = \top$ else $\top$). -/
theorem UpperCut.top_infDiff (B : UpperCut) :
    (⊤ : UpperCut).infDiff B = if B = ⊤ then ⊥ else ⊤ := by
  split_ifs with hB
  · subst hB
    exact UpperCut.infDiff_top ⊤
  · apply le_antisymm le_top
    refine le_sInf ?_
    rintro X hX
    change ⊤ ≤ B + X at hX
    by_contra! hXtop
    have hBne : (B : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hB (SetLike.coe_injective h))
    have hXne : (X : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ (ne_of_lt hXtop) (SetLike.coe_injective h))
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨x, hx⟩ := hXne
    have hmem : b + x ∈ ((B + X : UpperCut) : Set ℚ) := Set.mem_add.2 ⟨b, hb, x, hx, rfl⟩
    exact (hX hmem).elim

/-- Corollary `\label{CorInfRes}` (c₁): $\mathbb{Q} \idif B = \mathbb{Q}$ for all
$B \in \mathcal{U}$ (in order notation, $\bot \idif B = \bot$). -/
theorem UpperCut.bot_infDiff (B : UpperCut) : (⊥ : UpperCut).infDiff B = ⊥ :=
  bot_unique ((UpperCut.le_add_iff_infDiff_le ⊥ B ⊥).1 bot_le)

/-- Corollary `\label{CorInfRes}` (c₂): $B \idif \mathbb{Q} = \mathbb{Q}$ if $B = \mathbb{Q}$ and
$\emptyset$ otherwise (in order notation, $B \idif \bot = \bot$ if $B = \bot$ else $\top$). -/
theorem UpperCut.infDiff_bot (B : UpperCut) :
    B.infDiff ⊥ = if B = ⊥ then ⊥ else ⊤ := by
  split_ifs with hB
  · subst hB
    exact UpperCut.bot_infDiff ⊥
  · apply le_antisymm le_top
    refine le_sInf ?_
    rintro X hX
    change B ≤ (⊥ : UpperCut) + X at hX
    by_contra! hXtop
    have hX_ne : X ≠ ⊤ := ne_of_lt hXtop
    rw [upperCut_bot_add_of_ne_top hX_ne] at hX
    exact hB (bot_unique hX)

/-- Equation `\eqref{EqInfinityDiffU}`:
$\emptyset \idif \emptyset = \mathbb{Q} \idif \emptyset = \mathbb{Q} \idif \mathbb{Q} = \mathbb{Q}$
and $\emptyset \idif \mathbb{Q} = \emptyset$. -/
theorem UpperCut.infDiff_infinity_table :
    (⊤ : UpperCut).infDiff ⊤ = ⊥ ∧
      (⊥ : UpperCut).infDiff ⊤ = ⊥ ∧
      (⊥ : UpperCut).infDiff ⊥ = ⊥ ∧
      (⊤ : UpperCut).infDiff ⊥ = ⊤ := by
  refine ⟨UpperCut.infDiff_top ⊤, UpperCut.infDiff_top ⊥, UpperCut.bot_infDiff ⊥, ?_⟩
  have htop : (⊤ : UpperCut) ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℚ) ∈ (⊥ : UpperCut) := Set.mem_univ 0
    rw [← h] at h0
    exact h0.elim
  rw [UpperCut.top_infDiff, ite_eq_right (fun h ↦ htop h.symm)]

/-- The lower pseudodifference $\sdif$ transferred to `EReal` via
`lowerCutOrderIsoEReal : LowerCut ≃o EReal`. -/
def erealSupDiff (x y : EReal) : EReal :=
  lowerCutOrderIsoEReal ((lowerCutOrderIsoEReal.symm x).supDiff (lowerCutOrderIsoEReal.symm y))

/-- The upper pseudodifference $\idif$ transferred to `EReal` via
`upperCutOrderIsoEReal : UpperCut ≃o EReal`. -/
def erealInfDiff (x y : EReal) : EReal :=
  upperCutOrderIsoEReal ((upperCutOrderIsoEReal.symm x).infDiff (upperCutOrderIsoEReal.symm y))

/-- Section 5 extended-real infinity arithmetic table for $\ssum$, $\isum$, $\sdif$, and $\idif$
(repaired to match `\eqref{EqInfinityDiffL}` and `\eqref{EqInfinityDiffU}`):
- $(+\infty) \ssum (-\infty) = -\infty$ and $(+\infty) \isum (-\infty) = +\infty$,
- $(+\infty) \sdif (+\infty) = +\infty$, $(+\infty) \sdif (-\infty) = +\infty$,
  $(-\infty) \sdif (+\infty) = -\infty$, $(-\infty) \sdif (-\infty) = +\infty$,
- $(+\infty) \idif (+\infty) = -\infty$, $(+\infty) \idif (-\infty) = +\infty$,
  $(-\infty) \idif (+\infty) = -\infty$, $(-\infty) \idif (-\infty) = -\infty$. -/
theorem ereal_infinity_diff_table :
    ((⊤ : EReal) + ⊥ = ⊥) ∧
      (infAdd ⊤ ⊥ = ⊤) ∧
      (erealSupDiff ⊤ ⊤ = ⊤) ∧
      (erealSupDiff ⊤ ⊥ = ⊤) ∧
      (erealSupDiff ⊥ ⊤ = ⊥) ∧
      (erealSupDiff ⊥ ⊥ = ⊤) ∧
      (erealInfDiff ⊤ ⊤ = ⊥) ∧
      (erealInfDiff ⊤ ⊥ = ⊤) ∧
      (erealInfDiff ⊥ ⊤ = ⊥) ∧
      (erealInfDiff ⊥ ⊥ = ⊥) := by
  have hl_bot : lowerCutOrderIsoEReal.symm (⊥ : EReal) = ⊥ :=
    lowerCutOrderIsoEReal.injective (by rw [OrderIso.apply_symm_apply, lowerCutOrderIsoEReal_bot])
  have hl_top : lowerCutOrderIsoEReal.symm (⊤ : EReal) = ⊤ :=
    lowerCutOrderIsoEReal.injective (by rw [OrderIso.apply_symm_apply, lowerCutOrderIsoEReal_top])
  have hu_bot : upperCutOrderIsoEReal.symm (⊥ : EReal) = ⊥ :=
    upperCutOrderIsoEReal.injective (by rw [OrderIso.apply_symm_apply, upperCutOrderIsoEReal_bot])
  have hu_top : upperCutOrderIsoEReal.symm (⊤ : EReal) = ⊤ :=
    upperCutOrderIsoEReal.injective (by rw [OrderIso.apply_symm_apply, upperCutOrderIsoEReal_top])
  have htblL := LowerCut.supDiff_infinity_table
  have htblU := UpperCut.infDiff_infinity_table
  refine ⟨EReal.add_bot ⊤, top_infAdd ⊥, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [erealSupDiff, hl_top, htblL.2.2.1, lowerCutOrderIsoEReal_top]
  · rw [erealSupDiff, hl_top, hl_bot, htblL.2.1, lowerCutOrderIsoEReal_top]
  · rw [erealSupDiff, hl_bot, hl_top, htblL.2.2.2, lowerCutOrderIsoEReal_bot]
  · rw [erealSupDiff, hl_bot, htblL.1, lowerCutOrderIsoEReal_top]
  · rw [erealInfDiff, hu_top, htblU.1, upperCutOrderIsoEReal_bot]
  · rw [erealInfDiff, hu_top, hu_bot, htblU.2.2.2, upperCutOrderIsoEReal_top]
  · rw [erealInfDiff, hu_bot, hu_top, htblU.2.1, upperCutOrderIsoEReal_bot]
  · rw [erealInfDiff, hu_bot, htblU.2.2.1, upperCutOrderIsoEReal_bot]

end Pseudodifferences

end

end Papers.arxiv_2601_02229
