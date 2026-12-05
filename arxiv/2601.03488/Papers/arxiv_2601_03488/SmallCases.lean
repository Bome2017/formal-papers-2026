module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.BrittleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2601_03488.Defs
public import Papers.arxiv_2601_03488.DominationAndMod0
public import Papers.arxiv_2601_03488.FlexibilityDefs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Exceptional Cases, Explicit Lists, and Small-Graph Flexibility Comparisons

Formalizes $\zeta(G_3) = 9$ (Proposition `\ref{prop:exceptional}`, via
`dominationNumber_prismGraph_three` in `Defs`), small-prism verifications and explicit minimum
dominating set lists for $n \in \{3, 4, 5, 8\}$ (Table `\ref{tab:small-cases}`, Appendix
`\ref{app:prism-lists}`), $\zeta(G) = 1$ rigidity, and the exact comparison of all domination,
flexibility, spectral, overlap, and load invariants between $L_3 = P_3 \square P_2$ and
$\Pr_3 = C_3 \square P_2$ (Section `\ref{subsec:small-cases}`) from Julian Allagan, *"Exact Dominion
of the Prism Graph: Enumeration by Congruence Class via Cyclic Words"* (`arXiv:2601.03488`).
Standard Lean axioms only.

## Main declarations

- **Rigidity**: `rigidity_of_dominion_eq_one`.
- **Small prisms ($n \in \{3, 4, 5, 8\}$)**: `dominationNumber_prismGraph_{four,five,eight}`,
  `prism{3,4,5,8}MdsList`, `card_prism{3,4,5,8}MdsList`, `prism{3,4,5,8}_mds_list`,
  `minDomWordEquivThree`, `dominion_prismGraph_{three,four,five,eight}`.
- **$L_3$ vs. $\Pr_3$**: `algebraicConnectivity_eq_of_rayleigh_and_eig`, `ladder3MdsList`,
  `card_ladder3MdsList`, `dominationNumber_ladderGraph_three`, `ladderGraph_three_dominatingSets`,
  `dominion_ladderGraph_three`, all `eta`/`flexibilityBase`/`dominionDensity`/
  `algebraicConnectivity`/`sfi`/`minDomOverlap`/`rri`/`maxDomLoad`/`ldi` evaluations for
  `ladderGraph 3` and `prismGraph 3`, and `ladder_three_vs_prism_three`.

## Source correspondence

- `dominion_prismGraph_{three,four,five,eight}`: Prop. `\label{prop:exceptional}`,
  Table `\label{tab:small-cases}`.
- `prism{3,4,5,8}_mds_list`: Appendix `\label{app:prism-lists}`.
- `rigidity_of_dominion_eq_one` and $L_3$ vs. $\Pr_3$: Section `\label{subsec:small-cases}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_03488

open SimpleGraph

/-! ### 1. General Rigidity and Small-Graph Enumeration Helpers -/

section Helpers

/-- Any nonempty finite graph with $\zeta(G) = 1$ exhibits complete rigidity across all
normalized flexibility and composite robustness invariants. -/
theorem rigidity_of_dominion_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (h : dominion G = 1) :
    eta G = 0 ∧ flexibilityBase G = 1 ∧ minDomOverlap G = 1 ∧ rri G = 0 ∧
      maxDomLoad G = 1 ∧ ldi G = 1 ∧ sfi G = 0 := by
  have hmax : maxDomLoad G = 1 :=
    le_antisymm ((maxDomLoad_le_dominion G).trans_eq h) (one_le_maxDomLoad G)
  refine ⟨eta_eq_zero_of_dominion_eq_one h, flexibilityBase_eq_one_of_dominion_eq_one h,
    minDomOverlap_eq_one_of_dominion_eq_one h, rri_eq_zero_of_dominion_eq_one h, hmax, ?_, ?_⟩
  · rw [ldi_def, h, hmax]
    norm_num
  · rw [sfi_def, eta_eq_zero_of_dominion_eq_one h, mul_zero]

private lemma distinctMinDomPairs_def' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distinctMinDomPairs G = by
      classical
      let M := G.dominatingSetsOfCard G.dominationNumber
      exact (M ×ˢ M).filter fun p ↦ p.1 ≠ p.2 := rfl

private lemma minDomOverlap_def' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minDomOverlap G = by
      classical
      exact if h : (distinctMinDomPairs G).Nonempty then
        (((distinctMinDomPairs G).inf' h fun p ↦ (p.1 ∩ p.2).card : ℕ) : ℝ) /
          (G.dominationNumber : ℝ)
      else 1 := rfl

private lemma maxDomLoad_def' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxDomLoad G = by
      classical
      exact Finset.univ.sup fun v : V ↦
        ((G.dominatingSetsOfCard G.dominationNumber).filter fun S ↦ v ∈ S).card := rfl

private lemma minDomOverlap_eq_zero_of_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S T : Finset V} (hS : S ∈ G.dominatingSetsOfCard G.dominationNumber)
    (hT : T ∈ G.dominatingSetsOfCard G.dominationNumber) (hST : S ≠ T) (hdisj : Disjoint S T) :
    minDomOverlap G = 0 := by
  classical
  have hp : (S, T) ∈ distinctMinDomPairs G := by
    rw [distinctMinDomPairs_def']
    dsimp only
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hS, hT⟩, hST⟩
  have hne : (distinctMinDomPairs G).Nonempty := ⟨(S, T), hp⟩
  have hinf : (distinctMinDomPairs G).inf' hne (fun p ↦ (p.1 ∩ p.2).card) = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc
      (distinctMinDomPairs G).inf' hne (fun p ↦ (p.1 ∩ p.2).card) ≤ (S ∩ T).card :=
        Finset.inf'_le (fun p ↦ (p.1 ∩ p.2).card) hp
      _ = 0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
  rw [minDomOverlap_def']
  split_ifs
  simp [hinf]

private lemma maxDomLoad_eq_of_dominatingSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Finset V)}
    (hF : G.dominatingSetsOfCard G.dominationNumber = F) (m : ℕ)
    (hm : Finset.univ.sup (fun v : V ↦ (F.filter fun S ↦ v ∈ S).card) = m) :
    maxDomLoad G = m := by
  classical
  rw [maxDomLoad_def']
  rw [hF]
  convert hm

end Helpers

/-! ### 2. Explicit Small-Prism Verifications ($n \in \{3, 4, 5, 8\}$) -/

section SmallPrisms

/-- Domination number of $G_4 = C_4 \square P_2$: $\gamma(G_4) = 2$. -/
theorem dominationNumber_prismGraph_four : (prismGraph 4).dominationNumber = 2 := by
  simpa using dominationNumber_prismGraph_mod_zero (k := 1) le_rfl

/-- Domination number of $G_5 = C_5 \square P_2$: $\gamma(G_5) = 3$. -/
theorem dominationNumber_prismGraph_five : (prismGraph 5).dominationNumber = 3 := by
  simpa using dominationNumber_prismGraph_mod_one (k := 1) le_rfl

/-- Domination number of $G_8 = C_8 \square P_2$: $\gamma(G_8) = 4$. -/
theorem dominationNumber_prismGraph_eight : (prismGraph 8).dominationNumber = 4 := by
  simpa using dominationNumber_prismGraph_mod_zero (k := 2) (by decide)

/-- The nine explicit minimum dominating sets `{b_i, t_j}` of $G_3 = C_3 \square P_2$. -/
@[expose] def prism3MdsList : Finset (Finset (Fin 3 × Fin 2)) :=
  { {(0, 1), (0, 0)}, {(0, 1), (1, 0)}, {(0, 1), (2, 0)}, {(1, 1), (0, 0)}, {(1, 1), (1, 0)},
    {(1, 1), (2, 0)}, {(2, 1), (0, 0)}, {(2, 1), (1, 0)}, {(2, 1), (2, 0)} }

lemma prism3MdsList_def :
    prism3MdsList =
      { {(0, 1), (0, 0)}, {(0, 1), (1, 0)}, {(0, 1), (2, 0)}, {(1, 1), (0, 0)}, {(1, 1), (1, 0)},
        {(1, 1), (2, 0)}, {(2, 1), (0, 0)}, {(2, 1), (1, 0)}, {(2, 1), (2, 0)} } := rfl

/-- Cardinality of the explicit minimum dominating set list for $G_3$. -/
theorem card_prism3MdsList : prism3MdsList.card = 9 := by decide

/-- Complete list of the nine minimum dominating sets of $G_3$. -/
theorem prism3_mds_list : (prismGraph 3).dominatingSetsOfCard 2 = prism3MdsList := by
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · rw [mem_dominatingSetsOfCard] at hS
    obtain ⟨⟨i₁, r₁⟩, ⟨i₂, r₂⟩, hne, rfl⟩ := Finset.card_eq_two.mp hS.2
    fin_cases r₁ <;> fin_cases r₂
    · fin_cases i₁ <;> fin_cases i₂ <;>
        first | exact absurd rfl hne | exact absurd hS.1 (by decide)
    · rw [Finset.pair_comm]; fin_cases i₁ <;> fin_cases i₂ <;> simp [prism3MdsList]
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [prism3MdsList]
    · fin_cases i₁ <;> fin_cases i₂ <;>
        first | exact absurd rfl hne | exact absurd hS.1 (by decide)
  · simp only [prism3MdsList, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [mem_dominatingSetsOfCard]; decide

private def prism3PairWord (p : Fin 3 × Fin 3) : Fin 3 → ColLetter :=
  fun k ↦ ColLetter.ofBits (decide (k = p.2)) (decide (k = p.1))

private def wordToPrism3Pair (w : Fin 3 → ColLetter) : Fin 3 × Fin 3 :=
  (if (w 0).botBit then 0 else if (w 1).botBit then 1 else 2,
   if (w 0).topBit then 0 else if (w 1).topBit then 1 else 2)

private lemma prism3PairWord_wordToPrism3Pair :
    ∀ w : Fin 3 → ColLetter, IsDomWord w → wordWeight w = 2 →
      prism3PairWord (wordToPrism3Pair w) = w := by decide

private lemma isMinDomWord_prism3PairWord (p : Fin 3 × Fin 3) :
    IsMinDomWord (prism3PairWord p) := by
  rcases p with ⟨i, j⟩
  rw [isMinDomWord_iff, dominationNumber_prismGraph_three]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit bijection between minimum dominating words of $G_3$ and `Fin 3 × Fin 3`. -/
def minDomWordEquivThree :
    {w : Fin 3 → ColLetter // IsMinDomWord w} ≃ Fin 3 × Fin 3 where
  toFun w := wordToPrism3Pair w.1
  invFun p := ⟨prism3PairWord p, isMinDomWord_prism3PairWord p⟩
  left_inv w := Subtype.ext (prism3PairWord_wordToPrism3Pair w.1 w.2.1
    (w.2.2.trans dominationNumber_prismGraph_three))
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

/-- Exceptional dominion of $G_3 = C_3 \square P_2$: $\zeta(G_3) = 9$. -/
theorem dominion_prismGraph_three : dominion (prismGraph 3) = 9 := by
  rw [dominion_prismGraph_eq_card_isMinDomWord (by decide),
    Fintype.card_congr minDomWordEquivThree, Fintype.card_prod, Fintype.card_fin]

private lemma prism_mod_zero_mds_list {k : ℕ} (hk : 1 ≤ k)
    {L : Finset (Finset (Fin (4 * k) × Fin 2))}
    (h1 : ∀ r : Fin 4, wordFinsetEquiv (4 * k) (wordShift r.val (altMod0Word k)) ∈ L)
    (h2 : ∀ S ∈ L,
      ∃ r : Fin 4, S = wordFinsetEquiv (4 * k) (wordShift r.val (altMod0Word k))) :
    (prismGraph (4 * k)).dominatingSetsOfCard (2 * k) = L := by
  have hn : 3 ≤ 4 * k := by omega
  rw [congrArg (prismGraph (4 * k)).dominatingSetsOfCard
    (dominationNumber_prismGraph_mod_zero hk).symm]
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨r, hr⟩ := classification_mod_zero hk
      ((minDomWordEquivMinDomSet hn).symm ⟨S, hS⟩).2
    have hSw : S = wordFinsetEquiv (4 * k) (wordShift r.val (altMod0Word k)) := by
      rw [← hr]
      exact (congrArg Subtype.val ((minDomWordEquivMinDomSet hn).apply_symm_apply ⟨S, hS⟩)).symm
    rw [hSw]; exact h1 r
  · obtain ⟨r, rfl⟩ := h2 S hS
    exact (minDomWordEquivMinDomSet hn ((minDomWordEquivModZero hk).symm r)).2

/-- The four explicit minimum dominating sets of $G_4 = C_4 \square P_2$. -/
@[expose] def prism4MdsList : Finset (Finset (Fin 4 × Fin 2)) :=
  { {(0, 1), (2, 0)}, {(1, 1), (3, 0)}, {(2, 1), (0, 0)}, {(3, 1), (1, 0)} }

lemma prism4MdsList_def : prism4MdsList =
    { {(0, 1), (2, 0)}, {(1, 1), (3, 0)}, {(2, 1), (0, 0)}, {(3, 1), (1, 0)} } := rfl

/-- Cardinality of the explicit minimum dominating set list for $G_4$. -/
theorem card_prism4MdsList : prism4MdsList.card = 4 := by decide

/-- Complete list of the four minimum dominating sets of $G_4$. -/
theorem prism4_mds_list : (prismGraph 4).dominatingSetsOfCard 2 = prism4MdsList :=
  prism_mod_zero_mds_list (k := 1) le_rfl (fun r ↦ by fin_cases r <;> decide) fun S hS ↦ by
    simp only [prism4MdsList, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    exacts [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩]

/-- Exact dominion of $G_4 = C_4 \square P_2$: $\zeta(G_4) = 4$. -/
theorem dominion_prismGraph_four : dominion (prismGraph 4) = 4 :=
  dominion_prismGraph_mod_zero (k := 1) le_rfl

/-- The ten explicit minimum dominating sets of $G_5 = C_5 \square P_2$. -/
@[expose] def prism5MdsList : Finset (Finset (Fin 5 × Fin 2)) :=
  { {(0, 1), (1, 1), (3, 0)}, {(0, 1), (4, 1), (2, 0)}, {(0, 1), (2, 0), (3, 0)},
    {(1, 1), (2, 1), (4, 0)}, {(1, 1), (3, 0), (4, 0)}, {(2, 1), (3, 1), (0, 0)},
    {(2, 1), (0, 0), (4, 0)}, {(3, 1), (4, 1), (1, 0)}, {(3, 1), (0, 0), (1, 0)},
    {(4, 1), (1, 0), (2, 0)} }

lemma prism5MdsList_def :
    prism5MdsList =
      { {(0, 1), (1, 1), (3, 0)}, {(0, 1), (4, 1), (2, 0)}, {(0, 1), (2, 0), (3, 0)},
        {(1, 1), (2, 1), (4, 0)}, {(1, 1), (3, 0), (4, 0)}, {(2, 1), (3, 1), (0, 0)},
        {(2, 1), (0, 0), (4, 0)}, {(3, 1), (4, 1), (1, 0)}, {(3, 1), (0, 0), (1, 0)},
        {(4, 1), (1, 0), (2, 0)} } := rfl

/-- Cardinality of the explicit minimum dominating set list for $G_5$. -/
theorem card_prism5MdsList : prism5MdsList.card = 10 := by decide

private def w5A : Fin 5 → ColLetter := oddMod1Word 1

private def w5B : Fin 5 → ColLetter := wordRowSwap (oddMod1Word 1)

private lemma isMinDomWord_wordShift_w5A (r : Fin 5) : IsMinDomWord (wordShift r.val w5A) :=
  (isMinDomWord_wordShift_iff r.val w5A).mpr
    ⟨isDomWord_oddMod1Word 1,
      (wordWeight_oddMod1Word 1).trans dominationNumber_prismGraph_five.symm⟩

private lemma isMinDomWord_wordShift_w5B (r : Fin 5) : IsMinDomWord (wordShift r.val w5B) :=
  (isMinDomWord_wordShift_iff r.val w5B).mpr
    ⟨(isDomWord_wordRowSwap_iff _).mpr (isDomWord_oddMod1Word 1),
      ((wordWeight_wordRowSwap _).trans (wordWeight_oddMod1Word 1)).trans
        dominationNumber_prismGraph_five.symm⟩

private lemma wordShift_five_mod (k : ℕ) (w : Fin 5 → ColLetter) :
    wordShift k w = wordShift (k % 5) w := by
  ext i
  simp only [wordShift_apply, colAddNat_def]
  exact congrArg w (by ext; dsimp; omega)

private lemma eq_of_fin5_vals {u v : Fin 5 → ColLetter}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma weight_eq_one_of_ne_C_ne_D {c : ColLetter} (hC : c ≠ .C) (hD : c ≠ .D) :
    c.weight = 1 := by
  cases c <;> first | exact absurd rfl hC | exact absurd rfl hD | rfl

private lemma classification_five_zero_C {w : Fin 5 → ColLetter} (hw : IsMinDomWord w)
    (hw0 : w 0 = .C) :
    ∃ r : Fin 5, w = wordShift r.val w5A ∨ w = wordShift r.val w5B := by
  have hnoD : ∀ i : Fin 5, w i ≠ .D := no_D_of_isMinDomWord (by decide) (by decide) hw
  have hwt : wordWeight w = 3 := hw.2.trans dominationNumber_prismGraph_five
  have hw1 : w 1 ≠ .C :=
    fun h1 ↦ hnoD (colPred 0) (cc_forces_D_of_isDomWord hw.1 (i := 0) hw0 h1).1
  have hw4 : w 4 ≠ .C := by
    intro h4
    have h0' : w (colSucc 4) = .C := by rw [show colSucc (4 : Fin 5) = 0 by decide]; exact hw0
    exact hnoD (colPred 4) (cc_forces_D_of_isDomWord hw.1 (i := 4) h4 h0').1
  have h23 : w 2 = .C ∨ w 3 = .C := by
    by_contra h; push Not at h
    have h0w : (w 0).weight = 0 := by simp [hw0]
    have hsum : wordWeight w = 4 := by
      simp [wordWeight_def, Fin.sum_univ_five, h0w,
        weight_eq_one_of_ne_C_ne_D hw1 (hnoD 1), weight_eq_one_of_ne_C_ne_D h.1 (hnoD 2),
        weight_eq_one_of_ne_C_ne_D h.2 (hnoD 3), weight_eq_one_of_ne_C_ne_D hw4 (hnoD 4)]
    omega
  have hc0 := c_forces_comp_of_isDomWord hw.1 (i := 0) hw0 ⟨hnoD _, hnoD _⟩
  rw [show colPred (0 : Fin 5) = 4 by decide, show colSucc (0 : Fin 5) = 1 by decide] at hc0
  rcases h23 with h2 | h3
  · have hc2 := c_forces_comp_of_isDomWord hw.1 (i := 2) h2 ⟨hnoD _, hnoD _⟩
    rw [show colPred (2 : Fin 5) = 1 by decide, show colSucc (2 : Fin 5) = 3 by decide] at hc2
    rcases hc0 with ⟨h4A, h1B⟩ | ⟨h4B, h1A⟩ <;> rcases hc2 with ⟨h1A', h3B⟩ | ⟨h1B', h3A⟩
    · exact absurd (h1B.symm.trans h1A') (by decide)
    · exact ⟨2, Or.inl (eq_of_fin5_vals (hw0.trans (by decide)) (h1B.trans (by decide))
        (h2.trans (by decide)) (h3A.trans (by decide)) (h4A.trans (by decide)))⟩
    · exact ⟨2, Or.inr (eq_of_fin5_vals (hw0.trans (by decide)) (h1A.trans (by decide))
        (h2.trans (by decide)) (h3B.trans (by decide)) (h4B.trans (by decide)))⟩
    · exact absurd (h1A.symm.trans h1B') (by decide)
  · have hc3 := c_forces_comp_of_isDomWord hw.1 (i := 3) h3 ⟨hnoD _, hnoD _⟩
    rw [show colPred (3 : Fin 5) = 2 by decide, show colSucc (3 : Fin 5) = 4 by decide] at hc3
    rcases hc0 with ⟨h4A, h1B⟩ | ⟨h4B, h1A⟩ <;> rcases hc3 with ⟨h2A, h4B'⟩ | ⟨h2B, h4A'⟩
    · exact absurd (h4A.symm.trans h4B') (by decide)
    · exact ⟨4, Or.inr (eq_of_fin5_vals (hw0.trans (by decide)) (h1B.trans (by decide))
        (h2B.trans (by decide)) (h3.trans (by decide)) (h4A.trans (by decide)))⟩
    · exact ⟨4, Or.inl (eq_of_fin5_vals (hw0.trans (by decide)) (h1A.trans (by decide))
        (h2A.trans (by decide)) (h3.trans (by decide)) (h4B.trans (by decide)))⟩
    · exact absurd (h4B.symm.trans h4A') (by decide)

private lemma classification_five {w : Fin 5 → ColLetter} (hw : IsMinDomWord w) :
    ∃ r : Fin 5, w = wordShift r.val w5A ∨ w = wordShift r.val w5B := by
  have hnoD : ∀ i : Fin 5, w i ≠ .D := no_D_of_isMinDomWord (by decide) (by decide) hw
  have hwt : wordWeight w = 3 := hw.2.trans dominationNumber_prismGraph_five
  have hexC : ∃ i : Fin 5, w i = .C := by
    by_contra h; push Not at h
    have hsum : wordWeight w = 5 := by
      simp [wordWeight_def, Fin.sum_univ_five,
        weight_eq_one_of_ne_C_ne_D (h 0) (hnoD 0), weight_eq_one_of_ne_C_ne_D (h 1) (hnoD 1),
        weight_eq_one_of_ne_C_ne_D (h 2) (hnoD 2), weight_eq_one_of_ne_C_ne_D (h 3) (hnoD 3),
        weight_eq_one_of_ne_C_ne_D (h 4) (hnoD 4)]
    omega
  obtain ⟨i₀, hi₀⟩ := hexC
  let w' := wordShift i₀.val w
  have hw' : IsMinDomWord w' := (isMinDomWord_wordShift_iff i₀.val w).mpr hw
  have hw'0 : w' 0 = .C := by
    have h0 : colAddNat (0 : Fin 5) i₀.val = i₀ := by
      ext; simp [val_colAddNat, Nat.mod_eq_of_lt i₀.isLt]
    simp only [w', wordShift_apply, h0, hi₀]
  obtain ⟨r', hr'⟩ := classification_five_zero_C hw' hw'0
  have hback : w = wordShift (5 - i₀.val % 5) w' := ((wordShiftEquiv 5 i₀.val).left_inv w).symm
  refine ⟨⟨(r'.val + (5 - i₀.val % 5)) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rcases hr' with hA | hB
  · left; rw [hback, hA, wordShift_add, wordShift_five_mod]
  · right; rw [hback, hB, wordShift_add, wordShift_five_mod]

/-- Complete list of the ten minimum dominating sets of $G_5$. -/
theorem prism5_mds_list : (prismGraph 5).dominatingSetsOfCard 3 = prism5MdsList := by
  rw [congrArg (prismGraph 5).dominatingSetsOfCard dominationNumber_prismGraph_five.symm]
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨r, hr⟩ := classification_five
      ((minDomWordEquivMinDomSet (n := 5) (by decide)).symm ⟨S, hS⟩).2
    have hSw : S = wordFinsetEquiv 5 _ :=
      (congrArg Subtype.val
        ((minDomWordEquivMinDomSet (n := 5) (by decide)).apply_symm_apply ⟨S, hS⟩)).symm
    rw [hSw]
    rcases hr with hA | hB
    · rw [hA]; fin_cases r <;> decide
    · rw [hB]; fin_cases r <;> decide
  · simp only [prism5MdsList, Finset.mem_insert, Finset.mem_singleton] at hS
    have hex : ∃ r : Fin 5, S = wordFinsetEquiv 5 (wordShift r.val w5A) ∨
        S = wordFinsetEquiv 5 (wordShift r.val w5B) := by
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, Or.inr (by decide)⟩, ⟨1, Or.inr (by decide)⟩, ⟨3, Or.inl (by decide)⟩,
        ⟨4, Or.inr (by decide)⟩, ⟨2, Or.inl (by decide)⟩, ⟨3, Or.inr (by decide)⟩,
        ⟨1, Or.inl (by decide)⟩, ⟨2, Or.inr (by decide)⟩, ⟨0, Or.inl (by decide)⟩,
        ⟨4, Or.inl (by decide)⟩]
    obtain ⟨r, rfl | rfl⟩ := hex
    · exact (minDomWordEquivMinDomSet (n := 5) (by decide) ⟨_, isMinDomWord_wordShift_w5A r⟩).2
    · exact (minDomWordEquivMinDomSet (n := 5) (by decide) ⟨_, isMinDomWord_wordShift_w5B r⟩).2

/-- Exact dominion of $G_5 = C_5 \square P_2$: $\zeta(G_5) = 10$. -/
theorem dominion_prismGraph_five : dominion (prismGraph 5) = 10 := by
  rw [dominion_def, SimpleGraph.dominationCount_def, dominationNumber_prismGraph_five,
    prism5_mds_list]
  decide

/-- The four explicit minimum dominating sets of $G_8 = C_8 \square P_2$. -/
@[expose] def prism8MdsList : Finset (Finset (Fin 8 × Fin 2)) :=
  { {(0, 1), (4, 1), (2, 0), (6, 0)}, {(1, 1), (5, 1), (3, 0), (7, 0)},
    {(2, 1), (6, 1), (0, 0), (4, 0)}, {(3, 1), (7, 1), (1, 0), (5, 0)} }

lemma prism8MdsList_def : prism8MdsList =
    { {(0, 1), (4, 1), (2, 0), (6, 0)}, {(1, 1), (5, 1), (3, 0), (7, 0)},
      {(2, 1), (6, 1), (0, 0), (4, 0)}, {(3, 1), (7, 1), (1, 0), (5, 0)} } := rfl

/-- Cardinality of the explicit minimum dominating set list for $G_8$. -/
theorem card_prism8MdsList : prism8MdsList.card = 4 := by decide

/-- Complete list of the four minimum dominating sets of $G_8$. -/
theorem prism8_mds_list : (prismGraph 8).dominatingSetsOfCard 4 = prism8MdsList :=
  prism_mod_zero_mds_list (k := 2) (by decide) (fun r ↦ by fin_cases r <;> decide) fun S hS ↦ by
    simp only [prism8MdsList, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    exacts [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩]

/-- Exact dominion of $G_8 = C_8 \square P_2$: $\zeta(G_8) = 4$. -/
theorem dominion_prismGraph_eight : dominion (prismGraph 8) = 4 :=
  dominion_prismGraph_mod_zero (k := 2) (by decide)

end SmallPrisms

/-! ### 3. Ladder $L_3 = P_3 \square P_2$ vs. Prism $\Pr_3 = C_3 \square P_2$ Comparison -/

section LadderVsPrism

/-- Exact algebraic connectivity from a mean-zero Rayleigh lower bound and an attained nonzero
mean-zero Rayleigh quotient. -/
theorem algebraicConnectivity_eq_of_rayleigh_and_eig {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ)
    (hlower : ∀ u : V → ℝ, ∑ x : V, u x = 0 →
      μ * ∑ x : V, u x ^ 2 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        if G.Adj x y then (u x - u y) ^ 2 else 0)
    (u₀ : V → ℝ) (hu₀_ne : u₀ ≠ 0) (hu₀_sum : ∑ x : V, u₀ x = 0)
    (hu₀_ray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      (if G.Adj x y then (u₀ x - u₀ y) ^ 2 else 0) = μ * ∑ x : V, u₀ x ^ 2) :
    G.algebraicConnectivity = μ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu₀_ne
    have hpos : 0 < ∑ x : V, u₀ x ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    have hle := algebraicConnectivity_mul_sum_sq_le G hu₀_sum
    rw [hu₀_ray] at hle
    exact le_of_mul_le_mul_right hle hpos
  · obtain ⟨u, hu1, hu0, heq⟩ := (isLeast_algebraicConnectivity G).1
    have hge := hlower u hu0
    rw [hu1, mul_one, ← heq] at hge
    exact hge

/-- The three minimum dominating sets of the ladder graph $L_3 = P_3 \square P_2$. -/
@[expose] def ladder3MdsList : Finset (Finset (Fin 3 × Fin 2)) :=
  { {(0, 0), (2, 1)}, {(0, 1), (2, 0)}, {(1, 0), (1, 1)} }

lemma ladder3MdsList_def : ladder3MdsList =
    { {(0, 0), (2, 1)}, {(0, 1), (2, 0)}, {(1, 0), (1, 1)} } := rfl

/-- Cardinality of the explicit minimum dominating set list for $L_3$. -/
theorem card_ladder3MdsList : ladder3MdsList.card = 3 := by decide

/-- Domination number of $L_3 = P_3 \square P_2$: $\gamma(L_3) = 2$. -/
theorem dominationNumber_ladderGraph_three : (ladderGraph 3).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (ladderGraph 3).IsDominatingSet
        (({(1, 0), (1, 1)} : Finset (Fin 3 × Fin 2)) : Set (Fin 3 × Fin 2)) := by decide
    exact ((ladderGraph 3).dominationNumber_le_of_isDominatingSet hdom).trans (by decide)
  · obtain ⟨S, hS, hcard⟩ := (ladderGraph 3).exists_isDominatingSet_card_eq_dominationNumber
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with h0 | h1
    · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
      subst hempty; simp [isDominatingSet_empty_iff] at hS
    · obtain ⟨⟨i, j⟩, rfl⟩ := Finset.card_eq_one.mp h1
      have hS' : (ladderGraph 3).IsDominatingSet
          (({(i, j)} : Finset (Fin 3 × Fin 2)) : Set (Fin 3 × Fin 2)) := by simpa using hS
      fin_cases i <;> fin_cases j <;> exact absurd hS' (by decide)

/-- Complete list of the three minimum dominating sets of $L_3 = P_3 \square P_2$. -/
theorem ladderGraph_three_dominatingSets :
    (ladderGraph 3).dominatingSetsOfCard 2 = ladder3MdsList := by
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · rw [mem_dominatingSetsOfCard] at hS
    obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, rfl⟩ := Finset.card_eq_two.mp hS.2
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      first
      | exact absurd rfl hne
      | exact (by simp only [ladder3MdsList, Finset.mem_insert, Finset.mem_singleton]; decide)
      | exact absurd hS.1 (by decide)
  · simp only [ladder3MdsList, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl <;>
      · rw [mem_dominatingSetsOfCard]; decide

/-- Dominion of $L_3 = P_3 \square P_2$: $\zeta(L_3) = 3$. -/
theorem dominion_ladderGraph_three : dominion (ladderGraph 3) = 3 := by
  rw [dominion_def, SimpleGraph.dominationCount_def, dominationNumber_ladderGraph_three,
    ladderGraph_three_dominatingSets]; decide

/-- Logarithmic normalized flexibility of $L_3$: $\eta(L_3) = (\log_2 3) / 2$. -/
theorem eta_ladderGraph_three : eta (ladderGraph 3) = Real.logb 2 3 / 2 := by
  rw [eta_def, dominion_ladderGraph_three, dominationNumber_ladderGraph_three]; norm_num

/-- Multiplicative flexibility base of $L_3$: $\mathcal{E}(L_3) = \sqrt{3}$. -/
theorem flexibilityBase_ladderGraph_three : flexibilityBase (ladderGraph 3) = Real.sqrt 3 := by
  rw [flexibilityBase_def, dominion_ladderGraph_three, dominationNumber_ladderGraph_three,
    Real.sqrt_eq_rpow]; norm_num

/-- Dominion density of $L_3$: $\rho(L_3) = 1 / 2$. -/
theorem dominionDensity_ladderGraph_three : dominionDensity (ladderGraph 3) = 1 / 2 := by
  rw [dominionDensity_def, dominion_ladderGraph_three]; simp; norm_num

private lemma sum_fin3_prod_fin2 (f : Fin 3 × Fin 2 → ℝ) :
    ∑ v : Fin 3 × Fin 2, f v =
      f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) + f (2, 0) + f (2, 1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc]

private lemma ladder3_quad_form (u : Fin 3 × Fin 2 → ℝ) :
    (1 / 2 : ℝ) * ∑ v : Fin 3 × Fin 2, ∑ w : Fin 3 × Fin 2,
      (if (ladderGraph 3).Adj v w then (u v - u w) ^ 2 else 0) =
    (u (0, 0) - u (1, 0)) ^ 2 + (u (1, 0) - u (2, 0)) ^ 2 +
      (u (0, 1) - u (1, 1)) ^ 2 + (u (1, 1) - u (2, 1)) ^ 2 +
      (u (0, 0) - u (0, 1)) ^ 2 + (u (1, 0) - u (1, 1)) ^ 2 +
      (u (2, 0) - u (2, 1)) ^ 2 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    ladderGraph_adj, SimpleGraph.pathGraph_adj]
  norm_num; ring

/-- Algebraic connectivity of $L_3 = P_3 \square P_2$: $\lambda_2(L_3) = 1$. -/
theorem algebraicConnectivity_ladderGraph_three : (ladderGraph 3).algebraicConnectivity = 1 := by
  let u₀ : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else if p.1 = 2 then -1 else 0
  refine algebraicConnectivity_eq_of_rayleigh_and_eig (ladderGraph 3) 1 ?_ u₀ ?_ ?_ ?_
  · intro u hu
    rw [ladder3_quad_form u, sum_fin3_prod_fin2 (fun v ↦ u v ^ 2), one_mul]
    rw [sum_fin3_prod_fin2] at hu
    set a := u (0, 0); set b := u (0, 1); set c := u (1, 0)
    set d := u (1, 1); set e := u (2, 0); set f := u (2, 1)
    let sos : ℝ := (3 / 2 : ℝ) * (c + d) ^ 2 + (1 / 2 : ℝ) * (a - b - c + d) ^ 2 +
      (1 / 2 : ℝ) * (c - d - e + f) ^ 2 + (1 / 2 : ℝ) * (a - b) ^ 2 +
      (1 / 2 : ℝ) * (c - d) ^ 2 + (1 / 2 : ℝ) * (e - f) ^ 2
    have hnn : 0 ≤ sos := by dsimp only [sos]; positivity
    have hid : ((a - c) ^ 2 + (c - e) ^ 2 + (b - d) ^ 2 + (d - f) ^ 2 +
        (a - b) ^ 2 + (c - d) ^ 2 + (e - f) ^ 2) -
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        (c + d) * (a + b + c + d + e + f) = sos := by dsimp only [sos]; ring
    rw [hu, mul_zero, add_zero] at hid; linarith
  · intro h0; have := congr_fun h0 (0, 0); simp [u₀] at this
  · simp [u₀, Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num
  · rw [ladder3_quad_form u₀]; simp [u₀, Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num

/-- Spectral flexibility index of $L_3$: $\mathrm{SFI}(L_3) = (\log_2 3) / 2$. -/
theorem sfi_ladderGraph_three : sfi (ladderGraph 3) = Real.logb 2 3 / 2 := by
  rw [sfi_def, algebraicConnectivity_ladderGraph_three, eta_ladderGraph_three, one_mul]

/-- Minimum normalized overlap of $L_3$: $\omega(L_3) = 0$. -/
theorem minDomOverlap_ladderGraph_three : minDomOverlap (ladderGraph 3) = 0 := by
  have hL : (ladderGraph 3).dominatingSetsOfCard (ladderGraph 3).dominationNumber =
      ladder3MdsList := by rw [dominationNumber_ladderGraph_three, ladderGraph_three_dominatingSets]
  exact minDomOverlap_eq_zero_of_disjoint (S := {(0, 0), (2, 1)}) (T := {(0, 1), (2, 0)})
    (hL ▸ by simp [ladder3MdsList]) (hL ▸ by simp [ladder3MdsList]) (by decide) (by decide)

/-- Reconfiguration resilience index of $L_3$: $\mathrm{RRI}(L_3) = \sqrt{3}$. -/
theorem rri_ladderGraph_three : rri (ladderGraph 3) = Real.sqrt 3 := by
  rw [rri_def, minDomOverlap_ladderGraph_three, flexibilityBase_ladderGraph_three]; ring

/-- Maximum dominion load of $L_3$: $\tau(L_3) = 1$. -/
theorem maxDomLoad_ladderGraph_three : maxDomLoad (ladderGraph 3) = 1 :=
  maxDomLoad_eq_of_dominatingSets
    (by rw [dominationNumber_ladderGraph_three, ladderGraph_three_dominatingSets]) 1 (by decide)

/-- Load-distributed dominion index of $L_3$: $\mathrm{LDI}(L_3) = 3$. -/
theorem ldi_ladderGraph_three : ldi (ladderGraph 3) = 3 := by
  rw [ldi_def, dominion_ladderGraph_three, maxDomLoad_ladderGraph_three]; norm_num

/-- Logarithmic normalized flexibility of $\Pr_3$: $\eta(\Pr_3) = (\log_2 9) / 2$. -/
theorem eta_prismGraph_three : eta (prismGraph 3) = Real.logb 2 9 / 2 := by
  rw [eta_def, dominion_prismGraph_three, dominationNumber_prismGraph_three]; norm_num

/-- Simplified logarithmic normalized flexibility of $\Pr_3$: $\eta(\Pr_3) = \log_2 3$. -/
theorem eta_prismGraph_three_eq_logb_three : eta (prismGraph 3) = Real.logb 2 3 := by
  rw [eta_prismGraph_three, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.logb_pow]
  push_cast; ring

/-- Multiplicative flexibility base of $\Pr_3$: $\mathcal{E}(\Pr_3) = 3$. -/
theorem flexibilityBase_prismGraph_three : flexibilityBase (prismGraph 3) = 3 := by
  rw [flexibilityBase_def, dominion_prismGraph_three, dominationNumber_prismGraph_three]; norm_num

/-- Dominion density of $\Pr_3$: $\rho(\Pr_3) = 3 / 2$. -/
theorem dominionDensity_prismGraph_three : dominionDensity (prismGraph 3) = 3 / 2 := by
  rw [dominionDensity_def, dominion_prismGraph_three]; simp; norm_num

private lemma prism3_quad_form (u : Fin 3 × Fin 2 → ℝ) :
    (1 / 2 : ℝ) * ∑ v : Fin 3 × Fin 2, ∑ w : Fin 3 × Fin 2,
      (if (prismGraph 3).Adj v w then (u v - u w) ^ 2 else 0) =
    (u (0, 0) - u (1, 0)) ^ 2 + (u (1, 0) - u (2, 0)) ^ 2 +
      (u (2, 0) - u (0, 0)) ^ 2 + (u (0, 1) - u (1, 1)) ^ 2 +
      (u (1, 1) - u (2, 1)) ^ 2 + (u (2, 1) - u (0, 1)) ^ 2 +
      (u (0, 0) - u (0, 1)) ^ 2 + (u (1, 0) - u (1, 1)) ^ 2 +
      (u (2, 0) - u (2, 1)) ^ 2 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    prismGraph_adj, cycleGraph_adj_iff_colSucc_or_colPred (n := 3) (by decide),
    Fin.ext_iff, val_colSucc, val_colPred]
  norm_num; ring

/-- Algebraic connectivity of $\Pr_3 = C_3 \square P_2$: $\lambda_2(\Pr_3) = 2$. -/
theorem algebraicConnectivity_prismGraph_three : (prismGraph 3).algebraicConnectivity = 2 := by
  let u₀ : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else -1
  refine algebraicConnectivity_eq_of_rayleigh_and_eig (prismGraph 3) 2 ?_ u₀ ?_ ?_ ?_
  · intro u hu
    rw [prism3_quad_form u, sum_fin3_prod_fin2 (fun v ↦ u v ^ 2)]
    rw [sum_fin3_prod_fin2] at hu
    set a := u (0, 0); set b := u (0, 1); set c := u (1, 0)
    set d := u (1, 1); set e := u (2, 0); set f := u (2, 1)
    let sos : ℝ := (1 / 2 : ℝ) * (a + b) ^ 2 + (1 / 2 : ℝ) * (c + d) ^ 2 +
      (1 / 2 : ℝ) * (e + f) ^ 2 + (1 / 2 : ℝ) * (a - b - c + d) ^ 2 +
      (1 / 2 : ℝ) * (c - d - e + f) ^ 2 + (1 / 2 : ℝ) * (e - f - a + b) ^ 2
    have hnn : 0 ≤ sos := by dsimp only [sos]; positivity
    have hid : ((a - c) ^ 2 + (c - e) ^ 2 + (e - a) ^ 2 + (b - d) ^ 2 + (d - f) ^ 2 +
        (f - b) ^ 2 + (a - b) ^ 2 + (c - d) ^ 2 + (e - f) ^ 2) -
        2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        (1 / 2 : ℝ) * (a + b + c + d + e + f) ^ 2 = sos := by dsimp only [sos]; ring
    rw [hu] at hid; norm_num at hid; linarith
  · intro h0; have := congr_fun h0 (0, 0); simp [u₀] at this
  · simp [u₀, Fintype.sum_prod_type]
  · rw [prism3_quad_form u₀]; simp [u₀]; norm_num

/-- Spectral flexibility index of $\Pr_3$: $\mathrm{SFI}(\Pr_3) = 2 \cdot ((\log_2 9) / 2)$. -/
theorem sfi_prismGraph_three : sfi (prismGraph 3) = 2 * (Real.logb 2 9 / 2) := by
  rw [sfi_def, algebraicConnectivity_prismGraph_three, eta_prismGraph_three]

/-- Minimum normalized overlap of $\Pr_3$: $\omega(\Pr_3) = 0$. -/
theorem minDomOverlap_prismGraph_three : minDomOverlap (prismGraph 3) = 0 := by
  have hL : (prismGraph 3).dominatingSetsOfCard (prismGraph 3).dominationNumber =
      prism3MdsList := by rw [dominationNumber_prismGraph_three, prism3_mds_list]
  exact minDomOverlap_eq_zero_of_disjoint (S := {(0, 1), (0, 0)}) (T := {(1, 1), (1, 0)})
    (hL ▸ by simp [prism3MdsList]) (hL ▸ by simp [prism3MdsList]) (by decide) (by decide)

/-- Reconfiguration resilience index of $\Pr_3$: $\mathrm{RRI}(\Pr_3) = 3$. -/
theorem rri_prismGraph_three : rri (prismGraph 3) = 3 := by
  rw [rri_def, minDomOverlap_prismGraph_three, flexibilityBase_prismGraph_three]; ring

/-- Maximum dominion load of $\Pr_3$: $\tau(\Pr_3) = 3$. -/
theorem maxDomLoad_prismGraph_three : maxDomLoad (prismGraph 3) = 3 :=
  maxDomLoad_eq_of_dominatingSets
    (by rw [dominationNumber_prismGraph_three, prism3_mds_list]) 3 (by decide)

/-- Load-distributed dominion index of $\Pr_3$: $\mathrm{LDI}(\Pr_3) = 3$. -/
theorem ldi_prismGraph_three : ldi (prismGraph 3) = 3 := by
  rw [ldi_def, dominion_prismGraph_three, maxDomLoad_prismGraph_three]; norm_num

/-- Strict separation of dominion, normalized flexibility, spectral connectivity, and resilience
between $L_3 = P_3 \square P_2$ and $\Pr_3 = C_3 \square P_2$ at equal domination number `2`. -/
theorem ladder_three_vs_prism_three :
    (ladderGraph 3).dominationNumber = (prismGraph 3).dominationNumber ∧
      dominion (ladderGraph 3) < dominion (prismGraph 3) ∧
      eta (ladderGraph 3) < eta (prismGraph 3) ∧
      flexibilityBase (ladderGraph 3) < flexibilityBase (prismGraph 3) ∧
      dominionDensity (ladderGraph 3) < dominionDensity (prismGraph 3) ∧
      (ladderGraph 3).algebraicConnectivity < (prismGraph 3).algebraicConnectivity ∧
      sfi (ladderGraph 3) < sfi (prismGraph 3) ∧
      rri (ladderGraph 3) < rri (prismGraph 3) := by
  have hlog : Real.logb 2 3 < Real.logb 2 9 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [dominationNumber_ladderGraph_three, dominationNumber_prismGraph_three,
    dominion_ladderGraph_three, dominion_prismGraph_three, eta_ladderGraph_three,
    eta_prismGraph_three, flexibilityBase_ladderGraph_three, flexibilityBase_prismGraph_three,
    dominionDensity_ladderGraph_three, dominionDensity_prismGraph_three,
    algebraicConnectivity_ladderGraph_three, algebraicConnectivity_prismGraph_three,
    sfi_ladderGraph_three, sfi_prismGraph_three, rri_ladderGraph_three, rri_prismGraph_three]
  exact ⟨rfl, by norm_num, by linarith, hsqrt, by norm_num, by norm_num, by linarith, hsqrt⟩

end LadderVsPrism

end Papers.arxiv_2601_03488
