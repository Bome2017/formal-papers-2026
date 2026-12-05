module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18740.CertificateBridge
public import Papers.arxiv_2610_18740.Preliminaries
public import Papers.arxiv_2610_18740.RunnerUpOpening
public import Papers.arxiv_2610_18740.WeightBounds

/-!
# Main Theorems (Section 1) for Selection of 16 and 17 Elements

Formalizes Section 1 (`\label{thm:main7}`, `\label{thm:main8}`, `\label{thm:main17}`, and the
resulting entries of Tables 1 and 2) of Jonathan Cremer, *Selecting the 7th Smallest of 16 Elements
Takes Exactly 28 Comparisons* (`arXiv:2610.18740v1`), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. `Papers.arxiv_2610_18740.thm_main7`: $V_7(16) = V_{10}(16) = 28$, combining the unconditional
   certificate upper bound `selectionComplexity_16_7_le_28` and order symmetry with the published
   Dörrer et al. (SEA 2025, LIPIcs 338, Table 3) lower bound $28 \le V_7(16)$ taken as an explicit
   hypothesis.
2. `Papers.arxiv_2610_18740.thm_main8`: $V_8(16) = V_9(16) \le 29$, hence
   $V_8(16) \in \{28, 29\}$, combining `selectionComplexity_16_8_le_29`,
   `Order.selectionComplexity_symm`, `transfer_lemma_left`, and the published Dörrer et al.
   (SEA 2025) lower bound $27 \le V_8(15)$ taken as an explicit hypothesis.
3. `Papers.arxiv_2610_18740.thm_main17`: $V_5(17) = V_{13}(17) = 27$, and $V_6(17) \le 29$,
   $V_7(17) \le 30$, $V_8(17) \le 31$, $V_9(17) \le 31$ (together with their dual rank upper
   bounds in `thm_main17_duals`), combining the unconditional certificate upper bounds in
   `CertificateBridge` with `transfer_lemma_left` and the published Dörrer et al. (SEA 2025) lower
   bound $26 \le V_5(16)$ taken as an explicit hypothesis.
4. `Papers.arxiv_2610_18740.table_row16_bounds` and
   `Papers.arxiv_2610_18740.table_row17_bounds`: combined verified ranges matching Tables 1 and 2
   of Section 1 given the three published Dörrer et al. (SEA 2025) lower bounds as hypotheses.

## Axiom boundary

Every theorem in this module and across the entire formalization is verified strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external or custom
axioms. Matching the source paper's stated boundary (Section 1: *"Our contribution to all three
theorems is the upper bounds ... we use [the published Dörrer et al. lower bounds] without
rederiving [them]"*), the three published Dörrer et al. (SEA 2025, LIPIcs 338, Table 3) lower
bounds $28 \le V_7(16)$, $27 \le V_8(15)$, and $26 \le V_5(16)$ are taken as explicit hypotheses.

## Main declarations

- `Papers.arxiv_2610_18740.thm_main7`
- `Papers.arxiv_2610_18740.thm_main8`
- `Papers.arxiv_2610_18740.thm_main17`
- `Papers.arxiv_2610_18740.thm_main17_duals`
- `Papers.arxiv_2610_18740.table_row16_bounds`
- `Papers.arxiv_2610_18740.table_row17_bounds`

## Source correspondence

`selection-7-of-16.tex` (`arXiv:2610.18740v1`, Section 1, lines
88--143: Theorems 1--3 `\label{thm:main7}`, `\label{thm:main8}`, `\label{thm:main17}`, and Tables
1--2 `\label{tab:row16}`, `\label{tab:row17}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_18740

open Order

/-- **Theorem 1** (`\label{thm:main7}`): given the published Dörrer et al. (SEA 2025, Table 3)
lower bound $28 \le V_7(16)$, selecting the 7th (equivalently 10th) smallest of 16 distinct
elements takes exactly 28 pairwise comparisons in the worst case:
$V_7(16) = V_{10}(16) = 28$. -/
theorem thm_main7 (h16_7 : 28 ≤ selectionComplexity 16 7) :
    selectionComplexity 16 7 = 28 ∧ selectionComplexity 16 10 = 28 := by
  have h7 : selectionComplexity 16 7 = 28 := le_antisymm selectionComplexity_16_7_le_28 h16_7
  have h10 : selectionComplexity 16 10 = 28 := by
    rw [selectionComplexity_symm (n := 16) (i := 10) (by omega) (by omega)]
    exact h7
  exact ⟨h7, h10⟩

/-- **Theorem 2** (`\label{thm:main8}`): given the published Dörrer et al. (SEA 2025) lower bound
$27 \le V_8(15)$, selecting the 8th (equivalently 9th) smallest of 16 distinct elements takes at
most 29 pairwise comparisons and at least 28 comparisons (via the transfer lemma), so
$V_8(16) = V_9(16) \in \{28, 29\}$. -/
theorem thm_main8 (h15_8 : 27 ≤ selectionComplexity 15 8) :
    selectionComplexity 16 8 = selectionComplexity 16 9 ∧
      selectionComplexity 16 8 ≤ 29 ∧
      28 ≤ selectionComplexity 16 8 ∧
      (selectionComplexity 16 8 = 28 ∨ selectionComplexity 16 8 = 29) := by
  have hsymm : selectionComplexity 16 8 = selectionComplexity 16 9 := by
    rw [selectionComplexity_symm (n := 16) (i := 8) (by omega) (by omega)]
  have hle : selectionComplexity 16 8 ≤ 29 := selectionComplexity_16_8_le_29
  have hlb : 28 ≤ selectionComplexity 16 8 := by
    have htr : selectionComplexity 15 8 + 1 ≤ selectionComplexity 16 8 :=
      transfer_lemma_left (n := 15) (i := 8) (by omega) (by omega)
    omega
  exact ⟨hsymm, hle, hlb, by omega⟩

/-- **Theorem 3** (`\label{thm:main17}`): given the published Dörrer et al. (SEA 2025) lower bound
$26 \le V_5(16)$, for 17 distinct elements we have $V_5(17) = V_{13}(17) = 27$, and
$V_6(17) \le 29$, $V_7(17) \le 30$, $V_8(17) \le 31$, $V_9(17) \le 31$. -/
theorem thm_main17 (h16_5 : 26 ≤ selectionComplexity 16 5) :
    (selectionComplexity 17 5 = 27 ∧ selectionComplexity 17 13 = 27) ∧
      selectionComplexity 17 6 ≤ 29 ∧
      selectionComplexity 17 7 ≤ 30 ∧
      selectionComplexity 17 8 ≤ 31 ∧
      selectionComplexity 17 9 ≤ 31 := by
  have h5_lb : 27 ≤ selectionComplexity 17 5 := by
    have htr : selectionComplexity 16 5 + 1 ≤ selectionComplexity 17 5 :=
      transfer_lemma_left (n := 16) (i := 5) (by omega) (by omega)
    omega
  have h5 : selectionComplexity 17 5 = 27 := le_antisymm selectionComplexity_17_5_le_27 h5_lb
  have h13 : selectionComplexity 17 13 = 27 := by
    rw [selectionComplexity_symm (n := 17) (i := 13) (by omega) (by omega)]
    exact h5
  exact ⟨⟨h5, h13⟩, selectionComplexity_17_6_le_29, selectionComplexity_17_7_le_30,
    selectionComplexity_17_8_le_31, selectionComplexity_17_9_le_31⟩

/-- **Theorem 3 (dual ranks)** (`\label{thm:main17}`): order-dual counterparts of Theorem 3 on 17
elements: given $26 \le V_5(16)$, we have $V_{13}(17) = 27$, $V_{12}(17) \le 29$,
$V_{11}(17) \le 30$, and $V_{10}(17) \le 31$. -/
theorem thm_main17_duals (h16_5 : 26 ≤ selectionComplexity 16 5) :
    selectionComplexity 17 13 = 27 ∧
      selectionComplexity 17 12 ≤ 29 ∧
      selectionComplexity 17 11 ≤ 30 ∧
      selectionComplexity 17 10 ≤ 31 :=
  ⟨(thm_main17 h16_5).1.2, selectionComplexity_17_12_le_29, selectionComplexity_17_11_le_30,
    selectionComplexity_17_10_le_31⟩

private lemma fgWeight_discrete_two_ge {n : ℕ} (hn : 2 ≤ n) :
    n * 2 ^ (n - 2) ≤ fgWeight (discretePartialOrder (Fin n)) 2 := by
  classical
  let E := discretePartialOrder (Fin n)
  let S := {L : Set (Fin n) | IsSizedDownSet E 1 L}.toFinite.toFinset
  have hmem : ∀ k : Fin n, ({k} : Set (Fin n)) ∈ S := fun k ↦
    (Set.Finite.mem_toFinset _).mpr
      ⟨fun _ _ h _ ↦ (discretePartialOrder_le_iff.mp h) ▸ ‹_›, Set.ncard_singleton k⟩
  have hb : ∀ k : Fin n, bVal E ({k} : Set (Fin n)) = n - 2 := fun k ↦ by
    have hset : {x : Fin n | @Minimal (Fin n) E.toLE (· ∈ ({k} : Set (Fin n))ᶜ) x} =
        ({k} : Set (Fin n))ᶜ := by
      ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun y _ hyx ↦ ?_⟩⟩
      exact hyx.symm
    have hc := Set.ncard_add_ncard_compl ({k} : Set (Fin n))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    rw [bVal_def, hset]; omega
  rw [fgWeight_def, show 2 - 1 = 1 from rfl]
  have hsub : (Finset.univ : Finset (Fin n)).image (fun k : Fin n ↦ ({k} : Set (Fin n))) ⊆ S := by
    intro L hL; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hL; exact hmem k
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun L ↦ 2 ^ bVal E L) hsub
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_image (fun a _ b _ h ↦ Set.singleton_injective h)] at hsum
  have hval : (∑ k : Fin n, 2 ^ bVal E ({k} : Set (Fin n))) = n * 2 ^ (n - 2) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hb k], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul]
  exact hval ▸ hsum

private lemma fgWeight_discrete_three_ge {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 2) * 2 ^ (n - 3) ≤ fgWeight (discretePartialOrder (Fin n)) 3 := by
  classical
  let E := discretePartialOrder (Fin n)
  let S := {L : Set (Fin n) | IsSizedDownSet E 2 L}.toFinite.toFinset
  let P2 : Finset (Finset (Fin n)) := Finset.powersetCard 2 Finset.univ
  have hmem : ∀ s ∈ P2, (s : Set (Fin n)) ∈ S := fun s hs ↦
    (Set.Finite.mem_toFinset _).mpr
      ⟨fun _ _ h _ ↦ (discretePartialOrder_le_iff.mp h) ▸ ‹_›, by
        rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp hs).2]⟩
  have hb : ∀ s ∈ P2, bVal E (s : Set (Fin n)) = n - 3 := fun s hs ↦ by
    have hset : {x : Fin n | @Minimal (Fin n) E.toLE (· ∈ (s : Set (Fin n))ᶜ) x} =
        (s : Set (Fin n))ᶜ := by
      ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun y _ hyx ↦ ?_⟩⟩
      exact hyx.symm
    have hc := Set.ncard_add_ncard_compl (s : Set (Fin n))
    rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp hs).2,
      Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    rw [bVal_def, hset]; omega
  rw [fgWeight_def, show 3 - 1 = 2 from rfl]
  have hsub : P2.image (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ⊆ S := by
    intro L hL; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL; exact hmem s hs
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun L ↦ 2 ^ bVal E L) hsub
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_image (fun a _ b _ h ↦ Finset.coe_inj.mp h)] at hsum
  have hval : (∑ s ∈ P2, 2 ^ bVal E (s : Set (Fin n))) = (n.choose 2) * 2 ^ (n - 3) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hb s hs], Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  exact hval ▸ hsum

private lemma selectionComplexity_two_exact {n : ℕ} (hn : 2 ≤ n) :
    n - 2 + Nat.clog 2 n ≤ selectionComplexity n 2 ∧
      selectionComplexity n 2 ≤ n - 2 + Nat.clog 2 n := by
  have hub : selectionComplexity n 2 ≤ n - 2 + Nat.clog 2 n := by
    simpa using selectionComplexity_le_hadianSobel (n := n) (i := 2) (by omega) hn
  have hcomb := cor_combined (discretePartialOrder (Fin n)) (i := 2) (by omega) (by simpa using hn)
  have hfg := Nat.clog_mono_right 2 (fgWeight_discrete_two_ge hn)
  have hclog : (n - 2) + Nat.clog 2 n ≤ Nat.clog 2 (n * 2 ^ (n - 2)) := by
    by_contra! hlt
    have hpow := (Nat.clog_le_iff_le_pow one_lt_two).mp (Nat.le_sub_one_of_lt hlt)
    have hc_pos := Nat.clog_pos one_lt_two hn
    have hlt_n : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra! hle_n
      have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle_n
      omega
    have hmul : 2 ^ (n - 2) * 2 ^ (Nat.clog 2 n - 1) < 2 ^ (n - 2) * n :=
      Nat.mul_lt_mul_of_pos_left hlt_n (pow_pos (by omega) _)
    have hsplit : 2 ^ ((n - 2) + Nat.clog 2 n - 1) =
        2 ^ (n - 2) * 2 ^ (Nat.clog 2 n - 1) := by
      rw [show (n - 2) + Nat.clog 2 n - 1 = (n - 2) + (Nat.clog 2 n - 1) by omega, pow_add]
    have hle_lt : 2 ^ (Nat.clog 2 (n * 2 ^ (n - 2))) ≤ 2 ^ ((n - 2) + Nat.clog 2 n - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcomm : 2 ^ (n - 2) * n = n * 2 ^ (n - 2) := Nat.mul_comm _ _
    omega
  have hlb : (n - 2) + Nat.clog 2 n ≤ selectionComplexity n 2 := by
    have hle := hclog.trans (hfg.trans hcomb.2.2.1)
    have hfin := hle.trans hcomb.1
    simpa [selectionComplexity_def] using hfin
  exact ⟨hlb, hub⟩

/-- Verified selection-complexity entries from Table 1 (`\label{tab:row16}`) for $n = 16$:
given the three published Dörrer et al. (SEA 2025) lower bounds $26 \le V_5(16)$,
$28 \le V_7(16)$, and $27 \le V_8(15)$, establishes exact values for ranks $1, 2, 7$ (with duals)
and $28 \le V_8(16) = V_9(16) \le 29$, plus $V_3(16) \le 21$, $V_4(16) \le 24$, and
$26 \le V_5(16) \le 27$. -/
theorem table_row16_bounds
    (h16_5 : 26 ≤ selectionComplexity 16 5)
    (h16_7 : 28 ≤ selectionComplexity 16 7)
    (h15_8 : 27 ≤ selectionComplexity 15 8) :
    selectionComplexity 16 1 = 15 ∧
      selectionComplexity 16 2 = 18 ∧
      selectionComplexity 16 3 ≤ 21 ∧
      selectionComplexity 16 4 ≤ 24 ∧
      (26 ≤ selectionComplexity 16 5 ∧ selectionComplexity 16 5 ≤ 27) ∧
      selectionComplexity 16 7 = 28 ∧
      (28 ≤ selectionComplexity 16 8 ∧ selectionComplexity 16 8 ≤ 29) ∧
      (28 ≤ selectionComplexity 16 9 ∧ selectionComplexity 16 9 ≤ 29) ∧
      selectionComplexity 16 10 = 28 := by
  have h1 : selectionComplexity 16 1 = 15 := selectionComplexity_one (by omega)
  have h2 : selectionComplexity 16 2 = 18 := by
    obtain ⟨hlb, hub⟩ := selectionComplexity_two_exact (n := 16) (by omega)
    have hc : Nat.clog 2 16 = 4 := by decide
    rw [hc] at hlb hub; omega
  have h3 : selectionComplexity 16 3 ≤ 21 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 16) (i := 3) (by omega) (by omega)
    have hc : Nat.clog 2 (16 + 2 - 3) = 4 := by decide
    rw [hc] at hhs; omega
  have h4 : selectionComplexity 16 4 ≤ 24 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 16) (i := 4) (by omega) (by omega)
    have hc : Nat.clog 2 (16 + 2 - 4) = 4 := by decide
    rw [hc] at hhs; omega
  have h5_ub : selectionComplexity 16 5 ≤ 27 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 16) (i := 5) (by omega) (by omega)
    have hc : Nat.clog 2 (16 + 2 - 5) = 4 := by decide
    rw [hc] at hhs; omega
  have h7 := thm_main7 h16_7
  have h8 := thm_main8 h15_8
  exact ⟨h1, h2, h3, h4, ⟨h16_5, h5_ub⟩, h7.1,
    ⟨h8.2.2.1, h8.2.1⟩, ⟨h8.1 ▸ h8.2.2.1, h8.1 ▸ h8.2.1⟩, h7.2⟩

/-- Verified selection-complexity entries from Table 2 (`\label{tab:row17}`) for $n = 17$:
given the three published Dörrer et al. (SEA 2025) lower bounds $26 \le V_5(16)$,
$28 \le V_7(16)$, and $27 \le V_8(15)$, establishes exact values $V_1(17) = 16$, $V_2(17) = 20$,
$V_3(17) = 22$, $V_5(17) = V_{13}(17) = 27$, upper bound $V_4(17) \le 25$, and ranges
$27 \le V_6(17) \le 29$, $29 \le V_7(17) \le 30$, $29 \le V_8(17) \le 31$,
$29 \le V_9(17) \le 31$ deduced via the transfer lemma. -/
theorem table_row17_bounds
    (h16_5 : 26 ≤ selectionComplexity 16 5)
    (h16_7 : 28 ≤ selectionComplexity 16 7)
    (h15_8 : 27 ≤ selectionComplexity 15 8) :
    selectionComplexity 17 1 = 16 ∧
      selectionComplexity 17 2 = 20 ∧
      selectionComplexity 17 3 = 22 ∧
      selectionComplexity 17 4 ≤ 25 ∧
      selectionComplexity 17 5 = 27 ∧
      (27 ≤ selectionComplexity 17 6 ∧ selectionComplexity 17 6 ≤ 29) ∧
      (29 ≤ selectionComplexity 17 7 ∧ selectionComplexity 17 7 ≤ 30) ∧
      (29 ≤ selectionComplexity 17 8 ∧ selectionComplexity 17 8 ≤ 31) ∧
      (29 ≤ selectionComplexity 17 9 ∧ selectionComplexity 17 9 ≤ 31) := by
  have h1 : selectionComplexity 17 1 = 16 := selectionComplexity_one (by omega)
  have h2 : selectionComplexity 17 2 = 20 := by
    obtain ⟨hlb, hub⟩ := selectionComplexity_two_exact (n := 17) (by omega)
    have hc : Nat.clog 2 17 = 5 := by decide
    rw [hc] at hlb hub; omega
  have h3_ub : selectionComplexity 17 3 ≤ 22 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 17) (i := 3) (by omega) (by omega)
    have hc : Nat.clog 2 (17 + 2 - 3) = 4 := by decide
    rw [hc] at hhs; omega
  have h3_lb : 22 ≤ selectionComplexity 17 3 := by
    have hcomb := cor_combined (discretePartialOrder (Fin 17)) (i := 3) (by omega) (by simp)
    have hfg := Nat.clog_mono_right 2 (fgWeight_discrete_three_ge (n := 17) (by omega))
    have h22 : 22 ≤ Nat.clog 2 (Nat.choose 17 2 * 2 ^ (17 - 3)) := by decide
    have hle := h22.trans (hfg.trans hcomb.2.2.1)
    have hfin := hle.trans hcomb.1
    simpa [selectionComplexity_def] using hfin
  have h3 : selectionComplexity 17 3 = 22 := le_antisymm h3_ub h3_lb
  have h4 : selectionComplexity 17 4 ≤ 25 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 17) (i := 4) (by omega) (by omega)
    have hc : Nat.clog 2 (17 + 2 - 4) = 4 := by decide
    rw [hc] at hhs; omega
  have h6_lb : 27 ≤ selectionComplexity 17 6 := by
    have htr : selectionComplexity 16 5 + 1 ≤ selectionComplexity 17 6 :=
      transfer_lemma_right (n := 16) (i := 5) (by omega) (by omega)
    omega
  have h7_lb : 29 ≤ selectionComplexity 17 7 := by
    have htr : selectionComplexity 16 7 + 1 ≤ selectionComplexity 17 7 :=
      transfer_lemma_left (n := 16) (i := 7) (by omega) (by omega)
    omega
  have h8_lb : 29 ≤ selectionComplexity 17 8 := by
    have htr : selectionComplexity 16 7 + 1 ≤ selectionComplexity 17 8 :=
      transfer_lemma_right (n := 16) (i := 7) (by omega) (by omega)
    omega
  have h9_lb : 29 ≤ selectionComplexity 17 9 := by
    have htr : selectionComplexity 16 9 + 1 ≤ selectionComplexity 17 9 :=
      transfer_lemma_left (n := 16) (i := 9) (by omega) (by omega)
    have h8 := thm_main8 h15_8
    have h16_8 := h8.2.2.1
    have h16_9 : 28 ≤ selectionComplexity 16 9 := h8.1 ▸ h16_8
    omega
  have h17 := thm_main17 h16_5
  exact ⟨h1, h2, h3, h4, h17.1.1, ⟨h6_lb, h17.2.1⟩, ⟨h7_lb, h17.2.2.1⟩,
    ⟨h8_lb, h17.2.2.2.1⟩, ⟨h9_lb, h17.2.2.2.2⟩⟩

end Papers.arxiv_2610_18740
