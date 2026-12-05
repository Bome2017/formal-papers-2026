module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
public import Papers.arxiv_2603_05007.GeneralBounds
public import Papers.arxiv_2603_05007.SquareGrid
public import Papers.arxiv_2603_05007.SquareGridS3Base
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (Part 2): The $G_{3, 5}$ Lemma and Theorem 10 ($s = 3$, $2n / 15$ Bound)

This module completes the formalization of Section 4.3 (`Square with s=3`) from Duchêne,
Gledel, and Stojaković (`arXiv:2603.05007v1`) on the canonical planar square grid `squareGridGame`,
building on Theorem 8 in
`Papers.arxiv_2603_05007.SquareGridS3Base`:

- **$G_{3, 5}$ Lemma**:
  - `lem_G35_breakerFirst`: `2 ≤ (squareGridGame 3 5).scoreBreakerFirst 3`, proved via the exact
    symmetry-reduced case analysis on Breaker's opening move ($b_0$ off the middle column, $x_3$,
    and $y_3$) and pairing witnesses (`G_3_5-new.pdf`, `G_3_5_move1-new.pdf`,
    `G_3_5_move2-new.pdf`).
  - `lem_G35`: `2 ≤ (squareGridGame 3 5).score 3`.
- **Theorem 10**:
  - `thm_SCsquares_eq_3`: disjoint $(R / 3) \times (C / 5)$ tiling by shifted $3 \times 5$
    subgrids via `PositionalGame.le_scoreBreakerFirst_of_disjoint_subgames`, giving
    $2 n \le 15 \cdot \mathrm{scoreBreakerFirst}(G_{R, C}, 3) + 6 R + 2 C$,
    $2 n \le 15 \cdot \mathrm{SC}(G_{R, C}, 3) + 6 R + 2 C$, and the dual $s = 2$ bound
    $15 \cdot \mathrm{SC}(G_{R, C}, 2) \le 13 n + 6 R + 2 C$.
  - `thm_SCsquares_eq_3_asymptotic`: for every $\varepsilon > 0$ and sufficiently large $R, C$,
    $(2 / 15 - \varepsilon) n \le \mathrm{SC}(G_{R, C}, 3)$ and
    $\mathrm{SC}(G_{R, C}, 2) \le (13 / 15 + \varepsilon) n$.

## Main declarations

- `Papers.arxiv_2603_05007.lem_G35_breakerFirst`
- `Papers.arxiv_2603_05007.lem_G35`
- `Papers.arxiv_2603_05007.thm_SCsquares_eq_3`
- `Papers.arxiv_2603_05007.thm_SCsquares_eq_3_asymptotic`

## Source correspondence

- `main_journal.tex`, Section 4.3 (`Square with s=3`, lines
  532–585): the $G_{3, 5}$ Lemma (`figures/G_3_5-new.pdf`, `figures/G_3_5_move1-new.pdf`,
  `figures/G_3_5_move2-new.pdf`) and Theorem 10.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### Part 2: The $G_{3, 5}$ Lemma (`lem:G35`) -/

private lemma le_breakerScoreFrom_of_disjoint_pairs {V : Type*} [DecidableEq V]
    (G : PositionalGame V) (s c : ℕ) :
    ∀ (k : ℕ) (rem M : Finset V) (Q : Finset (Finset V)),
      rem.card = k →
      (∀ q ∈ Q, q ⊆ rem) →
      (∀ q ∈ Q, q.card = 2) →
      (Q : Set (Finset V)).PairwiseDisjoint id →
      (∀ M' : Finset V, M ⊆ M' → (∀ q ∈ Q, (q ∩ M').Nonempty) → c ≤ G.terminalScore s M') →
      c ≤ G.breakerScoreFrom s rem M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem M Q hk hQSub hQCard hQDisj hTerm
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hStep : ∀ m ∈ rem.erase b, (∀ q ∈ Q, b ∈ q → m ∈ q) →
          c ≤ G.breakerScoreFrom s ((rem.erase b).erase m) (insert m M) := by
        intro m hm hHitM
        let Q' := Q.filter (fun q ↦ b ∉ q ∧ m ∉ q)
        have hQ'Sub : ∀ q ∈ Q', q ⊆ (rem.erase b).erase m := fun q hq x hx ↦ by
          obtain ⟨hqQ, hbq, hmq⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_erase.mpr ⟨fun hxm ↦ hmq (hxm ▸ hx),
            Finset.mem_erase.mpr ⟨fun hxb ↦ hbq (hxb ▸ hx), hQSub q hqQ hx⟩⟩
        have hQ'Card : ∀ q ∈ Q', q.card = 2 := fun q hq ↦ hQCard q (Finset.mem_filter.mp hq).1
        have hQ'Disj : (Q' : Set (Finset V)).PairwiseDisjoint id :=
          hQDisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hTerm' : ∀ M' : Finset V, insert m M ⊆ M' → (∀ q ∈ Q', (q ∩ M').Nonempty) →
            c ≤ G.terminalScore s M' := fun M' hMM' hQM' ↦ by
          refine hTerm M' ((Finset.subset_insert m M).trans hMM') fun q hq ↦ ?_
          by_cases hmq : m ∈ q
          · exact ⟨m, Finset.mem_inter.mpr ⟨hmq, hMM' (Finset.mem_insert_self m M)⟩⟩
          · by_cases hbq : b ∈ q
            · exact ⟨m, Finset.mem_inter.mpr ⟨hHitM q hq hbq, hMM' (Finset.mem_insert_self m M)⟩⟩
            · exact hQM' q (Finset.mem_filter.mpr ⟨hq, hbq, hmq⟩)
        have hCardLt : ((rem.erase b).erase m).card < k := by
          have h1 := Finset.card_erase_lt_of_mem hm
          have h2 := Finset.card_erase_lt_of_mem hb
          omega
        exact ih _ hCardLt ((rem.erase b).erase m) (insert m M) Q' rfl
          hQ'Sub hQ'Card hQ'Disj hTerm'
      by_cases hHit : ∃ q₀ ∈ Q, b ∈ q₀
      · obtain ⟨q₀, hq₀Q, hbq₀⟩ := hHit
        have hErPos : 0 < (q₀.erase b).card := by
          rw [Finset.card_erase_of_mem hbq₀, hQCard q₀ hq₀Q]; omega
        obtain ⟨m, hmEr⟩ := Finset.card_pos.mp hErPos
        obtain ⟨hmb, hmq₀⟩ := Finset.mem_erase.mp hmEr
        have hmIn : m ∈ rem.erase b := Finset.mem_erase.mpr ⟨hmb, hQSub q₀ hq₀Q hmq₀⟩
        refine (hStep m hmIn fun q hq hbq ↦ ?_).trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn M)
        have hEq : q = q₀ := by_contra fun hNe ↦
          Finset.disjoint_left.mp (hQDisj hq hq₀Q hNe) hbq hbq₀
        exact hEq ▸ hmq₀
      · push Not at hHit
        by_cases hneEr : (rem.erase b).Nonempty
        · obtain ⟨m, hmIn⟩ := hneEr
          exact (hStep m hmIn fun q hq hbq ↦ absurd hbq (hHit q hq)).trans
            (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn M)
        · have hEmptyEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
          rw [hEmptyEr, PositionalGame.makerScoreFrom_empty]
          refine hTerm M (Finset.Subset.refl _) fun q hq ↦ ?_
          exfalso
          have hSubSing : q ⊆ {b} := fun x hx ↦ by
            by_cases hxb : x = b
            · exact Finset.mem_singleton.mpr hxb
            · have hxEr : x ∈ rem.erase b := Finset.mem_erase.mpr ⟨hxb, hQSub q hq hx⟩
              rw [hEmptyEr] at hxEr
              exact absurd hxEr (Finset.notMem_empty x)
          have hLe1 := (Finset.card_le_card hSubSing).trans (Finset.card_singleton b).le
          have hC2 := hQCard q hq
          omega
    · have hEmp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hEmp, PositionalGame.breakerScoreFrom_empty]
      refine hTerm M (Finset.Subset.refl _) fun q hq ↦ ?_
      exfalso
      have hSubEmpty : q ⊆ ∅ := hEmp ▸ hQSub q hq
      have hC0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hSubEmpty)
      have hC2 := hQCard q hq
      omega

private lemma two_le_breakerScoreFrom_of_two_good {V : Type*} [DecidableEq V]
    {G : PositionalGame V} {rem M S₁ S₂ : Finset V}
    (hS₁ : S₁ ∈ G.winningSets) (hS₂ : S₂ ∈ G.winningSets) (hNe : S₁ ≠ S₂)
    (h1 : 3 ≤ (S₁ ∩ M).card) (h2 : 3 ≤ (S₂ ∩ M).card) :
    2 ≤ G.breakerScoreFrom 3 rem M := by
  refine le_breakerScoreFrom_of_disjoint_pairs G 3 2 rem.card rem M ∅ rfl
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) fun M' hMM' _ ↦ ?_
  have hSub : ({S₁, S₂} : Finset (Finset V)) ⊆ G.goodWinningSets 3 M' := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact PositionalGame.mem_goodWinningSets.mpr
        ⟨hS₁, h1.trans (Finset.card_le_card (Finset.inter_subset_inter_left hMM'))⟩
    · rw [Finset.mem_singleton.mp hS']
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨hS₂, h2.trans (Finset.card_le_card (Finset.inter_subset_inter_left hMM'))⟩
  simpa [PositionalGame.terminalScore_def, Finset.card_pair hNe] using Finset.card_le_card hSub

private lemma two_le_breakerScoreFrom_of_one_good_pair {V : Type*} [DecidableEq V]
    {G : PositionalGame V} {rem M S₁ S₂ S₃ : Finset V} {u v : V}
    (hS₁ : S₁ ∈ G.winningSets) (hS₂ : S₂ ∈ G.winningSets) (hS₃ : S₃ ∈ G.winningSets)
    (h12 : S₁ ≠ S₂) (h13 : S₁ ≠ S₃) (hu : u ∈ rem) (hv : v ∈ rem) (huv : u ≠ v)
    (h1 : 3 ≤ (S₁ ∩ M).card)
    (h2 : 3 ≤ (S₂ ∩ insert u M).card) (h3 : 3 ≤ (S₃ ∩ insert v M).card) :
    2 ≤ G.breakerScoreFrom 3 rem M := by
  refine le_breakerScoreFrom_of_disjoint_pairs G 3 2 rem.card rem M {{u, v}} rfl
    (fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rw [Finset.mem_singleton.mp hx']; exact hv)
    (fun q hq ↦ by rw [Finset.mem_singleton.mp hq, Finset.card_pair huv])
    (fun q hq r hr hne ↦ by
      rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hq),
        Finset.mem_singleton.mp (Finset.mem_coe.mp hr)] at hne
      exact absurd rfl hne) fun M' hMM' hQ ↦ ?_
  obtain ⟨w, hw⟩ := hQ {u, v} (Finset.mem_singleton_self _)
  obtain ⟨hwP, hwM'⟩ := Finset.mem_inter.mp hw
  have hG1 : S₁ ∈ G.goodWinningSets 3 M' := PositionalGame.mem_goodWinningSets.mpr
    ⟨hS₁, h1.trans (Finset.card_le_card (Finset.inter_subset_inter_left hMM'))⟩
  rcases Finset.mem_insert.mp hwP with rfl | hw'
  · have hIns : insert w M ⊆ M' := Finset.insert_subset_iff.mpr ⟨hwM', hMM'⟩
    have hG2 : S₂ ∈ G.goodWinningSets 3 M' := PositionalGame.mem_goodWinningSets.mpr
      ⟨hS₂, h2.trans (Finset.card_le_card (Finset.inter_subset_inter_left hIns))⟩
    have hSub : ({S₁, S₂} : Finset (Finset V)) ⊆ G.goodWinningSets 3 M' := fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact hG1
      · rw [Finset.mem_singleton.mp hS']; exact hG2
    simpa [PositionalGame.terminalScore_def, Finset.card_pair h12] using Finset.card_le_card hSub
  · rw [Finset.mem_singleton.mp hw'] at hwM'
    have hIns : insert v M ⊆ M' := Finset.insert_subset_iff.mpr ⟨hwM', hMM'⟩
    have hG3 : S₃ ∈ G.goodWinningSets 3 M' := PositionalGame.mem_goodWinningSets.mpr
      ⟨hS₃, h3.trans (Finset.card_le_card (Finset.inter_subset_inter_left hIns))⟩
    have hSub : ({S₁, S₃} : Finset (Finset V)) ⊆ G.goodWinningSets 3 M' := fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact hG1
      · rw [Finset.mem_singleton.mp hS']; exact hG3
    simpa [PositionalGame.terminalScore_def, Finset.card_pair h13] using Finset.card_le_card hSub

private lemma two_le_breakerScoreFrom_of_two_pairs {V : Type*} [DecidableEq V]
    {G : PositionalGame V} {rem M S₁a S₁b S₂a S₂b : Finset V} {u₁ v₁ u₂ v₂ : V}
    (hS₁a : S₁a ∈ G.winningSets) (hS₁b : S₁b ∈ G.winningSets)
    (hS₂a : S₂a ∈ G.winningSets) (hS₂b : S₂b ∈ G.winningSets)
    (h12aa : S₁a ≠ S₂a) (h12ab : S₁a ≠ S₂b) (h12ba : S₁b ≠ S₂a) (h12bb : S₁b ≠ S₂b)
    (hu₁ : u₁ ∈ rem) (hv₁ : v₁ ∈ rem) (hu₂ : u₂ ∈ rem) (hv₂ : v₂ ∈ rem)
    (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hDisj : Disjoint ({u₁, v₁} : Finset V) {u₂, v₂})
    (h1a : 3 ≤ (S₁a ∩ insert u₁ M).card) (h1b : 3 ≤ (S₁b ∩ insert v₁ M).card)
    (h2a : 3 ≤ (S₂a ∩ insert u₂ M).card) (h2b : 3 ≤ (S₂b ∩ insert v₂ M).card) :
    2 ≤ G.breakerScoreFrom 3 rem M := by
  refine le_breakerScoreFrom_of_disjoint_pairs G 3 2 rem.card rem M {{u₁, v₁}, {u₂, v₂}} rfl
    (fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu₁
        · rw [Finset.mem_singleton.mp hx']; exact hv₁
      · rw [Finset.mem_singleton.mp hq']; intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu₂
        · rw [Finset.mem_singleton.mp hx']; exact hv₂)
    (fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.card_pair huv₁
      · rw [Finset.mem_singleton.mp hq']; exact Finset.card_pair huv₂)
    (fun q hq r hr hne ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hr) with rfl | hr'
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hr']; exact hDisj
      · rw [Finset.mem_singleton.mp hq']; exact hDisj.symm
      · rw [Finset.mem_singleton.mp hq', Finset.mem_singleton.mp hr'] at hne; exact absurd rfl hne)
    fun M' hMM' hQ ↦ ?_
  obtain ⟨w₁, hw₁⟩ := hQ {u₁, v₁} (Finset.mem_insert_self _ _)
  obtain ⟨w₂, hw₂⟩ := hQ {u₂, v₂} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨hw₁P, hw₁M'⟩ := Finset.mem_inter.mp hw₁
  obtain ⟨hw₂P, hw₂M'⟩ := Finset.mem_inter.mp hw₂
  have hPick : ∀ {Sa Sb : Finset V} {u v w : V}, Sa ∈ G.winningSets → Sb ∈ G.winningSets →
      3 ≤ (Sa ∩ insert u M).card → 3 ≤ (Sb ∩ insert v M).card →
      w ∈ ({u, v} : Finset V) → w ∈ M' →
      ∃ S ∈ G.winningSets, (S = Sa ∨ S = Sb) ∧ S ∈ G.goodWinningSets 3 M' := by
    intro Sa Sb u v w hSa hSb ha hb hwP hwM'
    rcases Finset.mem_insert.mp hwP with rfl | hw'
    · exact ⟨Sa, hSa, Or.inl rfl, PositionalGame.mem_goodWinningSets.mpr ⟨hSa, ha.trans
        (Finset.card_le_card (Finset.inter_subset_inter_left
          (Finset.insert_subset_iff.mpr ⟨hwM', hMM'⟩)))⟩⟩
    · rw [Finset.mem_singleton.mp hw'] at hwM'
      exact ⟨Sb, hSb, Or.inr rfl, PositionalGame.mem_goodWinningSets.mpr ⟨hSb, hb.trans
        (Finset.card_le_card (Finset.inter_subset_inter_left
          (Finset.insert_subset_iff.mpr ⟨hwM', hMM'⟩)))⟩⟩
  obtain ⟨S₁, _, hS₁E, hG1⟩ := hPick hS₁a hS₁b h1a h1b hw₁P hw₁M'
  obtain ⟨S₂, _, hS₂E, hG2⟩ := hPick hS₂a hS₂b h2a h2b hw₂P hw₂M'
  have hNe : S₁ ≠ S₂ := by
    rcases hS₁E with rfl | rfl <;> rcases hS₂E with rfl | rfl <;> assumption
  have hSub : ({S₁, S₂} : Finset (Finset V)) ⊆ G.goodWinningSets 3 M' := fun S hS ↦ by
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact hG1
    · rw [Finset.mem_singleton.mp hS']; exact hG2
  simpa [PositionalGame.terminalScore_def, Finset.card_pair hNe] using Finset.card_le_card hSub

private lemma mem_g35_board {x y : ℤ} (hx0 : 0 ≤ x) (hx3 : x < 3) (hy0 : 0 ≤ y) (hy5 : y < 5) :
    (x, y) ∈ (squareGridGame 3 5).board := by
  change (x, y) ∈ squareGridBoard 3 5
  exact mem_squareGridBoard.mpr ⟨hx0, by omega, hy0, by omega⟩

private lemma unitSquare_mem_g35 {i j : ℕ} (hi : i < 2) (hj : j < 4) :
    unitSquare i j ∈ (squareGridGame 3 5).winningSets := by
  change unitSquare i j ∈ squareGridWinningSets 3 5
  exact mem_squareGridWinningSets.mpr ⟨i, by omega, j, by omega, rfl⟩

private lemma card_unitSquare_inter_ge_three {i j : ℤ} {a b c : ℤ × ℤ} {M : Finset (ℤ × ℤ)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ unitSquare i j) (hb : b ∈ unitSquare i j) (hc : c ∈ unitSquare i j)
    (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M) :
    3 ≤ (unitSquare i j ∩ M).card := by
  have hSub : ({a, b, c} : Finset (ℤ × ℤ)) ⊆ unitSquare i j ∩ M := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨ha, haM⟩
    · exact Finset.mem_inter.mpr ⟨hb, hbM⟩
    · exact Finset.mem_inter.mpr ⟨hc, hcM⟩
  have hCard : ({a, b, c} : Finset (ℤ × ℤ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  exact hCard ▸ Finset.card_le_card hSub

private lemma card_unitSquare_inter_insert_ge_three {i j : ℤ} {a b u : ℤ × ℤ}
    {M : Finset (ℤ × ℤ)} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (ha : a ∈ unitSquare i j) (hb : b ∈ unitSquare i j) (hu : u ∈ unitSquare i j)
    (haM : a ∈ M) (hbM : b ∈ M) :
    3 ≤ (unitSquare i j ∩ insert u M).card :=
  card_unitSquare_inter_ge_three hab hau hbu ha hb hu
    (Finset.mem_insert_of_mem haM) (Finset.mem_insert_of_mem hbM) (Finset.mem_insert_self u M)

private lemma g35_step_maker {rem M : Finset (ℤ × ℤ)} {m : ℤ × ℤ} (hm : m ∈ rem)
    (h : 2 ≤ (squareGridGame 3 5).breakerScoreFrom 3 (rem.erase m) (insert m M)) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 rem M :=
  h.trans ((squareGridGame 3 5).breakerScoreFrom_erase_insert_le_makerScoreFrom 3 hm M)

private lemma g35_step_breaker {rem M : Finset (ℤ × ℤ)} (hne : rem.Nonempty)
    (h : ∀ b ∈ rem, 2 ≤ (squareGridGame 3 5).makerScoreFrom 3 (rem.erase b) M) :
    2 ≤ (squareGridGame 3 5).breakerScoreFrom 3 rem M := by
  rw [(squareGridGame 3 5).breakerScoreFrom_of_nonempty 3 hne M]
  exact Finset.le_inf' hne _ h

private def g35FlipX : ℤ × ℤ ↪ ℤ × ℤ where
  toFun p := (2 - p.1, p.2)
  inj' _ _ h := by simp only [Prod.mk.injEq] at h; ext <;> omega

@[simp]
private lemma g35FlipX_apply (p : ℤ × ℤ) : g35FlipX p = (2 - p.1, p.2) := rfl

private def g35FlipY : ℤ × ℤ ↪ ℤ × ℤ where
  toFun p := (p.1, 4 - p.2)
  inj' _ _ h := by simp only [Prod.mk.injEq] at h; ext <;> omega

@[simp]
private lemma g35FlipY_apply (p : ℤ × ℤ) : g35FlipY p = (p.1, 4 - p.2) := rfl

private lemma g35FlipX_map_game : (squareGridGame 3 5).map g35FlipX = squareGridGame 3 5 := by
  apply PositionalGame.ext
  · ext ⟨x, y⟩
    change (x, y) ∈ (squareGridGame 3 5).board.map g35FlipX ↔ (x, y) ∈ squareGridBoard 3 5
    rw [show (squareGridGame 3 5).board = squareGridBoard 3 5 from rfl]
    simp only [Finset.mem_map, mem_squareGridBoard, g35FlipX_apply, Prod.exists, Prod.mk.injEq]
    exact ⟨by rintro ⟨a, b, ⟨ha0, ha3, hb0, hb5⟩, rfl, rfl⟩; omega,
      fun ⟨hx0, hx3, hy0, hy5⟩ ↦ ⟨2 - x, y, ⟨by omega, by omega, hy0, hy5⟩, by omega, rfl⟩⟩
  · have hSq : ∀ i j : ℤ, (unitSquare i j).map g35FlipX = unitSquare (1 - i) j := fun i j ↦ by
      ext ⟨x, y⟩
      simp only [Finset.mem_map, mem_unitSquare, g35FlipX_apply, Prod.exists, Prod.mk.injEq]
      refine ⟨by rintro ⟨a, b, h, rfl, rfl⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
        fun h ↦ ⟨2 - x, y, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, by omega, rfl⟩⟩
    ext e
    change e ∈ (squareGridGame 3 5).winningSets.map (PositionalGame.finsetEmb g35FlipX) ↔
      e ∈ squareGridWinningSets 3 5
    rw [show (squareGridGame 3 5).winningSets = squareGridWinningSets 3 5 from rfl]
    simp only [Finset.mem_map, PositionalGame.finsetEmb_apply, mem_squareGridWinningSets]
    constructor
    · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩
      exact ⟨1 - i, by omega, j, hj, by rw [hSq]; congr 1; omega⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨unitSquare (1 - i) j, ⟨1 - i, by omega, j, hj, by congr 1; omega⟩,
        by rw [hSq]; congr 1; omega⟩

private lemma g35FlipY_map_game : (squareGridGame 3 5).map g35FlipY = squareGridGame 3 5 := by
  apply PositionalGame.ext
  · ext ⟨x, y⟩
    change (x, y) ∈ (squareGridGame 3 5).board.map g35FlipY ↔ (x, y) ∈ squareGridBoard 3 5
    rw [show (squareGridGame 3 5).board = squareGridBoard 3 5 from rfl]
    simp only [Finset.mem_map, mem_squareGridBoard, g35FlipY_apply, Prod.exists, Prod.mk.injEq]
    exact ⟨by rintro ⟨a, b, ⟨ha0, ha3, hb0, hb5⟩, rfl, rfl⟩; omega,
      fun ⟨hx0, hx3, hy0, hy5⟩ ↦ ⟨x, 4 - y, ⟨hx0, hx3, by omega, by omega⟩, rfl, by omega⟩⟩
  · have hSq : ∀ i j : ℤ, (unitSquare i j).map g35FlipY = unitSquare i (3 - j) := fun i j ↦ by
      ext ⟨x, y⟩
      simp only [Finset.mem_map, mem_unitSquare, g35FlipY_apply, Prod.exists, Prod.mk.injEq]
      refine ⟨by rintro ⟨a, b, h, rfl, rfl⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
        fun h ↦ ⟨x, 4 - y, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, rfl, by omega⟩⟩
    ext e
    change e ∈ (squareGridGame 3 5).winningSets.map (PositionalGame.finsetEmb g35FlipY) ↔
      e ∈ squareGridWinningSets 3 5
    rw [show (squareGridGame 3 5).winningSets = squareGridWinningSets 3 5 from rfl]
    simp only [Finset.mem_map, PositionalGame.finsetEmb_apply, mem_squareGridWinningSets]
    constructor
    · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩
      exact ⟨i, hi, 3 - j, by omega, by rw [hSq]; congr 1; omega⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨unitSquare i (3 - j), ⟨i, hi, 3 - j, by omega, by congr 1; omega⟩,
        by rw [hSq]; congr 1; omega⟩

private lemma g35_makerScore_map_eq (f : ℤ × ℤ ↪ ℤ × ℤ)
    (hG : (squareGridGame 3 5).map f = squareGridGame 3 5) (rem M : Finset (ℤ × ℤ)) :
    (squareGridGame 3 5).makerScoreFrom 3 (rem.map f) (M.map f) =
      (squareGridGame 3 5).makerScoreFrom 3 rem M := by
  have h := (squareGridGame 3 5).makerScoreFrom_map f 3 rem M
  rwa [hG] at h

private lemma g35_makerScore_erase_map (f : ℤ × ℤ ↪ ℤ × ℤ)
    (hG : (squareGridGame 3 5).map f = squareGridGame 3 5) (b₀ : ℤ × ℤ) :
    (squareGridGame 3 5).makerScoreFrom 3 ((squareGridGame 3 5).board.erase (f b₀)) ∅ =
      (squareGridGame 3 5).makerScoreFrom 3 ((squareGridGame 3 5).board.erase b₀) ∅ := by
  have hB : (squareGridGame 3 5).board.map f = (squareGridGame 3 5).board := by
    rw [← PositionalGame.map_board, hG]
  have h := g35_makerScore_map_eq f hG ((squareGridGame 3 5).board.erase b₀) ∅
  rwa [Finset.map_erase, hB, Finset.map_empty] at h

private lemma g35_vert32_win {rem M : Finset (ℤ × ℤ)} (j : ℕ) (hj : j ≤ 3)
    (hM1 : ((1 : ℤ), (j : ℤ)) ∈ M) (hM2 : ((1 : ℤ), (j : ℤ) + 1) ∈ M)
    (h00 : ((0 : ℤ), (j : ℤ)) ∈ rem) (h20 : ((2 : ℤ), (j : ℤ)) ∈ rem)
    (h01 : ((0 : ℤ), (j : ℤ) + 1) ∈ rem) (h21 : ((2 : ℤ), (j : ℤ) + 1) ∈ rem) :
    2 ≤ (squareGridGame 3 5).breakerScoreFrom 3 rem M := by
  refine two_le_breakerScoreFrom_of_two_pairs
    (S₁a := unitSquare 0 (j : ℤ)) (S₁b := unitSquare 0 (j : ℤ))
    (S₂a := unitSquare 1 (j : ℤ)) (S₂b := unitSquare 1 (j : ℤ))
    (u₁ := (0, (j : ℤ))) (v₁ := (0, (j : ℤ) + 1))
    (u₂ := (2, (j : ℤ))) (v₂ := (2, (j : ℤ) + 1))
    (unitSquare_mem_g35 (i := 0) (j := j) (by omega) (by omega))
    (unitSquare_mem_g35 (i := 0) (j := j) (by omega) (by omega))
    (unitSquare_mem_g35 (i := 1) (j := j) (by omega) (by omega))
    (unitSquare_mem_g35 (i := 1) (j := j) (by omega) (by omega))
    (by simp [unitSquare_inj]) (by simp [unitSquare_inj])
    (by simp [unitSquare_inj]) (by simp [unitSquare_inj])
    h00 h01 h20 h21 (by simp [Prod.mk.injEq]) (by simp [Prod.mk.injEq])
    (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (rw [Prod.mk.injEq] at h; omega))
    ?_ ?_ ?_ ?_
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
      (mem_unitSquare.mpr (Or.inl rfl)) hM1 hM2
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))) hM1 hM2
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inl rfl))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inl (Prod.ext (by omega) rfl)))) hM1 hM2
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inl rfl))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr (Prod.ext (by omega) rfl))))) hM1 hM2

private lemma g35_vert32_play_win {rem M : Finset (ℤ × ℤ)} (j : ℕ) (hj : j ≤ 3)
    {m c : ℤ × ℤ} (hm : m ∈ rem) (hMc : c ∈ M)
    (hCent : (m = (1, (j : ℤ)) ∧ c = (1, (j : ℤ) + 1)) ∨
             (m = (1, (j : ℤ) + 1) ∧ c = (1, (j : ℤ))))
    (h00 : ((0 : ℤ), (j : ℤ)) ∈ rem) (h20 : ((2 : ℤ), (j : ℤ)) ∈ rem)
    (h01 : ((0 : ℤ), (j : ℤ) + 1) ∈ rem) (h21 : ((2 : ℤ), (j : ℤ) + 1) ∈ rem) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 rem M := by
  refine g35_step_maker hm (g35_vert32_win j hj ?_ ?_ ?_ ?_ ?_ ?_)
  · rcases hCent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hMc
  · rcases hCent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_of_mem hMc
    · exact Finset.mem_insert_self _ _
  all_goals
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, by assumption⟩
    rcases hCent with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (rw [Prod.mk.injEq] at h; omega)

private lemma g35_horiz23_win {rem M : Finset (ℤ × ℤ)} (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 2)
    (hM1 : ((i : ℤ), (j : ℤ) + 1) ∈ M) (hM2 : ((i : ℤ) + 1, (j : ℤ) + 1) ∈ M)
    (h00 : ((i : ℤ), (j : ℤ)) ∈ rem) (h10 : ((i : ℤ) + 1, (j : ℤ)) ∈ rem)
    (h02 : ((i : ℤ), (j : ℤ) + 2) ∈ rem) (h12 : ((i : ℤ) + 1, (j : ℤ) + 2) ∈ rem) :
    2 ≤ (squareGridGame 3 5).breakerScoreFrom 3 rem M := by
  have hW1 : unitSquare (i : ℤ) (j : ℤ) ∈ (squareGridGame 3 5).winningSets :=
    unitSquare_mem_g35 (i := i) (j := j) (by omega) (by omega)
  have hW2 : unitSquare (i : ℤ) ((j : ℤ) + 1) ∈ (squareGridGame 3 5).winningSets := by
    rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact unitSquare_mem_g35 (i := i) (j := j + 1) (by omega) (by omega)
  refine two_le_breakerScoreFrom_of_two_pairs
    (S₁a := unitSquare (i : ℤ) (j : ℤ)) (S₁b := unitSquare (i : ℤ) (j : ℤ))
    (S₂a := unitSquare (i : ℤ) ((j : ℤ) + 1)) (S₂b := unitSquare (i : ℤ) ((j : ℤ) + 1))
    (u₁ := ((i : ℤ), (j : ℤ))) (v₁ := ((i : ℤ) + 1, (j : ℤ)))
    (u₂ := ((i : ℤ), (j : ℤ) + 2)) (v₂ := ((i : ℤ) + 1, (j : ℤ) + 2))
    hW1 hW1 hW2 hW2 (by simp [unitSquare_inj]) (by simp [unitSquare_inj])
    (by simp [unitSquare_inj]) (by simp [unitSquare_inj])
    h00 h10 h02 h12 (by simp [Prod.mk.injEq]) (by simp [Prod.mk.injEq])
    (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (rw [Prod.mk.injEq] at h; omega))
    ?_ ?_ ?_ ?_
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
      (mem_unitSquare.mpr (Or.inl rfl)) hM1 hM2
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inl rfl))) hM1 hM2
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inl rfl))
      (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl (Prod.ext rfl (by omega)))))) hM1 hM2
  · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inl rfl))
      (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr (Prod.ext rfl (by omega)))))) hM1 hM2

private lemma g35_horiz23_play_win {rem M : Finset (ℤ × ℤ)} (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 2)
    {m c : ℤ × ℤ} (hm : m ∈ rem) (hMc : c ∈ M)
    (hCent : (m = ((i : ℤ), (j : ℤ) + 1) ∧ c = ((i : ℤ) + 1, (j : ℤ) + 1)) ∨
             (m = ((i : ℤ) + 1, (j : ℤ) + 1) ∧ c = ((i : ℤ), (j : ℤ) + 1)))
    (h00 : ((i : ℤ), (j : ℤ)) ∈ rem) (h10 : ((i : ℤ) + 1, (j : ℤ)) ∈ rem)
    (h02 : ((i : ℤ), (j : ℤ) + 2) ∈ rem) (h12 : ((i : ℤ) + 1, (j : ℤ) + 2) ∈ rem) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 rem M := by
  refine g35_step_maker hm (g35_horiz23_win i j hi hj ?_ ?_ ?_ ?_ ?_ ?_)
  · rcases hCent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hMc
  · rcases hCent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_of_mem hMc
    · exact Finset.mem_insert_self _ _
  all_goals
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, by assumption⟩
    rcases hCent with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (rw [Prod.mk.injEq] at h; omega)

private lemma g35_case1 {b₀ : ℤ × ℤ} (hy : b₀.2 ≤ 1) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 ((squareGridGame 3 5).board.erase b₀) ∅ := by
  have hm₁ : (1, 3) ∈ (squareGridGame 3 5).board.erase b₀ :=
    Finset.mem_erase.mpr ⟨fun h ↦ by rw [← h] at hy; omega, mem_g35_board (by omega) (by omega)
      (by omega) (by omega)⟩
  refine g35_step_maker hm₁ (g35_step_breaker ⟨(0, 4), by
    simp only [Finset.mem_erase, ne_eq]
    exact ⟨by simp, fun h ↦ by rw [← h] at hy; omega, mem_g35_board (by omega) (by omega)
      (by omega) (by omega)⟩⟩ fun b₁ hb₁ ↦ ?_)
  have hIn : ∀ {x y : ℤ}, (0 ≤ x ∧ x < 3 ∧ 2 ≤ y ∧ y < 5 ∧ (x ≠ 1 ∨ y ≠ 3)) → (x, y) ≠ b₁ →
      (x, y) ∈ (((squareGridGame 3 5).board.erase b₀).erase (1, 3)).erase b₁ := by
    intro x y hDom hb1
    simp only [Finset.mem_erase, ne_eq]
    exact ⟨hb1, fun h ↦ by rw [Prod.mk.injEq] at h; omega, fun h ↦ by rw [← h] at hy; omega,
      mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
  have hM1 : (1, 3) ∈ insert (1, 3) (∅ : Finset (ℤ × ℤ)) := Finset.mem_insert_self _ _
  by_cases hLeft : b₁ = (1, 2) ∨ b₁ = (0, 2) ∨ b₁ = (2, 2) ∨ b₁ = (0, 3) ∨ b₁ = (2, 3)
  · by_cases hC2 : b₁ = (1, 2) ∨ b₁ = (0, 2) ∨ b₁ = (2, 2)
    · have hNot3 : ∀ {x y : ℤ}, 3 ≤ y → (x, y) ≠ b₁ := fun hy3 h ↦ by
        rcases hC2 with rfl | rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
      exact g35_vert32_play_win 3 (by omega)
        (hIn (by omega) (hNot3 (by omega))) hM1 (Or.inr ⟨rfl, rfl⟩)
        (hIn (by omega) (hNot3 (by omega))) (hIn (by omega) (hNot3 (by omega)))
        (hIn (by omega) (hNot3 (by omega))) (hIn (by omega) (hNot3 (by omega)))
    · push Not at hC2
      rcases hLeft with h | h | h | rfl | rfl
      · exact absurd h hC2.1
      · exact absurd h hC2.2.1
      · exact absurd h hC2.2.2
      · exact g35_horiz23_play_win 1 2 (by omega) (by omega)
          (hIn (by omega) (by simp)) hM1 (Or.inr ⟨rfl, rfl⟩)
          (hIn (by omega) (by simp)) (hIn (by omega) (by simp))
          (hIn (by omega) (by simp)) (hIn (by omega) (by simp))
      · exact g35_horiz23_play_win 0 2 (by omega) (by omega)
          (hIn (by omega) (by simp)) hM1 (Or.inl ⟨rfl, rfl⟩)
          (hIn (by omega) (by simp)) (hIn (by omega) (by simp))
          (hIn (by omega) (by simp)) (hIn (by omega) (by simp))
  · push Not at hLeft
    exact g35_vert32_play_win 2 (by omega)
      (hIn (by omega) (Ne.symm hLeft.1)) hM1 (Or.inl ⟨rfl, rfl⟩)
      (hIn (by omega) (Ne.symm hLeft.2.1)) (hIn (by omega) (Ne.symm hLeft.2.2.1))
      (hIn (by omega) (Ne.symm hLeft.2.2.2.1)) (hIn (by omega) (Ne.symm hLeft.2.2.2.2))

private lemma g35_case2 :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 ((squareGridGame 3 5).board.erase (0, 2)) ∅ := by
  have hB : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 0 ≤ y → y < 5 → (x, y) ∈ (squareGridGame 3 5).board :=
    fun hx0 hx3 hy0 hy5 ↦ mem_g35_board hx0 hx3 hy0 hy5
  refine g35_step_maker (m := (1, 1))
    (Finset.mem_erase.mpr ⟨by simp, hB (by omega) (by omega) (by omega) (by omega)⟩)
    (g35_step_breaker ⟨(2, 4), by
      simp only [Finset.mem_erase, ne_eq]
      exact ⟨by simp, by simp, hB (by omega) (by omega) (by omega) (by omega)⟩⟩ fun b₁ hb₁ ↦ ?_)
  by_cases hb₁A : b₁ = (1, 0) ∨ b₁ = (2, 0) ∨ b₁ = (2, 1)
  · have hNb₁ : ∀ {x y : ℤ}, (x = 0 ∨ (x = 1 ∧ 1 ≤ y) ∨ (x = 2 ∧ 2 ≤ y)) → (x, y) ≠ b₁ :=
      fun hxy h ↦ by rcases hb₁A with rfl | rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
    have hm₂ : (1, 3) ∈ (((squareGridGame 3 5).board.erase (0, 2)).erase (1, 1)).erase b₁ := by
      simp only [Finset.mem_erase, ne_eq]
      exact ⟨hNb₁ (Or.inr (Or.inl ⟨rfl, by omega⟩)), by simp, by simp,
        hB (by omega) (by omega) (by omega) (by omega)⟩
    refine g35_step_maker (m := (1, 3)) hm₂ (g35_step_breaker ⟨(2, 2), by
      simp only [Finset.mem_erase, ne_eq]
      exact ⟨by simp, hNb₁ (Or.inr (Or.inr ⟨rfl, by omega⟩)), by simp, by simp,
        hB (by omega) (by omega) (by omega) (by omega)⟩⟩ fun b₂ hb₂ ↦ ?_)
    by_cases hb₂A : b₂ = (1, 4) ∨ b₂ = (2, 3) ∨ b₂ = (2, 4)
    · have hNb₂ : ∀ {x y : ℤ}, (x = 0 ∨ y ≤ 2) → (x, y) ≠ b₂ := fun hxy h ↦ by
        rcases hb₂A with rfl | rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
      have hm₃ : (1, 2) ∈ ((((((squareGridGame 3 5).board.erase (0, 2)).erase (1, 1)).erase
          b₁).erase (1, 3)).erase b₂) := by
        simp only [Finset.mem_erase, ne_eq]
        exact ⟨hNb₂ (Or.inr (by omega)), by simp, hNb₁ (Or.inr (Or.inl ⟨rfl, by omega⟩)), by simp,
          by simp, hB (by omega) (by omega) (by omega) (by omega)⟩
      refine g35_step_maker (m := (1, 2)) hm₃ (g35_step_breaker ⟨(0, 1), by
        simp only [Finset.mem_erase, ne_eq]
        exact ⟨by simp, hNb₂ (Or.inl rfl), by simp, hNb₁ (Or.inl rfl), by simp, by simp,
          hB (by omega) (by omega) (by omega) (by omega)⟩⟩ fun b₃ hb₃ ↦ ?_)
      have hM11 : (1, 1) ∈ insert (1, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
        by simp
      have hM12 : (1, 2) ∈ insert (1, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
        by simp
      have hM13 : (1, 3) ∈ insert (1, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
        by simp
      by_cases hb₃22 : b₃ = (2, 2)
      · subst hb₃22
        have hm₄ : (0, 1) ∈ (((((((((squareGridGame 3 5).board.erase (0, 2)).erase (1, 1)).erase
            b₁).erase (1, 3)).erase b₂).erase (1, 2)).erase (2, 2))) := by
          simp only [Finset.mem_erase, ne_eq]
          exact ⟨by simp, by simp, hNb₂ (Or.inl rfl), by simp, hNb₁ (Or.inl rfl), by simp,
            by simp, hB (by omega) (by omega) (by omega) (by omega)⟩
        refine g35_step_maker hm₄ (two_le_breakerScoreFrom_of_one_good_pair
          (S₁ := unitSquare 0 1) (S₂ := unitSquare 0 0) (S₃ := unitSquare 0 2)
          (u := (0, 0)) (v := (0, 3))
          (unitSquare_mem_g35 (i := 0) (j := 1) (by omega) (by omega))
          (unitSquare_mem_g35 (i := 0) (j := 0) (by omega) (by omega))
          (unitSquare_mem_g35 (i := 0) (j := 2) (by omega) (by omega))
          (by simp [unitSquare_inj]) (by simp [unitSquare_inj]) ?_ ?_ (by simp) ?_ ?_ ?_)
        · simp only [Finset.mem_erase, ne_eq]
          exact ⟨by simp, by simp, by simp, hNb₂ (Or.inl rfl), by simp, hNb₁ (Or.inl rfl),
            by simp, by simp, hB (by omega) (by omega) (by omega) (by omega)⟩
        · simp only [Finset.mem_erase, ne_eq]
          exact ⟨by simp, by simp, by simp, hNb₂ (Or.inl rfl), by simp, hNb₁ (Or.inl rfl),
            by simp, by simp, hB (by omega) (by omega) (by omega) (by omega)⟩
        · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
            (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
            (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
            (mem_unitSquare.mpr (Or.inl rfl)) hM11 hM12
        · refine card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
            (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
            (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
            (mem_unitSquare.mpr (Or.inl rfl))
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hM11)
        · refine card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
            (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
            (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
            (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
            (Finset.mem_insert_of_mem hM12) (Finset.mem_insert_of_mem hM13)
      · have hm₄ : (2, 2) ∈ (((((((((squareGridGame 3 5).board.erase (0, 2)).erase (1, 1)).erase
            b₁).erase (1, 3)).erase b₂).erase (1, 2)).erase b₃)) := by
          simp only [Finset.mem_erase, ne_eq]
          exact ⟨Ne.symm hb₃22, by simp, hNb₂ (Or.inr (by omega)), by simp,
            hNb₁ (Or.inr (Or.inr ⟨rfl, by omega⟩)), by simp, by simp,
            hB (by omega) (by omega) (by omega) (by omega)⟩
        refine g35_step_maker hm₄ (two_le_breakerScoreFrom_of_two_good
          (S₁ := unitSquare 1 1) (S₂ := unitSquare 1 2)
          (unitSquare_mem_g35 (i := 1) (j := 1) (by omega) (by omega))
          (unitSquare_mem_g35 (i := 1) (j := 2) (by omega) (by omega))
          (by simp [unitSquare_inj]) ?_ ?_)
        · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
            (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
            (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl)))) hM11 hM12
        · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
            (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
            (mem_unitSquare.mpr (Or.inr (Or.inl rfl))) hM12 hM13
    · push Not at hb₂A
      have hIn3 : ∀ {x y : ℤ},
          (0 ≤ x ∧ x < 3 ∧ 2 ≤ y ∧ y < 5 ∧ (x ≠ 0 ∨ y ≠ 2) ∧ (x ≠ 1 ∨ y ≠ 3)) →
          (x, y) ≠ b₂ →
          (x, y) ∈ (((((squareGridGame 3 5).board.erase (0, 2)).erase (1, 1)).erase b₁).erase
            (1, 3)).erase b₂ := by
        intro x y hDom hb2
        simp only [Finset.mem_erase, ne_eq]
        refine ⟨hb2, fun h ↦ by rw [Prod.mk.injEq] at h; omega, ?_,
          fun h ↦ by rw [Prod.mk.injEq] at h; omega,
          fun h ↦ by rw [Prod.mk.injEq] at h; omega,
          hB (by omega) (by omega) (by omega) (by omega)⟩
        rcases hb₁A with rfl | rfl | rfl <;> intro h <;> (rw [Prod.mk.injEq] at h; omega)
      have hM13 : (1, 3) ∈ insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ))) := by simp
      by_cases hb₂0 : b₂ = (0, 3) ∨ b₂ = (0, 4)
      · have hNot : ∀ {x y : ℤ}, 1 ≤ x → (x, y) ≠ b₂ := fun hx h ↦ by
          rcases hb₂0 with rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
        exact g35_horiz23_play_win 1 2 (by omega) (by omega)
          (hIn3 (by omega) (hNot (by omega))) hM13 (Or.inr ⟨rfl, rfl⟩)
          (hIn3 (by omega) (hNot (by omega))) (hIn3 (by omega) (hNot (by omega)))
          (hIn3 (by omega) (hNot (by omega))) (hIn3 (by omega) (hNot (by omega)))
      · push Not at hb₂0
        exact g35_vert32_play_win 3 (by omega)
          (hIn3 (by omega) (Ne.symm hb₂A.1)) hM13 (Or.inr ⟨rfl, rfl⟩)
          (hIn3 (by omega) (Ne.symm hb₂0.1)) (hIn3 (by omega) (Ne.symm hb₂A.2.1))
          (hIn3 (by omega) (Ne.symm hb₂0.2)) (hIn3 (by omega) (Ne.symm hb₂A.2.2))
  · push Not at hb₁A
    have hIn1 : ∀ {x y : ℤ},
        (0 ≤ x ∧ x < 3 ∧ 0 ≤ y ∧ y ≤ 2 ∧ (x ≠ 0 ∨ y ≠ 2) ∧ (x ≠ 1 ∨ y ≠ 1)) → (x, y) ≠ b₁ →
        (x, y) ∈ (((squareGridGame 3 5).board.erase (0, 2)).erase (1, 1)).erase b₁ := by
      intro x y hDom hb1
      simp only [Finset.mem_erase, ne_eq]
      exact ⟨hb1, fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega, hB (by omega) (by omega) (by omega) (by omega)⟩
    have hM11 : (1, 1) ∈ insert (1, 1) (∅ : Finset (ℤ × ℤ)) := Finset.mem_insert_self _ _
    by_cases hb₁0 : b₁ = (0, 0) ∨ b₁ = (0, 1)
    · have hNot : ∀ {x y : ℤ}, 1 ≤ x → (x, y) ≠ b₁ := fun hx h ↦ by
        rcases hb₁0 with rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
      exact g35_horiz23_play_win 1 0 (by omega) (by omega)
        (hIn1 (by omega) (hNot (by omega))) hM11 (Or.inr ⟨rfl, rfl⟩)
        (hIn1 (by omega) (hNot (by omega))) (hIn1 (by omega) (hNot (by omega)))
        (hIn1 (by omega) (hNot (by omega))) (hIn1 (by omega) (hNot (by omega)))
    · push Not at hb₁0
      exact g35_vert32_play_win 0 (by omega)
        (hIn1 (by omega) (Ne.symm hb₁A.1)) hM11 (Or.inl ⟨rfl, rfl⟩)
        (hIn1 (by omega) (Ne.symm hb₁0.1)) (hIn1 (by omega) (Ne.symm hb₁A.2.1))
        (hIn1 (by omega) (Ne.symm hb₁0.2)) (hIn1 (by omega) (Ne.symm hb₁A.2.2))

private lemma g35_case3a_right {rem M SL₁ SL₂ : Finset (ℤ × ℤ)} {l₁ l₂ b₂ : ℤ × ℤ}
    (hSL₁ : SL₁ ∈ (squareGridGame 3 5).winningSets)
    (hSL₂ : SL₂ ∈ (squareGridGame 3 5).winningSets)
    (hSL₁j : SL₁ = unitSquare 0 0 ∨ SL₁ = unitSquare 1 0)
    (hSL₂j : SL₂ = unitSquare 0 0 ∨ SL₂ = unitSquare 1 0)
    (hl₁Mem : l₁ ∈ rem) (hl₂Mem : l₂ ∈ rem) (hl₁₂ : l₁ ≠ l₂)
    (hl₁y : l₁.2 ≤ 1) (hl₂y : l₂.2 ≤ 1)
    (hL₁ : 3 ≤ (SL₁ ∩ insert l₁ M).card) (hL₂ : 3 ≤ (SL₂ ∩ insert l₂ M).card)
    (hM13 : (1, 3) ∈ M)
    (hb₂ : b₂ = (0, 3) ∨ b₂ = (0, 4) ∨ b₂ = (1, 4) ∨ b₂ = (2, 3) ∨ b₂ = (2, 4))
    (hFree : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 2 ≤ y → y < 5 → (x, y) ≠ (1, 2) → (x, y) ≠ (1, 3) →
      (x, y) ≠ b₂ → (x, y) ∈ rem) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 rem M := by
  have hNeL : ∀ {SL SR : Finset (ℤ × ℤ)}, (SL = unitSquare 0 0 ∨ SL = unitSquare 1 0) →
      (SR = unitSquare 0 2 ∨ SR = unitSquare 0 3 ∨ SR = unitSquare 1 3) → SL ≠ SR := by
    intro SL SR hL hR
    rcases hL with rfl | rfl <;> rcases hR with rfl | rfl | rfl <;> simp [unitSquare_inj]
  have hGo : ∀ {m₄ r₁ r₂ : ℤ × ℤ} {SR₁ SR₂ : Finset (ℤ × ℤ)},
      SR₁ ∈ (squareGridGame 3 5).winningSets → SR₂ ∈ (squareGridGame 3 5).winningSets →
      (SR₁ = unitSquare 0 2 ∨ SR₁ = unitSquare 0 3 ∨ SR₁ = unitSquare 1 3) →
      (SR₂ = unitSquare 0 2 ∨ SR₂ = unitSquare 0 3 ∨ SR₂ = unitSquare 1 3) →
      m₄ ∈ rem → r₁ ∈ rem → r₂ ∈ rem → m₄.2 ≥ 2 → r₁.2 ≥ 2 → r₂.2 ≥ 2 →
      r₁ ≠ m₄ → r₂ ≠ m₄ → r₁ ≠ r₂ →
      3 ≤ (SR₁ ∩ insert r₁ (insert m₄ M)).card → 3 ≤ (SR₂ ∩ insert r₂ (insert m₄ M)).card →
      2 ≤ (squareGridGame 3 5).makerScoreFrom 3 rem M := by
    intro m₄ r₁ r₂ SR₁ SR₂ hSR₁ hSR₂ hSR₁j hSR₂j hm₄ hr₁ hr₂ hm₄y hr₁y hr₂y hr₁m hr₂m hr₁₂
      hR₁ hR₂
    refine g35_step_maker hm₄ (two_le_breakerScoreFrom_of_two_pairs hSL₁ hSL₂ hSR₁ hSR₂
      (hNeL hSL₁j hSR₁j) (hNeL hSL₁j hSR₂j) (hNeL hSL₂j hSR₁j) (hNeL hSL₂j hSR₂j)
      (Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hl₁y; omega, hl₁Mem⟩)
      (Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hl₂y; omega, hl₂Mem⟩)
      (Finset.mem_erase.mpr ⟨hr₁m, hr₁⟩) (Finset.mem_erase.mpr ⟨hr₂m, hr₂⟩) hl₁₂ hr₁₂
      (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega)
      (hL₁.trans (Finset.card_le_card (Finset.inter_subset_inter_left
        (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))))
      (hL₂.trans (Finset.card_le_card (Finset.inter_subset_inter_left
        (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))) hR₁ hR₂)
  by_cases hb₂14 : b₂ = (1, 4)
  · subst hb₂14
    exact hGo (unitSquare_mem_g35 (i := 0) (j := 2) (by omega) (by omega))
      (unitSquare_mem_g35 (i := 0) (j := 3) (by omega) (by omega))
      (Or.inl rfl) (Or.inr (Or.inl rfl))
      (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
      (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (mem_unitSquare.mpr (Or.inl rfl)) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hM13))
      (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inr (Or.inl rfl))) (mem_unitSquare.mpr (Or.inl rfl))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))) (Finset.mem_insert_of_mem hM13)
        (Finset.mem_insert_self _ _))
  · by_cases hb₂0 : b₂ = (0, 3) ∨ b₂ = (0, 4)
    · have hNot : ∀ {y : ℤ}, (2, y) ≠ b₂ := fun h ↦ by
        rcases hb₂0 with rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
      exact hGo (unitSquare_mem_g35 (i := 1) (j := 3) (by omega) (by omega))
        (unitSquare_mem_g35 (i := 1) (j := 3) (by omega) (by omega))
        (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
        (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (Ne.symm hb₂14))
        (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) hNot)
        (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) hNot)
        (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
          (mem_unitSquare.mpr (Or.inr (Or.inl rfl))) (Finset.mem_insert_of_mem hM13)
          (Finset.mem_insert_self _ _))
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl)))) (Finset.mem_insert_of_mem hM13)
          (Finset.mem_insert_self _ _))
    · have hb₂2 : b₂ = (2, 3) ∨ b₂ = (2, 4) := by
        rcases hb₂ with rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hb₂0
        · exact absurd (Or.inr rfl) hb₂0
        · exact absurd rfl hb₂14
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hNot : ∀ {y : ℤ}, (0, y) ≠ b₂ := fun h ↦ by
        rcases hb₂2 with rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
      exact hGo (unitSquare_mem_g35 (i := 0) (j := 3) (by omega) (by omega))
        (unitSquare_mem_g35 (i := 0) (j := 3) (by omega) (by omega))
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
        (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (Ne.symm hb₂14))
        (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) hNot)
        (hFree (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) hNot)
        (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
          (mem_unitSquare.mpr (Or.inl rfl)) (Finset.mem_insert_of_mem hM13)
          (Finset.mem_insert_self _ _))
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))) (Finset.mem_insert_of_mem hM13)
          (Finset.mem_insert_self _ _))

private lemma g35_case3a_core {rem M Sbad Sgood : Finset (ℤ × ℤ)} {p₁ q₁ t₁ b₂ : ℤ × ℤ}
    (hSbad : Sbad ∈ (squareGridGame 3 5).winningSets)
    (hSgood : Sgood ∈ (squareGridGame 3 5).winningSets)
    (hSNe : Sbad ≠ Sgood)
    (hSbadJ : Sbad = unitSquare 0 0 ∨ Sbad = unitSquare 1 0)
    (hSgoodJ : Sgood = unitSquare 0 0 ∨ Sgood = unitSquare 1 0)
    (hp₁ : p₁ ∈ rem) (hq₁ : q₁ ∈ rem) (ht₁ : t₁ ∈ rem)
    (hpq : p₁ ≠ q₁) (hpt : p₁ ≠ t₁) (hqt : q₁ ≠ t₁)
    (hpy : p₁.2 ≤ 1) (hqy : q₁.2 ≤ 1) (hty : t₁.2 ≤ 1)
    (hBadT : 3 ≤ (Sbad ∩ insert t₁ M).card)
    (hGoodP : 3 ≤ (Sgood ∩ insert p₁ M).card)
    (hGoodQ : 3 ≤ (Sgood ∩ insert q₁ M).card)
    (hM13 : (1, 3) ∈ M)
    (hb₂ : b₂ = (0, 3) ∨ b₂ = (0, 4) ∨ b₂ = (1, 4) ∨ b₂ = (2, 3) ∨ b₂ = (2, 4))
    (hFree : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 2 ≤ y → y < 5 → (x, y) ≠ (1, 2) → (x, y) ≠ (1, 3) →
      (x, y) ≠ b₂ → (x, y) ∈ rem) :
    2 ≤ (squareGridGame 3 5).breakerScoreFrom 3 rem M := by
  refine g35_step_breaker ⟨p₁, hp₁⟩ fun b₃ hb₃ ↦ ?_
  have hFree' : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 2 ≤ y → y < 5 → (x, y) ≠ (1, 2) → (x, y) ≠ (1, 3) →
      (x, y) ≠ b₂ → (x, y) ≠ b₃ → (x, y) ∈ rem.erase b₃ :=
    fun hx0 hx3 hy2 hy5 h12 h13 hb2 hb3 ↦
      Finset.mem_erase.mpr ⟨hb3, hFree hx0 hx3 hy2 hy5 h12 h13 hb2⟩
  by_cases hHit : b₃ = t₁ ∨ b₃ = p₁ ∨ b₃ = q₁
  · have hNotY : ∀ {x y : ℤ}, 2 ≤ y → (x, y) ≠ b₃ := fun hy h ↦ by
      rcases hHit with rfl | rfl | rfl <;> (rw [Prod.mk.injEq] at h; omega)
    rcases hHit with rfl | rfl | rfl
    · exact g35_case3a_right hSgood hSgood hSgoodJ hSgoodJ
        (Finset.mem_erase.mpr ⟨hpt, hp₁⟩) (Finset.mem_erase.mpr ⟨hqt, hq₁⟩) hpq hpy hqy
        hGoodP hGoodQ hM13 hb₂ fun hx0 hx3 hy2 hy5 h12 h13 hb2 ↦
          hFree' hx0 hx3 hy2 hy5 h12 h13 hb2 (hNotY hy2)
    · exact g35_case3a_right hSbad hSgood hSbadJ hSgoodJ
        (Finset.mem_erase.mpr ⟨hpt.symm, ht₁⟩) (Finset.mem_erase.mpr ⟨hpq.symm, hq₁⟩)
        hqt.symm hty hqy hBadT hGoodQ hM13 hb₂ fun hx0 hx3 hy2 hy5 h12 h13 hb2 ↦
          hFree' hx0 hx3 hy2 hy5 h12 h13 hb2 (hNotY hy2)
    · exact g35_case3a_right hSbad hSgood hSbadJ hSgoodJ
        (Finset.mem_erase.mpr ⟨hqt.symm, ht₁⟩) (Finset.mem_erase.mpr ⟨hpq, hp₁⟩)
        hpt.symm hty hpy hBadT hGoodP hM13 hb₂ fun hx0 hx3 hy2 hy5 h12 h13 hb2 ↦
          hFree' hx0 hx3 hy2 hy5 h12 h13 hb2 (hNotY hy2)
  · push Not at hHit
    refine g35_step_maker (Finset.mem_erase.mpr ⟨Ne.symm hHit.1, ht₁⟩)
      (two_le_breakerScoreFrom_of_one_good_pair hSbad hSgood hSgood hSNe hSNe
        (Finset.mem_erase.mpr ⟨hpt, Finset.mem_erase.mpr ⟨Ne.symm hHit.2.1, hp₁⟩⟩)
        (Finset.mem_erase.mpr ⟨hqt, Finset.mem_erase.mpr ⟨Ne.symm hHit.2.2, hq₁⟩⟩)
        hpq hBadT ?_ ?_)
    · exact hGoodP.trans (Finset.card_le_card (Finset.inter_subset_inter_left
        (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))
    · exact hGoodQ.trans (Finset.card_le_card (Finset.inter_subset_inter_left
        (Finset.insert_subset_insert _ (Finset.subset_insert _ _))))

private lemma g35_case3a_top {b₁ b₂ : ℤ × ℤ} (hb₁ : b₁ = (0, 0) ∨ b₁ = (0, 1))
    (hb₂ : b₂ = (0, 3) ∨ b₂ = (0, 4) ∨ b₂ = (1, 4) ∨ b₂ = (2, 3) ∨ b₂ = (2, 4)) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3
      (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase b₁).erase (1, 3) |>.erase
        b₂) (insert (1, 3) (insert (1, 1) ∅)) := by
  have hm₃ : (1, 0) ∈ (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
      b₁).erase (1, 3)).erase b₂ := by
    simp only [Finset.mem_erase, ne_eq]
    refine ⟨?_, by simp, ?_, by simp, by simp, mem_g35_board (by omega) (by omega)
      (by omega) (by omega)⟩
    · rcases hb₂ with rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases hb₁ with rfl | rfl <;> simp
  refine g35_step_maker hm₃ ?_
  have hM10 : (1, 0) ∈ insert (1, 0) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
    by simp
  have hM11 : (1, 1) ∈ insert (1, 0) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
    by simp
  have hM13 : (1, 3) ∈ insert (1, 0) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
    by simp
  have hFree : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 2 ≤ y → y < 5 → (x, y) ≠ (1, 2) → (x, y) ≠ (1, 3) →
      (x, y) ≠ b₂ → (x, y) ∈ ((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
        b₁).erase (1, 3)).erase b₂).erase (1, 0) := by
    intro x y hx0 hx3 hy2 hy5 h12 h13 hb2
    simp only [Finset.mem_erase, ne_eq]
    refine ⟨by intro h; rw [Prod.mk.injEq] at h; omega, hb2, h13, ?_,
      by intro h; rw [Prod.mk.injEq] at h; omega, h12, mem_g35_board hx0 hx3 (by omega) hy5⟩
    rcases hb₁ with rfl | rfl <;> intro h <;> (rw [Prod.mk.injEq] at h; omega)
  have hInL : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 0 ≤ y → y ≤ 1 → (x, y) ≠ (1, 0) → (x, y) ≠ (1, 1) →
      (x, y) ≠ b₁ → (x, y) ∈ ((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
        b₁).erase (1, 3)).erase b₂).erase (1, 0) := by
    intro x y hx0 hx3 hy0 hy1 h10 h11 hb1
    simp only [Finset.mem_erase, ne_eq]
    refine ⟨h10, ?_, by intro h; rw [Prod.mk.injEq] at h; omega, hb1, h11,
      by intro h; rw [Prod.mk.injEq] at h; omega, mem_g35_board hx0 hx3 hy0 (by omega)⟩
    rcases hb₂ with rfl | rfl | rfl | rfl | rfl <;> intro h <;> (rw [Prod.mk.injEq] at h; omega)
  have hS0 : unitSquare 0 0 ∈ (squareGridGame 3 5).winningSets :=
    unitSquare_mem_g35 (i := 0) (j := 0) (by omega) (by omega)
  have hS1 : unitSquare 1 0 ∈ (squareGridGame 3 5).winningSets :=
    unitSquare_mem_g35 (i := 1) (j := 0) (by omega) (by omega)
  have hNe : unitSquare 0 0 ≠ unitSquare 1 0 := by simp [unitSquare_inj]
  have hGP : 3 ≤ (unitSquare 1 0 ∩ insert (2, 0)
      (insert (1, 0) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))))).card :=
    card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inl rfl))) hM10 hM11
  have hGQ : 3 ≤ (unitSquare 1 0 ∩ insert (2, 1)
      (insert (1, 0) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))))).card :=
    card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
      (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl)))) hM10 hM11
  rcases hb₁ with rfl | rfl
  · exact g35_case3a_core hS0 hS1 hNe (Or.inl rfl) (Or.inr rfl)
      (hInL (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (hInL (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (hInL (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
      (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))) hM10 hM11)
      hGP hGQ hM13 hb₂ hFree
  · exact g35_case3a_core hS0 hS1 hNe (Or.inl rfl) (Or.inr rfl)
      (hInL (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (hInL (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (hInL (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp))
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
      (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (mem_unitSquare.mpr (Or.inl rfl)) hM10 hM11)
      hGP hGQ hM13 hb₂ hFree

private lemma g35_case3a {b₁ b₂ : ℤ × ℤ}
    (hb₁ : b₁ = (0, 0) ∨ b₁ = (0, 1) ∨ b₁ = (2, 0) ∨ b₁ = (2, 1))
    (hb₂ : b₂ = (0, 3) ∨ b₂ = (0, 4) ∨ b₂ = (1, 4) ∨ b₂ = (2, 3) ∨ b₂ = (2, 4)) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3
      (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase b₁).erase (1, 3) |>.erase
        b₂) (insert (1, 3) (insert (1, 1) ∅)) := by
  rcases hb₁ with rfl | rfl | rfl | rfl
  · exact g35_case3a_top (Or.inl rfl) hb₂
  · exact g35_case3a_top (Or.inr rfl) hb₂
  all_goals
    rw [← g35_makerScore_map_eq g35FlipX g35FlipX_map_game]
    have hB : (squareGridGame 3 5).board.map g35FlipX = (squareGridGame 3 5).board := by
      rw [← PositionalGame.map_board, g35FlipX_map_game]
    have hM : (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))).map g35FlipX =
        insert (1, 3) (insert (1, 1) ∅) := by
      simp only [Finset.map_insert, Finset.map_empty, g35FlipX_apply]; norm_num
    have hRem : ∀ a : ℤ × ℤ, (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
        a).erase (1, 3) |>.erase b₂).map g35FlipX =
        (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase (g35FlipX a)).erase
          (1, 3)).erase (g35FlipX b₂) := fun a ↦ by
      simp only [Finset.map_erase, hB]
      rw [show g35FlipX (1, 2) = (1, 2) from by simp,
        show g35FlipX (1, 1) = (1, 1) from by simp,
        show g35FlipX (1, 3) = (1, 3) from by simp]
    have hb₂' : g35FlipX b₂ = (0, 3) ∨ g35FlipX b₂ = (0, 4) ∨ g35FlipX b₂ = (1, 4) ∨
        g35FlipX b₂ = (2, 3) ∨ g35FlipX b₂ = (2, 4) := by
      rcases hb₂ with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hRem, hM]
    exact g35_case3a_top (by simp) hb₂'

private lemma g35_case3b_top {b₃ : ℤ × ℤ} (hb₃ : b₃ = (0, 0) ∨ b₃ = (0, 1)) :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3
      (((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase (1, 0)).erase
        (1, 3)).erase (1, 4)).erase (0, 2) |>.erase b₃)
      (insert (0, 2) (insert (1, 3) (insert (1, 1) ∅))) := by
  have hm₄ : (0, 3) ∈ (((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
      (1, 0)).erase (1, 3)).erase (1, 4)).erase (0, 2)).erase b₃ := by
    simp only [Finset.mem_erase, ne_eq]
    refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp,
      mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
    rcases hb₃ with rfl | rfl <;> simp
  refine g35_step_maker hm₄ (g35_step_breaker ⟨(0, 4), by
    simp only [Finset.mem_erase, ne_eq]
    refine ⟨by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp,
      mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
    rcases hb₃ with rfl | rfl <;> simp⟩ fun b₄ hb₄ ↦ ?_)
  have hM02 : (0, 2) ∈ insert (0, 3) (insert (0, 2) (insert (1, 3) (insert (1, 1)
      (∅ : Finset (ℤ × ℤ))))) := by simp
  have hM03 : (0, 3) ∈ insert (0, 3) (insert (0, 2) (insert (1, 3) (insert (1, 1)
      (∅ : Finset (ℤ × ℤ))))) := by simp
  have hM13 : (1, 3) ∈ insert (0, 3) (insert (0, 2) (insert (1, 3) (insert (1, 1)
      (∅ : Finset (ℤ × ℤ))))) := by simp
  by_cases hb₄04 : b₄ = (0, 4)
  · subst hb₄04
    have hIn : ∀ {x y : ℤ}, x = 2 → 2 ≤ y → y < 5 →
        (x, y) ∈ (((((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
          (1, 0)).erase (1, 3)).erase (1, 4)).erase (0, 2)).erase b₃).erase (0, 3)).erase
            (0, 4) := by
      intro x y hx hy2 hy5
      subst hx
      simp only [Finset.mem_erase, ne_eq]
      refine ⟨by simp, by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp,
        mem_g35_board (by omega) (by omega) (by omega) hy5⟩
      rcases hb₃ with rfl | rfl <;> simp
    refine g35_step_maker (hIn rfl (by omega) (by omega)) (two_le_breakerScoreFrom_of_one_good_pair
      (S₁ := unitSquare 0 2) (S₂ := unitSquare 1 2) (S₃ := unitSquare 1 3)
      (u := (2, 2)) (v := (2, 4))
      (unitSquare_mem_g35 (i := 0) (j := 2) (by omega) (by omega))
      (unitSquare_mem_g35 (i := 1) (j := 2) (by omega) (by omega))
      (unitSquare_mem_g35 (i := 1) (j := 3) (by omega) (by omega))
      (by simp [unitSquare_inj]) (by simp [unitSquare_inj])
      (Finset.mem_erase.mpr ⟨by simp, hIn rfl (by omega) (by omega)⟩)
      (Finset.mem_erase.mpr ⟨by simp, hIn rfl (by omega) (by omega)⟩)
      (by simp)
      (card_unitSquare_inter_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (mem_unitSquare.mpr (Or.inl rfl))
        (Finset.mem_insert_of_mem hM03) (Finset.mem_insert_of_mem hM13)
        (Finset.mem_insert_of_mem hM02))
      (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (mem_unitSquare.mpr (Or.inr (Or.inl rfl))) (Finset.mem_insert_of_mem hM13)
        (Finset.mem_insert_self _ _))
      (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl)))) (Finset.mem_insert_of_mem hM13)
        (Finset.mem_insert_self _ _)))
  · have hm₅ : (0, 4) ∈ (((((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
        (1, 0)).erase (1, 3)).erase (1, 4)).erase (0, 2)).erase b₃).erase (0, 3)).erase b₄ := by
      simp only [Finset.mem_erase, ne_eq]
      refine ⟨Ne.symm hb₄04, by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp,
        mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
      rcases hb₃ with rfl | rfl <;> simp
    refine g35_step_maker hm₅ (two_le_breakerScoreFrom_of_two_good
      (S₁ := unitSquare 0 2) (S₂ := unitSquare 0 3)
      (unitSquare_mem_g35 (i := 0) (j := 2) (by omega) (by omega))
      (unitSquare_mem_g35 (i := 0) (j := 3) (by omega) (by omega))
      (by simp [unitSquare_inj]) ?_ ?_)
    · exact card_unitSquare_inter_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
        (Finset.mem_insert_of_mem hM02) (Finset.mem_insert_of_mem hM03)
        (Finset.mem_insert_of_mem hM13)
    · exact card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
        (mem_unitSquare.mpr (Or.inl rfl)) (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
        (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))) hM03 hM13

private lemma g35_case3b :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3
      ((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase (1, 0)).erase (1, 3)).erase
        (1, 4)) (insert (1, 3) (insert (1, 1) ∅)) := by
  have hm₃ : (0, 2) ∈ (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
      (1, 0)).erase (1, 3)).erase (1, 4) := by
    simp only [Finset.mem_erase, ne_eq]
    exact ⟨by simp, by simp, by simp, by simp, by simp, mem_g35_board (by omega) (by omega)
      (by omega) (by omega)⟩
  refine g35_step_maker hm₃ (g35_step_breaker ⟨(0, 0), by
    simp only [Finset.mem_erase, ne_eq]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp,
      mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩⟩ fun b₃ hb₃ ↦ ?_)
  by_cases hb₃Bot : b₃.1 = 2
  · have hIn : ∀ {x y : ℤ}, x = 0 → y ≠ 2 → 0 ≤ y → y < 5 → (x, y) ≠ b₃ →
        (x, y) ∈ (((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase (1, 0)).erase
          (1, 3)).erase (1, 4)).erase (0, 2)).erase b₃ := by
      intro x y hx hy2 hy0 hy5 hb3
      subst hx
      simp only [Finset.mem_erase, ne_eq]
      exact ⟨hb3, fun h ↦ hy2 (congrArg Prod.snd h), by simp, by simp, by simp, by simp, by simp,
        mem_g35_board (by omega) (by omega) hy0 hy5⟩
    have hNot : ∀ {y : ℤ}, (0, y) ≠ b₃ := fun h ↦ by have := congrArg Prod.fst h; omega
    have hM02 : (0, 2) ∈ insert (0, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
      by simp
    have hM11 : (1, 1) ∈ insert (0, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
      by simp
    have hM13 : (1, 3) ∈ insert (0, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))) :=
      by simp
    refine g35_step_maker (hIn rfl (by omega) (by omega) (by omega) hNot)
      (two_le_breakerScoreFrom_of_one_good_pair
        (S₁ := unitSquare 0 1) (S₂ := unitSquare 0 0) (S₃ := unitSquare 0 2)
        (u := (0, 0)) (v := (0, 3))
        (unitSquare_mem_g35 (i := 0) (j := 1) (by omega) (by omega))
        (unitSquare_mem_g35 (i := 0) (j := 0) (by omega) (by omega))
        (unitSquare_mem_g35 (i := 0) (j := 2) (by omega) (by omega))
        (by simp [unitSquare_inj]) (by simp [unitSquare_inj])
        (Finset.mem_erase.mpr ⟨by simp, hIn rfl (by omega) (by omega) (by omega) hNot⟩)
        (Finset.mem_erase.mpr ⟨by simp, hIn rfl (by omega) (by omega) (by omega) hNot⟩)
        (by simp)
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
          (mem_unitSquare.mpr (Or.inl rfl)) hM11 hM02)
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
          (mem_unitSquare.mpr (Or.inl rfl))
          (Finset.mem_insert_of_mem hM11) (Finset.mem_insert_self _ _))
        (card_unitSquare_inter_insert_ge_three (by simp) (by simp) (by simp)
          (mem_unitSquare.mpr (Or.inl rfl))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
          (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl))))
          (Finset.mem_insert_of_mem hM02) (Finset.mem_insert_of_mem hM13)))
  · have hb₃Mem : b₃.1 = 0 ∧ 0 ≤ b₃.2 ∧ b₃.2 < 5 ∧ b₃ ≠ (0, 2) := by
      simp only [Finset.mem_erase, ne_eq] at hb₃
      have hBd := hb₃.2.2.2.2.2.2
      change b₃ ∈ squareGridBoard 3 5 at hBd
      rw [mem_squareGridBoard] at hBd
      have hx1 : b₃.1 ≠ 1 := by
        intro h
        rcases b₃ with ⟨x, y⟩; dsimp at h; subst h
        have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp at hb₃
      exact ⟨by omega, hBd.2.2.1, hBd.2.2.2, hb₃.1⟩
    by_cases hb₃L : b₃ = (0, 0) ∨ b₃ = (0, 1)
    · exact g35_case3b_top hb₃L
    · have hb₃R : g35FlipY b₃ = (0, 0) ∨ g35FlipY b₃ = (0, 1) := by
        rcases b₃ with ⟨x, y⟩; dsimp at hb₃Mem
        have hCases : y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 := by
          rcases hb₃Mem with ⟨rfl, hy0, hy5, hNe2⟩
          have : y ≠ 2 := fun h ↦ hNe2 (by subst h; rfl)
          omega
        rcases hCases with rfl | rfl | rfl | rfl
        · exfalso; exact hb₃L (Or.inl (Prod.ext hb₃Mem.1 rfl))
        · exfalso; exact hb₃L (Or.inr (Prod.ext hb₃Mem.1 rfl))
        · right; simp [hb₃Mem.1]
        · left; simp [hb₃Mem.1]
      rw [← g35_makerScore_map_eq g35FlipY g35FlipY_map_game]
      have hB : (squareGridGame 3 5).board.map g35FlipY = (squareGridGame 3 5).board := by
        rw [← PositionalGame.map_board, g35FlipY_map_game]
      have hM : (insert (0, 2) (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ))))).map
          g35FlipY = insert (0, 2) (insert (1, 3) (insert (1, 1) ∅)) := by
        simp only [Finset.map_insert, Finset.map_empty, g35FlipY_apply]
        norm_num; rw [Finset.pair_comm]
      have hRem : ((((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
          (1, 0)).erase (1, 3)).erase (1, 4)).erase (0, 2)).erase b₃).map g35FlipY =
          (((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase (1, 0)).erase
            (1, 3)).erase (1, 4)).erase (0, 2)).erase (g35FlipY b₃) := by
        simp only [Finset.map_erase, hB]
        rw [show g35FlipY (1, 2) = (1, 2) from by simp,
          show g35FlipY (1, 1) = (1, 3) from by simp,
          show g35FlipY (1, 0) = (1, 4) from by simp,
          show g35FlipY (1, 3) = (1, 1) from by simp,
          show g35FlipY (1, 4) = (1, 0) from by simp,
          show g35FlipY (0, 2) = (0, 2) from by simp]
        ext p; simp only [Finset.mem_erase]; tauto
      rw [hRem, hM]
      exact g35_case3b_top hb₃R

private lemma g35_case3 :
    2 ≤ (squareGridGame 3 5).makerScoreFrom 3 ((squareGridGame 3 5).board.erase (1, 2)) ∅ := by
  have hm₁ : (1, 1) ∈ (squareGridGame 3 5).board.erase (1, 2) :=
    Finset.mem_erase.mpr ⟨by simp, mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
  refine g35_step_maker hm₁ (g35_step_breaker ⟨(2, 4), by
    simp only [Finset.mem_erase, ne_eq]
    exact ⟨by simp, by simp, mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩⟩
    fun b₁ hb₁ ↦ ?_)
  by_cases hb₁A : b₁ = (0, 0) ∨ b₁ = (0, 1) ∨ b₁ = (1, 0) ∨ b₁ = (2, 0) ∨ b₁ = (2, 1)
  · have hm₂ : (1, 3) ∈ (((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase b₁ := by
      simp only [Finset.mem_erase, ne_eq]
      refine ⟨?_, by simp, by simp, mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
      rcases hb₁A with rfl | rfl | rfl | rfl | rfl <;> simp
    refine g35_step_maker hm₂ (g35_step_breaker ⟨(0, 2), by
      simp only [Finset.mem_erase, ne_eq]
      refine ⟨by simp, ?_, by simp, by simp, mem_g35_board (by omega) (by omega)
        (by omega) (by omega)⟩
      rcases hb₁A with rfl | rfl | rfl | rfl | rfl <;> simp⟩ fun b₂ hb₂ ↦ ?_)
    by_cases hb₂A : b₂ = (0, 3) ∨ b₂ = (0, 4) ∨ b₂ = (1, 4) ∨ b₂ = (2, 3) ∨ b₂ = (2, 4)
    · by_cases hb₁10 : b₁ = (1, 0)
      · subst hb₁10
        by_cases hb₂14 : b₂ = (1, 4)
        · subst hb₂14; exact g35_case3b
        · have hb₁' : g35FlipY b₂ = (0, 0) ∨ g35FlipY b₂ = (0, 1) ∨
              g35FlipY b₂ = (2, 0) ∨ g35FlipY b₂ = (2, 1) := by
            rcases hb₂A with rfl | rfl | rfl | rfl | rfl
            · right; left; simp
            · left; simp
            · exact absurd rfl hb₂14
            · right; right; right; simp
            · right; right; left; simp
          rw [← g35_makerScore_map_eq g35FlipY g35FlipY_map_game]
          have hB : (squareGridGame 3 5).board.map g35FlipY = (squareGridGame 3 5).board := by
            rw [← PositionalGame.map_board, g35FlipY_map_game]
          have hM : (insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ)))).map g35FlipY =
              insert (1, 3) (insert (1, 1) ∅) := by
            simp only [Finset.map_insert, Finset.map_empty, g35FlipY_apply]
            norm_num; rw [Finset.pair_comm]
          have hRem : ((((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
              (1, 0)).erase (1, 3)).erase b₂).map g35FlipY =
              (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase
                (g35FlipY b₂)).erase (1, 3)).erase (1, 4) := by
            simp only [Finset.map_erase, hB]
            rw [show g35FlipY (1, 2) = (1, 2) from by simp,
              show g35FlipY (1, 1) = (1, 3) from by simp,
              show g35FlipY (1, 0) = (1, 4) from by simp,
              show g35FlipY (1, 3) = (1, 1) from by simp]
            ext p; simp only [Finset.mem_erase]; tauto
          rw [hRem, hM]
          exact g35_case3a hb₁' (Or.inr (Or.inr (Or.inl rfl)))
      · have hb₁' : b₁ = (0, 0) ∨ b₁ = (0, 1) ∨ b₁ = (2, 0) ∨ b₁ = (2, 1) := by
          rcases hb₁A with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hb₁10
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        exact g35_case3a hb₁' hb₂A
    · push Not at hb₂A
      have hIn : ∀ {x y : ℤ}, 0 ≤ x → x < 3 → 3 ≤ y → y < 5 → (x, y) ≠ (1, 3) → (x, y) ≠ b₂ →
          (x, y) ∈ (((((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase b₁).erase
            (1, 3)).erase b₂ := by
        intro x y hx0 hx3 hy3 hy5 h13 hb2
        simp only [Finset.mem_erase, ne_eq]
        refine ⟨hb2, h13, ?_, by intro h; rw [Prod.mk.injEq] at h; omega,
          by intro h; rw [Prod.mk.injEq] at h; omega, mem_g35_board hx0 hx3 (by omega) hy5⟩
        rcases hb₁A with rfl | rfl | rfl | rfl | rfl <;> intro h <;>
          (rw [Prod.mk.injEq] at h; omega)
      have hM13 : (1, 3) ∈ insert (1, 3) (insert (1, 1) (∅ : Finset (ℤ × ℤ))) := by simp
      exact g35_vert32_play_win 3 (by omega)
        (hIn (by omega) (by omega) (by omega) (by omega) (by simp) (Ne.symm hb₂A.2.2.1))
        hM13 (Or.inr ⟨rfl, rfl⟩)
        (hIn (by omega) (by omega) (by omega) (by omega) (by simp) (Ne.symm hb₂A.1))
        (hIn (by omega) (by omega) (by omega) (by omega) (by simp) (Ne.symm hb₂A.2.2.2.1))
        (hIn (by omega) (by omega) (by omega) (by omega) (by simp) (Ne.symm hb₂A.2.1))
        (hIn (by omega) (by omega) (by omega) (by omega) (by simp) (Ne.symm hb₂A.2.2.2.2))
  · push Not at hb₁A
    have hIn : ∀ {x y : ℤ}, (0 ≤ x ∧ x < 3 ∧ 0 ≤ y ∧ y ≤ 1 ∧ (x ≠ 1 ∨ y ≠ 1)) →
        (x, y) ≠ b₁ →
        (x, y) ∈ (((squareGridGame 3 5).board.erase (1, 2)).erase (1, 1)).erase b₁ := by
      intro x y hDom hb1
      simp only [Finset.mem_erase, ne_eq]
      exact ⟨hb1, fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
    have hM11 : (1, 1) ∈ insert (1, 1) (∅ : Finset (ℤ × ℤ)) := Finset.mem_insert_self _ _
    exact g35_vert32_play_win 0 (by omega)
      (hIn (by omega) (Ne.symm hb₁A.2.2.1)) hM11 (Or.inl ⟨rfl, rfl⟩)
      (hIn (by omega) (Ne.symm hb₁A.1)) (hIn (by omega) (Ne.symm hb₁A.2.2.2.1))
      (hIn (by omega) (Ne.symm hb₁A.2.1)) (hIn (by omega) (Ne.symm hb₁A.2.2.2.2))

/-- **The $G_{3, 5}$ Lemma (Breaker-First, Section 4.3)**: even when Breaker plays first, Maker
can guarantee at least $2$ winning unit squares at threshold $s = 3$ on the $3 \times 5$ grid
`squareGridGame 3 5`. -/
theorem lem_G35_breakerFirst : 2 ≤ (squareGridGame 3 5).scoreBreakerFirst 3 := by
  rw [PositionalGame.scoreBreakerFirst_def]
  refine g35_step_breaker ⟨(0, 0), mem_g35_board (by omega) (by omega) (by omega) (by omega)⟩
    fun b₀ hb₀ ↦ ?_
  have hb₀' : 0 ≤ b₀.1 ∧ b₀.1 < 3 ∧ 0 ≤ b₀.2 ∧ b₀.2 < 5 := by
    change b₀ ∈ squareGridBoard 3 5 at hb₀
    exact mem_squareGridBoard.mp hb₀
  by_cases hy1 : b₀.2 ≤ 1
  · exact g35_case1 hy1
  · by_cases hy3 : 3 ≤ b₀.2
    · rw [← g35_makerScore_erase_map g35FlipY g35FlipY_map_game b₀]
      exact g35_case1 (by simp only [g35FlipY_apply]; omega)
    · have hy2 : b₀.2 = 2 := by omega
      rcases show b₀.1 = 0 ∨ b₀.1 = 1 ∨ b₀.1 = 2 by omega with hx | hx | hx
      · have hEq : b₀ = (0, 2) := Prod.ext hx hy2
        subst hEq; exact g35_case2
      · have hEq : b₀ = (1, 2) := Prod.ext hx hy2
        subst hEq; exact g35_case3
      · have hEq : b₀ = (2, 2) := Prod.ext hx hy2
        subst hEq
        rw [← g35_makerScore_erase_map g35FlipX g35FlipX_map_game (2, 2)]
        rw [show g35FlipX (2, 2) = (0, 2) from by simp]
        exact g35_case2

/-- **The $G_{3, 5}$ Lemma (Maker-First, Section 4.3)**: on `squareGridGame 3 5`,
$\mathrm{SC}(G_{3, 5}, 3) \ge 2$. -/
theorem lem_G35 : 2 ≤ (squareGridGame 3 5).score 3 :=
  lem_G35_breakerFirst.trans ((squareGridGame 3 5).scoreBreakerFirst_le_score 3)

/-! ### Part 3: Section 4.3 Theorem 10 (`\label{thm:SCsquares=3}`, $2n / 15$) -/

private def shiftGridEmb (dx dy : ℤ) : ℤ × ℤ ↪ ℤ × ℤ where
  toFun p := (dx + p.1, dy + p.2)
  inj' _ _ h := by simp only [Prod.mk.injEq] at h; ext <;> omega

@[simp]
private lemma shiftGridEmb_apply (dx dy : ℤ) (p : ℤ × ℤ) :
    shiftGridEmb dx dy p = (dx + p.1, dy + p.2) := rfl

private lemma map_unitSquare_shiftGridEmb (dx dy i j : ℤ) :
    (unitSquare i j).map (shiftGridEmb dx dy) = unitSquare (dx + i) (dy + j) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_map, mem_unitSquare, shiftGridEmb_apply, Prod.exists, Prod.mk.injEq]
  refine ⟨by rintro ⟨a, b, h, rfl, rfl⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
    fun h ↦ ⟨x - dx, y - dy, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, by omega, by omega⟩⟩

/-- **Theorem 10 (`\label{thm:SCsquares=3}`, General Finite Planar Grid)**: tiling
$(R / 3) \times (C / 5)$ vertex-disjoint $3 \times 5$ subgrids inside `squareGridGame R C` via
`lem_G35_breakerFirst` yields $2 n \le 15 \cdot \mathrm{scoreBreakerFirst}(G_{R, C}, 3) +
6 R + 2 C$, $2 n \le 15 \cdot \mathrm{SC}(G_{R, C}, 3) + 6 R + 2 C$, and the dual $s = 2$ upper
bound $15 \cdot \mathrm{SC}(G_{R, C}, 2) \le 13 n + 6 R + 2 C$ for all $R, C \in \mathbb{N}$. -/
theorem thm_SCsquares_eq_3 (R C : ℕ) :
    2 * (squareGridGame R C).numWinningSets ≤
      15 * (squareGridGame R C).scoreBreakerFirst 3 + 6 * R + 2 * C ∧
    2 * (squareGridGame R C).numWinningSets ≤
      15 * (squareGridGame R C).score 3 + 6 * R + 2 * C ∧
    15 * (squareGridGame R C).score 2 ≤
      13 * (squareGridGame R C).numWinningSets + 6 * R + 2 * C := by
  let A := R / 3
  let B := C / 5
  let I : Finset (ℕ × ℕ) := Finset.range A ×ˢ Finset.range B
  let sub : ℕ × ℕ → PositionalGame (ℤ × ℤ) := fun p ↦
    (squareGridGame 3 5).map (shiftGridEmb (3 * p.1) (5 * p.2))
  have hBoard : ∀ p ∈ I, (sub p).board ⊆ (squareGridGame R C).board := by
    rintro ⟨a, b⟩ hp v hv
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    change v ∈ (squareGridGame 3 5).board.map (shiftGridEmb (3 * a) (5 * b)) at hv
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.mp hv
    change (x, y) ∈ squareGridBoard 3 5 at hxy
    rw [mem_squareGridBoard] at hxy
    change shiftGridEmb (3 * a) (5 * b) (x, y) ∈ squareGridBoard R C
    rw [mem_squareGridBoard, shiftGridEmb_apply]
    have hA : 3 * A ≤ R := Nat.mul_div_le R 3
    have hB : 5 * B ≤ C := Nat.mul_div_le C 5
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hBoardDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ (sub p).board) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    change Disjoint (sub (a₁, b₁)).board (sub (a₂, b₂)).board
    rw [Finset.disjoint_left]
    intro v h1 h2
    change v ∈ (squareGridGame 3 5).board.map (shiftGridEmb (3 * a₁) (5 * b₁)) at h1
    change v ∈ (squareGridGame 3 5).board.map (shiftGridEmb (3 * a₂) (5 * b₂)) at h2
    obtain ⟨⟨x₁, y₁⟩, hxy₁, hEq₁⟩ := Finset.mem_map.mp h1
    obtain ⟨⟨x₂, y₂⟩, hxy₂, hEq₂⟩ := Finset.mem_map.mp h2
    change (x₁, y₁) ∈ squareGridBoard 3 5 at hxy₁
    change (x₂, y₂) ∈ squareGridBoard 3 5 at hxy₂
    rw [mem_squareGridBoard] at hxy₁ hxy₂
    have hEq := hEq₁.trans hEq₂.symm
    simp only [shiftGridEmb_apply, Prod.mk.injEq] at hEq
    exact hne (Prod.ext (by omega) (by omega))
  have hWin : ∀ p ∈ I, (sub p).winningSets ⊆ (squareGridGame R C).winningSets := by
    rintro ⟨a, b⟩ hp e he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    change e ∈ (squareGridGame 3 5).winningSets.map
      (PositionalGame.finsetEmb (shiftGridEmb (3 * a) (5 * b))) at he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    change e₀ ∈ squareGridWinningSets 3 5 at he₀
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_squareGridWinningSets.mp he₀
    change (unitSquare i j).map (shiftGridEmb (3 * a) (5 * b)) ∈ squareGridWinningSets R C
    rw [map_unitSquare_shiftGridEmb, mem_squareGridWinningSets]
    have hA : 3 * A ≤ R := Nat.mul_div_le R 3
    have hB : 5 * B ≤ C := Nat.mul_div_le C 5
    refine ⟨3 * a + i, by omega, 5 * b + j, by omega, ?_⟩
    push_cast; rfl
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ (sub p).winningSets) := by
    rintro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (sub p₁).winningSets (sub p₂).winningSets
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    change e ∈ (squareGridGame 3 5).winningSets.map
      (PositionalGame.finsetEmb (shiftGridEmb (3 * p₁.1) (5 * p₁.2))) at he₁
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he₁
    change e₀ ∈ squareGridWinningSets 3 5 at he₀
    obtain ⟨i, _, j, _, rfl⟩ := mem_squareGridWinningSets.mp he₀
    have hv₀ : ((i : ℤ), (j : ℤ)) ∈ unitSquare i j := mem_unitSquare.mpr (Or.inl rfl)
    have hvIn : shiftGridEmb (3 * p₁.1) (5 * p₁.2) (i, j) ∈
        (unitSquare i j).map (shiftGridEmb (3 * p₁.1) (5 * p₁.2)) :=
      Finset.mem_map_of_mem _ hv₀
    have hv1 : shiftGridEmb (3 * p₁.1) (5 * p₁.2) (i, j) ∈ (sub p₁).board :=
      (sub p₁).winningSets_subset_board _ he₁ hvIn
    have hv2 : shiftGridEmb (3 * p₁.1) (5 * p₁.2) (i, j) ∈ (sub p₂).board :=
      (sub p₂).winningSets_subset_board _ he₂ hvIn
    exact Finset.disjoint_left.mp (hBoardDisj hp₁ hp₂ hne) hv1 hv2
  have hSum := (squareGridGame R C).le_scoreBreakerFirst_of_disjoint_subgames I sub 3
    hBoard hBoardDisj hWin hWinDisj
  have hTerm : ∀ p ∈ I, 2 ≤ (sub p).scoreBreakerFirst 3 := fun p _ ↦ by
    dsimp only [sub]
    rw [PositionalGame.scoreBreakerFirst_map]
    exact lem_G35_breakerFirst
  have hTile : 2 * (A * B) ≤ (squareGridGame R C).scoreBreakerFirst 3 := by
    have h1 : 2 * (A * B) ≤ ∑ p ∈ I, (sub p).scoreBreakerFirst 3 := by
      have hConst : ∑ _ ∈ I, (2 : ℕ) ≤ ∑ p ∈ I, (sub p).scoreBreakerFirst 3 :=
        Finset.sum_le_sum hTerm
      simpa [I, Finset.card_product, Finset.card_range, Nat.mul_assoc, Nat.mul_comm] using hConst
    exact h1.trans hSum
  have hNum : (squareGridGame R C).numWinningSets ≤ 15 * (A * B) + 3 * R + C := by
    rw [squareGridGame_numWinningSets]
    have hDivR := Nat.div_add_mod R 3
    have hModR := Nat.mod_lt R (by omega : 0 < 3)
    have hDivC := Nat.div_add_mod C 5
    have hModC := Nat.mod_lt C (by omega : 0 < 5)
    by_cases hRC0 : R = 0 ∨ C = 0
    · rcases hRC0 with rfl | rfl <;> simp
    · push Not at hRC0
      have hC1 : C - 1 ≤ 5 * B + 3 := by dsimp only [B]; omega
      by_cases hR3 : R % 3 = 0
      · have hR1 : R - 1 ≤ 3 * A := by dsimp only [A]; omega
        calc (R - 1) * (C - 1)
            ≤ (3 * A) * (5 * B + 3) := Nat.mul_le_mul hR1 hC1
          _ = 15 * (A * B) + 3 * (3 * A) := by ring
          _ ≤ 15 * (A * B) + 3 * R + C := by omega
      · have hR1 : R - 1 ≤ 3 * A + 1 := by dsimp only [A]; omega
        have h9A : 9 * A ≤ 3 * R - 3 := by dsimp only [A]; omega
        have h5B : 5 * B ≤ C := by dsimp only [B]; omega
        calc (R - 1) * (C - 1)
            ≤ (3 * A + 1) * (5 * B + 3) := Nat.mul_le_mul hR1 hC1
          _ = 15 * (A * B) + 9 * A + 5 * B + 3 := by ring
          _ ≤ 15 * (A * B) + 3 * R + C := by omega
  have hBF : 2 * (squareGridGame R C).numWinningSets ≤
      15 * (squareGridGame R C).scoreBreakerFirst 3 + 6 * R + 2 * C := by omega
  have hSc : 2 * (squareGridGame R C).numWinningSets ≤
      15 * (squareGridGame R C).score 3 + 6 * R + 2 * C :=
    hBF.trans (by have := (squareGridGame R C).scoreBreakerFirst_le_score 3; omega)
  have hDual := (squareGridGame R C).obs_one_exact_duality
    (squareGridGame_isUniform R C) (s := 2) (by omega)
  rw [show 4 + 1 - 2 = 3 by omega] at hDual
  exact ⟨hBF, hSc, by omega⟩

/-- **Theorem 10 (`\label{thm:SCsquares=3}`, asymptotic $2n / 15$ and dual $13n / 15$ form)**:
for every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $R, C \ge N_0$,
$(2 / 15 - \varepsilon) \cdot n \le \mathrm{SC}(G_{R, C}, 3)$ and
$\mathrm{SC}(G_{R, C}, 2) \le (13 / 15 + \varepsilon) \cdot n$. -/
theorem thm_SCsquares_eq_3_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (2 / 15 - ε) * ((squareGridGame R C).numWinningSets : ℝ) ≤
        ((squareGridGame R C).score 3 : ℝ) ∧
      ((squareGridGame R C).score 2 : ℝ) ≤
        (13 / 15 + ε) * ((squareGridGame R C).numWinningSets : ℝ) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (24 / (15 * ε) + 2)
  refine ⟨M + 2, fun R C hR hC ↦ ?_⟩
  have hThm := thm_SCsquares_eq_3 R C
  have hNat3 : (2 * (squareGridGame R C).numWinningSets : ℝ) ≤
      15 * ((squareGridGame R C).score 3 : ℝ) + 6 * (R : ℝ) + 2 * (C : ℝ) := by
    exact_mod_cast hThm.2.1
  have hNat2 : (15 * ((squareGridGame R C).score 2 : ℝ)) ≤
      13 * ((squareGridGame R C).numWinningSets : ℝ) + 6 * (R : ℝ) + 2 * (C : ℝ) := by
    exact_mod_cast hThm.2.2
  have hR2 : 2 ≤ R := by omega
  have hC2 : 2 ≤ C := by omega
  have hNumEq : ((squareGridGame R C).numWinningSets : ℝ) =
      ((R - 1 : ℕ) : ℝ) * ((C - 1 : ℕ) : ℝ) := by
    rw [squareGridGame_numWinningSets]; push_cast; rfl
  have hRSub : (R : ℝ) ≤ 2 * ((R - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : R ≤ 2 * (R - 1))
  have hCSub : (C : ℝ) ≤ 2 * ((C - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : C ≤ 2 * (C - 1))
  have hMR : (M : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ R - 1)
  have hMC : (M : ℝ) ≤ ((C - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ C - 1)
  have hDiv : 24 / (15 * ε) < (M : ℝ) := by linarith
  have h15ε : (0 : ℝ) < 15 * ε := by positivity
  have hMulM : 24 < 15 * ε * (M : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀' h15ε).mp hDiv
  have h24R : 24 ≤ 15 * ε * ((R - 1 : ℕ) : ℝ) := by nlinarith
  have h24C : 24 ≤ 15 * ε * ((C - 1 : ℕ) : ℝ) := by nlinarith
  have hErr : 6 * (R : ℝ) + 2 * (C : ℝ) ≤
      15 * ε * ((squareGridGame R C).numWinningSets : ℝ) := by
    rw [hNumEq]
    have hR1 : (0 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hC1 : (0 : ℝ) ≤ ((C - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h12 : 24 * ((R - 1 : ℕ) : ℝ) ≤
        15 * ε * ((C - 1 : ℕ) : ℝ) * ((R - 1 : ℕ) : ℝ) := by nlinarith
    have h8 : 8 * ((C - 1 : ℕ) : ℝ) ≤
        15 * ε * ((R - 1 : ℕ) : ℝ) * ((C - 1 : ℕ) : ℝ) := by nlinarith
    calc 6 * (R : ℝ) + 2 * (C : ℝ)
        ≤ 6 * (2 * ((R - 1 : ℕ) : ℝ)) + 2 * (2 * ((C - 1 : ℕ) : ℝ)) := by linarith
      _ = 12 * ((R - 1 : ℕ) : ℝ) + 4 * ((C - 1 : ℕ) : ℝ) := by ring
      _ ≤ (15 / 2 * ε * ((C - 1 : ℕ) : ℝ) * ((R - 1 : ℕ) : ℝ)) +
          (15 / 2 * ε * ((R - 1 : ℕ) : ℝ) * ((C - 1 : ℕ) : ℝ)) := by linarith
      _ = 15 * ε * (((R - 1 : ℕ) : ℝ) * ((C - 1 : ℕ) : ℝ)) := by ring
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2603_05007
