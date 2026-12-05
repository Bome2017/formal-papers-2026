module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Daniel P. Johnston, Sandi
   Klavžar, "Domination game and total domination game played on Sierpiński graphs",
   arXiv:2608.21225, https://arxiv.org/abs/2608.21225. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DominationGame.Basic
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.Complete

/-!
# Domination and Total Domination Game Lower Bounds on $S_p^2 \mid \mathrm{Ex}(S_p^2)$

Cluster-tracking Dominator-pass lower-bound engine and sharp lower bounds for both the ordinary
domination game and the total domination game (including their Dominator-pass variants) played on
the two-dimensional classical Sierpiński graph
$S_p^2 = ((⊤ : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;p)).\mathrm{sierpinskiGraph}\;2)$ with the
extreme vertex set $\mathrm{Ex}(S_p^2)$ pre-dominated.

## Main declarations

- **Ordinary domination game on $S_p^2 \mid \mathrm{Ex}(S_p^2)$**:
  `Papers.arxiv_2608_21225.dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.dominatorPassStallerGameDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiExtremeSet`, and
  `Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiExtremeSet`.
- **Total domination game on $S_p^2 \mid \mathrm{Ex}(S_p^2)$**:
  `Papers.arxiv_2608_21225.dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.stallerGameTotalDominationNumberFrom_sierpinskiExtremeSet`, and
`Papers.arxiv_2608_21225.dominatorPassStallerGameTotalDominationNumberFrom_sierpinskiExtremeSet`.

## Source correspondence

Corresponds to `arXiv:2608.21225` (`main.tex`):
- Lemma 3.2:
  `Papers.arxiv_2608_21225.dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.dominatorPassStallerGameDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.gameDominationNumberFrom_sierpinskiExtremeSet`, and
  `Papers.arxiv_2608_21225.stallerGameDominationNumberFrom_sierpinskiExtremeSet`.
- Lemma 4.1:
  `Papers.arxiv_2608_21225.dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.gameTotalDominationNumberFrom_sierpinskiExtremeSet`,
  `Papers.arxiv_2608_21225.stallerGameTotalDominationNumberFrom_sierpinskiExtremeSet`, and
`Papers.arxiv_2608_21225.dominatorPassStallerGameTotalDominationNumberFrom_sierpinskiExtremeSet`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21225

open SimpleGraph

/-! ### 1. Pair-Word Neighborhood Helpers in $S_p^2$ -/

section PairWordHelpers

private def pairWord {p : ℕ} (a b : Fin p) : Fin 2 → Fin p := fun t ↦ if t = 0 then a else b

@[simp] private lemma pairWord_zero {p : ℕ} (a b : Fin p) : pairWord a b 0 = a := rfl
@[simp] private lemma pairWord_one {p : ℕ} (a b : Fin p) : pairWord a b 1 = b := rfl

private lemma pairWord_eta {p : ℕ} (u : Fin 2 → Fin p) : pairWord (u 0) (u 1) = u := by
  ext t; fin_cases t <;> rfl

private lemma pairWord_self_eq_extreme {p : ℕ} (i : Fin p) :
    pairWord i i = sierpinskiExtreme p 2 i := by
  ext t; fin_cases t <;> simp

@[simp] private lemma pairWord_inj {p : ℕ} {a b c d : Fin p} :
    pairWord a b = pairWord c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

private lemma pairWord_mem_extremeSet_iff {p : ℕ} {a b : Fin p} :
    pairWord a b ∈ sierpinskiExtremeSet p 2 ↔ a = b := by
  rw [mem_sierpinskiExtremeSet]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hab ↦ ⟨a, by rw [hab, pairWord_self_eq_extreme]⟩⟩
  have h0 : i = a := by simpa using congr_fun hi 0
  have h1 : i = b := by simpa using congr_fun hi 1
  exact h0.symm.trans h1

private lemma sierpinskiGraph_two_adj_iff {p : ℕ} {u v : Fin 2 → Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v ↔
      (u 0 = v 0 ∧ u 1 ≠ v 1) ∨ (u 0 ≠ v 0 ∧ u 1 = v 0 ∧ v 1 = u 0) := by
  rw [sierpinskiGraph_top_adj]
  constructor
  · rintro ⟨h, hlt, hne, hgt⟩
    fin_cases h
    · exact Or.inr ⟨hne, hgt 1 (by decide)⟩
    · exact Or.inl ⟨hlt 0 (by decide), hne⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · refine ⟨1, fun t ht ↦ ?_, h1, fun t ht ↦ absurd ht (by omega)⟩
      have ht0 : t = 0 := by omega
      rw [ht0]; exact h0
    · refine ⟨0, fun t ht ↦ absurd ht (by simp), h0, fun t ht ↦ ?_⟩
      have ht1 : t = 1 := by omega
      rw [ht1]; exact ⟨h1, h2⟩

private lemma mem_closedNeighborSet_sierpinskiGraph_two {p : ℕ} {u v : Fin 2 → Fin p} :
    v ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet u ↔
      v 0 = u 0 ∨ (u 0 ≠ u 1 ∧ v = pairWord (u 1) (u 0)) := by
  rw [mem_closedNeighborSet, sierpinskiGraph_two_adj_iff]
  constructor
  · rintro (rfl | ⟨h0, _⟩ | ⟨h0, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inl h0.symm
    · refine Or.inr ⟨by rw [h1]; exact h0, ?_⟩
      rw [← pairWord_eta v, h1, h2]
  · rintro (h0 | ⟨hne, rfl⟩)
    · by_cases h1 : v 1 = u 1
      · left; rw [← pairWord_eta v, ← pairWord_eta u, h0, h1]
      · exact Or.inr (Or.inl ⟨h0.symm, Ne.symm h1⟩)
    · exact Or.inr (Or.inr ⟨hne, rfl, rfl⟩)

private lemma mem_neighborSet_sierpinskiGraph_two {p : ℕ} {u v : Fin 2 → Fin p} :
    v ∈ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet u ↔
      (u 0 = v 0 ∧ u 1 ≠ v 1) ∨ (u 0 ≠ v 0 ∧ u 1 = v 0 ∧ v 1 = u 0) := by
  rw [mem_neighborSet, sierpinskiGraph_two_adj_iff]

private lemma card_univ_sdiff_fin {p : ℕ} (S : Finset (Fin p)) :
    (Finset.univ \ S).card = p - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

end PairWordHelpers

/-! ### 2. Cluster-Tracking Invariant and Dominator-Pass Engine on $S_p^2$ -/

section DominatorPassEngine

private def covSetOf {V : Type*} (A₀ : Set V) (cov : V → Set V) (P : Finset V) : Set V :=
  A₀ ∪ ⋃ v ∈ (P : Set V), cov v

private lemma covSetOf_empty {V : Type*} (A₀ : Set V) (cov : V → Set V) :
    covSetOf A₀ cov ∅ = A₀ := by simp [covSetOf]

private lemma covSetOf_insert {V : Type*} [DecidableEq V] (A₀ : Set V) (cov : V → Set V)
    (P : Finset V) (w : V) :
    covSetOf A₀ cov (insert w P) = covSetOf A₀ cov P ∪ cov w := by
  ext z; simp only [covSetOf, Finset.coe_insert, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion,
    Finset.mem_coe]
  constructor
  · rintro (hA | ⟨v, rfl | hv, hz⟩)
    · exact Or.inl (Or.inl hA)
    · exact Or.inr hz
    · exact Or.inl (Or.inr ⟨v, hv, hz⟩)
  · rintro ((hA | ⟨v, hv, hz⟩) | hz)
    · exact Or.inl hA
    · exact Or.inr ⟨v, Or.inr hv, hz⟩
    · exact Or.inr ⟨w, Or.inl rfl, hz⟩

private lemma notMem_of_not_cov_subset {V : Type*} {A₀ : Set V} {cov : V → Set V} {P : Finset V}
    {w : V} (hw : ¬ cov w ⊆ covSetOf A₀ cov P) : w ∉ P := fun hm ↦
  hw fun _ hz ↦ Or.inr (Set.mem_biUnion hm hz)

private lemma le_dominatorPass_of_inv {V : Type*} [DecidableEq V]
    {cov : V → Set V} {valD valS : Set V → ℕ} {A₀ : Set V} {M : ℕ}
    {InvD InvS : Finset V → Prop}
    (hstepS : ∀ {A : Set V} {v : V}, ¬ cov v ⊆ A → 1 + valD (A ∪ cov v) ≤ valS A)
    (hstepD : ∀ {A : Set V}, (∃ v : V, ¬ cov v ⊆ A) →
      valD A = valS A ∨ ∃ w : V, ¬ cov w ⊆ A ∧ valD A = 1 + valS (A ∪ cov w))
    (h0 : InvD ∅)
    (hpass : ∀ P, P.card < M → InvD P → InvS P)
    (hd : ∀ P w, P.card + 1 < M → InvD P → ¬ cov w ⊆ covSetOf A₀ cov P → InvS (insert w P))
    (hs : ∀ P, P.card < M → InvS P → ∃ v,
      ¬ cov v ⊆ covSetOf A₀ cov P ∧ (P.card + 1 < M → InvD (insert v P))) :
    M ≤ valD A₀ := by
  suffices ∀ k : ℕ, k ≤ M → ∀ P : Finset V, P.card = M - k →
      (InvS P → k ≤ valS (covSetOf A₀ cov P)) ∧ (InvD P → k ≤ valD (covSetOf A₀ cov P)) by
    simpa [covSetOf_empty] using (this M le_rfl ∅ (by simp)).2 h0
  intro k; induction k with
  | zero => intro _ _ _; exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩
  | succ k ih =>
    intro hk P hPcard
    have hltM : P.card < M := by omega
    have hS : InvS P → k + 1 ≤ valS (covSetOf A₀ cov P) := fun hInvS ↦ by
      obtain ⟨v, hv, hvInv⟩ := hs P hltM hInvS
      have hcard' : (insert v P).card = P.card + 1 :=
        Finset.card_insert_of_notMem (notMem_of_not_cov_subset hv)
      have hstep := hstepS hv
      rw [← covSetOf_insert] at hstep
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hih := (ih (by omega) (insert v P) (by omega)).2 (hvInv (by omega)); omega
    refine ⟨hS, fun hInvD ↦ ?_⟩
    have hInvS : InvS P := hpass P hltM hInvD
    obtain ⟨v₀, hv₀, _⟩ := hs P hltM hInvS
    rcases hstepD ⟨v₀, hv₀⟩ with hp_eq | ⟨w, hw, hw_eq⟩
    · exact (hS hInvS).trans_eq hp_eq.symm
    · rw [← covSetOf_insert] at hw_eq
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hcard' : (insert w P).card = P.card + 1 :=
          Finset.card_insert_of_notMem (notMem_of_not_cov_subset hw)
        have hih := (ih (by omega) (insert w P) (by omega)).1 (hd P w (by omega) hInvD hw)
        omega

private def touchedClusters {p : ℕ} (P : Finset (Fin 2 → Fin p)) : Finset (Fin p) :=
  P.image fun v ↦ v 0

private lemma touchedClusters_empty {p : ℕ} :
    touchedClusters (∅ : Finset (Fin 2 → Fin p)) = ∅ := rfl

private lemma touchedClusters_insert {p : ℕ} [DecidableEq (Fin 2 → Fin p)]
    (P : Finset (Fin 2 → Fin p)) (w : Fin 2 → Fin p) :
    touchedClusters (insert w P) = insert (w 0) (touchedClusters P) :=
  Finset.image_insert _ _ _

private def clusterInvD {p : ℕ} (P : Finset (Fin 2 → Fin p)) : Prop :=
  2 * (touchedClusters P).card ≤ P.card ∨
    ∃ c ∈ touchedClusters P, 2 * (touchedClusters P).card ≤ P.card + 1 ∧
      ∀ v ∈ P, v 0 = c → v 1 = c

private def clusterInvS {p : ℕ} (P : Finset (Fin 2 → Fin p)) : Prop :=
  P = ∅ ∨
    (1 ≤ (touchedClusters P).card ∧ 2 * (touchedClusters P).card ≤ P.card + 1) ∨
    ∃ c ∈ touchedClusters P, 2 ≤ (touchedClusters P).card ∧
      2 * (touchedClusters P).card ≤ P.card + 2 ∧ ∀ v ∈ P, v 0 = c → v 1 = c

private lemma clusterInvD_empty {p : ℕ} : clusterInvD (∅ : Finset (Fin 2 → Fin p)) :=
  Or.inl (by simp [touchedClusters_empty])

private lemma clusterInvD_to_clusterInvS {p : ℕ} {P : Finset (Fin 2 → Fin p)}
    (h : clusterInvD P) : clusterInvS P := by
  rcases h with h1 | ⟨c, hc, h1, _⟩
  · by_cases hemp : P = ∅
    · exact Or.inl hemp
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      exact Or.inr (Or.inl ⟨Finset.card_pos.mpr ⟨v 0, Finset.mem_image_of_mem _ hv⟩, by omega⟩)
  · exact Or.inr (Or.inl ⟨Finset.card_pos.mpr ⟨c, hc⟩, h1⟩)

private lemma clusterInvD_insert {p : ℕ} [DecidableEq (Fin 2 → Fin p)]
    {P : Finset (Fin 2 → Fin p)} {w : Fin 2 → Fin p} (h : clusterInvD P) (hw : w ∉ P) :
    clusterInvS (insert w P) := by
  have hP' : (insert w P).card = P.card + 1 := Finset.card_insert_of_notMem hw
  by_cases hwS : w 0 ∈ touchedClusters P
  · have hS' : touchedClusters (insert w P) = touchedClusters P := by
      rw [touchedClusters_insert, Finset.insert_eq_of_mem hwS]
    have hpos : 1 ≤ (touchedClusters P).card := Finset.card_pos.mpr ⟨w 0, hwS⟩
    refine Or.inr (Or.inl ⟨hS' ▸ hpos, ?_⟩)
    rw [hS', hP']; rcases h with h1 | ⟨_, _, h1, _⟩ <;> omega
  · have hS'c : (touchedClusters (insert w P)).card = (touchedClusters P).card + 1 := by
      rw [touchedClusters_insert, Finset.card_insert_of_notMem hwS]
    rcases h with h1 | ⟨c, hc, h1, honly⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have hpos : 1 ≤ (touchedClusters P).card := Finset.card_pos.mpr ⟨c, hc⟩
      have hwc : w 0 ≠ c := fun heq ↦ hwS (heq ▸ hc)
      refine Or.inr (Or.inr ⟨c, ?_, by omega, by omega, fun v hv hvc ↦ ?_⟩)
      · rw [touchedClusters_insert]; exact Finset.mem_insert_of_mem hc
      · rcases Finset.mem_insert.mp hv with rfl | hvP
        · exact absurd hvc hwc
        · exact honly v hvP hvc

private lemma cross_card_le_of_forall_mem {p : ℕ} {A B : Finset (Fin p)}
    {P : Finset (Fin 2 → Fin p)} (h : ∀ i ∈ A, ∀ q ∈ B, pairWord i q ∈ P) :
    A.card * B.card ≤ P.card := by
  let emb : Fin p × Fin p ↪ (Fin 2 → Fin p) :=
    ⟨fun x ↦ pairWord x.1 x.2, fun x y heq ↦ by
      obtain ⟨h1, h2⟩ := pairWord_inj.mp heq; exact Prod.ext h1 h2⟩
  have hsub : (A ×ˢ B).map emb ⊆ P := fun u hu ↦ by
    obtain ⟨⟨i, q⟩, hiq, rfl⟩ := Finset.mem_map.mp hu
    exact h i (Finset.mem_product.mp hiq).1 q (Finset.mem_product.mp hiq).2
  simpa [Finset.card_map, Finset.card_product] using Finset.card_le_card hsub

private lemma cross_plus_c_card_le {p : ℕ} {P : Finset (Fin 2 → Fin p)} {c : Fin p}
    (hc : c ∈ touchedClusters P)
    (h : ∀ i ∈ (touchedClusters P).erase c, ∀ q ∈ Finset.univ \ touchedClusters P,
      pairWord i q ∈ P) :
    ((touchedClusters P).card - 1) * (p - (touchedClusters P).card) + 1 ≤ P.card := by
  classical
  obtain ⟨u₀, hu₀P, hu₀c⟩ := Finset.mem_image.mp hc
  let emb : Fin p × Fin p ↪ (Fin 2 → Fin p) :=
    ⟨fun x ↦ pairWord x.1 x.2, fun x y heq ↦ by
      obtain ⟨h1, h2⟩ := pairWord_inj.mp heq; exact Prod.ext h1 h2⟩
  let M : Finset (Fin 2 → Fin p) :=
    (((touchedClusters P).erase c) ×ˢ (Finset.univ \ touchedClusters P)).map emb
  have hu₀M : u₀ ∉ M := fun hm ↦ by
    obtain ⟨⟨i, _⟩, hiq, rfl⟩ := Finset.mem_map.mp hm
    exact (Finset.mem_erase.mp (Finset.mem_product.mp hiq).1).1 hu₀c
  have hsub : insert u₀ M ⊆ P := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hvM
    · exact hu₀P
    · obtain ⟨⟨i, q⟩, hiq, rfl⟩ := Finset.mem_map.mp hvM
      exact h i (Finset.mem_product.mp hiq).1 q (Finset.mem_product.mp hiq).2
  have hMcard : M.card = ((touchedClusters P).card - 1) * (p - (touchedClusters P).card) := by
    rw [Finset.card_map, Finset.card_product, Finset.card_erase_of_mem hc, card_univ_sdiff_fin]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu₀M, hMcard] at hle
  omega

private lemma pairWord_qi_notMem_closed {p : ℕ} {P : Finset (Fin 2 → Fin p)} {i q : Fin p}
    (hiq : i ≠ q) (hqS : q ∉ touchedClusters P) (hnotP : pairWord i q ∉ P) :
    pairWord q i ∉
      covSetOf (sierpinskiExtremeSet p 2)
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet P := by
  rintro (hEx | hU)
  · exact hiq (pairWord_mem_extremeSet_iff.mp hEx).symm
  · obtain ⟨u, huP, hmem⟩ := Set.mem_iUnion₂.mp hU
    rcases mem_closedNeighborSet_sierpinskiGraph_two.mp hmem with h0 | ⟨_, heq⟩
    · rw [pairWord_zero] at h0
      exact hqS (h0 ▸ Finset.mem_image_of_mem _ huP)
    · have hu_eq : u = pairWord i q := by
        rw [← pairWord_eta u]
        obtain ⟨h1, h2⟩ := pairWord_inj.mp heq.symm
        rw [h2, h1]
      exact hnotP (hu_eq ▸ huP)

private lemma pairWord_qi_notMem_open {p : ℕ} {P : Finset (Fin 2 → Fin p)} {i q : Fin p}
    (hiq : i ≠ q) (hqS : q ∉ touchedClusters P) (hnotP : pairWord i q ∉ P) :
    pairWord q i ∉
      covSetOf (sierpinskiExtremeSet p 2)
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet P := fun h ↦
  pairWord_qi_notMem_closed hiq hqS hnotP <| h.imp id fun hU ↦ by
    obtain ⟨u, huP, hmem⟩ := Set.mem_iUnion₂.mp hU
    exact Set.mem_biUnion huP ((mem_closedNeighborSet _ _ _).mpr (Or.inr hmem))

private lemma exists_two_outside_touchedClusters {p : ℕ} {P : Finset (Fin 2 → Fin p)}
    (ht : (touchedClusters P).card ≤ p - 2) (hp : 3 ≤ p) :
    ∃ q₀ q₁ : Fin p, q₀ ∉ touchedClusters P ∧ q₁ ∉ touchedClusters P ∧ q₀ ≠ q₁ := by
  have hc : 1 < (Finset.univ \ touchedClusters P).card := by
    rw [card_univ_sdiff_fin]; omega
  obtain ⟨q₀, hq₀, q₁, hq₁, hne⟩ := Finset.one_lt_card.mp hc
  exact ⟨q₀, q₁, (Finset.mem_sdiff.mp hq₀).2, (Finset.mem_sdiff.mp hq₁).2, hne⟩

private lemma clusterInvS_witness_closed {p : ℕ} [DecidableEq (Fin 2 → Fin p)] (hp : 3 ≤ p)
    (P : Finset (Fin 2 → Fin p))
    (hcase : P = ∅ ∨
      (1 ≤ (touchedClusters P).card ∧ (touchedClusters P).card ≤ p - 2 ∧
        2 * (touchedClusters P).card ≤ P.card + 1) ∨
      ∃ c ∈ touchedClusters P, 2 ≤ (touchedClusters P).card ∧
        2 * (touchedClusters P).card ≤ P.card + 2 ∧ (∀ v ∈ P, v 0 = c → v 1 = c) ∧
        ((∃ i ∈ (touchedClusters P).erase c, ∃ q ∈ Finset.univ \ touchedClusters P,
          pairWord i q ∉ P) ∨ (touchedClusters P).card ≤ p - 2)) :
    ∃ v z : Fin 2 → Fin p,
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj v z ∧
      z ∉ covSetOf (sierpinskiExtremeSet p 2)
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet P ∧
      clusterInvD (insert v P) := by
  rcases hcase with rfl | ⟨ht1, htp2, h2t⟩ | ⟨c, hc, ht2, h2t, honly, hsubcase⟩
  · let c₀ : Fin p := ⟨0, by omega⟩
    let c₁ : Fin p := ⟨1, by omega⟩
    have hc01 : c₀ ≠ c₁ := by simp [c₀, c₁]
    refine ⟨pairWord c₀ c₀, pairWord c₀ c₁,
      sierpinskiGraph_two_adj_iff.mpr (Or.inl ⟨rfl, hc01⟩), fun hm ↦ ?_,
      Or.inr ⟨c₀, by simp [touchedClusters], by simp [touchedClusters], fun v hv _ ↦ ?_⟩⟩
    · rw [covSetOf_empty] at hm; exact hc01 (pairWord_mem_extremeSet_iff.mp hm)
    · rw [Finset.mem_singleton.mp hv]; rfl
  · by_cases hex : ∃ i ∈ touchedClusters P, ∃ q ∈ Finset.univ \ touchedClusters P,
        pairWord i q ∉ P
    · obtain ⟨i, hiS, q, hqU, hnotP⟩ := hex
      have hqS : q ∉ touchedClusters P := (Finset.mem_sdiff.mp hqU).2
      have hiq : i ≠ q := fun h ↦ hqS (h ▸ hiS)
      refine ⟨pairWord i q, pairWord q i,
        sierpinskiGraph_two_adj_iff.mpr (Or.inr ⟨hiq, rfl, rfl⟩),
        pairWord_qi_notMem_closed hiq hqS hnotP, Or.inl ?_⟩
      rw [touchedClusters_insert, pairWord_zero, Finset.insert_eq_of_mem hiS,
        Finset.card_insert_of_notMem hnotP]
      omega
    · push Not at hex
      obtain ⟨q₀, q₁, hq₀S, hq₁S, hq01⟩ := exists_two_outside_touchedClusters htp2 hp
      have hnotP0 : pairWord q₀ q₀ ∉ P := fun hm ↦ hq₀S (Finset.mem_image_of_mem _ hm)
      have hnotP01 : pairWord q₁ q₀ ∉ P := fun hm ↦ hq₁S (Finset.mem_image_of_mem _ hm)
      have hprod := cross_card_le_of_forall_mem hex
      rw [card_univ_sdiff_fin] at hprod
      have hmul : 2 * (touchedClusters P).card ≤
          (touchedClusters P).card * (p - (touchedClusters P).card) := by
        calc 2 * (touchedClusters P).card = (touchedClusters P).card * 2 := Nat.mul_comm _ _
          _ ≤ (touchedClusters P).card * (p - (touchedClusters P).card) :=
            Nat.mul_le_mul_left _ (by omega)
      refine ⟨pairWord q₀ q₀, pairWord q₀ q₁,
        sierpinskiGraph_two_adj_iff.mpr (Or.inl ⟨rfl, hq01⟩),
        pairWord_qi_notMem_closed hq01.symm hq₀S hnotP01, Or.inr ⟨q₀, ?_, ?_, fun v hv hv0 ↦ ?_⟩⟩
      · rw [touchedClusters_insert]; exact Finset.mem_insert_self _ _
      · rw [touchedClusters_insert, pairWord_zero, Finset.card_insert_of_notMem hq₀S,
          Finset.card_insert_of_notMem hnotP0]; omega
      · rcases Finset.mem_insert.mp hv with rfl | hvP
        · rfl
        · exact absurd (hv0 ▸ Finset.mem_image_of_mem _ hvP) hq₀S
  · by_cases hex : ∃ i ∈ (touchedClusters P).erase c, ∃ q ∈ Finset.univ \ touchedClusters P,
        pairWord i q ∉ P
    · obtain ⟨i, hiE, q, hqU, hnotP⟩ := hex
      obtain ⟨hic, hiS⟩ := Finset.mem_erase.mp hiE
      have hqS : q ∉ touchedClusters P := (Finset.mem_sdiff.mp hqU).2
      have hiq : i ≠ q := fun h ↦ hqS (h ▸ hiS)
      refine ⟨pairWord i q, pairWord q i,
        sierpinskiGraph_two_adj_iff.mpr (Or.inr ⟨hiq, rfl, rfl⟩),
        pairWord_qi_notMem_closed hiq hqS hnotP, Or.inr ⟨c, ?_, ?_, fun v hv hvc ↦ ?_⟩⟩
      · rw [touchedClusters_insert, pairWord_zero, Finset.insert_eq_of_mem hiS]; exact hc
      · rw [touchedClusters_insert, pairWord_zero, Finset.insert_eq_of_mem hiS,
          Finset.card_insert_of_notMem hnotP]; omega
      · rcases Finset.mem_insert.mp hv with rfl | hvP
        · exact absurd hvc hic
        · exact honly v hvP hvc
    · have htp2 : (touchedClusters P).card ≤ p - 2 := hsubcase.resolve_left hex
      push Not at hex
      obtain ⟨q₀, _, hq₀S, _, _⟩ := exists_two_outside_touchedClusters htp2 hp
      have hcq₀ : c ≠ q₀ := fun h ↦ hq₀S (h ▸ hc)
      have hnotPc : pairWord c q₀ ∉ P := fun hm ↦ hcq₀ (honly _ hm rfl).symm
      have hcnt := cross_plus_c_card_le hc hex
      have hmul : ((touchedClusters P).card - 1) * 2 ≤
          ((touchedClusters P).card - 1) * (p - (touchedClusters P).card) :=
        Nat.mul_le_mul_left _ (by omega)
      refine ⟨pairWord c q₀, pairWord q₀ c,
        sierpinskiGraph_two_adj_iff.mpr (Or.inr ⟨hcq₀, rfl, rfl⟩),
        pairWord_qi_notMem_closed hcq₀ hq₀S hnotPc, Or.inl ?_⟩
      rw [touchedClusters_insert, pairWord_zero, Finset.insert_eq_of_mem hc,
        Finset.card_insert_of_notMem hnotPc]
      omega

end DominatorPassEngine

/-! ### 3. Lower Bounds on $S_p^2 \mid \mathrm{Ex}(S_p^2)$ (Ordinary and Total Domination Games) -/

section ExtremePreDominatedGames

private lemma clusterInvS_step_closed {p : ℕ} [DecidableEq (Fin 2 → Fin p)] (hp : 3 ≤ p)
    (P : Finset (Fin 2 → Fin p)) (hlt : P.card < 2 * p - 3) (hS : clusterInvS P) :
    ∃ v : Fin 2 → Fin p,
      ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet v ⊆
        covSetOf (sierpinskiExtremeSet p 2)
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet P ∧
      (P.card + 1 < 2 * p - 3 → clusterInvD (insert v P)) := by
  have wrap : ∀ {v z : Fin 2 → Fin p},
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj v z →
      z ∉ covSetOf (sierpinskiExtremeSet p 2)
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet P →
      ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet v ⊆
        covSetOf (sierpinskiExtremeSet p 2)
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet P :=
    fun hadj hz hsub ↦ hz (hsub ((mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)))
  rcases hS with rfl | ⟨ht1, h2t⟩ | ⟨c, hc, ht2, h2t, honly⟩
  · obtain ⟨v, z, hadj, hz, hD⟩ := clusterInvS_witness_closed hp ∅ (Or.inl rfl)
    exact ⟨v, wrap hadj hz, fun _ ↦ hD⟩
  · obtain ⟨v, z, hadj, hz, hD⟩ :=
      clusterInvS_witness_closed hp P (Or.inr (Or.inl ⟨ht1, by omega, h2t⟩))
    exact ⟨v, wrap hadj hz, fun _ ↦ hD⟩
  · by_cases hsub : (∃ i ∈ (touchedClusters P).erase c, ∃ q ∈ Finset.univ \ touchedClusters P,
        pairWord i q ∉ P) ∨ (touchedClusters P).card ≤ p - 2
    · obtain ⟨v, z, hadj, hz, hD⟩ :=
        clusterInvS_witness_closed hp P (Or.inr (Or.inr ⟨c, hc, ht2, h2t, honly, hsub⟩))
      exact ⟨v, wrap hadj hz, fun _ ↦ hD⟩
    · have hteq : (touchedClusters P).card = p - 1 := by omega
      have hne_out : (Finset.univ \ touchedClusters P).Nonempty := by
        rw [← Finset.card_pos, card_univ_sdiff_fin]; omega
      obtain ⟨q₀, hq₀U⟩ := hne_out
      have hq₀S : q₀ ∉ touchedClusters P := (Finset.mem_sdiff.mp hq₀U).2
      have hcq₀ : c ≠ q₀ := fun h ↦ hq₀S (h ▸ hc)
      have hnotPc : pairWord c q₀ ∉ P := fun hm ↦ hcq₀ (honly _ hm rfl).symm
      exact ⟨pairWord c q₀,
        wrap (z := pairWord q₀ c) (sierpinskiGraph_two_adj_iff.mpr (Or.inr ⟨hcq₀, rfl, rfl⟩))
          (pairWord_qi_notMem_closed hcq₀ hq₀S hnotPc),
        fun hlt' ↦ absurd hlt' (by omega)⟩

/-- For $p \ge 3$, the Dominator-start Dominator-pass domination game on
$S_p^2 \mid \mathrm{Ex}(S_p^2)$ requires at least $2p - 3$ moves. -/
theorem dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 3 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).dominatorPassGameDominationNumberFrom
        (sierpinskiExtremeSet p 2) := by
  classical
  exact le_dominatorPass_of_inv
    (fun hv ↦ one_add_dominatorPassGameDominationNumberFrom_le hv)
    (fun ⟨_, hv⟩ ↦ eq_or_exists_move_dominatorPassGameDominationNumberFrom
      (fun huniv ↦ hv (huniv ▸ Set.subset_univ _)))
    clusterInvD_empty (fun _ _ h ↦ clusterInvD_to_clusterInvS h)
    (fun _ _ _ h hw ↦ clusterInvD_insert h (notMem_of_not_cov_subset hw))
    (clusterInvS_step_closed hp)

/-- For $p \ge 3$, the Staller-start Dominator-pass domination game on
$S_p^2 \mid \mathrm{Ex}(S_p^2)$ requires at least $2p - 3$ moves. -/
theorem dominatorPassStallerGameDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 3 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).dominatorPassStallerGameDominationNumberFrom
        (sierpinskiExtremeSet p 2) :=
  (dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet hp).trans
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2
      ).dominatorPassGameDominationNumberFrom_le_dominatorPassStallerGameDominationNumberFrom _)

/-- For $p \ge 3$, $\gamma_{\mathrm{g}}(S_p^2 \mid \mathrm{Ex}(S_p^2)) \ge 2p - 3$. -/
theorem gameDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 3 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameDominationNumberFrom
        (sierpinskiExtremeSet p 2) :=
  (dominatorPassGameDominationNumberFrom_sierpinskiExtremeSet hp).trans
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2
      ).dominatorPassGameDominationNumberFrom_le_gameDominationNumberFrom _)

/-- For $p \ge 3$, $\gamma_{\mathrm{g}}'(S_p^2 \mid \mathrm{Ex}(S_p^2)) \ge 2p - 3$. -/
theorem stallerGameDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 3 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).stallerGameDominationNumberFrom
        (sierpinskiExtremeSet p 2) :=
  (dominatorPassStallerGameDominationNumberFrom_sierpinskiExtremeSet hp).trans
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2
      ).dominatorPassStallerGameDominationNumberFrom_le_stallerGameDominationNumberFrom _)

private lemma sum_slice_card_le {p : ℕ} (P : Finset (Fin 2 → Fin p)) (S : Finset (Fin p)) :
    (∑ i ∈ S, (P.filter fun u ↦ u 0 = i).card) ≤ P.card := by
  classical
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card fun u hu ↦ by
      obtain ⟨_, _, huf⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp huf).1
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun u hux huy ↦
      hxy ((Finset.mem_filter.mp hux).2.symm.trans (Finset.mem_filter.mp huy).2)

private lemma exists_total_move_of_touchedClusters_lt {p : ℕ} (hp : 3 ≤ p)
    {P : Finset (Fin 2 → Fin p)} (ht : (touchedClusters P).card ≤ p - 1)
    (hcard : P.card < 2 * p - 2) :
    ∃ v : Fin 2 → Fin p,
      ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet v ⊆
        covSetOf (sierpinskiExtremeSet p 2)
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet P := by
  classical
  suffices hne : covSetOf (sierpinskiExtremeSet p 2)
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet P ≠ Set.univ by
    obtain ⟨u, hu⟩ := Set.nonempty_compl.mpr hne
    obtain ⟨v, huv⟩ := neighborSet_sierpinskiGraph_top_nonempty (by omega) (by decide) u
    exact ⟨v, fun hsub ↦
      hu (hsub ((mem_neighborSet _ _ _).mpr ((mem_neighborSet _ _ _).mp huv).symm))⟩
  intro huniv
  by_cases ht2 : (touchedClusters P).card ≤ p - 2
  · obtain ⟨q₀, q₁, hq₀S, hq₁S, hq01⟩ := exists_two_outside_touchedClusters ht2 hp
    have hnotP : pairWord q₁ q₀ ∉ P := fun hm ↦ hq₁S (Finset.mem_image_of_mem _ hm)
    exact pairWord_qi_notMem_open hq01.symm hq₀S hnotP (huniv ▸ Set.mem_univ _)
  · have hteq : (touchedClusters P).card = p - 1 := by omega
    have hne_out : (Finset.univ \ touchedClusters P).Nonempty := by
      rw [← Finset.card_pos, card_univ_sdiff_fin]; omega
    obtain ⟨q, hqU⟩ := hne_out
    have hqS : q ∉ touchedClusters P := (Finset.mem_sdiff.mp hqU).2
    have hslice : ∀ i ∈ touchedClusters P, 2 ≤ (P.filter fun u ↦ u 0 = i).card := fun i hiS ↦ by
      have hiq : i ≠ q := fun h ↦ hqS (h ▸ hiS)
      have hiq_mem : pairWord i q ∈ P := by
        by_contra hnotP
        exact pairWord_qi_notMem_open hiq hqS hnotP (huniv ▸ Set.mem_univ _)
      have hcov_iq : pairWord i q ∈
          covSetOf (sierpinskiExtremeSet p 2)
            ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet P :=
        huniv ▸ Set.mem_univ _
      rcases hcov_iq with hEx | hU
      · exact absurd (pairWord_mem_extremeSet_iff.mp hEx) hiq
      · obtain ⟨w, hwP, hwadj⟩ := Set.mem_iUnion₂.mp hU
        rcases mem_neighborSet_sierpinskiGraph_two.mp hwadj with ⟨hw0, hw1⟩ | ⟨_, _, hw2⟩
        · have hwne : w ≠ pairWord i q := fun heq ↦ hw1 (by simp [heq])
          exact Finset.one_lt_card.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hwP, hw0⟩,
             pairWord i q, Finset.mem_filter.mpr ⟨hiq_mem, rfl⟩, hwne⟩
        · have hw0q : w 0 = q := by simpa using hw2.symm
          exact absurd (hw0q ▸ Finset.mem_image_of_mem _ hwP) hqS
    have hsum := Finset.sum_le_sum hslice
    have hpart := sum_slice_card_le P (touchedClusters P)
    simp only [Finset.sum_const, smul_eq_mul, hteq] at hsum
    omega

private lemma clusterInvS_step_open {p : ℕ} [DecidableEq (Fin 2 → Fin p)] (hp : 3 ≤ p)
    (P : Finset (Fin 2 → Fin p)) (hlt : P.card < 2 * p - 2) (hS : clusterInvS P) :
    ∃ v : Fin 2 → Fin p,
      ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet v ⊆
        covSetOf (sierpinskiExtremeSet p 2)
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet P ∧
      (P.card + 1 < 2 * p - 2 → clusterInvD (insert v P)) := by
  have wrap : ∀ {v z : Fin 2 → Fin p},
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj v z →
      z ∉ covSetOf (sierpinskiExtremeSet p 2)
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).closedNeighborSet P →
      ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet v ⊆
        covSetOf (sierpinskiExtremeSet p 2)
          ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).neighborSet P :=
    fun hadj hz hsub ↦ hz <| (hsub ((mem_neighborSet _ _ _).mpr hadj)).imp id fun hU ↦ by
      obtain ⟨u, huP, hmem⟩ := Set.mem_iUnion₂.mp hU
      exact Set.mem_biUnion huP ((mem_closedNeighborSet _ _ _).mpr (Or.inr hmem))
  rcases hS with rfl | ⟨ht1, h2t⟩ | ⟨c, hc, ht2, h2t, honly⟩
  · obtain ⟨v, z, hadj, hz, hD⟩ := clusterInvS_witness_closed hp ∅ (Or.inl rfl)
    exact ⟨v, wrap hadj hz, fun _ ↦ hD⟩
  · by_cases htp2 : (touchedClusters P).card ≤ p - 2
    · obtain ⟨v, z, hadj, hz, hD⟩ :=
        clusterInvS_witness_closed hp P (Or.inr (Or.inl ⟨ht1, htp2, h2t⟩))
      exact ⟨v, wrap hadj hz, fun _ ↦ hD⟩
    · obtain ⟨v, hv⟩ := exists_total_move_of_touchedClusters_lt hp (by omega) hlt
      exact ⟨v, hv, fun hlt' ↦ absurd hlt' (by omega)⟩
  · by_cases hsub : (∃ i ∈ (touchedClusters P).erase c, ∃ q ∈ Finset.univ \ touchedClusters P,
        pairWord i q ∉ P) ∨ (touchedClusters P).card ≤ p - 2
    · obtain ⟨v, z, hadj, hz, hD⟩ :=
        clusterInvS_witness_closed hp P (Or.inr (Or.inr ⟨c, hc, ht2, h2t, honly, hsub⟩))
      exact ⟨v, wrap hadj hz, fun _ ↦ hD⟩
    · push Not at hsub
      obtain ⟨hex, hgt⟩ := hsub
      have hteq : (touchedClusters P).card = p - 1 := by omega
      have hne_out : (Finset.univ \ touchedClusters P).Nonempty := by
        rw [← Finset.card_pos, card_univ_sdiff_fin]; omega
      obtain ⟨q₀, hq₀U⟩ := hne_out
      have hq₀S : q₀ ∉ touchedClusters P := (Finset.mem_sdiff.mp hq₀U).2
      have hcq₀ : c ≠ q₀ := fun h ↦ hq₀S (h ▸ hc)
      have hnotPc : pairWord c q₀ ∉ P := fun hm ↦ hcq₀ (honly _ hm rfl).symm
      by_cases hcard4 : P.card = 2 * p - 4
      · have hex_single : ∃ i₀ ∈ (touchedClusters P).erase c,
            (P.filter fun u ↦ u 0 = i₀).card ≤ 1 := by
          by_contra hall; push Not at hall
          obtain ⟨u_c, hucP, huc0⟩ := Finset.mem_image.mp hc
          have h1 : 1 ≤ (P.filter fun u ↦ u 0 = c).card :=
            Finset.card_pos.mpr ⟨u_c, Finset.mem_filter.mpr ⟨hucP, huc0⟩⟩
          have hsum_er : ∑ _ ∈ (touchedClusters P).erase c, 2 ≤
              ∑ i ∈ (touchedClusters P).erase c, (P.filter fun u ↦ u 0 = i).card :=
            Finset.sum_le_sum fun i hi ↦ hall i hi
          have hpart : (P.filter fun u ↦ u 0 = c).card +
              (∑ i ∈ (touchedClusters P).erase c, (P.filter fun u ↦ u 0 = i).card) ≤ P.card := by
            rw [Finset.add_sum_erase _ (fun i ↦ (P.filter fun u ↦ u 0 = i).card) hc]
            exact sum_slice_card_le P (touchedClusters P)
          rw [Finset.sum_const, Finset.card_erase_of_mem hc, hteq, smul_eq_mul] at hsum_er
          omega
        obtain ⟨i₀, hi₀E, hi₀_le⟩ := hex_single
        obtain ⟨hi₀c, hi₀S⟩ := Finset.mem_erase.mp hi₀E
        have hi₀q₀ : i₀ ≠ q₀ := fun h ↦ hq₀S (h ▸ hi₀S)
        have hi₀_mem : pairWord i₀ q₀ ∈ P := hex i₀ hi₀E q₀ hq₀U
        have hunique : ∀ u ∈ P, u 0 = i₀ → u = pairWord i₀ q₀ := fun u huP hu0 ↦ by
          by_contra hne
          have h2 : 2 ≤ (P.filter fun w ↦ w 0 = i₀).card :=
            Finset.one_lt_card.mpr ⟨u, Finset.mem_filter.mpr ⟨huP, hu0⟩,
              pairWord i₀ q₀, Finset.mem_filter.mpr ⟨hi₀_mem, rfl⟩, hne⟩
          omega
        have hnotP_ii : pairWord i₀ i₀ ∉ P := fun hm ↦
          hi₀q₀ (pairWord_inj.mp (hunique _ hm rfl)).2
        refine ⟨pairWord i₀ i₀, fun hsub_open ↦ ?_,
          fun _ ↦ Or.inr ⟨c, ?_, ?_, fun v hv hvc ↦ ?_⟩⟩
        · have hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj
              (pairWord i₀ i₀) (pairWord i₀ q₀) :=
            sierpinskiGraph_two_adj_iff.mpr (Or.inl ⟨rfl, hi₀q₀⟩)
          rcases hsub_open ((mem_neighborSet _ _ _).mpr hadj) with hEx | hU
          · exact hi₀q₀ (pairWord_mem_extremeSet_iff.mp hEx)
          · obtain ⟨w, hwP, hwadj⟩ := Set.mem_iUnion₂.mp hU
            rcases mem_neighborSet_sierpinskiGraph_two.mp hwadj with ⟨hw0, hw1⟩ | ⟨_, _, hw2⟩
            · have hweq := hunique w hwP hw0
              exact hw1 (by simp [hweq])
            · have hw0q : w 0 = q₀ := by simpa using hw2.symm
              exact hq₀S (hw0q ▸ Finset.mem_image_of_mem _ hwP)
        · rw [touchedClusters_insert, pairWord_zero, Finset.insert_eq_of_mem hi₀S]; exact hc
        · rw [touchedClusters_insert, pairWord_zero, Finset.insert_eq_of_mem hi₀S,
            Finset.card_insert_of_notMem hnotP_ii]; omega
        · rcases Finset.mem_insert.mp hv with rfl | hvP
          · exact absurd hvc hi₀c
          · exact honly v hvP hvc
      · exact ⟨pairWord c q₀,
          wrap (z := pairWord q₀ c) (sierpinskiGraph_two_adj_iff.mpr (Or.inr ⟨hcq₀, rfl, rfl⟩))
            (pairWord_qi_notMem_closed hcq₀ hq₀S hnotPc),
          fun hlt' ↦ absurd hlt' (by omega)⟩

/-- For $p \ge 3$, the Dominator-start Dominator-pass total domination game on
$S_p^2 \mid \mathrm{Ex}(S_p^2)$ requires at least $2p - 2$ moves. -/
theorem dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 2 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).dominatorPassGameTotalDominationNumberFrom
        (sierpinskiExtremeSet p 2) := by
  classical
  exact le_dominatorPass_of_inv
    (fun hv ↦ one_add_dominatorPassGameTotalDominationNumberFrom_le hv)
    (fun hex ↦ eq_or_exists_move_dominatorPassGameTotalDominationNumberFrom hex)
    clusterInvD_empty (fun _ _ h ↦ clusterInvD_to_clusterInvS h)
    (fun _ _ _ h hw ↦ clusterInvD_insert h (notMem_of_not_cov_subset hw))
    (clusterInvS_step_open hp)

/-- For $p \ge 3$, the Staller-start Dominator-pass total domination game on
$S_p^2 \mid \mathrm{Ex}(S_p^2)$ requires at least $2p - 2$ moves. -/
theorem dominatorPassStallerGameTotalDominationNumberFrom_sierpinskiExtremeSet {p : ℕ}
    (hp : 3 ≤ p) :
    2 * p - 2 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2
        ).dominatorPassStallerGameTotalDominationNumberFrom (sierpinskiExtremeSet p 2) := by
  have hle :=
    dominatorPassGameTotalDominationNumberFrom_le_dominatorPassStallerGameTotalDominationNumberFrom
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2) (sierpinskiExtremeSet p 2)
  exact (dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet hp).trans hle

/-- For $p \ge 3$, $\gamma_{\mathrm{tg}}(S_p^2 \mid \mathrm{Ex}(S_p^2)) \ge 2p - 2$. -/
theorem gameTotalDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 2 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).gameTotalDominationNumberFrom
        (sierpinskiExtremeSet p 2) :=
  (dominatorPassGameTotalDominationNumberFrom_sierpinskiExtremeSet hp).trans
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2
      ).dominatorPassGameTotalDominationNumberFrom_le_gameTotalDominationNumberFrom _)

/-- For $p \ge 3$, $\gamma_{\mathrm{tg}}'(S_p^2 \mid \mathrm{Ex}(S_p^2)) \ge 2p - 2$. -/
theorem stallerGameTotalDominationNumberFrom_sierpinskiExtremeSet {p : ℕ} (hp : 3 ≤ p) :
    2 * p - 2 ≤
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).stallerGameTotalDominationNumberFrom
        (sierpinskiExtremeSet p 2) :=
  (dominatorPassStallerGameTotalDominationNumberFrom_sierpinskiExtremeSet hp).trans
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2
      ).dominatorPassStallerGameTotalDominationNumberFrom_le_stallerGameTotalDominationNumberFrom _)

end ExtremePreDominatedGames

end Papers.arxiv_2608_21225
