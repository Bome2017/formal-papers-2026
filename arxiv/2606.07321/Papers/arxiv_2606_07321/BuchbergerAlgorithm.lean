module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uzma Shafiq, Matthew England, AmirHosein
   Sadeghimanesh, Nayyar Zaidi, "Letting Homogeneity Entropy Select S-Pairs in Buchberger's
   Algorithm", arXiv:2606.07321 (v1), https://arxiv.org/abs/2606.07321. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07321.PairChain
public import Papers.arxiv_2606_07321.SelectionStrategies

/-!
# Algorithm 1, Queue-Update Soundness (Algorithms 2–4), and Theorem 2

Formalizes Algorithm 1 and Theorem 2 of `arXiv:2606.07321v1` across all four `PairsUpdate`
modes (Algorithm 2 `naive`, simultaneous Algorithm 3 `basic`, sequential Algorithm 3 `basicSeq cut`
including literal `\ell < |Q|` with `cut = 1` and full-pass `cut = 0`, and Algorithm 4
`gebauerMoller`) and every valid S-pair selection strategy (`selectFirst`, `selectNormal`,
`selectDegree`, `selectSugar`, `selectEntropy`), under standard Lean axioms:

1. **Algorithm 1 dispatch (`BuchbergerUpdateKind`, `applyPairsUpdate`, `IsValidPairSelector`)**:
   wires `naivePairsUpdate`, `basicPairsUpdate`, `basicPairsSeqUpdate`, and
   `gebauerMollerPairsUpdate`, and verifies `IsValidPairSelector` for all five selection rules.
2. **Queue-update invariant preservation (`AllOutsideQCovered`, `PairChainInv`, `StateChainInv`)**:
   proves chain-coverage preservation for naive, simultaneous basic, sequential basic (via
   `basicPairsSeqLoop_ind`), and Gebauer–Möller (by `WellFoundedLT.induction` on `m.syn`) updates.
3. **Algorithm 1 execution and Theorem 2 (`BuchbergerAlgoState`, `BuchbergerAlgoStep`)**:
   proves lexicographic Noetherian termination (`wellFounded_buchbergerAlgoStep`) and full
   correctness (`theorem2_buchberger_algorithm`, zero-filtered
   `theorem2_buchberger_algorithm_filter`, and `Finset` form `theorem2_ideal_finset_exists`).

## Main declarations

- `Papers.arxiv_2606_07321.BuchbergerUpdateKind`,
  `Papers.arxiv_2606_07321.applyPairsUpdate`, `Papers.arxiv_2606_07321.IsValidPairSelector`,
  `Papers.arxiv_2606_07321.StateChainInv`, `Papers.arxiv_2606_07321.BuchbergerAlgoState`,
  `Papers.arxiv_2606_07321.initBuchbergerState`, `Papers.arxiv_2606_07321.BuchbergerAlgoStep`
- `Papers.arxiv_2606_07321.wellFounded_buchbergerAlgoStep`,
  `Papers.arxiv_2606_07321.theorem2_buchberger_algorithm`,
  `Papers.arxiv_2606_07321.theorem2_buchberger_algorithm_filter`,
  `Papers.arxiv_2606_07321.theorem2_ideal_finset_exists`
- `Papers.arxiv_2606_07321.isValidPairSelector_selectFirst`,
  `Papers.arxiv_2606_07321.isValidPairSelector_selectNormal`,
  `Papers.arxiv_2606_07321.isValidPairSelector_selectDegree`,
  `Papers.arxiv_2606_07321.isValidPairSelector_selectSugar`,
  `Papers.arxiv_2606_07321.isValidPairSelector_selectEntropy`

## Source correspondence

Corresponds to `main.tex`:
- Subsection 2.1–2.2: Algorithm 1 (`\label{alg:Buchberger_algorithm}`, lines 127–150),
  Algorithm 2 (`\label{alg:Naive_PairsUpdate}`, lines 152–163), Algorithm 3
  (`\label{alg:Basic_PairsUpdate}`, lines 169–194; sequential loop `\ell < |Q|` at line 183),
  Algorithm 4 (`\label{alg:GebauerMoller_PairsUpdate}`, lines 196–225), and Theorem 2
  (`\label{thm:Buchberger_algorithm}`, lines 227–233).
- Subsection 2.3 & Section 3: validity of `selectFirst`, `selectNormal`, `selectDegree`,
  `selectSugar`, and `selectEntropy` for use as `nextPair` in Algorithm 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07321

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Algorithm dispatch and valid S-pair selectors -/

section DispatchAndSelectors

/-- The `PairsUpdate` routines in `arXiv:2606.07321v1`: Algorithm 2 (`naive`), simultaneous
(`basic`) and sequential (`basicSeq cut`, where `cut = 1` models literal `\ell < |Q|` and
`cut = 0` checks the final element) Algorithm 3, and Algorithm 4 (`gebauerMoller`). -/
inductive BuchbergerUpdateKind
  | naive
  | basic
  | basicSeq (cut : ℕ)
  | gebauerMoller
  deriving DecidableEq, Repr

/-- Dispatches the selected `PairsUpdate` routine for `kind`. -/
noncomputable def applyPairsUpdate {σ R : Type*} [CommSemiring R] (kind : BuchbergerUpdateKind)
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (r : ℕ) (Q : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  match kind with
  | .naive => naivePairsUpdate r Q
  | .basic => basicPairsUpdate m G r Q
  | .basicSeq cut => basicPairsSeqUpdate m G r cut Q
  | .gebauerMoller => gebauerMollerPairsUpdate m G r Q

theorem applyPairsUpdate_def {σ R : Type*} [CommSemiring R] (kind : BuchbergerUpdateKind)
    (m : MonomialOrder σ) (G : List (MvPolynomial σ R)) (r : ℕ) (Q : List (ℕ × ℕ)) :
    applyPairsUpdate kind m G r Q =
      match kind with
      | .naive => naivePairsUpdate r Q
      | .basic => basicPairsUpdate m G r Q
      | .basicSeq cut => basicPairsSeqUpdate m G r cut Q
      | .gebauerMoller => gebauerMollerPairsUpdate m G r Q := by
  unfold applyPairsUpdate; rfl

theorem IsValidPairQueue.applyPairsUpdate {σ R : Type*} [CommSemiring R]
    (kind : BuchbergerUpdateKind) (m : MonomialOrder σ) (G : List (MvPolynomial σ R))
    {r : ℕ} {Q : List (ℕ × ℕ)} (hQ : IsValidPairQueue r Q) :
    IsValidPairQueue (r + 1) (applyPairsUpdate kind m G r Q) := by
  rw [applyPairsUpdate_def]
  cases kind with
  | naive => exact hQ.naivePairsUpdate
  | basic => exact hQ.basicPairsUpdate m G
  | basicSeq cut => exact hQ.basicPairsSeqUpdate m G cut
  | gebauerMoller => exact hQ.gebauerMollerPairsUpdate m G

/-- A candidate S-pair selector `nextPair` is valid if it returns `none` iff `Q = []` and returns
`some p` with `p ∈ Q` whenever `Q ≠ []`. -/
def IsValidPairSelector {σ R : Type*} [CommSemiring R]
    (nextPair : List (MvPolynomial σ R) → List (ℕ × ℕ) → Option (ℕ × ℕ)) : Prop :=
  ∀ (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)),
    (Q = [] → nextPair G Q = none) ∧ (Q ≠ [] → ∃ p ∈ Q, nextPair G Q = some p)

theorem isValidPairSelector_def {σ R : Type*} [CommSemiring R]
    (nextPair : List (MvPolynomial σ R) → List (ℕ × ℕ) → Option (ℕ × ℕ)) :
    IsValidPairSelector nextPair =
      (∀ (G : List (MvPolynomial σ R)) (Q : List (ℕ × ℕ)),
        (Q = [] → nextPair G Q = none) ∧ (Q ≠ [] → ∃ p ∈ Q, nextPair G Q = some p)) := by
  unfold IsValidPairSelector; rfl

/-- The First (FIFO) strategy (`selectFirst`) is a valid pair selector. -/
theorem isValidPairSelector_selectFirst {σ R : Type*} [CommSemiring R] :
    IsValidPairSelector (fun (_ : List (MvPolynomial σ R)) Q ↦ selectFirst Q) := by
  rw [isValidPairSelector_def]; intro _ Q
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((not_congr selectFirst_eq_none_iff).2 h)
  exact ⟨p, selectFirst_mem hp, hp⟩

/-- The Normal strategy (`selectNormal m`) is a valid pair selector. -/
theorem isValidPairSelector_selectNormal {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ) :
    IsValidPairSelector (selectNormal (σ := σ) (R := R) m) := by
  rw [isValidPairSelector_def]; intro G Q
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((not_congr (selectNormal_eq_none_iff m G)).2 h)
  exact ⟨p, selectNormal_mem hp, hp⟩

/-- The Degree strategy (`selectDegree m`) is a valid pair selector. -/
theorem isValidPairSelector_selectDegree {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ) :
    IsValidPairSelector (selectDegree (σ := σ) (R := R) m) := by
  rw [isValidPairSelector_def]; intro G Q
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((not_congr (selectDegree_eq_none_iff m G)).2 h)
  exact ⟨p, selectDegree_mem hp, hp⟩

/-- The Sugar strategy (`selectSugar m`) is a valid pair selector. -/
theorem isValidPairSelector_selectSugar {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ) :
    IsValidPairSelector (selectSugar (σ := σ) (R := R) m) := by
  rw [isValidPairSelector_def]; intro G Q
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((not_congr (selectSugar_eq_none_iff m G)).2 h)
  exact ⟨p, selectSugar_mem hp, hp⟩

/-- The Homogeneity Entropy strategy (`selectEntropy m`) is a valid pair selector. -/
theorem isValidPairSelector_selectEntropy {σ R : Type*} [CommRing R] (m : MonomialOrder σ) :
    IsValidPairSelector (selectEntropy (σ := σ) (R := R) m) := by
  rw [isValidPairSelector_def]; intro G Q
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((not_congr (selectEntropy_eq_none_iff m G)).2 h)
  exact ⟨p, selectEntropy_mem hp, hp⟩

end DispatchAndSelectors

/-! ### 2. Loop invariants for Algorithms 2–4 -/

section UpdateInvariants

variable {σ k : Type*} [Field k]

private lemma getD_eq_getElem {α : Type*} (G : List α) (d : α) {i : ℕ} (hi : i < G.length) :
    G.getD i d = G[i] := by
  simp [List.getD, hi]

private lemma getD_append_left {α : Type*} (G : List α) (g d : α) {i : ℕ} (hi : i < G.length) :
    (G ++ [g]).getD i d = G.getD i d := by
  rw [getD_eq_getElem G d hi,
    getD_eq_getElem (G ++ [g]) d (by simp [hi.trans (Nat.lt_succ_self G.length)]),
    List.getElem_append_left hi]

private lemma allOutsideQCovered_naivePairsUpdate {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {Q : List (ℕ × ℕ)}
    (hcov : ∀ i j : ℕ, i < j → j < G.length → (i, j) ∉ Q → (j, i) ∉ Q →
      PairChainCovered m (G ++ [g]) []
        (pairLcm m ((G ++ [g]).getD i 0) ((G ++ [g]).getD j 0)) i j) :
    AllOutsideQCovered m (G ++ [g]) (naivePairsUpdate G.length Q) := by
  rw [allOutsideQCovered_def]; intro i j hij hj hn1 hn2
  have hj_le : j ≤ G.length := by rw [List.length_append, List.length_singleton] at hj; omega
  rcases lt_or_eq_of_le hj_le with hj_lt | rfl
  · have hiQ : (i, j) ∉ Q := fun h ↦ hn1 (mem_naivePairsUpdate_iff.2 (Or.inl h))
    have hjQ : (j, i) ∉ Q := fun h ↦ hn2 (mem_naivePairsUpdate_iff.2 (Or.inl h))
    exact hcov i j hij hj_lt hiQ hjQ
  · exact absurd (mem_naivePairsUpdate_iff.2 (Or.inr ⟨hij, rfl⟩)) hn1

private lemma pairChainCovered_of_allOutsideQCovered_unordered {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {Q : List (ℕ × ℕ)} (hcov : AllOutsideQCovered m G Q)
    {u v : ℕ} (hu : u < G.length) (hv : v < G.length) (huv : u ≠ v)
    (hn1 : (u, v) ∉ Q) (hn2 : (v, u) ∉ Q) :
    PairChainCovered m G [] (pairLcm m (G.getD u 0) (G.getD v 0)) u v := by
  rw [allOutsideQCovered_def] at hcov
  rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
  · exact hcov u v hlt hv hn1 hn2
  · rw [pairLcm_comm]; exact .symm (hcov v u hgt hu hn2 hn1)

private lemma allOutsideQCovered_append_basicNewPairs {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {Q : List (ℕ × ℕ)}
    (hcov : ∀ i j : ℕ, i < j → j < G.length → (i, j) ∉ Q → (j, i) ∉ Q →
      PairChainCovered m (G ++ [g]) []
        (pairLcm m ((G ++ [g]).getD i 0) ((G ++ [g]).getD j 0)) i j) :
    AllOutsideQCovered m (G ++ [g]) (Q ++ basicNewPairs m (G ++ [g]) G.length) := by
  rw [allOutsideQCovered_def]; intro i j hij hj hn1 hn2
  have hiQ₁ : (i, j) ∉ Q := fun h ↦ hn1 (List.mem_append_left _ h)
  have hjQ₁ : (j, i) ∉ Q := fun h ↦ hn2 (List.mem_append_left _ h)
  have hj_le : j ≤ G.length := by rw [List.length_append, List.length_singleton] at hj; omega
  rcases lt_or_eq_of_le hj_le with hj_lt | rfl
  · exact hcov i j hij hj_lt hiQ₁ hjQ₁
  · have hnb : (i, G.length) ∉ basicNewPairs m (G ++ [g]) G.length :=
      fun h ↦ hn1 (List.mem_append_right _ h)
    have hcop := pairLcm_eq_add_of_notMem_basicNewPairs m (G ++ [g]) hij hnb
    rw [getD_eq_getElem (G ++ [g]) 0 (hij.trans hj), getD_eq_getElem (G ++ [g]) 0 hj] at hcop
    exact .of_hasFinLcm (hij.trans hj) hj le_rfl
      (hasFinLcmRepresentation_of_pairLcm_eq_add (hij.trans hj) hj hcop)

private lemma pairChainCovered_of_isBasicChainRedundant {m : MonomialOrder σ}
    {G' : List (MvPolynomial σ k)} {r : ℕ} (hr : r < G'.length) {Q : List (ℕ × ℕ)}
    (hcov : AllOutsideQCovered m G' Q) {a b : ℕ} (ha : a < G'.length) (hb : b < G'.length)
    (hred : IsBasicChainRedundant m G' r Q (a, b)) :
    PairChainCovered m G' [] (pairLcm m (G'.getD a 0) (G'.getD b 0)) a b := by
  rw [isBasicChainRedundant_def] at hred
  obtain ⟨l, hl, hla, hlb, htri, hna1, hna2, hnb1, hnb2⟩ := hred
  have hl' : l < G'.length := hl.trans_le hr
  have hal : pairLcm m (G'.getD a 0) (G'.getD l 0) ≤
      pairLcm m (G'.getD a 0) (G'.getD b 0) :=
    pairLcm_le_pairLcm_left_of_tripleLcm_eq m htri
  have hlb_le : pairLcm m (G'.getD l 0) (G'.getD b 0) ≤
      pairLcm m (G'.getD a 0) (G'.getD b 0) :=
    pairLcm_le_pairLcm_right_of_tripleLcm_eq m htri
  exact .trans
    ((pairChainCovered_of_allOutsideQCovered_unordered hcov ha hl' (Ne.symm hla)
      hna1 hna2).mono_L hal)
    ((pairChainCovered_of_allOutsideQCovered_unordered hcov hl' hb hlb hnb2 hnb1).mono_L hlb_le)

private lemma allOutsideQCovered_basicPairsUpdate {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {Q : List (ℕ × ℕ)}
    (hcov : ∀ i j : ℕ, i < j → j < G.length → (i, j) ∉ Q → (j, i) ∉ Q →
      PairChainCovered m (G ++ [g]) []
        (pairLcm m ((G ++ [g]).getD i 0) ((G ++ [g]).getD j 0)) i j) :
    AllOutsideQCovered m (G ++ [g]) (basicPairsUpdate m (G ++ [g]) G.length Q) := by
  let G' := G ++ [g]
  let Q₁ := Q ++ basicNewPairs m G' G.length
  have hcov₁ : AllOutsideQCovered m G' Q₁ := allOutsideQCovered_append_basicNewPairs hcov
  have hG'r : G.length < G'.length := by simp [G']
  rw [allOutsideQCovered_def]; intro i j hij hj hn1 hn2
  by_cases h1 : (i, j) ∈ Q₁
  · have hred : IsBasicChainRedundant m G' G.length Q₁ (i, j) := by
      by_contra hnot; exact hn1 ((mem_basicPairsUpdate_iff m G' G.length Q (i, j)).2 ⟨h1, hnot⟩)
    exact pairChainCovered_of_isBasicChainRedundant hG'r hcov₁ (hij.trans hj) hj hred
  · by_cases h2 : (j, i) ∈ Q₁
    · have hred : IsBasicChainRedundant m G' G.length Q₁ (j, i) := by
        by_contra hnot; exact hn2 ((mem_basicPairsUpdate_iff m G' G.length Q (j, i)).2 ⟨h2, hnot⟩)
      have hcov_ji := pairChainCovered_of_isBasicChainRedundant hG'r hcov₁ hj (hij.trans hj) hred
      rw [pairLcm_comm] at hcov_ji
      exact .symm hcov_ji
    · rw [allOutsideQCovered_def] at hcov₁; exact hcov₁ i j hij hj h1 h2

private lemma allOutsideQCovered_basicPairsSeqStep {m : MonomialOrder σ}
    {G' : List (MvPolynomial σ k)} {r : ℕ} (hr : r < G'.length) {Q : List (ℕ × ℕ)}
    (hQ : IsValidPairQueue (r + 1) Q) (hcov : AllOutsideQCovered m G' Q)
    {p : ℕ × ℕ} (hpQ : p ∈ Q) :
    AllOutsideQCovered m G' (basicPairsSeqStep m G' r Q p) := by
  classical
  rw [basicPairsSeqStep_def]; split_ifs with hred
  · rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hred
    rw [allOutsideQCovered_def]; intro u v huv hv hn1 hn2
    by_cases heq : (u, v) = p
    · subst heq
      exact pairChainCovered_of_isBasicChainRedundant hr hcov (huv.trans hv) hv hred
    · have hp_ord : p.1 < p.2 := ((isValidPairQueue_iff (r + 1) Q).1 hQ p hpQ).1
      have hne_swap : (v, u) ≠ p := by
        rintro rfl; exact absurd huv (not_lt_of_gt hp_ord)
      have hnu : (u, v) ∉ Q := fun hmem ↦
        hn1 (List.mem_filter.2 ⟨hmem, by simp [bne_iff_ne, heq]⟩)
      have hnv : (v, u) ∉ Q := fun hmem ↦
        hn2 (List.mem_filter.2 ⟨hmem, by simp [bne_iff_ne, hne_swap]⟩)
      rw [allOutsideQCovered_def] at hcov; exact hcov u v huv hv hnu hnv
  · exact hcov

private lemma allOutsideQCovered_basicPairsSeqUpdate {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} (cut : ℕ) {Q : List (ℕ × ℕ)}
    (hQ : IsValidPairQueue G.length Q)
    (hcov : ∀ i j : ℕ, i < j → j < G.length → (i, j) ∉ Q → (j, i) ∉ Q →
      PairChainCovered m (G ++ [g]) []
        (pairLcm m ((G ++ [g]).getD i 0) ((G ++ [g]).getD j 0)) i j) :
    AllOutsideQCovered m (G ++ [g]) (basicPairsSeqUpdate m (G ++ [g]) G.length cut Q) := by
  let G' := G ++ [g]
  let Q₁ := Q ++ basicNewPairs m G' G.length
  have hQ₁ : IsValidPairQueue (G.length + 1) Q₁ := by
    rw [isValidPairQueue_append]
    exact ⟨hQ.mono (Nat.le_succ G.length), isValidPairQueue_basicNewPairs m G' G.length⟩
  have hcov₁ : AllOutsideQCovered m G' Q₁ := allOutsideQCovered_append_basicNewPairs hcov
  have hG'r : G.length < G'.length := by simp [G']
  rw [basicPairsSeqUpdate_def]
  exact (basicPairsSeqLoop_ind m G' G.length cut
    (fun Q' ↦ IsValidPairQueue (G.length + 1) Q' ∧ AllOutsideQCovered m G' Q')
    (fun Q' p hp ⟨hQ', hcov'⟩ ↦
      ⟨hQ'.sublist (sublist_basicPairsSeqStep m G' G.length Q' p),
        allOutsideQCovered_basicPairsSeqStep hG'r hQ' hcov' hp⟩)
    0 ⟨hQ₁, hcov₁⟩).2

private lemma pairChainInv_gebauerMollerPairsUpdate {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {Q : List (ℕ × ℕ)}
    (hInv : ∀ i j : ℕ, i < j → j < G.length →
      PairChainCovered m (G ++ [g]) Q
        (pairLcm m ((G ++ [g]).getD i 0) ((G ++ [g]).getD j 0)) i j) :
    PairChainInv m (G ++ [g]) (gebauerMollerPairsUpdate m (G ++ [g]) G.length Q) := by
  let G' := G ++ [g]
  let r := G.length
  let Q_old := gebauerMollerOldPairs m G' r Q
  let Q_new := gebauerMollerNewPairs m G' r
  let Q' := gebauerMollerPairsUpdate m G' r Q
  have hrG' : r < G'.length := by simp [G', r]
  have hmain : ∀ d : m.syn, ∀ u v : ℕ, u < v → v < G'.length →
      m.toSyn (pairLcm m (G'.getD u 0) (G'.getD v 0)) ≤ d →
      PairChainCovered m G' Q' (pairLcm m (G'.getD u 0) (G'.getD v 0)) u v := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      have ih_any : ∀ {u v : ℕ} (hu : u < G'.length) (hv : v < G'.length),
          m.toSyn (pairLcm m (G'.getD u 0) (G'.getD v 0)) < d →
          PairChainCovered m G' Q' (pairLcm m (G'.getD u 0) (G'.getD v 0)) u v := by
        intro u v hu hv hlt
        rcases lt_trichotomy u v with huv | rfl | hvu
        · exact ih _ hlt u v huv hv le_rfl
        · exact .refl u
        · rw [pairLcm_comm] at hlt ⊢; exact .symm (ih _ hlt v u hvu hu le_rfl)
      have stepA : ∀ {L : σ →₀ ℕ} {x y : ℕ}, m.toSyn L ≤ d → PairChainCovered m G' Q L x y →
          PairChainCovered m G' Q' L x y := by
        intro L x y hLd hcov
        induction hcov with
        | refl u => exact .refl u
        | of_hasFinLcm ha hb hL ab_rep => exact .of_hasFinLcm ha hb hL ab_rep
        | @of_queue a b hab ha hb hL =>
          by_cases hmem : (a, b) ∈ Q_old
          · refine .of_queue ?_ ha hb hL
            dsimp only [Q']; rw [gebauerMollerPairsUpdate_def]; exact List.mem_append_left _ hmem
          · have hred : IsGebauerMollerOldRedundant m G' r (a, b) := by
              by_contra hnot
              exact hmem ((mem_gebauerMollerOldPairs_iff m G' r Q (a, b)).2 ⟨hab, hnot⟩)
            rw [isGebauerMollerOldRedundant_def] at hred
            obtain ⟨htri, hne1, hne2, _⟩ := hred
            have har_lt : pairLcm m (G'.getD a 0) (G'.getD r 0) <
                pairLcm m (G'.getD a 0) (G'.getD b 0) :=
              lt_of_le_of_ne (pairLcm_le_pairLcm_left_of_tripleLcm_eq m htri) hne1.symm
            have hbr_lt : pairLcm m (G'.getD r 0) (G'.getD b 0) <
                pairLcm m (G'.getD a 0) (G'.getD b 0) := by
              refine lt_of_le_of_ne (pairLcm_le_pairLcm_right_of_tripleLcm_eq m htri) ?_
              rw [pairLcm_comm]; exact hne2.symm
            have hsyn_ab : m.toSyn (pairLcm m (G'.getD a 0) (G'.getD b 0)) ≤ d :=
              (toSyn_le_of_le m hL).trans hLd
            have har_d : m.toSyn (pairLcm m (G'.getD a 0) (G'.getD r 0)) < d :=
              (toSyn_lt_of_lt m har_lt).trans_le hsyn_ab
            have hbr_d : m.toSyn (pairLcm m (G'.getD r 0) (G'.getD b 0)) < d :=
              (toSyn_lt_of_lt m hbr_lt).trans_le hsyn_ab
            exact .trans ((ih_any ha hrG' har_d).mono_L (har_lt.le.trans hL))
              ((ih_any hrG' hb hbr_d).mono_L (hbr_lt.le.trans hL))
        | symm _ ihc => exact .symm ihc
        | trans _ _ ihc₁ ihc₂ => exact .trans ihc₁ ihc₂
      have stepA_pair : ∀ {x y : ℕ} (hx : x < r) (hy : y < r),
          m.toSyn (pairLcm m (G'.getD x 0) (G'.getD y 0)) ≤ d →
          PairChainCovered m G' Q' (pairLcm m (G'.getD x 0) (G'.getD y 0)) x y := by
        intro x y hx hy hle
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact stepA hle (hInv x y hxy hy)
        · exact .refl x
        · rw [pairLcm_comm] at hle ⊢
          exact .symm (stepA hle (hInv y x hyx hx))
      intro u v huv hv hle
      have hv_le : v ≤ r := by rw [List.length_append, List.length_singleton] at hv; omega
      rcases lt_or_eq_of_le hv_le with hv_lt | rfl
      · exact stepA_pair (huv.trans hv_lt) hv_lt hle
      · obtain ⟨p, hp_dedup, hp_lcm⟩ := exists_mem_gebauerMollerDedupNewPairs_pairLcm_eq m G' huv
        obtain ⟨hp1_lt, hp2_eq⟩ := mem_gebauerMollerDedupNewPairs_bounds m G' r hp_dedup
        have hp1_G' : p.1 < G'.length := hp1_lt.trans hrG'
        have hup1 : pairLcm m (G'.getD u 0) (G'.getD p.1 0) ≤
            pairLcm m (G'.getD u 0) (G'.getD r 0) := by
          rw [pairLcm_def]; refine sup_le (degree_le_pairLcm_left m _ _) ?_
          rw [← hp_lcm]; exact degree_le_pairLcm_left m _ _
        have hup1_cov :
            PairChainCovered m G' Q' (pairLcm m (G'.getD u 0) (G'.getD r 0)) u p.1 :=
          (stepA_pair huv hp1_lt ((toSyn_le_of_le m hup1).trans hle)).mono_L hup1
        have hp1r_cov :
            PairChainCovered m G' Q' (pairLcm m (G'.getD u 0) (G'.getD r 0)) p.1 r := by
          rw [← hp_lcm]
          by_cases hnc : p ∈ gebauerMollerNonCoprimeNewPairs m G' r
          · by_cases hnew : p ∈ Q_new
            · have hp_eq : p = (p.1, r) := Prod.ext rfl hp2_eq
              refine .of_queue ?_ hp1_G' hrG' le_rfl
              dsimp only [Q']; rw [gebauerMollerPairsUpdate_def]
              exact List.mem_append_right _ (hp_eq ▸ hnew)
            · obtain ⟨q, hq_new, _, hq_lt⟩ :=
                exists_mem_gebauerMollerNewPairs_lt_of_notMem m G' hnc hnew
              obtain ⟨hq1_lt, hq2_eq⟩ := mem_gebauerMollerNewPairs_bounds m G' r hq_new
              have hq1_G' : q.1 < G'.length := hq1_lt.trans hrG'
              have hp1q1 : pairLcm m (G'.getD p.1 0) (G'.getD q.1 0) ≤
                  pairLcm m (G'.getD p.1 0) (G'.getD r 0) := by
                rw [pairLcm_def]
                exact sup_le (degree_le_pairLcm_left m _ _)
                  ((degree_le_pairLcm_left m (G'.getD q.1 0) (G'.getD r 0)).trans hq_lt.le)
              have hle_p1r : m.toSyn (pairLcm m (G'.getD p.1 0) (G'.getD r 0)) ≤ d := by
                rwa [hp_lcm]
              have hcov_p1q1 : PairChainCovered m G' Q'
                  (pairLcm m (G'.getD p.1 0) (G'.getD r 0)) p.1 q.1 :=
                (stepA_pair hp1_lt hq1_lt
                  ((toSyn_le_of_le m hp1q1).trans hle_p1r)).mono_L hp1q1
              have hq_eq : q = (q.1, r) := Prod.ext rfl hq2_eq
              have hcov_q1r : PairChainCovered m G' Q'
                  (pairLcm m (G'.getD p.1 0) (G'.getD r 0)) q.1 r := by
                refine .of_queue ?_ hq1_G' hrG' hq_lt.le
                dsimp only [Q']; rw [gebauerMollerPairsUpdate_def]
                exact List.mem_append_right _ (hq_eq ▸ hq_new)
              exact .trans hcov_p1q1 hcov_q1r
          · have hcop := pairLcm_eq_add_of_mem_dedup_notMem_nonCoprime m G' hp_dedup hnc
            rw [getD_eq_getElem G' 0 hp1_G', getD_eq_getElem G' 0 hrG'] at hcop
            exact .of_hasFinLcm hp1_G' hrG' le_rfl
              (hasFinLcmRepresentation_of_pairLcm_eq_add hp1_G' hrG' hcop)
        exact .trans hup1_cov hp1r_cov
  rw [pairChainInv_def]; intro i j hij hj
  exact hmain (m.toSyn (pairLcm m (G'.getD i 0) (G'.getD j 0))) i j hij hj le_rfl

/-- Mode-indexed chain invariant for Algorithm 1: `AllOutsideQCovered` for naive, basic, and
sequential basic pair updates, and `PairChainInv` for Gebauer–Möller pair updates. -/
def StateChainInv (kind : BuchbergerUpdateKind) (m : MonomialOrder σ)
    (G : List (MvPolynomial σ k)) (Q : List (ℕ × ℕ)) : Prop :=
  match kind with
  | .naive => AllOutsideQCovered m G Q
  | .basic => AllOutsideQCovered m G Q
  | .basicSeq _ => AllOutsideQCovered m G Q
  | .gebauerMoller => PairChainInv m G Q

theorem stateChainInv_def (kind : BuchbergerUpdateKind) (m : MonomialOrder σ)
    (G : List (MvPolynomial σ k)) (Q : List (ℕ × ℕ)) :
    StateChainInv kind m G Q =
      match kind with
      | .naive => AllOutsideQCovered m G Q
      | .basic => AllOutsideQCovered m G Q
      | .basicSeq _ => AllOutsideQCovered m G Q
      | .gebauerMoller => PairChainInv m G Q := by
  unfold StateChainInv; rfl

theorem pairChainInv_of_stateChainInv (kind : BuchbergerUpdateKind) {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {Q : List (ℕ × ℕ)} (h : StateChainInv kind m G Q) :
    PairChainInv m G Q := by
  rw [stateChainInv_def] at h
  cases kind with
  | naive => exact PairChainInv.of_allOutsideQCovered h
  | basic => exact PairChainInv.of_allOutsideQCovered h
  | basicSeq _ => exact PairChainInv.of_allOutsideQCovered h
  | gebauerMoller => exact h

private theorem stateChainInv_append_init (kind : BuchbergerUpdateKind) {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {Q : List (ℕ × ℕ)}
    (hQ : IsValidPairQueue G.length Q) (h : StateChainInv kind m G Q) :
    StateChainInv kind m (G ++ [g]) (applyPairsUpdate kind m (G ++ [g]) G.length Q) := by
  rw [stateChainInv_def] at h ⊢; rw [applyPairsUpdate_def]
  cases kind with
  | naive =>
    refine allOutsideQCovered_naivePairsUpdate fun i j hij hj hn1 hn2 ↦ ?_
    rw [allOutsideQCovered_def] at h
    have hc := (h i j hij hj hn1 hn2).extend_basis (g := g)
    rwa [getD_append_left G g 0 (hij.trans hj), getD_append_left G g 0 hj]
  | basic =>
    refine allOutsideQCovered_basicPairsUpdate fun i j hij hj hn1 hn2 ↦ ?_
    rw [allOutsideQCovered_def] at h
    have hc := (h i j hij hj hn1 hn2).extend_basis (g := g)
    rwa [getD_append_left G g 0 (hij.trans hj), getD_append_left G g 0 hj]
  | basicSeq cut =>
    refine allOutsideQCovered_basicPairsSeqUpdate cut hQ fun i j hij hj hn1 hn2 ↦ ?_
    rw [allOutsideQCovered_def] at h
    have hc := (h i j hij hj hn1 hn2).extend_basis (g := g)
    rwa [getD_append_left G g 0 (hij.trans hj), getD_append_left G g 0 hj]
  | gebauerMoller =>
    refine pairChainInv_gebauerMollerPairsUpdate fun i j hij hj ↦ ?_
    rw [pairChainInv_def] at h
    have hc := (h i j hij hj).extend_basis (g := g)
    rwa [getD_append_left G g 0 (hij.trans hj), getD_append_left G g 0 hj]

end UpdateInvariants

/-! ### 3. Algorithm 1 execution, termination, and Theorem 2 -/

section BuchbergerAlgorithmMain

variable {σ k : Type*} [Field k]

/-- State of Algorithm 1: current generator list `G` and
candidate S-pair queue `Q`. -/
structure BuchbergerAlgoState (σ k : Type*) [CommSemiring k] where
  /-- The current list of basis generators. -/
  G : List (MvPolynomial σ k)
  /-- The current candidate S-pair index queue. -/
  Q : List (ℕ × ℕ)

/-- Initialization phase of Algorithm 1 (lines 134–138 of `main.tex`): starts from `G = [f₁],
Q = []` and inserts `f₂, ..., fᵣ` one by one while updating `Q` with `applyPairsUpdate`. -/
noncomputable def initBuchbergerState (kind : BuchbergerUpdateKind) (m : MonomialOrder σ) :
    List (MvPolynomial σ k) → BuchbergerAlgoState σ k
  | [] => ⟨[], []⟩
  | f₁ :: fs =>
    fs.foldl
      (fun st f ↦
        let r := st.G.length
        let G' := st.G ++ [f]
        ⟨G', applyPairsUpdate kind m G' r st.Q⟩)
      ⟨[f₁], []⟩

/-- One iteration of the `while Q ≠ []` loop in Algorithm 1,
with `st'` first so `WellFounded (BuchbergerAlgoStep kind m nextPair)` follows forward runs. -/
inductive BuchbergerAlgoStep (kind : BuchbergerUpdateKind) (m : MonomialOrder σ)
    (nextPair : List (MvPolynomial σ k) → List (ℕ × ℕ) → Option (ℕ × ℕ)) :
    BuchbergerAlgoState σ k → BuchbergerAlgoState σ k → Prop
  | step_zero {G : List (MvPolynomial σ k)} {Q : List (ℕ × ℕ)} {i j : ℕ}
      (hQ : Q ≠ []) (hsel : nextPair G Q = some (i, j)) (hpQ : (i, j) ∈ Q)
      (hrem : m.IsRemainder (fieldSPolynomial m (G.getD i 0) (G.getD j 0))
        ({f | f ∈ G} : Set (MvPolynomial σ k)) 0) :
      BuchbergerAlgoStep kind m nextPair ⟨G, Q.filter (· != (i, j))⟩ ⟨G, Q⟩
  | step_nonzero {G : List (MvPolynomial σ k)} {Q : List (ℕ × ℕ)} {i j : ℕ}
      {g : MvPolynomial σ k}
      (hQ : Q ≠ []) (hsel : nextPair G Q = some (i, j)) (hpQ : (i, j) ∈ Q)
      (hrem : m.IsRemainder (fieldSPolynomial m (G.getD i 0) (G.getD j 0))
        ({f | f ∈ G} : Set (MvPolynomial σ k)) g)
      (hg : g ≠ 0) :
      BuchbergerAlgoStep kind m nextPair
        ⟨G ++ [g], applyPairsUpdate kind m (G ++ [g]) G.length (Q.filter (· != (i, j)))⟩
        ⟨G, Q⟩

private lemma length_filter_bne_lt_of_mem {α : Type*} [BEq α] [LawfulBEq α]
    {x : α} {l : List α} (hx : x ∈ l) : (l.filter (· != x)).length < l.length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with rfl | hxl
    · rw [List.filter_cons]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · rw [List.filter_cons]; split_ifs
      · simp only [List.length_cons]; exact Nat.succ_lt_succ (ih hxl)
      · simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **Well-foundedness of Algorithm 1.** For every `PairsUpdate` routine `kind` and any
candidate selector `nextPair`, `BuchbergerAlgoStep kind m nextPair` terminates in finitely many
iterations whenever `σ` is finite. -/
theorem wellFounded_buchbergerAlgoStep [Finite σ] (kind : BuchbergerUpdateKind)
    (m : MonomialOrder σ)
    (nextPair : List (MvPolynomial σ k) → List (ℕ × ℕ) → Option (ℕ × ℕ)) :
    WellFounded (BuchbergerAlgoStep kind m nextPair) := by
  let wfI : WellFounded ((· > ·) : Ideal (MvPolynomial σ k) → Ideal (MvPolynomial σ k) → Prop) :=
    wellFounded_gt
  let wfL : WellFounded
      (Prod.Lex ((· > ·) : Ideal (MvPolynomial σ k) → Ideal (MvPolynomial σ k) → Prop)
        ((· < ·) : ℕ → ℕ → Prop)) :=
    WellFounded.prod_lex wfI wellFounded_lt
  refine Subrelation.wf (r := InvImage (Prod.Lex (· > ·) (· < ·))
    (fun st : BuchbergerAlgoState σ k ↦
      (Ideal.span (m.leadingTerm '' ({f | f ∈ st.G} : Set (MvPolynomial σ k))), st.Q.length)))
    ?_ (InvImage.wf _ wfL)
  intro st' st hstep
  cases hstep with
  | step_zero _ _ hpQ _ =>
    exact Prod.Lex.right _ (length_filter_bne_lt_of_mem hpQ)
  | @step_nonzero G Q i j g _ _ _ hrem hg =>
    refine Prod.Lex.left _ _ ?_
    change Ideal.span (m.leadingTerm '' ({f | f ∈ G} : Set (MvPolynomial σ k))) <
      Ideal.span (m.leadingTerm '' ({f | f ∈ G ++ [g]} : Set (MvPolynomial σ k)))
    have hset : ({f | f ∈ G ++ [g]} : Set (MvPolynomial σ k)) = insert g {f | f ∈ G} := by
      ext x; simp [or_comm]
    rw [hset]
    exact hrem.span_leadingTerm_lt hg

private lemma step_preserves_invariants {kind : BuchbergerUpdateKind} {m : MonomialOrder σ}
    {nextPair : List (MvPolynomial σ k) → List (ℕ × ℕ) → Option (ℕ × ℕ)}
    {st' st : BuchbergerAlgoState σ k} (hstep : BuchbergerAlgoStep kind m nextPair st' st)
    (hG0 : ∀ f ∈ st.G, f ≠ 0) (hQ : IsValidPairQueue st.G.length st.Q)
    (hInv : StateChainInv kind m st.G st.Q) :
    (∀ f ∈ st'.G, f ≠ 0) ∧ IsValidPairQueue st'.G.length st'.Q ∧
      StateChainInv kind m st'.G st'.Q ∧ (∀ f ∈ st.G, f ∈ st'.G) ∧
      Ideal.span ({f | f ∈ st'.G} : Set (MvPolynomial σ k)) =
        Ideal.span ({f | f ∈ st.G} : Set (MvPolynomial σ k)) := by
  cases hstep with
  | @step_zero G Q i j _ _ hpQ hrem =>
    have hij := (isValidPairQueue_iff G.length Q).1 hQ (i, j) hpQ
    have hiG : i < G.length := hij.1.trans hij.2
    have hjG : j < G.length := hij.2
    rw [getD_eq_getElem G 0 hiG, getD_eq_getElem G 0 hjG] at hrem
    have hrep := hasFinLcmRepresentation_of_isRemainder_fieldSPolynomial_zero hiG hjG hrem
    refine ⟨hG0, hQ.filter _, ?_, fun _ h ↦ h, rfl⟩
    rw [stateChainInv_def] at hInv ⊢
    have houtside : ∀ hcov : AllOutsideQCovered m G Q,
        AllOutsideQCovered m G (Q.filter (· != (i, j))) := by
      intro hcov; rw [allOutsideQCovered_def] at hcov ⊢; intro u v huv hv hn1 hn2
      by_cases huv_eq : u = i ∧ v = j
      · rcases huv_eq with ⟨rfl, rfl⟩; exact .of_hasFinLcm hiG hjG le_rfl hrep
      · have hn1Q : (u, v) ∉ Q := fun hmem ↦ hn1 (List.mem_filter.2 ⟨hmem, by
          simp [bne_iff_ne, Ne.symm, huv_eq]⟩)
        have hn2Q : (v, u) ∉ Q := fun hmem ↦ hn2 (List.mem_filter.2 ⟨hmem, by
          simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
          rintro rfl rfl; omega⟩)
        exact hcov u v huv hv hn1Q hn2Q
    cases kind with
    | naive => exact houtside hInv
    | basic => exact houtside hInv
    | basicSeq cut => exact houtside hInv
    | gebauerMoller =>
      rw [pairChainInv_def] at hInv ⊢; intro u v huv hv
      refine (hInv u v huv hv).replace_queue fun a b ha hb hab ↦ ?_
      by_cases heq : (a, b) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inr hrep
      · exact Or.inl (List.mem_filter.2 ⟨hab, by simp [bne_iff_ne, heq]⟩)
  | @step_nonzero G Q i j g _ _ hpQ hrem hg =>
    have hij := (isValidPairQueue_iff G.length Q).1 hQ (i, j) hpQ
    have hiG : i < G.length := hij.1.trans hij.2
    have hjG : j < G.length := hij.2
    rw [getD_eq_getElem G 0 hiG, getD_eq_getElem G 0 hjG] at hrem
    have hrep' := hasFinLcmRepresentation_of_isRemainder_append hiG hjG hrem
    let Q₁ := Q.filter (· != (i, j))
    let G' := G ++ [g]
    have hG'0 : ∀ f ∈ G', f ≠ 0 := by
      intro f hf; rcases List.mem_append.1 hf with hfG | hfg
      · exact hG0 f hfG
      · rcases List.mem_singleton.1 hfg with rfl; exact hg
    have hQ' : IsValidPairQueue G'.length (applyPairsUpdate kind m G' G.length Q₁) := by
      have hlen : G'.length = G.length + 1 := by simp [G']
      rw [hlen]; exact (hQ.filter _).applyPairsUpdate kind m G'
    have hState' : StateChainInv kind m G' (applyPairsUpdate kind m G' G.length Q₁) := by
      rw [stateChainInv_def] at hInv ⊢; rw [applyPairsUpdate_def]
      have hext : AllOutsideQCovered m G Q → ∀ u v : ℕ, u < v → v < G.length →
          (u, v) ∉ Q₁ → (v, u) ∉ Q₁ →
          PairChainCovered m G' [] (pairLcm m (G'.getD u 0) (G'.getD v 0)) u v := by
        intro hcov u v huv hv hn1 hn2
        by_cases huv_eq : u = i ∧ v = j
        · rcases huv_eq with ⟨rfl, rfl⟩
          exact .of_hasFinLcm (by simp [G', hiG.trans (Nat.lt_succ_self _)])
            (by simp [G', hjG.trans (Nat.lt_succ_self _)]) le_rfl hrep'
        · have hn1Q : (u, v) ∉ Q := fun hmem ↦ hn1 (List.mem_filter.2 ⟨hmem, by
            simp [bne_iff_ne, Ne.symm, huv_eq]⟩)
          have hn2Q : (v, u) ∉ Q := fun hmem ↦ hn2 (List.mem_filter.2 ⟨hmem, by
            simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
            rintro rfl rfl; omega⟩)
          rw [allOutsideQCovered_def] at hcov
          have hc := (hcov u v huv hv hn1Q hn2Q).extend_basis (g := g)
          rwa [getD_append_left G g 0 (huv.trans hv), getD_append_left G g 0 hv]
      cases kind with
      | naive => exact allOutsideQCovered_naivePairsUpdate (hext hInv)
      | basic => exact allOutsideQCovered_basicPairsUpdate (hext hInv)
      | basicSeq cut => exact allOutsideQCovered_basicPairsSeqUpdate cut (hQ.filter _) (hext hInv)
      | gebauerMoller =>
        dsimp only at hInv
        rw [pairChainInv_def] at hInv
        refine pairChainInv_gebauerMollerPairsUpdate fun u v huv hv ↦ ?_
        have hc := (hInv u v huv hv).extend_basis (g := g)
        rw [getD_append_left G g 0 (huv.trans hv), getD_append_left G g 0 hv]
        refine hc.replace_queue fun a b ha hb hab ↦ ?_
        by_cases heq : (a, b) = (i, j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inr hrep'
        · exact Or.inl (List.mem_filter.2 ⟨hab, by simp [bne_iff_ne, heq]⟩)
    have hsub : ∀ f ∈ G, f ∈ G' := fun f hf ↦ List.mem_append_left _ hf
    have hspan : Ideal.span ({f | f ∈ G'} : Set (MvPolynomial σ k)) =
        Ideal.span ({f | f ∈ G} : Set (MvPolynomial σ k)) := by
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono fun x hx ↦ hsub x hx)
      intro x hx; simp only [SetLike.mem_coe, Set.mem_ofPred_eq] at hx ⊢
      rcases List.mem_append.1 hx with hxG | hxg
      · exact Ideal.subset_span hxG
      · rcases List.mem_singleton.1 hxg with rfl
        have hSmem : fieldSPolynomial m G[i] G[j] ∈
            Ideal.span ({f | f ∈ G} : Set (MvPolynomial σ k)) :=
          fieldSPolynomial_mem_span m (List.getElem_mem hiG) (List.getElem_mem hjG)
        have hsubmem := hrem.sub_mem_span
        simpa using sub_mem hSmem hsubmem
    exact ⟨hG'0, hQ', hState', hsub, hspan⟩

private lemma initBuchbergerState_invariants (kind : BuchbergerUpdateKind) (m : MonomialOrder σ)
    {F : List (MvPolynomial σ k)} (hF0 : ∀ f ∈ F, f ≠ 0) :
    (initBuchbergerState kind m F).G = F ∧
      (∀ f ∈ (initBuchbergerState kind m F).G, f ≠ 0) ∧
      IsValidPairQueue (initBuchbergerState kind m F).G.length
        (initBuchbergerState kind m F).Q ∧
      StateChainInv kind m (initBuchbergerState kind m F).G
        (initBuchbergerState kind m F).Q := by
  cases F with
  | nil =>
    simp only [initBuchbergerState]
    refine ⟨trivial, by simp, isValidPairQueue_nil 0, ?_⟩
    rw [stateChainInv_def]
    cases kind <;> simp [allOutsideQCovered_def, pairChainInv_def]
  | cons f₁ fs =>
    let stepFn : BuchbergerAlgoState σ k → MvPolynomial σ k → BuchbergerAlgoState σ k :=
      fun st f ↦ let G' := st.G ++ [f]; ⟨G', applyPairsUpdate kind m G' st.G.length st.Q⟩
    have hfold : ∀ (l : List (MvPolynomial σ k)) (st : BuchbergerAlgoState σ k),
        (∀ x ∈ l, x ≠ 0) → (∀ x ∈ st.G, x ≠ 0) → IsValidPairQueue st.G.length st.Q →
        StateChainInv kind m st.G st.Q →
        let res := l.foldl stepFn st
        res.G = st.G ++ l ∧ (∀ x ∈ res.G, x ≠ 0) ∧
          IsValidPairQueue res.G.length res.Q ∧ StateChainInv kind m res.G res.Q := by
      intro l
      induction l with
      | nil => intro st _ hG0 hQ hSt; exact ⟨by simp, hG0, hQ, hSt⟩
      | cons a l ih =>
        intro st hl hG0 hQ hSt
        have ha0 : a ≠ 0 := hl a List.mem_cons_self
        have hl0 : ∀ x ∈ l, x ≠ 0 := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
        have hst'G : ∀ x ∈ st.G ++ [a], x ≠ 0 := by
          intro x hx; rcases List.mem_append.1 hx with hx | hxa
          · exact hG0 x hx
          · rcases List.mem_singleton.1 hxa with rfl; exact ha0
        have hst'Q : IsValidPairQueue (st.G ++ [a]).length
            (applyPairsUpdate kind m (st.G ++ [a]) st.G.length st.Q) := by
          rw [List.length_append, List.length_singleton]; exact hQ.applyPairsUpdate kind m _
        have hst'Inv := stateChainInv_append_init kind (g := a) hQ hSt
        obtain ⟨hresG, hres0, hresQ, hresInv⟩ := ih (stepFn st a) hl0 hst'G hst'Q hst'Inv
        refine ⟨?_, hres0, hresQ, hresInv⟩
        rw [List.foldl_cons, hresG, List.append_assoc]; rfl
    have hst0_G : ∀ x ∈ ([f₁] : List (MvPolynomial σ k)), x ≠ 0 := by
      intro x hx; rcases List.mem_singleton.1 hx with rfl; exact hF0 x List.mem_cons_self
    have hst0_Inv : StateChainInv kind m [f₁] [] := by
      rw [stateChainInv_def]
      cases kind <;> (
        simp only [allOutsideQCovered_def, pairChainInv_def]
        intro i j hij hj; simp at hj; omega)
    obtain ⟨hG, h0, hQ, hInv⟩ := hfold fs ⟨[f₁], []⟩
      (fun x hx ↦ hF0 x (List.mem_cons_of_mem f₁ hx)) hst0_G (isValidPairQueue_nil 1) hst0_Inv
    simpa [initBuchbergerState, stepFn] using ⟨hG, h0, hQ, hInv⟩

/-- **Theorem 2.** For any monomial order `m` in finitely many
variables (`[Finite σ]`), any finite generating list `F : List (MvPolynomial σ k)` of nonzero
polynomials, any `PairsUpdate` routine `kind`, and any valid pair selector `nextPair`, Algorithm 1
terminates in finitely many `BuchbergerAlgoStep` iterations at a state `st_final` with empty queue
whose generators form a Gröbner basis (`IsPaperGroebnerBasis`) for `Ideal.span {f | f ∈ F}`. -/
theorem theorem2_buchberger_algorithm [Finite σ] (kind : BuchbergerUpdateKind)
    (m : MonomialOrder σ)
    (nextPair : List (MvPolynomial σ k) → List (ℕ × ℕ) → Option (ℕ × ℕ))
    (hsel : IsValidPairSelector nextPair) {F : List (MvPolynomial σ k)}
    (hF0 : ∀ f ∈ F, f ≠ 0) :
    ∃ st_final : BuchbergerAlgoState σ k,
      Relation.ReflTransGen (fun a b ↦ BuchbergerAlgoStep kind m nextPair b a)
        (initBuchbergerState kind m F) st_final ∧
      st_final.Q = [] ∧
      (∀ f ∈ F, f ∈ st_final.G) ∧
      Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) =
        Ideal.span ({f | f ∈ F} : Set (MvPolynomial σ k)) ∧
      IsPaperGroebnerBasis m ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) := by
  let st₀ := initBuchbergerState kind m F
  obtain ⟨hG_eq, hG0₀, hQ₀, hInv₀⟩ := initBuchbergerState_invariants kind m hF0
  suffices h : ∀ st : BuchbergerAlgoState σ k,
      (∀ f ∈ st.G, f ≠ 0) → IsValidPairQueue st.G.length st.Q →
      StateChainInv kind m st.G st.Q →
      ∃ st_final : BuchbergerAlgoState σ k,
        Relation.ReflTransGen (fun a b ↦ BuchbergerAlgoStep kind m nextPair b a) st st_final ∧
        st_final.Q = [] ∧
        (∀ f ∈ st.G, f ∈ st_final.G) ∧
        Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) =
          Ideal.span ({f | f ∈ st.G} : Set (MvPolynomial σ k)) ∧
        IsPaperGroebnerBasis m ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) by
    obtain ⟨st_fin, hrt, hQfin, hsub, hspan, hgb⟩ := h st₀ hG0₀ hQ₀ hInv₀
    rw [hG_eq] at hsub hspan
    exact ⟨st_fin, hrt, hQfin, hsub, hspan, hgb⟩
  intro st
  refine (wellFounded_buchbergerAlgoStep kind m nextPair).induction
    (C := fun st ↦ (∀ f ∈ st.G, f ≠ 0) → IsValidPairQueue st.G.length st.Q →
      StateChainInv kind m st.G st.Q →
      ∃ st_final : BuchbergerAlgoState σ k,
        Relation.ReflTransGen (fun a b ↦ BuchbergerAlgoStep kind m nextPair b a) st st_final ∧
        st_final.Q = [] ∧ (∀ f ∈ st.G, f ∈ st_final.G) ∧
        Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) =
          Ideal.span ({f | f ∈ st.G} : Set (MvPolynomial σ k)) ∧
        IsPaperGroebnerBasis m ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)))
    st fun st ih hG0 hQ hInv ↦ ?_
  by_cases hQempty : st.Q = []
  · refine ⟨st, Relation.ReflTransGen.refl, hQempty, fun _ h ↦ h, rfl, ?_⟩
    apply isPaperGroebnerBasis_of_pairChainInv_nil hG0
    rw [← hQempty]; exact pairChainInv_of_stateChainInv kind hInv
  · obtain ⟨⟨i, j⟩, hpQ, hnp⟩ := (hsel st.G st.Q).2 hQempty
    obtain ⟨g, hrem⟩ := m.exists_isRemainder (fun _ _ hb0 ↦ m.isUnit_leadingCoeff.2 hb0)
      (fieldSPolynomial m (st.G.getD i 0) (st.G.getD j 0))
    by_cases hg0 : g = 0
    · subst hg0
      have hstep : BuchbergerAlgoStep kind m nextPair ⟨st.G, st.Q.filter (· != (i, j))⟩ st :=
        BuchbergerAlgoStep.step_zero hQempty hnp hpQ hrem
      obtain ⟨hG0', hQ', hInv', hsub', hspan'⟩ := step_preserves_invariants hstep hG0 hQ hInv
      obtain ⟨st_fin, hrt, hQfin, hsub, hspan, hgb⟩ := ih _ hstep hG0' hQ' hInv'
      exact ⟨st_fin, Relation.ReflTransGen.head hstep hrt, hQfin, fun f hf ↦ hsub _ (hsub' f hf),
        hspan.trans hspan', hgb⟩
    · have hstep : BuchbergerAlgoStep kind m nextPair
          ⟨st.G ++ [g], applyPairsUpdate kind m (st.G ++ [g]) st.G.length
            (st.Q.filter (· != (i, j)))⟩ st :=
        BuchbergerAlgoStep.step_nonzero hQempty hnp hpQ hrem hg0
      obtain ⟨hG0', hQ', hInv', hsub', hspan'⟩ := step_preserves_invariants hstep hG0 hQ hInv
      obtain ⟨st_fin, hrt, hQfin, hsub, hspan, hgb⟩ := ih _ hstep hG0' hQ' hInv'
      exact ⟨st_fin, Relation.ReflTransGen.head hstep hrt, hQfin, fun f hf ↦ hsub _ (hsub' f hf),
        hspan.trans hspan', hgb⟩

/-- Arbitrary-list version of Theorem 2: filtering zero entries
from `F` preserves `Ideal.span {f | f ∈ F}` and lets Algorithm 1 terminate at a Gröbner basis. -/
theorem theorem2_buchberger_algorithm_filter [Finite σ] (kind : BuchbergerUpdateKind)
    (m : MonomialOrder σ)
    (nextPair : List (MvPolynomial σ k) → List (ℕ × ℕ) → Option (ℕ × ℕ))
    (hsel : IsValidPairSelector nextPair) (F : List (MvPolynomial σ k)) :
    let F' := F.filter fun p ↦ @decide (p ≠ 0) (Classical.propDecidable _)
    ∃ st_final : BuchbergerAlgoState σ k,
      Relation.ReflTransGen (fun a b ↦ BuchbergerAlgoStep kind m nextPair b a)
        (initBuchbergerState kind m F') st_final ∧
      st_final.Q = [] ∧
      (∀ f ∈ F', f ∈ st_final.G) ∧
      Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) =
        Ideal.span ({f | f ∈ F} : Set (MvPolynomial σ k)) ∧
      IsPaperGroebnerBasis m ({f | f ∈ st_final.G} : Set (MvPolynomial σ k)) := by
  intro F'
  have hF'0 : ∀ f ∈ F', f ≠ 0 := fun f hf ↦
    (@of_decide_eq_true _ (Classical.propDecidable _)) (List.mem_filter.1 hf).2
  obtain ⟨st_fin, hrt, hQfin, hsub, hspan, hgb⟩ :=
    theorem2_buchberger_algorithm kind m nextPair hsel hF'0
  have hspanF : Ideal.span ({f | f ∈ F'} : Set (MvPolynomial σ k)) =
      Ideal.span ({f | f ∈ F} : Set (MvPolynomial σ k)) := by
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 ?_)
    · intro x hx; simp only [F', Set.mem_ofPred_eq, List.mem_filter] at hx ⊢; exact hx.1
    · intro x hx; simp only [SetLike.mem_coe, Set.mem_ofPred_eq] at hx ⊢
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem _
      · exact Ideal.subset_span (by
          simp only [F', Set.mem_ofPred_eq, List.mem_filter,
            @decide_eq_true_iff _ (Classical.propDecidable _)]
          exact ⟨hx, hx0⟩)
  exact ⟨st_fin, hrt, hQfin, hsub, hspan.trans hspanF, hgb⟩

/-- Paper-level statement of Theorem 2: for every finite set
`F : Finset (MvPolynomial σ k)` over a polynomial ring in finitely many variables, Algorithm 1
constructs a Gröbner basis `G` for `Ideal.span F` in finitely many steps. -/
theorem theorem2_ideal_finset_exists [Finite σ] (kind : BuchbergerUpdateKind) (m : MonomialOrder σ)
    (nextPair : List (MvPolynomial σ k) → List (ℕ × ℕ) → Option (ℕ × ℕ))
    (hsel : IsValidPairSelector nextPair) (F : Finset (MvPolynomial σ k)) :
    ∃ G : Finset (MvPolynomial σ k),
      (∀ f ∈ F, f ≠ 0 → f ∈ G) ∧
      Ideal.span (G : Set (MvPolynomial σ k)) = Ideal.span (F : Set (MvPolynomial σ k)) ∧
      IsPaperGroebnerBasis m (G : Set (MvPolynomial σ k)) := by
  classical
  let L := F.toList
  obtain ⟨st_fin, _, _, hsub, hspan, hgb⟩ :=
    theorem2_buchberger_algorithm_filter kind m nextPair hsel L
  have hL : ({f | f ∈ L} : Set (MvPolynomial σ k)) = (F : Set (MvPolynomial σ k)) := by
    ext x; simp [L]
  have hG : (st_fin.G.toFinset : Set (MvPolynomial σ k)) = {f | f ∈ st_fin.G} := by
    ext x; simp
  rw [hL, ← hG] at hspan; rw [← hG] at hgb
  refine ⟨st_fin.G.toFinset, fun f hf hf0 ↦ ?_, hspan, hgb⟩
  rw [List.mem_toFinset]
  exact hsub f (List.mem_filter.2 ⟨Finset.mem_toList.2 hf,
    (@decide_eq_true_iff _ (Classical.propDecidable _)).2 hf0⟩)

end BuchbergerAlgorithmMain

end Papers.arxiv_2606_07321
