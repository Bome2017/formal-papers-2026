module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29520.StateWalksAndTableaux
public import Papers.arxiv_2605_29520.WordPosetAndMatrixEntries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transition Probability Matrix via Skew-Diagram Exponential Generating Functions

Formalizes the restricted forward neighborhood, the column word-diagram bijection, absolute
summability bounded by $e^{(N+1)|t|}$, and the skew-diagram EGF expansion of
$(P(t))_{\mathrm{idx}(y), \mathrm{idx}(x)}$ (`transitionProbMatrix_eq_tsum_skewDiagrams`) for
`arXiv:2605.29520v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `forwardNeighborhoodOn`, `forwardNeighborhoodOn_subset_forwardNeighborhood`,
  `forwardNeighborhoodOn_univ`: restricted forward neighborhood $\mathcal{N}^+(y, I)$ dual to
  $\mathcal{N}^-(z, I)$.
- `ValidColumnState`, `decodeColumnWord`, `decodeColumnWord_wordOfValid`,
  `evalGenWord_eq_zero_of_decodeColumnWord_none`, `homTasepGen_pow_idxEquiv_eq_sum_boxDiagrams`:
  exact bijection between column-$x$-nonzero generator words in $\Sigma^n$ and pairs
  $(D, \ell)$ with $D \in D^{N+1}_{\xi, \eta}$ and $\ell \in F(D, n)$.
- `ProbMatrixTermIndex`, `summable_norm_probMatrixTerm`, `tsum_norm_probMatrixTerm_le_exp`,
  `summable_skewDiagrams_egf`, `transitionProbMatrix_eq_tsum_skewDiagrams`: absolute summability
  bound and order-theoretic series for $(P(t))_{\mathrm{idx}(y), \mathrm{idx}(x)}$ over
  $z \in \mathcal{N}^+(y)$ and canonical $D \in D^{N+1}_{\xi, \eta}$ satisfying
  $z \in \mathcal{N}^+(y, I_D)$.

## Source correspondence

- `main.tex` (`arXiv:2605.29520v1`, Sec. 3.2, ll. 929--984,
  Theorem 2 `\label{prob matrix theorem}`, Equations `\label{prob exp}`,
  and `\label{final sum}`). Concrete Figure 3 and statement-discrepancy witnesses live in
  `Papers.arxiv-2605.29520.TransitionMatrixWitnesses`.

## Formalization Notes

See `Papers.arxiv-2605.29520.TransitionMatrixWitnesses` and `README.md#formalization-notes` for
compiled counterexamples
establishing the active-site condition $z \in \mathcal{N}^+(y, I_D)$, boundary-inclusive
$\mathcal{N}^+(y)$ and reversed-move count $\kappa(y, z)$, and canonical translation representatives
`skewDiagrams` in Theorem 2 (`main.tex:929--936`).
-/

public section

namespace Papers.arxiv_2605_29520

open Finset

/-! ### 1. Restricted forward neighborhood and skew-diagram entry reduction -/

/-- Restricted forward neighborhood $\mathcal{N}^+(y, I)$: configurations $z$ obtained from $y$ by
simultaneously advancing particles whose move sites all lie in $I$. -/
def forwardNeighborhoodOn {N : ℕ} (y : Config N) (I : Finset (Fin N)) : Set (Config N) :=
  {z | ∃ S : Finset (Fin (N + 1)),
    (∀ k ∈ S, IsRevMoveEnabled k z ∧ moveSites N k ⊆ I) ∧ y = applyReverseMoves N S z}

/-- Definitional unfolding of `forwardNeighborhoodOn`. -/
lemma forwardNeighborhoodOn_def {N : ℕ} (y : Config N) (I : Finset (Fin N)) :
    forwardNeighborhoodOn y I = {z | ∃ S : Finset (Fin (N + 1)),
      (∀ k ∈ S, IsRevMoveEnabled k z ∧ moveSites N k ⊆ I) ∧ y = applyReverseMoves N S z} := by
  rfl

/-- Membership equivalence `z ∈ forwardNeighborhoodOn y I ↔ y ∈ reverseNeighborhoodOn z I`. -/
@[simp, grind =]
theorem mem_forwardNeighborhoodOn_iff {N : ℕ} (y z : Config N) (I : Finset (Fin N)) :
    z ∈ forwardNeighborhoodOn y I ↔ y ∈ reverseNeighborhoodOn z I := by
  rw [forwardNeighborhoodOn_def, reverseNeighborhoodOn_def]; rfl

/-- Every restricted forward neighbor lies in the unrestricted forward neighborhood. -/
theorem forwardNeighborhoodOn_subset_forwardNeighborhood {N : ℕ} (y : Config N)
    (I : Finset (Fin N)) : forwardNeighborhoodOn y I ⊆ forwardNeighborhood y := by
  intro z hz
  rw [forwardNeighborhoodOn_def] at hz
  rw [forwardNeighborhood_def]
  obtain ⟨S, hS, hy⟩ := hz
  exact ⟨S, fun k hk ↦ (hS k hk).1, hy⟩

/-- Restricting `forwardNeighborhoodOn` to `Finset.univ` recovers `forwardNeighborhood`. -/
@[simp]
theorem forwardNeighborhoodOn_univ {N : ℕ} (y : Config N) :
    forwardNeighborhoodOn y Finset.univ = forwardNeighborhood y := by
  ext z
  rw [forwardNeighborhoodOn_def, forwardNeighborhood_def]
  simp only [Set.mem_ofPred_eq, subset_univ, and_true]

private lemma stripConfig_eq_outside_activeSiteSet {N : ℕ} {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    {i : Fin N} (hi : i ∉ activeSiteSet N (A \ B)) :
    outlineToConfig N (diagramOutline hA) i = outlineToConfig N (diagramOutline hB) i := by
  have hdiag (j : Fin (N + 1)) (hj : j.val = i.val ∨ j.val = i.val + 1) :
      diagHeight (N + 1) A j = diagHeight (N + 1) B j := by
    apply le_antisymm _ ((subset_iff_diagHeight_le hA hB).mp hsub j)
    by_contra! hlt
    let d : ℤ × ℤ := ((diagHeight (N + 1) A j : ℤ) - 1,
      (diagHeight (N + 1) A j : ℤ) - 1 + (j : ℤ))
    have hd_in : d ∈ A \ B := by
      have := (isValidHeightProfile_diagHeight hA).one_le j
      refine mem_sdiff.mpr ⟨eq_diagramOfHeights_diagHeight hA ▸ mem_diagramOfHeights.mpr
        ⟨j, by dsimp [d]; ring, by dsimp [d]; omega, by dsimp [d]; omega⟩, fun hm ↦ ?_⟩
      obtain ⟨j', hd, _, hltB⟩ := mem_diagramOfHeights.mp (eq_diagramOfHeights_diagHeight hB ▸ hm)
      obtain rfl : j' = j := Fin.ext (by dsimp [d] at hd; omega)
      dsimp [d] at hltB; omega
    have hlab : cellGenLabel N d = j := by
      apply Fin.ext
      have hs := cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1
        (mem_sdiff.mp hd_in).1)
      have : d.2 - d.1 = (j.val : ℤ) := by dsimp [d]; ring
      omega
    exact hi (mem_activeSiteSet.mpr ⟨d, hd_in, by rwa [hlab]⟩)
  apply Fin.ext
  rw [outlineToConfig_diagramOutline_val, outlineToConfig_diagramOutline_val,
    hdiag i.castSucc (Or.inl rfl), hdiag i.succ (Or.inr rfl)]

private lemma evalGenWord_multisetTableau_col_idxEquiv {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) (hsub : B ⊆ A)
    {n : ℕ} (ℓ : MultisetTableau (A \ B) n) (y : Config N) :
    let x := outlineToConfig N (diagramOutline hB)
    let z := outlineToConfig N (diagramOutline hA)
    let _ : Decidable (z ∈ forwardNeighborhoodOn y (activeSiteSet N (A \ B))) :=
      Classical.propDecidable _
    evalGenWord (wordOfMultisetTableau N ℓ) (idxEquiv N y) (idxEquiv N x) =
      if z ∈ forwardNeighborhoodOn y (activeSiteSet N (A \ B)) then
        (-1 : ℝ) ^ (n - (A \ B).card + revMoveCount y z)
      else 0 := by
  classical
  have h1 := evalGenWord_minimal_skew hN hA hB hsub rfl rfl ℓ y
    (outlineToConfig N (diagramOutline hB))
  dsimp only at h1 ⊢
  have hq : (fun i : Fin N ↦ if i ∈ activeSiteSet N (A \ B) then
      outlineToConfig N (diagramOutline hA) i else outlineToConfig N (diagramOutline hB) i) =
      outlineToConfig N (diagramOutline hA) := by
    funext i; split_ifs with hi
    · rfl
    · exact (stripConfig_eq_outside_activeSiteSet hA hB hsub hi).symm
  have hpair : (outlineToConfig N (diagramOutline hB),
      fun i : Fin N ↦ if i ∈ activeSiteSet N (A \ B) then
        outlineToConfig N (diagramOutline hA) i else outlineToConfig N (diagramOutline hB) i) ∈
      configPairSet (outlineToConfig N (diagramOutline hB))
        (outlineToConfig N (diagramOutline hA)) (activeSiteSet N (A \ B)) := by
    rw [hq, mem_configPairSet]
    refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun i hi ↦ ?_⟩
    exact (stripConfig_eq_outside_activeSiteSet hA hB hsub hi).symm
  rw [h1, ite_eq_left_iff.mpr (fun h ↦ absurd hpair h), hq, mem_forwardNeighborhoodOn_iff]

/-! ### 2. Column word-diagram bijection on `GenWord N n` -/

/-- Valid state `(A, ℓ)` for column `x` at word length `n`: `A` is a strip diagram containing
`minStripDiagram ((outlineToConfig N).symm x)`, and `ℓ : MultisetTableau (A \ B) n`. -/
abbrev ValidColumnState (N : ℕ) (x : Config N) (n : ℕ) : Type :=
  Σ A : {A : StripDiagram N // minStripDiagram ((outlineToConfig N).symm x) ⊆ A.1},
    MultisetTableau (A.1.1 \ minStripDiagram ((outlineToConfig N).symm x)) n

/-- Generator word associated with a valid column state `⟨A, ℓ⟩`. -/
def wordOfValidColumnState {N : ℕ} {x : Config N} {n : ℕ} (s : ValidColumnState N x n) :
    GenWord N n :=
  wordOfMultisetTableau N s.2

private lemma isTASEPEnabled_height_rel {N : ℕ} (hN : 1 ≤ N) {A : StripDiagram N}
    {k : Fin (N + 1)} (hk : IsTASEPEnabled k (stripConfig A.2)) :
    (∀ i : Fin N, i.succ = k → diagHeight (N + 1) A.1 i.castSucc = diagHeight (N + 1) A.1 k + 1) ∧
    (∀ i : Fin N, i.castSucc = k → diagHeight (N + 1) A.1 k = diagHeight (N + 1) A.1 i.succ) := by
  have hH := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight A.2)).2
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hpos : 0 < k.val := by rw [← hi]; exact Nat.succ_pos _
    have hs1 : (stripConfig A.2 i).val = 1 := by
      by_cases hkN : k.val < N
      · have he := ((isTASEPEnabled_of_pos_of_lt hpos hkN (stripConfig A.2)).mp hk).1
        rw [show (⟨k.val - 1, by omega⟩ : Fin N) = i from Fin.ext (by simp [← hi])] at he
        simp [he]
      · have hkl : k = Fin.last N := Fin.ext (by simp; omega)
        have he := (isTASEPEnabled_last_iff hN (stripConfig A.2)).mp (hkl ▸ hk)
        rw [show (⟨N - 1, by omega⟩ : Fin N) = i from Fin.ext (by
          have hval := congrArg Fin.val (hi.trans hkl)
          rw [Fin.val_succ, Fin.val_last] at hval; dsimp only; omega)] at he
        simp [he]
    have hv := stripConfig_apply_val A.2 i; have hi2 := hH i; rw [hi] at hv hi2; omega
  · have hkN : k.val < N := by rw [← hi]; exact i.isLt
    have hs0 : (stripConfig A.2 i).val = 0 := by
      by_cases hk0 : k.val = 0
      · have hk' : k = 0 := Fin.ext hk0
        have he := (isTASEPEnabled_zero_iff hN (stripConfig A.2)).mp (hk' ▸ hk)
        rw [show (⟨0, hN⟩ : Fin N) = i from Fin.ext (by
          have hval := congrArg Fin.val hi
          simp only [Fin.val_castSucc, hk0] at hval; exact hval.symm)] at he
        simp [he]
      · have he := ((isTASEPEnabled_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkN
          (stripConfig A.2)).mp hk).2
        rw [show (⟨k.val, hkN⟩ : Fin N) = i from Fin.ext (by simp [← hi])] at he; simp [he]
    have hv := stripConfig_apply_val A.2 i; have hi2 := hH i; rw [← hi]; omega

private lemma isStripDiagram_insert_diagHeight {N : ℕ} (hN : 1 ≤ N) {A : StripDiagram N}
    (k : Fin (N + 1)) (hk : IsTASEPEnabled k (stripConfig A.2)) :
    let c : ℤ × ℤ := ((diagHeight (N + 1) A.1 k : ℤ), (diagHeight (N + 1) A.1 k : ℤ) + k)
    IsStripDiagram (N + 1) (insert c A.1) ∧ c ∉ A.1 ∧ IsCorner (insert c A.1) c ∧
      cellGenLabel N c = k ∧
      ∀ j : Fin (N + 1), diagHeight (N + 1) (insert c A.1) j =
        if j = k then diagHeight (N + 1) A.1 j + 1 else diagHeight (N + 1) A.1 j := by
  let c : ℤ × ℤ := ((diagHeight (N + 1) A.1 k : ℤ), (diagHeight (N + 1) A.1 k : ℤ) + k)
  let H := diagHeight (N + 1) A.1
  let H' : Fin (N + 1) → ℕ := fun j ↦ if j = k then H j + 1 else H j
  have hH1 := isValidHeightProfile_diagHeight A.2
  have hrel := isTASEPEnabled_height_rel hN hk
  have hne (i : Fin N) := Fin.ne_of_lt i.castSucc_lt_succ
  have hH' : IsValidHeightProfile H' := by
    rw [isValidHeightProfile_iff] at hH1 ⊢
    refine ⟨by have := hH1.1; dsimp [H', H]; split_ifs <;> omega, fun i ↦ ?_⟩
    have hi := hH1.2 i
    by_cases h1 : i.castSucc = k
    · have := hrel.2 i h1
      simp only [H', h1, show i.succ ≠ k from fun h ↦ hne i (h1.trans h.symm), ↓reduceIte, H]
      omega
    · by_cases h2 : i.succ = k
      · have := hrel.1 i h2
        simp only [H', h1, h2, ↓reduceIte, H]
        omega
      · simp only [H', h1, h2, ↓reduceIte, H]; exact hi
  have hcn : c ∉ A.1 := fun hm ↦ by
    obtain ⟨k', hd, _, hlt⟩ := mem_diagramOfHeights.mp (eq_diagramOfHeights_diagHeight A.2 ▸ hm)
    obtain rfl : k' = k := Fin.ext (by dsimp [c] at hd; omega)
    dsimp [c] at hlt; omega
  have hins : insert c A.1 = diagramOfHeights H' := by
    ext p; rw [mem_insert, eq_diagramOfHeights_diagHeight A.2, mem_diagramOfHeights,
      mem_diagramOfHeights]
    constructor
    · rintro (rfl | ⟨k', hd, h0, hlt⟩)
      · exact ⟨k, by dsimp [c]; ring, by dsimp [c]; omega, by dsimp [H', c, H]; simp⟩
      · exact ⟨k', hd, h0, by dsimp [H', H]; split_ifs <;> omega⟩
    · rintro ⟨k', hd, h0, hlt⟩
      by_cases hk' : k' = k
      · subst hk'; simp only [H', ↓reduceIte, H] at hlt
        rcases eq_or_ne p.1 (diagHeight (N + 1) A.1 k') with hr | hne'
        · exact Or.inl (Prod.ext hr (by dsimp [c]; omega))
        · exact Or.inr ⟨k', hd, h0, by omega⟩
      · simp only [H', hk', ↓reduceIte, H] at hlt; exact Or.inr ⟨k', hd, h0, hlt⟩
  have hstrip : IsStripDiagram (N + 1) (insert c A.1) :=
    isStripDiagram_iff_exists_heightProfile.mpr ⟨H', hH', hins⟩
  have hadj : (youngDigraph (N + 1)).Adj A ⟨insert c A.1, hstrip⟩ :=
    youngDigraph_adj_iff.mpr ⟨c, hcn, rfl⟩
  obtain ⟨c', hc'n, hc'ins, hc'cor⟩ :=
    (youngDigraph_adj_iff_corner A ⟨insert c A.1, hstrip⟩).mp hadj
  have hc'eq : c' = c := by
    have hm : c' ∈ insert c A.1 := by
      change c' ∈ (⟨insert c A.1, hstrip⟩ : StripDiagram N).1
      rw [hc'ins]; exact mem_insert_self c' A.1
    exact (mem_insert.mp hm).elim id fun h ↦ absurd h hc'n
  have hcor : IsCorner (insert c A.1) c := hc'eq ▸ hc'cor
  have hlab : cellGenLabel N c = k := Fin.ext (by
    have hs := cellGenLabel_val_of_mem_infiniteStrip
      ((isStripDiagram_iff.mp hstrip).1 (mem_insert_self c A.1))
    have : c.2 - c.1 = (k.val : ℤ) := by dsimp [c]; ring
    omega)
  have hdiag (j : Fin (N + 1)) : diagHeight (N + 1) (insert c A.1) j =
      if j = k then H j + 1 else H j := by
    rw [hins, diagHeight_diagramOfHeights]
  exact ⟨hstrip, hcn, hcor, hlab, hdiag⟩

private lemma cornerAt_mem_of_mem_cornerGenLabels {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {k : Fin (N + 1)}
    (hk : k ∈ cornerGenLabels N (A \ B)) :
    let c : ℤ × ℤ := ((diagHeight (N + 1) A k : ℤ) - 1, (diagHeight (N + 1) A k : ℤ) - 1 + k)
    c ∈ A \ B ∧ IsCorner (A \ B) c ∧ cellGenLabel N c = k := by
  intro c
  obtain ⟨d, hdAB, hdc, hlab⟩ := mem_cornerGenLabels.mp hk
  obtain ⟨k', hdeq, _, _, _⟩ := (isCorner_sdiff_iff_diagHeight hN hA hB).mp hdc
  have hdk' : cellGenLabel N d = k' := by
    apply Fin.ext
    have hs := cellGenLabel_val_of_mem_infiniteStrip
      ((isStripDiagram_iff.mp hA).1 (mem_sdiff.mp hdAB).1)
    have : d.2 - d.1 = (k'.val : ℤ) := by rw [hdeq]; ring
    omega
  obtain rfl : k' = k := hdk'.symm.trans hlab
  have hdc_eq : d = c := hdeq
  rw [← hdc_eq]; exact ⟨hdAB, hdc, hlab⟩

private lemma corner_eq_cornerAt {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {d : ℤ × ℤ}
    (hd : d ∈ A \ B) (hdc : IsCorner (A \ B) d) :
    let k := cellGenLabel N d
    d = ((diagHeight (N + 1) A k : ℤ) - 1, (diagHeight (N + 1) A k : ℤ) - 1 + k) := by
  intro k
  obtain ⟨k', hdeq, _, _, _⟩ := (isCorner_sdiff_iff_diagHeight hN hA hB).mp hdc
  have hdk' : k = k' := Fin.ext (by
    have hs := cellGenLabel_val_of_mem_infiniteStrip
      ((isStripDiagram_iff.mp hA).1 (mem_sdiff.mp hd).1)
    have : d.2 - d.1 = (k'.val : ℤ) := by rw [hdeq]; ring
    omega)
  rwa [hdk']

private lemma isRevMoveEnabled_of_mem_cornerGenLabels {N : ℕ} (hN : 1 ≤ N) {A B : Diagram}
    (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) {k : Fin (N + 1)}
    (hk : k ∈ cornerGenLabels N (A \ B)) : IsRevMoveEnabled k (stripConfig hA) := by
  obtain ⟨d, hd, hcor, hlab⟩ := mem_cornerGenLabels.mp hk
  obtain ⟨k', hdeq, _, hkL, hkR⟩ := (isCorner_sdiff_iff_diagHeight hN hA hB).mp hcor
  have hkk' : k = k' := by
    rw [← hlab]; apply Fin.ext
    have hs := cellGenLabel_val_of_mem_infiniteStrip
      ((isStripDiagram_iff.mp hA).1 (mem_sdiff.mp hd).1)
    have : d.2 - d.1 = (k'.val : ℤ) := by rw [hdeq]; ring
    omega
  subst hkk'
  rw [isRevMoveEnabled_iff_forall]; refine ⟨hN, fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩
  · have hre : r = ⟨k.val, by omega⟩ := Fin.ext hr
    rw [hre]; apply Fin.ext; rw [stripConfig_apply_val]
    have hRk := hkR (by omega : k.val < N)
    rw [show (⟨k.val, by omega⟩ : Fin N).castSucc = k from Fin.ext rfl,
      show (⟨k.val, by omega⟩ : Fin N).succ = ⟨k.val + 1, by omega⟩ from Fin.ext rfl]
    omega
  · have hre : r = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hre]; apply Fin.ext; rw [stripConfig_apply_val]
    have hLk := hkL (by omega : 0 < k.val)
    rw [show (⟨k.val - 1, by omega⟩ : Fin N).castSucc = ⟨k.val - 1, by omega⟩ from Fin.ext rfl,
      show (⟨k.val - 1, by omega⟩ : Fin N).succ = k from Fin.ext (by simp; omega)]
    omega

private lemma not_isRevMoveEnabled_of_isTASEPEnabled {N : ℕ} {k : Fin (N + 1)} {z : Config N}
    (hk : IsTASEPEnabled k z) : ¬ IsRevMoveEnabled k z := fun hr ↦ by
  obtain ⟨hN, hrf⟩ := (isRevMoveEnabled_iff_forall k z).mp hr
  rcases eq_or_ne k.val 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0
    have h1 := (hrf ⟨0, hN⟩).1 rfl; have h0 := (isTASEPEnabled_zero_iff hN z).mp hk
    rw [h0] at h1; exact absurd h1 (by decide)
  · by_cases hkN : k.val < N
    · have h0 := (hrf ⟨k.val - 1, by omega⟩).2 (by dsimp; omega)
      have h1 := ((isTASEPEnabled_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkN z).mp hk).1
      rw [h1] at h0; exact absurd h0 (by decide)
    · obtain rfl : k = Fin.last N := Fin.ext (by simp; omega)
      have h0 := (hrf ⟨N - 1, by omega⟩).2 (by simp; omega)
      have h1 := (isTASEPEnabled_last_iff hN z).mp hk
      rw [h1] at h0; exact absurd h0 (by decide)

private lemma isTASEPEnabled_of_applyReverseMoves {N : ℕ} (hN : 1 ≤ N)
    {k : Fin (N + 1)} {S : Finset (Fin (N + 1))} {u : Config N}
    (hkS : k ∉ S) (hkz : IsTASEPEnabled k (applyReverseMoves N S u)) : IsTASEPEnabled k u := by
  have hz_site0 {r : Fin N} (hr : r.val = k.val) (hz0 : applyReverseMoves N S u r = 0) :
      u r = 0 := by
    rw [applyReverseMoves_def] at hz0
    dsimp only at hz0
    split_ifs at hz0 with h1 h2
    · obtain ⟨m, hmS, hm⟩ := h1; exact absurd ((Fin.ext (hm.symm.trans hr) : m = k) ▸ hmS) hkS
    · exact absurd hz0 (by decide)
    · exact hz0
  have hz_site1 {r : Fin N} (hr : r.val + 1 = k.val) (hz1 : applyReverseMoves N S u r = 1) :
      u r = 1 := by
    rw [applyReverseMoves_def] at hz1
    dsimp only at hz1
    split_ifs at hz1 with h1 h2
    · exact absurd hz1 (by decide)
    · obtain ⟨m, hmS, hm⟩ := h2; exact absurd ((Fin.ext (hm.symm.trans hr) : m = k) ▸ hmS) hkS
    · exact hz1
  rcases eq_or_ne k.val 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0
    exact (isTASEPEnabled_zero_iff hN u).mpr
      (hz_site0 rfl ((isTASEPEnabled_zero_iff hN _).mp hkz))
  · by_cases hkN : k.val < N
    · obtain ⟨h1, h2⟩ := (isTASEPEnabled_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkN _).mp hkz
      exact (isTASEPEnabled_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkN u).mpr
        ⟨hz_site1 (by dsimp; omega) h1, hz_site0 rfl h2⟩
    · obtain rfl : k = Fin.last N := Fin.ext (by simp; omega)
      exact (isTASEPEnabled_last_iff hN u).mpr
        (hz_site1 (by simp; omega) ((isTASEPEnabled_last_iff hN _).mp hkz))

private lemma snoc_orderCompatible {D D' : Diagram} {m : ℕ}
    (ℓ : MultisetTableau D m) {c : ℤ × ℤ} (hsub : D ⊆ D') (hcD' : c ∈ D')
    (hsurj_alt : ∀ d ∈ D', d = c ∨ d ∈ D) (hmax : IsMax (⟨c, hcD'⟩ : ↥D')) :
    IsOrderCompatibleLabeling (Fin.snoc (fun i : Fin m ↦ (⟨(ℓ.1 i).1, hsub (ℓ.1 i).2⟩ : ↥D'))
      ⟨c, hcD'⟩) := by
  let f : Fin (m + 1) → ↥D' :=
    Fin.snoc (fun i : Fin m ↦ (⟨(ℓ.1 i).1, hsub (ℓ.1 i).2⟩ : ↥D')) ⟨c, hcD'⟩
  refine isOrderCompatibleLabeling_iff_not_gt.mpr ⟨fun d ↦ ?_, fun i j hij hlt ↦ ?_⟩
  · rcases hsurj_alt d.1 d.2 with hdc | hdD
    · exact ⟨Fin.last m, Subtype.ext (by simp [hdc])⟩
    · obtain ⟨i, hi⟩ := ℓ.2.surjective ⟨d.1, hdD⟩
      exact ⟨i.castSucc, Subtype.ext (by simp [Fin.snoc_castSucc, congrArg Subtype.val hi])⟩
  · by_cases hj : j = Fin.last m
    · subst hj
      have hjv : f (Fin.last m) = ⟨c, hcD'⟩ := Fin.snoc_last _ _
      change f (Fin.last m) < f i at hlt
      rw [hjv] at hlt; exact absurd (hmax hlt.le) (not_le_of_gt hlt)
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have hi_lt : i.val < m := lt_trans (Fin.lt_def.mp hij) j'.isLt
      have hval : (⟨i.val, hi_lt⟩ : Fin m).castSucc = i := Fin.ext rfl
      rw [← hval] at hij hlt
      simp only [Fin.snoc_castSucc] at hlt
      exact ℓ.2.not_gt (Fin.castSucc_lt_castSucc_iff.mp hij) hlt

private lemma wordOfMultisetTableau_snoc {N : ℕ} {D D' : Diagram} {m : ℕ}
    (ℓ' : MultisetTableau D m) {c : ℤ × ℤ} (hsub : D ⊆ D') (hcD' : c ∈ D')
    (hsurj_alt : ∀ d ∈ D', d = c ∨ d ∈ D) (hmax : IsMax (⟨c, hcD'⟩ : ↥D')) :
    let ℓ : MultisetTableau D' (m + 1) :=
      ⟨Fin.snoc (fun i : Fin m ↦ ⟨(ℓ'.1 i).1, hsub (ℓ'.1 i).2⟩) ⟨c, hcD'⟩,
        snoc_orderCompatible ℓ' hsub hcD' hsurj_alt hmax⟩
    wordOfMultisetTableau N ℓ = Fin.cons (cellGenLabel N c) (wordOfMultisetTableau N ℓ') := by
  intro ℓ; funext i
  cases i using Fin.cases with
  | zero =>
    simp only [wordOfMultisetTableau_apply, Fin.cons_zero]
    have hrev : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp [Fin.rev])
    dsimp only [ℓ]; rw [hrev, Fin.snoc_last]
  | succ j =>
    simp only [wordOfMultisetTableau_apply, Fin.cons_succ]
    have hrev : (j.succ : Fin (m + 1)).rev = j.rev.castSucc := Fin.ext (by simp [Fin.rev])
    dsimp only [ℓ]; rw [hrev, Fin.snoc_castSucc]

private noncomputable def stepColumnState {N : ℕ} (hN : 1 ≤ N) (x : Config N) {m : ℕ}
    (s : ValidColumnState N x m) (k : Fin (N + 1)) : Option (ValidColumnState N x (m + 1)) :=
  let B := minStripDiagram ((outlineToConfig N).symm x)
  let A := s.1.1
  let hsub := s.1.2
  let ℓ := s.2
  if hkC : k ∈ cornerGenLabels N (A.1 \ B) then
    let c : ℤ × ℤ := ((diagHeight (N + 1) A.1 k : ℤ) - 1,
      (diagHeight (N + 1) A.1 k : ℤ) - 1 + (k : ℤ))
    have hc := cornerAt_mem_of_mem_cornerGenLabels hN A.2 (isStripDiagram_minStripDiagram _) hkC
    have hmax := (isMax_iff_isCorner_of_skew hN A.2 (isStripDiagram_minStripDiagram _) hc.1).mp
      hc.2.1
    some ⟨⟨A, hsub⟩, ⟨Fin.snoc ℓ.1 ⟨c, hc.1⟩,
      snoc_orderCompatible ℓ Subset.rfl hc.1 (fun _ hd ↦ Or.inr hd) hmax⟩⟩
  else if hkE : IsTASEPEnabled k (stripConfig A.2) then
    let c : ℤ × ℤ := ((diagHeight (N + 1) A.1 k : ℤ), (diagHeight (N + 1) A.1 k : ℤ) + (k : ℤ))
    have hins := isStripDiagram_insert_diagHeight hN k hkE
    let A' : StripDiagram N := ⟨insert c A.1, hins.1⟩
    have hsubA : A.1 \ B ⊆ A'.1 \ B := fun _ hd ↦
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hd).1, (mem_sdiff.mp hd).2⟩
    have hcnB : c ∉ B := fun hm ↦ hins.2.1 (hsub hm)
    have hcD' : c ∈ A'.1 \ B := mem_sdiff.mpr ⟨mem_insert_self c A.1, hcnB⟩
    have hcor' : IsCorner (A'.1 \ B) c :=
      (isCorner_sdiff_iff (isStripDiagram_iff.mp hins.1).1
        (isStripDiagram_minStripDiagram _) hcD').mpr hins.2.2.1
    have hmax := (isMax_iff_isCorner_of_skew hN hins.1
      (isStripDiagram_minStripDiagram _) hcD').mp hcor'
    have halt : ∀ d ∈ A'.1 \ B, d = c ∨ d ∈ A.1 \ B := fun _ hd ↦
      (mem_insert.mp (mem_sdiff.mp hd).1).elim Or.inl
        fun hdA ↦ Or.inr (mem_sdiff.mpr ⟨hdA, (mem_sdiff.mp hd).2⟩)
    some ⟨⟨A', hsub.trans (subset_insert c A.1)⟩,
      ⟨Fin.snoc (fun i : Fin m ↦ ⟨(ℓ.1 i).1, hsubA (ℓ.1 i).2⟩) ⟨c, hcD'⟩,
        snoc_orderCompatible ℓ hsubA hcD' halt hmax⟩⟩
  else none

private lemma stepColumnState_word {N : ℕ} (hN : 1 ≤ N) {x : Config N} {m : ℕ}
    {s : ValidColumnState N x m} {k : Fin (N + 1)} {s' : ValidColumnState N x (m + 1)}
    (hs : stepColumnState hN x s k = some s') :
    wordOfValidColumnState s' = Fin.cons k (wordOfValidColumnState s) := by
  dsimp only [stepColumnState] at hs
  split_ifs at hs with hkC hkE
  · obtain rfl := Option.some.inj hs
    have hc := cornerAt_mem_of_mem_cornerGenLabels hN s.1.1.2 (isStripDiagram_minStripDiagram _) hkC
    have hmax := (isMax_iff_isCorner_of_skew hN s.1.1.2
      (isStripDiagram_minStripDiagram _) hc.1).mp hc.2.1
    rw [wordOfValidColumnState, wordOfMultisetTableau_snoc (N := N) s.2 Subset.rfl hc.1
      (fun _ hd ↦ Or.inr hd) hmax, hc.2.2]
    rfl
  · obtain rfl := Option.some.inj hs
    let B := minStripDiagram ((outlineToConfig N).symm x)
    let c : ℤ × ℤ := ((diagHeight (N + 1) s.1.1.1 k : ℤ),
      (diagHeight (N + 1) s.1.1.1 k : ℤ) + (k : ℤ))
    have hins := isStripDiagram_insert_diagHeight hN k hkE
    have hsubA : s.1.1.1 \ B ⊆ insert c s.1.1.1 \ B := fun _ hd ↦
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hd).1, (mem_sdiff.mp hd).2⟩
    have hcnB : c ∉ B := fun hm ↦ hins.2.1 (s.1.2 hm)
    have hcD' : c ∈ insert c s.1.1.1 \ B := mem_sdiff.mpr ⟨mem_insert_self c s.1.1.1, hcnB⟩
    have hcor' : IsCorner (insert c s.1.1.1 \ B) c :=
      (isCorner_sdiff_iff (isStripDiagram_iff.mp hins.1).1
        (isStripDiagram_minStripDiagram _) hcD').mpr hins.2.2.1
    have hmax := (isMax_iff_isCorner_of_skew hN hins.1
      (isStripDiagram_minStripDiagram _) hcD').mp hcor'
    have halt : ∀ d ∈ insert c s.1.1.1 \ B, d = c ∨ d ∈ s.1.1.1 \ B := fun _ hd ↦
      (mem_insert.mp (mem_sdiff.mp hd).1).elim Or.inl
        fun hdA ↦ Or.inr (mem_sdiff.mpr ⟨hdA, (mem_sdiff.mp hd).2⟩)
    rw [wordOfValidColumnState, wordOfMultisetTableau_snoc (N := N) s.2 hsubA hcD' halt hmax,
      hins.2.2.2.1]
    rfl

private lemma isOrderCompatibleLabeling_empty_zero (D : Diagram) :
    IsOrderCompatibleLabeling (P := ↥(D \ D)) (n := 0) fun i ↦ Fin.elim0 i :=
  isOrderCompatibleLabeling_iff_not_gt.mpr
    ⟨fun ⟨_, hc⟩ ↦ absurd hc (by simp), fun i ↦ Fin.elim0 i⟩

private lemma validColumnState_ext {N : ℕ} {x : Config N} {n : ℕ} :
    ∀ {D₁ D₂ : Diagram} {h₁ : IsStripDiagram (N + 1) D₁} {h₂ : IsStripDiagram (N + 1) D₂}
      {hs₁ : minStripDiagram ((outlineToConfig N).symm x) ⊆ D₁}
      {hs₂ : minStripDiagram ((outlineToConfig N).symm x) ⊆ D₂}
      (ℓ₁ : MultisetTableau (D₁ \ minStripDiagram ((outlineToConfig N).symm x)) n)
      (ℓ₂ : MultisetTableau (D₂ \ minStripDiagram ((outlineToConfig N).symm x)) n),
      D₁ = D₂ → (∀ i : Fin n, (ℓ₁.1 i).1 = (ℓ₂.1 i).1) →
      (⟨⟨⟨D₁, h₁⟩, hs₁⟩, ℓ₁⟩ : ValidColumnState N x n) = ⟨⟨⟨D₂, h₂⟩, hs₂⟩, ℓ₂⟩
  | _, _, _, _, _, _, ℓ₁, ℓ₂, rfl, hℓ => by
    congr 2; exact Subtype.ext (funext fun i ↦ Subtype.ext (hℓ i))

private lemma isTASEPEnabled_applyReverseMoves_singleton {N : ℕ} (hN : 1 ≤ N)
    (k : Fin (N + 1)) (η : Config N) :
    IsTASEPEnabled k (applyReverseMoves N {k} η) := by
  rcases eq_or_ne k.val 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0
    exact (isTASEPEnabled_zero_iff hN _).mpr (by simp [applyReverseMoves_def])
  · by_cases hkN : k.val < N
    · refine (isTASEPEnabled_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkN _).mpr ⟨?_, ?_⟩
      · have hne : (⟨k.val - 1, by omega⟩ : Fin N).val ≠ k.val := by dsimp; omega
        have heq : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 = k.val := by dsimp; omega
        simp [applyReverseMoves_def, hne, heq]
      · simp [applyReverseMoves_def]
    · obtain rfl : k = Fin.last N := Fin.ext (by simp; omega)
      exact (isTASEPEnabled_last_iff hN _).mpr (by
        simp [applyReverseMoves_def, show N - 1 ≠ N by omega, show N - 1 + 1 = N by omega])

/-- Decodes a length-`n` generator word from right to left into a valid column-`x` state
`(A, ℓ)` if and only if its matrix evaluation can have a nonzero entry in column `x`. -/
noncomputable def decodeColumnWord {N : ℕ} (hN : 1 ≤ N) (x : Config N) :
    ∀ n : ℕ, GenWord N n → Option (ValidColumnState N x n)
  | 0, _ =>
      let ξ := (outlineToConfig N).symm x
      let B := minStripDiagram ξ
      some ⟨⟨⟨B, isStripDiagram_minStripDiagram ξ⟩, Subset.rfl⟩,
        ⟨fun i ↦ Fin.elim0 i, isOrderCompatibleLabeling_empty_zero B⟩⟩
  | m + 1, w => (decodeColumnWord hN x m (Fin.tail w)).bind fun s ↦ stepColumnState hN x s (w 0)

/-- Right inverse: decoding `wordOfValidColumnState s` recovers `some s`. -/
theorem decodeColumnWord_wordOfValid {N : ℕ} (hN : 1 ≤ N) {x : Config N} :
    ∀ {n : ℕ} (s : ValidColumnState N x n),
      decodeColumnWord hN x n (wordOfValidColumnState s) = some s
  | 0, ⟨⟨⟨D, hD⟩, hsub⟩, ℓ⟩ => by
    have hAB : D \ minStripDiagram ((outlineToConfig N).symm x) = ∅ := by
      by_contra hne
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨i, _⟩ := ℓ.2.surjective ⟨c, hc⟩
      exact Fin.elim0 i
    exact congrArg some (validColumnState_ext _ ℓ
      (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp hAB)) fun i ↦ Fin.elim0 i)
  | m + 1, ⟨⟨⟨AD, hA⟩, hsub⟩, ℓ⟩ => by
    let B := minStripDiagram ((outlineToConfig N).symm x)
    have hB : IsStripDiagram (N + 1) B := isStripDiagram_minStripDiagram _
    have hpos : 0 < m + 1 := Nat.succ_pos m
    let cSub := ℓ.1 (Fin.last m)
    let c : ℤ × ℤ := cSub.1
    have hcAB : c ∈ AD \ B := cSub.2
    have hmax : IsMax cSub := by
      simpa [cSub, Fin.last] using isMax_apply_last_of_multisetTableau hpos ℓ
    have hcor : IsCorner (AD \ B) c := (isMax_iff_isCorner_of_skew hN hA hB hcAB).mpr hmax
    let k : Fin (N + 1) := cellGenLabel N c
    have hw0 : wordOfValidColumnState (N := N) (x := x) ⟨⟨⟨AD, hA⟩, hsub⟩, ℓ⟩ 0 = k := by
      simp [wordOfValidColumnState, wordOfMultisetTableau_apply, k, c, cSub]
    have hcor_eq : c = ((diagHeight (N + 1) AD k : ℤ) - 1,
        (diagHeight (N + 1) AD k : ℤ) - 1 + (k : ℤ)) :=
      corner_eq_cornerAt hN hA hB hcAB hcor
    by_cases hrep : ∃ i : Fin m, (ℓ.1 i.castSucc).1 = c
    · let ℓ' : MultisetTableau (AD \ B) m := ⟨fun i ↦ ℓ.1 i.castSucc,
        isOrderCompatibleLabeling_iff_not_gt.mpr ⟨fun d ↦ by
          obtain ⟨j, hj⟩ := ℓ.2.surjective d
          by_cases hjl : j = Fin.last m
          · subst hjl; obtain ⟨i, hi⟩ := hrep
            exact ⟨i, Subtype.ext (hi.trans (congrArg Subtype.val hj))⟩
          · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl; exact ⟨i, hj⟩,
          fun _ _ hij hlt ↦ ℓ.2.not_gt (Fin.castSucc_lt_castSucc_iff.mpr hij) hlt⟩⟩
      have htail : Fin.tail (wordOfValidColumnState (N := N) (x := x) ⟨⟨⟨AD, hA⟩, hsub⟩, ℓ⟩) =
          wordOfValidColumnState ⟨⟨⟨AD, hA⟩, hsub⟩, ℓ'⟩ := by
        ext j; simp only [wordOfValidColumnState, Fin.tail_def, wordOfMultisetTableau_apply]
        have hrev : (j.succ : Fin (m + 1)).rev = j.rev.castSucc := Fin.ext (by simp [Fin.rev])
        rw [hrev]
      have ih := decodeColumnWord_wordOfValid hN (x := x) ⟨⟨⟨AD, hA⟩, hsub⟩, ℓ'⟩
      rw [decodeColumnWord, htail, ih, Option.bind_some, hw0]
      dsimp only [stepColumnState]
      have hkC : k ∈ cornerGenLabels N (AD \ B) :=
        mem_cornerGenLabels.mpr ⟨c, hcAB, hcor, rfl⟩
      dsimp only [B] at hkC
      simp only [hkC, ↓reduceDIte]
      refine congrArg some (validColumnState_ext _ ℓ rfl fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [c, cSub] using hcor_eq.symm
      · simp [ℓ']
    · let A' : StripDiagram N := ⟨AD.erase c, isStripDiagram_erase_sdiff_corner hN hA hB hcAB hcor⟩
      have hsub' : B ⊆ A'.1 := fun b hb ↦
        mem_erase.mpr ⟨fun hbc ↦ (mem_sdiff.mp hcAB).2 (hbc ▸ hb), hsub hb⟩
      have hcnot (i : Fin m) : ℓ.1 i.castSucc ≠ cSub := fun h ↦
        hrep ⟨i, congrArg Subtype.val h⟩
      have hmem' (i : Fin m) : (ℓ.1 i.castSucc).1 ∈ A'.1 \ B :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun heq ↦ hcnot i (Subtype.ext heq),
          (mem_sdiff.mp (ℓ.1 i.castSucc).2).1⟩, (mem_sdiff.mp (ℓ.1 i.castSucc).2).2⟩
      let ℓ' : MultisetTableau (A'.1 \ B) m := ⟨fun i ↦ ⟨(ℓ.1 i.castSucc).1, hmem' i⟩,
        isOrderCompatibleLabeling_iff_not_gt.mpr ⟨fun d ↦ by
          have hd' : d.1 ∈ AD \ B :=
            mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp d.2).1, (mem_sdiff.mp d.2).2⟩
          obtain ⟨j, hj⟩ := ℓ.2.surjective ⟨d.1, hd'⟩
          by_cases hjl : j = Fin.last m
          · subst hjl
            exact absurd (congrArg Subtype.val hj).symm (mem_erase.mp (mem_sdiff.mp d.2).1).1
          · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
            exact ⟨i, Subtype.ext (show (ℓ.1 i.castSucc).1 = d.1 from congrArg Subtype.val hj)⟩,
          fun _ _ hij hlt ↦ ℓ.2.not_gt (Fin.castSucc_lt_castSucc_iff.mpr hij) hlt⟩⟩
      have htail : Fin.tail (wordOfValidColumnState (N := N) (x := x) ⟨⟨⟨AD, hA⟩, hsub⟩, ℓ⟩) =
          wordOfValidColumnState ⟨⟨A', hsub'⟩, ℓ'⟩ := by
        ext j; simp only [wordOfValidColumnState, Fin.tail_def, wordOfMultisetTableau_apply]
        have hrev : (j.succ : Fin (m + 1)).rev = j.rev.castSucc := Fin.ext (by simp [Fin.rev])
        rw [hrev]
      have ih := decodeColumnWord_wordOfValid hN (x := x) ⟨⟨A', hsub'⟩, ℓ'⟩
      rw [decodeColumnWord, htail, ih, Option.bind_some, hw0]
      obtain ⟨_, heq_A'⟩ := outline_erase_corner_step hN hA hB hcAB hcor
      have hkE : IsTASEPEnabled k (stripConfig A'.2) := by
        change IsTASEPEnabled k (outlineToConfig N (diagramOutline A'.2))
        rw [heq_A']
        exact isTASEPEnabled_applyReverseMoves_singleton hN k _
      have hk_not_C : k ∉ cornerGenLabels N (A'.1 \ B) := fun hkC ↦
        not_isRevMoveEnabled_of_isTASEPEnabled hkE
          (isRevMoveEnabled_of_mem_cornerGenLabels hN A'.2 hB hkC)
      dsimp only [B] at hk_not_C
      have hdiagA' : diagHeight (N + 1) A'.1 k = diagHeight (N + 1) AD k - 1 := by
        have hf : (A'.1).filter (fun p ↦ p.2 - p.1 = (k : ℤ)) =
            (AD.filter fun p ↦ p.2 - p.1 = (k : ℤ)).erase c := by
          ext p; simp [A', mem_erase, and_assoc]
        have hcS := cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1
          (mem_sdiff.mp hcAB).1)
        rw [diagHeight_def, diagHeight_def, hf, card_erase_of_mem (mem_filter.mpr
          ⟨(mem_sdiff.mp hcAB).1, hcS.symm⟩)]
      have h1_pos : 1 ≤ diagHeight (N + 1) AD k := (isValidHeightProfile_diagHeight hA).one_le k
      have hc_ins : ((diagHeight (N + 1) A'.1 k : ℤ),
          (diagHeight (N + 1) A'.1 k : ℤ) + (k : ℤ)) = c := by
        rw [hdiagA', hcor_eq]; ext <;> [omega; omega]
      have hA_ins : insert ((diagHeight (N + 1) A'.1 k : ℤ),
          (diagHeight (N + 1) A'.1 k : ℤ) + (k : ℤ)) A'.1 = AD := by
        rw [hc_ins, insert_erase (mem_sdiff.mp hcAB).1]
      dsimp only [stepColumnState]
      simp only [hk_not_C, hkE, ↓reduceDIte]
      refine congrArg some (validColumnState_ext _ ℓ hA_ins fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [c, cSub] using hc_ins
      · simp [ℓ']

/-- Left inverse: if `decodeColumnWord` succeeds with `s`, then `wordOfValidColumnState s = w`. -/
theorem wordOfValid_of_decodeColumnWord {N : ℕ} (hN : 1 ≤ N) {x : Config N} :
    ∀ {n : ℕ} {w : GenWord N n} {s : ValidColumnState N x n},
      decodeColumnWord hN x n w = some s → wordOfValidColumnState s = w
  | 0, w, _, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, w, s, hs => by
    dsimp only [decodeColumnWord] at hs
    cases htail : decodeColumnWord hN x m (Fin.tail w) with
    | none => rw [htail] at hs; simp at hs
    | some s' =>
      rw [htail, Option.bind_some] at hs
      rw [stepColumnState_word hN hs, wordOfValid_of_decodeColumnWord hN htail]
      exact Fin.cons_self_tail w

/-- Any generator word rejected by `decodeColumnWord hN x n` has zero column `idxEquiv N x`. -/
theorem evalGenWord_eq_zero_of_decodeColumnWord_none {N : ℕ} (hN : 1 ≤ N) {x : Config N} :
    ∀ {n : ℕ} (w : GenWord N n), decodeColumnWord hN x n w = none →
      ∀ y : Config N, evalGenWord w (idxEquiv N y) (idxEquiv N x) = 0
  | 0, w, hnone, _ => by simp [decodeColumnWord] at hnone
  | m + 1, w, hnone, y => by
    have hsplit : evalGenWord w = homSiteGen N (w 0) * evalGenWord (Fin.tail w) := by
      conv_lhs => rw [← Fin.cons_self_tail w]
      exact evalGenWord_cons (w 0) (Fin.tail w)
    rw [hsplit, Matrix.mul_apply, ← (idxEquiv N).sum_comp]
    dsimp only [decodeColumnWord] at hnone
    cases htail : decodeColumnWord hN x m (Fin.tail w) with
    | none =>
      refine sum_eq_zero fun z _ ↦ ?_
      rw [evalGenWord_eq_zero_of_decodeColumnWord_none hN (Fin.tail w) htail z, mul_zero]
    | some s' =>
      rw [htail, Option.bind_some] at hnone
      dsimp only [stepColumnState] at hnone
      split_ifs at hnone with hkC hkE
      clear hnone
      have hw_tail : Fin.tail w = wordOfMultisetTableau N s'.2 :=
        (wordOfValid_of_decodeColumnWord hN htail).symm
      let B := minStripDiagram ((outlineToConfig N).symm x)
      have hB := isStripDiagram_minStripDiagram ((outlineToConfig N).symm x)
      have hxB : outlineToConfig N (diagramOutline hB) = x := by
        change stripConfig hB = x; rw [stripConfig_eq_iff, diagramOutline_minStripDiagram]
      refine sum_eq_zero fun z _ ↦ ?_
      by_cases hhz : homSiteGen N (w 0) (idxEquiv N y) (idxEquiv N z) = 0
      · simp [hhz]
      have hEz : IsTASEPEnabled (w 0) z := by
        rw [homSiteGen_idxEquiv] at hhz
        split_ifs at hhz with h1 h2
        · exact (isTASEPEnabled_def _ _).mpr ⟨y, h1⟩
        · exact h2.2
        · exact absurd rfl hhz
      have hmz : evalGenWord (Fin.tail w) (idxEquiv N z) (idxEquiv N x) = 0 := by
        have hq : (fun i : Fin N ↦ if i ∈ activeSiteSet N (s'.1.1.1 \ B) then
            outlineToConfig N (diagramOutline s'.1.1.2) i else x i) =
            outlineToConfig N (diagramOutline s'.1.1.2) := by
          funext i; split_ifs with hi
          · rfl
          · rw [stripConfig_eq_outside_activeSiteSet s'.1.1.2 hB s'.1.2 hi, hxB]
        rw [hw_tail, evalGenWord_multisetTableau_idxEquiv hN s'.1.1.2 hB s'.1.2 s'.2 z x]
        rw [hq]
        have hnz : ¬ ∃ S ⊆ cornerGenLabels N (s'.1.1.1 \ B),
            (∀ k ∈ S, IsRevMoveEnabled k (outlineToConfig N (diagramOutline s'.1.1.2))) ∧
              z = applyReverseMoves N S (outlineToConfig N (diagramOutline s'.1.1.2)) := by
          rintro ⟨S, hSC, _, rfl⟩
          exact hkE (isTASEPEnabled_of_applyReverseMoves hN (fun hmem ↦ hkC (hSC hmem)) hEz)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnz), ite_self]
      simp [hmz]

/-- Every generator word whose matrix evaluation is nonzero in column `idxEquiv N x` is realized
by a canonical skew strip diagram `D ∈ skewDiagrams N (g⁻¹ x) (g⁻¹ (stripConfig hA))` and a
multiset Young tableau `ℓ : MultisetTableau D n`. -/
theorem exists_skewDiagram_multisetTableau_of_evalGenWord_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {x y : Config N} {n : ℕ} {w : GenWord N n}
    (hne : evalGenWord w (idxEquiv N y) (idxEquiv N x) ≠ 0) :
    ∃ (A : Diagram) (hA : IsStripDiagram (N + 1) A)
      (_ : minStripDiagram ((outlineToConfig N).symm x) ⊆ A)
      (ℓ : MultisetTableau (A \ minStripDiagram ((outlineToConfig N).symm x)) n),
      w = wordOfMultisetTableau N ℓ ∧
      (A \ minStripDiagram ((outlineToConfig N).symm x)) ∈
        skewDiagrams N ((outlineToConfig N).symm x)
          ((outlineToConfig N).symm (stripConfig hA)) := by
  cases hdec : decodeColumnWord hN x n w with
  | none => exact absurd (evalGenWord_eq_zero_of_decodeColumnWord_none hN w hdec y) hne
  | some s =>
    refine ⟨s.1.1.1, s.1.1.2, s.1.2, s.2, (wordOfValid_of_decodeColumnWord hN hdec).symm,
      mem_skewDiagrams.mpr ⟨s.1.1.1, s.1.1.2, s.1.2,
        (stripConfig_eq_iff s.1.1.2 _).mp rfl, rfl⟩⟩

/-! ### 3. Finite column sum, absolute summability bound, and transition-matrix series -/

/-- Finite set of all strip diagrams `A` containing `B = minStripDiagram (g⁻¹ x)` with
`(A \ B).card ≤ n`. -/
noncomputable def boxDiagrams (N : ℕ) (x : Config N) (n : ℕ) : Finset Diagram := by
  classical
  let B := minStripDiagram ((outlineToConfig N).symm x)
  exact (shiftedStrip (N + 1) (B.card + n)).powerset.filter fun A ↦
    IsStripDiagram (N + 1) A ∧ B ⊆ A ∧ (A \ B).card ≤ n

@[simp] theorem mem_boxDiagrams {N : ℕ} {x : Config N} {n : ℕ} {A : Diagram} :
    A ∈ boxDiagrams N x n ↔ IsStripDiagram (N + 1) A ∧
      minStripDiagram ((outlineToConfig N).symm x) ⊆ A ∧
      (A \ minStripDiagram ((outlineToConfig N).symm x)).card ≤ n := by
  classical
  dsimp only [boxDiagrams]; rw [mem_filter, mem_powerset]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hA, hsub, hle⟩ ↦ ⟨fun p hp ↦ ?_, hA, hsub, hle⟩⟩
  have hpS := mem_infiniteStrip.mp ((isStripDiagram_iff.mp hA).1 hp)
  let k := cellGenLabel N p
  have hks := cellGenLabel_val_of_mem_infiniteStrip ((isStripDiagram_iff.mp hA).1 hp)
  have hpk := (mem_diagramOfHeights.mp (eq_diagramOfHeights_diagHeight hA ▸ hp))
  obtain ⟨k', hk'd, _, hk'lt⟩ := hpk
  obtain rfl : k' = k := Fin.ext (by omega)
  have hle_sum : diagHeight (N + 1) A k ≤ ∑ j : Fin (N + 1), diagHeight (N + 1) A j :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
  rw [← card_eq_sum_diagHeight hA] at hle_sum
  have hcard := card_sdiff_add_card_eq_card hsub
  exact mem_shiftedStrip.mpr ⟨hpS.1, by omega, hpS.2.1, hpS.2.2⟩

private noncomputable def validWordFinset {N : ℕ} (hN : 1 ≤ N) (x : Config N) (n : ℕ) :
    Finset (GenWord N n) := by
  classical
  exact univ.filter fun w ↦ (decodeColumnWord hN x n w).isSome

private lemma mem_boxDiagrams_of_validColumnState {N : ℕ} {x : Config N} {n : ℕ}
    (s : ValidColumnState N x n) : s.1.1.1 ∈ boxDiagrams N x n :=
  mem_boxDiagrams.mpr ⟨s.1.1.2, s.1.2, by
    simpa [Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_surjective s.2.1 s.2.2.surjective⟩

private noncomputable def validWordEquivBoxState {N : ℕ} (hN : 1 ≤ N) (x : Config N) (n : ℕ) :
    ↥(validWordFinset hN x n) ≃
      Σ A : ↥(boxDiagrams N x n),
        MultisetTableau (A.1 \ minStripDiagram ((outlineToConfig N).symm x)) n where
  toFun w :=
    have hsome : (decodeColumnWord hN x n w.1).isSome := by
      classical
      exact (mem_filter.mp w.2).2
    let s := Option.get _ hsome
    ⟨⟨s.1.1.1, mem_boxDiagrams_of_validColumnState s⟩, s.2⟩
  invFun s :=
    let A : StripDiagram N := ⟨s.1.1, (mem_boxDiagrams.mp s.1.2).1⟩
    let hsub : minStripDiagram ((outlineToConfig N).symm x) ⊆ A.1 := (mem_boxDiagrams.mp s.1.2).2.1
    ⟨wordOfValidColumnState ⟨⟨A, hsub⟩, s.2⟩, by
      classical
      exact mem_filter.mpr ⟨mem_univ _, by
        rw [decodeColumnWord_wordOfValid hN (⟨⟨A, hsub⟩, s.2⟩ : ValidColumnState N x n)]
        rfl⟩⟩
  left_inv w := by
    apply Subtype.ext
    have hsome : (decodeColumnWord hN x n w.1).isSome := by
      classical
      exact (mem_filter.mp w.2).2
    exact wordOfValid_of_decodeColumnWord hN (Option.some_get hsome).symm
  right_inv s := by
    let A : StripDiagram N := ⟨s.1.1, (mem_boxDiagrams.mp s.1.2).1⟩
    let hsub : minStripDiagram ((outlineToConfig N).symm x) ⊆ A.1 := (mem_boxDiagrams.mp s.1.2).2.1
    have hdec := decodeColumnWord_wordOfValid hN (⟨⟨A, hsub⟩, s.2⟩ : ValidColumnState N x n)
    have hget : ∀ (o : Option (ValidColumnState N x n)) (ho : o.isSome)
        (v : ValidColumnState N x n), o = some v → Option.get o ho = v := by
      rintro _ _ v rfl; rfl
    dsimp only
    rw [hget _ _ _ hdec]

/-- Exact column-`x` multiset-tableau word count inequality:
`\sum_{A \in boxDiagrams N x n} f^{A \ B}(n) \le (N + 1)^n`. -/
theorem sum_boxDiagrams_multisetTableauCount_le_pow {N : ℕ} (hN : 1 ≤ N) (x : Config N) (n : ℕ) :
    ∑ A ∈ boxDiagrams N x n,
      multisetTableauCount (A \ minStripDiagram ((outlineToConfig N).symm x)) n ≤ (N + 1) ^ n := by
  have hcard : ∑ A ∈ boxDiagrams N x n,
      multisetTableauCount (A \ minStripDiagram ((outlineToConfig N).symm x)) n =
      (validWordFinset hN x n).card := by
    rw [← sum_attach (boxDiagrams N x n) fun A ↦
      multisetTableauCount (A \ minStripDiagram ((outlineToConfig N).symm x)) n]
    rw [← Finset.univ_eq_attach]
    simp_rw [multisetTableauCount_def, ← Fintype.card_sigma]
    rw [← Fintype.card_coe (validWordFinset hN x n)]
    exact (Fintype.card_congr (validWordEquivBoxState hN x n)).symm
  rw [hcard]
  calc
    (validWordFinset hN x n).card ≤ (univ : Finset (GenWord N n)).card :=
      card_le_univ _
    _ = (N + 1) ^ n := by simp

private lemma neg_one_pow_sdiff_add {a b k : ℕ} (hab : a ≤ b) :
    (-1 : ℝ) ^ (b - a + k) = (-1 : ℝ) ^ (a + k) * (-1 : ℝ) ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  have ha2 : ((-1 : ℝ) ^ a) * ((-1 : ℝ) ^ a) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (-1 : ℝ) ^ (d + k) = 1 * (-1 : ℝ) ^ d * (-1 : ℝ) ^ k := by rw [pow_add, one_mul]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ d * (-1 : ℝ) ^ k := by rw [ha2]
    _ = (-1 : ℝ) ^ (a + k) * (-1 : ℝ) ^ (a + d) := by rw [pow_add, pow_add]; ring

/-- Column-`x` matrix entry of `(homTasepGen N ^ n)` summed over `boxDiagrams N x n`. -/
theorem homTasepGen_pow_idxEquiv_eq_sum_boxDiagrams {N : ℕ} (hN : 1 ≤ N) (y x : Config N)
    (n : ℕ) :
    let B := minStripDiagram ((outlineToConfig N).symm x)
    (homTasepGen N ^ n) (idxEquiv N y) (idxEquiv N x) =
      ∑ A ∈ (boxDiagrams N x n).attach,
        let hA : IsStripDiagram (N + 1) A.1 := (mem_boxDiagrams.mp A.2).1
        let z := stripConfig hA
        let _ : Decidable (z ∈ forwardNeighborhoodOn y (activeSiteSet N (A.1 \ B))) :=
          Classical.propDecidable _
        if z ∈ forwardNeighborhoodOn y (activeSiteSet N (A.1 \ B)) then
          (-1 : ℝ) ^ ((A.1 \ B).card + revMoveCount y z) *
            ((multisetTableauCount (A.1 \ B) n : ℝ) * (-1 : ℝ) ^ n)
        else 0 := by
  classical
  have hpow := congrArg (fun M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ ↦
    M (idxEquiv N y) (idxEquiv N x)) (sum_evalGenWord_eq_pow N n).symm
  rw [hpow, Matrix.sum_apply, ← sum_filter_add_sum_filter_not univ
    (fun w : GenWord N n ↦ (decodeColumnWord hN x n w).isSome)]
  have hzero : ∑ w ∈ univ.filter (fun w ↦ ¬ (decodeColumnWord hN x n w).isSome),
      evalGenWord w (idxEquiv N y) (idxEquiv N x) = 0 :=
    sum_eq_zero fun w hw ↦ evalGenWord_eq_zero_of_decodeColumnWord_none hN w
      (Option.not_isSome_iff_eq_none.mp (mem_filter.mp hw).2) y
  rw [hzero, add_zero]
  change ∑ w ∈ validWordFinset hN x n, evalGenWord w (idxEquiv N y) (idxEquiv N x) = _
  rw [← sum_attach (validWordFinset hN x n) fun w ↦ evalGenWord w (idxEquiv N y) (idxEquiv N x)]
  rw [← Finset.univ_eq_attach]
  rw [Fintype.sum_equiv (validWordEquivBoxState hN x n) _ fun b ↦
    evalGenWord (wordOfMultisetTableau N b.2) (idxEquiv N y) (idxEquiv N x)]
  · rw [Fintype.sum_sigma]
    have huniv : (univ : Finset ↥(boxDiagrams N x n)) = (boxDiagrams N x n).attach := rfl
    rw [huniv]; refine sum_congr rfl fun A _ ↦ ?_
    have hA : IsStripDiagram (N + 1) A.1 := (mem_boxDiagrams.mp A.2).1
    have hsub : minStripDiagram ((outlineToConfig N).symm x) ⊆ A.1 := (mem_boxDiagrams.mp A.2).2.1
    have hle : (A.1 \ minStripDiagram ((outlineToConfig N).symm x)).card ≤ n :=
      (mem_boxDiagrams.mp A.2).2.2
    have hB := isStripDiagram_minStripDiagram ((outlineToConfig N).symm x)
    have hxB : outlineToConfig N (diagramOutline hB) = x := by
      change stripConfig hB = x; rw [stripConfig_eq_iff, diagramOutline_minStripDiagram]
    have hcon : ∀ ℓ : MultisetTableau (A.1 \ minStripDiagram ((outlineToConfig N).symm x)) n,
        evalGenWord (wordOfMultisetTableau N ℓ) (idxEquiv N y) (idxEquiv N x) =
          if stripConfig hA ∈ forwardNeighborhoodOn y
              (activeSiteSet N (A.1 \ minStripDiagram ((outlineToConfig N).symm x))) then
            (-1 : ℝ) ^ ((A.1 \ minStripDiagram ((outlineToConfig N).symm x)).card +
              revMoveCount y (stripConfig hA)) * (-1 : ℝ) ^ n
          else 0 := fun ℓ ↦ by
      have hev := evalGenWord_multisetTableau_col_idxEquiv hN hA hB hsub ℓ y
      dsimp only at hev
      rw [hxB] at hev
      rw [hev]
      by_cases hmem : stripConfig hA ∈ forwardNeighborhoodOn y
          (activeSiteSet N (A.1 \ minStripDiagram ((outlineToConfig N).symm x)))
      · have hmem' : outlineToConfig N (diagramOutline hA) ∈ forwardNeighborhoodOn y
            (activeSiteSet N (A.1 \ minStripDiagram ((outlineToConfig N).symm x))) := hmem
        simp only [hmem, hmem', ↓reduceIte]
        rw [neg_one_pow_sdiff_add hle]; rfl
      · have hmem' : outlineToConfig N (diagramOutline hA) ∉ forwardNeighborhoodOn y
            (activeSiteSet N (A.1 \ minStripDiagram ((outlineToConfig N).symm x))) := hmem
        simp only [hmem, hmem', ↓reduceIte]
    simp_rw [hcon, sum_const, card_univ, nsmul_eq_mul, ← multisetTableauCount_def]
    split_ifs <;> ring
  · intro ⟨w, hw⟩
    rw [show wordOfMultisetTableau N ((validWordEquivBoxState hN x n) ⟨w, hw⟩).2 = w from
      wordOfValid_of_decodeColumnWord hN (Option.some_get _).symm]

/-- Index type `(z, D)` for the canonical skew-diagram expansion of column `x`:
`z : Config N` and `D ∈ skewDiagrams N (g⁻¹ x) (g⁻¹ z)`. -/
abbrev ProbMatrixTermIndex (N : ℕ) (x : Config N) : Type :=
  Σ z : Config N,
    ↥(skewDiagrams N ((outlineToConfig N).symm x) ((outlineToConfig N).symm z))

/-- Individual `(n, z, D)` series term in the expansion of
`transitionProbMatrix N t (idxEquiv N y) (idxEquiv N x)`. -/
noncomputable def probMatrixTerm {N : ℕ} (x y : Config N) (t : ℝ) (n : ℕ)
    (p : ProbMatrixTermIndex N x) : ℝ :=
  let _ : Decidable (p.1 ∈ forwardNeighborhoodOn y (activeSiteSet N p.2.1)) :=
    Classical.propDecidable _
  if p.1 ∈ forwardNeighborhoodOn y (activeSiteSet N p.2.1) then
    (-1 : ℝ) ^ (p.2.1.card + revMoveCount y p.1) *
      ((multisetTableauCount p.2.1 n : ℝ) * (-t) ^ n / (n.factorial : ℝ))
  else 0

/-- Vanishing of `probMatrixTerm` whenever `n < p.2.1.card`. -/
theorem probMatrixTerm_eq_zero_of_lt {N : ℕ} {x y : Config N} {t : ℝ} {n : ℕ}
    {p : ProbMatrixTermIndex N x} (hlt : n < p.2.1.card) :
    probMatrixTerm x y t n p = 0 := by
  dsimp only [probMatrixTerm]
  rw [multisetTableauCount_eq_zero_of_lt hlt]; simp

private noncomputable def boxToProbIndex {N : ℕ} {x : Config N} {n : ℕ}
    (A : ↥(boxDiagrams N x n)) : {p : ProbMatrixTermIndex N x // p.2.1.card ≤ n} :=
  let B := minStripDiagram ((outlineToConfig N).symm x)
  let hA : IsStripDiagram (N + 1) A.1 := (mem_boxDiagrams.mp A.2).1
  let hsub : B ⊆ A.1 := (mem_boxDiagrams.mp A.2).2.1
  let hle : (A.1 \ B).card ≤ n := (mem_boxDiagrams.mp A.2).2.2
  ⟨⟨stripConfig hA, ⟨A.1 \ B, mem_skewDiagrams.mpr
    ⟨A.1, hA, hsub, (stripConfig_eq_iff hA _).mp rfl, rfl⟩⟩⟩, hle⟩

private lemma boxToProbIndex_bijective {N : ℕ} (x : Config N) (n : ℕ) :
    Function.Bijective (boxToProbIndex (N := N) (x := x) (n := n)) := by
  let B := minStripDiagram ((outlineToConfig N).symm x)
  constructor
  · intro A₁ A₂ heq
    have hD : A₁.1 \ B = A₂.1 \ B := congrArg (fun q ↦ q.1.2.1) heq
    have hs₁ : B ⊆ A₁.1 := (mem_boxDiagrams.mp A₁.2).2.1
    have hs₂ : B ⊆ A₂.1 := (mem_boxDiagrams.mp A₂.2).2.1
    exact Subtype.ext (by rw [← sdiff_union_of_subset hs₁, ← sdiff_union_of_subset hs₂, hD])
  · rintro ⟨⟨z, ⟨D, hD⟩⟩, hle⟩
    obtain ⟨A, hA, hsub, hout, rfl⟩ := mem_skewDiagrams.mp hD
    have hmem : A ∈ boxDiagrams N x n := mem_boxDiagrams.mpr ⟨hA, hsub, hle⟩
    refine ⟨⟨A, hmem⟩, ?_⟩
    have hzeq : z = stripConfig hA := ((stripConfig_eq_iff hA z).mpr hout).symm
    subst hzeq; rfl

private noncomputable def boxToProbEmb {N : ℕ} (x : Config N) (n : ℕ) :
    ↥(boxDiagrams N x n) ↪ ProbMatrixTermIndex N x :=
  ⟨fun A ↦ (boxToProbIndex A).1,
    fun _ _ heq ↦ (boxToProbIndex_bijective x n).1 (Subtype.ext heq)⟩

private lemma probMatrixTerm_boxToProbEmb {N : ℕ} {x y : Config N} {t : ℝ} {n : ℕ}
    (A : ↥(boxDiagrams N x n)) :
    probMatrixTerm x y t n (boxToProbEmb x n A) =
      let hA := (mem_boxDiagrams.mp A.2).1
      let B := minStripDiagram ((outlineToConfig N).symm x)
      let _ : Decidable (stripConfig hA ∈ forwardNeighborhoodOn y (activeSiteSet N (A.1 \ B))) :=
        Classical.propDecidable _
      if stripConfig hA ∈ forwardNeighborhoodOn y (activeSiteSet N (A.1 \ B)) then
        (-1 : ℝ) ^ ((A.1 \ B).card + revMoveCount y (stripConfig hA)) *
          ((multisetTableauCount (A.1 \ B) n : ℝ) * (-t) ^ n / (n.factorial : ℝ))
      else 0 := rfl

private noncomputable def boxFinsetInIndex {N : ℕ} (x : Config N) (n : ℕ) :
    Finset (ProbMatrixTermIndex N x) :=
  (boxDiagrams N x n).attach.map (boxToProbEmb x n)

private lemma probMatrixTerm_eq_zero_of_notMem {N : ℕ} {x y : Config N} {t : ℝ} {n : ℕ}
    {p : ProbMatrixTermIndex N x} (hp : p ∉ boxFinsetInIndex x n) :
    probMatrixTerm x y t n p = 0 := by
  by_contra hne
  have hle : p.2.1.card ≤ n := by
    by_contra! hlt
    exact hne (probMatrixTerm_eq_zero_of_lt hlt)
  obtain ⟨A, hA⟩ := (boxToProbIndex_bijective x n).2 ⟨p, hle⟩
  exact hp (mem_map.mpr ⟨A, mem_attach _ _, congrArg Subtype.val hA⟩)

private lemma summable_probMatrixTerm_at {N : ℕ} (x y : Config N) (t : ℝ) (n : ℕ) :
    Summable (fun p : ProbMatrixTermIndex N x ↦ ‖probMatrixTerm x y t n p‖) :=
  summable_of_ne_finset_zero (s := boxFinsetInIndex x n) fun _ hp ↦ by
    rw [probMatrixTerm_eq_zero_of_notMem hp, norm_zero]

private lemma tsum_probMatrixTerm_eq {N : ℕ} (hN : 1 ≤ N) (x y : Config N) (t : ℝ) (n : ℕ) :
    ∑' p : ProbMatrixTermIndex N x, probMatrixTerm x y t n p =
      (t ^ n / (n.factorial : ℝ)) * (homTasepGen N ^ n) (idxEquiv N y) (idxEquiv N x) := by
  classical
  rw [tsum_eq_sum (s := boxFinsetInIndex x n) fun _ hp ↦ probMatrixTerm_eq_zero_of_notMem hp]
  rw [boxFinsetInIndex, sum_map]
  rw [homTasepGen_pow_idxEquiv_eq_sum_boxDiagrams hN y x n, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [probMatrixTerm_boxToProbEmb]
  dsimp only
  by_cases hmem : stripConfig (mem_boxDiagrams.mp A.2).1 ∈
      forwardNeighborhoodOn y (activeSiteSet N (A.1 \ minStripDiagram ((outlineToConfig N).symm x)))
  · simp only [hmem, ↓reduceIte]
    rw [show (-t) ^ n = (-1 : ℝ) ^ n * t ^ n by rw [neg_eq_neg_one_mul, mul_pow]]
    ring
  · simp only [hmem, ↓reduceIte, mul_zero]

/-- Levelwise absolute sum bound `∑' p, ‖probMatrixTerm x y t n p‖ ≤ ((N + 1) * |t|)^n / n!`. -/
theorem tsum_norm_probMatrixTerm_le {N : ℕ} (hN : 1 ≤ N) (x y : Config N) (t : ℝ) (n : ℕ) :
    ∑' p : ProbMatrixTermIndex N x, ‖probMatrixTerm x y t n p‖ ≤
      ((N + 1 : ℝ) * |t|) ^ n / (n.factorial : ℝ) := by
  rw [tsum_eq_sum (s := boxFinsetInIndex x n) fun _ hp ↦ by
    rw [probMatrixTerm_eq_zero_of_notMem hp, norm_zero]]
  rw [boxFinsetInIndex, sum_map]
  calc
    ∑ A ∈ (boxDiagrams N x n).attach, ‖probMatrixTerm x y t n (boxToProbEmb x n A)‖
      ≤ ∑ A ∈ (boxDiagrams N x n).attach,
          (multisetTableauCount (A.1 \ minStripDiagram ((outlineToConfig N).symm x)) n : ℝ) *
            |t| ^ n / (n.factorial : ℝ) := by
        refine sum_le_sum fun A _ ↦ ?_
        rw [probMatrixTerm_boxToProbEmb]
        dsimp only
        split_ifs
        · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, norm_mul,
            Real.norm_natCast, Real.norm_natCast, norm_pow, norm_neg, Real.norm_eq_abs]
        · rw [norm_zero]; positivity
    _ = (∑ A ∈ boxDiagrams N x n,
          (multisetTableauCount (A \ minStripDiagram ((outlineToConfig N).symm x)) n : ℝ)) *
          |t| ^ n / (n.factorial : ℝ) := by
        rw [sum_attach (boxDiagrams N x n) fun A ↦
          (multisetTableauCount (A \ minStripDiagram ((outlineToConfig N).symm x)) n : ℝ) *
            |t| ^ n / (n.factorial : ℝ)]
        simp_rw [mul_div_assoc, ← sum_mul]
    _ ≤ ((N + 1 : ℝ) ^ n) * |t| ^ n / (n.factorial : ℝ) := by
        gcongr; exact_mod_cast sum_boxDiagrams_multisetTableauCount_le_pow hN x n
    _ = ((N + 1 : ℝ) * |t|) ^ n / (n.factorial : ℝ) := by rw [mul_pow]

/-- Joint absolute summability of the double series expanding
`transitionProbMatrix N t (idxEquiv N y) (idxEquiv N x)`. -/
theorem summable_norm_probMatrixTerm {N : ℕ} (hN : 1 ≤ N) (x y : Config N) (t : ℝ) :
    Summable fun q : ℕ × ProbMatrixTermIndex N x ↦ ‖probMatrixTerm x y t q.1 q.2‖ := by
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun n ↦ summable_probMatrixTerm_at x y t n, ?_⟩
  exact Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (tsum_norm_probMatrixTerm_le hN x y t)
    (Real.summable_pow_div_factorial ((N + 1 : ℝ) * |t|))

/-- Exponential absolute upper bound `≤ exp ((N + 1) * |t|)` on the double series. -/
theorem tsum_norm_probMatrixTerm_le_exp {N : ℕ} (hN : 1 ≤ N) (x y : Config N) (t : ℝ) :
    ∑' q : ℕ × ProbMatrixTermIndex N x, ‖probMatrixTerm x y t q.1 q.2‖ ≤
      Real.exp ((N + 1 : ℝ) * |t|) := by
  have hs := summable_norm_probMatrixTerm hN x y t
  rw [hs.tsum_prod' (fun n ↦ summable_probMatrixTerm_at x y t n), Real.exp_eq_exp_ℝ,
    NormedSpace.exp_eq_tsum_div]
  exact (Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (tsum_norm_probMatrixTerm_le hN x y t)
    (Real.summable_pow_div_factorial ((N + 1 : ℝ) * |t|))).tsum_le_tsum
    (tsum_norm_probMatrixTerm_le hN x y t) (Real.summable_pow_div_factorial ((N + 1 : ℝ) * |t|))

/-- Inner `tsum` over `skewDiagrams` is summable for every configuration `z`. -/
theorem summable_skewDiagrams_egf {N : ℕ} (hN : 1 ≤ N) (x y z : Config N) (t : ℝ) :
    Summable fun D : ↥(skewDiagrams N ((outlineToConfig N).symm x)
        ((outlineToConfig N).symm z)) ↦
      let _ : Decidable (z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1)) :=
        Classical.propDecidable _
      if z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1) then
        (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)
      else 0 := by
  have hs := (summable_norm_probMatrixTerm hN x y t).of_norm
  have hs_sigma : Summable fun p : ProbMatrixTermIndex N x ↦ ∑' n : ℕ, probMatrixTerm x y t n p :=
    (hs.prod_symm).prod
  have hz_factor := hs_sigma.sigma_factor z
  refine hz_factor.congr fun D ↦ ?_
  dsimp only [probMatrixTerm]
  split_ifs with hmem
  · rw [tsum_mul_left, diagramEGF_eq_tsum]
  · simp

/-- Combinatorial expansion of the transition probability matrix entry `(P(t))_{idx(y), idx(x)}`
for `1 ≤ N` as a finite sum over `z ∈ N^+(y)` of the series over canonical skew diagrams
`D ∈ skewDiagrams N (g⁻¹ x) (g⁻¹ z)` satisfying the active-site condition `z ∈ N^+(y, I_D)` of
`(-1)^{|D| + revMoveCount y z} F^D(-t)`. -/
theorem transitionProbMatrix_eq_tsum_skewDiagrams {N : ℕ} (hN : 1 ≤ N) (x y : Config N) (t : ℝ) :
    transitionProbMatrix N t (idxEquiv N y) (idxEquiv N x) =
      let _ : DecidablePred (· ∈ forwardNeighborhood y) := fun _ ↦ Classical.propDecidable _
      ∑ z ∈ univ.filter (· ∈ forwardNeighborhood y),
        ∑' D : ↥(skewDiagrams N ((outlineToConfig N).symm x) ((outlineToConfig N).symm z)),
          let _ : Decidable (z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1)) :=
            Classical.propDecidable _
          if z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1) then
            (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)
          else 0 := by
  classical
  have hs_norm := summable_norm_probMatrixTerm hN x y t
  have hs := hs_norm.of_norm
  have h1 : ∀ n : ℕ, Summable (probMatrixTerm x y t n) := fun n ↦
    (summable_probMatrixTerm_at x y t n).of_norm
  have h2 : ∀ p : ProbMatrixTermIndex N x, Summable (fun n ↦ probMatrixTerm x y t n p) := fun p ↦
    (hs.prod_symm).prod_factor p
  have hcomm := hs.tsum_comm' h1 h2
  have hlhs : ∑' n : ℕ, ∑' p : ProbMatrixTermIndex N x, probMatrixTerm x y t n p =
      transitionProbMatrix N t (idxEquiv N y) (idxEquiv N x) := by
    rw [transitionProbMatrix_apply_eq_tsum]
    exact tsum_congr fun n ↦ tsum_probMatrixTerm_eq hN x y t n
  rw [hlhs] at hcomm
  dsimp only
  rw [← hcomm]
  have hs_sigma : Summable fun p : ProbMatrixTermIndex N x ↦ ∑' n : ℕ, probMatrixTerm x y t n p :=
    (hs.prod_symm).prod
  rw [hs_sigma.tsum_sigma' fun z ↦ hs_sigma.sigma_factor z, tsum_fintype]
  have heval (z : Config N) (D : ↥(skewDiagrams N ((outlineToConfig N).symm x)
      ((outlineToConfig N).symm z))) :
      (∑' n : ℕ, probMatrixTerm x y t n ⟨z, D⟩) =
        if z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1) then
          (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t)
        else 0 := by
    dsimp only [probMatrixTerm]
    split_ifs
    · rw [tsum_mul_left, diagramEGF_eq_tsum]
    · simp
  simp_rw [heval]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ forwardNeighborhood y)]
  have hzero : ∑ z ∈ univ.filter (fun z ↦ z ∉ forwardNeighborhood y),
      ∑' D : ↥(skewDiagrams N ((outlineToConfig N).symm x) ((outlineToConfig N).symm z)),
        (if z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1) then
          (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t) else 0) = 0 := by
    refine sum_eq_zero fun z hz ↦ ?_
    have hnf := (mem_filter.mp hz).2
    rw [show (∑' D : ↥(skewDiagrams N ((outlineToConfig N).symm x) ((outlineToConfig N).symm z)),
        if z ∈ forwardNeighborhoodOn y (activeSiteSet N D.1) then
          (-1 : ℝ) ^ (D.1.card + revMoveCount y z) * diagramEGF D.1 (-t) else 0) =
        ∑' _ : ↥(skewDiagrams N ((outlineToConfig N).symm x) ((outlineToConfig N).symm z)), 0 from
      tsum_congr fun D ↦ ite_eq_right_iff.mpr fun hm ↦ absurd
        (forwardNeighborhoodOn_subset_forwardNeighborhood y _ hm) hnf, tsum_zero]
  rw [hzero, add_zero]

end Papers.arxiv_2605_29520
