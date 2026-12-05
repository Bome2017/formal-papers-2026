module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2609_40291.MuruaChainAndStarBase
public import Papers.arxiv_2609_40291.MuruaTreeCoefficients
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.MuruaTreeCoefficientsBase
import Papers.arxiv_2609_40291.TreeContraction
import Papers.arxiv_2609_40291.TreeMuruaContractionBridge

/-!
# Closed-Form Chain Murua Coefficient Bridge

This module closes the bridge between `treeMurua` and the closed-form binomial chain Murua
formula `chainMuruaClosed` from Appendix `app:Murua-chain` (`eq:muruaclosed-bis`) of
`arXiv:2609.40291v1`, proved under standard Lean axioms:

- **Closed chain Murua formula (`eq:muruaclosed-bis`)**:
  `treeMurua_chain_eq_chainMuruaClosed`, showing `treeMurua g = 1 / ((m + 1) * choose m k)` for
  every orientation `g` of the `(m + 1)`-vertex chain with `k = flipCount (directedChain m) g`.
- **Orientation sum rule**: `sum_orientationsOf_treeMurua_directedChain`.

## Main declarations

- `Papers.«arxiv-2609.40291».treeMurua_chain_eq_chainMuruaClosed`,
  `Papers.«arxiv-2609.40291».sum_orientationsOf_treeMurua_directedChain`.

## Source correspondence

- `arXiv:2609.40291v1`, Appendix `app:Murua-chain` (`eq:muruaclosed-bis`, line 4008).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

private lemma contractVertexMap_u_chain {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv u = contractMergedVertex u v huv := by
  have hval : (contractVertexMap u v huv u : ℕ) = (contractMergedVertex u v huv : ℕ) := by
    rw [contractVertexMap_def, contractMergedVertex_def,
      dite_eq_right huv.ne, dite_eq_left huv]
  exact Fin.ext hval

private lemma contractVertexMap_v_chain {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv v = contractMergedVertex u v huv := by
  rw [contractVertexMap_def, dite_eq_left rfl]

private lemma simple_directedChain' (m : ℕ) (i j : Fin (m + 1)) :
    (directedChain m).underlying.mult i j ≤ 1 := by
  simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult]
  split_ifs with h1 h2 <;> omega

private lemma contractVertexMap_chain_castSucc_succ {m : ℕ} (r : Fin (m + 1)) (t : Fin m) :
    contractVertexMap r.castSucc r.succ Fin.castSucc_lt_succ (r.succAbove t).castSucc =
        t.castSucc ∧
      contractVertexMap r.castSucc r.succ Fin.castSucc_lt_succ (r.succAbove t).succ =
        t.succ := by
  by_cases htr : t.castSucc < r
  · have hsa : r.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt r t htr
    rw [hsa]
    have htr' : t.1 < r.1 := htr
    have hne1 : t.castSucc.castSucc ≠ r.succ := by
      intro h; have hv := congr_arg Fin.val h; simp at hv; omega
    have hlt1 : t.castSucc.castSucc < r.succ := by
      rw [Fin.lt_def]; simp; omega
    have hne2 : t.castSucc.succ ≠ r.succ := by
      intro h; have hv := congr_arg Fin.val h; simp at hv; omega
    have hlt2 : t.castSucc.succ < r.succ := by
      rw [Fin.lt_def]; simp; omega
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [contractVertexMap_def, dite_eq_right hne1, dite_eq_left hlt1]
      simp
    · rw [contractVertexMap_def, dite_eq_right hne2, dite_eq_left hlt2]
      simp
  · have hsa : r.succAbove t = t.succ := Fin.succAbove_of_le_castSucc r t (not_lt.mp htr)
    rw [hsa]
    have hle : r.1 ≤ t.1 := by have := not_lt.mp htr; rw [Fin.le_def] at this; simpa using this
    have hne2 : t.succ.succ ≠ r.succ := by
      intro h; have hv := congr_arg Fin.val h; simp at hv; omega
    have hnot2 : ¬ t.succ.succ < r.succ := by rw [Fin.lt_def]; simp; omega
    refine ⟨?_, Fin.ext ?_⟩
    · by_cases hrt : r.1 = t.1
      · have heq : t.succ.castSucc = r.succ := Fin.ext (by simp [hrt])
        rw [heq, contractVertexMap_v_chain]
        exact Fin.ext (by simp [contractMergedVertex_def, hrt])
      · have hne1 : t.succ.castSucc ≠ r.succ := by
          intro h; have hv := congr_arg Fin.val h; simp at hv; omega
        have hnot1 : ¬ t.succ.castSucc < r.succ := by rw [Fin.lt_def]; simp; omega
        refine Fin.ext ?_
        rw [contractVertexMap_def, dite_eq_right hne1, dite_eq_right hnot1]
        simp
    · rw [contractVertexMap_def, dite_eq_right hne2, dite_eq_right hnot2]
      simp

private lemma chain_orientations_dirMult_zero {m : ℕ}
    {g : OrientedMultigraph (m + 1)} (hg : g ∈ orientationsOf (directedChain m).underlying)
    {x y : Fin (m + 1)} (hnot : ¬ ((x : ℕ) + 1 = (y : ℕ) ∨ (y : ℕ) + 1 = (x : ℕ))) :
    g.dirMult x y = 0 := by
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) x y
  simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult] at hu
  simp only [not_or] at hnot
  simp [hnot.1, hnot.2] at hu
  omega

private lemma contractEdge_directedChain_dirMult {m : ℕ}
    {g : OrientedMultigraph (m + 2)} (hg : g ∈ orientationsOf (directedChain (m + 1)).underlying)
    (r : Fin (m + 1)) (a b : Fin (m + 1)) :
    (contractEdge g r.castSucc r.succ Fin.castSucc_lt_succ).dirMult a b =
      ∑ t : Fin m,
        (if a = t.castSucc ∧ b = t.succ then
          g.dirMult (r.succAbove t).castSucc (r.succAbove t).succ
        else if a = t.succ ∧ b = t.castSucc then
          g.dirMult (r.succAbove t).succ (r.succAbove t).castSucc
        else 0) := by
  classical
  let π := contractVertexMap r.castSucc r.succ Fin.castSucc_lt_succ
  rw [contractEdge_dirMult]
  by_cases hab : a = b
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hab hc]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans (hab.trans h1.2)) Fin.castSucc_lt_succ.ne
    · exact absurd (h2.2.symm.trans (hab.symm.trans h2.1)) Fin.castSucc_lt_succ.ne
    · rfl
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hab]
    have hsplit_xy :
        (∑ x ∈ Finset.univ.filter (π · = a), ∑ y ∈ Finset.univ.filter (π · = b), g.dirMult x y) =
          ∑ s : Fin (m + 1),
            ((if π s.castSucc = a ∧ π s.succ = b then g.dirMult s.castSucc s.succ else 0) +
              (if π s.succ = a ∧ π s.castSucc = b then g.dirMult s.succ s.castSucc else 0)) := by
      rw [Finset.sum_filter (s := Finset.univ) (p := (π · = a))]
      have hinner :
          (∑ x : Fin (m + 2),
              if π x = a then ∑ y ∈ Finset.univ.filter (π · = b), g.dirMult x y else 0) =
            ∑ x : Fin (m + 2),
              ∑ y : Fin (m + 2), if π x = a ∧ π y = b then g.dirMult x y else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_filter]
        by_cases hxa : π x = a <;> simp [hxa]
      rw [hinner]
      let P : Finset (Fin (m + 2) × Fin (m + 2)) :=
        Finset.univ.filter fun p ↦ (p.1 : ℕ) + 1 = (p.2 : ℕ) ∨ (p.2 : ℕ) + 1 = (p.1 : ℕ)
      have hzero : ∀ p : Fin (m + 2) × Fin (m + 2), p ∉ P →
          (if π p.1 = a ∧ π p.2 = b then g.dirMult p.1 p.2 else 0) = 0 := by
        intro ⟨x, y⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [chain_orientations_dirMult_zero hg hp, ite_self]
      rw [← Finset.sum_product', Finset.univ_product_univ,
        ← Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ hzero p hp]
      let φ : Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 2) × Fin (m + 2)
        | Sum.inl s => (s.castSucc, s.succ)
        | Sum.inr s => (s.succ, s.castSucc)
      have hsum_P : (∑ p ∈ P, if π p.1 = a ∧ π p.2 = b then g.dirMult p.1 p.2 else 0) =
          ∑ z : Fin (m + 1) ⊕ Fin (m + 1),
            if π (φ z).1 = a ∧ π (φ z).2 = b then g.dirMult (φ z).1 (φ z).2 else 0 := by
        symm
        refine Finset.sum_bij (fun z _ ↦ φ z) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro z _
          rcases z with s | s <;> simp [P, φ]
        · intro z₁ _ z₂ _ heq
          rcases z₁ with s₁ | s₁ <;> rcases z₂ with s₂ | s₂ <;>
            have ⟨h1, h2⟩ := Prod.mk.inj heq <;>
            have hv1 := congr_arg (fun x : Fin (m + 2) ↦ (x : ℕ)) h1 <;>
            have hv2 := congr_arg (fun x : Fin (m + 2) ↦ (x : ℕ)) h2 <;>
            simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2 <;>
            first | exact congrArg Sum.inl (Fin.ext (by omega))
                  | exact congrArg Sum.inr (Fin.ext (by omega))
                  | omega
        · intro ⟨x, y⟩ hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with hxy | hyx
          · refine ⟨Sum.inl ⟨x.1, by have := y.isLt; omega⟩, Finset.mem_univ _, ?_⟩
            exact Prod.ext (Fin.ext rfl) (Fin.ext hxy)
          · refine ⟨Sum.inr ⟨y.1, by have := x.isLt; omega⟩, Finset.mem_univ _, ?_⟩
            exact Prod.ext (Fin.ext hyx) (Fin.ext rfl)
      rw [hsum_P, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rw [hsplit_xy, Fin.sum_univ_succAbove _ r]
    have hr_zero :
        (if π r.castSucc = a ∧ π r.succ = b then g.dirMult r.castSucc r.succ else 0) +
          (if π r.succ = a ∧ π r.castSucc = b then g.dirMult r.succ r.castSucc else 0) = 0 := by
      have hrc : π r.castSucc = π r.succ := by
        dsimp only [π]
        rw [contractVertexMap_u_chain r.castSucc r.succ Fin.castSucc_lt_succ,
          contractVertexMap_v_chain r.castSucc r.succ Fin.castSucc_lt_succ]
      have hn1 : ¬ (π r.castSucc = a ∧ π r.succ = b) := fun h ↦
        hab (h.1.symm.trans (hrc.trans h.2))
      have hn2 : ¬ (π r.succ = a ∧ π r.castSucc = b) := fun h ↦
        hab (h.2.symm.trans (hrc.trans h.1)).symm
      simp [hn1, hn2]
    rw [hr_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ⟨hc0, hc1⟩ := contractVertexMap_chain_castSucc_succ r t
    simp only [π, hc0, hc1]
    by_cases h1 : a = t.castSucc ∧ b = t.succ
    · rcases h1 with ⟨rfl, rfl⟩
      simp [Fin.castSucc_lt_succ.ne']
    · by_cases h2 : a = t.succ ∧ b = t.castSucc
      · rcases h2 with ⟨rfl, rfl⟩
        simp [Fin.castSucc_lt_succ.ne]
      · have hn1 : ¬ (t.castSucc = a ∧ t.succ = b) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
        have hn2 : ¬ (t.succ = a ∧ t.castSucc = b) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
        simp [h1, h2, hn1, hn2]

private lemma contractEdge_directedChain_mem {m : ℕ}
    {g : OrientedMultigraph (m + 2)} (hg : g ∈ orientationsOf (directedChain (m + 1)).underlying)
    (r : Fin (m + 1)) :
    contractEdge g r.castSucc r.succ Fin.castSucc_lt_succ ∈
      orientationsOf (directedChain m).underlying := by
  have hm_mult : (directedChain (m + 1)).underlying.mult r.castSucc r.succ = 1 := by
    simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult,
      Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hc := contractEdge_isPureOrientation_and_simple hg (isTree_undirectedChain (m + 1))
    (simple_directedChain' (m + 1)) (u := r.castSucc) (v := r.succ) Fin.castSucc_lt_succ
    (by omega)
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
  refine ⟨?_, (OrientedMultigraph.isPureOrientation_iff _).mp hc.1⟩
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  ext a b
  rw [OrientedMultigraph.underlying_mult, contractEdge_directedChain_dirMult hg r a b,
    contractEdge_directedChain_dirMult hg r b a, ← Finset.sum_add_distrib,
    OrientedMultigraph.underlying_mult, directedChain_dirMult, directedChain_dirMult]
  by_cases h1 : (a : ℕ) + 1 = (b : ℕ)
  · let t : Fin m := ⟨a.1, by have := b.isLt; omega⟩
    have ha : a = t.castSucc := Fin.ext rfl
    have hb : b = t.succ := Fin.ext h1.symm
    have h2 : (b : ℕ) + 1 ≠ (a : ℕ) := by omega
    rw [Finset.sum_eq_single t]
    · simp only [h1, h2, ↓reduceIte, add_zero]
      simp only [ha, hb, and_self, ↓reduceIte, Fin.castSucc_lt_succ.ne', false_and]
      have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1)
        (r.succAbove t).castSucc (r.succAbove t).succ
      simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult,
        Fin.val_castSucc, Fin.val_succ] at hu
      split_ifs at hu <;> omega
    · intro t' _ ht'
      have hne1 : ¬ (a = t'.castSucc ∧ b = t'.succ) := fun h ↦
        ht' (Fin.ext (congr_arg Fin.val (ha.symm.trans h.1)).symm)
      have hne2 : ¬ (a = t'.succ ∧ b = t'.castSucc) := fun h ↦ by
        have hv1 := congr_arg Fin.val h.1
        have hv2 := congr_arg Fin.val h.2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
        omega
      have hne3 : ¬ (b = t'.castSucc ∧ a = t'.succ) := fun h ↦ by
        have hv1 := congr_arg Fin.val h.1
        have hv2 := congr_arg Fin.val h.2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
        omega
      have hne4 : ¬ (b = t'.succ ∧ a = t'.castSucc) := fun h ↦
        ht' (Fin.ext (congr_arg Fin.val (ha.symm.trans h.2)).symm)
      simp [hne1, hne2, hne3, hne4]
    · intro hc'; exact absurd (Finset.mem_univ t) hc'
  · by_cases h2 : (b : ℕ) + 1 = (a : ℕ)
    · let t : Fin m := ⟨b.1, by have := a.isLt; omega⟩
      have ha : a = t.succ := Fin.ext h2.symm
      have hb : b = t.castSucc := Fin.ext rfl
      rw [Finset.sum_eq_single t]
      · simp only [h1, h2, ↓reduceIte, zero_add]
        simp only [ha, hb, and_self, ↓reduceIte, Fin.castSucc_lt_succ.ne', false_and]
        have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1)
          (r.succAbove t).succ (r.succAbove t).castSucc
        simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult,
          Fin.val_castSucc, Fin.val_succ] at hu
        split_ifs at hu <;> omega
      · intro t' _ ht'
        have hne1 : ¬ (a = t'.castSucc ∧ b = t'.succ) := fun h ↦ by
          have hv1 := congr_arg Fin.val h.1
          have hv2 := congr_arg Fin.val h.2
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
          omega
        have hne2 : ¬ (a = t'.succ ∧ b = t'.castSucc) := fun h ↦
          ht' (Fin.ext (congr_arg Fin.val (hb.symm.trans h.2)).symm)
        have hne3 : ¬ (b = t'.castSucc ∧ a = t'.succ) := fun h ↦
          ht' (Fin.ext (congr_arg Fin.val (hb.symm.trans h.1)).symm)
        have hne4 : ¬ (b = t'.succ ∧ a = t'.castSucc) := fun h ↦ by
          have hv1 := congr_arg Fin.val h.1
          have hv2 := congr_arg Fin.val h.2
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
          omega
        simp [hne1, hne2, hne3, hne4]
      · intro hc'; exact absurd (Finset.mem_univ t) hc'
    · simp only [h1, h2, ite_false, add_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne1 : ¬ (a = t.castSucc ∧ b = t.succ) := fun h ↦
        h1 (by rw [h.1, h.2]; simp)
      have hne2 : ¬ (a = t.succ ∧ b = t.castSucc) := fun h ↦
        h2 (by rw [h.1, h.2]; simp)
      have hne3 : ¬ (b = t.castSucc ∧ a = t.succ) := fun h ↦
        h2 (by rw [h.1, h.2]; simp)
      have hne4 : ¬ (b = t.succ ∧ a = t.castSucc) := fun h ↦
        h1 (by rw [h.1, h.2]; simp)
      simp [hne1, hne2, hne3, hne4]

private lemma flipCount_directedChain_eq_sum (m : ℕ) (g : OrientedMultigraph (m + 1)) :
    OrientedMultigraph.flipCount (directedChain m) g =
      ∑ s : Fin m, g.dirMult s.succ s.castSucc := by
  rw [OrientedMultigraph.flipCount_def]
  have hsum : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if 0 < (directedChain m).dirMult i j then g.dirMult j i else 0) =
      ∑ i : Fin (m + 1),
        if h : (i : ℕ) < m then g.dirMult ⟨i.1 + 1, by omega⟩ i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < m
    · have h1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
      · simp [directedChain_dirMult, hi]
      · intro j _ hne
        have hj : (i : ℕ) + 1 ≠ (j : ℕ) := fun hc ↦ hne (Fin.ext hc.symm)
        simp [directedChain_dirMult, hj]
      · intro hc; exact absurd h1 hc
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : (i : ℕ) + 1 ≠ (j : ℕ) := by have := j.isLt; omega
      simp [directedChain_dirMult, hj]
  rw [hsum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, add_zero]
  refine Finset.sum_congr rfl fun s _ ↦ rfl

private lemma flipCount_directedChain_le (m : ℕ) {g : OrientedMultigraph (m + 1)}
    (hg : g ∈ orientationsOf (directedChain m).underlying) :
    OrientedMultigraph.flipCount (directedChain m) g ≤ m := by
  rw [flipCount_directedChain_eq_sum]
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  calc
    (∑ s : Fin m, g.dirMult s.succ s.castSucc)
      ≤ ∑ _s : Fin m, 1 := Finset.sum_le_sum fun s _ ↦ by
        have hle := simple_directedChain' m s.succ s.castSucc
        have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) s.succ s.castSucc
        rw [OrientedMultigraph.underlying_mult] at hu
        omega
    _ = m := by simp

private lemma eq_directedChain_of_flipCount_zero {m : ℕ} {g : OrientedMultigraph (m + 1)}
    (hg : g ∈ orientationsOf (directedChain m).underlying)
    (hfc : OrientedMultigraph.flipCount (directedChain m) g = 0) :
    g = directedChain m := by
  rw [flipCount_directedChain_eq_sum] at hfc
  have hrev0 : ∀ s : Fin m, g.dirMult s.succ s.castSucc = 0 := fun s ↦
    Finset.sum_eq_zero_iff.mp hfc s (Finset.mem_univ s)
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  ext i j
  by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
  · let s : Fin m := ⟨i.1, by have := j.isLt; omega⟩
    have hi : i = s.castSucc := Fin.ext rfl
    have hj : j = s.succ := Fin.ext h1.symm
    have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) i j
    simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult, h1, ite_true] at hu ⊢
    have h2 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
    simp only [h2, ite_false, add_zero] at hu
    have hrev := hrev0 s
    rw [← hi, ← hj] at hrev
    omega
  · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
    · let s : Fin m := ⟨j.1, by have := i.isLt; omega⟩
      have hi : i = s.succ := Fin.ext h2.symm
      have hj : j = s.castSucc := Fin.ext rfl
      rw [hi, hj, hrev0 s, directedChain_dirMult]
      exact (ite_eq_right_iff.mpr fun h ↦ by simp at h; omega).symm
    · rw [chain_orientations_dirMult_zero hg (not_or.mpr ⟨h1, h2⟩)]
      simp [directedChain_dirMult, h1]

private lemma flipCount_contractEdge_directedChain {m : ℕ}
    {g : OrientedMultigraph (m + 2)} (hg : g ∈ orientationsOf (directedChain (m + 1)).underlying)
    (r : Fin (m + 1)) (hr : g.dirMult r.succ r.castSucc = 0) :
    OrientedMultigraph.flipCount (directedChain m)
        (contractEdge g r.castSucc r.succ Fin.castSucc_lt_succ) =
      OrientedMultigraph.flipCount (directedChain (m + 1)) g := by
  rw [flipCount_directedChain_eq_sum, flipCount_directedChain_eq_sum]
  conv_rhs => rw [Fin.sum_univ_succAbove _ r, hr, zero_add]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [contractEdge_directedChain_dirMult hg r t.succ t.castSucc, Finset.sum_eq_single t]
  · have h1 : ¬ (t.succ = t.castSucc ∧ t.castSucc = t.succ) := fun h ↦
      Fin.castSucc_lt_succ.ne h.1.symm
    simp [h1]
  · intro t' _ ht'
    have h1 : ¬ (t.succ = t'.castSucc ∧ t.castSucc = t'.succ) := fun h ↦ by
      have hv1 := congr_arg (fun x : Fin (m + 1) ↦ (x : ℕ)) h.1
      have hv2 := congr_arg (fun x : Fin (m + 1) ↦ (x : ℕ)) h.2
      simp only [Fin.val_succ, Fin.val_castSucc] at hv1 hv2
      omega
    have h2 : t ≠ t' := ht'.symm
    simp [h1, h2]
  · intro hc; exact absurd (Finset.mem_univ t) hc

private theorem treeMurua_chain_aux :
    ∀ m k : ℕ, ∀ g ∈ orientationsOf (directedChain m).underlying,
      OrientedMultigraph.flipCount (directedChain m) g = k →
      treeMurua g = chainMuruaClosed ℝ (m + 1) k
  | 0, k, g, hg, hk => by
    have hk0 : k = 0 := by
      have := flipCount_directedChain_le 0 hg
      omega
    subst hk0
    rw [treeMurua_one g, chainMuruaClosed_zero ℝ le_rfl]
    norm_num
  | m + 1, 0, g, hg, hk => by
    rw [eq_directedChain_of_flipCount_zero hg hk, treeMurua_directedChain,
      chainMuruaClosed_zero ℝ (by omega)]
  | m + 1, k + 1, g, hg, hk => by
    have hpos : ∑ s : Fin (m + 1), g.dirMult s.succ s.castSucc ≠ 0 := by
      rw [← flipCount_directedChain_eq_sum, hk]; omega
    obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
    have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) r.succ r.castSucc
    simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult] at hu
    have hr1 : g.dirMult r.succ r.castSucc = 1 := by
      rcases hg'.2 r.succ r.castSucc with h0 | h0
      · exact absurd h0 hr_ne
      · have hs1 : (r.castSucc : ℕ) + 1 = (r.succ : ℕ) := by simp
        have hs2 : ¬ ((r.succ : ℕ) + 1 = (r.castSucc : ℕ)) := by simp; omega
        simp only [hs1, hs2, ite_true, ite_false, zero_add] at hu
        omega
    let g₀ := flipEdge g r.castSucc r.succ
    have hg₀ : g₀ ∈ orientationsOf (directedChain (m + 1)).underlying :=
      flipEdge_mem_orientationsOf hg r.castSucc r.succ
    have hr0_g₀ : g₀.dirMult r.succ r.castSucc = 0 := by
      have h0 : g.dirMult r.castSucc r.succ = 0 := by
        rcases hg'.2 r.succ r.castSucc with h | h <;> omega
      simp [g₀, flipEdge_dirMult, h0]
    have hfc_g₀ : OrientedMultigraph.flipCount (directedChain (m + 1)) g₀ = k := by
      have hsum :
          OrientedMultigraph.flipCount (directedChain (m + 1)) g =
            OrientedMultigraph.flipCount (directedChain (m + 1)) g₀ + 1 := by
        rw [flipCount_directedChain_eq_sum, flipCount_directedChain_eq_sum,
          Fin.sum_univ_succAbove _ r]
        conv_rhs => rw [Fin.sum_univ_succAbove _ r]
        rw [hr1, hr0_g₀, zero_add]
        have heq : (∑ t : Fin m,
              g₀.dirMult (r.succAbove t).succ (r.succAbove t).castSucc) =
            ∑ t : Fin m, g.dirMult (r.succAbove t).succ (r.succAbove t).castSucc := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hne_rt : r.succAbove t ≠ r := Fin.succAbove_ne r t
          have hnot : ¬ (((r.succAbove t).succ = r.castSucc ∧
              (r.succAbove t).castSucc = r.succ) ∨
              ((r.succAbove t).succ = r.succ ∧ (r.succAbove t).castSucc = r.castSucc)) := by
            rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
            · have hv1 := congr_arg (fun x : Fin (m + 2) ↦ (x : ℕ)) h1
              have hv2 := congr_arg (fun x : Fin (m + 2) ↦ (x : ℕ)) h2
              simp only [Fin.val_succ, Fin.val_castSucc] at hv1 hv2
              omega
            · exact hne_rt (Fin.ext (congr_arg (fun x : Fin (m + 2) ↦ (x : ℕ)) h2))
          simp only [g₀, flipEdge_dirMult]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        rw [heq]; ring
      omega
    have hm_mult : (directedChain (m + 1)).underlying.mult r.castSucc r.succ = 1 := by
      simp only [OrientedMultigraph.underlying_mult, directedChain_dirMult,
        Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have hcontr := treeMurua_contraction_rule (isTree_undirectedChain (m + 1))
      (simple_directedChain' (m + 1)) hg₀ Fin.castSucc_lt_succ hm_mult
    have hflip_back : flipEdge g₀ r.castSucc r.succ = g := flipEdge_involutive g r.castSucc r.succ
    rw [hflip_back] at hcontr
    have ih_g₀ := treeMurua_chain_aux (m + 1) k g₀ hg₀ hfc_g₀
    have hgc_mem := contractEdge_directedChain_mem hg₀ r
    have hgc_fc := flipCount_contractEdge_directedChain hg₀ r hr0_g₀
    rw [hfc_g₀] at hgc_fc
    have ih_gc := treeMurua_chain_aux m k _ hgc_mem hgc_fc
    have hkle : k + 1 ≤ m + 1 := by
      have := flipCount_directedChain_le (m + 1) hg
      omega
    have hpas := chainMuruaClosed_add_succ ℝ (n := m + 2) (k := k) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hpas
    rw [ih_g₀, ih_gc] at hcontr
    linarith

/-- **Closed chain Murua formula for `treeMurua`** (`App B`, `eq:muruaclosed-bis`): for every pure
orientation `g` of the `(m + 1)`-vertex undirected chain `(directedChain m).underlying`,
`treeMurua g = 1 / ((m + 1) * choose m (flipCount (directedChain m) g))`. -/
theorem treeMurua_chain_eq_chainMuruaClosed (m : ℕ) {g : OrientedMultigraph (m + 1)}
    (hg : g ∈ orientationsOf (directedChain m).underlying) :
    treeMurua g =
      chainMuruaClosed ℝ (m + 1) (OrientedMultigraph.flipCount (directedChain m) g) :=
  treeMurua_chain_aux m _ g hg rfl

/-- Sum rule for `treeMurua` over all `2^m` pure orientations of the `(m + 1)`-vertex chain
(`App B`, line 4008). -/
theorem sum_orientationsOf_treeMurua_directedChain (m : ℕ) :
    ∑ g ∈ orientationsOf (directedChain m).underlying, treeMurua g = 1 := by
  calc
    ∑ g ∈ orientationsOf (directedChain m).underlying, treeMurua g
      = ∑ g ∈ orientationsOf (directedChain m).underlying,
          chainMuruaClosed ℝ (m + 1) (OrientedMultigraph.flipCount (directedChain m) g) :=
        Finset.sum_congr rfl fun _ hg ↦ treeMurua_chain_eq_chainMuruaClosed m hg
    _ = 1 := sum_orientationsOf_chainMuruaClosed ℝ m

end Papers.arxiv_2609_40291
