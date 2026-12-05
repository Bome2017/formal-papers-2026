module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15814.MGreedy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# `GREEDY-RC`, Compression Ratio `1/2`, and `TGREEDY-RC` (`arXiv:2601.15814`)

Formalization of Algorithm 2 (`GREEDY-RC`), Lemma 2 (Fici et al. 2016), and Algorithm 3
(`TGREEDY-RC`) from Section 2.1 of Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation
Ratios for the Shortest Common Superstring Problem with Reverse Complements"*
(`arXiv:2601.15814`, `main.tex` lines 253–299).

## Main definitions

* `IsGreedyRun`: relational execution semantics of `GREEDY-RC` (Algorithm 2) covering all valid
  max-overlap tie-breaking runs.
* `greedyRC`: concrete deterministic `GREEDY-RC` algorithm.
* `IsTGreedyRun`, `tgreedyRC`: relational and concrete definitions of `TGREEDY-RC` (Algorithm 3).

## Main results

* `greedy_half_compression_nat`, `greedy_half_compression`, `isCompressionApprox_greedyRC`:
  Lemma 2 (Fici et al. 2016, `lm:GREEDY-RC 0.5 compression`, `main.tex` lines 297–299),
  proving unconditionally that `GREEDY-RC` achieves a compression ratio of `1/2`.
* `isGreedyRun_greedyRC`, `isTGreedyRun_tgreedyRC`: soundness of the concrete algorithms with
  respect to their relational specifications.
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-! ### Path-rearrangement surgery for Lemma 2 (Fici et al. 2016) -/

/-- Any two distinct elements `u ≠ v` appearing in an oriented selection `H` belong to
`greedyPairs comp S`. -/
private theorem mem_greedyPairs_of_mem_selection {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} {H : List (List α)}
    (hH : IsOrientedSelection comp S H) {u v : List α} (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) :
    (u, v) ∈ greedyPairs comp S := by
  rw [mem_greedyPairs_iff]
  refine ⟨hH.mem_rcSet u hu, hH.mem_rcSet v hv, hne, fun hrc ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  dsimp only at hrc
  have hcls : rcClass comp H[i] = rcClass comp H[j] :=
    (rcClass_eq_iff hcomp).mpr (Or.inr (by rw [← hrc, rc_rc hcomp]))
  have hinj := List.nodup_iff_injective_getElem.mp hH.nodup_rcClass
  have hfin : (⟨i, by simp [hi]⟩ : Fin (H.map (rcClass comp)).length) = ⟨j, by simp [hj]⟩ :=
    hinj (by simp [hcls])
  exact hij (congrArg Fin.val hfin)

/-- Reverse-complementing an oriented selection yields another oriented selection with the same
`pathOverlap`. -/
private theorem isOrientedSelection_reverse_rc {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} {H : List (List α)}
    (hH : IsOrientedSelection comp S H) :
    IsOrientedSelection comp S (H.reverse.map (rc comp)) := by
  have hperm : ((H.reverse.map (rc comp)).map (rcClass comp)).Perm (H.map (rcClass comp)) := by
    rw [List.map_map]
    have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
    rw [hfun, List.map_reverse]
    exact List.reverse_perm _
  refine ⟨by simp [hH.length_eq], hperm.nodup_iff.mpr hH.nodup_rcClass, fun w hw ↦ ?_⟩
  rw [List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact (rc_mem_rcSet_iff hcomp).mpr (hH.mem_rcSet u (List.mem_reverse.mp hu))

/-- Helper: given an oriented selection `H` of `S` and a maximizing pair `(x, y) ∈ greedyPairs S`,
rearrange/re-orient `H` to an oriented selection `pre ++ x :: y :: post` of `S` losing at most
`ov x y` overlap. -/
private theorem exists_orientedSelection_adj_xy {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hxy : (x, y) ∈ greedyPairs comp S)
    (hmax : ∀ p ∈ greedyPairs comp S, ov p.1 p.2 ≤ ov x y)
    {H : List (List α)} (hH : IsOrientedSelection comp S H) :
    ∃ pre post : List (List α),
      IsOrientedSelection comp S (pre ++ x :: y :: post) ∧
      pathOverlap H ≤ ov x y + pathOverlap (pre ++ x :: y :: post) := by
  have hx_mem : x ∈ rcSet comp S := (mem_greedyPairs_iff.mp hxy).1
  have hy_mem : y ∈ rcSet comp S := (mem_greedyPairs_iff.mp hxy).2.1
  have hne : x ≠ y := (mem_greedyPairs_iff.mp hxy).2.2.1
  have hrc_ne : rc comp x ≠ y := (mem_greedyPairs_iff.mp hxy).2.2.2
  -- Orient `H` so that `x ∈ H`.
  have hex_x : ∃ H₁ : List (List α), IsOrientedSelection comp S H₁ ∧
      pathOverlap H₁ = pathOverlap H ∧ x ∈ H₁ := by
    have hor : x ∈ H ∨ rc comp x ∈ H := by
      rw [mem_rcSet_iff] at hx_mem
      rcases hx_mem with hxS | ⟨s, hsS, rfl⟩
      · exact hH.mem_or_rc_mem hcomp hS hxS
      · rcases hH.mem_or_rc_mem hcomp hS hsS with h | h
        · exact Or.inr (by simpa [rc_rc hcomp] using h)
        · exact Or.inl h
    rcases hor with hxH | hrcxH
    · exact ⟨H, hH, rfl, hxH⟩
    · refine ⟨H.reverse.map (rc comp), isOrientedSelection_reverse_rc hcomp hH,
        pathOverlap_reverse_rc hcomp H, ?_⟩
      rw [List.mem_map]
      exact ⟨rc comp x, List.mem_reverse.mpr hrcxH, rc_rc hcomp x⟩
  obtain ⟨H₁, hH₁, hov₁, hxH₁⟩ := hex_x
  rw [← hov₁]
  obtain ⟨L, R, hH₁_eq⟩ := List.append_of_mem hxH₁
  have hH₁_nd : H₁.Nodup := hH₁.nodup
  have hLR_disj : ∀ u ∈ L, u ≠ x := fun u hu hux ↦ by
    rw [hH₁_eq, List.nodup_append, List.nodup_cons] at hH₁_nd
    exact hH₁_nd.2.2 u hu x List.mem_cons_self hux
  have hR_nx : x ∉ R := fun hxR ↦ by
    rw [hH₁_eq, List.nodup_append, List.nodup_cons] at hH₁_nd
    exact hH₁_nd.2.1.1 hxR
  have hy_in_H₁ : y ∈ H₁ ∨ rc comp y ∈ H₁ := by
    rw [mem_rcSet_iff] at hy_mem
    rcases hy_mem with hyS | ⟨s, hsS, rfl⟩
    · exact hH₁.mem_or_rc_mem hcomp hS hyS
    · rcases hH₁.mem_or_rc_mem hcomp hS hsS with h | h
      · exact Or.inr (by simpa [rc_rc hcomp] using h)
      · exact Or.inl h
  have hne_yx : y ≠ x := hne.symm
  have hne_rcyx : rc comp y ≠ x := fun h ↦ hrc_ne (by rw [← h, rc_rc hcomp])
  have hpair_le : ∀ {u v : List α}, u ∈ H₁ → v ∈ H₁ → u ≠ v → ov u v ≤ ov x y :=
    fun {u v} hu hv huv ↦ hmax (u, v) (mem_greedyPairs_of_mem_selection hcomp hH₁ hu hv huv)
  -- Helper to verify `IsOrientedSelection` for a permutation of `H₁`.
  have of_perm : ∀ {H₂ : List (List α)}, H₂.Perm H₁ → IsOrientedSelection comp S H₂ :=
    fun hp ↦ ⟨by rw [hp.length_eq, hH₁.length_eq], (hp.map (rcClass comp)).nodup_iff.mpr
      hH₁.nodup_rcClass, fun w hw ↦ hH₁.mem_rcSet w (hp.subset hw)⟩
  by_cases hyR : y ∈ R
  · -- Case 1: `y ∈ R` (`x` before `y`). Write `R = M ++ y :: T`.
    obtain ⟨M, T, rfl⟩ := List.append_of_mem hyR
    cases M with
    | nil =>
      refine ⟨L, T, by simpa [hH₁_eq] using hH₁, ?_⟩
      simp [hH₁_eq]
    | cons m ms =>
      -- Move `m :: ms` to the end: `L ++ x :: y :: (T ++ m :: ms)`.
      have hperm : (L ++ x :: y :: (T ++ m :: ms)).Perm H₁ := by
        rw [hH₁_eq]
        refine List.Perm.append_left L (List.Perm.cons x ?_)
        simpa only [List.cons_append] using
          (List.perm_append_comm (l₁ := y :: T) (l₂ := m :: ms))
      refine ⟨L, T ++ m :: ms, of_perm hperm, ?_⟩
      have hH_split : H₁ = (L ++ [x]) ++ ((m :: ms) ++ (y :: T)) := by
        rw [hH₁_eq]; simp [List.append_assoc]
      have hN_split : L ++ x :: y :: (T ++ m :: ms) = (L ++ [x]) ++ ((y :: T) ++ (m :: ms)) := by
        simp [List.append_assoc]
      have hne_Lx : L ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil x [])
      have hlast_Lx : (L ++ [x]).getLast hne_Lx = x := by simp
      have h1 : pathOverlap H₁ =
          pathOverlap (L ++ [x]) + ov x m + pathOverlap (m :: ms) +
            ov ((m :: ms).getLast (List.cons_ne_nil m ms)) y + pathOverlap (y :: T) := by
        rw [hH_split, pathOverlap_append hne_Lx (List.append_ne_nil_of_left_ne_nil
          (List.cons_ne_nil m ms) (y :: T)), hlast_Lx,
          List.head_append_of_ne_nil (List.cons_ne_nil m ms), List.head_cons,
          pathOverlap_append (List.cons_ne_nil m ms) (List.cons_ne_nil y T), List.head_cons]
        omega
      have h2 : pathOverlap (L ++ x :: y :: (T ++ m :: ms)) =
          pathOverlap (L ++ [x]) + ov x y + pathOverlap (y :: T) +
            ov ((y :: T).getLast (List.cons_ne_nil y T)) m + pathOverlap (m :: ms) := by
        rw [hN_split, pathOverlap_append hne_Lx (List.append_ne_nil_of_left_ne_nil
          (List.cons_ne_nil y T) (m :: ms)), hlast_Lx,
          List.head_append_of_ne_nil (List.cons_ne_nil y T), List.head_cons,
          pathOverlap_append (List.cons_ne_nil y T) (List.cons_ne_nil m ms), List.head_cons]
        omega
      have hxm : ov x m ≤ ov x y :=
        hpair_le hxH₁ (by rw [hH₁_eq]; simp) (fun h ↦ hR_nx (by simp [h]))
      have hmy : ov ((m :: ms).getLast (List.cons_ne_nil m ms)) y ≤ ov x y := by
        have hmem_m : (m :: ms).getLast (List.cons_ne_nil m ms) ∈ m :: ms := List.getLast_mem _
        have hne_my : (m :: ms).getLast (List.cons_ne_nil m ms) ≠ y := by
          rw [hH₁_eq, List.nodup_append, List.nodup_cons,
            List.nodup_append, List.nodup_cons] at hH₁_nd
          exact hH₁_nd.2.1.2.2.2 _ hmem_m y List.mem_cons_self
        exact hpair_le
          (by rw [hH₁_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ hmem_m)))
          (by rw [hH₁_eq]; simp) hne_my
      omega
  · by_cases hyL : y ∈ L
    · -- Case 2: `y ∈ L` (`y` before `x`). Write `L = A ++ y :: B`.
      -- Unified construction for all `A, R`: `(A ++ R) ++ x :: y :: B`!
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hyL
      have hperm : ((A ++ R) ++ x :: y :: B).Perm H₁ := by
        rw [hH₁_eq]
        have h1 : ((A ++ R) ++ x :: y :: B).Perm (A ++ ((x :: y :: B) ++ R)) := by
          rw [List.append_assoc]
          exact List.Perm.append_left A List.perm_append_comm
        have h2 : ((x :: y :: B) ++ R).Perm ((y :: B) ++ x :: R) := by
          have hp : ((y :: B) ++ x :: R).Perm (x :: ((y :: B) ++ R)) := List.perm_middle
          have hp' : ((y :: B) ++ x :: R).Perm ((x :: y :: B) ++ R) := by
            simpa only [List.cons_append] using hp
          exact hp'.symm
        simpa only [List.append_assoc] using h1.trans (List.Perm.append_left A h2)
      refine ⟨A ++ R, B, of_perm hperm, ?_⟩
      have hH_split : H₁ = A ++ ((y :: B) ++ (x :: R)) := by
        rw [hH₁_eq]; simp [List.append_assoc]
      set a := (y :: B).getLast (List.cons_ne_nil y B)
      have ha_mem_yB : a ∈ y :: B := List.getLast_mem (List.cons_ne_nil y B)
      have hax_le : ov a x ≤ ov x y :=
        hpair_le (by rw [hH₁_eq]; exact List.mem_append_left _ (List.mem_append_right _ ha_mem_yB))
          hxH₁ (hLR_disj a (List.mem_append_right _ ha_mem_yB))
      cases A with
      | nil =>
        cases R with
        | nil =>
          simp only [List.nil_append] at hH_split ⊢
          rw [hH_split, pathOverlap_append (List.cons_ne_nil y B) (List.cons_ne_nil x []),
            pathOverlap_singleton, List.head_cons, pathOverlap_cons_cons]
          dsimp only [a] at hax_le
          omega
        | cons q qs =>
          simp only [List.nil_append] at hH_split ⊢
          have hxq : ov x q ≤ ov x y :=
            hpair_le hxH₁ (by rw [hH₁_eq]; simp) (fun h ↦ hR_nx (by simp [h]))
          have h1 : pathOverlap H₁ =
              pathOverlap (y :: B) + ov a x + ov x q + pathOverlap (q :: qs) := by
            rw [hH_split, pathOverlap_append (List.cons_ne_nil y B) (List.cons_ne_nil x (q :: qs)),
              List.head_cons, pathOverlap_cons_cons]
            dsimp only [a]
            omega
          have h2 : pathOverlap ((q :: qs) ++ x :: y :: B) =
              pathOverlap (q :: qs) + ov ((q :: qs).getLast (List.cons_ne_nil q qs)) x +
                ov x y + pathOverlap (y :: B) := by
            rw [pathOverlap_append (List.cons_ne_nil q qs) (List.cons_ne_nil x (y :: B)),
              List.head_cons, pathOverlap_cons_cons]
            omega
          omega
      | cons a₀ as =>
        set p := (a₀ :: as).getLast (List.cons_ne_nil a₀ as)
        have hp_mem : p ∈ a₀ :: as := List.getLast_mem _
        have hpy : ov p y ≤ ov x y := by
          have hne_py : p ≠ y := by
            rw [hH₁_eq, List.nodup_append, List.nodup_append, List.nodup_cons] at hH₁_nd
            exact hH₁_nd.1.2.2 p hp_mem y List.mem_cons_self
          exact hpair_le
            (by rw [hH₁_eq]; exact List.mem_append_left _ (List.mem_append_left _ hp_mem))
            (by rw [hH₁_eq]; simp) hne_py
        cases R with
        | nil =>
          simp only [List.append_nil] at hH_split ⊢
          have h1 : pathOverlap H₁ =
              pathOverlap (a₀ :: as) + ov p y + pathOverlap (y :: B) + ov a x := by
            rw [hH_split, pathOverlap_append (List.cons_ne_nil a₀ as)
              (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil y B) [x]),
              List.head_append_of_ne_nil (List.cons_ne_nil y B), List.head_cons,
              pathOverlap_append (List.cons_ne_nil y B) (List.cons_ne_nil x []),
              List.head_cons, pathOverlap_singleton]
            dsimp only [a, p]
            omega
          have h2 : pathOverlap ((a₀ :: as) ++ x :: y :: B) =
              pathOverlap (a₀ :: as) + ov p x + ov x y + pathOverlap (y :: B) := by
            rw [pathOverlap_append (List.cons_ne_nil a₀ as) (List.cons_ne_nil x (y :: B)),
              List.head_cons, pathOverlap_cons_cons]
            dsimp only [p]
            omega
          omega
        | cons q qs =>
          have hxq : ov x q ≤ ov x y :=
            hpair_le hxH₁ (by rw [hH₁_eq]; simp) (fun h ↦ hR_nx (by simp [h]))
          have hmonge := monge_ov hxq hpy
          have h1 : pathOverlap H₁ =
              pathOverlap (a₀ :: as) + ov p y + pathOverlap (y :: B) + ov a x +
                ov x q + pathOverlap (q :: qs) := by
            rw [hH_split, pathOverlap_append (List.cons_ne_nil a₀ as)
              (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil y B) (x :: q :: qs)),
              List.head_append_of_ne_nil (List.cons_ne_nil y B), List.head_cons,
              pathOverlap_append (List.cons_ne_nil y B) (List.cons_ne_nil x (q :: qs)),
              List.head_cons, pathOverlap_cons_cons]
            dsimp only [a, p]
            omega
          have h2 : pathOverlap (((a₀ :: as) ++ (q :: qs)) ++ x :: y :: B) =
              pathOverlap (a₀ :: as) + ov p q + pathOverlap (q :: qs) +
                ov ((q :: qs).getLast (List.cons_ne_nil q qs)) x +
                ov x y + pathOverlap (y :: B) := by
            rw [pathOverlap_append (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil a₀ as)
                (q :: qs)) (List.cons_ne_nil x (y :: B)),
              pathOverlap_append (List.cons_ne_nil a₀ as) (List.cons_ne_nil q qs),
              List.head_cons, List.head_cons, pathOverlap_cons_cons,
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs)]
            dsimp only [p]
            omega
          omega
    · -- `y ∉ H₁`, so `rc comp y ∈ H₁`, hence `rc comp y ∈ R` or `rc comp y ∈ L`.
      have hrcy_in : rc comp y ∈ L ∨ rc comp y ∈ R := by
        rcases hy_in_H₁ with hyH | hrcyH
        · rw [hH₁_eq, List.mem_append, List.mem_cons] at hyH
          rcases hyH with h | rfl | h
          · exact absurd h hyL
          · exact absurd rfl hne_yx
          · exact absurd h hyR
        · rw [hH₁_eq, List.mem_append, List.mem_cons] at hrcyH
          rcases hrcyH with h | h | h
          · exact Or.inl h
          · exact absurd h hne_rcyx
          · exact Or.inr h
      rcases hrcy_in with hrcyL | hrcyR
      · -- Case 4: `rc comp y ∈ L` (`rc y` before `x`). Write `L = A ++ rc y :: B`.
        -- Reverse-complement `seg = A ++ [rc y]` → `y :: A.reverse.map (rc comp)`.
        -- New path: `B ++ x :: y :: (A.reverse.map (rc comp) ++ R)`.
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hrcyL
        let seg := A ++ [rc comp y]
        have hseg_ne : seg ≠ [] := List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil _ _)
        have hseg_rc : seg.reverse.map (rc comp) = y :: A.reverse.map (rc comp) := by
          simp [seg, rc_rc hcomp]
        let H₂ := B ++ x :: y :: (A.reverse.map (rc comp) ++ R)
        have hperm_cls : (H₂.map (rcClass comp)).Perm (H₁.map (rcClass comp)) := by
          have h1 : H₁ = seg ++ (B ++ x :: R) := by rw [hH₁_eq]; simp [seg, List.append_assoc]
          have h2 : H₂ = (B ++ [x]) ++ (seg.reverse.map (rc comp)) ++ R := by
            simp [H₂, hseg_rc, List.append_assoc]
          rw [h1, h2]
          simp only [List.map_append, List.map_cons]
          have hrc_perm : ((seg.reverse.map (rc comp)).map (rcClass comp)).Perm
              (seg.map (rcClass comp)) := by
            rw [List.map_map]
            have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
            rw [hfun, List.map_reverse]
            exact List.reverse_perm _
          have hsw : ((B.map (rcClass comp) ++ [rcClass comp x]) ++
              (seg.reverse.map (rc comp)).map (rcClass comp)).Perm
              (seg.map (rcClass comp) ++ (B.map (rcClass comp) ++ [rcClass comp x])) :=
            (List.Perm.append_left _ hrc_perm).trans List.perm_append_comm
          simpa only [List.append_assoc, List.singleton_append, List.map_nil, List.nil_append] using
            hsw.append_right (R.map (rcClass comp))
        have hH₂_len : H₂.length = S.card := by
          have hlen_eq := hperm_cls.length_eq
          simp only [List.length_map] at hlen_eq
          rw [hlen_eq, hH₁.length_eq]
        have hH₂ : IsOrientedSelection comp S H₂ := by
          refine ⟨hH₂_len, hperm_cls.nodup_iff.mpr hH₁.nodup_rcClass, fun w hw ↦ ?_⟩
          simp only [H₂, List.mem_append, List.mem_cons, List.mem_map] at hw
          rcases hw with hB | rfl | rfl | ⟨u, hu, rfl⟩ | hR
          · exact hH₁.mem_rcSet w (by rw [hH₁_eq]; simp [hB])
          · exact hx_mem
          · exact hy_mem
          · exact (rc_mem_rcSet_iff hcomp).mpr
              (hH₁.mem_rcSet u (by rw [hH₁_eq]; simp [List.mem_reverse.mp hu]))
          · exact hH₁.mem_rcSet w (by rw [hH₁_eq]; simp [hR])
        refine ⟨B, A.reverse.map (rc comp) ++ R, hH₂, ?_⟩
        have hBx_ne : B ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil B (List.cons_ne_nil x [])
        have hseg_po : pathOverlap (y :: A.reverse.map (rc comp)) = pathOverlap seg := by
          rw [← hseg_rc]; exact pathOverlap_reverse_rc hcomp seg
        have hseg_last : seg.getLast hseg_ne = rc comp y := by simp [seg]
        set b₀ := (B ++ [x]).head hBx_ne
        have hb₀_mem : b₀ ∈ B ++ [x] := List.head_mem hBx_ne
        have hrcy_b0 : ov (rc comp y) b₀ ≤ ov x y := by
          have hne_b0 : rc comp y ≠ b₀ := by
            rw [hH₁_eq] at hH₁_nd
            have h1 : A ++ rc comp y :: B ++ x :: R = A ++ rc comp y :: (B ++ [x] ++ R) := by
              simp [List.append_assoc]
            rw [h1, List.nodup_append, List.nodup_cons] at hH₁_nd
            intro heq
            exact hH₁_nd.2.1.1 (heq ▸ List.mem_append_left R hb₀_mem)
          exact hpair_le (by rw [hH₁_eq]; simp) (by
            rw [hH₁_eq]; simp only [List.mem_append, List.mem_cons] at hb₀_mem ⊢; tauto) hne_b0
        cases R with
        | nil =>
          have h1 : pathOverlap H₁ =
              pathOverlap seg + ov (rc comp y) b₀ + pathOverlap (B ++ [x]) := by
            have heq : H₁ = seg ++ (B ++ [x]) := by rw [hH₁_eq]; simp [seg, List.append_assoc]
            rw [heq, pathOverlap_append hseg_ne hBx_ne, hseg_last]
          have h2 : pathOverlap H₂ =
              pathOverlap (B ++ [x]) + ov x y + pathOverlap seg := by
            have heq : H₂ = (B ++ [x]) ++ (y :: A.reverse.map (rc comp)) := by
              simp [H₂, List.append_assoc]
            rw [heq, pathOverlap_append hBx_ne (List.cons_ne_nil y _),
              List.getLast_append_singleton, List.head_cons, hseg_po]
          dsimp only [H₂] at h2
          omega
        | cons q qs =>
          have hxq : ov x q ≤ ov x y :=
            hpair_le hxH₁ (by rw [hH₁_eq]; simp) (fun h ↦ hR_nx (by simp [h]))
          have h1 : pathOverlap H₁ =
              pathOverlap seg + ov (rc comp y) b₀ + pathOverlap (B ++ [x]) +
                ov x q + pathOverlap (q :: qs) := by
            have heq : H₁ = seg ++ ((B ++ [x]) ++ (q :: qs)) := by
              rw [hH₁_eq]; simp [seg, List.append_assoc]
            rw [heq,
              pathOverlap_append hseg_ne (List.append_ne_nil_of_left_ne_nil hBx_ne (q :: qs)),
              hseg_last, List.head_append_of_ne_nil hBx_ne,
              pathOverlap_append hBx_ne (List.cons_ne_nil q qs), List.getLast_append_singleton,
              List.head_cons]
            dsimp only [b₀]
            omega
          have h2 : pathOverlap H₂ =
              pathOverlap (B ++ [x]) + ov x y + pathOverlap seg +
                ov ((y :: A.reverse.map (rc comp)).getLast (List.cons_ne_nil y _)) q +
                pathOverlap (q :: qs) := by
            have heq : H₂ = (B ++ [x]) ++ ((y :: A.reverse.map (rc comp)) ++ (q :: qs)) := by
              simp [H₂, List.append_assoc]
            rw [heq, pathOverlap_append hBx_ne (List.append_ne_nil_of_left_ne_nil
                (List.cons_ne_nil y _) (q :: qs)),
              List.getLast_append_singleton, List.head_append_of_ne_nil (List.cons_ne_nil y _),
              List.head_cons, pathOverlap_append (List.cons_ne_nil y _) (List.cons_ne_nil q qs),
              hseg_po, List.head_cons]
            omega
          dsimp only [H₂] at h2
          omega
      · -- Case 3: `rc comp y ∈ R` (`x` before `rc y`). Write `R = M ++ rc y :: T`.
        -- Reverse-complement `seg = M ++ [rc y]` → `y :: M.reverse.map (rc comp)`.
        -- New path: `L ++ x :: y :: (M.reverse.map (rc comp) ++ T)`.
        obtain ⟨M, T, rfl⟩ := List.append_of_mem hrcyR
        let seg := M ++ [rc comp y]
        have hseg_ne : seg ≠ [] := List.append_ne_nil_of_right_ne_nil M (List.cons_ne_nil _ _)
        have hseg_rc : seg.reverse.map (rc comp) = y :: M.reverse.map (rc comp) := by
          simp [seg, rc_rc hcomp]
        let H₂ := L ++ x :: y :: (M.reverse.map (rc comp) ++ T)
        have hperm_cls : (H₂.map (rcClass comp)).Perm (H₁.map (rcClass comp)) := by
          have h1 : H₁ = (L ++ [x]) ++ seg ++ T := by rw [hH₁_eq]; simp [seg, List.append_assoc]
          have h2 : H₂ = (L ++ [x]) ++ (seg.reverse.map (rc comp)) ++ T := by
            simp [H₂, hseg_rc, List.append_assoc]
          rw [h1, h2]
          simp only [List.map_append]
          refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
          rw [List.map_map]
          have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
          rw [hfun, List.map_reverse]
          exact List.reverse_perm _
        have hH₂_len : H₂.length = S.card := by
          have hlen_eq := hperm_cls.length_eq
          simp only [List.length_map] at hlen_eq
          rw [hlen_eq, hH₁.length_eq]
        have hH₂ : IsOrientedSelection comp S H₂ := by
          refine ⟨hH₂_len, hperm_cls.nodup_iff.mpr hH₁.nodup_rcClass, fun w hw ↦ ?_⟩
          simp only [H₂, List.mem_append, List.mem_cons, List.mem_map] at hw
          rcases hw with hL | rfl | rfl | ⟨u, hu, rfl⟩ | hT
          · exact hH₁.mem_rcSet w (by rw [hH₁_eq]; simp [hL])
          · exact hx_mem
          · exact hy_mem
          · exact (rc_mem_rcSet_iff hcomp).mpr
              (hH₁.mem_rcSet u (by rw [hH₁_eq]; simp [List.mem_reverse.mp hu]))
          · exact hH₁.mem_rcSet w (by rw [hH₁_eq]; simp [hT])
        refine ⟨L, M.reverse.map (rc comp) ++ T, hH₂, ?_⟩
        have hLx_ne : L ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil x [])
        set q := seg.head hseg_ne
        have hseg_last : seg.getLast hseg_ne = rc comp y := by simp [seg]
        have hseg_rc_last : (y :: M.reverse.map (rc comp)).getLast (List.cons_ne_nil _ _) =
            rc comp q := by
          have h1 := congrArg List.getLast? hseg_rc
          rw [List.getLast?_map, List.getLast?_reverse,
            List.head?_eq_some_head hseg_ne,
            List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at h1
          simpa using h1.symm
        have hseg_po : pathOverlap (y :: M.reverse.map (rc comp)) = pathOverlap seg := by
          rw [← hseg_rc]; exact pathOverlap_reverse_rc hcomp seg
        have hq_in_R : q ∈ M ++ rc comp y :: T := by
          have hqm : q ∈ seg := List.head_mem hseg_ne
          simp only [seg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hqm ⊢
          tauto
        have hxq : ov x q ≤ ov x y :=
          hpair_le hxH₁ (by rw [hH₁_eq]; simp [hq_in_R]) (fun h ↦ hR_nx (h ▸ hq_in_R))
        cases T with
        | nil =>
          have h1 : pathOverlap H₁ =
              pathOverlap (L ++ [x]) + ov x q + pathOverlap seg := by
            have heq : H₁ = (L ++ [x]) ++ seg := by rw [hH₁_eq]; simp [seg, List.append_assoc]
            rw [heq, pathOverlap_append hLx_ne hseg_ne, List.getLast_append_singleton]
          have h2 : pathOverlap H₂ =
              pathOverlap (L ++ [x]) + ov x y + pathOverlap seg := by
            have heq : H₂ = (L ++ [x]) ++ (y :: M.reverse.map (rc comp)) := by
              simp [H₂, List.append_assoc]
            rw [heq, pathOverlap_append hLx_ne (List.cons_ne_nil y _),
              List.getLast_append_singleton, List.head_cons, hseg_po]
          dsimp only [H₂] at h2
          omega
        | cons r rs =>
          have hrcyr : ov (rc comp y) r ≤ ov x y := by
            have hne_yr : rc comp y ≠ r := by
              rw [hH₁_eq, List.nodup_append, List.nodup_cons, List.nodup_append,
                List.nodup_cons] at hH₁_nd
              intro heq
              exact hH₁_nd.2.1.2.2.1.1 (by simp [heq])
            exact hpair_le (by rw [hH₁_eq]; simp) (by rw [hH₁_eq]; simp) hne_yr
          have hrcm := rc_monge_ov hcomp hxq hrcyr
          have h1 : pathOverlap H₁ =
              pathOverlap (L ++ [x]) + ov x q + pathOverlap seg +
                ov (rc comp y) r + pathOverlap (r :: rs) := by
            have heq : H₁ = (L ++ [x]) ++ (seg ++ (r :: rs)) := by
              rw [hH₁_eq]; simp [seg, List.append_assoc]
            rw [heq,
              pathOverlap_append hLx_ne (List.append_ne_nil_of_left_ne_nil hseg_ne (r :: rs)),
              List.getLast_append_singleton, List.head_append_of_ne_nil hseg_ne,
              pathOverlap_append hseg_ne (List.cons_ne_nil r rs), hseg_last, List.head_cons]
            dsimp only [q]
            omega
          have h2 : pathOverlap H₂ =
              pathOverlap (L ++ [x]) + ov x y + pathOverlap seg +
                ov (rc comp q) r + pathOverlap (r :: rs) := by
            have heq : H₂ = (L ++ [x]) ++ ((y :: M.reverse.map (rc comp)) ++ (r :: rs)) := by
              simp [H₂, List.append_assoc]
            rw [heq, pathOverlap_append hLx_ne (List.append_ne_nil_of_left_ne_nil
                (List.cons_ne_nil y _) (r :: rs)),
              List.getLast_append_singleton, List.head_append_of_ne_nil (List.cons_ne_nil y _),
              List.head_cons, pathOverlap_append (List.cons_ne_nil y _) (List.cons_ne_nil r rs),
              hseg_rc_last, hseg_po, List.head_cons]
            omega
          dsimp only [H₂] at h2
          omega

/-! ### Algorithm 2 (`GREEDY-RC`) and Lemma 2 (Fici et al. 2016) -/

/-- Relational semantics of Algorithm 2 (`GREEDY-RC`, `main.tex` lines 253–267), capturing
every valid tie-breaking execution from input set `S` to output superstring `out`. -/
inductive IsGreedyRun (comp : α → α) : Finset (List α) → List α → Prop where
  | empty : IsGreedyRun comp ∅ []
  | singleton (s : List α) : IsGreedyRun comp {s} s
  | merge {S : Finset (List α)} {x y out : List α}
      (hcard : 1 < S.card)
      (hxy : (x, y) ∈ greedyPairs comp S)
      (hmax : ∀ p ∈ greedyPairs comp S, ov p.1 p.2 ≤ ov x y)
      (hrest : IsGreedyRun comp
        (insert (mergePair x y) ((S \ rcClass comp x) \ rcClass comp y)) out) :
      IsGreedyRun comp S out

/-- **Lemma 2 (Fici et al. 2016, `lm:GREEDY-RC 0.5 compression`, `main.tex` lines 297–299)**,
natural-number form: every run of `GREEDY-RC` on a valid instance `S` returns a valid superstring
`out` with `|out| ≤ ‖S‖` and `pathOverlap H ≤ 2 * (‖S‖ - |out|)` for every oriented selection `H`.
-/
theorem greedy_half_compression_aux {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {out : List α} (hS : IsValidInstance comp S)
    (hrun : IsGreedyRun comp S out) :
    IsSuperstringRC comp S out ∧
    out.length ≤ totalLen S ∧
    ∀ H : List (List α), IsOrientedSelection comp S H →
      pathOverlap H ≤ 2 * (totalLen S - out.length) := by
  induction hrun with
  | empty =>
    refine ⟨by rw [isSuperstringRC_iff]; intro _ h; exact absurd h (Finset.notMem_empty _),
      by simp [totalLen_eq], fun H hH ↦ ?_⟩
    have hlen : H.length = 0 := by simpa using hH.length_eq
    have hnil : H = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; simp
  | singleton s =>
    refine ⟨by
        rw [isSuperstringRC_iff]
        intro t ht
        rw [Finset.mem_singleton.mp ht]
        exact Or.inl List.infix_rfl,
      by simp [totalLen_eq], fun H hH ↦ ?_⟩
    have hlen : H.length = 1 := by simpa using hH.length_eq
    cases H with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs => simp at hlen
  | @merge S x y out hcard hxy hmax hrest ih =>
    have hx_mem : x ∈ rcSet comp S := (mem_greedyPairs_iff.mp hxy).1
    have hy_mem : y ∈ rcSet comp S := (mem_greedyPairs_iff.mp hxy).2.1
    have hne : x ≠ y := (mem_greedyPairs_iff.mp hxy).2.2.1
    have hrc_ne : rc comp x ≠ y := (mem_greedyPairs_iff.mp hxy).2.2.2
    have hmax_m : ∀ w ∈ rcSet comp S, w ∉ rcClass comp x → w ∉ rcClass comp y →
        ov x w ≤ ov x y ∧ ov (rc comp y) w ≤ ov x y := by
      intro w hw hwx hwy
      have hx_w : (x, w) ∈ greedyPairs comp S := by
        rw [mem_greedyPairs_iff]
        exact ⟨hx_mem, hw, fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inl h.symm)),
          fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inr h.symm))⟩
      have hry_w : (rc comp y, w) ∈ greedyPairs comp S := by
        rw [mem_greedyPairs_iff]
        refine ⟨(rc_mem_rcSet_iff hcomp).mpr hy_mem, hw,
          fun h ↦ hwy (mem_rcClass_iff.mpr (Or.inr h.symm)), fun h ↦ by
            dsimp only at h
            exact hwy (mem_rcClass_iff.mpr (Or.inl (by rw [← h, rc_rc hcomp])))⟩
      exact ⟨hmax _ hx_w, hmax _ hry_w⟩
    have hM := isValidInstance_merge hcomp hS hx_mem hy_mem hne hrc_ne hmax_m
    set z := mergePair x y
    set S' := insert z ((S \ rcClass comp x) \ rcClass comp y)
    obtain ⟨hsup', hlen', hcomp'⟩ := ih hM.1
    have htl : totalLen S' + ov x y = totalLen S := hM.2.2.1
    have hsup : IsSuperstringRC comp S out := by
      rw [isSuperstringRC_iff] at hsup' ⊢
      intro s hs
      by_cases hsx : s ∈ rcClass comp x
      · have hz_sup := hsup' z (Finset.mem_insert_self z _)
        rcases mem_rcClass_iff.mp hsx with hs_eq | hs_eq
        · rw [hs_eq]
          rcases hz_sup with h1 | h2
          · exact Or.inl ((left_isPrefix_mergePair x y).isInfix.trans h1)
          · exact Or.inr (((rc_isInfix_iff hcomp).mpr
              (left_isPrefix_mergePair x y).isInfix).trans h2)
        · rw [hs_eq]
          rcases hz_sup with h1 | h2
          · exact Or.inr (by
              rw [rc_rc hcomp]; exact (left_isPrefix_mergePair x y).isInfix.trans h1)
          · exact Or.inl (((rc_isInfix_iff hcomp).mpr
              (left_isPrefix_mergePair x y).isInfix).trans h2)
      · by_cases hsy : s ∈ rcClass comp y
        · have hz_sup := hsup' z (Finset.mem_insert_self z _)
          rcases mem_rcClass_iff.mp hsy with hs_eq | hs_eq
          · rw [hs_eq]
            rcases hz_sup with h1 | h2
            · exact Or.inl ((right_isSuffix_mergePair x y).isInfix.trans h1)
            · exact Or.inr (((rc_isInfix_iff hcomp).mpr
                (right_isSuffix_mergePair x y).isInfix).trans h2)
          · rw [hs_eq]
            rcases hz_sup with h1 | h2
            · exact Or.inr (by
                rw [rc_rc hcomp]; exact (right_isSuffix_mergePair x y).isInfix.trans h1)
            · exact Or.inl (((rc_isInfix_iff hcomp).mpr
                (right_isSuffix_mergePair x y).isInfix).trans h2)
        · exact hsup' s (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hs, hsx⟩, hsy⟩))
    refine ⟨hsup, by omega, fun H hH ↦ ?_⟩
    obtain ⟨pre, post, hH_adj, hov_adj⟩ :=
      exists_orientedSelection_adj_xy hcomp hS hxy hmax hH
    -- Contract `x :: y` to `z = mergePair x y` in `pre ++ x :: y :: post`.
    let H' := pre ++ z :: post
    have hperm_adj : (pre ++ x :: y :: post).Perm (x :: y :: (pre ++ post)) := by
      have hp1 : (pre ++ x :: (y :: post)).Perm (x :: (pre ++ y :: post)) := List.perm_middle
      have hp2 : (pre ++ y :: post).Perm (y :: (pre ++ post)) := List.perm_middle
      exact hp1.trans (hp2.cons x)
    have hperm_H' : H'.Perm (z :: (pre ++ post)) := List.perm_middle
    have hnd_adj := (hperm_adj.map (rcClass comp)).nodup_iff.mp hH_adj.nodup_rcClass
    rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd_adj
    have hprepost : ∀ w ∈ pre ++ post,
        w ∈ rcSet comp S ∧ w ∉ rcClass comp x ∧ w ∉ rcClass comp y := by
      intro w hw
      refine ⟨hH_adj.mem_rcSet w (hperm_adj.symm.subset (List.mem_cons_of_mem x
        (List.mem_cons_of_mem y hw))), fun hwx ↦ ?_, fun hwy ↦ ?_⟩
      · have hcls : rcClass comp w = rcClass comp x :=
          (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hwx)
        exact hnd_adj.1 (List.mem_cons_of_mem _ (hcls ▸ List.mem_map_of_mem hw))
      · have hcls : rcClass comp w = rcClass comp y :=
          (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hwy)
        exact hnd_adj.2.1 (hcls ▸ List.mem_map_of_mem hw)
    have hH'_sel : IsOrientedSelection comp S' H' := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (pre ++ x :: y :: post).length = H'.length + 1 := by simp [H']; omega
        have hcard' : S'.card + 1 = S.card := hM.2.1
        have hlen_adj := hH_adj.length_eq
        omega
      · rw [(hperm_H'.map (rcClass comp)).nodup_iff, List.map_cons, List.nodup_cons]
        refine ⟨fun hz_mem ↦ ?_, hnd_adj.2.2⟩
        rw [List.mem_map] at hz_mem
        obtain ⟨w, hw, hcls⟩ := hz_mem
        have hwp := hprepost w hw
        rcases (rcClass_eq_iff hcomp).mp hcls with rfl | rfl
        · exact hwp.2.1 (mem_rcClass_iff.mpr
            (Or.inl (hS.eq_of_infix hx_mem hwp.1 (left_isPrefix_mergePair x y).isInfix).symm))
        · have hrcy : rc comp y ∈ rcSet comp S := (rc_mem_rcSet_iff hcomp).mpr hy_mem
          have hinf : rc comp y <:+: rc comp z := by
            rw [rc_mergePair hcomp]; exact (left_isPrefix_mergePair _ _).isInfix
          exact hwp.2.2 (mem_rcClass_iff.mpr (Or.inr (hS.eq_of_infix hrcy hwp.1 hinf).symm))
      · intro w hw
        rw [hM.2.2.2, Finset.mem_union]
        rcases List.mem_cons.mp (hperm_H'.subset hw) with rfl | hw'
        · exact Or.inr (mem_rcClass_iff.mpr (Or.inl rfl))
        · have hwp := hprepost w hw'
          exact Or.inl (Finset.mem_sdiff.mpr ⟨hwp.1, fun hu ↦ by
            rcases Finset.mem_union.mp hu with hx' | hy'
            · exact hwp.2.1 hx'
            · exact hwp.2.2 hy'⟩)
    -- Relate `pathOverlap` before and after contracting `x :: y` to `z`.
    have hov_contract : pathOverlap (pre ++ x :: y :: post) = ov x y + pathOverlap H' := by
      have hpre_nx : ∀ w ∈ pre, ¬ x <:+: w := fun w hw hinf ↦
        let hp := hprepost w (List.mem_append_left post hw)
        hp.2.1 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hx_mem hp.1 hinf).symm))
      have hpost_ny : ∀ w ∈ post, ¬ y <:+: w := fun w hw hinf ↦
        let hp := hprepost w (List.mem_append_right pre hw)
        hp.2.2 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hy_mem hp.1 hinf).symm))
      have hml := mergeList_expand_mergePair hcomp pre post hpre_nx hpost_ny
      have h1 := mergeList_length_add_pathOverlap (pre ++ x :: y :: post)
      have h2 := mergeList_length_add_pathOverlap H'
      have hsum : ((pre ++ x :: y :: post).map List.length).sum =
          (H'.map List.length).sum + ov x y := by
        simp only [H', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        have hzlen : z.length + ov x y = x.length + y.length := mergePair_length_add_ov x y
        omega
      dsimp only [H', z] at h2 hsum ⊢
      rw [hml] at h1
      omega
    have hih_H' := hcomp' H' hH'_sel
    omega

/-- **Lemma 2 (Fici et al. 2016, `lm:GREEDY-RC 0.5 compression`, `main.tex` lines 297–299)**,
natural-number compression bound: `‖S‖ - OPT(S) ≤ 2 * (‖S‖ - |out|)`. -/
theorem greedy_half_compression_nat {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {out : List α} (hS : IsValidInstance comp S)
    (hrun : IsGreedyRun comp S out) :
    IsSuperstringRC comp S out ∧
    out.length ≤ totalLen S ∧
    totalLen S - optLen comp S ≤ 2 * (totalLen S - out.length) := by
  obtain ⟨hsup, hlen, hcomp_ov⟩ := greedy_half_compression_aux hcomp hS hrun
  refine ⟨hsup, hlen, ?_⟩
  obtain ⟨H, hH, hopt⟩ := exists_optimal_superstring_mergeList hcomp hS
  have h1 := mergeList_length_add_pathOverlap H
  have h2 := hH.sum_length hcomp hS
  have h3 := hcomp_ov H hH
  omega

/-- **Lemma 2 (Fici et al. 2016, `lm:GREEDY-RC 0.5 compression`, `main.tex` lines 297–299)**,
real-valued compression-ratio form (`δ = 1/2`):
`1/2 * (‖S‖ - OPT(S)) ≤ ‖S‖ - |out|`. -/
theorem greedy_half_compression {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {out : List α} (hS : IsValidInstance comp S)
    (hrun : IsGreedyRun comp S out) :
    IsSuperstringRC comp S out ∧
    (1 / 2 : ℝ) * ((totalLen S : ℝ) - (optLen comp S : ℝ)) ≤
      (totalLen S : ℝ) - (out.length : ℝ) := by
  obtain ⟨hsup, hlen, hnat⟩ := greedy_half_compression_nat hcomp hS hrun
  refine ⟨hsup, ?_⟩
  have hopt_le : optLen comp S ≤ totalLen S := optLen_le_totalLen comp S
  have hnat_r : ((totalLen S - optLen comp S : ℕ) : ℝ) ≤
      ((2 * (totalLen S - out.length) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast [Nat.cast_sub hopt_le, Nat.cast_sub hlen] at hnat_r
  linarith

/-- Concrete deterministic `GREEDY-RC` algorithm (Algorithm 2, `main.tex` lines 253–267). -/
noncomputable def greedyRC (comp : α → α) (S : Finset (List α)) : List α :=
  if 1 < S.card then
    if hne : (greedyPairs comp S).Nonempty then
      let p := Classical.choose (Finset.exists_max_image (greedyPairs comp S)
        (fun q ↦ ov q.1 q.2) hne)
      let S' := insert (mergePair p.1 p.2) ((S \ rcClass comp p.1) \ rcClass comp p.2)
      if _ : S'.card < S.card then
        greedyRC comp S'
      else []
    else []
  else if hne : S.Nonempty then
    Classical.choose hne
  else []
termination_by S.card
decreasing_by assumption

/-- Concrete `greedyRC` satisfies `IsGreedyRun` on every valid SCS-RC instance `S`. -/
theorem isGreedyRun_greedyRC {comp : α → α} (hcomp : Function.Involutive comp) :
    ∀ (S : Finset (List α)), IsValidInstance comp S → IsGreedyRun comp S (greedyRC comp S) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hS
    rw [greedyRC.eq_def]
    by_cases hgt : 1 < S.card
    · simp only [hgt, ↓reduceIte]
      have hne_P : (greedyPairs comp S).Nonempty := by
        obtain ⟨s₁, hs₁, s₂, hs₂, hne12⟩ := Finset.one_lt_card.mp hgt
        refine ⟨(s₁, s₂), mem_greedyPairs_iff.mpr ⟨mem_rcSet_of_mem hs₁, mem_rcSet_of_mem hs₂,
          hne12, fun hrc ↦ by
            dsimp only at hrc
            exact hne12 (by rw [← hrc]; exact hS.rcDisjoint s₁ hs₁ (hrc ▸ hs₂))⟩⟩
      simp only [hne_P, ↓reduceDIte]
      set hspec := Finset.exists_max_image (greedyPairs comp S) (fun q ↦ ov q.1 q.2) hne_P
      set p := Classical.choose hspec
      have hp_mem : p ∈ greedyPairs comp S := (Classical.choose_spec hspec).1
      have hp_max : ∀ q ∈ greedyPairs comp S, ov q.1 q.2 ≤ ov p.1 p.2 :=
        (Classical.choose_spec hspec).2
      have hx_mem : p.1 ∈ rcSet comp S := (mem_greedyPairs_iff.mp hp_mem).1
      have hy_mem : p.2 ∈ rcSet comp S := (mem_greedyPairs_iff.mp hp_mem).2.1
      have hne : p.1 ≠ p.2 := (mem_greedyPairs_iff.mp hp_mem).2.2.1
      have hrc_ne : rc comp p.1 ≠ p.2 := (mem_greedyPairs_iff.mp hp_mem).2.2.2
      have hmax_m : ∀ w ∈ rcSet comp S, w ∉ rcClass comp p.1 → w ∉ rcClass comp p.2 →
          ov p.1 w ≤ ov p.1 p.2 ∧ ov (rc comp p.2) w ≤ ov p.1 p.2 := by
        intro w hw hwx hwy
        have hx_w : (p.1, w) ∈ greedyPairs comp S := by
          rw [mem_greedyPairs_iff]
          exact ⟨hx_mem, hw, fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inl h.symm)),
            fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inr h.symm))⟩
        have hry_w : (rc comp p.2, w) ∈ greedyPairs comp S := by
          rw [mem_greedyPairs_iff]
          refine ⟨(rc_mem_rcSet_iff hcomp).mpr hy_mem, hw,
            fun h ↦ hwy (mem_rcClass_iff.mpr (Or.inr h.symm)), fun h ↦ by
              dsimp only at h
              exact hwy (mem_rcClass_iff.mpr (Or.inl (by rw [← h, rc_rc hcomp])))⟩
        exact ⟨hp_max _ hx_w, hp_max _ hry_w⟩
      have hM := isValidInstance_merge hcomp hS hx_mem hy_mem hne hrc_ne hmax_m
      set S' := insert (mergePair p.1 p.2) ((S \ rcClass comp p.1) \ rcClass comp p.2)
      have hlt : S'.card < S.card := by omega
      simp only [hlt, ↓reduceDIte]
      exact IsGreedyRun.merge hgt hp_mem hp_max (ih S'.card (by omega) S' rfl hM.1)
    · simp only [hgt, ↓reduceIte]
      by_cases hne : S.Nonempty
      · simp only [hne, ↓reduceDIte]
        have hcard1 : S.card = 1 := by
          have := Finset.Nonempty.card_pos hne
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hch : Classical.choose hne = a :=
          Finset.mem_singleton.mp (Classical.choose_spec hne)
        rw [hch]
        exact IsGreedyRun.singleton a
      · simp only [hne, ↓reduceDIte]
        have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hS0
        exact IsGreedyRun.empty

/-- **Lemma 2 (Fici et al. 2016, `lm:GREEDY-RC 0.5 compression`, `main.tex` lines 297–299)**:
`greedyRC` satisfies `IsCompressionApprox comp (greedyRC comp) (1 / 2)`. -/
theorem isCompressionApprox_greedyRC {comp : α → α} (hcomp : Function.Involutive comp) :
    IsCompressionApprox comp (greedyRC comp) (1 / 2) := by
  rw [isCompressionApprox_iff]
  intro S hS
  exact greedy_half_compression hcomp hS (isGreedyRun_greedyRC hcomp S hS)

/-! ### Algorithm 3 (`TGREEDY-RC`) -/

/-- Relational semantics of Algorithm 3 (`TGREEDY-RC`, `main.tex` lines 269–278):
1. Compute `T` using `MGREEDY-RC` on `S`;
2. Apply `GREEDY-RC` to `T`. -/
def IsTGreedyRun (comp : α → α) (S : Finset (List α)) (out : List α) : Prop :=
  ∃ T : Finset (List α), IsMGreedyRun comp S T ∧ IsGreedyRun comp T out

theorem isTGreedyRun_iff {comp : α → α} {S : Finset (List α)} {out : List α} :
    IsTGreedyRun comp S out ↔
      ∃ T : Finset (List α), IsMGreedyRun comp S T ∧ IsGreedyRun comp T out :=
  Iff.rfl

/-- Concrete `TGREEDY-RC` algorithm (Algorithm 3, `main.tex` lines 269–278). -/
noncomputable def tgreedyRC (comp : α → α) (S : Finset (List α)) : List α :=
  greedyRC comp (mgreedyRCSet comp S)

theorem tgreedyRC_eq (comp : α → α) (S : Finset (List α)) :
    tgreedyRC comp S = greedyRC comp (mgreedyRCSet comp S) := by
  unfold tgreedyRC; rfl

/-- Concrete `tgreedyRC` satisfies `IsTGreedyRun` on every valid SCS-RC instance `S`. -/
theorem isTGreedyRun_tgreedyRC {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S) :
    IsTGreedyRun comp S (tgreedyRC comp S) := by
  have hm := isMGreedyRun_mgreedyRCSet hcomp S hS
  obtain ⟨C, hC_opt, hT, _, _⟩ := mgreedy_creates_optimal_cycle_cover hcomp hS hm
  have hT_valid := (isValidInstance_and_totalLen_of_optimalCycleCover hcomp hS hC_opt).1
  rw [← hT] at hT_valid
  exact ⟨mgreedyRCSet comp S, hm, isGreedyRun_greedyRC hcomp (mgreedyRCSet comp S) hT_valid⟩

end

end Papers.arxiv_2601_15814
