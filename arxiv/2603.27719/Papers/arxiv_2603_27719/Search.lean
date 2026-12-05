module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Del Gaudio, Manos Chatzakis,
   Gayathiri Ravendirane, Botao Peng, Themis Palpanas, "DaiSy: A Library for Scalable Data
   Series Similarity Search", arXiv:2603.27719, https://arxiv.org/abs/2603.27719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27719.DataSeries
public import Papers.arxiv_2603_27719.DTW
public import Papers.arxiv_2603_27719.ISAX

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact Top-k Similarity Search, Lower-Bound Pruning, and Index-Tree Correctness

This module formalizes exact top-`k` similarity search (`main.tex:102, 146`), exhaustive
`Bruteforce` and lower-bounded `LbBruteforce` search (`main.tex:231–234`), hierarchical
index-tree pruned search (`main.tex:118, 209, 212–230`), end-to-end exactness instantiations
with iSAX (`L2` / `L2 Squared`) and `LB_Keogh` (band-constrained `DTW`), and the execution
environment algorithm selection rule (`main.tex:281–285`) of Del Gaudio et al.,
*DaiSy: A Library for Scalable Data Series Similarity Search* (`arXiv:2603.27719`).

## Main definitions

- `Papers.arxiv_2603_27719.IsExactTopK`: exact top-`k` similarity search specification
  (`main.tex:102, 146`).
- `Papers.arxiv_2603_27719.bruteforceTopK` and `Papers.arxiv_2603_27719.lbBruteforceTopK`:
  exhaustive and lower-bound-pruned top-`k` search (`main.tex:233–234`).
- `Papers.arxiv_2603_27719.IndexTree` and `Papers.arxiv_2603_27719.prunedTreeSearch`:
  hierarchical summary-indexed tree with subtree pruning against the current `BSF` threshold
  (`main.tex:209, 212–230`).
- `Papers.arxiv_2603_27719.ExecutionConfig`, `Papers.arxiv_2603_27719.DaisyBackend`, and
  `Papers.arxiv_2603_27719.selectAlgorithm`: DaiSy hardware dispatch tree (`main.tex:282–285`).

## Main results

- `isExactTopK_l2Dist_iff_l2Sq`: replacing `L2` with `L2 Squared` preserves exact top-`k`
  answers (`main.tex:148`).
- `bruteforceTopK_isExactTopK`: `Bruteforce` returns an exact top-`k` answer (`main.tex:233`).
- `lbBruteforceTopK_eq_bruteforceTopK` and `lbBruteforceTopK_isExactTopK`: for any admissible
  lower bound `lb ≤ d`, `LbBruteforce` returns the exact same top-`k` answer as `Bruteforce`
  (`main.tex:234`).
- `prunedTreeSearch_eq_bruteforceTopK` and `prunedTreeSearch_isExactTopK`: subtree pruning on
  any lower-bounded `IndexTree` preserves exact top-`k` answers (`main.tex:118, 209`).
- `isaxLbBruteforce_isExactTopK`, `isaxIndexTree_isExactTopK`, and
  `dtwLbBruteforce_isExactTopK`: end-to-end exactness instantiations for DaiSy's supported
  distance measures and iSAX summaries.
-/

public section

namespace Papers.arxiv_2603_27719

/-! ### Exact Top-k Similarity Search Specification (`main.tex:102, 146`) -/

/-- Exact top-`k` similarity search specification (`main.tex:102, 146`): `R` is a sorted list
of `min k C.length` elements drawn from `C` (preserving multiplicities) such that every
returned element is at least as close to query `q` as every unreturned element of `C`. -/
public def IsExactTopK {α : Type*} (d : α → α → ℝ) (q : α) (C : List α) (k : ℕ)
    (R : List α) : Prop :=
  R.length = min k C.length ∧
  R.Pairwise (fun x y ↦ d q x ≤ d q y) ∧
  ∃ rem : List α, (R ++ rem).Perm C ∧ ∀ x ∈ R, ∀ y ∈ rem, d q x ≤ d q y

/-- For `k = 1` on a nonempty collection `C`, an exact top-`1` answer returns a single element
`x ∈ C` that minimizes `d q` over all elements of `C` (`main.tex:102`). -/
public theorem isExactTopK_one_spec {α : Type*} {d : α → α → ℝ} {q : α} {C R : List α}
    (hC : C ≠ []) (h : IsExactTopK d q C 1 R) :
    ∃ x ∈ C, R = [x] ∧ ∀ y ∈ C, d q x ≤ d q y := by
  rcases h with ⟨hlen, _, rem, hperm, hcut⟩
  have hpos : 0 < C.length := List.length_pos_iff.mpr hC
  have hRlen : R.length = 1 := by
    rw [hlen]
    omega
  cases R with
  | nil => simp at hRlen
  | cons x xs =>
      cases xs with
      | nil =>
          have hxC : x ∈ C := hperm.subset (by simp)
          refine ⟨x, hxC, rfl, fun y hy ↦ ?_⟩
          have hy' : y ∈ [x] ++ rem := hperm.symm.subset hy
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hy'
          rcases hy' with rfl | hyrem
          · exact le_rfl
          · exact hcut x (List.mem_cons_self) y hyrem
      | cons _ _ => simp at hRlen

/-- Order-equivalent distance functions have identical exact top-`k` answer sets. -/
public theorem isExactTopK_iff_of_orderEquiv {α : Type*} {d₁ d₂ : α → α → ℝ} {q : α}
    (heq : ∀ x y : α, d₁ q x ≤ d₁ q y ↔ d₂ q x ≤ d₂ q y) (C : List α) (k : ℕ) (R : List α) :
    IsExactTopK d₁ q C k R ↔ IsExactTopK d₂ q C k R := by
  unfold IsExactTopK
  constructor
  · rintro ⟨hlen, hp, rem, hperm, hcut⟩
    exact ⟨hlen, hp.imp fun hab ↦ (heq _ _).mp hab, rem, hperm,
      fun x hx y hy ↦ (heq x y).mp (hcut x hx y hy)⟩
  · rintro ⟨hlen, hp, rem, hperm, hcut⟩
    exact ⟨hlen, hp.imp fun hab ↦ (heq _ _).mpr hab, rem, hperm,
      fun x hx y hy ↦ (heq x y).mpr (hcut x hx y hy)⟩

/-- Exact top-`k` equivalence of `L2` and `L2 Squared` (`main.tex:148`): optimizing `l2Sq`
yields exact top-`k` similarity search results for Euclidean distance `l2Dist`. -/
public theorem isExactTopK_l2Dist_iff_l2Sq {n : ℕ} (q : DataSeries n) (C : List (DataSeries n))
    (k : ℕ) (R : List (DataSeries n)) :
    IsExactTopK l2Dist q C k R ↔ IsExactTopK l2Sq q C k R := by
  refine isExactTopK_iff_of_orderEquiv (fun x y ↦ ?_) C k R
  rw [l2Dist_symm q x, l2Dist_symm q y, l2Sq_symm q x, l2Sq_symm q y]
  exact l2Dist_le_iff_l2Sq_le x y q

/-! ### Sorted Top-k Buffer, `Bruteforce`, and `LbBruteforce` (`main.tex:231–234`) -/

/-- Insert `x` into a list `L` keeping elements ordered non-decreasingly by `d q`. -/
public noncomputable def insertSorted {α : Type*} (d : α → α → ℝ) (q : α) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys => by
      classical
      exact if d q x < d q y then x :: y :: ys else y :: insertSorted d q x ys

/-- Update a top-`k` candidate buffer `R` by inserting `x` in sorted order and truncating to
length `k`. -/
public noncomputable def updateTopK {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ)
    (R : List α) (x : α) : List α :=
  (insertSorted d q x R).take k

/-- Best-so-far (`BSF`) distance threshold of a top-`k` candidate buffer `R`: returns
`some (d q last)` once `R` holds `k` candidates (`R.length = k` and `R ≠ []`), and `none`
(`+∞`) otherwise. -/
public def bsfThreshold {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ) (R : List α) : Option ℝ :=
  if h : R.length = k ∧ R ≠ [] then
    some (d q (R.getLast h.2))
  else
    none

private theorem insertSorted_split {α : Type*} (d : α → α → ℝ) (q : α) (x : α) :
    ∀ L : List α, ∃ pre suf : List α, insertSorted d q x L = pre ++ [x] ++ suf ∧ pre ++ suf = L
  | [] => ⟨[], [], rfl, rfl⟩
  | y :: ys => by
      classical
      unfold insertSorted
      split_ifs with hlt
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · rcases insertSorted_split d q x ys with ⟨pre, suf, hins, happ⟩
        refine ⟨y :: pre, suf, ?_, ?_⟩
        · simp [hins]
        · simp [happ]

private theorem insertSorted_length {α : Type*} (d : α → α → ℝ) (q : α) (x : α) (L : List α) :
    (insertSorted d q x L).length = L.length + 1 := by
  rcases insertSorted_split d q x L with ⟨pre, suf, hins, happ⟩
  rw [hins, ← happ]
  simp only [List.length_append, List.length_singleton]
  omega

private theorem insertSorted_perm {α : Type*} (d : α → α → ℝ) (q : α) (x : α) (L : List α) :
    (insertSorted d q x L).Perm (x :: L) := by
  rcases insertSorted_split d q x L with ⟨pre, suf, hins, happ⟩
  rw [hins, ← happ]
  have h1 : (pre ++ [x] ++ suf).Perm (x :: (pre ++ suf)) := by
    rw [List.append_assoc]
    exact List.perm_middle
  exact h1

private theorem insertSorted_mem_iff {α : Type*} (d : α → α → ℝ) (q : α) (x : α) (L : List α)
    (a : α) : a ∈ insertSorted d q x L ↔ a = x ∨ a ∈ L := by
  rw [(insertSorted_perm d q x L).mem_iff, List.mem_cons]

private theorem insertSorted_pairwise {α : Type*} (d : α → α → ℝ) (q : α) (x : α) :
    ∀ {L : List α}, L.Pairwise (fun a b ↦ d q a ≤ d q b) →
      (insertSorted d q x L).Pairwise (fun a b ↦ d q a ≤ d q b)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hpw => by
      classical
      unfold insertSorted
      split_ifs with hlt
      · refine List.Pairwise.cons ?_ hpw
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact le_of_lt hlt
        · exact le_trans (le_of_lt hlt) (List.rel_of_pairwise_cons hpw hzys)
      · have hpw_ys : ys.Pairwise (fun a b ↦ d q a ≤ d q b) := (List.pairwise_cons.mp hpw).2
        refine List.Pairwise.cons ?_ (insertSorted_pairwise d q x hpw_ys)
        intro z hz
        rcases (insertSorted_mem_iff d q x ys z).mp hz with rfl | hzys
        · exact le_of_not_gt hlt
        · exact List.rel_of_pairwise_cons hpw hzys

private theorem insertSorted_eq_append_of_le {α : Type*} (d : α → α → ℝ) (q : α) (x : α) :
    ∀ {L : List α}, (∀ y ∈ L, d q y ≤ d q x) → insertSorted d q x L = L ++ [x]
  | [], _ => rfl
  | y :: ys, hle => by
      classical
      unfold insertSorted
      have hnot : ¬ (d q x < d q y) := not_lt_of_ge (hle y List.mem_cons_self)
      simp only [hnot, ↓reduceIte]
      rw [insertSorted_eq_append_of_le d q x (fun z hz ↦ hle z (List.mem_cons_of_mem y hz))]
      rfl

private theorem pairwise_le_getLast {α : Type*} {d : α → α → ℝ} {q : α} :
    ∀ {L : List α}, L.Pairwise (fun a b ↦ d q a ≤ d q b) → (hne : L ≠ []) → {y : α} →
      y ∈ L → d q y ≤ d q (L.getLast hne)
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, y, hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      simp
  | a :: b :: rest, hpw, _, y, hy => by
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      rw [List.getLast_cons hne']
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact List.rel_of_pairwise_cons hpw (List.getLast_mem hne')
      · exact pairwise_le_getLast (List.pairwise_cons.mp hpw).2 hne' hy'

private theorem updateTopK_eq_self_of_bsf_lt {α : Type*} {d : α → α → ℝ} {q : α} {k : ℕ}
    {R : List α} {x : α} {bsf : ℝ}
    (hpw : R.Pairwise (fun a b ↦ d q a ≤ d q b))
    (hbsf : bsfThreshold d q k R = some bsf)
    (hlt : bsf < d q x) :
    updateTopK d q k R x = R := by
  unfold bsfThreshold at hbsf
  split_ifs at hbsf with hcond
  cases hbsf
  rcases hcond with ⟨hlen, hne⟩
  have hle : ∀ y ∈ R, d q y ≤ d q x := fun y hy ↦
    le_of_lt (lt_of_le_of_lt (pairwise_le_getLast hpw hne hy) hlt)
  unfold updateTopK
  rw [insertSorted_eq_append_of_le d q x hle, ← hlen, List.take_left]

private theorem updateTopK_pairwise {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ)
    {R : List α} (hpw : R.Pairwise (fun a b ↦ d q a ≤ d q b)) (x : α) :
    (updateTopK d q k R x).Pairwise (fun a b ↦ d q a ≤ d q b) :=
  (insertSorted_pairwise d q x hpw).take

private theorem updateTopK_isExactTopK {α : Type*} {d : α → α → ℝ} {q : α} {C R : List α}
    {k : ℕ} (h : IsExactTopK d q C k R) (x : α) :
    IsExactTopK d q (x :: C) k (updateTopK d q k R x) := by
  rcases h with ⟨hlen, hpw, rem, hperm, hcut⟩
  set S := insertSorted d q x R
  have hSlen : S.length = R.length + 1 := insertSorted_length d q x R
  have hSpw : S.Pairwise (fun a b ↦ d q a ≤ d q b) := insertSorted_pairwise d q x hpw
  have hSperm : S.Perm (x :: R) := insertSorted_perm d q x R
  refine ⟨?_, hSpw.take, S.drop k ++ rem, ?_, ?_⟩
  · unfold updateTopK
    rw [List.length_take, hSlen, hlen]
    simp only [List.length_cons]
    omega
  · unfold updateTopK
    rw [← List.append_assoc, List.take_append_drop]
    have h1 : (S ++ rem).Perm ((x :: R) ++ rem) := hSperm.append_right rem
    have h2 : ((x :: R) ++ rem).Perm (x :: C) := by
      simpa using List.Perm.cons x hperm
    exact h1.trans h2
  · intro a ha b hb
    unfold updateTopK at ha
    rcases List.mem_append.mp hb with hb_drop | hb_rem
    · have hsplit : (S.take k ++ S.drop k).Pairwise (fun u v ↦ d q u ≤ d q v) := by
        rwa [List.take_append_drop]
      exact (List.pairwise_append.mp hsplit).2.2 a ha b hb_drop
    · by_cases haR : a ∈ R
      · exact hcut a haR b hb_rem
      · rcases insertSorted_split d q x R with ⟨pre, suf, hSsplit, hRsplit⟩
        have hrem_pos : 0 < rem.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hb_rem)
        have hRltC : R.length < C.length := by
          have hclen : R.length + rem.length = C.length := by
            rw [← List.length_append]
            exact hperm.length_eq
          omega
        have hRk : R.length = k := by omega
        have hkltS : k < S.length := by omega
        have hdrop_ne : S.drop k ≠ [] := by
          intro hnil
          have : S.length ≤ k := List.drop_eq_nil_iff.mp hnil
          omega
        let z := (S.drop k).head hdrop_ne
        have hz_drop : z ∈ S.drop k := List.head_mem hdrop_ne
        have haz : d q a ≤ d q z := by
          have hsplit : (S.take k ++ S.drop k).Pairwise (fun u v ↦ d q u ≤ d q v) := by
            rwa [List.take_append_drop]
          exact (List.pairwise_append.mp hsplit).2.2 a ha z hz_drop
        have hpre_lt_k : pre.length < k := by
          by_contra hge
          have hkle : k ≤ pre.length := Nat.le_of_not_lt hge
          have htake_eq : S.take k = pre.take k := by
            dsimp only [S]
            rw [hSsplit, List.append_assoc, List.take_append_of_le_length hkle]
          rw [htake_eq] at ha
          have hapre : a ∈ pre := List.mem_of_mem_take ha
          have haR' : a ∈ R := by
            rw [← hRsplit]
            exact List.mem_append_left suf hapre
          exact haR haR'
        have hz_suf : z ∈ suf := by
          have hdrop_eq : S.drop k = suf.drop (k - (pre.length + 1)) := by
            dsimp only [S]
            rw [hSsplit]
            have hlen1 : (pre ++ [x]).length = pre.length + 1 := by simp
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen1]
          rw [hdrop_eq] at hz_drop
          exact List.mem_of_mem_drop hz_drop
        have hzR : z ∈ R := by
          rw [← hRsplit]
          exact List.mem_append_right pre hz_suf
        exact le_trans haz (hcut z hzR b hb_rem)

/-- Buffer-passing `Bruteforce` fold over a collection `C`. -/
public noncomputable def bruteforceFold {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ)
    (R C : List α) : List α :=
  C.foldl (updateTopK d q k) R

/-- Exhaustive `Bruteforce` top-`k` similarity search (`main.tex:233`). -/
public noncomputable def bruteforceTopK {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ)
    (C : List α) : List α :=
  bruteforceFold d q k [] C

/-- Single lower-bound-pruned scan step (`main.tex:234`): skips evaluating `d q x` whenever the
lower bound `lb q x` strictly exceeds the current `BSF` threshold. -/
public noncomputable def lbStep {α : Type*} (d lb : α → α → ℝ) (q : α) (k : ℕ)
    (R : List α) (x : α) : List α := by
  classical
  exact match bsfThreshold d q k R with
    | some bsf => if bsf < lb q x then R else updateTopK d q k R x
    | none => updateTopK d q k R x

/-- Buffer-passing `LbBruteforce` fold over a collection `C`. -/
public noncomputable def lbBruteforceFold {α : Type*} (d lb : α → α → ℝ) (q : α) (k : ℕ)
    (R C : List α) : List α :=
  C.foldl (lbStep d lb q k) R

/-- Lower-bound-pruned exhaustive search `LbBruteforce` (`main.tex:234`). -/
public noncomputable def lbBruteforceTopK {α : Type*} (d lb : α → α → ℝ) (q : α) (k : ℕ)
    (C : List α) : List α :=
  lbBruteforceFold d lb q k [] C

private theorem bruteforceFold_pairwise {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ) :
    ∀ (C R : List α), R.Pairwise (fun a b ↦ d q a ≤ d q b) →
      (bruteforceFold d q k R C).Pairwise (fun a b ↦ d q a ≤ d q b)
  | [], _, hpw => hpw
  | x :: xs, R, hpw =>
      bruteforceFold_pairwise d q k xs (updateTopK d q k R x) (updateTopK_pairwise d q k hpw x)

private theorem bruteforceFold_isExactTopK {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ) :
    ∀ (C₁ C₂ R : List α), IsExactTopK d q C₁ k R →
      IsExactTopK d q (C₂ ++ C₁) k (bruteforceFold d q k R C₂)
  | C₁, [], R, h => h
  | C₁, x :: xs, R, h => by
      have h1 : IsExactTopK d q (x :: C₁) k (updateTopK d q k R x) :=
        updateTopK_isExactTopK h x
      have h2 : IsExactTopK d q (xs ++ (x :: C₁)) k
          (bruteforceFold d q k (updateTopK d q k R x) xs) :=
        bruteforceFold_isExactTopK d q k (x :: C₁) xs (updateTopK d q k R x) h1
      rcases h2 with ⟨hlen, hpw, rem, hperm, hcut⟩
      refine ⟨?_, hpw, rem, ?_, hcut⟩
      · change (bruteforceFold d q k (updateTopK d q k R x) xs).length = _
        rw [hlen]
        simp only [List.length_append, List.length_cons]
        omega
      · have hcomm : (xs ++ x :: C₁).Perm ((x :: xs) ++ C₁) := by
          exact List.perm_middle
        exact hperm.trans hcomm

/-- Exactness of `Bruteforce` (`main.tex:233`): `bruteforceTopK` always returns an exact
top-`k` similarity search answer. -/
public theorem bruteforceTopK_isExactTopK {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ)
    (C : List α) :
    IsExactTopK d q C k (bruteforceTopK d q k C) := by
  have hnil : IsExactTopK d q [] k [] := ⟨by simp, List.Pairwise.nil, [], by simp, by simp⟩
  simpa [bruteforceTopK] using bruteforceFold_isExactTopK d q k [] C [] hnil

private theorem lbStep_eq_updateTopK {α : Type*} {d lb : α → α → ℝ} {q : α} {k : ℕ}
    {R : List α} {x : α} (hpw : R.Pairwise (fun a b ↦ d q a ≤ d q b))
    (hlb : lb q x ≤ d q x) :
    lbStep d lb q k R x = updateTopK d q k R x := by
  classical
  unfold lbStep
  cases hbsf : bsfThreshold d q k R with
  | none => rfl
  | some bsf =>
      simp only
      split_ifs with hgt
      · exact (updateTopK_eq_self_of_bsf_lt hpw hbsf (lt_of_lt_of_le hgt hlb)).symm
      · rfl

private theorem lbBruteforceFold_eq_bruteforceFold {α : Type*} {d lb : α → α → ℝ} {q : α}
    {k : ℕ} :
    ∀ (C R : List α), R.Pairwise (fun a b ↦ d q a ≤ d q b) →
      (∀ x ∈ C, lb q x ≤ d q x) →
      lbBruteforceFold d lb q k R C = bruteforceFold d q k R C
  | [], _, _, _ => rfl
  | x :: xs, R, hpw, hlb => by
      unfold lbBruteforceFold bruteforceFold
      simp only [List.foldl_cons]
      rw [lbStep_eq_updateTopK hpw (hlb x List.mem_cons_self)]
      exact lbBruteforceFold_eq_bruteforceFold xs (updateTopK d q k R x)
        (updateTopK_pairwise d q k hpw x) (fun y hy ↦ hlb y (List.mem_cons_of_mem x hy))

/-- Exact Equivalence of `LbBruteforce` and `Bruteforce` (`main.tex:234`): for any admissible
lower bound `lb ≤ d`, lower-bound pruning produces the exact same top-`k` result as exhaustive
`Bruteforce`. -/
public theorem lbBruteforceTopK_eq_bruteforceTopK {α : Type*} {d lb : α → α → ℝ} {q : α}
    (k : ℕ) {C : List α} (hlb : ∀ x ∈ C, lb q x ≤ d q x) :
    lbBruteforceTopK d lb q k C = bruteforceTopK d q k C :=
  lbBruteforceFold_eq_bruteforceFold C [] List.Pairwise.nil hlb

/-- Exactness of `LbBruteforce` (`main.tex:234`): for any admissible lower bound `lb ≤ d`,
`lbBruteforceTopK` returns an exact top-`k` similarity search answer. -/
public theorem lbBruteforceTopK_isExactTopK {α : Type*} {d lb : α → α → ℝ} {q : α}
    (k : ℕ) {C : List α} (hlb : ∀ x ∈ C, lb q x ≤ d q x) :
    IsExactTopK d q C k (lbBruteforceTopK d lb q k C) := by
  rw [lbBruteforceTopK_eq_bruteforceTopK k hlb]
  exact bruteforceTopK_isExactTopK d q k C

/-! ### Hierarchical Index Tree and Pruned Tree Search (`main.tex:118, 209, 212–230`) -/

/-- Hierarchical summary-indexed search tree (`main.tex:212–217`), modeling the index layer
service shared by DaiSy's iSAX-based exact search engines (`ParIS+`, `MESSI`, `SING`,
`Odyssey`). Each node stores a summary of type `σ` covering all items in its subtree. -/
public inductive IndexTree (α σ : Type*) where
  /-- Leaf bucket storing a node summary and its raw data series. -/
  | leaf (summary : σ) (items : List α)
  /-- Internal node storing a node summary and its child subtrees. -/
  | node (summary : σ) (children : List (IndexTree α σ))

/-- Summary stored at the root of an `IndexTree`. -/
public def IndexTree.summary {α σ : Type*} : IndexTree α σ → σ
  | .leaf s _ => s
  | .node s _ => s

mutual
  /-- Flatten all data series stored in the leaves of an `IndexTree`. -/
  public def IndexTree.toList {α σ : Type*} : IndexTree α σ → List α
    | .leaf _ items => items
    | .node _ children => IndexTree.toListChildren children

  /-- Flatten a list of child subtrees. -/
  public def IndexTree.toListChildren {α σ : Type*} : List (IndexTree α σ) → List α
    | [] => []
    | t :: ts => t.toList ++ IndexTree.toListChildren ts
end

/-- Flattening a leaf node yields its stored item list. -/
@[simp] public theorem IndexTree.toList_leaf {α σ : Type*} (s : σ) (items : List α) :
    (IndexTree.leaf s items).toList = items := by
  rfl

/-- Flattening an internal node yields the concatenation of its children's lists. -/
@[simp] public theorem IndexTree.toList_node {α σ : Type*} (s : σ)
    (children : List (IndexTree α σ)) :
    (IndexTree.node s children).toList = IndexTree.toListChildren children := by
  rfl

/-- Flattening an empty child list yields the empty list. -/
@[simp] public theorem IndexTree.toListChildren_nil {α σ : Type*} :
    IndexTree.toListChildren ([] : List (IndexTree α σ)) = [] := by
  rfl

/-- Flattening a nonempty child list prepends the head subtree's items. -/
@[simp] public theorem IndexTree.toListChildren_cons {α σ : Type*}
    (t : IndexTree α σ) (ts : List (IndexTree α σ)) :
    IndexTree.toListChildren (t :: ts) = t.toList ++ IndexTree.toListChildren ts := by
  rfl

mutual
  /-- Admissibility invariant for an `IndexTree`: at every node and leaf, `nodeLB q summary`
  lower-bounds the true distance `d q x` to every series `x` in its subtree (`main.tex:209`). -/
  public def IndexTree.HasValidLowerBound {α σ : Type*} (d : α → α → ℝ)
      (nodeLB : α → σ → ℝ) (q : α) : IndexTree α σ → Prop
    | .leaf s items => ∀ x ∈ items, nodeLB q s ≤ d q x
    | .node s children =>
        (∀ x ∈ IndexTree.toListChildren children, nodeLB q s ≤ d q x) ∧
        IndexTree.HasValidLowerBoundChildren d nodeLB q children

  /-- Admissibility invariant lifted to lists of child subtrees. -/
  public def IndexTree.HasValidLowerBoundChildren {α σ : Type*} (d : α → α → ℝ)
      (nodeLB : α → σ → ℝ) (q : α) : List (IndexTree α σ) → Prop
    | [] => True
    | t :: ts =>
        t.HasValidLowerBound d nodeLB q ∧
        IndexTree.HasValidLowerBoundChildren d nodeLB q ts
end

mutual
  /-- Buffer-passing index-guided search with subtree pruning (`main.tex:209, 226–230`):
  whenever `bsf < nodeLB q t.summary`, the entire subtree `t` is pruned without inspecting
  any descendant nodes or raw leaf series. -/
  public noncomputable def prunedTreeFold {α σ : Type*} (d : α → α → ℝ)
      (nodeLB : α → σ → ℝ) (q : α) (k : ℕ) (R : List α) : IndexTree α σ → List α
    | .leaf s items => by
        classical
        exact match bsfThreshold d q k R with
          | some bsf => if bsf < nodeLB q s then R else bruteforceFold d q k R items
          | none => bruteforceFold d q k R items
    | .node s children => by
        classical
        exact match bsfThreshold d q k R with
          | some bsf =>
              if bsf < nodeLB q s then R else prunedTreeFoldChildren d nodeLB q k R children
          | none => prunedTreeFoldChildren d nodeLB q k R children

  /-- Fold `prunedTreeFold` left-to-right across child subtrees. -/
  public noncomputable def prunedTreeFoldChildren {α σ : Type*} (d : α → α → ℝ)
      (nodeLB : α → σ → ℝ) (q : α) (k : ℕ) (R : List α) : List (IndexTree α σ) → List α
    | [] => R
    | t :: ts =>
        prunedTreeFoldChildren d nodeLB q k (prunedTreeFold d nodeLB q k R t) ts
end

/-- Top-`k` index-guided pruned tree search starting from an empty buffer. -/
public noncomputable def prunedTreeSearch {α σ : Type*} (d : α → α → ℝ)
    (nodeLB : α → σ → ℝ) (q : α) (k : ℕ) (t : IndexTree α σ) : List α :=
  prunedTreeFold d nodeLB q k [] t

private theorem bruteforceFold_eq_self_of_bsf_lt {α : Type*} {d : α → α → ℝ} {q : α} {k : ℕ} :
    ∀ (C : List α) {R : List α} {bsf : ℝ},
      R.Pairwise (fun a b ↦ d q a ≤ d q b) →
      bsfThreshold d q k R = some bsf →
      (∀ x ∈ C, bsf < d q x) →
      bruteforceFold d q k R C = R
  | [], _, _, _, _, _ => rfl
  | x :: xs, R, bsf, hpw, hbsf, hlt => by
      unfold bruteforceFold
      simp only [List.foldl_cons]
      rw [updateTopK_eq_self_of_bsf_lt hpw hbsf (hlt x List.mem_cons_self)]
      exact bruteforceFold_eq_self_of_bsf_lt xs hpw hbsf
        (fun y hy ↦ hlt y (List.mem_cons_of_mem x hy))

private theorem bruteforceFold_append {α : Type*} (d : α → α → ℝ) (q : α) (k : ℕ)
    (R C₁ C₂ : List α) :
    bruteforceFold d q k R (C₁ ++ C₂) =
      bruteforceFold d q k (bruteforceFold d q k R C₁) C₂ := by
  unfold bruteforceFold
  exact List.foldl_append

mutual
  private theorem prunedTreeFold_eq_bruteforceFold {α σ : Type*} {d : α → α → ℝ}
      {nodeLB : α → σ → ℝ} {q : α} {k : ℕ} :
      ∀ (t : IndexTree α σ) (R : List α),
        R.Pairwise (fun a b ↦ d q a ≤ d q b) →
        t.HasValidLowerBound d nodeLB q →
        prunedTreeFold d nodeLB q k R t = bruteforceFold d q k R t.toList
    | .leaf s items, R, hpw, hvalid => by
        classical
        unfold prunedTreeFold IndexTree.toList
        cases hbsf : bsfThreshold d q k R with
        | none => rfl
        | some bsf =>
            simp only
            split_ifs with hgt
            · exact (bruteforceFold_eq_self_of_bsf_lt items hpw hbsf
                (fun x hx ↦ lt_of_lt_of_le hgt (hvalid x hx))).symm
            · rfl
    | .node s children, R, hpw, hvalid => by
        classical
        rcases hvalid with ⟨hroot, hch⟩
        unfold prunedTreeFold IndexTree.toList
        cases hbsf : bsfThreshold d q k R with
        | none =>
            exact prunedTreeFoldChildren_eq_bruteforceFold children R hpw hch
        | some bsf =>
            simp only
            split_ifs with hgt
            · exact (bruteforceFold_eq_self_of_bsf_lt (IndexTree.toListChildren children) hpw hbsf
                (fun x hx ↦ lt_of_lt_of_le hgt (hroot x hx))).symm
            · exact prunedTreeFoldChildren_eq_bruteforceFold children R hpw hch

  private theorem prunedTreeFoldChildren_eq_bruteforceFold {α σ : Type*} {d : α → α → ℝ}
      {nodeLB : α → σ → ℝ} {q : α} {k : ℕ} :
      ∀ (ts : List (IndexTree α σ)) (R : List α),
        R.Pairwise (fun a b ↦ d q a ≤ d q b) →
        IndexTree.HasValidLowerBoundChildren d nodeLB q ts →
        prunedTreeFoldChildren d nodeLB q k R ts =
          bruteforceFold d q k R (IndexTree.toListChildren ts)
    | [], _, _, _ => rfl
    | t :: ts, R, hpw, ⟨ht, hts⟩ => by
        unfold prunedTreeFoldChildren IndexTree.toListChildren
        rw [prunedTreeFold_eq_bruteforceFold t R hpw ht,
          prunedTreeFoldChildren_eq_bruteforceFold ts (bruteforceFold d q k R t.toList)
            (bruteforceFold_pairwise d q k t.toList R hpw) hts,
          bruteforceFold_append]
end

/-- Exact Equivalence of Pruned Tree Search and `Bruteforce` (`main.tex:118, 209`): for any
lower-bounded index tree `t`, subtree pruning produces the exact same result as exhaustive
`Bruteforce` over all leaf series `t.toList`. -/
public theorem prunedTreeSearch_eq_bruteforceTopK {α σ : Type*} {d : α → α → ℝ}
    {nodeLB : α → σ → ℝ} {q : α} (k : ℕ) {t : IndexTree α σ}
    (hvalid : t.HasValidLowerBound d nodeLB q) :
    prunedTreeSearch d nodeLB q k t = bruteforceTopK d q k t.toList :=
  prunedTreeFold_eq_bruteforceFold t [] List.Pairwise.nil hvalid

/-- Exactness of Hierarchical Pruned Tree Search (`main.tex:118, 209, 212–230`): any
index-guided search using valid subtree lower bounds returns an exact top-`k` answer. -/
public theorem prunedTreeSearch_isExactTopK {α σ : Type*} {d : α → α → ℝ}
    {nodeLB : α → σ → ℝ} {q : α} (k : ℕ) {t : IndexTree α σ}
    (hvalid : t.HasValidLowerBound d nodeLB q) :
    IsExactTopK d q t.toList k (prunedTreeSearch d nodeLB q k t) := by
  rw [prunedTreeSearch_eq_bruteforceTopK k hvalid]
  exact bruteforceTopK_isExactTopK d q k t.toList

/-! ### End-to-End Exactness Instantiations (iSAX + L2 and LB_Keogh + DTW) -/

/-- End-to-end exactness of iSAX-pruned `LbBruteforce` for Euclidean `L2` similarity search
(`main.tex:148, 234`). -/
public theorem isaxLbBruteforce_isExactTopK {w s : ℕ} (cards : Fin w → ℕ)
    (bps : (j : Fin w) → Breakpoints (cards j)) (q : DataSeries (w * s)) (k : ℕ)
    (C : List (DataSeries (w * s))) :
    IsExactTopK l2Dist q C k
      (lbBruteforceTopK l2Sq (fun Q T ↦ isaxQueryDistSq s (paa Q) (isaxEncode cards bps T))
        q k C) := by
  rw [isExactTopK_l2Dist_iff_l2Sq]
  exact lbBruteforceTopK_isExactTopK k (fun T _ ↦ isaxQueryDistSq_encode_le_l2Sq cards bps q T)

mutual
  /-- Structural containment invariant for an iSAX index tree: every data series stored in a
  node's subtree is summarized by that node's `ISAXWord` (`main.tex:144, 212`). -/
  public def IsISAXIndexTree {w s : ℕ} :
      IndexTree (DataSeries (w * s)) (ISAXWord w) → Prop
    | .leaf word items => ∀ x ∈ items, word.ContainsSeries x
    | .node word children =>
        (∀ x ∈ IndexTree.toListChildren children, word.ContainsSeries x) ∧
        IsISAXIndexTreeChildren children

  /-- Structural iSAX containment invariant lifted to lists of child subtrees. -/
  public def IsISAXIndexTreeChildren {w s : ℕ} :
      List (IndexTree (DataSeries (w * s)) (ISAXWord w)) → Prop
    | [] => True
    | t :: ts => IsISAXIndexTree t ∧ IsISAXIndexTreeChildren ts
end

/-- Leaf constructor rule for `IsISAXIndexTree`. -/
public theorem isISAXIndexTree_leaf {w s : ℕ} (word : ISAXWord w)
    (items : List (DataSeries (w * s)))
    (h : ∀ x ∈ items, word.ContainsSeries x) :
    IsISAXIndexTree (IndexTree.leaf word items) := by
  exact h

/-- Internal node constructor rule for `IsISAXIndexTree`. -/
public theorem isISAXIndexTree_node {w s : ℕ} (word : ISAXWord w)
    (children : List (IndexTree (DataSeries (w * s)) (ISAXWord w)))
    (hroot : ∀ x ∈ IndexTree.toListChildren children, word.ContainsSeries x)
    (hch : IsISAXIndexTreeChildren children) :
    IsISAXIndexTree (IndexTree.node word children) := by
  exact ⟨hroot, hch⟩

/-- Empty child list satisfies `IsISAXIndexTreeChildren`. -/
public theorem isISAXIndexTreeChildren_nil {w s : ℕ} :
    IsISAXIndexTreeChildren (w := w) (s := s) [] := by
  trivial

/-- Cons constructor rule for `IsISAXIndexTreeChildren`. -/
public theorem isISAXIndexTreeChildren_cons {w s : ℕ}
    {t : IndexTree (DataSeries (w * s)) (ISAXWord w)}
    {ts : List (IndexTree (DataSeries (w * s)) (ISAXWord w))}
    (ht : IsISAXIndexTree t) (hts : IsISAXIndexTreeChildren ts) :
    IsISAXIndexTreeChildren (t :: ts) := by
  exact ⟨ht, hts⟩

mutual
  private theorem isISAXIndexTree_hasValidLowerBound {w s : ℕ} (q : DataSeries (w * s)) :
      ∀ {t : IndexTree (DataSeries (w * s)) (ISAXWord w)}, IsISAXIndexTree t →
        t.HasValidLowerBound l2Sq (fun Q word ↦ isaxQueryDistSq s (paa Q) word) q
    | .leaf _ _, h => fun x hx ↦ isaxQueryDistSq_le_l2Sq q x (h x hx)
    | .node _ _, ⟨hroot, hch⟩ =>
        ⟨fun x hx ↦ isaxQueryDistSq_le_l2Sq q x (hroot x hx),
          isISAXIndexTreeChildren_hasValidLowerBound q hch⟩

  private theorem isISAXIndexTreeChildren_hasValidLowerBound {w s : ℕ} (q : DataSeries (w * s)) :
      ∀ {ts : List (IndexTree (DataSeries (w * s)) (ISAXWord w))},
        IsISAXIndexTreeChildren ts →
        IndexTree.HasValidLowerBoundChildren l2Sq
          (fun Q word ↦ isaxQueryDistSq s (paa Q) word) q ts
    | [], _ => trivial
    | _ :: _, ⟨ht, hts⟩ =>
        ⟨isISAXIndexTree_hasValidLowerBound q ht,
          isISAXIndexTreeChildren_hasValidLowerBound q hts⟩
end

/-- End-to-end exactness of hierarchical iSAX index-tree pruned search for Euclidean `L2`
similarity search (`main.tex:118, 144, 148, 212–230`). -/
public theorem isaxIndexTree_isExactTopK {w s : ℕ} (q : DataSeries (w * s)) (k : ℕ)
    {t : IndexTree (DataSeries (w * s)) (ISAXWord w)} (ht : IsISAXIndexTree t) :
    IsExactTopK l2Dist q t.toList k
      (prunedTreeSearch l2Sq (fun Q word ↦ isaxQueryDistSq s (paa Q) word) q k t) := by
  rw [isExactTopK_l2Dist_iff_l2Sq]
  exact prunedTreeSearch_isExactTopK k (isISAXIndexTree_hasValidLowerBound q ht)

/-- End-to-end exactness of `LB_Keogh`-pruned `LbBruteforce` for band-constrained DTW
similarity search (`main.tex:148, 234, 241`). -/
public theorem dtwLbBruteforce_isExactTopK {n : ℕ} (hn : 0 < n) (r : ℕ)
    (q : DataSeries n) (k : ℕ) (C : List (DataSeries n)) :
    IsExactTopK (fun Q T ↦ bandDtwSq hn T Q r) q C k
      (lbBruteforceTopK (fun Q T ↦ bandDtwSq hn T Q r) (fun Q T ↦ lbKeoghSq T Q r) q k C) :=
  lbBruteforceTopK_isExactTopK k (fun T _ ↦ lbKeoghSq_le_bandDtwSq hn T q r)

/-! ### Execution-Environment Algorithm Selection (`main.tex:281–285`) -/

/-- Execution environment configuration governing DaiSy's backend selection (`main.tex:282–285`). -/
@[ext] public structure ExecutionConfig where
  /-- Whether the dataset fits in main memory. -/
  fitsInMemory : Bool
  /-- Whether a distributed multi-node environment is available. -/
  isDistributed : Bool
  /-- Whether a GPU accelerator is present. -/
  hasGPU : Bool

/-- Supported indexed exact similarity search backends in DaiSy (`main.tex:115, 282–285`). -/
public inductive DaisyBackend where
  /-- Odyssey: distributed in-memory MPI search. -/
  | odyssey
  /-- SING: GPU-accelerated in-memory search. -/
  | sing
  /-- MESSI: CPU multi-core in-memory search. -/
  | messi
  /-- ParIS+: disk-based search when dataset exceeds main memory. -/
  | parisPlus
  deriving DecidableEq

/-- DaiSy algorithm selection decision tree (`main.tex:282–285`, Fig. 2). -/
public def selectAlgorithm (cfg : ExecutionConfig) : DaisyBackend :=
  if cfg.fitsInMemory then
    if cfg.isDistributed then
      .odyssey
    else if cfg.hasGPU then
      .sing
    else
      .messi
  else
    .parisPlus

/-- Characterization of DaiSy's four execution regimes (`main.tex:282–285`):
`ParIS+` handles disk-resident datasets; among in-memory datasets, `Odyssey` handles
distributed clusters, `SING` handles single-node GPUs, and `MESSI` handles single-node CPUs. -/
public theorem selectAlgorithm_spec (cfg : ExecutionConfig) :
    (selectAlgorithm cfg = .odyssey ↔ cfg.fitsInMemory = true ∧ cfg.isDistributed = true) ∧
    (selectAlgorithm cfg = .sing ↔
      cfg.fitsInMemory = true ∧ cfg.isDistributed = false ∧ cfg.hasGPU = true) ∧
    (selectAlgorithm cfg = .messi ↔
      cfg.fitsInMemory = true ∧ cfg.isDistributed = false ∧ cfg.hasGPU = false) ∧
    (selectAlgorithm cfg = .parisPlus ↔ cfg.fitsInMemory = false) := by
  cases cfg with
  | mk mem dist gpu =>
      cases mem <;> cases dist <;> cases gpu <;> simp [selectAlgorithm]

end Papers.arxiv_2603_27719
