module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Clausecker, Florian Schintke,
   "Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort", arXiv:2607.05302,
   https://arxiv.org/abs/2607.05302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05302.CountingSort
public import Papers.arxiv_2607_05302.SortPhase

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-!
# Radsort fixup phase (Section 2.3.2, Algorithm 6)

This module formalizes Algorithm 6 (`fixupPhase`, `main.tex:561-582`) of Clausecker & Schintke
(`arXiv:2607.05302`), which deinterleaves the output buckets produced by `sortPhase` into a new
block permutation `π'` with a fresh head start of `σ` unallocated blocks, populates the partial-
block table `P`, and restores all five Data Invariants with logical element sequence equal to
`stableBucketSort key expected`.

## Main definitions

* `Papers.arxiv_2607_05302.fixupStarts`: bucket starting logical indices `S[c] = σ + ∑_{d<c} C[d]`
  (Alg. 6, lines 565–566).
* `Papers.arxiv_2607_05302.FixupLoopState`, `fixupStep`, `fixupPhase`: Algorithm 6
  (`main.tex:564-580`).
* `Papers.arxiv_2607_05302.radsortRound`: one full round `(sortPhase; fixupPhase)` for a single
  key function `key : α → Fin σ`.

## Main results

* `Papers.arxiv_2607_05302.fixupPhase_dataInvariant`: Algorithm 6 restores all five Data
  Invariants with `logicalElements = stableBucketSort key expected`.
* `Papers.arxiv_2607_05302.radsortRound_dataInvariant`: one full round `(sortPhase; fixupPhase)`
  preserves `DataInvariant` while transforming the logical element sequence by `stableBucketSort`.
* `Papers.arxiv_2607_05302.radsortRound_eq_radixSortStep`: one Radsort round produces the exact
  same logical sequence as Algorithm 1 (`radixSortStep`).
-/

public section

namespace Papers.arxiv_2607_05302

section FixupDefs

variable {α : Type*} {n σ b : ℕ}

/-- Initial bucket starting logical indices `S[0] = σ`, `S[c+1] = S[c] + C[c]`
(Algorithm 6, `main.tex:565-566`). -/
def fixupStarts (C : Fin σ → ℕ) : Fin σ → ℕ
  | ⟨0, _⟩ => σ
  | ⟨c + 1, hc⟩ => fixupStarts C ⟨c, Nat.lt_of_succ_lt hc⟩ + C ⟨c, Nat.lt_of_succ_lt hc⟩

/-- Mutable state `(π', S, P)` during the deinterleaving loop of Algorithm 6
(`main.tex:568-576`). -/
@[ext] structure FixupLoopState (n σ b : ℕ) where
  /-- New block permutation `π'` under construction. -/
  perm' : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)
  /-- Running write cursor `S[c]` for each bucket `c`. -/
  S : Fin σ → ℕ
  /-- New partial-block table `P[0 .. σ - 1]`. -/
  P : Fin σ → ℕ × ℕ

/-- One iteration `i` of Algorithm 6 (`main.tex:569-575`): route `π[i]` into `π'[S[c]]` where
`c = U[i]`, record `P[c] ← (S[c], offset)` if `π[i]` is bucket `c`'s partial block, and advance
`S[c]`. -/
def fixupStep (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) (st : FixupLoopState n σ b)
    (i : Fin (numBlocks n σ b)) : FixupLoopState n σ b :=
  let c := s.U i
  let pos := st.S c
  let perm'' :=
    if h : pos < numBlocks n σ b then
      Function.update st.perm' ⟨pos, h⟩ (perm i)
    else
      st.perm'
  let P'' :=
    if (s.B c).physBlock = perm i then
      Function.update st.P c (pos, (s.B c).offset)
    else
      st.P
  { perm' := perm'', S := Function.update st.S c (pos + 1), P := P'' }

private def fixupInitPerm (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (iOut : ℕ) (idx : Fin (numBlocks n σ b)) : Fin (numBlocks n σ b) :=
  if h : idx.val < σ ∧ iOut + idx.val < numBlocks n σ b then
    perm ⟨iOut + idx.val, h.2⟩
  else
    perm idx

/-- Algorithm 6 (`fixupPhase`, `main.tex:564-580`): deinterleaves the output buckets of
`sortPhase` into a new permutation `π'`, assigns the head start `π[i_out .. i_out + σ - 1]` to
logical indices `0 .. σ - 1`, populates `P`, and updates `f ← i_out + σ`. -/
def fixupPhase (perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b))
    (s : SortPhaseState α n σ b) : RadsortState α n σ b :=
  let initSt : FixupLoopState n σ b :=
    { perm' := fixupInitPerm perm s.iOut
      S := fixupStarts s.C
      P := fun _ => (numBlocks n σ b, 0) }
  let finalSt := ((List.finRange (numBlocks n σ b)).take s.iOut).foldl (fixupStep perm s) initSt
  { mem := s.mem
    f := s.iOut + σ
    perm := finalSt.perm'
    partialBlocks := finalSt.P }

/-- One complete round of Radsort (`sortPhase` followed by `fixupPhase`) for a single key
function `key : α → Fin σ` (Algorithm 2, `main.tex:129-132`). -/
def radsortRound (hσ : 0 < σ) (st : RadsortState α n σ b) (key : α → Fin σ) :
    RadsortState α n σ b :=
  fixupPhase st.perm (sortPhase hσ st key)

end FixupDefs

section FixupProof

variable {α : Type*} {n σ b : ℕ}

private theorem fixupStarts_eq_add_sum (C : Fin σ → ℕ) (c : Fin σ) :
    fixupStarts C c = σ + (((List.finRange σ).take c.val).map C).sum := by
  rcases c with ⟨c, hc⟩
  induction c with
  | zero => simp [fixupStarts]
  | succ c ih =>
      have hc' : c < σ := Nat.lt_of_succ_lt hc
      have htake : (List.finRange σ).take (c + 1) = (List.finRange σ).take c ++ [⟨c, hc'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hc'])]
        simp
      simp only [fixupStarts]
      rw [ih hc', htake, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem sum_finRange_map_eq_finset_sum (C : Fin σ → ℕ) :
    ((List.finRange σ).map C).sum = ∑ c : Fin σ, C c := by
  have h : ∀ (k : ℕ) (hk : k ≤ σ),
      (((List.finRange σ).take k).map C).sum =
        ∑ c ∈ Finset.univ.filter (fun c : Fin σ => c.val < k), C c := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hk' : k < σ := Nat.lt_of_succ_le hk
        have htake : (List.finRange σ).take (k + 1) = (List.finRange σ).take k ++ [⟨k, hk'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hk'])]
          simp
        rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, ih (Nat.le_of_lt hk')]
        have hfilt :
            Finset.univ.filter (fun c : Fin σ => c.val < k + 1) =
              insert ⟨k, hk'⟩ (Finset.univ.filter (fun c : Fin σ => c.val < k)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            by_cases hEq : c.val = k
            · exact Or.inl (Fin.ext hEq)
            · exact Or.inr (by omega)
          · rintro (rfl | hlt)
            · dsimp only; omega
            · omega
        rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]
  have hall := h σ (le_refl σ)
  rw [List.take_of_length_le (by simp)] at hall
  have huniv : Finset.univ.filter (fun c : Fin σ => c.val < σ) = Finset.univ := by
    ext c
    simp
  rw [huniv] at hall
  exact hall

private theorem fixupStarts_add_le_total (C : Fin σ → ℕ) (c : Fin σ) :
    fixupStarts C c + C c ≤ σ + ∑ d : Fin σ, C d := by
  rw [fixupStarts_eq_add_sum, ← sum_finRange_map_eq_finset_sum]
  have htake : (List.finRange σ).take (c.val + 1) =
      (List.finRange σ).take c.val ++ [c] := by
    rw [List.take_succ_eq_append_getElem (by simp [c.isLt])]
    simp
  have hsplit : List.finRange σ =
      (List.finRange σ).take (c.val + 1) ++ (List.finRange σ).drop (c.val + 1) :=
    (List.take_append_drop _ _).symm
  conv_rhs => rw [hsplit, htake, List.map_append, List.map_append, List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem fixupStarts_mono_end (C : Fin σ → ℕ) {c₁ c₂ : Fin σ} (h : c₁.val < c₂.val) :
    fixupStarts C c₁ + C c₁ ≤ fixupStarts C c₂ := by
  rw [fixupStarts_eq_add_sum, fixupStarts_eq_add_sum]
  have htake1 : (List.finRange σ).take (c₁.val + 1) = (List.finRange σ).take c₁.val ++ [c₁] := by
    rw [List.take_succ_eq_append_getElem (by simp [c₁.isLt])]
    simp
  have hsplit : (List.finRange σ).take c₂.val =
      (List.finRange σ).take (c₁.val + 1) ++
        ((List.finRange σ).take c₂.val).drop (c₁.val + 1) := by
    have htake_take : ((List.finRange σ).take c₂.val).take (c₁.val + 1) =
        (List.finRange σ).take (c₁.val + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    conv_lhs =>
      rw [← List.take_append_drop (c₁.val + 1) ((List.finRange σ).take c₂.val), htake_take]
  rw [hsplit, htake1, List.map_append, List.map_append, List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem fixupStarts_ge_sigma (C : Fin σ → ℕ) (c : Fin σ) : σ ≤ fixupStarts C c := by
  rw [fixupStarts_eq_add_sum]
  omega

private theorem fixupStarts_last_add (hσ : 0 < σ) (C : Fin σ → ℕ) :
    fixupStarts C ⟨σ - 1, by omega⟩ + C ⟨σ - 1, by omega⟩ = σ + ∑ d : Fin σ, C d := by
  rw [fixupStarts_eq_add_sum, ← sum_finRange_map_eq_finset_sum]
  dsimp only
  have htake : (List.finRange σ).take ((σ - 1) + 1) =
      (List.finRange σ).take (σ - 1) ++ [⟨σ - 1, by omega⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp
  have hfull : (List.finRange σ).take ((σ - 1) + 1) = List.finRange σ := by
    apply List.take_of_length_le
    simp only [List.length_finRange]
    omega
  conv_rhs =>
    rw [← hfull, htake, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem sum_count_eq_iOut_post {perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)}
    {key : α → Fin σ} {expected : List α} {s : SortPhaseState α n σ b}
    (hpost : SortPhasePost perm key expected s) :
    ∑ c : Fin σ, s.C c = s.iOut := by
  have hlen : ∀ (l : List (Fin (numBlocks n σ b))),
      ∑ c : Fin σ, (l.filter fun m => decide (s.U m = c)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        rw [List.length_cons, ← ih]
        have hstep : ∀ c : Fin σ,
            ((a :: t).filter fun m => decide (s.U m = c)).length =
              (t.filter fun m => decide (s.U m = c)).length + (if s.U a = c then 1 else 0) := by
          intro c
          by_cases hac : s.U a = c <;> simp [hac]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ (s.U a)]
        simp
  simp_rw [hpost.count_eq, bucketIndices_eq_filter]
  have hiOut_le : s.iOut ≤ numBlocks n σ b := by have := hpost.iOut_le; omega
  rw [hlen, List.length_take, List.length_finRange, Nat.min_eq_left hiOut_le]

/-- Prefix of `bucketIndices s c` restricted to indices `< m`. -/
private def bucketPrefix (s : SortPhaseState α n σ b) (m : ℕ) (c : Fin σ) :
    List (Fin (numBlocks n σ b)) :=
  ((List.finRange (numBlocks n σ b)).take m).filter fun idx => decide (s.U idx = c)

private theorem length_bucketPrefix_le (s : SortPhaseState α n σ b) {m : ℕ}
    (hm : m ≤ s.iOut) (c : Fin σ) :
    (bucketPrefix s m c).length ≤ (bucketIndices s c).length := by
  rw [bucketIndices_eq_filter]
  unfold bucketPrefix
  have hsplit : (List.finRange (numBlocks n σ b)).take s.iOut =
      (List.finRange (numBlocks n σ b)).take m ++
        ((List.finRange (numBlocks n σ b)).take s.iOut).drop m := by
    have htt : ((List.finRange (numBlocks n σ b)).take s.iOut).take m =
        (List.finRange (numBlocks n σ b)).take m := by
      rw [List.take_take, Nat.min_eq_left hm]
    conv_lhs => rw [← List.take_append_drop m ((List.finRange (numBlocks n σ b)).take s.iOut), htt]
  rw [hsplit, List.filter_append, List.length_append]
  omega

/-- Loop invariant for Algorithm 6 (`fixupPhase`) after processing `m` indices
(`0 ≤ m ≤ s.iOut`). -/
private theorem fixup_foldl_prefix
    {perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)}
    (hperm : Function.Bijective perm)
    {key : α → Fin σ} {expected : List α} {s : SortPhaseState α n σ b}
    (hpost : SortPhasePost perm key expected s) :
    let initSt : FixupLoopState n σ b :=
      { perm' := fixupInitPerm perm s.iOut
        S := fixupStarts s.C
        P := fun _ => (numBlocks n σ b, 0) }
    ∀ m ≤ s.iOut,
      let st := ((List.finRange (numBlocks n σ b)).take m).foldl (fixupStep perm s) initSt
      (∀ c : Fin σ, st.S c = fixupStarts s.C c + (bucketPrefix s m c).length) ∧
      (∀ (idx : Fin (numBlocks n σ b)) (hidx : idx.val < σ),
        st.perm' idx = perm ⟨s.iOut + idx.val, by have := hpost.iOut_le; omega⟩) ∧
      (∀ (idx : Fin (numBlocks n σ b)), s.iOut + σ ≤ idx.val →
        st.perm' idx = perm idx) ∧
      (∀ (c : Fin σ) (r : ℕ) (hr : r < (bucketPrefix s m c).length)
          (hpos : fixupStarts s.C c + r < numBlocks n σ b),
        st.perm' ⟨fixupStarts s.C c + r, hpos⟩ = perm ((bucketPrefix s m c)[r]'hr)) ∧
      (∀ (c : Fin σ) (mLast : Fin (numBlocks n σ b)),
        mLast.val < m → s.U mLast = c → perm mLast = (s.B c).physBlock →
        (∀ m' : Fin (numBlocks n σ b), m'.val < s.iOut → s.U m' = c → m'.val ≤ mLast.val) →
        st.P c = (fixupStarts s.C c + s.C c - 1, (s.B c).offset)) := by
  have hsumC : ∑ c : Fin σ, s.C c = s.iOut := sum_count_eq_iOut_post hpost
  intro initSt m hm
  induction m with
  | zero =>
      refine ⟨fun c => by simp [initSt, bucketPrefix], ?_, ?_, ?_, ?_⟩
      · intro idx hidx
        have hlt : s.iOut + idx.val < numBlocks n σ b := by have := hpost.iOut_le; omega
        simp [initSt, fixupInitPerm, hidx, hlt]
      · intro idx hidx
        have hnot : ¬(idx.val < σ ∧ s.iOut + idx.val < numBlocks n σ b) := by
          have := hpost.sigma_le_iOut
          omega
        simp [initSt, fixupInitPerm, hnot]
      · intro c r hr
        simp [bucketPrefix] at hr
      · intro c mLast hmLast
        exact absurd hmLast (Nat.not_lt_zero _)
  | succ m ih =>
      have hm_lt : m < s.iOut := Nat.lt_of_succ_le hm
      have hm_nb : m < numBlocks n σ b := by have := hpost.iOut_le; omega
      obtain ⟨ihS, ihHead, ihTail, ihBuck, ihP⟩ := ih (Nat.le_of_lt hm_lt)
      have htake : (List.finRange (numBlocks n σ b)).take (m + 1) =
          (List.finRange (numBlocks n σ b)).take m ++ [⟨m, hm_nb⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm_nb])]
        simp
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st₀ := ((List.finRange (numBlocks n σ b)).take m).foldl (fixupStep perm s) initSt
      set c₀ := s.U ⟨m, hm_nb⟩
      have hbp_succ : ∀ c : Fin σ,
          bucketPrefix s (m + 1) c =
            if c = c₀ then bucketPrefix s m c₀ ++ [⟨m, hm_nb⟩] else bucketPrefix s m c := by
        intro c
        unfold bucketPrefix
        rw [htake, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hcc : c = c₀
        · subst hcc
          simp [c₀]
        · have hne : c₀ ≠ c := Ne.symm hcc
          simp [hcc, c₀, hne]
      have hbp_len_lt : (bucketPrefix s m c₀).length < s.C c₀ := by
        have h1 := length_bucketPrefix_le s hm c₀
        rw [hbp_succ c₀] at h1
        simp only [↓reduceIte, List.length_append, List.length_singleton] at h1
        rw [← hpost.count_eq c₀] at h1
        omega
      have hpos_val : st₀.S c₀ = fixupStarts s.C c₀ + (bucketPrefix s m c₀).length := ihS c₀
      have hpos_ge : σ ≤ st₀.S c₀ := by
        have := fixupStarts_ge_sigma s.C c₀
        omega
      have hpos_lt_f : st₀.S c₀ < s.iOut + σ := by
        have h1 := fixupStarts_add_le_total s.C c₀
        rw [hsumC] at h1
        omega
      have hpos_nb : st₀.S c₀ < numBlocks n σ b := by
        have := hpost.iOut_le
        omega
      have hpos_nb' : st₀.S (s.U ⟨m, hm_nb⟩) < numBlocks n σ b := hpos_nb
      have hpos_val' : st₀.S (s.U ⟨m, hm_nb⟩) =
          fixupStarts s.C c₀ + (bucketPrefix s m c₀).length := hpos_val
      have hpos_ge' : σ ≤ st₀.S (s.U ⟨m, hm_nb⟩) := hpos_ge
      have hpos_lt_f' : st₀.S (s.U ⟨m, hm_nb⟩) < s.iOut + σ := hpos_lt_f
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c
        unfold fixupStep
        dsimp only
        rw [hbp_succ c]
        by_cases hcc : c = c₀
        · subst hcc
          simp only [↓reduceIte, c₀, Function.update_self, List.length_append,
            List.length_singleton]
          rw [ihS (s.U ⟨m, hm_nb⟩)]
          omega
        · simp only [hcc, ↓reduceIte]
          rw [Function.update_of_ne hcc, ihS c]
      · intro idx hidx
        unfold fixupStep
        dsimp only
        simp only [hpos_nb', ↓reduceDIte]
        have hne : idx ≠ ⟨st₀.S (s.U ⟨m, hm_nb⟩), hpos_nb'⟩ := by
          intro hEq
          have hv : idx.val = st₀.S (s.U ⟨m, hm_nb⟩) := congrArg Fin.val hEq
          omega
        rw [Function.update_of_ne hne]
        exact ihHead idx hidx
      · intro idx hidx
        unfold fixupStep
        dsimp only
        simp only [hpos_nb', ↓reduceDIte]
        have hne : idx ≠ ⟨st₀.S (s.U ⟨m, hm_nb⟩), hpos_nb'⟩ := by
          intro hEq
          have hv : idx.val = st₀.S (s.U ⟨m, hm_nb⟩) := congrArg Fin.val hEq
          omega
        rw [Function.update_of_ne hne]
        exact ihTail idx hidx
      · intro c r hr hpos
        unfold fixupStep
        dsimp only
        simp only [hpos_nb', ↓reduceDIte]
        by_cases hcc : c = c₀
        · subst hcc
          have hr' : r < (bucketPrefix s m c₀ ++
              [(⟨m, hm_nb⟩ : Fin (numBlocks n σ b))]).length := by
            simpa [hbp_succ c₀] using hr
          rw [List.length_append, List.length_singleton] at hr'
          by_cases hrm : r = (bucketPrefix s m c₀).length
          · subst hrm
            have hidx_eq : (⟨fixupStarts s.C c₀ + (bucketPrefix s m c₀).length, hpos⟩ :
                Fin (numBlocks n σ b)) = ⟨st₀.S (s.U ⟨m, hm_nb⟩), hpos_nb'⟩ :=
              Fin.ext hpos_val'.symm
            rw [hidx_eq, Function.update_self]
            congr 1
            have hget : (bucketPrefix s (m + 1) c₀)[(bucketPrefix s m c₀).length]'hr =
                ⟨m, hm_nb⟩ := by
              have hEq : bucketPrefix s (m + 1) c₀ = bucketPrefix s m c₀ ++ [⟨m, hm_nb⟩] := by
                rw [hbp_succ c₀]
                simp
              simp [hEq]
            rw [hget]
          · have hr_lt : r < (bucketPrefix s m c₀).length := by omega
            have hne : (⟨fixupStarts s.C c₀ + r, hpos⟩ : Fin (numBlocks n σ b)) ≠
                ⟨st₀.S (s.U ⟨m, hm_nb⟩), hpos_nb'⟩ := by
              intro hEq
              have hv : fixupStarts s.C c₀ + r = st₀.S (s.U ⟨m, hm_nb⟩) := congrArg Fin.val hEq
              omega
            rw [Function.update_of_ne hne, ihBuck c₀ r hr_lt hpos]
            congr 1
            have hEq : bucketPrefix s (m + 1) c₀ = bucketPrefix s m c₀ ++ [⟨m, hm_nb⟩] := by
              rw [hbp_succ c₀]
              simp
            simp [hEq, List.getElem_append_left hr_lt]
        · have hr_old : r < (bucketPrefix s m c).length := by
            simpa [hbp_succ c, hcc] using hr
          have hr_lt_C : r < s.C c := by
            have hle := length_bucketPrefix_le s (Nat.le_of_lt hm_lt) c
            rw [← hpost.count_eq c] at hle
            omega
          have hne : (⟨fixupStarts s.C c + r, hpos⟩ : Fin (numBlocks n σ b)) ≠
              ⟨st₀.S (s.U ⟨m, hm_nb⟩), hpos_nb'⟩ := by
            intro hEq
            have hv : fixupStarts s.C c + r = st₀.S (s.U ⟨m, hm_nb⟩) := congrArg Fin.val hEq
            rcases lt_trichotomy c.val c₀.val with hlt | heq | hgt
            · have := fixupStarts_mono_end s.C hlt
              omega
            · exact hcc (Fin.ext heq)
            · have := fixupStarts_mono_end s.C hgt
              omega
          rw [Function.update_of_ne hne, ihBuck c r hr_old hpos]
          congr 1
          have hEq : bucketPrefix s (m + 1) c = bucketPrefix s m c := by
            rw [hbp_succ c]
            simp [hcc]
          simp [hEq]
      · intro c mLast hmLast hUmLast hphys hmax
        unfold fixupStep
        dsimp only
        by_cases hmEq : mLast.val = m
        · have hfin : mLast = ⟨m, hm_nb⟩ := Fin.ext hmEq
          have hcc : c = c₀ := by rw [← hUmLast, hfin]
          subst hcc
          have hphys' : (s.B (s.U ⟨m, hm_nb⟩)).physBlock = perm ⟨m, hm_nb⟩ := by
            rw [← hfin, hUmLast]
            exact hphys.symm
          simp only [hphys', ↓reduceIte, c₀, Function.update_self]
          have hfull_pref : bucketPrefix s (m + 1) c₀ = bucketIndices s c₀ := by
            rw [bucketIndices_eq_filter]
            unfold bucketPrefix
            have hsplit : (List.finRange (numBlocks n σ b)).take s.iOut =
                (List.finRange (numBlocks n σ b)).take (m + 1) ++
                  ((List.finRange (numBlocks n σ b)).take s.iOut).drop (m + 1) := by
              have htt : ((List.finRange (numBlocks n σ b)).take s.iOut).take (m + 1) =
                  (List.finRange (numBlocks n σ b)).take (m + 1) := by
                rw [List.take_take, Nat.min_eq_left hm]
              conv_lhs =>
                rw [← List.take_append_drop (m + 1)
                  ((List.finRange (numBlocks n σ b)).take s.iOut), htt]
            rw [hsplit, List.filter_append]
            have hdrop_empty :
                (((List.finRange (numBlocks n σ b)).take s.iOut).drop (m + 1)).filter
                  (fun idx => decide (s.U idx = c₀)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro idx hidx
              rw [List.mem_iff_getElem] at hidx
              rcases hidx with ⟨t, ht, rfl⟩
              simp only [List.length_drop, List.length_take, List.length_finRange] at ht
              have ht_lt : m + 1 + t < s.iOut := by omega
              have hle := hmax ⟨m + 1 + t, by omega⟩ ht_lt
              simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange,
                decide_eq_true_eq]
              intro hU
              have := hle hU
              dsimp only at this
              omega
            rw [hdrop_empty, List.append_nil]
          have hlen_m : (bucketPrefix s m c₀).length + 1 = s.C c₀ := by
            rw [hpost.count_eq c₀, ← hfull_pref, hbp_succ c₀]
            simp
          have hpos_last : st₀.S c₀ = fixupStarts s.C c₀ + s.C c₀ - 1 := by
            rw [hpos_val]
            omega
          rw [show st₀.S (s.U ⟨m, hm_nb⟩) = fixupStarts s.C c₀ + s.C c₀ - 1 from hpos_last]
        · have hmLast_lt : mLast.val < m := by omega
          by_cases hphys_m : (s.B (s.U ⟨m, hm_nb⟩)).physBlock = perm ⟨m, hm_nb⟩
          · simp only [hphys_m, ↓reduceIte]
            have hne_c : c ≠ s.U ⟨m, hm_nb⟩ := by
              intro hEq
              have h1 : perm mLast = perm ⟨m, hm_nb⟩ := hphys.trans (hEq ▸ hphys_m)
              have h2 := hperm.1 h1
              exact hmEq (congrArg Fin.val h2)
            rw [Function.update_of_ne hne_c]
            exact ihP c mLast hmLast_lt hUmLast hphys hmax
          · simp only [hphys_m, ↓reduceIte]
            exact ihP c mLast hmLast_lt hUmLast hphys hmax

/-- Algorithm 6 (`fixupPhase`, `main.tex:561-582`) restores all five Data Invariants with
logical element sequence equal to `stableBucketSort key expected`. -/
theorem fixupPhase_dataInvariant (hσ : 0 < σ)
    {perm : Fin (numBlocks n σ b) → Fin (numBlocks n σ b)}
    (hperm : Function.Bijective perm)
    {key : α → Fin σ} {expected : List α} (hexpLen : expected.length = n)
    {s : SortPhaseState α n σ b} (hpost : SortPhasePost perm key expected s) :
    DataInvariant (fixupPhase perm s) (stableBucketSort key expected) := by
  have hsumC : ∑ c : Fin σ, s.C c = s.iOut := sum_count_eq_iOut_post hpost
  have hall := fixup_foldl_prefix hperm hpost s.iOut (le_refl s.iOut)
  obtain ⟨_, hHead, hTail, hBuck, hP⟩ := hall
  have hbp_full : ∀ c : Fin σ, bucketPrefix s s.iOut c = bucketIndices s c :=
    fun c => (bucketIndices_eq_filter s c).symm
  -- Step 1: exact formula for P[c]
  have hP_eq : ∀ c : Fin σ,
      (fixupPhase perm s).partialBlocks c =
        (fixupStarts s.C c + s.C c - 1, (s.B c).offset) := by
    intro c
    obtain ⟨mLast, hmLt, hmU, hmPhys, hmMax⟩ := hpost.active_is_last c
    exact hP c mLast hmLt hmU hmPhys hmMax
  -- Step 2: verify `PartialTableValidAt (fixupPhase perm s) σ`
  have hp : PartialTableValidAt (fixupPhase perm s) σ :=
    { active_pos := hσ
      active_le := le_refl σ
      strictMono := fun r₁ r₂ hlt _ => by
        rw [hP_eq r₁, hP_eq r₂]
        dsimp only
        have h1 := fixupStarts_mono_end s.C hlt
        have h2 := hpost.count_pos r₁
        have h3 := hpost.count_pos r₂
        omega
      active_ge := fun r _ => by
        rw [hP_eq r]
        dsimp only
        have h1 := fixupStarts_ge_sigma s.C r
        have h2 := hpost.count_pos r
        omega
      active_len_lt := fun r _ => by
        rw [hP_eq r]
        exact hpost.offset_lt r
      last_eq := fun h => by
        rw [hP_eq ⟨σ - 1, h⟩]
        dsimp only [fixupPhase]
        have hlast := fixupStarts_last_add hσ s.C
        rw [hsumC] at hlast
        omega
      inactive_ge := fun r hr => absurd r.isLt (by omega) }
  -- Step 3: prove `perm'` is bijective (by showing it is surjective onto `Fin (numBlocks n σ b)`,
  -- equivalently every `perm i` lies in its image!)
  have hperm'_surj : Function.Surjective (fixupPhase perm s).perm := by
    intro pPhys
    obtain ⟨i, rfl⟩ := hperm.2 pPhys
    by_cases hi1 : i.val < s.iOut
    · set c := s.U i
      have hi_mem : i ∈ bucketIndices s c := mem_bucketIndices.mpr ⟨hi1, rfl⟩
      rw [List.mem_iff_getElem] at hi_mem
      rcases hi_mem with ⟨r, hr, hget⟩
      have hpos : fixupStarts s.C c + r < numBlocks n σ b := by
        have h1 := fixupStarts_add_le_total s.C c
        have h2 := hpost.count_eq c
        have h3 := hpost.iOut_le
        omega
      refine ⟨⟨fixupStarts s.C c + r, hpos⟩, ?_⟩
      have hB := hBuck c r (by simpa [hbp_full] using hr) hpos
      simpa [fixupPhase, hbp_full, hget] using hB
    · by_cases hi2 : i.val < s.iOut + σ
      · refine ⟨⟨i.val - s.iOut, by have := hpost.iOut_le; omega⟩, ?_⟩
        have hH := hHead ⟨i.val - s.iOut, by have := hpost.iOut_le; omega⟩ (by dsimp only; omega)
        have hfin : (⟨s.iOut + (i.val - s.iOut), by have := hpost.iOut_le; omega⟩ :
            Fin (numBlocks n σ b)) = i := Fin.ext (by dsimp only; omega)
        simpa [fixupPhase, hfin] using hH
      · refine ⟨i, ?_⟩
        exact hTail i (by omega)
  have hperm'_bij : Function.Bijective (fixupPhase perm s).perm :=
    ⟨Finite.injective_iff_surjective.mpr hperm'_surj, hperm'_surj⟩
  have hσf : σ < (fixupPhase perm s).f := by
    dsimp only [fixupPhase]
    have := hpost.sigma_le_iOut
    omega
  have hf_le : (fixupPhase perm s).f ≤ numBlocks n σ b := by
    dsimp only [fixupPhase]
    exact hpost.iOut_le
  -- Step 4: prove `logicalElements (fixupPhase perm s) = stableBucketSort key expected`
  have hlog_eq : logicalElements (fixupPhase perm s) = stableBucketSort key expected := by
    rw [hp.logicalElements_eq_flatMap hσf]
    have hfsub : (fixupPhase perm s).f - σ = s.iOut := by
      dsimp only [fixupPhase]
      omega
    rw [hfsub]
    -- Split `List.range s.iOut` into contiguous bucket intervals of lengths `s.C c`
    have hrange_split : ∀ (k : ℕ) (hk : k ≤ σ),
        ((List.finRange σ).take k).flatMap (fun c =>
          (List.range (s.C c)).map (fun r => fixupStarts s.C c - σ + r)) =
        List.range (((List.finRange σ).take k).map s.C).sum := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hk' : k < σ := Nat.lt_of_succ_le hk
          have htake : (List.finRange σ).take (k + 1) = (List.finRange σ).take k ++ [⟨k, hk'⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp [hk'])]
            simp
          rw [htake, List.flatMap_append, ih (Nat.le_of_lt hk'), List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hstart :
              fixupStarts s.C ⟨k, hk'⟩ - σ = (((List.finRange σ).take k).map s.C).sum := by
            rw [fixupStarts_eq_add_sum]
            dsimp only
            omega
          rw [hstart, List.range_add]
    have hrange_full :
        (List.finRange σ).flatMap (fun c =>
          (List.range (s.C c)).map (fun r => fixupStarts s.C c - σ + r)) =
        List.range s.iOut := by
      have h := hrange_split σ (le_refl σ)
      rw [List.take_of_length_le (by simp), sum_finRange_map_eq_finset_sum, hsumC] at h
      exact h
    rw [← hrange_full, List.flatMap_assoc, stableBucketSort_eq_flatMap]
    apply List.flatMap_congr
    intro c _
    rw [← hpost.bucket_eq c, List.flatMap_map, bucketElements_eq_flatMap]
    have hlen_bi : (bucketIndices s c).length = s.C c := (hpost.count_eq c).symm
    have hbi_eq : bucketIndices s c =
        (List.range (s.C c)).map (fun r =>
          if hr : r < (bucketIndices s c).length then (bucketIndices s c)[r]'hr
          else ⟨0, by rw [numBlocks_eq_div_add]; have := Nat.zero_le (n / b); omega⟩) := by
      apply List.ext_getElem
      · simp [hlen_bi]
      · intro r hr1 hr2
        simp [hr1]
    conv_rhs => rw [hbi_eq, List.flatMap_map]
    apply List.flatMap_congr
    intro r hr
    rw [List.mem_range] at hr
    have hr_bi : r < (bucketIndices s c).length := by omega
    simp only [hr_bi, ↓reduceDIte]
    have hstart_ge : σ ≤ fixupStarts s.C c := fixupStarts_ge_sigma s.C c
    have hadd_eq : σ + (fixupStarts s.C c - σ + r) = fixupStarts s.C c + r := by omega
    have hpos_nb : fixupStarts s.C c + r < numBlocks n σ b := by
      have h1 := fixupStarts_add_le_total s.C c
      have h2 := hpost.iOut_le
      omega
    have hpos_nb' : σ + (fixupStarts s.C c - σ + r) < numBlocks n σ b := by omega
    simp only [hpos_nb', ↓reduceDIte]
    have hperm_eq :
        (fixupPhase perm s).perm ⟨σ + (fixupStarts s.C c - σ + r), hpos_nb'⟩ =
          perm ((bucketIndices s c)[r]'hr_bi) := by
      have hfin : (⟨σ + (fixupStarts s.C c - σ + r), hpos_nb'⟩ : Fin (numBlocks n σ b)) =
          ⟨fixupStarts s.C c + r, hpos_nb⟩ := Fin.ext hadd_eq
      rw [hfin]
      simpa [fixupPhase, hbp_full c] using hBuck c r (by rw [hbp_full c]; exact hr_bi) hpos_nb
    rw [hperm_eq, hadd_eq]
    -- Show `blockLenAt (fixupPhase perm s) (fixupStarts s.C c + r) = bucketBlockLen perm s m`
    set m := (bucketIndices s c)[r]'hr_bi
    have hm_in : m ∈ bucketIndices s c := List.getElem_mem hr_bi
    have hm_U : s.U m = c := (mem_bucketIndices.mp hm_in).2
    obtain ⟨mLast, hmLast_lt, hmLast_U, hmLast_phys, hmLast_max⟩ := hpost.active_is_last c
    have hmLast_eq_last : (bucketIndices s c)[s.C c - 1]'(by omega) = mLast := by
      have hpw : (bucketIndices s c).Pairwise (fun a d => a.val < d.val) :=
        bucketIndices_pairwise_lt s c
      have hmem_last : mLast ∈ bucketIndices s c := mem_bucketIndices.mpr ⟨hmLast_lt, hmLast_U⟩
      rw [List.mem_iff_getElem] at hmem_last
      rcases hmem_last with ⟨idx, hidx, hget_last⟩
      by_cases hidx_end : idx = s.C c - 1
      · subst hidx_end
        exact hget_last
      · have hlt_idx : idx < s.C c - 1 := by omega
        have hlt_val := List.pairwise_iff_getElem.mp hpw idx (s.C c - 1) hidx (by omega) hlt_idx
        rw [hget_last] at hlt_val
        set mEnd := (bucketIndices s c)[s.C c - 1]'(by omega)
        have hlast_in := mem_bucketIndices.mp (List.getElem_mem (l := bucketIndices s c)
          (n := s.C c - 1) (by omega))
        have hle := hmLast_max mEnd hlast_in.1 hlast_in.2
        omega
    have hlen_match :
        blockLenAt (fixupPhase perm s) (fixupStarts s.C c + r) = bucketBlockLen perm s m := by
      by_cases hr_last : r = s.C c - 1
      · have hm_eq_last : m = mLast := by
          simp only [m, hr_last]
          exact hmLast_eq_last
        have hbl : blockLenAt (fixupPhase perm s) (fixupStarts s.C c + r) = (s.B c).offset := by
          have hact := hp.blockLenAt_of_active hσf c c.isLt
          rw [hP_eq c] at hact
          have hidx_eq : fixupStarts s.C c + r = fixupStarts s.C c + s.C c - 1 := by
            have := hpost.count_pos c
            omega
          rw [hidx_eq]
          exact hact
        rw [hbl, bucketBlockLen_of_eq perm s (by rw [hm_eq_last, hmLast_U, hmLast_phys]), hm_U]
      · have hm_ne_last : m ≠ mLast := by
          intro hEq
          have hnd : (bucketIndices s c).Nodup := bucketIndices_nodup s c
          have h1 : (bucketIndices s c)[r]'hr_bi = (bucketIndices s c)[s.C c - 1]'(by omega) :=
            hEq.trans hmLast_eq_last.symm
          exact hr_last ((List.Nodup.getElem_inj_iff hnd).mp h1)
        have hphys_ne : perm m ≠ (s.B c).physBlock := by
          intro hEq
          exact hm_ne_last (hperm.1 (hEq.trans hmLast_phys.symm))
        have hbl : blockLenAt (fixupPhase perm s) (fixupStarts s.C c + r) = b := by
          apply hp.blockLenAt_of_not_active
          · dsimp only [fixupPhase]
            have h1 := fixupStarts_add_le_total s.C c
            omega
          · intro d _
            rw [hP_eq d]
            dsimp only
            rcases lt_trichotomy d.val c.val with hlt | heq | hgt
            · have h1 := fixupStarts_mono_end s.C hlt
              have h2 := hpost.count_pos d
              omega
            · have hdc : d = c := Fin.ext heq
              subst hdc
              have := hpost.count_pos d
              omega
            · have h1 := fixupStarts_mono_end s.C hgt
              have h2 := hpost.count_pos d
              omega
        rw [hbl, bucketBlockLen_of_ne perm s (by rw [hm_U]; exact hphys_ne)]
    rw [hlen_match]
    rfl
  exact
    { perm_bijective := hperm'_bij
      sigma_lt_f := hσf
      f_le_numBlocks := hf_le
      exists_partial := ⟨σ, hp⟩
      logical_eq := hlog_eq
      expected_length := by rw [(stableBucketSort_perm key expected).length_eq, hexpLen] }

/-- One full Radsort round (`radsortRound = fixupPhase ∘ sortPhase`) preserves all five Data
Invariants and applies `stableBucketSort key` to the logical element sequence. -/
theorem radsortRound_dataInvariant (hσ : 0 < σ) (hb : 0 < b)
    {st : RadsortState α n σ b} {expected : List α}
    (hinv : DataInvariant st expected) (key : α → Fin σ) :
    DataInvariant (radsortRound hσ st key) (stableBucketSort key expected) :=
  fixupPhase_dataInvariant hσ hinv.perm_bijective hinv.expected_length
    (sortPhase_spec hσ hb hinv key)

/-- Equivalence with Algorithm 1 (`radixSortStep`): one Radsort round starting from an array
state representing `List.ofFn A` yields the exact same element sequence as `radixSortStep`. -/
theorem radsortRound_eq_radixSortStep (hσ : 0 < σ) (hb : 0 < b)
    {st : RadsortState α n σ b} {A initOut : Fin n → α}
    (hinv : DataInvariant st (List.ofFn A)) (key : α → Fin σ) :
    logicalElements (radsortRound hσ st key) = List.ofFn (radixSortStep key initOut A) := by
  rw [(radsortRound_dataInvariant hσ hb hinv key).logical_eq,
    radixSortStep_eq_stableBucketSort]

end FixupProof

end Papers.arxiv_2607_05302
