module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Olivares, Gonzalo Navarro,
   "Practical Linear-Time Computation of Smallest Suffixient Sets", arXiv:2606.31034,
   https://arxiv.org/abs/2606.31034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31034.LCAlgorithm

/-!
# Concrete Non-Degenerate Witnesses for Smallest Suffixient Sets

This module constructs concrete intended-domain witnesses demonstrating joint hypothesis
satisfiability and non-degeneracy for all headline theorems of
`Papers.arxiv_2606_31034`:

1. `bananaWord` (`"banana$"` over `Fin 4`, length `7`):
   - satisfies `SentinelTerminated`, `2 ≤ length`, and effective alphabet `∀ c : Fin 4, c ∈ T`;
   - simultaneously exercises a `c`-candidate that is not a last `c`-candidate (`c = 3` at `i = 1`),
     a `c`-run break that is not a `c`-candidate (`c = 0` at `i = 4`), and last `c`-candidates;
   - achieves smallest suffixient set `{1, 2, 5, 7}` of cardinality `4 < 7`, with `numRuns = 4 < 7`
     and strictly positive `psvPops` and `nsvPops` in `lcRun`.
2. `nestedWord` (`"ababcaba$"` over `Fin 4`, length `9`):
   - exercises multi-run-break nesting across `9` positions with strictly smaller suffixient set
     and verified `lcRun` time and streaming stack-space bounds.
3. `unusedSymbolWord` (`[1, 1, 0]` over `Fin 3`, length `3`):
   - witnesses that the guarded repairs `plcAlgorithmGuarded` and `lcAlgorithmGuarded` return
     the exact smallest suffixient set `{2, 3}` (cardinality `2 < 3`) even when the alphabet
     contains an unused symbol (`2 ∉ T`).
-/

public section

namespace Papers.arxiv_2606_31034

open Cslib.Algorithms.Lean.SuffixArray

/-- Concrete sentinel-terminated string `"banana$"` encoded over `Fin 4`
(`0 = '$' < 1 = 'a' < 2 = 'b' < 3 = 'n'`). -/
@[expose] def bananaWord : List (Fin 4) := [2, 1, 3, 1, 3, 1, 0]

/-- Concrete sentinel-terminated string `"ababcaba$"` encoded over `Fin 4`
(`0 = '$' < 1 = 'a' < 2 = 'b' < 3 = 'c'`). -/
@[expose] def nestedWord : List (Fin 4) := [1, 2, 1, 2, 3, 1, 2, 1, 0]

/-- Concrete sentinel-terminated string over `Fin 3` with unused symbol `2`. -/
@[expose] def unusedSymbolWord : List (Fin 3) := [1, 1, 0]

/-! ### Uniqueness helpers to evaluate `saR`, `lcpR`, and `bwtR` on concrete texts -/

private theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  rcases v with _ | _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private theorem eq_of_perm_pairwise_asym {β : Type*} {R : β → β → Prop}
    (hasym : ∀ a b, R a b → ¬R b a) {l₁ l₂ : List β}
    (hperm : l₁.Perm l₂) (hp₁ : l₁.Pairwise R) (hp₂ : l₂.Pairwise R) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil (hperm.subset List.mem_cons_self)).elim
    | cons b t₂ =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        by_contra hne
        have ha : a ∈ t₂ :=
          (List.mem_cons.mp (hperm.subset List.mem_cons_self)).resolve_left hne
        have hb : b ∈ t₁ :=
          (List.mem_cons.mp (hperm.symm.subset List.mem_cons_self)).resolve_left (Ne.symm hne)
        exact hasym a b (hp₁.1 b hb) (hp₂.1 a ha)
      subst hab
      exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hperm) hp₁.2 hp₂.2)

private theorem saR_eq_of_spec {α : Type*} [LinearOrder α] {T : List α} {sa : List ℕ}
    (hperm : sa.Perm (List.range (revText T).length))
    (hsort : sa.Pairwise (fun i j => (revText T).drop i < (revText T).drop j)) :
    saR T = sa := by
  have hsa := isSuffixArray_suffixArray (revText T)
  have hsa_sort : (saR T).Pairwise (fun i j => (revText T).drop i < (revText T).drop j) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    exact hsa.drop_lt_drop hab hb
  exact eq_of_perm_pairwise_asym (fun _ _ h => lt_asymm h) (hsa.1.trans hperm.symm) hsa_sort hsort

private theorem perm_of_nodup_subset {l₁ l₂ : List ℕ}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hsub : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.Perm l₂ :=
  (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hsub

private theorem lcpLen_eq_of_take {α : Type*} [DecidableEq α] {u v : List α} {k : ℕ}
    (h1 : k ≤ u.length ∧ k ≤ v.length ∧ u.take k = v.take k)
    (h2 : ¬(k + 1 ≤ u.length ∧ k + 1 ≤ v.length ∧ u.take (k + 1) = v.take (k + 1))) :
    k = List.lcpLen u v := by
  have hle : k ≤ List.lcpLen u v := List.le_lcpLen_iff.mpr h1
  have hgt : ¬(k + 1 ≤ List.lcpLen u v) := fun h => h2 (List.le_lcpLen_iff.mp h)
  omega

private theorem lcpR_eq_of_saR {α : Type*} [LinearOrder α] {T : List α} {sa L : List ℕ}
    (hsa : saR T = sa) (hlen : L.length = T.length)
    (h0 : 0 < L.length → L[0]! = 0)
    (hsucc : ∀ i, i + 1 < L.length →
      L[i + 1]! = List.lcpLen ((revText T).drop sa[i]!) ((revText T).drop sa[i + 1]!)) :
    lcpR T = L := by
  apply List.ext_getElem (by rw [length_lcpR, hlen])
  intro i hi₁ hi₂
  cases i with
  | zero =>
    rw [getElem_lcpArray_zero (revText T) (saR T) hi₁, ← getElem!_pos L 0 hi₂, h0 hi₂]
  | succ i =>
    have h1 : i + 1 < (saR T).length := by rw [length_saR]; rw [length_lcpR] at hi₁; exact hi₁
    have h2 : i < (saR T).length := by omega
    rw [getElem_lcpArray_of_pos (revText T) (saR T) hi₁ (Nat.succ_pos i),
      ← getElem!_pos L (i + 1) hi₂, hsucc i hi₂]
    simp only [Nat.add_sub_cancel]
    have hget1 : (saR T)[i]'h2 = sa[i]! := by
      have : i < sa.length := by rw [← hsa]; exact h2
      simp only [hsa, getElem!_pos sa i this]
    have hget2 : (saR T)[i + 1]'h1 = sa[i + 1]! := by
      have : i + 1 < sa.length := by rw [← hsa]; exact h1
      simp only [hsa, getElem!_pos sa (i + 1) this]
    rw [hget1, hget2]

private theorem bwtR_eq_of_saR {α : Type*} [LinearOrder α] [Inhabited α]
    {T B : List α} {sa : List ℕ}
    (hT : SentinelTerminated T) (hsa : saR T = sa) (hlen : B.length = T.length)
    (hget : ∀ i, i < B.length →
      T.length - sa[i]! - 1 < T.length ∧ B[i]! = T[T.length - sa[i]! - 1]!) :
    bwtR T = B := by
  apply List.ext_getElem (by rw [length_bwtR, hlen])
  intro i hi₁ hi₂
  have hiT : i < T.length := by rwa [length_bwtR] at hi₁
  obtain ⟨htp, hBeq⟩ := hget i hi₂
  have hsa_lt : i < sa.length := by rw [← hsa, length_saR]; exact hiT
  have htp_eq : textPos T i - 1 = T.length - sa[i]! - 1 := by
    rw [textPos_eq_sub, hsa, getElem!_pos sa i hsa_lt]
  have h1 := getElem_bwtR_eq_getElem_textPos hT hiT
  rw [← getElem!_pos B i hi₂, hBeq, getElem!_pos T (T.length - sa[i]! - 1) htp, h1]
  congr 1

/-! ### Concrete array evaluations for `bananaWord`, `nestedWord`, and `unusedSymbolWord` -/

private theorem sentinelTerminated_bananaWord : SentinelTerminated bananaWord := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 6 := by simpa [bananaWord] using hi
  rcases i with _ | _ | _ | _ | _ | _ | _
  · simp [bananaWord]
  · simp [bananaWord]
  · simp [bananaWord]
  · simp [bananaWord]
  · simp [bananaWord]
  · simp [bananaWord]
  · omega

private theorem eff_bananaWord : ∀ c : Fin 4, c ∈ bananaWord := fun c => by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem saR_bananaWord : saR bananaWord = [6, 4, 2, 0, 5, 3, 1] := by
  refine saR_eq_of_spec
    (perm_of_nodup_subset (by decide) List.nodup_range fun x => ?_) (by decide)
  constructor
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact List.mem_range.mpr (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · intro hx
    have hlt : x < 7 := by simpa [bananaWord, revText] using List.mem_range.mp hx
    rcases x with _ | _ | _ | _ | _ | _ | _ | _
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · omega

private theorem lcpR_bananaWord : lcpR bananaWord = [0, 0, 1, 3, 0, 0, 2] := by
  refine lcpR_eq_of_saR saR_bananaWord (by decide) (fun _ => by decide) fun i hi => ?_
  have hi' : i + 1 < 7 := hi
  rcases i with _ | _ | _ | _ | _ | _ | _
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · omega

private theorem bwtR_bananaWord : bwtR bananaWord = [2, 3, 3, 0, 1, 1, 1] := by
  refine bwtR_eq_of_saR sentinelTerminated_bananaWord saR_bananaWord (by decide) fun i hi => ?_
  have hi' : i < 7 := hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · omega

private theorem sentinelTerminated_nestedWord : SentinelTerminated nestedWord := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 8 := by simpa [nestedWord] using hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
  · simp [nestedWord]
  · simp [nestedWord]
  · simp [nestedWord]
  · simp [nestedWord]
  · simp [nestedWord]
  · simp [nestedWord]
  · simp [nestedWord]
  · simp [nestedWord]
  · omega

private theorem eff_nestedWord : ∀ c : Fin 4, c ∈ nestedWord := fun c => by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem saR_nestedWord : saR nestedWord = [8, 7, 5, 0, 2, 6, 4, 1, 3] := by
  refine saR_eq_of_spec
    (perm_of_nodup_subset (by decide) List.nodup_range fun x => ?_) (by decide)
  constructor
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact List.mem_range.mpr (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · intro hx
    have hlt : x < 9 := by simpa [nestedWord, revText] using List.mem_range.mp hx
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · omega

private theorem lcpR_nestedWord : lcpR nestedWord = [0, 0, 1, 3, 1, 0, 2, 2, 0] := by
  refine lcpR_eq_of_saR saR_nestedWord (by decide) (fun _ => by decide) fun i hi => ?_
  have hi' : i + 1 < 9 := hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · omega

private theorem bwtR_nestedWord : bwtR nestedWord = [1, 2, 2, 0, 2, 1, 3, 1, 1] := by
  refine bwtR_eq_of_saR sentinelTerminated_nestedWord saR_nestedWord (by decide) fun i hi => ?_
  have hi' : i < 9 := hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · omega

private theorem sentinelTerminated_unusedSymbolWord : SentinelTerminated unusedSymbolWord := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 2 := by simpa [unusedSymbolWord] using hi
  rcases i with _ | _ | _
  · simp [unusedSymbolWord]
  · simp [unusedSymbolWord]
  · omega

private theorem saR_unusedSymbolWord : saR unusedSymbolWord = [2, 1, 0] := by
  refine saR_eq_of_spec
    (perm_of_nodup_subset (by decide) List.nodup_range fun x => ?_) (by decide)
  constructor
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact List.mem_range.mpr (by rcases hx with rfl | rfl | rfl <;> decide)
  · intro hx
    have hlt : x < 3 := by simpa [unusedSymbolWord, revText] using List.mem_range.mp hx
    rcases x with _ | _ | _ | _
    · decide
    · decide
    · decide
    · omega

private theorem lcpR_unusedSymbolWord : lcpR unusedSymbolWord = [0, 0, 1] := by
  refine lcpR_eq_of_saR saR_unusedSymbolWord (by decide) (fun _ => by decide) fun i hi => ?_
  have hi' : i + 1 < 3 := hi
  rcases i with _ | _ | _
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · exact lcpLen_eq_of_take (by decide) (by decide)
  · omega

private theorem bwtR_unusedSymbolWord : bwtR unusedSymbolWord = [1, 1, 0] := by
  refine bwtR_eq_of_saR sentinelTerminated_unusedSymbolWord saR_unusedSymbolWord (by decide)
    fun i hi => ?_
  have hi' : i < 3 := hi
  rcases i with _ | _ | _ | _
  · decide
  · decide
  · decide
  · omega

/-! ### Public Non-Degenerate Witness Theorems -/

/-- Joint non-degenerate witness on `bananaWord`: satisfies every standing hypothesis of
Proposition 1, the Eq. (1) characterization, Algorithm 1 (PLC), and Algorithm 2 (LC), and
computes the exact smallest suffixient set `{1, 2, 5, 7}` (of size `4 < 7`). -/
theorem witness_bananaWord :
    SentinelTerminated bananaWord ∧
      2 ≤ bananaWord.length ∧
      (∀ c : Fin 4, c ∈ bananaWord) ∧
      lcAlgorithm bananaWord = {1, 2, 5, 7} ∧
      plcAlgorithm bananaWord = {1, 2, 5, 7} ∧
      lastCandidateSet bananaWord = {1, 2, 5, 7} ∧
      rightmostBoxMaxSet bananaWord = {1, 2, 5, 7} ∧
      IsSmallestSuffixientSet bananaWord {1, 2, 5, 7} ∧
      numRuns (bwtR bananaWord) = 4 ∧
      0 < (lcRun bananaWord).psvPops ∧
      0 < (lcRun bananaWord).nsvPops := by
  have hT := sentinelTerminated_bananaWord
  have hlen : 2 ≤ bananaWord.length := by decide
  have heff := eff_bananaWord
  have hlast : lastCandidateSet bananaWord = {1, 2, 5, 7} := by
    ext x
    rw [mem_lastCandidateSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, textPos_eq_sub, isLastCCandidate_iff_at,
      bwtR_bananaWord, lcpR_bananaWord, saR_bananaWord]
    constructor
    · rintro ⟨c, _, h, hh, hlc, rfl⟩
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · have h0 : (cRunBreaks ([2, 3, 3, 0, 1, 1, 1] : List (Fin 4)) 0).length = 2 := by decide
        rw [h0] at hh
        rcases h with _ | _ | _
        · exact Or.inr (Or.inr (Or.inr (by decide)))
        · exact absurd hlc (by decide)
        · omega
      · have h1 : (cRunBreaks ([2, 3, 3, 0, 1, 1, 1] : List (Fin 4)) 1).length = 1 := by decide
        rw [h1] at hh
        rcases h with _ | _
        · exact Or.inr (Or.inl (by decide))
        · omega
      · have h2 : (cRunBreaks ([2, 3, 3, 0, 1, 1, 1] : List (Fin 4)) 2).length = 1 := by decide
        rw [h2] at hh
        rcases h with _ | _
        · exact Or.inl (by decide)
        · omega
      · have h3 : (cRunBreaks ([2, 3, 3, 0, 1, 1, 1] : List (Fin 4)) 3).length = 2 := by decide
        rw [h3] at hh
        rcases h with _ | _ | _
        · exact absurd hlc (by decide)
        · exact Or.inr (Or.inr (Or.inl (by decide)))
        · omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, by decide, 0, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, 0, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, 1, by decide, by decide, by decide⟩
      · exact ⟨0, by decide, 0, by decide, by decide, by decide⟩
  have hplc : plcAlgorithm bananaWord = {1, 2, 5, 7} := by
    rw [plcAlgorithm_eq_lastCandidateSet hT hlen heff, hlast]
  have hlc : lcAlgorithm bananaWord = {1, 2, 5, 7} := by
    rw [lcAlgorithm_eq_plcAlgorithm, hplc]
  have hrm : rightmostBoxMaxSet bananaWord = {1, 2, 5, 7} := by
    rw [← lastCandidateSet_eq_rightmostBoxMaxSet, hlast]
  have hsmall : IsSmallestSuffixientSet bananaWord {1, 2, 5, 7} := by
    rw [← hlc]
    exact lcAlgorithm_isSmallestSuffixientSet hT hlen heff
  have hruns : numRuns (bwtR bananaWord) = 4 := by
    rw [bwtR_bananaWord]; decide
  have hpsv : 0 < (lcRun bananaWord).psvPops := by
    rw [lcRun_psvPops, bwtR_bananaWord, lcpR_bananaWord, saR_bananaWord]; decide
  have hnsv : 0 < (lcRun bananaWord).nsvPops := by
    rw [lcRun_nsvPops, bwtR_bananaWord, lcpR_bananaWord, saR_bananaWord]; decide
  exact ⟨hT, hlen, heff, hlc, hplc, hlast, hrm, hsmall, hruns, hpsv, hnsv⟩

/-- Non-degeneracy witness for Definition 2 (`def:last-candidate`) and Proposition 1
(`prop:last-candidate`) on `bananaWord`:
- `cRunBreaks (bwtR bananaWord) 3 = [1, 3]`: index `0` (rank `1`) is a `3`-candidate that is
  NOT a last `3`-candidate (nor rightmost box max), while index `1` (rank `3`) IS a last
  `3`-candidate (and rightmost box max);
- `cRunBreaks (bwtR bananaWord) 0 = [3, 4]`: index `1` (rank `4`) is a `0`-run break that is
  NOT a `0`-candidate (nor rightmost box max). -/
theorem witness_bananaWord_candidate_trichotomy :
    cRunBreaks (bwtR bananaWord) 3 = [1, 3] ∧
      cRunBreaks (bwtR bananaWord) 0 = [3, 4] ∧
      IsCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 0 ∧
      ¬IsLastCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 0 ∧
      ¬IsRightmostBoxMax (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 1 ∧
      IsLastCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 1 ∧
      IsRightmostBoxMax (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 3 ∧
      IsCRunBreak (bwtR bananaWord) 0 4 ∧
      ¬IsCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 0) 1 ∧
      ¬IsRightmostBoxMax (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 0) 4 := by
  have hc3 : cRunBreaks (bwtR bananaWord) 3 = [1, 3] := by rw [bwtR_bananaWord]; decide
  have hc0 : cRunBreaks (bwtR bananaWord) 0 = [3, 4] := by rw [bwtR_bananaWord]; decide
  have hcand3_0 : IsCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 0 := by
    rw [isCCandidate_iff, lcpR_bananaWord, hc3]; decide
  have hnot_last3_0 : ¬IsLastCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 0 := by
    rw [isLastCCandidate_iff_at, lcpR_bananaWord, hc3]; decide
  have hlast3_1 : IsLastCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 1 := by
    rw [isLastCCandidate_iff_at, lcpR_bananaWord, hc3]; decide
  have hrb0_4 : IsCRunBreak (bwtR bananaWord) 0 4 :=
    (mem_cRunBreaks_iff (bwtR bananaWord) 0 4).mp (by rw [hc0]; decide)
  have hnot_cand0_1 : ¬IsCCandidate (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 0) 1 := by
    rw [isCCandidate_iff, lcpR_bananaWord, hc0]; decide
  have hh3_0 : 0 < (cRunBreaks (bwtR bananaWord) 3).length := by rw [hc3]; decide
  have hh3_1 : 1 < (cRunBreaks (bwtR bananaWord) 3).length := by rw [hc3]; decide
  have hh0_1 : 1 < (cRunBreaks (bwtR bananaWord) 0).length := by rw [hc0]; decide
  have hnot_rm3_1 : ¬IsRightmostBoxMax (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 1 := by
    have hiff := isRightmostBoxMax_iff_isLastCCandidate_text bananaWord 3 hh3_0
    have hget : (cRunBreaks (bwtR bananaWord) 3)[0]'hh3_0 = 1 := by simp [hc3]
    rw [hget] at hiff
    exact fun h => hnot_last3_0 (hiff.mp h)
  have hrm3_3 : IsRightmostBoxMax (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 3) 3 := by
    have hiff := isRightmostBoxMax_iff_isLastCCandidate_text bananaWord 3 hh3_1
    have hget : (cRunBreaks (bwtR bananaWord) 3)[1]'hh3_1 = 3 := by simp [hc3]
    rw [hget] at hiff
    exact hiff.mpr hlast3_1
  have hnot_rm0_4 : ¬IsRightmostBoxMax (lcpR bananaWord) (cRunBreaks (bwtR bananaWord) 0) 4 := by
    have hiff := isRightmostBoxMax_iff_isLastCCandidate_text bananaWord 0 hh0_1
    have hget : (cRunBreaks (bwtR bananaWord) 0)[1]'hh0_1 = 4 := by simp [hc0]
    rw [hget] at hiff
    intro h
    have hlast := (isLastCCandidate_iff _ _ _).mp (hiff.mp h)
    exact hnot_cand0_1 ((isCCandidate_iff _ _ _).mpr hlast.2.1)
  exact ⟨hc3, hc0, hcand3_0, hnot_last3_0, hnot_rm3_1, hlast3_1, hrm3_3, hrb0_4, hnot_cand0_1,
    hnot_rm0_4⟩

/-- Joint non-degenerate witness on `nestedWord` (`"ababcaba$"`, length `9`): verifies
`SentinelTerminated`, effective alphabet, smallest-suffixient-set correctness, and all linear time
and streaming stack-space bounds for Algorithm 2 (`lcRun`), including strict run compression
`numRuns (bwtR nestedWord) = 7 < 9` and strictly positive `psvPops` / `nsvPops`. -/
theorem witness_nestedWord :
    SentinelTerminated nestedWord ∧
      2 ≤ nestedWord.length ∧
      (∀ c : Fin 4, c ∈ nestedWord) ∧
      IsSmallestSuffixientSet nestedWord (lcAlgorithm nestedWord) ∧
      numRuns (bwtR nestedWord) = 7 ∧
      0 < (lcRun nestedWord).psvPops ∧
      0 < (lcRun nestedWord).nsvPops ∧
      (lcRun nestedWord).psvPops ≤ nestedWord.length ∧
      (lcRun nestedWord).nsvPops ≤ numRuns (bwtR nestedWord) ∧
      (lcRun nestedWord).peakNsvSize ≤ numRuns (bwtR nestedWord) ∧
      (lcRun nestedWord).peakPsvSize ≤ nestedWord.length ∧
      (lcRun nestedWord).totalOps ≤ 4 * nestedWord.length ∧
      (lcRun nestedWord).workingSpace ≤ 4 * nestedWord.length := by
  have hT := sentinelTerminated_nestedWord
  have hlen : 2 ≤ nestedWord.length := by decide
  have heff := eff_nestedWord
  have hsmall := lcAlgorithm_isSmallestSuffixientSet hT hlen heff
  have hbounds := lcRun_time_and_space_bounds hT hlen heff
  have hruns : numRuns (bwtR nestedWord) = 7 := by rw [bwtR_nestedWord]; decide
  have hpsv : 0 < (lcRun nestedWord).psvPops := by
    rw [lcRun_psvPops, bwtR_nestedWord, lcpR_nestedWord, saR_nestedWord]; decide
  have hnsv : 0 < (lcRun nestedWord).nsvPops := by
    rw [lcRun_nsvPops, bwtR_nestedWord, lcpR_nestedWord, saR_nestedWord]; decide
  exact ⟨hT, hlen, heff, hsmall, hruns, hpsv, hnsv, hbounds.1, hbounds.2.1, hbounds.2.2.1,
    hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2⟩

/-- Witness for the guarded repairs (`plcAlgorithmGuarded` and `lcAlgorithmGuarded`) on an
alphabet with an unused symbol (`unusedSymbolWord = [1, 1, 0]` over `Fin 3`): both guarded
algorithms return the exact smallest suffixient set `{2, 3}`. -/
theorem witness_unusedSymbolWord_guarded :
    SentinelTerminated unusedSymbolWord ∧
      (2 : Fin 3) ∉ unusedSymbolWord ∧
      lcAlgorithmGuarded unusedSymbolWord = {2, 3} ∧
      plcAlgorithmGuarded unusedSymbolWord = {2, 3} ∧
      IsSmallestSuffixientSet unusedSymbolWord {2, 3} := by
  have hT := sentinelTerminated_unusedSymbolWord
  have hnot : (2 : Fin 3) ∉ unusedSymbolWord := by decide
  have hlast : lastCandidateSet unusedSymbolWord = {2, 3} := by
    ext x
    rw [mem_lastCandidateSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, textPos_eq_sub, isLastCCandidate_iff_at,
      bwtR_unusedSymbolWord, lcpR_unusedSymbolWord, saR_unusedSymbolWord]
    constructor
    · rintro ⟨c, _, h, hh, _, rfl⟩
      rcases fin3_cases c with rfl | rfl | rfl
      · have h0 : (cRunBreaks ([1, 1, 0] : List (Fin 3)) 0).length = 1 := by decide
        rw [h0] at hh
        rcases h with _ | _
        · exact Or.inr (by decide)
        · omega
      · have h1 : (cRunBreaks ([1, 1, 0] : List (Fin 3)) 1).length = 1 := by decide
        rw [h1] at hh
        rcases h with _ | _
        · exact Or.inl (by decide)
        · omega
      · have h2 : (cRunBreaks ([1, 1, 0] : List (Fin 3)) 2).length = 0 := by decide
        rw [h2] at hh
        omega
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, 0, by decide, by decide, by decide⟩
      · exact ⟨0, by decide, 0, by decide, by decide, by decide⟩
  have hplc : plcAlgorithmGuarded unusedSymbolWord = {2, 3} := by
    rw [plcAlgorithmGuarded_eq_lastCandidateSet (by decide), hlast]
  have hlc : lcAlgorithmGuarded unusedSymbolWord = {2, 3} := by
    rw [lcAlgorithmGuarded_eq_plcAlgorithmGuarded, hplc]
  have hsmall : IsSmallestSuffixientSet unusedSymbolWord {2, 3} := by
    rw [← hlc]
    exact lcAlgorithmGuarded_isSmallestSuffixientSet hT
  exact ⟨hT, hnot, hlc, hplc, hsmall⟩

end Papers.arxiv_2606_31034
