module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2601_05166.BenesRouting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Doubly-Stochastic Matrix Padding and Birkhoff–von Neumann Decomposition

Single-pass greedy padding of bounded-margin nonnegative integer `r × r` matrices to `Δ`-regularity
and Birkhoff–von Neumann integer decomposition into weighted permutations from a `RoutingTable`,
with polynomial-time Turing machine certificates.

## Main definitions

* `matRowSum`, `matColSum`, `padStep`, `padMatrix`: single-pass greedy padding to `Δ`-regularity.
* `permPositive`, `permMinWeight`, `subPermWeight`, `decompStep`, `decompMatrix`: Birkhoff–von
  Neumann integer peeling decomposition into at most `r^2` weighted permutations.

## Main results

* `padMatrix_spec`: single-pass padding yields a `Δ`-regular matrix dominating the input.
* `exists_perm_pos_of_regular`: Hall's Marriage Theorem step for `Δ`-regular integer matrices.
* `decompMatrix_spec`: greedy decomposition reproduces every cell of `mat` with total weight `Δ`.
* `computableInPolyTime_padMatrix`, `computableInPolyTime_decompMatrix`: polynomial-time
  certificates for both matrix algorithms.
-/

public section

namespace Papers.arxiv_2601_05166

open Turing.MultiTapeTM

/-! ### Flat `r × r` matrix padding and Birkhoff–von Neumann integer decomposition -/

/-- Row sum of row `i` in a flat `r × r` matrix `mat`. -/
@[expose] def matRowSum (r : ℕ) (mat : List ℕ) (i : ℕ) : ℕ :=
  ((List.range r).map fun j => mat.getD (i * r + j) 0).sum

/-- Column sum of column `j` in a flat `r × r` matrix `mat`. -/
@[expose] def matColSum (r : ℕ) (mat : List ℕ) (j : ℕ) : ℕ :=
  ((List.range r).map fun i => mat.getD (i * r + j) 0).sum

/-- One padding step at flat cell index `idx`: add `min (Δ - rowSum i) (Δ - colSum j)` to cell
`(i, j)` of `mat`. -/
@[expose] def padStep (r Δ : ℕ) (mat : List ℕ) (idx : ℕ) : List ℕ :=
  let i := idx / r
  let j := idx % r
  let add := min (Δ - matRowSum r mat i) (Δ - matColSum r mat j)
  (List.range (r * r)).map fun k =>
    if k = idx then mat.getD k 0 + add else mat.getD k 0

/-- Single-pass greedy padding of a flat `r × r` matrix with all row and column sums `≤ Δ` to
exact row and column sums equal to `Δ`. -/
@[expose] def padMatrix (r Δ : ℕ) (mat : List ℕ) : List ℕ :=
  (List.range (r * r)).foldl (padStep r Δ) mat

private theorem sum_map_range (r : ℕ) (f : ℕ → ℕ) :
    ((List.range r).map f).sum = ∑ j ∈ Finset.range r, f j := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

private theorem matRowSum_eq_finset {r : ℕ} {mat : List ℕ} (i : ℕ) :
    matRowSum r mat i = ∑ j ∈ Finset.range r, mat.getD (i * r + j) 0 :=
  sum_map_range r (fun j => mat.getD (i * r + j) 0)

private theorem matColSum_eq_finset {r : ℕ} {mat : List ℕ} (j : ℕ) :
    matColSum r mat j = ∑ i ∈ Finset.range r, mat.getD (i * r + j) 0 :=
  sum_map_range r (fun i => mat.getD (i * r + j) 0)

private theorem sum_rowSums_eq_sum_colSums (r : ℕ) (mat : List ℕ) :
    ∑ i ∈ Finset.range r, matRowSum r mat i = ∑ j ∈ Finset.range r, matColSum r mat j := by
  simp_rw [matRowSum_eq_finset, matColSum_eq_finset]
  exact Finset.sum_comm

private theorem padStep_length (r Δ : ℕ) (mat : List ℕ) (idx : ℕ) :
    (padStep r Δ mat idx).length = r * r := by
  simp [padStep]

private theorem padStep_getD {r Δ : ℕ} {mat : List ℕ} {idx k : ℕ} (hk : k < r * r) :
    (padStep r Δ mat idx).getD k 0 =
      if k = idx then
        mat.getD k 0 + min (Δ - matRowSum r mat (idx / r)) (Δ - matColSum r mat (idx % r))
      else mat.getD k 0 := by
  unfold padStep
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]

private theorem padStep_rowSum {r Δ : ℕ} {mat : List ℕ} {idx i : ℕ}
    (hr : 0 < r) (_hidx : idx < r * r) (hi : i < r) :
    matRowSum r (padStep r Δ mat idx) i =
      matRowSum r mat i +
        if i = idx / r then min (Δ - matRowSum r mat (idx / r)) (Δ - matColSum r mat (idx % r))
        else 0 := by
  rw [matRowSum_eq_finset, matRowSum_eq_finset]
  have hcell : ∀ j ∈ Finset.range r,
      (padStep r Δ mat idx).getD (i * r + j) 0 =
        mat.getD (i * r + j) 0 +
          if i * r + j = idx then
            min (Δ - matRowSum r mat (idx / r)) (Δ - matColSum r mat (idx % r))
          else 0 := by
    intro j hj
    have hjr : j < r := Finset.mem_range.mp hj
    have hlt : i * r + j < r * r := by nlinarith
    rw [padStep_getD hlt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hcell, Finset.sum_add_distrib]
  congr 1
  by_cases heq : i = idx / r
  · subst heq
    have hmod_mem : idx % r ∈ Finset.range r := Finset.mem_range.mpr (Nat.mod_lt idx hr)
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (idx % r)]
    · have hdm : idx / r * r + idx % r = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
      simp [hdm]
    · intro j hj hne
      have hjr : j < r := Finset.mem_range.mp hj
      have hdm : idx / r * r + idx % r = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
      have hne' : idx / r * r + j ≠ idx := by omega
      simp [hne']
    · intro h; exact (h hmod_mem).elim
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjr : j < r := Finset.mem_range.mp hj
    have hdm : idx / r * r + idx % r = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
    have hmod : idx % r < r := Nat.mod_lt idx hr
    have hne' : i * r + j ≠ idx := by
      intro h
      have hdiv : (i * r + j) / r = idx / r := congrArg (· / r) h
      rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hjr, Nat.add_zero] at hdiv
      exact heq hdiv
    simp [hne']

private theorem padStep_colSum {r Δ : ℕ} {mat : List ℕ} {idx j : ℕ}
    (hr : 0 < r) (hidx : idx < r * r) (hj : j < r) :
    matColSum r (padStep r Δ mat idx) j =
      matColSum r mat j +
        if j = idx % r then min (Δ - matRowSum r mat (idx / r)) (Δ - matColSum r mat (idx % r))
        else 0 := by
  rw [matColSum_eq_finset, matColSum_eq_finset]
  have hcell : ∀ i ∈ Finset.range r,
      (padStep r Δ mat idx).getD (i * r + j) 0 =
        mat.getD (i * r + j) 0 +
          if i * r + j = idx then
            min (Δ - matRowSum r mat (idx / r)) (Δ - matColSum r mat (idx % r))
          else 0 := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    have hlt : i * r + j < r * r := by nlinarith
    rw [padStep_getD hlt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hcell, Finset.sum_add_distrib]
  congr 1
  by_cases heq : j = idx % r
  · subst heq
    have hdiv_mem : idx / r ∈ Finset.range r :=
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (idx / r)]
    · have hdm : idx / r * r + idx % r = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
      simp [hdm]
    · intro i hi hne
      have hir : i < r := Finset.mem_range.mp hi
      have hdm : idx / r * r + idx % r = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
      have hne' : i * r + idx % r ≠ idx := by
        intro h
        have hdiv : (i * r + idx % r) / r = idx / r := congrArg (· / r) h
        rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt (Nat.mod_lt idx hr),
          Nat.add_zero] at hdiv
        exact hne hdiv
      simp [hne']
    · intro h; exact (h hdiv_mem).elim
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne' : i * r + j ≠ idx := by
      intro h
      have hmod : (i * r + j) % r = idx % r := congrArg (· % r) h
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj] at hmod
      exact heq hmod
    simp [hne']

/-- Correctness of single-pass matrix padding: if all row and column sums of `mat` are `≤ Δ`,
then `padMatrix r Δ mat` has length `r * r`, dominates `mat` entrywise, and has every row sum and
every column sum equal to `Δ`. -/
theorem padMatrix_spec {r Δ : ℕ} (hr : 0 < r) {mat : List ℕ} (hlen : mat.length = r * r)
    (hrow : ∀ i < r, matRowSum r mat i ≤ Δ) (hcol : ∀ j < r, matColSum r mat j ≤ Δ) :
    let res := padMatrix r Δ mat
    res.length = r * r ∧
    (∀ k < r * r, mat.getD k 0 ≤ res.getD k 0) ∧
    (∀ i < r, matRowSum r res i = Δ) ∧
    (∀ j < r, matColSum r res j = Δ) := by
  have hinv : ∀ m ≤ r * r,
      let cur := (List.range m).foldl (padStep r Δ) mat
      cur.length = r * r ∧
      (∀ k < r * r, mat.getD k 0 ≤ cur.getD k 0) ∧
      (∀ i < r, matRowSum r cur i ≤ Δ) ∧
      (∀ j < r, matColSum r cur j ≤ Δ) ∧
      (∀ idx < m, matRowSum r cur (idx / r) = Δ ∨ matColSum r cur (idx % r) = Δ) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨hlen, fun _ _ => le_rfl, hrow, hcol, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hL, hdom, hR, hC, hsat⟩ := ih (by omega)
      set cur := (List.range m).foldl (padStep r Δ) mat
      have hnext : (List.range (m + 1)).foldl (padStep r Δ) mat = padStep r Δ cur m := by
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hnext]
      have hm_lt : m < r * r := by omega
      have hm_div : m / r < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hm_mod : m % r < r := Nat.mod_lt m hr
      refine ⟨padStep_length r Δ cur m, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [padStep_getD hk]
        split_ifs
        · exact (hdom k hk).trans (Nat.le_add_right _ _)
        · exact hdom k hk
      · intro i hi
        rw [padStep_rowSum hr hm_lt hi]
        split_ifs with h
        · rw [h]; have := hR (m / r) hm_div; omega
        · exact hR i hi
      · intro j hj
        rw [padStep_colSum hr hm_lt hj]
        split_ifs with h
        · rw [h]; have := hC (m % r) hm_mod; omega
        · exact hC j hj
      · intro idx hidx
        by_cases hlt : idx < m
        · have hid : idx / r < r := Nat.div_lt_of_lt_mul (lt_trans hlt hm_lt)
          have him : idx % r < r := Nat.mod_lt idx hr
          rw [padStep_rowSum hr hm_lt hid, padStep_colSum hr hm_lt him]
          rcases hsat idx hlt with h1 | h2
          · left; split_ifs with h
            · rw [h] at h1; rw [h]; omega
            · omega
          · right; split_ifs with h
            · rw [h] at h2; rw [h]; omega
            · omega
        · have heq : idx = m := by omega
          subst idx
          rw [padStep_rowSum hr hm_lt hm_div, padStep_colSum hr hm_lt hm_mod]
          simp only [↓reduceIte]
          have hrm := hR (m / r) hm_div
          have hcm := hC (m % r) hm_mod
          omega
  obtain ⟨hL, hdom, hR, hC, hsat⟩ := hinv (r * r) le_rfl
  change (padMatrix r Δ mat).length = r * r ∧ _
  have hRowEq : ∀ i < r, matRowSum r (padMatrix r Δ mat) i = Δ := by
    intro i hi
    by_contra hne
    have hltR : matRowSum r (padMatrix r Δ mat) i < Δ := Nat.lt_of_le_of_ne (hR i hi) hne
    have hsumLt : ∑ i' ∈ Finset.range r, matRowSum r (padMatrix r Δ mat) i' < r * Δ := by
      have hle : ∑ i' ∈ Finset.range r, matRowSum r (padMatrix r Δ mat) i' <
          ∑ _i' ∈ Finset.range r, Δ :=
        Finset.sum_lt_sum (fun i' hi' => hR i' (Finset.mem_range.mp hi'))
          ⟨i, Finset.mem_range.mpr hi, hltR⟩
      simpa [Finset.sum_const, smul_eq_mul] using hle
    rw [sum_rowSums_eq_sum_colSums] at hsumLt
    have hexJ : ∃ j ∈ Finset.range r, matColSum r (padMatrix r Δ mat) j < Δ := by
      by_contra hall
      push Not at hall
      have hge : r * Δ ≤ ∑ j ∈ Finset.range r, matColSum r (padMatrix r Δ mat) j := by
        have := Finset.sum_le_sum (s := Finset.range r) (f := fun _ => Δ)
          (g := fun j => matColSum r (padMatrix r Δ mat) j) hall
        simpa [Finset.sum_const, smul_eq_mul] using this
      omega
    obtain ⟨j, hj, hltC⟩ := hexJ
    have hjr : j < r := Finset.mem_range.mp hj
    have hidx : i * r + j < r * r := by nlinarith
    have hdiv : (i * r + j) / r = i := by
      rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hjr, Nat.add_zero]
    have hmod : (i * r + j) % r = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjr]
    rcases hsat (i * r + j) hidx with h1 | h2
    · rw [hdiv] at h1; exact hne h1
    · rw [hmod] at h2; change matColSum r (padMatrix r Δ mat) j = Δ at h2; omega
  have hColEq : ∀ j < r, matColSum r (padMatrix r Δ mat) j = Δ := by
    intro j hj
    by_contra hne
    have hltC : matColSum r (padMatrix r Δ mat) j < Δ := Nat.lt_of_le_of_ne (hC j hj) hne
    have hsumLt : ∑ j' ∈ Finset.range r, matColSum r (padMatrix r Δ mat) j' < r * Δ := by
      have hle : ∑ j' ∈ Finset.range r, matColSum r (padMatrix r Δ mat) j' <
          ∑ _j' ∈ Finset.range r, Δ :=
        Finset.sum_lt_sum (fun j' hj' => hC j' (Finset.mem_range.mp hj'))
          ⟨j, Finset.mem_range.mpr hj, hltC⟩
      simpa [Finset.sum_const, smul_eq_mul] using hle
    rw [← sum_rowSums_eq_sum_colSums] at hsumLt
    have hsumEq : ∑ i ∈ Finset.range r, matRowSum r (padMatrix r Δ mat) i = r * Δ := by
      rw [Finset.sum_congr rfl fun i hi => hRowEq i (Finset.mem_range.mp hi)]
      simp [Finset.sum_const, smul_eq_mul]
    omega
  exact ⟨hL, hdom, hRowEq, hColEq⟩

/-- Check whether every entry selected by permutation list `perm` is positive in `mat`. -/
@[expose] def permPositive (r : ℕ) (mat : List ℕ) (perm : List ℕ) : Bool :=
  (List.range r).all fun i => decide (0 < mat.getD (i * r + perm.getD i r) 0)

/-- Minimum entry of `mat` along permutation list `perm`. -/
@[expose] def permMinWeight (r : ℕ) (mat : List ℕ) (perm : List ℕ) : ℕ :=
  (List.range r).foldl (fun acc i => min acc (mat.getD (i * r + perm.getD i r) 0))
    (mat.getD (perm.getD 0 r) 0)

/-- Subtract weight `w` from every entry `(i, perm[i])` of flat `r × r` matrix `mat`. -/
@[expose] def subPermWeight (r w : ℕ) (perm : List ℕ) (mat : List ℕ) : List ℕ :=
  (List.range (r * r)).map fun idx =>
    let i := idx / r
    let j := idx % r
    let val := mat.getD idx 0
    if perm.getD i r = j then val - w else val

/-- One Birkhoff–von Neumann peeling step on `(mat, acc)`. -/
@[expose] def decompStep (r : ℕ) (entries : List RoutingEntry)
    (state : List ℕ × List (ℕ × RoutingEntry)) : List ℕ × List (ℕ × RoutingEntry) :=
  match entries.find? (fun e => permPositive r state.1 e.1) with
  | none => state
  | some e =>
    let w := permMinWeight r state.1 e.1
    (subPermWeight r w e.1 state.1, (w, e) :: state.2)

/-- Birkhoff–von Neumann integer decomposition of a `Δ`-regular flat `r × r` matrix into at most
`r * r` weighted routing entries. -/
@[expose] def decompMatrix (r : ℕ) (entries : List RoutingEntry) (mat : List ℕ) :
    List (ℕ × RoutingEntry) :=
  ((decompStep r entries)^[r * r] (mat, [])).2

/-- Every nonzero `Δ`-regular nonnegative integer matrix has a permutation in its positive
support (Birkhoff–von Neumann step via Hall's Marriage Theorem). -/
theorem exists_perm_pos_of_regular {r Δ : ℕ} (hΔ : 0 < Δ) {mat : List ℕ}
    (hrow : ∀ i < r, matRowSum r mat i = Δ) (hcol : ∀ j < r, matColSum r mat j = Δ) :
    ∃ π : Equiv.Perm (Fin r), ∀ i : Fin r, 0 < mat.getD (i.val * r + (π i).val) 0 := by
  classical
  let nbr (i : Fin r) : Finset (Fin r) :=
    Finset.univ.filter fun j : Fin r => 0 < mat.getD (i.val * r + j.val) 0
  have hhall : ∀ s : Finset (Fin r), s.card ≤ (s.biUnion nbr).card := by
    intro s
    have h1 : Δ * s.card = ∑ i ∈ s, ∑ j ∈ s.biUnion nbr, mat.getD (i.val * r + j.val) 0 := by
      calc Δ * s.card
          = ∑ _i ∈ s, Δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ i ∈ s, matRowSum r mat i.val :=
            Finset.sum_congr rfl fun i _ => (hrow i.val i.isLt).symm
        _ = ∑ i ∈ s, ∑ j : Fin r, mat.getD (i.val * r + j.val) 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [matRowSum_eq_finset, ← Fin.sum_univ_eq_sum_range]
        _ = ∑ i ∈ s, ∑ j ∈ s.biUnion nbr, mat.getD (i.val * r + j.val) 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            by_contra hne
            apply hj
            exact Finset.mem_biUnion.mpr ⟨i, hi,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
    have h2 : ∑ i ∈ s, ∑ j ∈ s.biUnion nbr, mat.getD (i.val * r + j.val) 0 ≤
        Δ * (s.biUnion nbr).card := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ s.biUnion nbr, ∑ i ∈ s, mat.getD (i.val * r + j.val) 0
          ≤ ∑ j ∈ s.biUnion nbr, ∑ i : Fin r, mat.getD (i.val * r + j.val) 0 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ j ∈ s.biUnion nbr, matColSum r mat j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [matColSum_eq_finset, ← Fin.sum_univ_eq_sum_range]
        _ = ∑ _j ∈ s.biUnion nbr, Δ :=
            Finset.sum_congr rfl fun j _ => hcol j.val j.isLt
        _ = Δ * (s.biUnion nbr).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul : Δ * s.card ≤ Δ * (s.biUnion nbr).card := h1.le.trans h2
    exact Nat.le_of_mul_le_mul_left hmul hΔ
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem i)).2

private theorem permMinWeight_spec {r : ℕ} (hr : 0 < r) (mat perm : List ℕ) :
    (∀ i < r, permMinWeight r mat perm ≤ mat.getD (i * r + perm.getD i r) 0) ∧
    (∃ i < r, permMinWeight r mat perm = mat.getD (i * r + perm.getD i r) 0) := by
  have hfold : ∀ m ≤ r, 0 < m →
      let v := (List.range m).foldl
        (fun acc i => min acc (mat.getD (i * r + perm.getD i r) 0))
        (mat.getD (perm.getD 0 r) 0)
      (∀ i < m, v ≤ mat.getD (i * r + perm.getD i r) 0) ∧
      (∃ i < m, v = mat.getD (i * r + perm.getD i r) 0) := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm _
      cases m with
      | zero =>
        simp only [List.range_one, List.foldl_cons, List.foldl_nil, zero_mul, zero_add, min_self]
        refine ⟨fun i hi => ?_, ⟨0, by omega, by simp⟩⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simp
      | succ m' =>
        obtain ⟨hle, ⟨i₀, hi₀, heq⟩⟩ := ih (by omega) (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set v := (List.range (m' + 1)).foldl
          (fun acc i => min acc (mat.getD (i * r + perm.getD i r) 0))
          (mat.getD (perm.getD 0 r) 0)
        refine ⟨fun i hi => ?_, ?_⟩
        · by_cases hlt : i < m' + 1
          · exact (min_le_left _ _).trans (hle i hlt)
          · have hi' : i = m' + 1 := by omega
            subst hi'
            exact min_le_right _ _
        · by_cases hcm : v ≤ mat.getD ((m' + 1) * r + perm.getD (m' + 1) r) 0
          · rw [min_eq_left hcm]; exact ⟨i₀, by omega, heq⟩
          · rw [min_eq_right (le_of_not_ge hcm)]; exact ⟨m' + 1, by omega, rfl⟩
  exact hfold r le_rfl hr

/-- Total number of strictly positive entries in a flat `r × r` matrix. -/
private def posEntryCount (r : ℕ) (mat : List ℕ) : ℕ :=
  ((Finset.range (r * r)).filter fun k => 0 < mat.getD k 0).card

/-- Correctness of `decompMatrix`: on any `Δ`-regular flat `r × r` matrix with a valid
`RoutingTable` for `t` (`r = 2^t`), `decompMatrix r tbl.2 mat` returns a list of weighted entries
from `tbl.2` whose weighted sum reproduces every cell of `mat` and whose total weight equals
`Δ`. -/
theorem decompMatrix_spec {tbl : RoutingTable} (htbl : ValidRoutingTable tbl)
    {Δ : ℕ} {mat : List ℕ}
    (hrow : ∀ i < 2 ^ tbl.1, matRowSum (2 ^ tbl.1) mat i = Δ)
    (hcol : ∀ j < 2 ^ tbl.1, matColSum (2 ^ tbl.1) mat j = Δ) :
    let r := 2 ^ tbl.1
    let res := decompMatrix r tbl.2 mat
    (∀ p ∈ res, 0 < p.1 ∧ p.2 ∈ tbl.2) ∧
    (res.map Prod.fst).sum = Δ ∧
    ∀ i < r, ∀ j < r,
      (res.map fun p => if p.2.1.getD i r = j then p.1 else 0).sum = mat.getD (i * r + j) 0 := by
  set r := 2 ^ tbl.1
  have hr : 0 < r := Nat.two_pow_pos tbl.1
  have hvalid_perm (e : RoutingEntry) (he : e ∈ tbl.2) :
      e.1.length = r ∧ (∀ i < r, e.1.getD i r < r) ∧
      (∀ i < r, ∀ i' < r, e.1.getD i r = e.1.getD i' r → i = i') := by
    obtain ⟨hl1, _, _, hbd, _, hend, _, hinj⟩ := htbl.2.1 e he
    refine ⟨hl1, ?_, ?_⟩
    · intro i hi
      rw [← hend i hi]
      exact hbd i hi (2 * tbl.1) le_rfl
    · intro i hi i' hi' h
      rw [← hend i hi, ← hend i' hi'] at h
      exact hinj (2 * tbl.1) le_rfl i hi i' hi' h
  have hvalid_surj (e : RoutingEntry) (he : e ∈ tbl.2) (j : ℕ) (hj : j < r) :
      ∃! i : Fin r, e.1.getD i.val r = j := by
    obtain ⟨_, hbd, hinj⟩ := hvalid_perm e he
    let f : Fin r → Fin r := fun i => ⟨e.1.getD i.val r, hbd i.val i.isLt⟩
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp fun i₁ i₂ h =>
      Fin.ext (hinj i₁.val i₁.isLt i₂.val i₂.isLt (congrArg Fin.val h))
    obtain ⟨i, hi⟩ := hf_bij.2 ⟨j, hj⟩
    refine ⟨i, congrArg Fin.val hi, fun i' hi' => ?_⟩
    exact hf_bij.1 (Fin.ext (hi'.trans (congrArg Fin.val hi).symm))
  have hinv : ∀ m : ℕ,
      let st := (decompStep r tbl.2)^[m] (mat, [])
      ∃ δ : ℕ,
        (∀ i < r, matRowSum r st.1 i = δ) ∧
        (∀ j < r, matColSum r st.1 j = δ) ∧
        (∀ p ∈ st.2, 0 < p.1 ∧ p.2 ∈ tbl.2) ∧
        δ + (st.2.map Prod.fst).sum = Δ ∧
        (∀ i < r, ∀ j < r,
          st.1.getD (i * r + j) 0 +
            (st.2.map fun p => if p.2.1.getD i r = j then p.1 else 0).sum =
            mat.getD (i * r + j) 0) ∧
        (δ = 0 ∨ posEntryCount r st.1 + m ≤ r * r) := by
    intro m
    induction m with
    | zero =>
      refine ⟨Δ, hrow, hcol, by simp, by simp, by simp, ?_⟩
      right
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      simpa [posEntryCount, Finset.card_range] using
        Finset.card_filter_le (Finset.range (r * r)) (fun k => 0 < mat.getD k 0)
    | succ m ih =>
      obtain ⟨δ, hR, hC, hmem, hsumW, hcell, hprog⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (decompStep r tbl.2)^[m] (mat, [])
      by_cases hδ0 : δ = 0
      · subst hδ0
        have hall0 : ∀ i < r, ∀ j < r, st.1.getD (i * r + j) 0 = 0 := by
          intro i hi j hj
          have hri := hR i hi
          rw [matRowSum_eq_finset] at hri
          exact (Finset.sum_eq_zero_iff.mp hri) j (Finset.mem_range.mpr hj)
        have hfind_none : tbl.2.find? (fun e => permPositive r st.1 e.1) = none := by
          rw [List.find?_eq_none]
          intro e he
          simp only [permPositive, List.all_eq_true, List.mem_range, decide_eq_true_eq, not_forall]
          refine ⟨0, hr, ?_⟩
          have he0 := (hvalid_perm e he).2.1 0 hr
          rw [hall0 0 hr _ he0]
          omega
        simp only [decompStep, hfind_none]
        exact ⟨0, hR, hC, hmem, hsumW, hcell, Or.inl rfl⟩
      · have hδpos : 0 < δ := Nat.pos_of_ne_zero hδ0
        obtain ⟨π, hπpos⟩ := exists_perm_pos_of_regular hδpos hR hC
        obtain ⟨e₀, he₀_mem, he₀_eq⟩ := htbl.2.2 π
        have he₀_pos : permPositive r st.1 e₀.1 = true := by
          simp only [permPositive, List.all_eq_true, List.mem_range, decide_eq_true_eq]
          intro i hi
          have hget : e₀.1.getD i r = (π ⟨i, hi⟩).val := by
            rw [he₀_eq, List.getD_eq_getElem _ _ (by simp [r, hi]), List.getElem_ofFn]
          rw [hget]
          exact hπpos ⟨i, hi⟩
        cases hfind : tbl.2.find? (fun e => permPositive r st.1 e.1) with
        | none =>
          have := List.find?_eq_none.mp hfind e₀ he₀_mem
          simp [he₀_pos] at this
        | some e =>
          have he_mem : e ∈ tbl.2 := List.mem_of_find?_eq_some hfind
          have he_pos : ∀ i < r, 0 < st.1.getD (i * r + e.1.getD i r) 0 := by
            have := List.find?_some hfind
            simpa only [permPositive, List.all_eq_true, List.mem_range,
              decide_eq_true_eq] using this
          set w := permMinWeight r st.1 e.1
          obtain ⟨hw_le, ⟨i₀, hi₀, hw_eq⟩⟩ := permMinWeight_spec hr st.1 e.1
          have hw_pos : 0 < w := by
            change 0 < permMinWeight r st.1 e.1
            rw [hw_eq]
            exact he_pos i₀ hi₀
          have hw_le_δ : w ≤ δ := by
            have h1 := hw_le 0 hr
            have h2 : st.1.getD (0 * r + e.1.getD 0 r) 0 ≤ matRowSum r st.1 0 := by
              rw [matRowSum_eq_finset]
              exact Finset.single_le_sum (f := fun j => st.1.getD (0 * r + j) 0)
                (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr ((hvalid_perm e he_mem).2.1 0 hr))
            have h3 := hR 0 hr
            omega
          simp only [decompStep, hfind]
          have hsub_get (i j : ℕ) (hi : i < r) (hj : j < r) :
              (subPermWeight r w e.1 st.1).getD (i * r + j) 0 =
                if e.1.getD i r = j then st.1.getD (i * r + j) 0 - w
                else st.1.getD (i * r + j) 0 := by
            unfold subPermWeight
            have hlt : i * r + j < r * r := by nlinarith
            rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
            have hdiv : (i * r + j) / r = i := by
              rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hj, Nat.add_zero]
            have hmod : (i * r + j) % r = j := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
            simp only [hdiv, hmod]
          refine ⟨δ - w, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            rw [matRowSum_eq_finset]
            have hpi := (hvalid_perm e he_mem).2.1 i hi
            have hsum_add : (∑ j ∈ Finset.range r,
                (subPermWeight r w e.1 st.1).getD (i * r + j) 0) + w =
                matRowSum r st.1 i := by
              rw [matRowSum_eq_finset]
              have hsplit : ∑ j ∈ Finset.range r,
                  (subPermWeight r w e.1 st.1).getD (i * r + j) 0 +
                  ∑ j ∈ Finset.range r, (if e.1.getD i r = j then w else 0) =
                  ∑ j ∈ Finset.range r, st.1.getD (i * r + j) 0 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjr : j < r := Finset.mem_range.mp hj
                rw [hsub_get i j hi hjr]
                split_ifs with hej
                · subst hej; have := hw_le i hi; omega
                · omega
              have hsingle : ∑ j ∈ Finset.range r, (if e.1.getD i r = j then w else 0) = w := by
                rw [Finset.sum_eq_single (e.1.getD i r)]
                · simp only [↓reduceIte]
                · intro j _ hne; simp only [hne.symm, ↓reduceIte]
                · intro h; exact (h (Finset.mem_range.mpr hpi)).elim
              omega
            have := hR i hi
            change (∑ j ∈ Finset.range r, (subPermWeight r w e.1 st.1).getD (i * r + j) 0) = δ - w
            omega
          · intro j hj
            rw [matColSum_eq_finset]
            obtain ⟨i₁, hi₁_eq, hi₁_uniq⟩ := hvalid_surj e he_mem j hj
            have hsum_add : (∑ i ∈ Finset.range r,
                (subPermWeight r w e.1 st.1).getD (i * r + j) 0) + w =
                matColSum r st.1 j := by
              rw [matColSum_eq_finset]
              have hsplit : ∑ i ∈ Finset.range r,
                  (subPermWeight r w e.1 st.1).getD (i * r + j) 0 +
                  ∑ i ∈ Finset.range r, (if e.1.getD i r = j then w else 0) =
                  ∑ i ∈ Finset.range r, st.1.getD (i * r + j) 0 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hir : i < r := Finset.mem_range.mp hi
                rw [hsub_get i j hir hj]
                split_ifs with hej
                · rw [← hej]; have := hw_le i hir; omega
                · omega
              have hsingle : ∑ i ∈ Finset.range r, (if e.1.getD i r = j then w else 0) = w := by
                rw [Finset.sum_eq_single i₁.val]
                · simp only [hi₁_eq, ↓reduceIte]
                · intro i hi hne
                  have hir : i < r := Finset.mem_range.mp hi
                  have hne' : e.1.getD i r ≠ j := fun h =>
                    hne (congrArg Fin.val (hi₁_uniq ⟨i, hir⟩ h))
                  simp only [hne', ↓reduceIte]
                · intro h; exact (h (Finset.mem_range.mpr i₁.isLt)).elim
              omega
            have := hC j hj
            change (∑ i ∈ Finset.range r, (subPermWeight r w e.1 st.1).getD (i * r + j) 0) = δ - w
            omega
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hw_pos, he_mem⟩
            · exact hmem p hp
          · simp only [List.map_cons, List.sum_cons]
            omega
          · intro i hi j hj
            simp only [List.map_cons, List.sum_cons]
            rw [hsub_get i j hi hj]
            have hc := hcell i hi j hj
            split_ifs with hej
            · subst hej; have := hw_le i hi; omega
            · omega
          · right
            have hprog' : posEntryCount r st.1 + m ≤ r * r := by
              rcases hprog with h0 | hle
              · exact (hδ0 h0).elim
              · exact hle
            have hss : (Finset.range (r * r)).filter
                  (fun k => 0 < (subPermWeight r w e.1 st.1).getD k 0) ⊂
                (Finset.range (r * r)).filter (fun k => 0 < st.1.getD k 0) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun k hk => ?_, fun heq => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
                have hdiv : k / r < r := Nat.div_lt_of_lt_mul hk.1
                have hmod : k % r < r := Nat.mod_lt k hr
                have hdm : k / r * r + k % r = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k r
                have hget := hsub_get (k / r) (k % r) hdiv hmod
                rw [hdm] at hget
                rw [hget] at hk
                refine ⟨hk.1, ?_⟩
                split_ifs at hk <;> omega
              · set k₀ := i₀ * r + e.1.getD i₀ r
                have hj₀ : e.1.getD i₀ r < r := (hvalid_perm e he_mem).2.1 i₀ hi₀
                have hk₀_lt : k₀ < r * r := by dsimp only [k₀]; nlinarith
                have hk₀_in : k₀ ∈ (Finset.range (r * r)).filter (fun k => 0 < st.1.getD k 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀_lt, he_pos i₀ hi₀⟩
                rw [← heq] at hk₀_in
                have hk₀_pos : 0 < (subPermWeight r w e.1 st.1).getD k₀ 0 :=
                  (Finset.mem_filter.mp hk₀_in).2
                rw [hsub_get i₀ (e.1.getD i₀ r) hi₀ hj₀] at hk₀_pos
                simp only [↓reduceIte] at hk₀_pos
                have hw_eq' : w = st.1.getD (i₀ * r + e.1.getD i₀ r) 0 := hw_eq
                omega
            have hcard_lt : posEntryCount r (subPermWeight r w e.1 st.1) < posEntryCount r st.1 :=
              Finset.card_lt_card hss
            change posEntryCount r (subPermWeight r w e.1 st.1) + (m + 1) ≤ r * r
            omega
  obtain ⟨δ, hR, _, hmem, hsumW, hcell, hprog⟩ := hinv (r * r)
  have hδ0 : δ = 0 := by
    rcases hprog with h0 | hle
    · exact h0
    · have hcnt0 : posEntryCount r ((decompStep r tbl.2)^[r * r] (mat, [])).1 = 0 := by omega
      have h0_all : ∀ k < r * r, ((decompStep r tbl.2)^[r * r] (mat, [])).1.getD k 0 = 0 := by
        intro k hk
        by_contra hne
        have hmem_k : k ∈ (Finset.range (r * r)).filter
            (fun k => 0 < ((decompStep r tbl.2)^[r * r] (mat, [])).1.getD k 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Nat.pos_of_ne_zero hne⟩
        have hpos_c : 0 < posEntryCount r ((decompStep r tbl.2)^[r * r] (mat, [])).1 :=
          Finset.card_pos.mpr ⟨k, hmem_k⟩
        omega
      have hr0 := hR 0 hr
      rw [matRowSum_eq_finset] at hr0
      rw [← hr0]
      exact Finset.sum_eq_zero fun j hj =>
        h0_all (0 * r + j) (by have := Finset.mem_range.mp hj; nlinarith)
  subst hδ0
  refine ⟨hmem, by simpa [decompMatrix] using hsumW, fun i hi j hj => ?_⟩
  have hc := hcell i hi j hj
  have h0ij : ((decompStep r tbl.2)^[r * r] (mat, [])).1.getD (i * r + j) 0 = 0 := by
    have hr_i := hR i hi
    rw [matRowSum_eq_finset] at hr_i
    exact (Finset.sum_eq_zero_iff.mp hr_i) j (Finset.mem_range.mpr hj)
  dsimp only [decompMatrix]
  omega

/-! ### Polynomial-time certificates for `padMatrix` and `decompMatrix` -/

/-- Computing `padMatrix` is polynomial-time when `r` is in unary and `Δ`, `mat` are in binary. -/
theorem computableInPolyTime_padMatrix :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => padMatrix p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair encUnary encNat) (encList encNat)
  have hRowSum : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => matRowSum p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) encUnary) encNat := by
    unfold matRowSum
    have hmap : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × ℕ =>
          (List.range p.1.1).map fun j => p.1.2.getD (p.2 * p.1.1 + j) 0)
        (encPair (encPair encUnary (encList encNat)) encUnary) (encList encNat) := by
      polytime
    exact ComputableInPolyTime.binary_sum.comp hmap
  have hColSum : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => matColSum p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) encUnary) encNat := by
    unfold matColSum
    have hmap : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × ℕ =>
          (List.range p.1.1).map fun i => p.1.2.getD (i * p.1.1 + p.2) 0)
        (encPair (encPair encUnary (encList encNat)) encUnary) (encList encNat) := by
      polytime
    exact ComputableInPolyTime.binary_sum.comp hmap
  have hStep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => padStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) (encList encNat)) encUnary) (encList encNat) := by
    let encS := encPair (encPair (encPair encUnary encNat) (encList encNat)) encUnary
    have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.1.1) encS encUnary := by
      polytime
    have hΔ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.1.2) encS encNat := by
      polytime
    have hmat : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.2) encS
        (encList encNat) := by polytime
    have hidx : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.2) encS encUnary := by
      polytime
    have hi : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.2 / p.1.1.1) encS
        encUnary := by polytime
    have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.2 % p.1.1.1) encS
        encUnary := by polytime
    have hR := hRowSum.comp ((hr.prod hmat).prod hi)
    have hC := hColSum.comp ((hr.prod hmat).prod hj)
    have hdefR := ComputableInPolyTime.binary_sub' hΔ hR
    have hdefC := ComputableInPolyTime.binary_sub' hΔ hC
    have hadd : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List ℕ) × ℕ =>
          min (p.1.1.2 - matRowSum p.1.1.1 p.1.2 (p.2 / p.1.1.1))
            (p.1.1.2 - matColSum p.1.1.1 p.1.2 (p.2 % p.1.1.1))) encS encNat := by
      have hmin : (fun p : ((ℕ × ℕ) × List ℕ) × ℕ =>
          min (p.1.1.2 - matRowSum p.1.1.1 p.1.2 (p.2 / p.1.1.1))
            (p.1.1.2 - matColSum p.1.1.1 p.1.2 (p.2 % p.1.1.1))) =
          fun p => if decide (p.1.1.2 - matRowSum p.1.1.1 p.1.2 (p.2 / p.1.1.1) <
            p.1.1.2 - matColSum p.1.1.1 p.1.2 (p.2 % p.1.1.1)) = true
            then p.1.1.2 - matRowSum p.1.1.1 p.1.2 (p.2 / p.1.1.1)
            else p.1.1.2 - matColSum p.1.1.1 p.1.2 (p.2 % p.1.1.1) := by
        funext p; simp only [decide_eq_true_eq]; split_ifs <;> omega
      rw [hmin]
      exact ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hdefR hdefC) hdefR hdefC
    have hrange : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => List.range (p.1.1.1 * p.1.1.1)) encS
        (encList encUnary) := by polytime
    unfold padStep
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hk : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.2)
        (encPair encS encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hidx' := hidx.comp (ComputableInPolyTime.fst encS encUnary)
    have hmat' := hmat.comp (ComputableInPolyTime.fst encS encUnary)
    have hadd' := hadd.comp (ComputableInPolyTime.fst encS encUnary)
    have hget : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.2 0)
        (encPair encS encUnary) encNat := by
      have := ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) (0 : ℕ)
      exact this.comp (hmat'.prod hk)
    have hcond := hk.decide_eq' hidx'
    refine (ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.binary_add' hget hadd') hget).of_enc_eq fun q => ?_
    simp [decide_eq_true_eq]
  let inv (p : (ℕ × ℕ) × List ℕ) (consumed : List ℕ) (mat : List ℕ) : Prop :=
    mat.length ≤ p.2.length + p.1.1 * p.1.1 ∧
    ∀ a ∈ mat, (encNat a).length ≤
      (encList encNat p.2).length + consumed.length * ((encNat p.1.2).length + 1)
  let sz (p : (ℕ × ℕ) × List ℕ) : ℕ :=
    (p.2.length + p.1.1 * p.1.1) *
      (2 * ((encList encNat p.2).length +
        (p.1.1 * p.1.1) * ((encNat p.1.2).length + 1)) + 1)
  have hsz : PolyBounded (fun p => (encIn p).length) sz := by
    refine PolyBounded.of_forall_le 10 5 fun p => ?_
    set L := (encIn p).length
    have hL1 : p.1.1 ≤ L := by
      have h1 : (encPair encUnary encNat p.1).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have h2 : (encUnary p.1.1).length ≤ (encPair encUnary encNat p.1).length := by
        simp only [length_encPair]; omega
      simpa only [encUnary_apply, List.length_replicate] using h2.trans h1
    have hL2 : (encNat p.1.2).length ≤ L := by
      have h1 : (encPair encUnary encNat p.1).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have h2 : (encNat p.1.2).length ≤ (encPair encUnary encNat p.1).length := by
        simp only [length_encPair]; omega
      exact h2.trans h1
    have hL3 : (encList encNat p.2).length ≤ L := by
      simp only [L, encIn, length_encPair]; omega
    have hL4 : p.2.length ≤ L :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2).trans hL3
    have hA : p.2.length + p.1.1 * p.1.1 ≤ 2 * (L + 1) ^ 2 := by nlinarith
    have hB : 2 * ((encList encNat p.2).length +
        (p.1.1 * p.1.1) * ((encNat p.1.2).length + 1)) + 1 ≤ 5 * (L + 1) ^ 3 := by
      have hmul : (p.1.1 * p.1.1) * ((encNat p.1.2).length + 1) ≤ (L + 1) ^ 2 * (L + 1) :=
        Nat.mul_le_mul (by nlinarith) (by omega)
      nlinarith
    have hprod := Nat.mul_le_mul hA hB
    simpa only [sz] using hprod.trans (by ring_nf; omega)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPair encUnary encNat) (encB := encList encNat)
    (encA := encUnary) (encL := encList encUnary)
    (par := Prod.fst) (list := fun p => List.range (p.1.1 * p.1.1)) (init := Prod.snd)
    (step := fun par mat idx => padStep par.1 par.2 mat idx)
    (ComputableInPolyTime.fst _ _) (by polytime) (ComputableInPolyTime.snd _ _) hStep
    inv
    (fun p => ⟨by omega, fun a ha => by
      simpa using SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        p.2 a ha⟩)
    (fun p consumed mat idx _ hinv => by
      refine ⟨by simp [padStep], fun a ha => ?_⟩
      simp only [padStep, List.mem_map, List.mem_range] at ha
      obtain ⟨k, _, rfl⟩ := ha
      have hget : (encNat (mat.getD k 0)).length ≤
          (encList encNat p.2).length + consumed.length * ((encNat p.1.2).length + 1) := by
        by_cases hk : k < mat.length
        · rw [List.getD_eq_getElem _ _ hk]; exact hinv.2 _ (List.getElem_mem hk)
        · rw [List.getD_eq_default _ _ (by omega)]; simp [encNat_apply]
      split_ifs
      · have hadd : min (p.1.2 - matRowSum p.1.1 mat (idx / p.1.1))
            (p.1.2 - matColSum p.1.1 mat (idx % p.1.1)) ≤ p.1.2 :=
          (min_le_left _ _).trans (Nat.sub_le _ _)
        have hlenAdd := length_encNat_add_le_add (mat.getD k 0)
          (min (p.1.2 - matRowSum p.1.1 mat (idx / p.1.1))
            (p.1.2 - matColSum p.1.1 mat (idx % p.1.1)))
        have hlenMin := length_encNat_mono hadd
        simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega)
    hsz
    (fun p consumed mat hpref hinv => by
      have hcl : consumed.length ≤ p.1.1 * p.1.1 := by
        simpa using hpref.length_le
      have hb : ∀ a ∈ mat, (encNat a).length ≤
          (encList encNat p.2).length + (p.1.1 * p.1.1) * ((encNat p.1.2).length + 1) :=
        fun a ha => (hinv.2 a ha).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcl) _)
      dsimp only [sz]
      exact (length_encList_le encNat mat hb).trans (Nat.mul_le_mul_right _ hinv.1))
  exact hfold.1

private theorem computableInPolyTime_listGetD_dyn {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) (d x)) encIn encA := by
  have h := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.getElem? hl hidx) hd
  simpa only [List.getD_eq_getElem?_getD] using h

private theorem permMinWeight_le_init (r : ℕ) (mat perm : List ℕ) :
    permMinWeight r mat perm ≤ mat.getD (perm.getD 0 r) 0 := by
  have hle : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc i => min acc (mat.getD (i * r + perm.getD i r) 0)) init ≤ init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons a l ih => intro init; exact (ih _).trans (min_le_left _ _)
  exact hle (List.range r) _

/-- Computing `decompMatrix` is polynomial-time when `r` is in unary and `entries`, `mat` use
their standard binary/list encodings. -/
theorem computableInPolyTime_decompMatrix :
    ComputableInPolyTime
      (fun p : (ℕ × List RoutingEntry) × List ℕ => decompMatrix p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRoutingEntry)) (encList encNat))
      (encList (encPair encNat encRoutingEntry)) := by
  let encP := encPair encUnary (encList encRoutingEntry)
  let encIn := encPair encP (encList encNat)
  let encSt := encPair (encList encNat) (encList (encPair encNat encRoutingEntry))
  let encM := encPair (encPair encUnary (encList encNat)) (encList encNat)
  have hCell : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        q.1.1.2.getD (q.2 * q.1.1.1 + q.1.2.getD q.2 q.1.1.1) 0)
      (encPair encM encUnary) encNat := by
    have hq1 : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1)
        (encPair encM encUnary) encM := ComputableInPolyTime.fst _ _
    have hq11 : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.1)
        (encPair encM encUnary) (encPair encUnary (encList encNat)) :=
      (ComputableInPolyTime.fst _ _).comp hq1
    have hr : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.1.1)
        (encPair encM encUnary) encUnary := (ComputableInPolyTime.fst _ _).comp hq11
    have hmat : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.1.2)
        (encPair encM encUnary) (encList encNat) := (ComputableInPolyTime.snd _ _).comp hq11
    have hperm : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.2)
        (encPair encM encUnary) (encList encNat) := (ComputableInPolyTime.snd _ _).comp hq1
    have hi : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.2)
        (encPair encM encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hir : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.2 * q.1.1.1)
        (encPair encM encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul.comp (hi.prod hr))
    have hpget := computableInPolyTime_listGetD_dyn hperm hi
      (ComputableInPolyTime.unary_to_binary.comp hr)
    exact ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0 hmat
      (ComputableInPolyTime.binary_add' hir hpget)
  have hM_r : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1) encM encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hM_mat : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2) encM
      (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hM_perm : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2) encM
      (encList encNat) := ComputableInPolyTime.snd _ _
  have hPermPos : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => permPositive p.1.1 p.1.2 p.2) encM encBool := by
    unfold permPositive
    exact ComputableInPolyTime.allWith
      (htest := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hCell)
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hM_r)
  have hPermMin : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => permMinWeight p.1.1 p.1.2 p.2) encM encNat := by
    unfold permMinWeight
    have hinit : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × List ℕ => p.1.2.getD (p.2.getD 0 p.1.1) 0) encM encNat := by
      have hp0 := computableInPolyTime_listGetD_dyn hM_perm (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.unary_to_binary.comp hM_r)
      exact ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0 hM_mat hp0
    have hstep : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ =>
          min q.1.2 (q.1.1.1.2.getD (q.2 * q.1.1.1.1 + q.1.1.2.getD q.2 q.1.1.1.1) 0))
        (encPair (encPair encM encNat) encUnary) encNat := by
      have hacc : ComputableInPolyTime
          (fun q : (((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair encM encNat) encUnary) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hc := hCell.comp (((ComputableInPolyTime.fst encM encNat).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
      have heq : (fun q : (((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ =>
          min q.1.2 (q.1.1.1.2.getD (q.2 * q.1.1.1.1 + q.1.1.2.getD q.2 q.1.1.1.1) 0)) =
          fun q => if decide (q.1.2 <
            q.1.1.1.2.getD (q.2 * q.1.1.1.1 + q.1.1.2.getD q.2 q.1.1.1.1) 0) = true
            then q.1.2 else q.1.1.1.2.getD (q.2 * q.1.1.1.1 + q.1.1.2.getD q.2 q.1.1.1.1) 0 := by
        funext q; simp only [decide_eq_true_eq]; split_ifs <;> omega
      rw [heq]
      exact ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hacc hc) hacc hc
    exact (ComputableInPolyTime.foldlWith_spec
      (encIn := encM) (encP := encM) (encB := encNat) (encA := encUnary) (encL := encList encUnary)
      (par := id) (list := fun p => List.range p.1.1)
      (init := fun p => p.1.2.getD (p.2.getD 0 p.1.1) 0)
      (step := fun p acc i => min acc (p.1.2.getD (i * p.1.1 + p.2.getD i p.1.1) 0))
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hM_r) hinit hstep
      (fun p _ acc => (encNat acc).length ≤ (encList encNat p.1.2).length)
      (fun p => by
        by_cases hk : p.2.getD 0 p.1.1 < p.1.2.length
        · rw [List.getD_eq_getElem _ _ hk]
          exact SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            p.1.2 _ (List.getElem_mem hk)
        · rw [List.getD_eq_default _ _ (by omega)]; simp [encNat_apply])
      (fun _ _ acc _ _ hacc => (length_encNat_mono (min_le_left _ _)).trans hacc)
      (size := fun p => (encM p).length) .self
      (fun p _ _ _ hacc => hacc.trans (by simp only [encM, length_encPair]; omega))).1
  have hSub : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => subPermWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat))
      (encList encNat) := by
    let encSub := encPair (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat)
    have hSub_r : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => p.1.1.1) encSub encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    unfold subPermWeight
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul.comp (hSub_r.prod hSub_r))) ?_
    have hq1 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1) (encPair encSub encUnary) encSub :=
      ComputableInPolyTime.fst _ _
    have hq11 := (ComputableInPolyTime.fst _ _).comp hq1
    have hq111 := (ComputableInPolyTime.fst _ _).comp hq11
    have hr : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.1)
        (encPair encSub encUnary) encUnary := (ComputableInPolyTime.fst _ _).comp hq111
    have hw : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.2)
        (encPair encSub encUnary) encNat := (ComputableInPolyTime.snd _ _).comp hq111
    have hperm : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.2)
        (encPair encSub encUnary) (encList encNat) := (ComputableInPolyTime.snd _ _).comp hq11
    have hmat : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.2)
        (encPair encSub encUnary) (encList encNat) := (ComputableInPolyTime.snd _ _).comp hq1
    have hidx : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.2)
        (encPair encSub encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hi : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.2 / q.1.1.1.1)
        (encPair encSub encUnary) encUnary :=
      ComputableInPolyTime.unary_div.comp (hidx.prod hr)
    have hj : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.2 % q.1.1.1.1)
        (encPair encSub encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mod.comp (hidx.prod hr))
    have hval : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 0)
        (encPair encSub encUnary) encNat :=
      (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) (0 : ℕ)).comp
        (hmat.prod hidx)
    have hpget := computableInPolyTime_listGetD_dyn hperm hi
      (ComputableInPolyTime.unary_to_binary.comp hr)
    refine (ComputableInPolyTime.ite (hpget.decide_eq' hj)
      (ComputableInPolyTime.binary_sub' hval hw) hval).of_enc_eq fun q => ?_
    simp [decide_eq_true_eq]
  have hStep : ComputableInPolyTime
      (fun q : (ℕ × List RoutingEntry) × (List ℕ × List (ℕ × RoutingEntry)) =>
        decompStep q.1.1 q.1.2 q.2)
      (encPair encP encSt) encSt := by
    let Q := (ℕ × List RoutingEntry) × (List ℕ × List (ℕ × RoutingEntry))
    let T := Q × RoutingEntry
    let encQ := encPair encP encSt
    have hQ_ent : ComputableInPolyTime (fun q : Q => q.1.2) encQ (encList encRoutingEntry) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have ht1 : ComputableInPolyTime (fun t : T => t.1) (encPair encQ encRoutingEntry) encQ :=
      ComputableInPolyTime.fst _ _
    have ht11 := (ComputableInPolyTime.fst _ _).comp ht1
    have ht12 := (ComputableInPolyTime.snd _ _).comp ht1
    have hr : ComputableInPolyTime (fun t : T => t.1.1.1)
        (encPair encQ encRoutingEntry) encUnary := (ComputableInPolyTime.fst _ _).comp ht11
    have hmat : ComputableInPolyTime (fun t : T => t.1.2.1)
        (encPair encQ encRoutingEntry) (encList encNat) := (ComputableInPolyTime.fst _ _).comp ht12
    have hacc : ComputableInPolyTime (fun t : T => t.1.2.2)
        (encPair encQ encRoutingEntry)
        (encList (encPair encNat encRoutingEntry)) := (ComputableInPolyTime.snd _ _).comp ht12
    have he : ComputableInPolyTime (fun t : T => t.2)
        (encPair encQ encRoutingEntry) encRoutingEntry := ComputableInPolyTime.snd _ _
    have he1 : ComputableInPolyTime (fun t : T => t.2.1)
        (encPair encQ encRoutingEntry) (encList encNat) := (ComputableInPolyTime.fst _ _).comp he
    have hfind : ComputableInPolyTime
        (fun q : Q => q.1.2.find? fun e => permPositive q.1.1 q.2.1 e.1)
        encQ (encOption encRoutingEntry) :=
      ComputableInPolyTime.findWithInput hQ_ent (hPermPos.comp ((hr.prod hmat).prod he1))
    have hbody : ComputableInPolyTime
        (fun t : T =>
          let w := permMinWeight t.1.1.1 t.1.2.1 t.2.1
          (subPermWeight t.1.1.1 w t.2.1 t.1.2.1, (w, t.2) :: t.1.2.2))
        (encPair encQ encRoutingEntry) encSt := by
      have hw := hPermMin.comp ((hr.prod hmat).prod he1)
      have hnewMat := hSub.comp (((hr.prod hw).prod he1).prod hmat)
      have hnewAcc := (ComputableInPolyTime.cons (encPair encNat encRoutingEntry)).comp
        ((hw.prod he).prod hacc)
      exact hnewMat.prod hnewAcc
    have hopt := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : Q) (e : RoutingEntry) =>
        let w := permMinWeight q.1.1 q.2.1 e.1
        (subPermWeight q.1.1 w e.1 q.2.1, (w, e) :: q.2.2))
      hfind (ComputableInPolyTime.snd encP encSt) hbody
    refine hopt.of_enc_eq fun q => ?_
    unfold decompStep
    cases q.1.2.find? (fun e => permPositive q.1.1 q.2.1 e.1) <;> rfl
  let inv (p : (ℕ × List RoutingEntry) × List ℕ) (i : ℕ)
      (st : List ℕ × List (ℕ × RoutingEntry)) : Prop :=
    st.1.length ≤ p.2.length + p.1.1 * p.1.1 ∧
    (∀ a ∈ st.1, (encNat a).length ≤ (encList encNat p.2).length) ∧
    st.2.length ≤ i ∧
    (∀ q ∈ st.2, (encNat q.1).length ≤ (encList encNat p.2).length ∧ q.2 ∈ p.1.2)
  have hIn_r : ComputableInPolyTime
      (fun p : (ℕ × List RoutingEntry) × List ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encIn) (encPar := encP) (encState := encSt)
    (par := Prod.fst) (count := fun p => p.1.1 * p.1.1) (init := fun p => (p.2, []))
    (step := fun par st => decompStep par.1 par.2 st)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.unary_mul.comp (hIn_r.prod hIn_r))
    ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const [])) hStep
    inv
    (fun p => ⟨by dsimp only; omega, fun a ha =>
      SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) p.2 a ha,
      by simp, by simp⟩)
    (fun p i st _ hinv => by
      unfold decompStep
      cases hf : p.1.2.find? (fun e => permPositive p.1.1 st.1 e.1) with
      | none => exact ⟨hinv.1, hinv.2.1, by dsimp only; omega, hinv.2.2.2⟩
      | some e =>
        have he_mem : e ∈ p.1.2 := List.mem_of_find?_eq_some hf
        have hget_le (k : ℕ) : (encNat (st.1.getD k 0)).length ≤ (encList encNat p.2).length := by
          by_cases hk : k < st.1.length
          · rw [List.getD_eq_getElem _ _ hk]; exact hinv.2.1 _ (List.getElem_mem hk)
          · rw [List.getD_eq_default _ _ (by omega)]; simp [encNat_apply]
        have hw_le : (encNat (permMinWeight p.1.1 st.1 e.1)).length ≤
            (encList encNat p.2).length :=
          (length_encNat_mono (permMinWeight_le_init p.1.1 st.1 e.1)).trans (hget_le _)
        refine ⟨by simp [subPermWeight], ?_, by simp; omega, ?_⟩
        · intro a ha
          simp only [subPermWeight, List.mem_map, List.mem_range] at ha
          obtain ⟨idx, _, rfl⟩ := ha
          split_ifs
          · exact (length_encNat_mono (Nat.sub_le _ _)).trans (hget_le idx)
          · exact hget_le idx
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨hw_le, he_mem⟩
          · exact hinv.2.2.2 q hq)
    (size := fun p => 20 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 20 3 fun _ => le_rfl)
    (fun p i st hi hinv => by
      set L := (encIn p).length
      have hLr : p.1.1 ≤ L := by
        have h1 : (encP p.1).length ≤ L := by simp only [L, encIn, length_encPair]; omega
        have h2 : (encUnary p.1.1).length ≤ (encP p.1).length := by
          simp only [encP, length_encPair]; omega
        simpa only [encUnary_apply, List.length_replicate] using h2.trans h1
      have hLe : (encList encRoutingEntry p.1.2).length ≤ L := by
        have h1 : (encP p.1).length ≤ L := by simp only [L, encIn, length_encPair]; omega
        have h2 : (encList encRoutingEntry p.1.2).length ≤ (encP p.1).length := by
          simp only [encP, length_encPair]; omega
        exact h2.trans h1
      have hLm : (encList encNat p.2).length ≤ L := by
        simp only [L, encIn, length_encPair]; omega
      have hLmL : p.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2).trans hLm
      have hst1 : (encList encNat st.1).length ≤ (L + L * L) * (2 * L + 1) := by
        have h1 := length_encList_le encNat st.1 (b := L) (fun a ha => (hinv.2.1 a ha).trans hLm)
        exact h1.trans (Nat.mul_le_mul_right _ (hinv.1.trans (by nlinarith)))
      have hst2 : (encList (encPair encNat encRoutingEntry) st.2).length ≤
          (L * L) * (2 * (3 * L + 1) + 1) := by
        have hq : ∀ q ∈ st.2, (encPair encNat encRoutingEntry q).length ≤ 3 * L + 1 := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := hinv.2.2.2 q hq
          have h1 : (encNat q.1).length ≤ L := hq1.trans hLm
          have h2 : (encRoutingEntry q.2).length ≤ L :=
            (SizedListEncoding.length_elem_le (encA := encRoutingEntry)
              (encL := encList encRoutingEntry) p.1.2 q.2 hq2).trans hLe
          simp only [length_encPair]; omega
        have hlen : st.2.length ≤ L * L := hinv.2.2.1.trans (hi.trans (by nlinarith))
        exact (length_encList_le _ st.2 hq).trans (Nat.mul_le_mul_right _ hlen)
      have h1 : (L + L * L) * (2 * L + 1) ≤ 6 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (by nlinarith : L + L * L ≤ 2 * (L + 1) ^ 2)
          (by omega : 2 * L + 1 ≤ 3 * (L + 1))).trans (by ring_nf; omega)
      have h2 : (L * L) * (2 * (3 * L + 1) + 1) ≤ 7 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (by nlinarith : L * L ≤ (L + 1) ^ 2)
          (by omega : 2 * (3 * L + 1) + 1 ≤ 7 * (L + 1))).trans (by ring_nf; omega)
      have h3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
      simp only [encSt, length_encPair]
      omega)
  exact (ComputableInPolyTime.snd _ _).comp hiter.1

end Papers.arxiv_2601_05166
