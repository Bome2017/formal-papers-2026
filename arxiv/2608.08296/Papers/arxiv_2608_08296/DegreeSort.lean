module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.GraphCSR
public import Papers.arxiv_2608_08296.Primitives
public import Papers.arxiv_2608_08296.SmallRangeSort
public import Papers.arxiv_2608_08296.ColeSort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear-Work Deterministic Degree Sort (Lemma `\ref{lem:degree-sort}`)

This module implements and verifies Lemma `\ref{lem:degree-sort}` of Hutton and Melrod
(`arXiv:2608.08296`, `main.tex` L230–240): given an `n`-vertex, `m`-edge graph (or any `n`-element
degree array summing to `2 * m`), the vertices are stable-sorted by degree deterministically on a
CREW PRAM in `O(n + m)` work and `O(log (n + 2))` depth by partitioning at threshold
`θ := Nat.clog 2 n`, sorting degrees `≤ θ` with `smallRangeSort0Prog`, and sorting degrees `> θ`
(at most `2 * m / (θ + 1)` vertices) with `coleMergeSortProg`.

## Main definitions

- `degreeSortArrayProg`: CREW PRAM linear-work stable sort of `0..n-1` by a degree array `deg`.
- `degreeSortProg`: CREW PRAM linear-work stable degree sort directly from CSR offsets `adjOff`.

## Main results

- `eval_degreeSortArrayProg`: exact CREW specification of `degreeSortArrayProg` in
  `O(n + ∑ deg)` work and `O(log (n + 2))` depth.
- `degree_sort`: **Lemma `\ref{lem:degree-sort}`** (`main.tex` L230–240) for `CSRGraph G` in
  `O(n + m)` work and `O(log (n + 2))` depth on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Pure combinatorics for thresholded degree sort -/

/-- Elements of `(List.range n).filter P` are strictly increasing with position. -/
theorem getElem_filter_range_strictMono (P : ℕ → Bool) (n : ℕ) {q₁ q₂ : ℕ}
    (hlt : q₁ < q₂) (hq₂ : q₂ < ((List.range n).filter P).length) :
    ((List.range n).filter P)[q₁]'(lt_trans hlt hq₂) < ((List.range n).filter P)[q₂]'hq₂ := by
  have hpw : ((List.range n).filter P).Pairwise (· < ·) :=
    List.Pairwise.filter P List.pairwise_lt_range
  exact (List.pairwise_iff_getElem.mp hpw) q₁ q₂ (lt_trans hlt hq₂) hq₂ hlt

/-- Every element of `(List.range n).filter P` is `< n` and satisfies `P`. -/
theorem getElem_filter_range_mem (P : ℕ → Bool) (n : ℕ) {q : ℕ}
    (hq : q < ((List.range n).filter P).length) :
    ((List.range n).filter P)[q]'hq < n ∧ P (((List.range n).filter P)[q]'hq) = true := by
  have hmem := List.getElem_mem hq
  rw [List.mem_filter, List.mem_range] at hmem
  exact hmem

/-- High-degree vertex count bound: at most `(∑ deg) / (θ + 1)` vertices have degree `> θ`. -/
theorem filterCount_gt_mul_le_sum (deg : ℕ → ℕ) (n θ : ℕ) :
    filterCount (fun i ↦ decide (θ < deg i)) n * (θ + 1) ≤ ∑ i ∈ Finset.range n, deg i := by
  rw [filterCount_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : θ < deg i
  · simp [h]
  · simp [h]

/-- `Nat.clog 2 n ≤ n` for every natural number `n`. -/
theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))

/-- Concatenating stable sorts of the `deg ≤ θ` and `deg > θ` filtered lists yields a global
`IsStableSortPerm n deg` permutation. -/
theorem isStableSortPerm_concat_threshold {n θ : ℕ} {deg lowPerm highPerm out : ℕ → ℕ}
    (hLow : IsStableSortPerm
      (filterCount (fun i ↦ decide (deg i ≤ θ)) n)
      (fun q ↦ deg (((List.range n).filter (fun i ↦ decide (deg i ≤ θ))).getD q 0))
      lowPerm)
    (hHigh : IsStableSortPerm
      (filterCount (fun i ↦ decide (θ < deg i)) n)
      (fun q ↦ deg (((List.range n).filter (fun i ↦ decide (θ < deg i))).getD q 0))
      highPerm)
    (hOutLow : ∀ p < filterCount (fun i ↦ decide (deg i ≤ θ)) n,
      out p = ((List.range n).filter (fun i ↦ decide (deg i ≤ θ))).getD (lowPerm p) 0)
    (hOutHigh : ∀ q < filterCount (fun i ↦ decide (θ < deg i)) n,
      out (filterCount (fun i ↦ decide (deg i ≤ θ)) n + q) =
        ((List.range n).filter (fun i ↦ decide (θ < deg i))).getD (highPerm q) 0) :
    IsStableSortPerm n deg out := by
  set Plo : ℕ → Bool := fun i ↦ decide (deg i ≤ θ)
  set Phi : ℕ → Bool := fun i ↦ decide (θ < deg i)
  set lowL := (List.range n).filter Plo
  set highL := (List.range n).filter Phi
  set nLow := filterCount Plo n
  set nHigh := filterCount Phi n
  have hPhiNot : Phi = fun i ↦ !(Plo i) := by
    funext i; simp only [Plo, Phi]
    by_cases h : deg i ≤ θ
    · simp [h, show ¬ θ < deg i by omega]
    · simp [h, show θ < deg i by omega]
  have hSum : nLow + nHigh = n := by
    dsimp [nLow, nHigh]; rw [hPhiNot]; exact filterCount_add_not Plo n
  have hLowLen : lowL.length = nLow := rfl
  have hHighLen : highL.length = nHigh := rfl
  have hGetLow : ∀ p (hp : p < nLow),
      out p = lowL[lowPerm p]'(hLowLen ▸ hLow.1 p hp) ∧
      out p < n ∧ deg (out p) ≤ θ := fun p hp ↦ by
    have hq : lowPerm p < lowL.length := hLowLen ▸ hLow.1 p hp
    have h1 : out p = lowL[lowPerm p]'hq := by
      rw [hOutLow p hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
    have hm := getElem_filter_range_mem Plo n hq
    exact ⟨h1, h1 ▸ hm.1, by have := hm.2; simp only [Plo, decide_eq_true_eq] at this; rwa [h1]⟩
  have hGetHigh : ∀ p (hpLo : nLow ≤ p) (hp : p < n),
      out p = highL[highPerm (p - nLow)]'(hHighLen ▸ hHigh.1 (p - nLow) (by omega)) ∧
      out p < n ∧ θ < deg (out p) := fun p hpLo hp ↦ by
    have hq : highPerm (p - nLow) < highL.length := hHighLen ▸ hHigh.1 (p - nLow) (by omega)
    have h1 : out p = highL[highPerm (p - nLow)]'hq := by
      have hh := hOutHigh (p - nLow) (by omega)
      rw [show nLow + (p - nLow) = p by omega] at hh
      rw [hh, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
    have hm := getElem_filter_range_mem Phi n hq
    exact ⟨h1, h1 ▸ hm.1, by have := hm.2; simp only [Phi, decide_eq_true_eq] at this; rwa [h1]⟩
  refine ⟨fun p hp ↦ ?_, fun v hv ↦ ?_, fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
  · by_cases h : p < nLow
    · exact (hGetLow p h).2.1
    · exact (hGetHigh p (by omega) hp).2.1
  · by_cases hd : deg v ≤ θ
    · have hPlo : Plo v = true := by simp [Plo, hd]
      have hcnt : filterCount Plo v < nLow := filterCount_lt_of_true hv hPlo
      rcases hLow.2.1 (filterCount Plo v) hcnt with ⟨p, hp, hpEq⟩
      refine ⟨p, by omega, ?_⟩
      rw [(hGetLow p hp).1]
      have hget := getElem_filter_range (P := Plo) hv hPlo
      simp only [lowL, hpEq]; exact hget
    · have hPhi : Phi v = true := by simp [Phi]; omega
      have hcnt : filterCount Phi v < nHigh := filterCount_lt_of_true hv hPhi
      rcases hHigh.2.1 (filterCount Phi v) hcnt with ⟨q, hq, hqEq⟩
      refine ⟨nLow + q, by omega, ?_⟩
      rw [(hGetHigh (nLow + q) (by omega) (by omega)).1]
      have hget := getElem_filter_range (P := Phi) hv hPhi
      have hsub : nLow + q - nLow = q := by omega
      simp only [highL, hsub, hqEq]; exact hget
  · by_cases h1 : p₁ < nLow <;> by_cases h2 : p₂ < nLow
    · have hle := hLow.2.2.1 p₁ p₂ hlt h2
      dsimp only at hle
      rwa [← hOutLow p₁ h1, ← hOutLow p₂ h2] at hle
    · have hd1 := (hGetLow p₁ h1).2.2
      have hd2 := (hGetHigh p₂ (by omega) hp₂).2.2
      omega
    · omega
    · have hle := hHigh.2.2.1 (p₁ - nLow) (p₂ - nLow) (by omega) (by omega)
      dsimp only at hle
      have h1' := hOutHigh (p₁ - nLow) (by omega)
      have h2' := hOutHigh (p₂ - nLow) (by omega)
      rw [show nLow + (p₁ - nLow) = p₁ by omega] at h1'
      rw [show nLow + (p₂ - nLow) = p₂ by omega] at h2'
      rwa [← h1', ← h2'] at hle
  · by_cases h1 : p₁ < nLow <;> by_cases h2 : p₂ < nLow
    · have hEq' : deg (lowL.getD (lowPerm p₁) 0) = deg (lowL.getD (lowPerm p₂) 0) := by
        rwa [← hOutLow p₁ h1, ← hOutLow p₂ h2]
      have hltP := hLow.2.2.2 p₁ p₂ hlt h2 hEq'
      rw [(hGetLow p₁ h1).1, (hGetLow p₂ h2).1]
      exact getElem_filter_range_strictMono Plo n hltP (hLowLen ▸ hLow.1 p₂ h2)
    · have hd1 := (hGetLow p₁ h1).2.2
      have hd2 := (hGetHigh p₂ (by omega) hp₂).2.2
      omega
    · omega
    · have h1' := hOutHigh (p₁ - nLow) (by omega)
      have h2' := hOutHigh (p₂ - nLow) (by omega)
      rw [show nLow + (p₁ - nLow) = p₁ by omega] at h1'
      rw [show nLow + (p₂ - nLow) = p₂ by omega] at h2'
      have hEq' : deg (highL.getD (highPerm (p₁ - nLow)) 0) =
          deg (highL.getD (highPerm (p₂ - nLow)) 0) := by rwa [← h1', ← h2']
      have hltP := hHigh.2.2.2 (p₁ - nLow) (p₂ - nLow) (by omega) (by omega) hEq'
      rw [(hGetHigh p₁ (by omega) (lt_trans hlt hp₂)).1, (hGetHigh p₂ (by omega) hp₂).1]
      exact getElem_filter_range_strictMono Phi n hltP
        (hHighLen ▸ hHigh.1 (p₂ - nLow) (by omega))

/-! ### CREW PRAM programs for degree sort -/

/-- Phase 1 of degree sort: compute `θ = ⌈log₂ n⌉`, partition `0..n-1` into `deg ≤ θ` and
`deg > θ`, and materialize `lowKeys`, `highVerts`, `highKeys`.
Inputs: `reg 0 = n`, `arr 0 = deg`.
Outputs: `reg 1 = θ`, `reg 3 = nLow`, `reg 4 = nHigh`, `arr 3 = partVerts`,
`arr 4 = lowKeys`, `arr 5 = highVerts`, `arr 6 = highKeys`. -/
private def degreeSortPrepProg : PRAMProg :=
  .seq (.call [.reg 0] [] [1, 2] [] ceilLog2Prog) <|
  .seq (.allocFill 1 9 (.reg 0) (.reg 9)) <|
  .seq (.allocFill 2 9 (.reg 0) (.lt (.reg 1) (.load 0 (.reg 9)))) <|
  .seq (.call [.reg 0] [1, 2] [3] [3] partitionProg) <|
  .seq (.setReg 4 (.sub (.reg 0) (.reg 3))) <|
  .seq (.allocFill 4 9 (.reg 3) (.load 0 (.load 3 (.reg 9)))) <|
  .seq (.allocFill 5 9 (.reg 4) (.load 3 (.add (.reg 3) (.reg 9)))) <|
  .allocFill 6 9 (.reg 4) (.load 0 (.load 5 (.reg 9)))

/-- Phase 2 of degree sort: call `smallRangeSort0Prog` on the low-degree bucket (`R = θ + 1`)
and `coleMergeSortProg` on the high-degree bucket. -/
private def degreeSortRunProg : PRAMProg :=
  .seq (.call [.reg 3, .add (.reg 1) (.const 1)] [3, 4] [] [7, 8, 9] smallRangeSort0Prog) <|
  .call [.reg 4] [5, 6] [] [10, 11, 12] coleMergeSortProg

/-- Phase 3 of degree sort: concatenate the sorted low and high buckets into fresh `arr 0, 1`. -/
private def degreeSortConcatProg : PRAMProg :=
  .seq (.allocFill 13 9 (.reg 0)
    (.ite (.lt (.reg 9) (.reg 3)) (.load 7 (.reg 9)) (.load 10 (.sub (.reg 9) (.reg 3))))) <|
  .seq (.allocFill 14 9 (.reg 0)
    (.ite (.lt (.reg 9) (.reg 3)) (.load 8 (.reg 9)) (.load 11 (.sub (.reg 9) (.reg 3))))) <|
  .seq (.copyArrReg 0 13) <|
  .copyArrReg 1 14

/-- CREW PRAM linear-work stable sort of `0..n-1` by a degree array `deg[0..n-1]`.
Inputs: `reg 0 = n`, `arr 0 = deg`.
Outputs (freshly allocated): `arr 0 = outVerts`, `arr 1 = outDegs`. -/
def degreeSortArrayProg : PRAMProg :=
  .seq degreeSortPrepProg <|
  .seq degreeSortRunProg <|
  degreeSortConcatProg

/-- CREW PRAM linear-work stable degree sort directly from CSR adjacency offsets `adjOff[0..n]`.
Inputs: `reg 0 = n`, `arr 0 = adjOff`.
Outputs (freshly allocated): `arr 0 = outVerts`, `arr 1 = outDegs`. -/
def degreeSortProg : PRAMProg :=
  .seq (.allocFill 1 9 (.reg 0) (.sub (.load 0 (.add (.reg 9) (.const 1))) (.load 0 (.reg 9)))) <|
  .seq (.call [.reg 0] [1] [] [2, 3] degreeSortArrayProg) <|
  .seq (.copyArrReg 0 2) <|
  .copyArrReg 1 3

/-! ### Phase proofs for `degreeSortArrayProg` -/

private theorem prep_work_le {n θ nLow nHigh Wc WP c2 c3 c6 c7 c8 : ℕ}
    (hθ : θ ≤ n) (hSum : nLow + nHigh = n)
    (hWc : Wc ≤ 12 * (θ + 1)) (hWP : WP ≤ 420 * (n + 1))
    (hc2 : c2 ≤ 6) (hc3 : c3 ≤ 6) (hc6 : c6 ≤ 6) (hc7 : c7 ≤ 6) (hc8 : c8 ≤ 6) :
    1 + 1 + Wc + (1 + max 1 n * (c2 + 1) + (1 + max 1 n * (c3 + 1) +
      (1 + 1 + WP + (3 + (1 + max 1 nLow * (c6 + 1) +
        (1 + max 1 nHigh * (c7 + 1) + (1 + max 1 nHigh * (c8 + 1)))))))) ≤
    500 * (n + 1) := by
  have h2 : max 1 n * (c2 + 1) ≤ (n + 1) * 7 := Nat.mul_le_mul (by omega) (by omega)
  have h3 : max 1 n * (c3 + 1) ≤ (n + 1) * 7 := Nat.mul_le_mul (by omega) (by omega)
  have h6 : max 1 nLow * (c6 + 1) ≤ (nLow + 1) * 7 := Nat.mul_le_mul (by omega) (by omega)
  have h7 : max 1 nHigh * (c7 + 1) ≤ (nHigh + 1) * 7 := Nat.mul_le_mul (by omega) (by omega)
  have h8 : max 1 nHigh * (c8 + 1) ≤ (nHigh + 1) * 7 := Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem prep_depth_le {θ Dc DP c2 c3 c6 c7 c8 : ℕ}
    (hDc : Dc ≤ 12 * (θ + 1)) (hDP : DP ≤ 210 * (θ + 1))
    (hc2 : c2 ≤ 6) (hc3 : c3 ≤ 6) (hc6 : c6 ≤ 6) (hc7 : c7 ≤ 6) (hc8 : c8 ≤ 6) :
    1 + 1 + Dc + (1 + c2 + 1 + (1 + c3 + 1 + (1 + 1 + DP + (3 +
      (1 + c6 + 1 + (1 + c7 + 1 + (1 + c8 + 1))))))) ≤
    270 * (θ + 1) := by omega

private theorem eval_degreeSortPrepProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (s.env 0 + 2) < 2 ^ w)
    (hdegFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hdegFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w degreeSortPrepProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = s.env 0 ∧
      s'.env 1 = Nat.clog 2 (s.env 0) ∧
      s'.env 3 = filterCount (fun i ↦ decide (s.mem (s.arrEnv 0) i ≤ Nat.clog 2 (s.env 0)))
        (s.env 0) ∧
      s'.env 4 = filterCount (fun i ↦ decide (Nat.clog 2 (s.env 0) < s.mem (s.arrEnv 0) i))
        (s.env 0) ∧
      (∀ r ∈ [3, 4, 5, 6], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ r ∈ [3, 4, 5, 6], ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (q : ℕ) (hq : q < filterCount
          (fun i ↦ decide (s.mem (s.arrEnv 0) i ≤ Nat.clog 2 (s.env 0))) (s.env 0)),
        s'.mem (s'.arrEnv 3) q =
          ((List.range (s.env 0)).filter
            (fun i ↦ decide (s.mem (s.arrEnv 0) i ≤ Nat.clog 2 (s.env 0))))[q]'hq ∧
        s'.mem (s'.arrEnv 4) q = s.mem (s.arrEnv 0) (s'.mem (s'.arrEnv 3) q)) ∧
      (∀ (q : ℕ) (hq : q < filterCount
          (fun i ↦ decide (Nat.clog 2 (s.env 0) < s.mem (s.arrEnv 0) i)) (s.env 0)),
        s'.mem (s'.arrEnv 5) q =
          ((List.range (s.env 0)).filter
            (fun i ↦ decide (Nat.clog 2 (s.env 0) < s.mem (s.arrEnv 0) i)))[q]'hq ∧
        s'.mem (s'.arrEnv 6) q = s.mem (s.arrEnv 0) (s'.mem (s'.arrEnv 5) q)) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p → (p.1 = s.arrEnv 0 ∧ p.2 < s.env 0) ∨ AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 500 * (s.env 0 + 1) ∧
      D ≤ 270 * (Nat.clog 2 (s.env 0) + 1) := by
  set n := s.env 0
  set deg := s.arrEnv 0
  set θ := Nat.clog 2 n
  set Plo : ℕ → Bool := fun i ↦ decide (s.mem deg i ≤ θ)
  set Phi : ℕ → Bool := fun i ↦ decide (θ < s.mem deg i)
  set nLow := filterCount Plo n
  set nHigh := filterCount Phi n
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hθLe : θ ≤ n := clog_two_le_self n
  have hPhiNot : Phi = fun i ↦ !(Plo i) := by
    funext i; simp only [Plo, Phi]
    by_cases h : s.mem deg i ≤ θ
    · simp [h, show ¬ θ < s.mem deg i by omega]
    · simp [h, show θ < s.mem deg i by omega]
  have hSum : nLow + nHigh = n := by
    dsimp [nLow, nHigh]; rw [hPhiNot]; exact filterCount_add_not Plo n
  have hAllocD : ∀ d, AllocUnder s.scope s.nextArr ((s.nextArr + d) :: s.scope) := fun d ↦
    AllocUnder.mono (Nat.le_add_right s.nextArr d) (AllocUnder.self s.scope _)
  -- Step 1: call ceilLog2Prog
  let c0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv (([] : List ℕ).getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hc0_e0 : c0.env 0 = n := rfl
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := c0) (by omega)
      (by rw [hc0_e0]; omega) with
    ⟨c1, Wc, Dc, Rc, Tc, hEc, hc1_mem, _, _, _, hc1_e0, hc1_e1, hWc, hDc, hRc, hTc⟩
  rw [hc0_e0] at hc1_e0 hc1_e1 hWc hDc
  let s1 : PRAMState :=
    { s with
      mem := c1.mem
      env := writeRegs s.env [1, 2] [c1.env 0, c1.env 1]
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call [.reg 0] [] [1, 2] [] ceilLog2Prog)
      s s1 (1 + 1 + Wc) (1 + 1 + Dc)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s.mem s.arrEnv s.env p) ∨ Rc p) Tc := by
    have hcall := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [])
      (retRegs := [1, 2]) (retArrs := []) (body := ceilLog2Prog)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.fits_reg (by omega))
      hEc
    simpa [s1, List.range_succ] using hcall
  have hs1_mem : s1.mem = s.mem := hc1_mem
  have hs1_e : s1.env 0 = n ∧ s1.env 1 = θ := by
    refine ⟨?_, ?_⟩ <;> simp [s1, hc1_e0, n, θ]
  -- Step 2: verts (arr 1) and flags (arr 2)
  let vertsArr : ArrId := (s.nextArr + 1) :: s.scope
  let flagsArr : ArrId := (s.nextArr + 2) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 1) (var := 9)
      (lenExpr := .reg 0) (initExpr := .reg 9) (s := s1)
      (WExpr.fits_reg (by rw [hs1_e.1]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [hs1_e.1] using hi
        exact ⟨by omega, WExpr.fits_reg (by simp; omega)⟩) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with
      mem := mem2, arrEnv := Function.update s1.arrEnv 1 vertsArr, nextArr := s1.nextArr + 1 }
  have hs2_deg : ∀ j, s2.mem deg j = s.mem deg j := fun j ↦ by
    change mem2 deg j = _
    rw [ho2 _ _ (Or.inl (AllocUnder.ne_of_not hdegFresh (hAllocD 1)))]
    exact congrFun (congrFun hs1_mem deg) j
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 2) (var := 9)
      (lenExpr := .reg 0) (initExpr := .lt (.reg 1) (.load 0 (.reg 9))) (s := s2)
      (WExpr.fits_reg (by simp [s2, hs1_e.1]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [s2, hs1_e.1] using hi
        exact ⟨by omega, WExpr.fits_lt (by omega)
          (WExpr.fits_reg (by simp [s2, hs1_e.2]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by
              simp only [WExpr.eval_reg, s2, Function.update_self,
                  Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
              change s2.mem deg i < 2 ^ w; rw [hs2_deg]; exact hdegFit i hin))⟩) with
    ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with
      mem := mem3, arrEnv := Function.update s2.arrEnv 2 flagsArr, nextArr := s2.nextArr + 1 }
  have hNeVF : vertsArr ≠ flagsArr := fun h ↦ by
    have := congrArg List.head? h; simp [vertsArr, flagsArr] at this
  have hs3_verts : ∀ i < n, s3.mem vertsArr i = i := fun i hi ↦ by
    change mem3 vertsArr i = _
    rw [ho3 _ _ (Or.inl hNeVF)]
    simpa using hw2 i (by simpa [hs1_e.1] using hi)
  have hs3_flags : ∀ i < n, s3.mem flagsArr i = if θ < s.mem deg i then 1 else 0 := fun i hi ↦ by
    have hw := hw3 i (by simpa [s2, hs1_e.1] using hi)
    change mem3 flagsArr i = _
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt, s2,
        Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 9), hs1_e.2] at hw
    change mem3 flagsArr i = if θ < s2.mem deg i then 1 else 0 at hw
    rwa [hs2_deg] at hw
  have hs3_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ by
      change mem3 aid j = _
      rw [ho3 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocD 2)))]
      change mem2 aid j = _
      rw [ho2 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocD 1)))]
      exact congrFun (congrFun hs1_mem aid) j
  -- Step 3: call partitionProg on (n, vertsArr, flagsArr)
  let cP0 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([1, 2].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hcP0_e0 : cP0.env 0 = n := hs1_e.1
  have hcP0_a0 : cP0.arrEnv 0 = vertsArr := by simp [cP0, s3, s2]
  have hcP0_a1 : cP0.arrEnv 1 = flagsArr := by simp [cP0, s3]
  have hFiltEqLo : (List.range n).filter (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i = 0)) =
      (List.range n).filter Plo := by
    refine List.filter_congr fun i hi ↦ ?_
    have hin : i < n := List.mem_range.mp hi
    rw [hcP0_a1]; change decide (s3.mem flagsArr i = 0) = Plo i
    rw [hs3_flags i hin]; simp only [Plo]
    by_cases hd : θ < s.mem deg i
    · simp [hd, show ¬ s.mem deg i ≤ θ by omega]
    · simp [hd, show s.mem deg i ≤ θ by omega]
  have hFiltEqHi : (List.range n).filter (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i ≠ 0)) =
      (List.range n).filter Phi := by
    refine List.filter_congr fun i hi ↦ ?_
    have hin : i < n := List.mem_range.mp hi
    rw [hcP0_a1]; change decide (s3.mem flagsArr i ≠ 0) = Phi i
    rw [hs3_flags i hin]; simp only [Phi]; by_cases hd : θ < s.mem deg i <;> simp [hd]
  have hCntEqLo : filterCount (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i = 0)) n = nLow :=
    congrArg List.length hFiltEqLo
  have hCntEqHi : filterCount (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i ≠ 0)) n = nHigh :=
    congrArg List.length hFiltEqHi
  rcases eval_partitionProg (w := w) (s := cP0) hw (by rw [hcP0_e0]; omega)
      (fun hA ↦ not_allocUnder_cons_of_lt (by change s.nextArr + 1 < s.nextArr + 1 + 1 + 1; omega)
        (AllocUnder.of_child (hcP0_a0 ▸ hA)))
      (fun hA ↦ not_allocUnder_cons_of_lt (by change s.nextArr + 2 < s.nextArr + 1 + 1 + 1; omega)
        (AllocUnder.of_child (hcP0_a1 ▸ hA)))
      (fun i hi ↦ by
        rw [hcP0_e0] at hi; rw [hcP0_a0]; change s3.mem vertsArr i < 2 ^ w
        rw [hs3_verts i hi]; omega)
      (fun i hi ↦ by
        rw [hcP0_e0] at hi; rw [hcP0_a1]; change s3.mem flagsArr i ≤ 1
        rw [hs3_flags i hi]; split_ifs <;> omega) with
    ⟨cP1, WP, DP, RP, TP, hEP, _, _, hPartAllocC, hTP, hRP, hPe0, hPLo, hPHi, hWP, hDP⟩
  rw [hcP0_e0] at hPe0 hPLo hPHi hWP hDP
  rw [hCntEqLo] at hPe0
  let s4 : PRAMState :=
    { mem := cP1.mem
      env := writeRegs s3.env [3] [cP1.env 0]
      arrEnv := writeRegs s3.arrEnv [3] [cP1.arrEnv 0]
      scope := s3.scope
      nextArr := s3.nextArr + 1 }
  have hCall4 : Eval .crew w (.call [.reg 0] [1, 2] [3] [3] partitionProg)
      s3 s4 (1 + 1 + WP) (1 + 1 + DP)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s3.mem s3.arrEnv s3.env p) ∨ RP p) TP := by
    have hcall := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [1, 2])
      (retRegs := [3]) (retArrs := [3]) (body := partitionProg)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.fits_reg (by simp [s3, s2, hs1_e.1]; omega))
      hEP
    simpa [s4, List.range_succ] using hcall
  set partArr := cP1.arrEnv 0
  have hLiftP : ∀ aid, AllocUnder cP0.scope cP0.nextArr aid → AllocUnder s.scope s.nextArr aid :=
    fun aid hA ↦ AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1 + 1 + 1; omega)
      (AllocUnder.of_child hA)
  have hPartAlloc : AllocUnder s.scope s.nextArr partArr := hLiftP partArr hPartAllocC
  have hPartNot4 : ¬ AllocUnder s4.scope s4.nextArr partArr :=
    not_allocUnder_succ_of_child hPartAllocC
  have hs4_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (Eval.mem_eq_of_not_writes hEP fun ht ↦ hAu (hLiftP aid (hTP aid j ht))).trans
        (hs3_pres aid j hAu)
  have hs4_lo : ∀ (q : ℕ) (hq : q < nLow),
      s4.mem partArr q = ((List.range n).filter Plo)[q]'hq := fun q hq ↦ by
    have hq' : q < filterCount (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i = 0)) n :=
      hCntEqLo.symm ▸ hq
    have h := hPLo q hq'
    rw [hcP0_a0] at h
    change cP1.mem partArr q = _
    have hElem : ((List.range n).filter
        (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i = 0)))[q]'hq' =
        ((List.range n).filter Plo)[q]'hq := by simp only [hFiltEqLo]; rfl
    rw [h, hElem]
    exact hs3_verts _ (getElem_filter_range_mem Plo n hq).1
  have hs4_hi : ∀ (q : ℕ) (hq : q < nHigh),
      s4.mem partArr (nLow + q) = ((List.range n).filter Phi)[q]'hq := fun q hq ↦ by
    have hq' : q < filterCount (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i ≠ 0)) n :=
      hCntEqHi.symm ▸ hq
    have h := hPHi q hq'
    rw [hcP0_a0, hCntEqLo] at h
    change cP1.mem partArr (nLow + q) = _
    have hElem : ((List.range n).filter
        (fun i ↦ decide (cP0.mem (cP0.arrEnv 1) i ≠ 0)))[q]'hq' =
        ((List.range n).filter Phi)[q]'hq := by simp only [hFiltEqHi]; rfl
    rw [h, hElem]
    exact hs3_verts _ (getElem_filter_range_mem Phi n hq).1
  -- Step 4: setReg 4 (n - nLow) = nHigh
  have hs4_e : s4.env 0 = n ∧ s4.env 1 = θ ∧ s4.env 3 = nLow := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s4, s3, s2, hs1_e.1, hs1_e.2, hPe0]
  have hs4_a : s4.arrEnv 0 = deg ∧ s4.arrEnv 3 = partArr := by
    refine ⟨?_, ?_⟩ <;> simp [s4, s3, s2, s1, deg, partArr]
  let s5 := s4.setReg 4 nHigh
  have hE5 : Eval .crew w (.setReg 4 (.sub (.reg 0) (.reg 3))) s4 s5 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by rw [hs4_e.1]; omega))
        (WExpr.fits_reg (by rw [hs4_e.2.2]; omega)))
      (by simp [hs4_e.1, hs4_e.2.2]; omega)
      (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
  -- Step 5: allocFill lowKeys (arr 4), highVerts (arr 5), highKeys (arr 6)
  let lowKeysArr : ArrId := s5.nextArr :: s.scope
  let highVertsArr : ArrId := (s5.nextArr + 1) :: s.scope
  let highKeysArr : ArrId := (s5.nextArr + 2) :: s.scope
  have hs5_nx : s5.nextArr = s.nextArr + 4 := rfl
  have hAllocOut : ∀ d, AllocUnder s.scope s.nextArr ((s5.nextArr + d) :: s.scope) := fun d ↦
    AllocUnder.mono (by rw [hs5_nx]; omega) (AllocUnder.self s.scope _)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 9)
      (lenExpr := .reg 3) (initExpr := .load 0 (.load 3 (.reg 9))) (s := s5)
      (WExpr.fits_reg (by simp [s5, hs4_e.2.2]; omega))
      (fun q hq ↦ by
        have hqL : q < nLow := by simpa [s5, hs4_e.2.2] using hq
        have hlt : s4.mem partArr q < n := by
          rw [hs4_lo q hqL]; exact (getElem_filter_range_mem Plo n hqL).1
        refine ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [s5, hs4_a.2]; omega))
          (by
            simp only [WExpr.eval_load, WExpr.eval_reg, s5, PRAMState.setReg_mem,
                PRAMState.setReg_arrEnv, Function.update_self, hs4_a.1, hs4_a.2]
            rw [hs4_pres deg _ hdegFresh]; exact hdegFit _ hlt)⟩) with
    ⟨mem6, hE6, hw6, ho6⟩
  let s6 : PRAMState :=
    { s5 with
      mem := mem6, arrEnv := Function.update s5.arrEnv 4 lowKeysArr, nextArr := s5.nextArr + 1 }
  have hNePL : partArr ≠ lowKeysArr := AllocUnder.ne_of_not hPartNot4 (AllocUnder.self s.scope _)
  have hs6_part : ∀ j, s6.mem partArr j = s4.mem partArr j := fun j ↦
    ho6 _ _ (Or.inl hNePL)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 9)
      (lenExpr := .reg 4) (initExpr := .load 3 (.add (.reg 3) (.reg 9))) (s := s6)
      (WExpr.fits_reg (by simp [s6, s5]; omega))
      (fun q hq ↦ by
        have hqH : q < nHigh := by simpa [s6, s5] using hq
        have hlt : s4.mem partArr (nLow + q) < n := by
          rw [hs4_hi q hqH]; exact (getElem_filter_range_mem Phi n hqH).1
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by simp [s6, s5, hs4_e.2.2]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp [s6, s5, hs4_e.2.2]; omega))
          (by
            simp only [WExpr.eval_binop, WExpr.eval_reg, WordBinOp.eval_add, s6, s5,
                PRAMState.setReg_env, PRAMState.setReg_arrEnv, Function.update_self,
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 4), hs4_e.2.2, hs4_a.2]
            change s6.mem partArr (nLow + q) < 2 ^ w; rw [hs6_part]; omega)⟩) with
    ⟨mem7, hE7, hw7, ho7⟩
  let s7 : PRAMState :=
    { s6 with
      mem := mem7, arrEnv := Function.update s6.arrEnv 5 highVertsArr, nextArr := s6.nextArr + 1 }
  have hs7_hv : ∀ (q : ℕ) (hq : q < nHigh),
      s7.mem highVertsArr q = ((List.range n).filter Phi)[q]'hq := fun q hq ↦ by
    have hw := hw7 q (by simpa [s6, s5] using hq)
    have hArr7 : s6.nextArr :: s6.scope = highVertsArr := rfl
    rw [hArr7] at hw
    simp only [WExpr.eval_load, WExpr.eval_binop, WExpr.eval_reg, WordBinOp.eval_add, s6, s5,
        PRAMState.setReg_env, PRAMState.setReg_arrEnv, Function.update_self,
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 4), hs4_e.2.2, hs4_a.2] at hw
    change mem7 highVertsArr q = _
    rw [hw]; exact (hs6_part _).trans (hs4_hi q hq)
  have hs7_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s7.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ by
      change mem7 aid j = _
      rw [ho7 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocOut 1)))]
      change mem6 aid j = _
      rw [ho6 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocOut 0)))]
      exact hs4_pres aid j hAu
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 9)
      (lenExpr := .reg 4) (initExpr := .load 0 (.load 5 (.reg 9))) (s := s7)
      (WExpr.fits_reg (by simp [s7, s6, s5]; omega))
      (fun q hq ↦ by
        have hqH : q < nHigh := by simpa [s7, s6, s5] using hq
        have hlt : s7.mem highVertsArr q < n := by
          rw [hs7_hv q hqH]; exact (getElem_filter_range_mem Phi n hqH).1
        refine ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change s7.mem highVertsArr q < 2 ^ w; omega))
          (by
            simp only [WExpr.eval_load, WExpr.eval_reg, s7, s6, s5, PRAMState.setReg_arrEnv,
                Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
                Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), hs4_a.1]
            change s7.mem deg (s7.mem highVertsArr q) < 2 ^ w
            rw [hs7_pres deg _ hdegFresh]; exact hdegFit _ hlt)⟩) with
    ⟨mem8, hE8, hw8, ho8⟩
  let s8 : PRAMState :=
    { s7 with
      mem := mem8, arrEnv := Function.update s7.arrEnv 6 highKeysArr, nextArr := s7.nextArr + 1 }
  have hNe01 : lowKeysArr ≠ highVertsArr := fun h ↦ by
    have := congrArg List.head? h; simp [lowKeysArr, highVertsArr] at this
  have hNe02 : lowKeysArr ≠ highKeysArr := fun h ↦ by
    have := congrArg List.head? h; simp [lowKeysArr, highKeysArr] at this
  have hNe12 : highVertsArr ≠ highKeysArr := fun h ↦ by
    have := congrArg List.head? h; simp [highVertsArr, highKeysArr] at this
  have hs4_nx : s4.nextArr = s.nextArr + 4 := rfl
  have hNePHV : partArr ≠ highVertsArr :=
    AllocUnder.ne_of_not hPartNot4
      (AllocUnder.mono (by rw [hs4_nx, hs5_nx]; omega) (AllocUnder.self s.scope _))
  have hNePHK : partArr ≠ highKeysArr :=
    AllocUnder.ne_of_not hPartNot4
      (AllocUnder.mono (by rw [hs4_nx, hs5_nx]; omega) (AllocUnder.self s.scope _))
  have hs8_a : s8.arrEnv 3 = partArr ∧ s8.arrEnv 4 = lowKeysArr ∧
      s8.arrEnv 5 = highVertsArr ∧ s8.arrEnv 6 = highKeysArr := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s8, s7, s6, s5, hs4_a.2]
  have hs8_nx : s8.nextArr = s.nextArr + 7 := rfl
  refine ⟨s8, _, _, _, _,
    Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hCall4
      (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7 hE8)))))),
    rfl, by rw [hs8_nx]; omega,
    by simp [s8, s7, s6, s5, hs4_e.1],
    by simp [s8, s7, s6, s5, hs4_e.2.1],
    by simp [s8, s7, s6, s5, hs4_e.2.2, nLow],
    by simp [s8, s7, s6, s5, nHigh],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs8_a.1]; exact hPartAlloc
    · rw [hs8_a.2.1]; exact hAllocOut 0
    · rw [hs8_a.2.2.1]; exact hAllocOut 1
    · rw [hs8_a.2.2.2]; exact hAllocOut 2
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hs4_nx : s4.nextArr = s.nextArr + 4 := rfl
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs8_a.1]
      exact fun hA ↦ hPartNot4 (AllocUnder.mono (by rw [hs4_nx, hs8_nx]; omega) hA)
    · rw [hs8_a.2.1, hs8_nx]; exact not_allocUnder_cons_of_lt (by rw [hs5_nx]; omega)
    · rw [hs8_a.2.2.1, hs8_nx]; exact not_allocUnder_cons_of_lt (by rw [hs5_nx]; omega)
    · rw [hs8_a.2.2.2, hs8_nx]; exact not_allocUnder_cons_of_lt (by rw [hs5_nx]; omega)
  · intro aid j hAu
    change mem8 aid j = _
    rw [ho8 _ _ (Or.inl (AllocUnder.ne_of_not hAu (hAllocOut 2)))]
    exact hs7_pres aid j hAu
  · intro q hq
    rw [hs8_a.1, hs8_a.2.1]
    have hP : s8.mem partArr q = ((List.range n).filter Plo)[q]'hq := by
      change mem8 partArr q = _
      rw [ho8 _ _ (Or.inl hNePHK)]
      change mem7 partArr q = _
      rw [ho7 _ _ (Or.inl hNePHV)]
      exact (hs6_part q).trans (hs4_lo q hq)
    refine ⟨hP, ?_⟩
    change mem8 lowKeysArr q = _
    rw [ho8 _ _ (Or.inl hNe02)]
    change mem7 lowKeysArr q = _
    rw [ho7 _ _ (Or.inl hNe01)]
    have hw := hw6 q (by simpa [s5, hs4_e.2.2] using hq)
    have hArr6 : s5.nextArr :: s5.scope = lowKeysArr := rfl
    rw [hArr6] at hw
    simp only [WExpr.eval_reg, WExpr.eval_load, s5, PRAMState.setReg_mem, PRAMState.setReg_env,
        PRAMState.setReg_arrEnv, Function.update_self, hs4_a.1, hs4_a.2] at hw
    change mem6 lowKeysArr q = _
    rw [hw, hs4_pres deg _ hdegFresh, hs4_lo q hq, hP]
  · intro q hq
    rw [hs8_a.2.2.1, hs8_a.2.2.2]
    have hHV : s8.mem highVertsArr q = ((List.range n).filter Phi)[q]'hq := by
      change mem8 highVertsArr q = _
      rw [ho8 _ _ (Or.inl hNe12)]
      exact hs7_hv q hq
    refine ⟨hHV, ?_⟩
    have hw := hw8 q (by simpa [s7, s6, s5] using hq)
    have hArr8 : s7.nextArr :: s7.scope = highKeysArr := rfl
    rw [hArr8] at hw
    simp only [WExpr.eval_reg, WExpr.eval_load, s7, s6, s5, PRAMState.setReg_env,
        PRAMState.setReg_arrEnv, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), hs4_a.1] at hw
    change mem8 highKeysArr q = _
    rw [hw]
    change s7.mem deg (s7.mem highVertsArr q) = _
    rw [hs7_pres deg _ hdegFresh, hs7_hv q hq, hHV]
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact False.elim (hTc p h1)
    · rw [h2.1]; exact hAllocD 1
    · rw [h3.1]; exact hAllocD 2
    · exact hLiftP p.1 (hTP p.1 p.2 h4)
    · exact False.elim h5
    · rw [h6.1]; exact hAllocOut 0
    · rw [h7.1]; exact hAllocOut 1
    · rw [h8.1]; exact hAllocOut 2
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · rcases h1 with ⟨e, he, hr⟩ | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact False.elim hr
      · exact False.elim (hRc p hr)
    · rcases h2 with hr | ⟨_, _, hr⟩ <;>
        exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
    · rcases h3 with hr | ⟨i, hi, hr⟩
      · exact False.elim hr
      · have hin : i < n := by simpa [s2, hs1_e.1] using hi
        simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg, s2,
            Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), false_or] at hr
        left; cases hr; exact ⟨rfl, hin⟩
    · rcases h4 with ⟨e, he, hr⟩ | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact False.elim hr
      · rcases hRP p.1 p.2 hr with ⟨ha, _⟩ | ⟨ha, _⟩ | hAu
        · right; rw [ha, hcP0_a0]; exact hAllocD 1
        · right; rw [ha, hcP0_a1]; exact hAllocD 2
        · right; exact hLiftP p.1 hAu
    · exact False.elim h5
    · rcases h6 with hr | ⟨q, hq, hr⟩
      · exact False.elim hr
      · have hqL : q < nLow := by simpa [s5, hs4_e.2.2] using hq
        simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at hr
        rcases hr with hr | hr
        · right; rw [congrArg Prod.fst hr]; simpa [s5, hs4_a.2] using hPartAlloc
        · left
          have h1 := congrArg Prod.fst hr
          have h2 := congrArg Prod.snd hr
          simp only [WExpr.eval_reg, WExpr.eval_load, s5, PRAMState.setReg_mem,
              PRAMState.setReg_env, PRAMState.setReg_arrEnv, Function.update_self, hs4_a.1, hs4_a.2]
            at h1 h2
          refine ⟨h1, ?_⟩
          rw [h2, hs4_lo q hqL]; exact (getElem_filter_range_mem Plo n hqL).1
    · rcases h7 with hr | ⟨_, _, hr⟩
      · exact False.elim hr
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or, or_false] at hr
        right
        rw [congrArg Prod.fst hr]
        simpa [s6, s5, hs4_a.2] using hPartAlloc
    · rcases h8 with hr | ⟨q, hq, hr⟩
      · exact False.elim hr
      · have hqH : q < nHigh := by simpa [s7, s6, s5] using hq
        simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at hr
        rcases hr with hr | hr
        · right; rw [congrArg Prod.fst hr]; simpa [s7] using hAllocOut 1
        · left
          have h1 := congrArg Prod.fst hr
          have h2 := congrArg Prod.snd hr
          simp only [WExpr.eval_reg, WExpr.eval_load, s7, s6, s5, PRAMState.setReg_env,
              PRAMState.setReg_arrEnv, Function.update_self,
              Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
              Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), hs4_a.1] at h1 h2
          refine ⟨h1, ?_⟩
          rw [h2]; change s7.mem highVertsArr q < n
          rw [hs7_hv q hqH]; exact (getElem_filter_range_mem Phi n hqH).1
  · have hL2 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n := hs1_e.1
    have hL3 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n := hs1_e.1
    have hL6 : (WExpr.reg 3).eval w s5.mem s5.arrEnv s5.env = nLow := by
      simp [s5, hs4_e.2.2]
    have hL7 : (WExpr.reg 4).eval w s6.mem s6.arrEnv s6.env = nHigh := by
      simp [s6, s5]
    have hL8 : (WExpr.reg 4).eval w s7.mem s7.arrEnv s7.env = nHigh := by
      simp [s7, s6, s5]
    rw [hL2, hL3, hL6, hL7, hL8]
    change 1 + 1 + Wc + (1 + max 1 n * (_ + 1) + (1 + max 1 n * (_ + 1) +
      (1 + 1 + WP + (3 + (1 + max 1 nLow * (_ + 1) +
        (1 + max 1 nHigh * (_ + 1) + (1 + max 1 nHigh * (_ + 1)))))))) ≤ _
    exact prep_work_le hθLe hSum hWc hWP (by decide) (by decide) (by decide) (by decide) (by decide)
  · change 1 + 1 + Dc + (1 + _ + 1 + (1 + _ + 1 + (1 + 1 + DP + (3 +
      (1 + _ + 1 + (1 + _ + 1 + (1 + _ + 1))))))) ≤ _
    exact prep_depth_le hDc hDP (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem degreeSort_cole_work_bound {n nHigh θ sumDeg : ℕ}
    (hHighLe : nHigh ≤ n) (hθ : θ = Nat.clog 2 n)
    (hHighSum : nHigh * (θ + 1) ≤ sumDeg) :
    180000 * (nHigh + 1) * (Nat.clog 2 nHigh + 1) ≤ 180000 * (n + sumDeg + 1) := by
  have hClogLe : Nat.clog 2 nHigh ≤ θ := hθ ▸ Nat.clog_mono_right 2 hHighLe
  have hθLe : θ ≤ n := hθ ▸ clog_two_le_self n
  have h1 : (nHigh + 1) * (Nat.clog 2 nHigh + 1) ≤ (nHigh + 1) * (θ + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (nHigh + 1) * (θ + 1) = nHigh * (θ + 1) + (θ + 1) := by rw [add_mul, one_mul]
  have h3 : (nHigh + 1) * (Nat.clog 2 nHigh + 1) ≤ n + sumDeg + 1 := by omega
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 180000 h3

private theorem eval_degreeSortRunProg {w : ℕ} {s : PRAMState} {n θ nLow nHigh sumDeg : ℕ}
    {degFn : ℕ → ℕ} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he1 : s.env 1 = θ) (he3 : s.env 3 = nLow) (he4 : s.env 4 = nHigh)
    (hθ : θ = Nat.clog 2 n)
    (hnLow : nLow = filterCount (fun i ↦ decide (degFn i ≤ θ)) n)
    (hnHigh : nHigh = filterCount (fun i ↦ decide (θ < degFn i)) n)
    (hSumDeg : ∑ i ∈ Finset.range n, degFn i = sumDeg)
    (hdegFit : ∀ i < n, degFn i < 2 ^ w)
    (hArrAlloc : ∀ r ∈ [3, 4, 5, 6], AllocUnder sc baseNext (s.arrEnv r))
    (hArrFresh : ∀ r ∈ [3, 4, 5, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hLo : ∀ (q : ℕ) (hq : q < nLow),
      s.mem (s.arrEnv 3) q =
        ((List.range n).filter (fun i ↦ decide (degFn i ≤ θ)))[q]'(by
          change q < filterCount _ n; omega) ∧
      s.mem (s.arrEnv 4) q = degFn (s.mem (s.arrEnv 3) q))
    (hHi : ∀ (q : ℕ) (hq : q < nHigh),
      s.mem (s.arrEnv 5) q =
        ((List.range n).filter (fun i ↦ decide (θ < degFn i)))[q]'(by
          change q < filterCount _ n; omega) ∧
      s.mem (s.arrEnv 6) q = degFn (s.mem (s.arrEnv 5) q)) :
    ∃ s' W D R T lowPerm highPerm,
      Eval .crew w degreeSortRunProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = n ∧ s'.env 3 = nLow ∧
      (∀ r ∈ [7, 8, 10, 11], AllocUnder sc baseNext (s'.arrEnv r)) ∧
      (∀ r ∈ [7, 8, 10, 11], ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder sc baseNext aid → s'.mem aid j = s.mem aid j) ∧
      IsStableSortPerm nLow
        (fun q ↦ degFn (((List.range n).filter (fun i ↦ decide (degFn i ≤ θ))).getD q 0))
        lowPerm ∧
      IsStableSortPerm nHigh
        (fun q ↦ degFn (((List.range n).filter (fun i ↦ decide (θ < degFn i))).getD q 0))
        highPerm ∧
      (∀ p < nLow,
        s'.mem (s'.arrEnv 7) p =
          ((List.range n).filter (fun i ↦ decide (degFn i ≤ θ))).getD (lowPerm p) 0 ∧
        s'.mem (s'.arrEnv 8) p = degFn (s'.mem (s'.arrEnv 7) p)) ∧
      (∀ q < nHigh,
        s'.mem (s'.arrEnv 10) q =
          ((List.range n).filter (fun i ↦ decide (θ < degFn i))).getD (highPerm q) 0 ∧
        s'.mem (s'.arrEnv 11) q = degFn (s'.mem (s'.arrEnv 10) q)) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → AllocUnder sc baseNext p.1) ∧
      W ≤ 182000 * (n + sumDeg + 1) ∧
      D ≤ 10000 * (θ + 1) := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hθLe : θ ≤ n := hθ ▸ clog_two_le_self n
  have hnLowLe : nLow ≤ n := hnLow ▸ filterCount_le _ n
  have hnHighLe : nHigh ≤ n := hnHigh ▸ filterCount_le _ n
  -- Step 1: call smallRangeSort0Prog on (nLow, θ + 1, arr 3, arr 4)
  let args1 : List WExpr := [.reg 3, .add (.reg 1) (.const 1)]
  let c1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ (args1.map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([3, 4].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hc1_e : c1.env 0 = nLow ∧ c1.env 1 = θ + 1 := by
    refine ⟨?_, ?_⟩ <;> simp [c1, args1, he1, he3]
  have hc1_a : c1.arrEnv 0 = s.arrEnv 3 ∧ c1.arrEnv 1 = s.arrEnv 4 := by
    refine ⟨?_, ?_⟩ <;> simp [c1]
  rcases eval_smallRangeSort0Prog (w := w) (s := c1) hw (by omega)
      (by rw [hc1_e.1, hc1_e.2]; omega)
      (fun hA ↦ hArrFresh 3 (by decide) (AllocUnder.of_child (hc1_a.1 ▸ hA)))
      (fun hA ↦ hArrFresh 4 (by decide) (AllocUnder.of_child (hc1_a.2 ▸ hA)))
      (fun q hq ↦ by
        rw [hc1_e.1] at hq; rw [hc1_a.1]; change s.mem (s.arrEnv 3) q < 2 ^ w
        rw [(hLo q hq).1]
        have := (getElem_filter_range_mem (fun i ↦ decide (degFn i ≤ θ)) n
          (by change q < filterCount _ n; omega)).1; omega)
      (fun q hq ↦ by
        rw [hc1_e.1] at hq; rw [hc1_e.2, hc1_a.2]; change s.mem (s.arrEnv 4) q < θ + 1
        rw [(hLo q hq).2, (hLo q hq).1]
        have := (getElem_filter_range_mem (fun i ↦ decide (degFn i ≤ θ)) n
          (by change q < filterCount _ n; omega)).2
        simp only [decide_eq_true_eq] at this; omega) with
    ⟨c1', W1, D1, R1, T1, hE1, _, _, h1A0, h1A1, _, hT1, hR1, hPerm1, hOut1I, hOut1K, hW1, hD1⟩
  rw [hc1_e.1] at hPerm1 hOut1I hOut1K hW1 hD1
  rw [hc1_e.2] at hW1 hD1
  let s1 : PRAMState :=
    { mem := c1'.mem
      env := writeRegs s.env [] ((List.range 0).map c1'.env)
      arrEnv := writeRegs s.arrEnv [7, 8, 9] ((List.range 3).map c1'.arrEnv)
      scope := s.scope
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call args1 [3, 4] [] [7, 8, 9] smallRangeSort0Prog)
      s s1 (1 + (args1.map WExpr.cost).sum + W1) (1 + (args1.map WExpr.cost).foldr max 0 + D1)
      (fun p ↦ (∃ e ∈ args1, e.Reads w s.mem s.arrEnv s.env p) ∨ R1 p) T1 :=
    Eval.call (fun e he ↦ by
      simp only [args1, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by rw [he3]; omega)
      · exact WExpr.fits_add (WExpr.fits_reg (by rw [he1]; omega)) (WExpr.fits_const (by omega))
          (by simp [he1]; omega)) hE1
  have hLift1 : ∀ aid, AllocUnder c1.scope c1.nextArr aid → AllocUnder sc baseNext aid :=
    fun aid hA ↦ AllocUnder.mono hnx (hsc ▸ AllocUnder.of_child hA)
  have h1Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      Eval.mem_eq_of_not_writes hE1 fun ht ↦ hAu (AllocUnder.of_child (hT1 aid j ht))
  have hs1_a : s1.arrEnv 5 = s.arrEnv 5 ∧ s1.arrEnv 6 = s.arrEnv 6 ∧
      s1.arrEnv 7 = c1'.arrEnv 0 ∧ s1.arrEnv 8 = c1'.arrEnv 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s1, List.range_succ]
  -- Step 2: call coleMergeSortProg on (nHigh, arr 5, arr 6)
  let c2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 4].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([5, 6].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hc2_e : c2.env 0 = nHigh := he4
  have hc2_a : c2.arrEnv 0 = s.arrEnv 5 ∧ c2.arrEnv 1 = s.arrEnv 6 := by
    refine ⟨?_, ?_⟩ <;> simp [c2, hs1_a.1, hs1_a.2.1]
  have hs1_5 : ∀ j, s1.mem (s.arrEnv 5) j = s.mem (s.arrEnv 5) j := fun j ↦
    h1Pres _ j (hArrFresh 5 (by decide))
  have hs1_6 : ∀ j, s1.mem (s.arrEnv 6) j = s.mem (s.arrEnv 6) j := fun j ↦
    h1Pres _ j (hArrFresh 6 (by decide))
  rcases eval_coleMergeSortProg (w := w) (s := c2) hw (by rw [hc2_e]; omega)
      (fun hA ↦ hArrFresh 5 (by decide)
        (AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child (hc2_a.1 ▸ hA))))
      (fun hA ↦ hArrFresh 6 (by decide)
        (AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child (hc2_a.2 ▸ hA))))
      (fun q hq ↦ by
        rw [hc2_e] at hq; rw [hc2_a.1]; change s1.mem (s.arrEnv 5) q < 2 ^ w
        rw [hs1_5, (hHi q hq).1]
        have := (getElem_filter_range_mem (fun i ↦ decide (θ < degFn i)) n
          (by change q < filterCount _ n; omega)).1; omega)
      (fun q hq ↦ by
        rw [hc2_e] at hq; rw [hc2_a.2]; change s1.mem (s.arrEnv 6) q < 2 ^ w
        rw [hs1_6, (hHi q hq).2, (hHi q hq).1]
        exact hdegFit _ (getElem_filter_range_mem (fun i ↦ decide (θ < degFn i)) n
          (by change q < filterCount _ n; omega)).1) with
    ⟨c2', W2, D2, R2, T2, hE2, _, _, h2A0, h2A1, _, hT2, hR2, hPerm2, hOut2I, hOut2K, hW2, hD2⟩
  rw [hc2_e] at hPerm2 hOut2I hOut2K hW2 hD2
  let s2 : PRAMState :=
    { mem := c2'.mem
      env := writeRegs s1.env [] ((List.range 0).map c2'.env)
      arrEnv := writeRegs s1.arrEnv [10, 11, 12] ((List.range 3).map c2'.arrEnv)
      scope := s1.scope
      nextArr := s1.nextArr + 1 }
  have hCall2 : Eval .crew w (.call [.reg 4] [5, 6] [] [10, 11, 12] coleMergeSortProg)
      s1 s2 (1 + 1 + W2) (1 + 1 + D2)
      (fun p ↦ (∃ e ∈ [WExpr.reg 4], e.Reads w s1.mem s1.arrEnv s1.env p) ∨ R2 p) T2 := by
    have hcall := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 4]) (arrArgs := [5, 6])
      (retRegs := []) (retArrs := [10, 11, 12]) (body := coleMergeSortProg)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.fits_reg (by change s.env 4 < 2 ^ w; omega))
      hE2
    simpa [s2] using hcall
  have hs1_nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs2_nx : s2.nextArr = s.nextArr + 2 := rfl
  have hLift2 : ∀ aid, AllocUnder c2.scope c2.nextArr aid → AllocUnder sc baseNext aid :=
    fun aid hA ↦ AllocUnder.mono (by rw [hs1_nx]; omega)
      (hsc ▸ AllocUnder.of_child hA)
  have h2Pres : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hAu ↦
      Eval.mem_eq_of_not_writes hE2 fun ht ↦ hAu (AllocUnder.of_child (hT2 aid j ht))
  have hs2_a : s2.arrEnv 7 = c1'.arrEnv 0 ∧ s2.arrEnv 8 = c1'.arrEnv 1 ∧
      s2.arrEnv 10 = c2'.arrEnv 0 ∧ s2.arrEnv 11 = c2'.arrEnv 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s2, List.range_succ, hs1_a]
  have hLoKeyEq : ∀ q < nLow, c1.mem (c1.arrEnv 1) q =
      degFn (((List.range n).filter (fun i ↦ decide (degFn i ≤ θ))).getD q 0) := fun q hq ↦ by
    rw [hc1_a.2]; change s.mem (s.arrEnv 4) q = _
    rw [(hLo q hq).2, (hLo q hq).1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by change q < filterCount _ n; omega), Option.getD_some]
  have hHiKeyEq : ∀ q < nHigh, c2.mem (c2.arrEnv 1) q =
      degFn (((List.range n).filter (fun i ↦ decide (θ < degFn i))).getD q 0) := fun q hq ↦ by
    rw [hc2_a.2]; change s1.mem (s.arrEnv 6) q = _
    rw [hs1_6, (hHi q hq).2, (hHi q hq).1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by change q < filterCount _ n; omega), Option.getD_some]
  refine ⟨s2, _, _, _, _, fun p ↦ c1'.mem (c1'.arrEnv 2) p, fun q ↦ c2'.mem (c2'.arrEnv 2) q,
    Eval.seq hCall1 hCall2, hsc, by rw [hs2_nx]; omega, he0, he3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs2_a.1]; exact hLift1 _ h1A0
    · rw [hs2_a.2.1]; exact hLift1 _ h1A1
    · rw [hs2_a.2.2.1]; exact hLift2 _ h2A0
    · rw [hs2_a.2.2.2]; exact hLift2 _ h2A1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hs2_a.1]
      exact fun hA ↦ not_allocUnder_succ_of_child h1A0
        (AllocUnder.mono (by rw [hs2_nx]; omega) hA)
    · rw [hs2_a.2.1]
      exact fun hA ↦ not_allocUnder_succ_of_child h1A1
        (AllocUnder.mono (by rw [hs2_nx]; omega) hA)
    · rw [hs2_a.2.2.1]; exact not_allocUnder_succ_of_child h2A0
    · rw [hs2_a.2.2.2]; exact not_allocUnder_succ_of_child h2A1
  · intro aid j hAu
    have hN1 : ¬ AllocUnder s1.scope s1.nextArr aid := fun hA ↦
      hAu (AllocUnder.mono (by rw [hs1_nx]; omega) (hsc ▸ hA))
    have hN0 : ¬ AllocUnder s.scope s.nextArr aid := fun hA ↦
      hAu (AllocUnder.mono hnx (hsc ▸ hA))
    exact (h2Pres aid j hN1).trans (h1Pres aid j hN0)
  · refine ⟨hPerm1.1, hPerm1.2.1, fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
    · dsimp only
      rw [← hLoKeyEq _ (hPerm1.1 p₁ (lt_trans hlt hp₂)), ← hLoKeyEq _ (hPerm1.1 p₂ hp₂)]
      exact hPerm1.2.2.1 p₁ p₂ hlt hp₂
    · apply hPerm1.2.2.2 p₁ p₂ hlt hp₂
      dsimp only at hkeq ⊢
      rwa [hLoKeyEq _ (hPerm1.1 p₁ (lt_trans hlt hp₂)), hLoKeyEq _ (hPerm1.1 p₂ hp₂)]
  · refine ⟨hPerm2.1, hPerm2.2.1, fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
    · dsimp only
      rw [← hHiKeyEq _ (hPerm2.1 p₁ (lt_trans hlt hp₂)), ← hHiKeyEq _ (hPerm2.1 p₂ hp₂)]
      exact hPerm2.2.2.1 p₁ p₂ hlt hp₂
    · apply hPerm2.2.2.2 p₁ p₂ hlt hp₂
      dsimp only at hkeq ⊢
      rwa [hHiKeyEq _ (hPerm2.1 p₁ (lt_trans hlt hp₂)), hHiKeyEq _ (hPerm2.1 p₂ hp₂)]
  · intro p hp
    rw [hs2_a.1, hs2_a.2.1]
    have hPres7 : s2.mem (c1'.arrEnv 0) p = c1'.mem (c1'.arrEnv 0) p :=
      h2Pres _ p (not_allocUnder_succ_of_child h1A0)
    have hPres8 : s2.mem (c1'.arrEnv 1) p = c1'.mem (c1'.arrEnv 1) p :=
      h2Pres _ p (not_allocUnder_succ_of_child h1A1)
    rw [hPres7, hPres8, hOut1I p hp, hOut1K p hp, hc1_a.1, hc1_a.2]
    have hq : c1'.mem (c1'.arrEnv 2) p < nLow := hPerm1.1 p hp
    have hqLen : c1'.mem (c1'.arrEnv 2) p <
        ((List.range n).filter (fun i ↦ decide (degFn i ≤ θ))).length := by
      change c1'.mem (c1'.arrEnv 2) p < filterCount _ n; omega
    dsimp only
    change s.mem (s.arrEnv 3) _ = _ ∧ s.mem (s.arrEnv 4) _ = _
    rw [(hLo _ hq).2, (hLo _ hq).1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hqLen, Option.getD_some]
    exact ⟨rfl, rfl⟩
  · intro q hq
    rw [hs2_a.2.2.1, hs2_a.2.2.2]
    change c2'.mem (c2'.arrEnv 0) q = _ ∧ c2'.mem (c2'.arrEnv 1) q = _
    rw [hOut2I q hq, hOut2K q hq, hc2_a.1, hc2_a.2]
    have hq' : c2'.mem (c2'.arrEnv 2) q < nHigh := hPerm2.1 q hq
    have hqLen : c2'.mem (c2'.arrEnv 2) q <
        ((List.range n).filter (fun i ↦ decide (θ < degFn i))).length := by
      change c2'.mem (c2'.arrEnv 2) q < filterCount _ n; omega
    dsimp only
    change s1.mem (s.arrEnv 5) _ = _ ∧ s1.mem (s.arrEnv 6) _ = _
    rw [hs1_5, hs1_6, (hHi _ hq').2, (hHi _ hq').1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hqLen, Option.getD_some]
    exact ⟨rfl, rfl⟩
  · intro p hp
    rcases hp with h1 | h2
    · exact hLift1 p.1 (hT1 p.1 p.2 h1)
    · exact hLift2 p.1 (hT2 p.1 p.2 h2)
  · intro p hp
    rcases hp with (⟨e, he, hr⟩ | h1) | (⟨e, he, hr⟩ | h2)
    · simp only [args1, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr)
    · rcases hR1 p.1 p.2 h1 with ⟨ha, _⟩ | ⟨ha, _⟩ | hAu
      · rw [ha, hc1_a.1]; exact hArrAlloc 3 (by decide)
      · rw [ha, hc1_a.2]; exact hArrAlloc 4 (by decide)
      · exact hLift1 p.1 hAu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact False.elim hr
    · rcases hR2 p.1 p.2 h2 with ⟨ha, _⟩ | ⟨ha, _⟩ | hAu
      · rw [ha, hc2_a.1]; exact hArrAlloc 5 (by decide)
      · rw [ha, hc2_a.2]; exact hArrAlloc 6 (by decide)
      · exact hLift2 p.1 hAu
  · have hC1 : (args1.map WExpr.cost).sum ≤ 10 := by decide
    have hCole := degreeSort_cole_work_bound (sumDeg := sumDeg) hnHighLe hθ
      (by rw [← hSumDeg, hnHigh]; exact filterCount_gt_mul_le_sum degFn n θ)
    omega
  · have hC1 : (args1.map WExpr.cost).foldr max 0 ≤ 5 := by decide
    have hClogLo : Nat.clog 2 nLow ≤ θ := hθ ▸ Nat.clog_mono_right 2 hnLowLe
    have hClogHi : Nat.clog 2 nHigh ≤ θ := hθ ▸ Nat.clog_mono_right 2 hnHighLe
    omega

private theorem eval_degreeSortConcatProg {w : ℕ} {s : PRAMState} {n nLow : ℕ}
    {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he3 : s.env 3 = nLow) (hnLow : nLow ≤ n)
    (hArrAlloc : ∀ r ∈ [7, 8, 10, 11], AllocUnder sc baseNext (s.arrEnv r))
    (hArrFresh : ∀ r ∈ [7, 8, 10, 11], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hFit7 : ∀ p < nLow, s.mem (s.arrEnv 7) p < 2 ^ w)
    (hFit8 : ∀ p < nLow, s.mem (s.arrEnv 8) p < 2 ^ w)
    (hFit10 : ∀ q < n - nLow, s.mem (s.arrEnv 10) q < 2 ^ w)
    (hFit11 : ∀ q < n - nLow, s.mem (s.arrEnv 11) q < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w degreeSortConcatProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      AllocUnder sc baseNext (s'.arrEnv 0) ∧
      AllocUnder sc baseNext (s'.arrEnv 1) ∧
      (∀ p < n, s'.mem (s'.arrEnv 0) p =
        if p < nLow then s.mem (s.arrEnv 7) p else s.mem (s.arrEnv 10) (p - nLow)) ∧
      (∀ p < n, s'.mem (s'.arrEnv 1) p =
        if p < nLow then s.mem (s.arrEnv 8) p else s.mem (s.arrEnv 11) (p - nLow)) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → AllocUnder sc baseNext p.1) ∧
      W ≤ 40 * (n + 1) ∧ D ≤ 40 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  let outV : ArrId := s.nextArr :: s.scope
  let outD : ArrId := (s.nextArr + 1) :: s.scope
  have hAllocOut : ∀ d, AllocUnder sc baseNext ((s.nextArr + d) :: s.scope) := fun d ↦ by
    rw [hsc]; exact AllocUnder.mono (by omega) (AllocUnder.self sc _)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 13) (var := 9)
      (lenExpr := .reg 0)
      (initExpr := .ite (.lt (.reg 9) (.reg 3)) (.load 7 (.reg 9))
        (.load 10 (.sub (.reg 9) (.reg 3)))) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun p hp ↦ by
        have hpn : p < n := by simpa [he0] using hp
        refine ⟨by omega, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [he3]; omega)))
          (fun hne ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, Function.update_self,
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), he3] at hne ⊢
            exact hFit7 p (by by_contra h; simp [h] at hne)))
          (fun hz ↦ WExpr.fits_load
            (WExpr.fits_sub (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_reg (by simp [he3]; omega)))
            (by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, WordBinOp.eval_sub,
                  Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
                  he3] at hz ⊢
              exact hFit10 (p - nLow) (by
                have : ¬ p < nLow := by intro h; simp [h] at hz
                omega)))⟩) with
    ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 13 outV, nextArr := s.nextArr + 1 }
  have hs1_8 : ∀ j, s1.mem (s.arrEnv 8) j = s.mem (s.arrEnv 8) j := fun j ↦
    ho1 _ _ (Or.inl (AllocUnder.ne_of_not (hArrFresh 8 (by decide)) (AllocUnder.self s.scope _)))
  have hs1_11 : ∀ j, s1.mem (s.arrEnv 11) j = s.mem (s.arrEnv 11) j := fun j ↦
    ho1 _ _ (Or.inl (AllocUnder.ne_of_not (hArrFresh 11 (by decide)) (AllocUnder.self s.scope _)))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 14) (var := 9)
      (lenExpr := .reg 0)
      (initExpr := .ite (.lt (.reg 9) (.reg 3)) (.load 8 (.reg 9))
        (.load 11 (.sub (.reg 9) (.reg 3)))) (s := s1)
      (WExpr.fits_reg (by simp [s1, he0]; omega))
      (fun p hp ↦ by
        have hpn : p < n := by simpa [s1, he0] using hp
        refine ⟨by omega, WExpr.fits_ite
          (WExpr.fits_lt (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_reg (by simp [s1, he3]; omega)))
          (fun hne ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, s1,
                Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 13), he3] at hne ⊢
            change s1.mem (s.arrEnv 8) p < 2 ^ w; rw [hs1_8]
            exact hFit8 p (by by_contra h; simp [h] at hne)))
          (fun hz ↦ WExpr.fits_load
            (WExpr.fits_sub (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_reg (by simp [s1, he3]; omega)))
            (by
              simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, WordBinOp.eval_sub,
                  s1, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
                  Function.update_of_ne (by decide : (11 : ℕ) ≠ 13), he3] at hz ⊢
              change s1.mem (s.arrEnv 11) (p - nLow) < 2 ^ w; rw [hs1_11]
              exact hFit11 (p - nLow) (by
                have : ¬ p < nLow := by intro h; simp [h] at hz
                omega)))⟩) with
    ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState :=
    { s1 with mem := mem2, arrEnv := Function.update s1.arrEnv 14 outD, nextArr := s1.nextArr + 1 }
  let s3 := s2.setArr 0 (s2.arrEnv 13)
  let s4 := s3.setArr 1 (s3.arrEnv 14)
  have hE3 : Eval .crew w (.copyArrReg 0 13) s2 s3 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 0 13 s2
  have hE4 : Eval .crew w (.copyArrReg 1 14) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 1 14 s3
  have hNeVD : outV ≠ outD := fun h ↦ by
    have := congrArg List.head? h; simp [outV, outD] at this
  have hs4_a : s4.arrEnv 0 = outV ∧ s4.arrEnv 1 = outD := by
    refine ⟨?_, ?_⟩ <;> simp [s4, s3, s2, s1]
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)), hsc,
    by simp [s4, s3, s2, s1],
    hs4_a.1 ▸ hAllocOut 0, hs4_a.2 ▸ hAllocOut 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hs4_a.1]; change mem2 outV p = _
    rw [ho2 _ _ (Or.inl hNeVD)]
    have hw := hw1 p (by simpa [he0] using hp)
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
        WordBinOp.eval_sub, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
        he3] at hw
    change mem1 outV p = _
    rw [hw]; by_cases h : p < nLow <;> simp [h]
  · intro p hp
    rw [hs4_a.2]
    have hw := hw2 p (by simpa [s1, he0] using hp)
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
        WordBinOp.eval_sub, s1, Function.update_self,
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 13),
        Function.update_of_ne (by decide : (11 : ℕ) ≠ 13), he3] at hw
    change mem2 outD p = _
    rw [hw]; by_cases h : p < nLow
    · simp only [h, ite_true, ne_eq, one_ne_zero, not_false_eq_true]; exact hs1_8 p
    · simp only [h, ite_false]; exact hs1_11 (p - nLow)
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4
    · rw [h1.1]; exact hAllocOut 0
    · rw [h2.1]; exact hAllocOut 1
    · exact False.elim h3
    · exact False.elim h4
  · intro p hp
    rcases hp with h1 | h2 | h3 | h4
    · rcases h1 with hr | ⟨_, _, hr⟩
      · exact False.elim hr
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.reads_ite, false_or,
          or_false] at hr
        split_ifs at hr
        · rw [congrArg Prod.fst hr]; exact hArrAlloc 7 (by decide)
        · rw [congrArg Prod.fst hr]; exact hArrAlloc 10 (by decide)
    · rcases h2 with hr | ⟨_, _, hr⟩
      · exact False.elim hr
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.reads_ite, false_or,
          or_false] at hr
        split_ifs at hr
        · rw [congrArg Prod.fst hr]
          simpa [s1] using hArrAlloc 8 (by decide)
        · rw [congrArg Prod.fst hr]
          simpa [s1] using hArrAlloc 11 (by decide)
    · exact False.elim h3
    · exact False.elim h4
  · have hL1 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n := he0
    have hL2 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n := he0
    rw [hL1, hL2]
    simp; omega
  · simp

/-! ### Top-level theorems: `eval_degreeSortArrayProg` and Lemma `\ref{lem:degree-sort}` -/

/-- Exact CREW PRAM specification of `degreeSortArrayProg`: stably sorts `0..n-1` by `deg[0..n-1]`
in `O(n + ∑ deg)` work and `O(log (n + 2))` depth, writing only freshly allocated arrays. -/
theorem eval_degreeSortArrayProg {w : ℕ} {s : PRAMState} {sumDeg : ℕ}
    (hw : 4 ≤ w)
    (hBound : 16 * (s.env 0 + 2) < 2 ^ w)
    (hdegFresh : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hdegFit : ∀ i < s.env 0, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hSumDeg : ∑ i ∈ Finset.range (s.env 0), s.mem (s.arrEnv 0) i = sumDeg) :
    ∃ s' W D R T,
      Eval .crew w degreeSortArrayProg s s' W D R T ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        (aid = s.arrEnv 0 ∧ j < s.env 0) ∨ AllocUnder s.scope s.nextArr aid) ∧
      IsStableSortPerm (s.env 0) (fun i ↦ s.mem (s.arrEnv 0) i)
        (fun p ↦ s'.mem (s'.arrEnv 0) p) ∧
      (∀ p < s.env 0, s'.mem (s'.arrEnv 1) p = s.mem (s.arrEnv 0) (s'.mem (s'.arrEnv 0) p)) ∧
      W ≤ 183000 * (s.env 0 + sumDeg + 1) ∧
      D ≤ 11000 * (Nat.clog 2 (s.env 0) + 1) := by
  set n := s.env 0
  set deg := s.arrEnv 0
  set θ := Nat.clog 2 n
  set Plo : ℕ → Bool := fun i ↦ decide (s.mem deg i ≤ θ)
  set Phi : ℕ → Bool := fun i ↦ decide (θ < s.mem deg i)
  set nLow := filterCount Plo n
  set nHigh := filterCount Phi n
  have hPhiNot : Phi = fun i ↦ !(Plo i) := by
    funext i; simp only [Plo, Phi]
    by_cases h : s.mem deg i ≤ θ
    · simp [h, show ¬ θ < s.mem deg i by omega]
    · simp [h, show θ < s.mem deg i by omega]
  have hSum : nLow + nHigh = n := by
    dsimp [nLow, nHigh]; rw [hPhiNot]; exact filterCount_add_not Plo n
  rcases eval_degreeSortPrepProg hw hBound hdegFresh hdegFit with
    ⟨s1, W1, D1, R1, T1, hE1, hs1_sc, hs1_nx, hs1_e0, hs1_e1, hs1_e3, hs1_e4,
      hs1_alloc, hs1_fresh, _, hs1_lo, hs1_hi, hT1, hR1, hW1, hD1⟩
  change s1.env 0 = n at hs1_e0
  change s1.env 1 = θ at hs1_e1
  change s1.env 3 = nLow at hs1_e3
  change s1.env 4 = nHigh at hs1_e4
  change W1 ≤ 500 * (n + 1) at hW1
  change D1 ≤ 270 * (θ + 1) at hD1
  rcases eval_degreeSortRunProg (degFn := fun i ↦ s.mem deg i) (sc := s.scope)
      (baseNext := s.nextArr) hw hBound hs1_sc (by omega) hs1_e0 hs1_e1 hs1_e3 hs1_e4
      rfl rfl rfl hSumDeg hdegFit hs1_alloc hs1_fresh hs1_lo hs1_hi with
    ⟨s2, W2, D2, R2, T2, lowPerm, highPerm, hE2, hs2_sc, hs2_nx, hs2_e0, hs2_e3,
      hs2_alloc, hs2_fresh, _, hPermLo, hPermHi, hs2_lo, hs2_hi, hT2, hR2, hW2, hD2⟩
  rcases eval_degreeSortConcatProg (sc := s.scope) (baseNext := s.nextArr)
      hw hBound hs2_sc (by omega) hs2_e0 hs2_e3 (by omega) hs2_alloc hs2_fresh
      (fun p hp ↦ by
        rw [(hs2_lo p hp).1]
        have hq := hPermLo.1 p hp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        have := (getElem_filter_range_mem Plo n hq).1; omega)
      (fun p hp ↦ by
        rw [(hs2_lo p hp).2, (hs2_lo p hp).1]
        have hq := hPermLo.1 p hp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact hdegFit _ (getElem_filter_range_mem Plo n hq).1)
      (fun q hq ↦ by
        have hqH : q < nHigh := by omega
        rw [(hs2_hi q hqH).1]
        have hq' := hPermHi.1 q hqH
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some]
        have := (getElem_filter_range_mem Phi n hq').1; omega)
      (fun q hq ↦ by
        have hqH : q < nHigh := by omega
        rw [(hs2_hi q hqH).2, (hs2_hi q hqH).1]
        have hq' := hPermHi.1 q hqH
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some]
        exact hdegFit _ (getElem_filter_range_mem Phi n hq').1) with
    ⟨s3, W3, D3, R3, T3, hE3, hs3_sc, hs3_nx, hs3_A0, hs3_A1, hs3_v, hs3_d,
      hT3, hR3, hW3, hD3⟩
  have hPerm : IsStableSortPerm n (fun i ↦ s.mem deg i) (fun p ↦ s3.mem (s3.arrEnv 0) p) :=
    isStableSortPerm_concat_threshold hPermLo hPermHi
      (fun p hp ↦ by
        have hp' : p < nLow := hp
        rw [hs3_v p (by omega)]; simp only [hp', ite_true]; exact (hs2_lo p hp').1)
      (fun q hq ↦ by
        have hq' : q < nHigh := hq
        rw [hs3_v (nLow + q) (by omega)]; simp only [show ¬ nLow + q < nLow by omega, ite_false]
        rw [show nLow + q - nLow = q by omega]; exact (hs2_hi q hq').1)
  refine ⟨s3, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 hE3), hs3_sc, by omega, hs3_A0, hs3_A1,
    ?_, ?_, hPerm, ?_, by omega, by omega⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3
    · exact hT1 _ h1
    · exact hT2 _ h2
    · exact hT3 _ h3
  · intro aid j hR
    rcases hR with h1 | h2 | h3
    · exact hR1 _ h1
    · right; exact hR2 _ h2
    · right; exact hR3 _ h3
  · intro p hp
    rw [hs3_d p hp, hs3_v p hp]
    split_ifs with hlt
    · exact (hs2_lo p hlt).2
    · exact (hs2_hi (p - nLow) (by omega)).2

/-- **Lemma `\ref{lem:degree-sort}`** (`main.tex` L230–240): The vertices of any `n`-vertex,
`m`-edge simple graph `G` given in CSR format can be stable sorted by degree deterministically
on a CREW PRAM in `O(n + m)` work (`≤ 370000 * (n + m + 1)`) and `O(log (n + 2))` depth
(`≤ 11050 * (Nat.clog 2 n + 1)`). -/
theorem degree_sort {n w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : PRAMState} {adjData : ArrId}
    (hw : 4 ≤ w)
    (hBound : 16 * (n + 2) < 2 ^ w)
    (he0 : s.env 0 = n)
    (hG : CSRGraph G w s.mem (s.arrEnv 0) adjData) :
    ∃ s' W D R T,
      Eval .crew w degreeSortProg s s' W D R T ∧
      s'.scope = s.scope ∧
      s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, T (aid, j) → AllocUnder s.scope s.nextArr aid) ∧
      (∀ aid j, R (aid, j) →
        (aid = s.arrEnv 0 ∧ j ≤ n) ∨ AllocUnder s.scope s.nextArr aid) ∧
      IsStableSortPerm n (fun i ↦ if hi : i < n then G.degree ⟨i, hi⟩ else 0)
        (fun p ↦ s'.mem (s'.arrEnv 0) p) ∧
      (∀ p < n, ∃ hlt : s'.mem (s'.arrEnv 0) p < n,
        s'.mem (s'.arrEnv 1) p = G.degree ⟨s'.mem (s'.arrEnv 0) p, hlt⟩) ∧
      W ≤ 370000 * (n + G.edgeFinset.card + 1) ∧
      D ≤ 11050 * (Nat.clog 2 n + 1) := by
  set adjOff := s.arrEnv 0
  set m := G.edgeFinset.card
  set degFn : ℕ → ℕ := fun i ↦ if hi : i < n then G.degree ⟨i, hi⟩ else 0
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hSumDeg : ∑ i ∈ Finset.range n, degFn i = 2 * m := by
    have hEq : ∑ i ∈ Finset.range n, degFn i = ∑ v : Fin n, G.degree v := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < n then G.degree ⟨i, hi⟩ else 0) n]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [v.isLt]
    rw [hEq, SimpleGraph.sum_degrees_eq_twice_card_edges]
  -- Step 1: allocate degArr[v] = adjOff[v + 1] - adjOff[v]
  let degArr : ArrId := s.nextArr :: s.scope
  have hDegAlloc : AllocUnder s.scope s.nextArr degArr := AllocUnder.self s.scope s.nextArr
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 1) (var := 9)
      (lenExpr := .reg 0)
      (initExpr := .sub (.load 0 (.add (.reg 9) (.const 1))) (.load 0 (.reg 9))) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n := by simpa [he0] using hv
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega))
              (by simp; omega))
            (by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self]
              exact hG.off_lt (by omega)))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg,
                Function.update_self]; exact hG.off_lt (by omega)))⟩) with
    ⟨mem1, hE1, hw1, _⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 1 degArr, nextArr := s.nextArr + 1 }
  have hs1_deg : ∀ v < n, s1.mem degArr v = degFn v := fun v hv ↦ by
    have hw := hw1 v (by simpa [he0] using hv)
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_sub, WordBinOp.eval_add, Function.update_self] at hw
    change mem1 degArr v = _
    rw [hw]; change s.mem adjOff (v + 1) - s.mem adjOff v = degFn v
    rw [hG.off_succ ⟨v, hv⟩]; simp [degFn, hv]
  -- Step 2: call degreeSortArrayProg on (n, degArr)
  let c0 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([1].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hc0_e0 : c0.env 0 = n := he0
  have hc0_a0 : c0.arrEnv 0 = degArr := by simp [c0, s1]
  have hc0_sum : ∑ i ∈ Finset.range (c0.env 0), c0.mem (c0.arrEnv 0) i = 2 * m := by
    rw [hc0_e0, hc0_a0]
    rw [Finset.sum_congr rfl fun i hi ↦ hs1_deg i (Finset.mem_range.mp hi)]
    exact hSumDeg
  rcases eval_degreeSortArrayProg (w := w) (s := c0) (sumDeg := 2 * m) hw
      (by rw [hc0_e0]; exact hBound)
      (fun hA ↦ not_allocUnder_cons_of_lt (Nat.lt_succ_self s.nextArr)
        (AllocUnder.of_child (hc0_a0 ▸ hA)))
      (fun i hi ↦ by
        rw [hc0_e0] at hi; rw [hc0_a0]; change s1.mem degArr i < 2 ^ w
        rw [hs1_deg i hi]; simp only [degFn, hi, dite_true]
        have := hG.off_lt (show i + 1 ≤ n by omega); rw [hG.off_succ ⟨i, hi⟩] at this; omega)
      hc0_sum with
    ⟨c1, WA, DA, RA, TA, hEA, _, _, hCA0, hCA1, hTA, hRA, hPermC, hDegC, hWA, hDA⟩
  rw [hc0_e0] at hPermC hDegC hWA hDA
  let s2 : PRAMState :=
    { mem := c1.mem
      env := writeRegs s1.env [] ((List.range 0).map c1.env)
      arrEnv := writeRegs s1.arrEnv [2, 3] ((List.range 2).map c1.arrEnv)
      scope := s1.scope
      nextArr := s1.nextArr + 1 }
  have hCall2 : Eval .crew w (.call [.reg 0] [1] [] [2, 3] degreeSortArrayProg)
      s1 s2 (1 + 1 + WA) (1 + 1 + DA)
      (fun p ↦ (∃ e ∈ [WExpr.reg 0], e.Reads w s1.mem s1.arrEnv s1.env p) ∨ RA p) TA := by
    have hcall := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [1])
      (retRegs := []) (retArrs := [2, 3]) (body := degreeSortArrayProg)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.fits_reg (by change s.env 0 < 2 ^ w; omega))
      hEA
    simpa [s2] using hcall
  let s3 := s2.setArr 0 (s2.arrEnv 2)
  let s4 := s3.setArr 1 (s3.arrEnv 3)
  have hE3 : Eval .crew w (.copyArrReg 0 2) s2 s3 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 0 2 s2
  have hE4 : Eval .crew w (.copyArrReg 1 3) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    .copyArrReg 1 3 s3
  have hLift : ∀ aid, AllocUnder c0.scope c0.nextArr aid → AllocUnder s.scope s.nextArr aid :=
    fun aid hA ↦ AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child hA)
  have hs4_a : s4.arrEnv 0 = c1.arrEnv 0 ∧ s4.arrEnv 1 = c1.arrEnv 1 := by
    refine ⟨?_, ?_⟩ <;> simp [s4, s3, s2, List.range_succ]
  have hPerm : IsStableSortPerm n degFn (fun p ↦ s4.mem (s4.arrEnv 0) p) := by
    rw [hs4_a.1]
    refine ⟨hPermC.1, hPermC.2.1, fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
    · have hle := hPermC.2.2.1 p₁ p₂ hlt hp₂
      dsimp only at hle ⊢
      rw [hc0_a0] at hle
      change s1.mem degArr _ ≤ s1.mem degArr _ at hle
      rwa [hs1_deg _ (hPermC.1 p₁ (lt_trans hlt hp₂)), hs1_deg _ (hPermC.1 p₂ hp₂)] at hle
    · apply hPermC.2.2.2 p₁ p₂ hlt hp₂
      dsimp only at hkeq ⊢
      rw [hc0_a0]
      change s1.mem degArr _ = s1.mem degArr _
      rwa [hs1_deg _ (hPermC.1 p₁ (lt_trans hlt hp₂)), hs1_deg _ (hPermC.1 p₂ hp₂)]
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 hE4)), rfl,
    by change s.nextArr < s.nextArr + 1 + 1; omega,
    hs4_a.1 ▸ hLift _ hCA0, hs4_a.2 ▸ hLift _ hCA1, ?_, ?_, hPerm, ?_, ?_, ?_⟩
  · intro aid j hT
    rcases hT with h1 | h2 | h3 | h4
    · have ha : aid = degArr := h1.1; rw [ha]; exact hDegAlloc
    · exact hLift aid (hTA aid j h2)
    · exact False.elim h3
    · exact False.elim h4
  · intro aid j hR
    rcases hR with h1 | h2 | h3 | h4
    · rcases h1 with hr | ⟨v, hv, hr⟩
      · exact False.elim hr
      · have hvn : v < n := by simpa [he0] using hv
        simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
            WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
            Function.update_self, false_or, or_false] at hr
        rcases hr with hr | hr
        · left; cases hr; exact ⟨rfl, by omega⟩
        · left; cases hr; exact ⟨rfl, by omega⟩
    · rcases h2 with ⟨e, he, hr⟩ | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact False.elim hr
      · rcases hRA aid j hr with ⟨ha, _⟩ | hAu
        · right; rw [ha, hc0_a0]; exact hDegAlloc
        · right; exact hLift aid hAu
    · exact False.elim h3
    · exact False.elim h4
  · intro p hp
    have hlt : s4.mem (s4.arrEnv 0) p < n := hPerm.1 p hp
    refine ⟨hlt, ?_⟩
    have hvEq : s4.mem (s4.arrEnv 0) p = c1.mem (c1.arrEnv 0) p := by rw [hs4_a.1]; rfl
    have hlt' : c1.mem (c1.arrEnv 0) p < n := hvEq ▸ hlt
    rw [hs4_a.2]
    have hd := hDegC p hp
    rw [hc0_a0] at hd
    change c1.mem (c1.arrEnv 1) p = _
    rw [hd]; change s1.mem degArr _ = _
    rw [hs1_deg _ hlt']; simp only [degFn, hlt', dite_true]
    have hFin : (⟨c1.mem (c1.arrEnv 0) p, hlt'⟩ : Fin n) = ⟨s4.mem (s4.arrEnv 0) p, hlt⟩ :=
      Fin.ext hvEq.symm
    rw [hFin]
  · have hL1 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n := he0
    rw [hL1]; simp; omega
  · simp; omega

end Papers.arxiv_2608_08296
