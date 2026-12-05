module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.IndexTree
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set-Size-Sensitive Pointer-Machine Union-Find Model and Potential (Lemma 9)

Pointer-machine programs (`ufMakeSetCode`, `ufLinkCode`, `ufFindCode`), abstract forest model
`UFModel`, and local Ackermann potential `UFModel.potential` underlying Lemma 9 (`lemm:fast_find`,
`main.tex:529-532`) of arXiv:2604.24134.

Each element `x` stores its parent pointer in `fUfPar` (self-loop at roots) and a unary rank list
of length `rank(x) - 1` along `fUfRank` / `fUfRankNext` (singletons have `rank = 1` and
`fUfRank = null`):
* `ufMakeSetCode`: allocates a new singleton set in `3` instructions (amortized `≤ 55`).
* `ufLinkCode`: lockstep-compares unary rank lists in `≤ 7 * min(r(u), r(v)) + 15` instructions,
  links the smaller-rank root under the larger-rank root (incrementing rank on a tie), and runs in
  amortized `≤ 67 = O(1)` time.
* `ufFindCode`: performs two-pass path compression in `≤ 15 * (depth + 1)` instructions, running
  in amortized `≤ 30 * Nat.inverseAckermann |S| + 30 = O(α(|S|))` time where `S` is the current
  set containing the queried element.

## Main definitions

* `Papers.arxiv_2604_24134.UFPM`: pointer-machine field/register layout for union-find
  (field-disjoint from `IndexTreePM` fields `0..8`).
* `Papers.arxiv_2604_24134.ufMakeSetCode`, `ufLinkCode`, `ufFindCode`: pointer-machine programs.
* `Papers.arxiv_2604_24134.UFModel`, `UFModel.potential`, `UFModel.findCompressed`: abstract
  forest model, local Ackermann potential, and deterministic path-compression update.

## Main results

* `Papers.arxiv_2604_24134.UFModel.potential_makeSet`, `UFModel.potential_link`,
  `UFModel.potential_compress`: exact local amortized potential bounds for `MakeSet`, `Link`, and
  set-size-sensitive `Find`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine

/-! ### Pointer-machine layout and programs for Union-Find -/

namespace UFPM

/-- Pointer field `9`: parent pointer in the union-find forest (`some x` at root `x`). -/
abbrev fUfPar : Fin pmLayout.ptrFields := 9
/-- Pointer field `10`: head of unary rank list (length `rank(x) - 1`). -/
abbrev fUfRank : Fin pmLayout.ptrFields := 10
/-- Pointer field `11`: next pointer along unary rank list. -/
abbrev fUfRankNext : Fin pmLayout.ptrFields := 11

/-- Register `0`: constant null register (`none`). -/
abbrev rUfNull : Fin pmLayout.ptrRegs := 0
/-- Register `1`: first input element (`MakeSet`/`Link`/`Find`). -/
abbrev rUfX : Fin pmLayout.ptrRegs := 1
/-- Register `2`: second input root (`Link`). -/
abbrev rUfY : Fin pmLayout.ptrRegs := 2
/-- Register `3`: output representative (`MakeSet`/`Link`/`Find`). -/
abbrev rUfOut : Fin pmLayout.ptrRegs := 3
/-- Register `4`: rank-walk / path-walk cursor A. -/
abbrev rUfA : Fin pmLayout.ptrRegs := 4
/-- Register `5`: rank-walk / path-walk cursor B. -/
abbrev rUfB : Fin pmLayout.ptrRegs := 5
/-- Register `6`: rank comparison flag (`rUfX` iff `rank(u) > rank(v)`). -/
abbrev rUfFlag : Fin pmLayout.ptrRegs := 6
/-- Register `7`: temporary register for allocating new rank node on tie. -/
abbrev rUfTmp : Fin pmLayout.ptrRegs := 7

end UFPM

/-! ### Local Ackermann level, iteration count, and non-root potential -/

section AckermannPotential

private theorem ufLevel_exists (rx rp : ℕ) :
    ∃ k, rp < Nat.ackermann (k + 1) (max 1 rx) := by
  refine ⟨rp, ?_⟩
  have h1 := Nat.add_lt_ackermann (rp + 1) (j := max 1 rx) (le_max_left 1 rx)
  omega

/-- Ackermann level of a non-root node with rank `rx ≥ 1` and parent rank `rp > rx`: the unique
`k` with `A(k, rx) ≤ rp < A(k + 1, rx)`. -/
noncomputable def ufLevel (rx rp : ℕ) : ℕ :=
  Nat.find (ufLevel_exists rx rp)

private theorem ufLevel_lt_ackermann (rx rp : ℕ) :
    rp < Nat.ackermann (ufLevel rx rp + 1) (max 1 rx) :=
  Nat.find_spec (ufLevel_exists rx rp)

private theorem ackermann_ufLevel_le {rx rp : ℕ} (hrx : 1 ≤ rx) (hlt : rx < rp) :
    Nat.ackermann (ufLevel rx rp) rx ≤ rp := by
  have hmax : max 1 rx = rx := max_eq_right hrx
  cases hk : ufLevel rx rp with
  | zero => rw [Nat.ackermann_zero]; omega
  | succ m =>
    have hnot : ¬ rp < Nat.ackermann (m + 1) (max 1 rx) :=
      Nat.find_min (ufLevel_exists rx rp) (show m < Nat.find (ufLevel_exists rx rp) by
        change m < ufLevel rx rp; omega)
    rw [hmax] at hnot; omega

private theorem ufLevel_mono {rx rp₁ rp₂ : ℕ} (hle : rp₁ ≤ rp₂) :
    ufLevel rx rp₁ ≤ ufLevel rx rp₂ :=
  Nat.find_min' (ufLevel_exists rx rp₁) (lt_of_le_of_lt hle (ufLevel_lt_ackermann rx rp₂))

private theorem ufLevel_lt_of_lt_ackermann {rx rp k : ℕ} (hrx : 1 ≤ rx) (hk : 1 ≤ k)
    (h : rp < Nat.ackermann k rx) : ufLevel rx rp < k := by
  cases k with
  | zero => omega
  | succ m =>
    have hmax : max 1 rx = rx := max_eq_right hrx
    have hle : ufLevel rx rp ≤ m :=
      Nat.find_min' (ufLevel_exists rx rp) (by rwa [hmax])
    omega

private theorem ufIter_exists (rx rp : ℕ) :
    ∃ i, rp < (Nat.ackermann (ufLevel rx rp))^[i + 1] (max 1 rx) := by
  refine ⟨max 1 rx, ?_⟩
  have h := ufLevel_lt_ackermann rx rp
  rwa [Nat.ackermann_succ] at h

/-- Ackermann iteration count `i ∈ [1, rx]` of a non-root node with rank `rx ≥ 1` and parent rank
`rp > rx`: the unique `i` with `(A k)^[i] rx ≤ rp < (A k)^[i + 1] rx` where `k = ufLevel rx rp`. -/
noncomputable def ufIter (rx rp : ℕ) : ℕ :=
  Nat.find (ufIter_exists rx rp)

private theorem ufIter_spec (rx rp : ℕ) :
    rp < (Nat.ackermann (ufLevel rx rp))^[ufIter rx rp + 1] (max 1 rx) :=
  Nat.find_spec (ufIter_exists rx rp)

private theorem ufIter_le_rank {rx rp : ℕ} (hrx : 1 ≤ rx) : ufIter rx rp ≤ rx := by
  have hmax : max 1 rx = rx := max_eq_right hrx
  have hle : ufIter rx rp ≤ max 1 rx :=
    Nat.find_min' (ufIter_exists rx rp) (by
      have h := ufLevel_lt_ackermann rx rp; rwa [Nat.ackermann_succ] at h)
  rwa [hmax] at hle

private theorem one_le_ufIter {rx rp : ℕ} (hrx : 1 ≤ rx) (hlt : rx < rp) :
    1 ≤ ufIter rx rp := by
  have hmax : max 1 rx = rx := max_eq_right hrx
  by_contra h0
  have hzeq : ufIter rx rp = 0 := by omega
  have hspec := ufIter_spec rx rp
  rw [hzeq, hmax, Function.iterate_one] at hspec
  have hle := ackermann_ufLevel_le hrx hlt
  omega

private theorem iterate_ackermann_ufIter_le {rx rp : ℕ} (hrx : 1 ≤ rx) (hlt : rx < rp) :
    (Nat.ackermann (ufLevel rx rp))^[ufIter rx rp] rx ≤ rp := by
  have hmax : max 1 rx = rx := max_eq_right hrx
  have hpos := one_le_ufIter hrx hlt
  have hlt_f : ufIter rx rp - 1 < Nat.find (ufIter_exists rx rp) := by
    change ufIter rx rp - 1 < ufIter rx rp; omega
  have hnot := Nat.find_min (ufIter_exists rx rp) hlt_f
  rw [show ufIter rx rp - 1 + 1 = ufIter rx rp by omega, hmax] at hnot
  omega

private theorem ufIter_mono_of_level_eq {rx rp₁ rp₂ : ℕ} (hle : rp₁ ≤ rp₂)
    (hlvl : ufLevel rx rp₁ = ufLevel rx rp₂) : ufIter rx rp₁ ≤ ufIter rx rp₂ := by
  refine Nat.find_min' (ufIter_exists rx rp₁) ?_
  rw [hlvl]
  exact lt_of_le_of_lt hle (ufIter_spec rx rp₂)

private theorem iterate_ackermann_mono (k : ℕ) :
    ∀ {i j a : ℕ}, i ≤ j → (Nat.ackermann k)^[i] a ≤ (Nat.ackermann k)^[j] a := by
  intro i j a hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (le_of_lt (Nat.lt_ackermann k _))

/-- Local non-root potential base value (`0` if `ufLevel rx rp ≥ rx`, else
`(rx - ufLevel rx rp) * rx - (ufIter rx rp - 1)`), always `≤ rx ^ 2`. -/
noncomputable def ufBaseNr (rx rp : ℕ) : ℕ :=
  if ufLevel rx rp ≥ rx then 0
  else (rx - ufLevel rx rp) * rx - (ufIter rx rp - 1)

private theorem ufBaseNr_le_sq (rx rp : ℕ) : ufBaseNr rx rp ≤ rx ^ 2 := by
  unfold ufBaseNr
  split_ifs
  · exact Nat.zero_le _
  · have h1 : (rx - ufLevel rx rp) * rx ≤ rx * rx := Nat.mul_le_mul_right rx (Nat.sub_le _ _)
    have h2 : rx * rx = rx ^ 2 := (sq rx).symm
    omega

/-- `ufBaseNr rx rp` is antitone in the parent rank `rp` (`rp₁ ≤ rp₂`). -/
private theorem ufBaseNr_anti {rx rp₁ rp₂ : ℕ} (hrx : 1 ≤ rx)
    (hle : rp₁ ≤ rp₂) : ufBaseNr rx rp₂ ≤ ufBaseNr rx rp₁ := by
  have hlvl_le : ufLevel rx rp₁ ≤ ufLevel rx rp₂ := ufLevel_mono hle
  unfold ufBaseNr
  split_ifs with h2 h1 h1
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · push Not at h1 h2
    rcases Nat.eq_or_lt_of_le hlvl_le with heq | hlt_k
    · have hi_le := ufIter_mono_of_level_eq hle heq
      rw [heq]; omega
    · have hi1 : ufIter rx rp₁ ≤ rx := ufIter_le_rank hrx
      have hmul : (rx - ufLevel rx rp₂) * rx + rx ≤ (rx - ufLevel rx rp₁) * rx := by
        have : rx - ufLevel rx rp₂ + 1 ≤ rx - ufLevel rx rp₁ := by omega
        calc (rx - ufLevel rx rp₂) * rx + rx
            = (rx - ufLevel rx rp₂ + 1) * rx := by ring
          _ ≤ (rx - ufLevel rx rp₁) * rx := Nat.mul_le_mul_right rx this
      omega

/-- Strict drop of `ufBaseNr rx` under path compression whenever `ufLevel rx rp₁ < rx` and some
higher ancestor `y` on the find path has `ufLevel ry rp₂ ≥ ufLevel rx rp₁`. -/
private theorem ufBaseNr_drop {rx rp₁ ry rp₂ rroot : ℕ}
    (hrx : 1 ≤ rx) (hlt1 : rx < rp₁) (hry : 1 ≤ ry) (hlt2 : ry < rp₂)
    (h1y : rp₁ ≤ ry) (h2r : rp₂ ≤ rroot)
    (hlvl_le : ufLevel rx rp₁ ≤ ufLevel ry rp₂)
    (hsmall : ufLevel rx rp₁ < rx) :
    ufBaseNr rx rroot + 1 ≤ ufBaseNr rx rp₁ := by
  have h1r : rp₁ ≤ rroot := le_trans h1y (le_trans (le_of_lt hlt2) h2r)
  have hmax_x : max 1 rx = rx := max_eq_right hrx
  have hi_ge : 1 ≤ ufIter rx rp₁ := one_le_ufIter hrx hlt1
  have hi_le : ufIter rx rp₁ ≤ rx := ufIter_le_rank hrx
  have hstep1 : (Nat.ackermann (ufLevel rx rp₁))^[ufIter rx rp₁] rx ≤ ry :=
    le_trans (iterate_ackermann_ufIter_le hrx hlt1) h1y
  have hstep2 : Nat.ackermann (ufLevel rx rp₁) ry ≤ rroot := by
    have ha := Nat.ackermann_monotone_left ry hlvl_le
    exact le_trans ha (le_trans (ackermann_ufLevel_le hry hlt2) h2r)
  have hstep3 : (Nat.ackermann (ufLevel rx rp₁))^[ufIter rx rp₁ + 1] rx ≤ rroot := by
    rw [Function.iterate_succ_apply']
    exact le_trans (Nat.ackermann_monotone_right (ufLevel rx rp₁) hstep1) hstep2
  have hk_le : ufLevel rx rp₁ ≤ ufLevel rx rroot := ufLevel_mono h1r
  unfold ufBaseNr
  simp only [show ¬ ufLevel rx rp₁ ≥ rx by omega, ↓reduceIte]
  split_ifs with hr_big
  · have hmul : rx ≤ (rx - ufLevel rx rp₁) * rx := by
      have : 1 ≤ rx - ufLevel rx rp₁ := by omega
      calc rx = 1 * rx := (Nat.one_mul rx).symm
        _ ≤ (rx - ufLevel rx rp₁) * rx := Nat.mul_le_mul_right rx this
    omega
  · push Not at hr_big
    rcases Nat.eq_or_lt_of_le hk_le with heq | hlt_k
    · have hi_lt : ufIter rx rp₁ + 1 ≤ ufIter rx rroot := by
        by_contra hlt_i
        have hle_i : ufIter rx rroot ≤ ufIter rx rp₁ := by omega
        have hspec := ufIter_spec rx rroot
        rw [← heq, hmax_x] at hspec
        have hmono := iterate_ackermann_mono (ufLevel rx rp₁) (a := rx)
          (Nat.add_le_add_right hle_i 1)
        omega
      have hi2_le : ufIter rx rroot ≤ rx := ufIter_le_rank hrx
      have hmul : rx ≤ (rx - ufLevel rx rp₁) * rx := by
        have : 1 ≤ rx - ufLevel rx rp₁ := by omega
        calc rx = 1 * rx := (Nat.one_mul rx).symm
          _ ≤ (rx - ufLevel rx rp₁) * rx := Nat.mul_le_mul_right rx this
      rw [← heq]; omega
    · have hmul : (rx - ufLevel rx rroot) * rx + rx ≤ (rx - ufLevel rx rp₁) * rx := by
        have : rx - ufLevel rx rroot + 1 ≤ rx - ufLevel rx rp₁ := by omega
        calc (rx - ufLevel rx rroot) * rx + rx
            = (rx - ufLevel rx rroot + 1) * rx := by ring
          _ ≤ (rx - ufLevel rx rp₁) * rx := Nat.mul_le_mul_right rx this
      omega

end AckermannPotential

/-! ### Abstract union-find forest model, potential, and heap invariant -/

section UFModelDefs

open UFPM

variable {α : Type} [LinearOrder α]

/-- Pure mathematical union-find forest state over a finite set of element addresses `elems`.
Every element `x ∈ elems` has a parent `par x ∈ elems` (`par x = x` iff `x` is a root) and rank
`rank x ≥ 1` strictly increasing along non-root edges. -/
structure UFModel where
  /-- Allocated union-find element addresses. -/
  elems : Finset ℕ
  /-- Parent function (`par x = x` iff `x` is a root). -/
  par : ℕ → ℕ
  /-- Mathematical rank (`≥ 1`; singletons have `rank = 1`). -/
  rank : ℕ → ℕ
  /-- Parent closure on `elems`. -/
  par_mem : ∀ x ∈ elems, par x ∈ elems
  /-- Every element has rank `≥ 1`. -/
  rank_pos : ∀ x ∈ elems, 1 ≤ rank x
  /-- Rank strictly increases from every non-root to its parent. -/
  rank_strict : ∀ x ∈ elems, par x ≠ x → rank x < rank (par x)

namespace UFModel

/-- Exact parent-chain path from `x` to its root using fuel `k`, returning `[x, par x, …, root]`. -/
@[expose] def pathToRoot (uf : UFModel) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x => if uf.par x = x then [x] else x :: uf.pathToRoot k (uf.par x)

/-- Upper bound on all ranks in `uf.elems`. -/
def maxRank (uf : UFModel) : ℕ :=
  uf.elems.sup uf.rank

private theorem rank_le_maxRank {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    uf.rank x ≤ uf.maxRank :=
  Finset.le_sup (f := uf.rank) hx

/-- Root representative of `x ∈ uf.elems`, obtained by iterating `uf.par` `uf.maxRank` times. -/
@[expose] def rootOf (uf : UFModel) (x : ℕ) : ℕ :=
  uf.par^[uf.maxRank] x

private theorem iterate_par_of_root {uf : UFModel} {r : ℕ} (hr : uf.par r = r) :
    ∀ k, uf.par^[k] r = r
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hr, iterate_par_of_root hr k]

private theorem iterate_par_mem {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    ∀ k, uf.par^[k] x ∈ uf.elems
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact uf.par_mem _ (iterate_par_mem hx k)

private theorem iterate_par_rank_ge {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    ∀ k, uf.par (uf.par^[k] x) = uf.par^[k] x ∨ uf.rank x + k ≤ uf.rank (uf.par^[k] x)
  | 0 => Or.inr (by simp)
  | k + 1 => by
    rcases iterate_par_rank_ge hx k with hrt | hge
    · left
      rw [Function.iterate_succ_apply', hrt]
      exact hrt
    · by_cases hrt : uf.par (uf.par^[k] x) = uf.par^[k] x
      · left; rw [Function.iterate_succ_apply', hrt]; exact hrt
      · right
        have hlt := uf.rank_strict _ (iterate_par_mem hx k) hrt
        rw [Function.iterate_succ_apply']; omega

/-- For any `x ∈ uf.elems`, `uf.rootOf x` is a root in `uf.elems`. -/
theorem rootOf_is_root {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    uf.rootOf x ∈ uf.elems ∧ uf.par (uf.rootOf x) = uf.rootOf x := by
  refine ⟨iterate_par_mem hx uf.maxRank, ?_⟩
  rcases iterate_par_rank_ge hx uf.maxRank with hrt | hge
  · exact hrt
  · have hpos := uf.rank_pos x hx
    have hle := rank_le_maxRank (iterate_par_mem hx uf.maxRank)
    omega

/-- `uf.rootOf` is invariant along parent edges. -/
theorem rootOf_par {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    uf.rootOf (uf.par x) = uf.rootOf x := by
  unfold rootOf
  have hrt := (rootOf_is_root hx).2
  unfold rootOf at hrt
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hrt]

/-- Every root is its own representative. -/
theorem rootOf_self {uf : UFModel} {r : ℕ} (hr : uf.par r = r) : uf.rootOf r = r :=
  iterate_par_of_root hr uf.maxRank

/-- Every element's rank is at most its root's rank. -/
theorem rank_le_rootOf {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    uf.rank x ≤ uf.rank (uf.rootOf x) := by
  have hgo : ∀ k, uf.rank x ≤ uf.rank (uf.par^[k] x) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases hrt : uf.par (uf.par^[m] x) = uf.par^[m] x
      · rw [hrt]; exact ih
      · exact le_trans ih (le_of_lt (uf.rank_strict _ (iterate_par_mem hx m) hrt))
  exact hgo uf.maxRank

/-- Equivalence class (current set `S`) containing `x`. -/
@[expose] def classOf (uf : UFModel) (x : ℕ) : Finset ℕ :=
  uf.elems.filter (fun y => uf.rootOf y = uf.rootOf x)

/-- Membership in `uf.classOf x` characterizes elements sharing the same root. -/
theorem mem_classOf_iff {uf : UFModel} {x y : ℕ} :
    y ∈ uf.classOf x ↔ y ∈ uf.elems ∧ uf.rootOf y = uf.rootOf x := by
  simp [classOf]

/-- Two distinct roots have disjoint equivalence classes. -/
theorem disjoint_classOf {uf : UFModel} {u v : ℕ} (hu : uf.par u = u) (hv : uf.par v = v)
    (hne : u ≠ v) : Disjoint (uf.classOf u) (uf.classOf v) := by
  rw [Finset.disjoint_left]
  intro y hyu hyv
  simp only [classOf, Finset.mem_filter, rootOf_self hu, rootOf_self hv] at hyu hyv
  exact hne (hyu.2.symm.trans hyv.2)

/-- Exponential rank-size invariant: every root `r` of rank `k` has `2 ^ (k - 1) ≤ |S(r)|`. -/
@[expose] def SizeInv (uf : UFModel) : Prop :=
  ∀ r ∈ uf.elems, uf.par r = r → 2 ^ (uf.rank r - 1) ≤ (uf.classOf r).card

/-- Every non-root `x ∈ uf.elems` has `ufLevel (uf.rank x) (uf.rank (uf.par x)) < α(|S(x)|)`. -/
theorem ufLevel_lt_inverseAckermann {uf : UFModel} (hsz : uf.SizeInv) {x : ℕ}
    (hx : x ∈ uf.elems) :
    ufLevel (uf.rank x) (uf.rank (uf.par x)) < Nat.inverseAckermann (uf.classOf x).card := by
  set r := uf.rootOf x
  have hrt := rootOf_is_root hx
  have hcls : uf.classOf x = uf.classOf r := by
    ext y; simp [classOf, r, rootOf_self hrt.2]
  have hpow : 2 ^ (uf.rank r - 1) ≤ (uf.classOf x).card := by
    rw [hcls]; exact hsz r hrt.1 hrt.2
  have hcard_pos : 1 ≤ (uf.classOf x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hlog : uf.rank r - 1 ≤ Nat.log 2 (uf.classOf x).card :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hpow
  have hrp_le : uf.rank (uf.par x) ≤ uf.rank r := by
    have := rank_le_rootOf (uf.par_mem x hx); rwa [rootOf_par hx] at this
  have hr_pos := uf.rank_pos r hrt.1
  have hack : Nat.log 2 (uf.classOf x).card + 1 <
      Nat.ackermann (Nat.inverseAckermann (uf.classOf x).card) 1 :=
    Nat.log_add_one_lt_ackermann_inverseAckermann (uf.classOf x).card
  have hrx_pos := uf.rank_pos x hx
  have hmono := Nat.ackermann_monotone_right (Nat.inverseAckermann (uf.classOf x).card) hrx_pos
  exact ufLevel_lt_of_lt_ackermann hrx_pos (Nat.one_le_inverseAckermann _) (by omega)

/-- Exact find path from `x` to `rootOf x` as a list `[v_0, …, v_d]` with `v_0 = x`,
`v_d = rootOf x`, `v_{j+1} = par v_j`, and `par v_j ≠ v_j` for `j < d`. -/
theorem exists_findPath {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    ∃ ps : List ℕ,
      ps.Nodup ∧
      (∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v ∧ uf.rootOf v = uf.rootOf x) ∧
      (∀ i (hi : i < ps.length),
        uf.par (ps[i]'hi) = if h : i + 1 < ps.length then ps[i + 1]'h else uf.rootOf x) ∧
      (ps = [] → uf.par x = x) ∧
      (∀ hne : ps ≠ [], ps[0]'(List.length_pos_of_ne_nil hne) = x) := by
  suffices ∀ (k : ℕ) (y : ℕ), y ∈ uf.elems → uf.maxRank - uf.rank y ≤ k →
      ∃ ps : List ℕ,
        ps.Nodup ∧
        (∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v ∧ uf.rootOf v = uf.rootOf y) ∧
        (∀ i (hi : i < ps.length),
          uf.par (ps[i]'hi) = if h : i + 1 < ps.length then ps[i + 1]'h else uf.rootOf y) ∧
        (ps = [] → uf.par y = y) ∧
        (∀ hne : ps ≠ [], ps[0]'(List.length_pos_of_ne_nil hne) = y) from
    this (uf.maxRank - uf.rank x) x hx le_rfl
  intro k
  induction k with
  | zero =>
    intro y hy hle
    have hrt : uf.par y = y := by
      by_contra hnr
      have h1 := uf.rank_strict y hy hnr
      have h2 := rank_le_maxRank (uf.par_mem y hy)
      omega
    exact ⟨[], List.nodup_nil, (fun _ h => by cases h), (fun _ h => by simp at h), fun _ => hrt,
      fun h => absurd rfl h⟩
  | succ k ih =>
    intro y hy hle
    by_cases hrt : uf.par y = y
    · exact ⟨[], List.nodup_nil, (fun _ h => by cases h), (fun _ h => by simp at h), fun _ => hrt,
        fun h => absurd rfl h⟩
    · have hpy := uf.par_mem y hy
      have hstr := uf.rank_strict y hy hrt
      have hmr := rank_le_maxRank hpy
      obtain ⟨ps, hnd, hmem, hstep, hnil, hhd⟩ := ih (uf.par y) hpy (by omega)
      have hy_not_ps : y ∉ ps := fun hm => by
        -- every node in `ps` has rank `≥ rank (par y) > rank y`
        have hge : ∀ i (hi : i < ps.length), uf.rank (uf.par y) ≤ uf.rank (ps[i]'hi) := by
          intro i
          induction i with
          | zero =>
            intro hi
            have hne : ps ≠ [] := List.ne_nil_of_length_pos (by omega)
            rw [hhd hne]
          | succ j ihj =>
            intro hi
            have hj : j < ps.length := by omega
            have hs := hstep j hj
            simp only [hi, ↓reduceDIte] at hs
            have hlt := uf.rank_strict _ (hmem _ (List.getElem_mem hj)).1
              (hmem _ (List.getElem_mem hj)).2.1
            rw [hs] at hlt
            exact le_trans (ihj hj) (le_of_lt hlt)
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
        have := hge i hi; rw [heq] at this; omega
      refine ⟨y :: ps, List.nodup_cons.mpr ⟨hy_not_ps, hnd⟩, ?_, ?_, (fun h => by cases h),
        fun _ => rfl⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨hy, hrt, rfl⟩
        · obtain ⟨h1, h2, h3⟩ := hmem v hv'
          exact ⟨h1, h2, h3.trans (rootOf_par hy)⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          split_ifs with h1
          · have hne : ps ≠ [] := by
              intro h0; subst h0; simp at h1
            simp only [List.getElem_cons_succ]
            exact (hhd hne).symm
          · have hps0 : ps = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at h1; omega)
            rw [← rootOf_par hy, rootOf_self (hnil hps0)]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j < ps.length := by simp at hi; omega
          have hs := hstep j hj
          rw [rootOf_par hy] at hs
          split_ifs with h1
          · have hj1 : j + 1 < ps.length := by simp at h1; omega
            simp only [hj1, ↓reduceDIte] at hs; exact hs
          · have hj1 : ¬ j + 1 < ps.length := by simp at h1; omega
            simp only [hj1, ↓reduceDIte] at hs; exact hs

/-- Local node potential (independent of global `n` and set size `|S|`):
* root of rank `r`: `15 * r^2 + 37 * r`,
* non-root of rank `r` with parent rank `r_p`: `15 * ufBaseNr r r_p`. -/
@[expose] noncomputable def nodePot (uf : UFModel) (x : ℕ) : ℕ :=
  if uf.par x = x then 15 * (uf.rank x) ^ 2 + 37 * uf.rank x
  else 15 * ufBaseNr (uf.rank x) (uf.rank (uf.par x))

/-- Total local potential of the union-find forest `uf`. -/
@[expose] noncomputable def potential (uf : UFModel) : ℕ :=
  ∑ x ∈ uf.elems, uf.nodePot x

/-- An empty union-find forest has zero potential. -/
theorem potential_of_elems_empty {uf : UFModel} (h : uf.elems = ∅) : uf.potential = 0 := by
  simp [potential, h]

/-- Model update for `MakeSet(x)`: adds fresh singleton `x ∉ uf.elems`. -/
@[expose, simps] def makeSet (uf : UFModel) (x : ℕ) (hx : x ∉ uf.elems) : UFModel where
  elems := insert x uf.elems
  par := Function.update uf.par x x
  rank := Function.update uf.rank x 1
  par_mem y hy := by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · simp
    · have hne : y ≠ x := fun h => hx (h ▸ hy')
      simp [hne, Finset.mem_insert_of_mem (uf.par_mem y hy')]
  rank_pos y hy := by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · simp
    · have hne : y ≠ x := fun h => hx (h ▸ hy')
      simp [hne, uf.rank_pos y hy']
  rank_strict y hy hnr := by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · simp at hnr
    · have hne : y ≠ x := fun h => hx (h ▸ hy')
      have hpne : uf.par y ≠ x := fun h => hx (h ▸ uf.par_mem y hy')
      simp only [Function.update_of_ne hne, Function.update_of_ne hpne] at hnr ⊢
      exact uf.rank_strict y hy' hnr

/-- Model update for `Link(u, v)` (`u ≠ v` distinct roots in `uf.elems`): attaches the lower-rank
root under the higher-rank root (or `u` under `v` with `rank v + 1` on a tie). -/
@[expose, simps] def link (uf : UFModel) {u v : ℕ} (hu : u ∈ uf.elems) (hv : v ∈ uf.elems)
    (hru : uf.par u = u) (hrv : uf.par v = v) (hne : u ≠ v) : UFModel where
  elems := uf.elems
  par := if uf.rank u > uf.rank v then Function.update uf.par v u
         else Function.update uf.par u v
  rank := if uf.rank u = uf.rank v then Function.update uf.rank v (uf.rank v + 1)
          else uf.rank
  par_mem y hy := by
    split_ifs
    · by_cases hyv : y = v <;> simp [hyv, hu, uf.par_mem y hy]
    · by_cases hyu : y = u <;> simp [hyu, hv, uf.par_mem y hy]
  rank_pos y hy := by
    split_ifs
    · by_cases hyv : y = v
      · subst hyv; simp
      · simp [hyv, uf.rank_pos y hy]
    · exact uf.rank_pos y hy
  rank_strict y hy hnr := by
    by_cases hgt : uf.rank u > uf.rank v
    · have hne_r : uf.rank u ≠ uf.rank v := by omega
      simp only [hgt, ↓reduceIte, hne_r] at hnr ⊢
      by_cases hyv : y = v
      · subst hyv; simp only [Function.update_self]; exact hgt
      · simp only [Function.update_of_ne hyv] at hnr ⊢
        exact uf.rank_strict y hy hnr
    · simp only [hgt, ↓reduceIte] at hnr ⊢
      by_cases heq : uf.rank u = uf.rank v
      · simp only [heq, ↓reduceIte]
        by_cases hyu : y = u
        · subst hyu; simp only [Function.update_self, Function.update_of_ne hne]; omega
        · simp only [Function.update_of_ne hyu] at hnr ⊢
          have h1 := uf.rank_strict y hy hnr
          have hyv : y ≠ v := fun h => hnr (h ▸ hrv)
          simp only [Function.update_of_ne hyv]
          by_cases hpv : uf.par y = v
          · rw [hpv, Function.update_self]; rw [hpv] at h1; omega
          · rw [Function.update_of_ne hpv]; exact h1
      · simp only [heq, ↓reduceIte]
        by_cases hyu : y = u
        · subst hyu; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hyu] at hnr ⊢
          exact uf.rank_strict y hy hnr

/-- Model update for `Find(x)` path compression: sets `par v := rootOf x` for every `v ∈ ps`. -/
@[expose, simps] def compress (uf : UFModel) {x : ℕ} (hx : x ∈ uf.elems) (ps : List ℕ)
    (hmem : ∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v ∧ uf.rootOf v = uf.rootOf x) : UFModel where
  elems := uf.elems
  par := fun v => if v ∈ ps then uf.rootOf x else uf.par v
  rank := uf.rank
  par_mem y hy := by
    split_ifs
    · exact (rootOf_is_root hx).1
    · exact uf.par_mem y hy
  rank_pos := uf.rank_pos
  rank_strict y hy hnr := by
    split_ifs with h1
    · have hrt := rootOf_is_root hx
      have hy_nr := (hmem y h1).2.1
      have h1_lt := uf.rank_strict y hy hy_nr
      have h2_le := rank_le_rootOf (uf.par_mem y hy)
      rw [rootOf_par hy, (hmem y h1).2.2] at h2_le
      omega
    · exact uf.rank_strict y hy (by simpa [h1] using hnr)

/-! ### Exact `rootOf`, `SizeInv`, and amortized potential theorems for `UFModel` -/

theorem rootOf_makeSet {uf : UFModel} {x : ℕ} (hx : x ∉ uf.elems) :
    (uf.makeSet x hx).rootOf x = x ∧
    ∀ y ∈ uf.elems, (uf.makeSet x hx).rootOf y = uf.rootOf y := by
  refine ⟨rootOf_self (by simp [makeSet]), fun y hy => ?_⟩
  have hiter : ∀ k, (uf.makeSet x hx).par^[k] y = uf.par^[k] y := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hmem := iterate_par_mem hy m
      have hne : uf.par^[m] y ≠ x := fun h => hx (h ▸ hmem)
      simp [makeSet, hne]
  have hmr : uf.maxRank ≤ (uf.makeSet x hx).maxRank := by
    apply Finset.sup_le; intro z hz
    have hne : z ≠ x := fun h => hx (h ▸ hz)
    have hle := rank_le_maxRank (uf := uf.makeSet x hx) (Finset.mem_insert_of_mem hz)
    simpa [makeSet, hne] using hle
  unfold rootOf
  rw [hiter, show (uf.makeSet x hx).maxRank = ((uf.makeSet x hx).maxRank - uf.maxRank) + uf.maxRank
    by omega, Function.iterate_add_apply]
  exact iterate_par_of_root (rootOf_is_root hy).2 _

theorem sizeInv_makeSet {uf : UFModel} (hsz : uf.SizeInv) {x : ℕ} (hx : x ∉ uf.elems) :
    (uf.makeSet x hx).SizeInv := by
  intro r hr hrt
  obtain ⟨hrx, hry⟩ := rootOf_makeSet hx
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · simp only [makeSet, Function.update_self, Nat.sub_self, pow_zero]
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., rfl⟩⟩
  · have hne : r ≠ x := fun h => hx (h ▸ hr')
    have hrt0 : uf.par r = r := by simpa [makeSet, hne] using hrt
    have hsub : uf.classOf r ⊆ (uf.makeSet x hx).classOf r := by
      intro y hy
      simp only [classOf, Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_insert_of_mem hy.1, by rw [hry y hy.1, hry r hr', hy.2]⟩
    have hcard := Finset.card_le_card hsub
    simpa [makeSet, hne] using le_trans (hsz r hr' hrt0) hcard

theorem potential_makeSet {uf : UFModel} {x : ℕ} (hx : x ∉ uf.elems) :
    (uf.makeSet x hx).potential = uf.potential + 52 := by
  unfold potential
  rw [show (uf.makeSet x hx).elems = insert x uf.elems from rfl, Finset.sum_insert hx]
  have hpx : (uf.makeSet x hx).nodePot x = 52 := by simp [nodePot, makeSet]
  have hsum : ∑ y ∈ uf.elems, (uf.makeSet x hx).nodePot y = ∑ y ∈ uf.elems, uf.nodePot y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    have hpne : uf.par y ≠ x := fun h => hx (h ▸ uf.par_mem y hy)
    simp [nodePot, makeSet, hne, hpne]
  rw [hpx, hsum, Nat.add_comm]

theorem rootOf_link {uf : UFModel} {u v : ℕ} (hu : u ∈ uf.elems) (hv : v ∈ uf.elems)
    (hru : uf.par u = u) (hrv : uf.par v = v) (hne : u ≠ v) :
    let w := if uf.rank u > uf.rank v then u else v
    ∀ y ∈ uf.elems, (uf.link hu hv hru hrv hne).rootOf y =
      if uf.rootOf y = u ∨ uf.rootOf y = v then w else uf.rootOf y := by
  intro w y hy
  set uf' := uf.link hu hv hru hrv hne
  have hbase : ∀ z ∈ uf.elems, uf.par z = z →
      uf'.rootOf z = if uf.rootOf z = u ∨ uf.rootOf z = v then w else uf.rootOf z := by
    intro z hz hrz
    rw [rootOf_self hrz]
    by_cases hzu : z = u
    · subst hzu; simp only [true_or, ↓reduceIte]
      dsimp only [w]; split_ifs with hgt
      · have hrt : uf'.par z = z := by simp [uf', link, hgt, hne, hru]
        exact rootOf_self hrt
      · have hp : uf'.par z = v := by simp [uf', link, hgt]
        have hrt : uf'.par v = v := by simp [uf', link, hgt, hne.symm, hrv]
        rw [← rootOf_par (uf := uf') hz, hp]
        exact rootOf_self hrt
    · by_cases hzv : z = v
      · subst hzv; simp only [or_true, ↓reduceIte]
        dsimp only [w]; split_ifs with hgt
        · have hp : uf'.par z = u := by simp [uf', link, hgt]
          have hrt : uf'.par u = u := by simp [uf', link, hgt, hne, hru]
          rw [← rootOf_par (uf := uf') hz, hp]
          exact rootOf_self hrt
        · have hrt : uf'.par z = z := by simp [uf', link, hgt, hne.symm, hrv]
          exact rootOf_self hrt
      · simp only [hzu, hzv, or_self, ↓reduceIte]
        have hp : uf'.par z = z := by
          dsimp only [uf', link]; split_ifs <;> simp [hzu, hzv, hrz]
        exact rootOf_self hp
  suffices ∀ (k : ℕ) (z : ℕ), z ∈ uf.elems → uf.maxRank - uf.rank z ≤ k →
      uf'.rootOf z = if uf.rootOf z = u ∨ uf.rootOf z = v then w else uf.rootOf z from
    this (uf.maxRank - uf.rank y) y hy le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz hle
    have hrz : uf.par z = z := by
      by_contra hnr
      have h1 := uf.rank_strict z hz hnr
      have h2 := rank_le_maxRank (uf.par_mem z hz)
      omega
    exact hbase z hz hrz
  | succ k ih =>
    intro z hz hle
    by_cases hrz : uf.par z = z
    · exact hbase z hz hrz
    · have hzu : z ≠ u := fun h => hrz (h ▸ hru)
      have hzv : z ≠ v := fun h => hrz (h ▸ hrv)
      have hp : uf'.par z = uf.par z := by
        dsimp only [uf', link]; split_ifs <;> simp [hzu, hzv]
      have hstr := uf.rank_strict z hz hrz
      have hmr := rank_le_maxRank (uf.par_mem z hz)
      rw [← rootOf_par (uf := uf') hz, hp, ih (uf.par z) (uf.par_mem z hz) (by omega),
        rootOf_par hz]

theorem sizeInv_link {uf : UFModel} (hsz : uf.SizeInv) {u v : ℕ} (hu : u ∈ uf.elems)
    (hv : v ∈ uf.elems) (hru : uf.par u = u) (hrv : uf.par v = v) (hne : u ≠ v) :
    (uf.link hu hv hru hrv hne).SizeInv := by
  set uf' := uf.link hu hv hru hrv hne
  set w := if uf.rank u > uf.rank v then u else v
  have hrt_fn := rootOf_link hu hv hru hrv hne
  have hdisj := disjoint_classOf hru hrv hne
  intro r hr hrr
  by_cases hrw : r = w
  · subst hrw
    have hcls : uf'.classOf w = uf.classOf u ∪ uf.classOf v := by
      ext y
      simp only [classOf, Finset.mem_filter, Finset.mem_union, rootOf_self hru, rootOf_self hrv]
      constructor
      · rintro ⟨hy, hyeq⟩
        rw [hrt_fn y hy, rootOf_self hrr] at hyeq
        by_cases h : uf.rootOf y = u ∨ uf.rootOf y = v
        · exact h.elim (fun h1 => Or.inl ⟨hy, h1⟩) (fun h2 => Or.inr ⟨hy, h2⟩)
        · simp only [h, ↓reduceIte] at hyeq
          have hw_uv : w = u ∨ w = v := by dsimp only [w]; split_ifs <;> simp
          rcases hw_uv with h1 | h2
          · exact absurd (Or.inl (hyeq.trans h1)) h
          · exact absurd (Or.inr (hyeq.trans h2)) h
      · rintro (⟨hy, h1⟩ | ⟨hy, h2⟩)
        · exact ⟨hy, by rw [hrt_fn y hy, rootOf_self hrr]; simp only [h1, true_or, ↓reduceIte]; rfl⟩
        · exact ⟨hy, by rw [hrt_fn y hy, rootOf_self hrr]; simp only [h2, or_true, ↓reduceIte]; rfl⟩
    rw [hcls, Finset.card_union_of_disjoint hdisj]
    have hcu := hsz u hu hru
    have hcv := hsz v hv hrv
    by_cases hgt : uf.rank u > uf.rank v
    · have hne_r : uf.rank u ≠ uf.rank v := by omega
      have hrk : uf'.rank w = uf.rank u := by simp [uf', link, w, hgt, hne_r]
      rw [hrk]; omega
    · by_cases heq : uf.rank u = uf.rank v
      · have hrk : uf'.rank w = uf.rank v + 1 := by simp [uf', link, w, heq]
        have hrpos := uf.rank_pos v hv
        rw [hrk, Nat.add_sub_cancel, show uf.rank v = (uf.rank v - 1) + 1 by omega, pow_succ]
        rw [heq] at hcu
        have : 2 ^ (uf.rank v - 1) * 2 = 2 ^ (uf.rank v - 1) + 2 ^ (uf.rank v - 1) := by ring
        omega
      · have hrk : uf'.rank w = uf.rank v := by simp [uf', link, w, hgt, heq]
        rw [hrk]; omega
  · have hru_ne : r ≠ u := by
      intro h; subst h
      dsimp only [w] at hrw
      split_ifs at hrw with hgt
      · exact hrw rfl
      · have hp : uf'.par r = v := by simp [uf', link, hgt]
        exact hne (hrr.symm.trans hp)
    have hrv_ne : r ≠ v := by
      intro h; subst h
      dsimp only [w] at hrw
      split_ifs at hrw with hgt
      · have hp : uf'.par r = u := by simp [uf', link, hgt]
        exact hne (hp.symm.trans hrr)
      · exact hrw rfl
    have hrt0 : uf.par r = r := by
      dsimp only [uf', link] at hrr; split_ifs at hrr <;> simpa [hru_ne, hrv_ne] using hrr
    have hrk : uf'.rank r = uf.rank r := by
      dsimp only [uf', link]; split_ifs <;> simp [hrv_ne]
    have hsub : uf.classOf r ⊆ uf'.classOf r := by
      intro y hy
      simp only [classOf, Finset.mem_filter, rootOf_self hrt0, rootOf_self hrr] at hy ⊢
      refine ⟨hy.1, ?_⟩
      rw [hrt_fn y hy.1, hy.2]
      simp only [hru_ne, hrv_ne, or_self, ↓reduceIte]
    rw [hrk]
    exact le_trans (hsz r hr hrt0) (Finset.card_le_card hsub)

theorem potential_link {uf : UFModel} {u v : ℕ} (hu : u ∈ uf.elems) (hv : v ∈ uf.elems)
    (hru : uf.par u = u) (hrv : uf.par v = v) (hne : u ≠ v) :
    7 * min (uf.rank u) (uf.rank v) + (uf.link hu hv hru hrv hne).potential ≤
      uf.potential + 52 := by
  set uf' := uf.link hu hv hru hrv hne
  have hoth : ∀ y ∈ uf.elems, y ≠ u → y ≠ v → uf'.nodePot y ≤ uf.nodePot y := by
    intro y hy hyu hyv
    have hpar_eq : uf'.par y = uf.par y := by
      dsimp only [uf', link]; split_ifs <;> simp [hyu, hyv]
    have hrk_eq : uf'.rank y = uf.rank y := by
      dsimp only [uf', link]; split_ifs <;> simp [hyv]
    have hprk_ge : uf.rank (uf.par y) ≤ uf'.rank (uf.par y) := by
      dsimp only [uf', link]; split_ifs
      · by_cases hpv : uf.par y = v <;> simp [hpv]
      · exact le_rfl
    unfold nodePot; rw [hpar_eq, hrk_eq]
    split_ifs with hrt
    · exact le_rfl
    · exact Nat.mul_le_mul_left 15 (ufBaseNr_anti (uf.rank_pos y hy) hprk_ge)
  -- Split `uf.elems` into `{u, v}` and `rest = (uf.elems.erase u).erase v`
  set rest := (uf.elems.erase u).erase v
  have hv_er : v ∈ uf.elems.erase u := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
  have hsum_eq (f : ℕ → ℕ) :
      ∑ y ∈ uf.elems, f y = f u + f v + ∑ y ∈ rest, f y := by
    have h1 := (Finset.add_sum_erase uf.elems f hu).symm
    have h2 := (Finset.add_sum_erase (uf.elems.erase u) f hv_er).symm
    rw [h1, h2]; ring
  unfold potential
  change 7 * min (uf.rank u) (uf.rank v) + ∑ y ∈ uf.elems, uf'.nodePot y ≤
    ∑ y ∈ uf.elems, uf.nodePot y + 52
  rw [hsum_eq uf'.nodePot, hsum_eq uf.nodePot]
  have hrest_le : ∑ y ∈ rest, uf'.nodePot y ≤ ∑ y ∈ rest, uf.nodePot y :=
    Finset.sum_le_sum fun y hy => by
      have h1 := Finset.mem_erase.mp hy
      have h2 := Finset.mem_erase.mp h1.2
      exact hoth y h2.2 h2.1 h1.1
  have hpu0 : uf.nodePot u = 15 * (uf.rank u) ^ 2 + 37 * uf.rank u := by simp [nodePot, hru]
  have hpv0 : uf.nodePot v = 15 * (uf.rank v) ^ 2 + 37 * uf.rank v := by simp [nodePot, hrv]
  by_cases hgt : uf.rank u > uf.rank v
  · have hne_r : uf.rank u ≠ uf.rank v := by omega
    have hpu' : uf'.nodePot u = 15 * (uf.rank u) ^ 2 + 37 * uf.rank u := by
      simp [nodePot, uf', link, hgt, hne_r, hne, hru]
    have hpv' : uf'.nodePot v ≤ 15 * (uf.rank v) ^ 2 := by
      have hp : uf'.par v = u := by simp [uf', link, hgt]
      have hr : uf'.rank v = uf.rank v := by simp [uf', link, hne_r]
      unfold nodePot
      rw [hp, hr]
      simp only [hne, ↓reduceIte]
      exact Nat.mul_le_mul_left 15 (ufBaseNr_le_sq _ _)
    have hmin : min (uf.rank u) (uf.rank v) = uf.rank v := min_eq_right (le_of_lt hgt)
    rw [hmin, hpu0, hpv0, hpu']; omega
  · by_cases heq : uf.rank u = uf.rank v
    · have hpu' : uf'.nodePot u ≤ 15 * (uf.rank u) ^ 2 := by
        have hp : uf'.par u = v := by simp [uf', link, hgt]
        have hr : uf'.rank u = uf.rank u := by simp [uf', link, heq, hne]
        unfold nodePot
        rw [hp, hr]
        simp only [hne.symm, ↓reduceIte]
        exact Nat.mul_le_mul_left 15 (ufBaseNr_le_sq _ _)
      have hpv' : uf'.nodePot v = 15 * (uf.rank v + 1) ^ 2 + 37 * (uf.rank v + 1) := by
        have hp : uf'.par v = v := by simp [uf', link, hgt, hne.symm, hrv]
        have hr : uf'.rank v = uf.rank v + 1 := by simp [uf', link, heq]
        simp [nodePot, hp, hr]
      have hmin : min (uf.rank u) (uf.rank v) = uf.rank v := by rw [heq, min_self]
      rw [heq] at hpu0 hpu'
      rw [hmin, hpu0, hpv0, hpv']
      have halg : 15 * (uf.rank v + 1) ^ 2 + 37 * (uf.rank v + 1) =
          15 * (uf.rank v) ^ 2 + 67 * uf.rank v + 52 := by ring
      omega
    · have hpu' : uf'.nodePot u ≤ 15 * (uf.rank u) ^ 2 := by
        have hp : uf'.par u = v := by simp [uf', link, hgt]
        have hr : uf'.rank u = uf.rank u := by simp [uf', link, heq]
        unfold nodePot
        rw [hp, hr]
        simp only [hne.symm, ↓reduceIte]
        exact Nat.mul_le_mul_left 15 (ufBaseNr_le_sq _ _)
      have hpv' : uf'.nodePot v = 15 * (uf.rank v) ^ 2 + 37 * uf.rank v := by
        simp [nodePot, uf', link, hgt, heq, hne.symm, hrv]
      have hmin : min (uf.rank u) (uf.rank v) = uf.rank u := min_eq_left (by omega)
      rw [hmin, hpu0, hpv0, hpv']; omega

theorem rootOf_compress {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) {ps : List ℕ}
    (hmem : ∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v ∧ uf.rootOf v = uf.rootOf x) :
    ∀ y ∈ uf.elems, (uf.compress hx ps hmem).rootOf y = uf.rootOf y := by
  set uf' := uf.compress hx ps hmem
  have hrt_x := rootOf_is_root hx
  have hrt_not_ps : uf.rootOf x ∉ ps := fun hm => (hmem _ hm).2.1 hrt_x.2
  have hrt_fix : uf'.par (uf.rootOf x) = uf.rootOf x := by
    simp [uf', compress, hrt_not_ps, hrt_x.2]
  suffices ∀ (k : ℕ) (z : ℕ), z ∈ uf.elems → uf.maxRank - uf.rank z ≤ k →
      uf'.rootOf z = uf.rootOf z from fun y hy => this (uf.maxRank - uf.rank y) y hy le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz hle
    have hrz : uf.par z = z := by
      by_contra hnr
      have h1 := uf.rank_strict z hz hnr
      have h2 := rank_le_maxRank (uf.par_mem z hz)
      omega
    have hz_nps : z ∉ ps := fun hm => (hmem z hm).2.1 hrz
    rw [rootOf_self hrz, rootOf_self (by simp [uf', compress, hz_nps, hrz])]
  | succ k ih =>
    intro z hz hle
    by_cases hzps : z ∈ ps
    · have hp : uf'.par z = uf.rootOf x := by simp [uf', compress, hzps]
      rw [← rootOf_par (uf := uf') hz, hp, rootOf_self hrt_fix, (hmem z hzps).2.2]
    · by_cases hrz : uf.par z = z
      · rw [rootOf_self hrz, rootOf_self (by simp [uf', compress, hzps, hrz])]
      · have hp : uf'.par z = uf.par z := by simp [uf', compress, hzps]
        have hstr := uf.rank_strict z hz hrz
        have hmr := rank_le_maxRank (uf.par_mem z hz)
        rw [← rootOf_par (uf := uf') hz, hp, ih (uf.par z) (uf.par_mem z hz) (by omega),
          rootOf_par hz]

theorem sizeInv_compress {uf : UFModel} (hsz : uf.SizeInv) {x : ℕ} (hx : x ∈ uf.elems)
    {ps : List ℕ}
    (hmem : ∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v ∧ uf.rootOf v = uf.rootOf x) :
    (uf.compress hx ps hmem).SizeInv := by
  intro r hr hrr
  have hrt_fn := rootOf_compress hx hmem
  have hr_nps : r ∉ ps := by
    intro hm
    have hp : (uf.compress hx ps hmem).par r = uf.rootOf x := by simp [compress, hm]
    rw [hp] at hrr
    exact (hmem r hm).2.1 (hrr.symm ▸ (rootOf_is_root hx).2)
  have hrr0 : uf.par r = r := by simpa [compress, hr_nps] using hrr
  have hcls : (uf.compress hx ps hmem).classOf r = uf.classOf r := by
    ext y
    simp only [classOf, Finset.mem_filter]
    change (y ∈ uf.elems ∧ (uf.compress hx ps hmem).rootOf y = (uf.compress hx ps hmem).rootOf r) ↔
      (y ∈ uf.elems ∧ uf.rootOf y = uf.rootOf r)
    exact ⟨fun ⟨hy, he⟩ => ⟨hy, by rwa [hrt_fn y hy, hrt_fn r hr] at he⟩,
      fun ⟨hy, he⟩ => ⟨hy, by rw [hrt_fn y hy, hrt_fn r hr]; exact he⟩⟩
  rw [hcls]; exact hsz r hr hrr0

/-- Key amortized potential drop for `Find(x)` path compression (`Lemma 9`):
`15 * (ps.length + 1) + uf'.potential ≤ uf.potential + 30 * Nat.inverseAckermann |S(x)| + 30`. -/
theorem potential_compress {uf : UFModel} (hsz : uf.SizeInv) {x : ℕ} (hx : x ∈ uf.elems)
    {ps : List ℕ} (hnd : ps.Nodup)
    (hmem : ∀ v ∈ ps, v ∈ uf.elems ∧ uf.par v ≠ v ∧ uf.rootOf v = uf.rootOf x)
    (hstep : ∀ i (hi : i < ps.length),
      uf.par (ps[i]'hi) = if h : i + 1 < ps.length then ps[i + 1]'h else uf.rootOf x) :
    15 * (ps.length + 1) + (uf.compress hx ps hmem).potential ≤
      uf.potential + 30 * Nat.inverseAckermann (uf.classOf x).card + 30 := by
  set uf' := uf.compress hx ps hmem
  set g := Nat.inverseAckermann (uf.classOf x).card
  set r := uf.rootOf x
  have hrt_x := rootOf_is_root hx
  -- For every `y ∈ uf.elems`, `uf'.nodePot y ≤ uf.nodePot y`
  have hnode_le : ∀ y ∈ uf.elems, uf'.nodePot y ≤ uf.nodePot y := by
    intro y hy
    by_cases hyps : y ∈ ps
    · have hy_nr := (hmem y hyps).2.1
      have hy_par' : uf'.par y = r := by simp [uf', compress, hyps, r]
      have hy_nr' : uf'.par y ≠ y := fun h => hy_nr ((h.symm.trans hy_par') ▸ hrt_x.2)
      have hrp_le : uf.rank (uf.par y) ≤ uf.rank r := by
        have := rank_le_rootOf (uf.par_mem y hy)
        rwa [rootOf_par hy, (hmem y hyps).2.2] at this
      unfold nodePot
      have hy_r : r ≠ y := fun h => hy_nr' (hy_par'.trans h)
      simp only [hy_nr, hy_par', hy_r, ↓reduceIte]
      change 15 * ufBaseNr (uf.rank y) (uf.rank r) ≤ 15 * ufBaseNr (uf.rank y) (uf.rank (uf.par y))
      exact Nat.mul_le_mul_left 15 (ufBaseNr_anti (uf.rank_pos y hy) hrp_le)
    · have hy_par' : uf'.par y = uf.par y := by simp [uf', compress, hyps]
      simp [nodePot, uf', compress, hyps]
  -- Rank is strictly increasing along `ps`
  have hrank_inc : ∀ i j (hi : i < ps.length) (hj : j < ps.length),
      i < j → uf.rank (ps[i]'hi) < uf.rank (ps[j]'hj) := by
    intro i j hi hj hij
    induction j, hij using Nat.le_induction with
    | base =>
      have hs := hstep i hi
      simp only [hj, ↓reduceDIte] at hs
      have hlt := uf.rank_strict _ (hmem _ (List.getElem_mem hi)).1
        (hmem _ (List.getElem_mem hi)).2.1
      rwa [hs] at hlt
    | succ m hm ih =>
      have hm_lt : m < ps.length := by omega
      have hs := hstep m hm_lt
      simp only [hj, ↓reduceDIte] at hs
      have hlt := uf.rank_strict _ (hmem _ (List.getElem_mem hm_lt)).1
        (hmem _ (List.getElem_mem hm_lt)).2.1
      rw [hs] at hlt
      exact lt_trans (ih hm_lt) hlt
  -- Every `i < ps.length` has `lvl i < g`
  let lvl : Fin ps.length → ℕ := fun i => ufLevel (uf.rank (ps[i.1]'i.2))
    (uf.rank (uf.par (ps[i.1]'i.2)))
  have hlvl_lt : ∀ i : Fin ps.length, lvl i < g := fun i => by
    have hm := hmem (ps[i.1]'i.2) (List.getElem_mem i.2)
    have hcls : uf.classOf (ps[i.1]'i.2) = uf.classOf x := by
      ext y; simp [classOf, hm.2.2, r]
    have h := ufLevel_lt_inverseAckermann hsz hm.1
    rwa [hcls] at h
  -- Partition `Fin ps.length` into:
  -- B1: `{i | i.1 + 1 = ps.length}` (card ≤ 1)
  -- B2: `{i | uf.rank ps[i] < g}` (card ≤ g, since rank is strictly increasing on `Fin ps.length`)
  -- B3: `{i | i.1 + 1 < ps.length ∧ ∀ j : Fin ps.length, i < j → lvl j < lvl i}` (card ≤ g)
  -- B4: all remaining `i`: drop `nodePot` by ≥ 15!
  let B1 : Finset (Fin ps.length) := Finset.univ.filter (fun i => i.1 + 1 = ps.length)
  let B2 : Finset (Fin ps.length) := Finset.univ.filter (fun i => uf.rank (ps[i.1]'i.2) < g)
  let B3 : Finset (Fin ps.length) :=
    Finset.univ.filter (fun i => ∀ j : Fin ps.length, i < j → lvl j < lvl i)
  let B4 : Finset (Fin ps.length) :=
    Finset.univ.filter (fun i =>
      i.1 + 1 < ps.length ∧ g ≤ uf.rank (ps[i.1]'i.2) ∧
      ∃ j : Fin ps.length, i < j ∧ lvl i ≤ lvl j)
  have hB1_card : B1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  have hB2_card : B2.card ≤ g := by
    have hinj : Set.InjOn (fun i : Fin ps.length => uf.rank (ps[i.1]'i.2))
      (B2 : Set (Fin ps.length)) := by
      intro a _ b _ heq
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hrank_inc a.1 b.1 a.2 b.2 hlt; omega
      · have := hrank_inc b.1 a.1 b.2 a.2 hgt; omega
    have hmap : B2.image (fun i : Fin ps.length => uf.rank (ps[i.1]'i.2)) ⊆ Finset.range g := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    calc B2.card = (B2.image (fun i : Fin ps.length => uf.rank (ps[i.1]'i.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range g).card := Finset.card_le_card hmap
      _ = g := Finset.card_range g
  have hB3_card : B3.card ≤ g := by
    have hinj : Set.InjOn lvl (B3 : Set (Fin ps.length)) := by
      intro a ha b hb heq
      simp only [B3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := ha b hlt; omega
      · have := hb a hgt; omega
    have hmap : B3.image lvl ⊆ Finset.range g := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hlvl_lt i)
    calc B3.card = (B3.image lvl).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range g).card := Finset.card_le_card hmap
      _ = g := Finset.card_range g
  have hcover : (Finset.univ : Finset (Fin ps.length)) ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro i _
    by_cases h1 : i.1 + 1 = ps.length
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
    · by_cases h2 : uf.rank (ps[i.1]'i.2) < g
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
      · by_cases h3 : ∀ j : Fin ps.length, i < j → lvl j < lvl i
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
        · push Not at h2 h3
          obtain ⟨j, hij, hle⟩ := h3
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2, j, hij, hle⟩)
  have hlen_le : ps.length ≤ 2 * g + 1 + B4.card := by
    have h1 := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
    have h3 := Finset.card_union_le (B1 ∪ B2) B3
    have h4 := Finset.card_union_le B1 B2
    omega
  -- Every `i ∈ B4` drops `nodePot` by ≥ 15!
  have hB4_drop : ∀ i ∈ B4, uf'.nodePot (ps[i.1]'i.2) + 15 ≤ uf.nodePot (ps[i.1]'i.2) := by
    intro i hi
    simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hi1, hrk_ge, j, hij, hlvl_ij⟩ := hi
    set vi := ps[i.1]'i.2
    set vj := ps[j.1]'j.2
    have hvi_m := hmem vi (List.getElem_mem i.2)
    have hvj_m := hmem vj (List.getElem_mem j.2)
    have hpi_eq : uf.par vi = ps[i.1 + 1]'hi1 := by
      have hs := hstep i.1 i.2; simp only [hi1, ↓reduceDIte] at hs; exact hs
    have hrpi_le_vj : uf.rank (uf.par vi) ≤ uf.rank vj := by
      rw [hpi_eq]
      rcases Nat.eq_or_lt_of_le (show i.1 + 1 ≤ j.1 from hij) with heq | hlt
      · simp [vj, heq]
      · exact le_of_lt (hrank_inc (i.1 + 1) j.1 hi1 j.2 hlt)
    have hrpj_le_r : uf.rank (uf.par vj) ≤ uf.rank r := by
      have := rank_le_rootOf (uf.par_mem vj hvj_m.1)
      rwa [rootOf_par hvj_m.1, hvj_m.2.2] at this
    have hdrop := ufBaseNr_drop (uf.rank_pos vi hvi_m.1) (uf.rank_strict vi hvi_m.1 hvi_m.2.1)
      (uf.rank_pos vj hvj_m.1) (uf.rank_strict vj hvj_m.1 hvj_m.2.1)
      hrpi_le_vj hrpj_le_r hlvl_ij (lt_of_lt_of_le (hlvl_lt i) hrk_ge)
    have hvi_ps : vi ∈ ps := List.getElem_mem i.2
    have hvi_par' : uf'.par vi = r := by simp [uf', compress, hvi_ps, r]
    have hvi_nr' : uf'.par vi ≠ vi := fun h => hvi_m.2.1 ((h.symm.trans hvi_par') ▸ hrt_x.2)
    unfold nodePot
    have hvi_r : r ≠ vi := fun h => hvi_nr' (hvi_par'.trans h)
    simp only [hvi_m.2.1, hvi_par', hvi_r, ↓reduceIte]
    change 15 * ufBaseNr (uf.rank vi) (uf.rank r) + 15 ≤
      15 * ufBaseNr (uf.rank vi) (uf.rank (uf.par vi))
    omega
  -- Map `B4` injectively into `uf.elems` via `i ↦ ps[i]`
  let dropSet : Finset ℕ := B4.image (fun i : Fin ps.length => ps[i.1]'i.2)
  have hdrop_sub : dropSet ⊆ uf.elems := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hmem _ (List.getElem_mem i.2)).1
  have hdrop_card : dropSet.card = B4.card := by
    refine Finset.card_image_of_injOn fun a _ b _ heq => ?_
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have hdrop_each : ∀ v ∈ dropSet, uf'.nodePot v + 15 ≤ uf.nodePot v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hB4_drop i hi
  have hsum_drop :
      ∑ v ∈ dropSet, uf'.nodePot v + 15 * dropSet.card ≤ ∑ v ∈ dropSet, uf.nodePot v := by
    calc ∑ v ∈ dropSet, uf'.nodePot v + 15 * dropSet.card
        = ∑ v ∈ dropSet, (uf'.nodePot v + 15) := by
          simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ ≤ ∑ v ∈ dropSet, uf.nodePot v := Finset.sum_le_sum hdrop_each
  have hsum_rest :
      ∑ v ∈ uf.elems \ dropSet, uf'.nodePot v ≤ ∑ v ∈ uf.elems \ dropSet, uf.nodePot v :=
    Finset.sum_le_sum fun v hv => hnode_le v (Finset.mem_sdiff.mp hv).1
  have hsplit (f : ℕ → ℕ) :
      ∑ v ∈ uf.elems, f v = ∑ v ∈ dropSet, f v + ∑ v ∈ uf.elems \ dropSet, f v :=
    (Finset.sum_sdiff hdrop_sub).symm.trans (Nat.add_comm _ _)
  unfold potential
  change 15 * (ps.length + 1) + ∑ v ∈ uf.elems, uf'.nodePot v ≤
    ∑ v ∈ uf.elems, uf.nodePot v + 30 * g + 30
  rw [hdrop_card] at hsum_drop
  rw [hsplit uf'.nodePot, hsplit uf.nodePot]
  omega

/-- Deterministic path-compression model update for `Find(x)`. -/
@[expose] noncomputable def findCompressed (uf : UFModel) {x : ℕ} (hx : x ∈ uf.elems) : UFModel :=
  uf.compress hx (Classical.choose (uf.exists_findPath hx))
    (Classical.choose_spec (uf.exists_findPath hx)).2.1

/-- `findCompressed` preserves `elems`. -/
theorem elems_findCompressed {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    (uf.findCompressed hx).elems = uf.elems := rfl

/-- `findCompressed` redirects every node on the find path to `uf.rootOf x`. -/
theorem par_findCompressed_of_mem {uf : UFModel} {x v : ℕ} (hx : x ∈ uf.elems)
    (hv : v ∈ Classical.choose (uf.exists_findPath hx)) :
    (uf.findCompressed hx).par v = uf.rootOf x := by
  simp [findCompressed, hv]

/-- `findCompressed` leaves parent pointers off the find path unchanged. -/
theorem par_findCompressed_of_notMem {uf : UFModel} {x v : ℕ} (hx : x ∈ uf.elems)
    (hv : v ∉ Classical.choose (uf.exists_findPath hx)) :
    (uf.findCompressed hx).par v = uf.par v := by
  simp [findCompressed, hv]

/-- `findCompressed` preserves all root representatives. -/
theorem rootOf_findCompressed {uf : UFModel} {x : ℕ} (hx : x ∈ uf.elems) :
    ∀ y ∈ uf.elems, (uf.findCompressed hx).rootOf y = uf.rootOf y :=
  uf.rootOf_compress hx (Classical.choose_spec (uf.exists_findPath hx)).2.1

/-- `findCompressed` preserves `SizeInv`. -/
theorem sizeInv_findCompressed {uf : UFModel} (hsz : uf.SizeInv) {x : ℕ} (hx : x ∈ uf.elems) :
    (uf.findCompressed hx).SizeInv :=
  uf.sizeInv_compress hsz hx (Classical.choose_spec (uf.exists_findPath hx)).2.1

end UFModel

end UFModelDefs

end Papers.arxiv_2604_24134
