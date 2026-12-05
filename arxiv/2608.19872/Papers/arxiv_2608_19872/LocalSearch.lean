module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2608_19872.CoveringBounds

import Mathlib.Data.Fintype.Prod
import TauCeti.InformationTheory.Hamming

/-!
# Local Search Move Accounting, Shared Evaluation Counts, and Structured Codes

Formalizes Section 4 (`\label{sec:ls}`) of Márk Marosi,
*New upper and lower bounds on covering codes $K_q(n,R)$ for alphabets of size $5 \le q \le 21$*
(`arXiv:2608.19872v3`): single-coordinate move accounting (`\label{lem:move}`), disagreement sets
and shared evaluation counts (`\label{lem:shared}`, `\label{sec:ls:eval}`), and structured
searches via linear-code coset unions and constant-shift quotients (`\label{sec:ls:structure}`).

## Main declarations
- `hammingDist_update`, `leavingWords`, `enteringWords`, `leavingWordsEquiv`,
  `enteringWordsEquiv`, `card_leavingWords`, `card_enteringWords`, `updatedWordsEquiv`:
  single-coordinate move distance identity and exact $2 \binom{n-1}{R} (q-1)^R$ update set.
- `disagreementSet`, `lossTotal`, `lossShared`, `lossShared_le_lossTotal`,
  `card_newly_uncovered_eq_sub`, `card_newly_covered_eq`, `uncoveredCount_update_eq_add_sub`:
  disagreement sets, shared loss counts $H_p$, and uncovered-word delta accounting.
- `cosetUnion`, `coveringRadius_cosetUnion_le_iff_cosetWeight`,
  `coveringRadius_cosetUnion_le_iff_syndrome`, `zeroHeadWords`, `zeroHeadQuotientEquiv`,
  `coveringRadius_zmod_le_iff_covers_zeroHeadWords`, `coveringRadius_zmod_union_le_iff`:
  structured searches via linear-code coset unions and $\mathbf{1}$-shift quotients.

## Source correspondence
- `main.tex` (`\label{sec:ls}`, `\label{sec:ls:search}`,
  `\label{lem:move}`, `\label{sec:ls:eval}`, `\label{lem:shared}`, `\label{sec:ls:structure}`).
-/

public section

namespace Papers.arxiv_2608_19872

open Finset Function Matrix Set TauCeti

/-! ### Single-coordinate move distance identity and word sets (`lem:move`) -/

section MoveDistance
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- Hamming distance identity for updating coordinate `p` of `c` to `v`. -/
theorem hammingDist_update (w c : ι → α) (p : ι) (v : α) :
    hammingDist w (Function.update c p v) + (if w p = v then 1 else 0) =
      hammingDist w c + (if w p = c p then 1 else 0) := by
  simp only [hammingDist, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ if w i ≠ c i then 1 else 0) (Finset.mem_univ p)]
  have hrest : ∑ i ∈ Finset.univ.erase p, (if w i ≠ Function.update c p v i then 1 else 0) =
      ∑ i ∈ Finset.univ.erase p, (if w i ≠ c i then 1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]; split_ifs <;> first | contradiction | omega

/-- Integer-cast Hamming distance identity for updating coordinate `p` of `c` to `v`. -/
theorem intCast_hammingDist_update (w c : ι → α) (p : ι) (v : α) :
    (hammingDist w (Function.update c p v) : ℤ) =
      (hammingDist w c : ℤ) + (if w p = c p then 1 else 0) - (if w p = v then 1 else 0) := by
  have h := congrArg (Nat.cast (R := ℤ)) (hammingDist_update w c p v)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h; omega

private lemma hammingDist_update_eq_new {w c : ι → α} {p : ι} {v : α}
    (hw : w p = v) (hv : v ≠ c p) :
    hammingDist w (Function.update c p v) + 1 = hammingDist w c := by
  have hd := hammingDist_update w c p v
  have hwc : w p ≠ c p := fun h ↦ hv (hw.symm.trans h)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hwc)] at hd; omega

private lemma hammingDist_subtype_ne {w c c' : ι → α} {p : ι}
    (hp : w p = c' p) (hrest : ∀ j : ι, j ≠ p → c' j = c j) :
    hammingDist (fun j : {j : ι // j ≠ p} ↦ w j.1) (fun j ↦ c j.1) = hammingDist w c' := by
  simp only [hammingDist]
  refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [hrest j.1 j.2]
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hip : i ≠ p := fun h ↦ hi (h ▸ hp)
    exact ⟨⟨i, hip⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hrest i hip]⟩, rfl⟩

private lemma hammingDist_extend_update (c : ι → α) (p : ι) (a : α) (u : {j : ι // j ≠ p} → α) :
    hammingDist (fun i ↦ if h : i = p then a else u ⟨i, h⟩) (Function.update c p a) =
      hammingDist u (fun j ↦ c j.1) := by
  let w : ι → α := fun i ↦ if h : i = p then a else u ⟨i, h⟩
  have hp : w p = Function.update c p a p :=
    (dite_eq_left rfl).trans (Function.update_self p a c).symm
  have hsub := hammingDist_subtype_ne hp (fun j hj ↦ Function.update_of_ne hj a c)
  have hrest : (fun j : {j : ι // j ≠ p} ↦ w j.1) = u := funext fun j ↦ dite_eq_right j.2
  rw [← hsub, hrest]

end MoveDistance

section MoveSets
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Words leaving the closed radius-`r` ball of `c` when coordinate `p` is updated to `v`. -/
def leavingWords (c : ι → α) (p : ι) (v : α) (r : ℕ) : Finset (ι → α) :=
  Finset.univ.filter fun w ↦ hammingDist w c ≤ r ∧ r < hammingDist w (Function.update c p v)

theorem leavingWords_def (c : ι → α) (p : ι) (v : α) (r : ℕ) :
    leavingWords c p v r = Finset.univ.filter fun w ↦
      hammingDist w c ≤ r ∧ r < hammingDist w (Function.update c p v) := by
  unfold leavingWords; rfl

@[simp, grind =] theorem mem_leavingWords {c : ι → α} {p : ι} {v : α} {r : ℕ} {w : ι → α} :
    w ∈ leavingWords c p v r ↔ hammingDist w c ≤ r ∧ r < hammingDist w (Function.update c p v) :=
  by rw [leavingWords_def]; simp

/-- Words entering the closed radius-`r` ball of `Function.update c p v`. -/
def enteringWords (c : ι → α) (p : ι) (v : α) (r : ℕ) : Finset (ι → α) :=
  Finset.univ.filter fun w ↦ r < hammingDist w c ∧ hammingDist w (Function.update c p v) ≤ r

theorem enteringWords_def (c : ι → α) (p : ι) (v : α) (r : ℕ) :
    enteringWords c p v r = Finset.univ.filter fun w ↦
      r < hammingDist w c ∧ hammingDist w (Function.update c p v) ≤ r := by
  unfold enteringWords; rfl

@[simp, grind =] theorem mem_enteringWords {c : ι → α} {p : ι} {v : α} {r : ℕ} {w : ι → α} :
    w ∈ enteringWords c p v r ↔ r < hammingDist w c ∧ hammingDist w (Function.update c p v) ≤ r :=
  by rw [enteringWords_def]; simp

/-- Characterization of leaving words for a nontrivial update `v ≠ c p`. -/
theorem mem_leavingWords_iff {c w : ι → α} {p : ι} {v : α} (hv : v ≠ c p) {r : ℕ} :
    w ∈ leavingWords c p v r ↔ hammingDist w c = r ∧ w p = c p := by
  rw [mem_leavingWords]; have hd := hammingDist_update w c p v
  split_ifs at hd
  · exact absurd (‹w p = v›.symm.trans ‹w p = c p›) hv
  · exact ⟨fun _ ↦ by omega, by simp_all⟩
  · exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, ‹w p = c p›⟩, by simp_all⟩
  · exact ⟨fun _ ↦ by omega, by simp_all⟩

/-- Characterization of entering words for a nontrivial update `v ≠ c p`. -/
theorem mem_enteringWords_iff {c w : ι → α} {p : ι} {v : α} (hv : v ≠ c p) {r : ℕ} :
    w ∈ enteringWords c p v r ↔ hammingDist w (Function.update c p v) = r ∧ w p = v := by
  rw [mem_enteringWords]; have hd := hammingDist_update w c p v
  split_ifs at hd
  · exact absurd (‹w p = v›.symm.trans ‹w p = c p›) hv
  · exact ⟨fun _ ↦ ⟨by omega, ‹w p = v›⟩, by simp_all; omega⟩
  · exact ⟨fun _ ↦ by omega, by simp_all⟩
  · exact ⟨fun _ ↦ by omega, by simp_all⟩

/-- Leaving and entering word sets are disjoint for any coordinate update. -/
theorem disjoint_leavingWords_enteringWords (c : ι → α) (p : ι) (v : α) (r : ℕ) :
    Disjoint (leavingWords c p v r) (enteringWords c p v r) := by
  rw [Finset.disjoint_left]; intro w hL hE
  rw [mem_leavingWords] at hL; rw [mem_enteringWords] at hE; omega

/-- `leavingWords c p v r` is the set difference of closed Hamming balls
`hammingBall c r \ hammingBall (Function.update c p v) r`. -/
theorem leavingWords_eq_sdiff_hammingBall (c : ι → α) (p : ι) (v : α) (r : ℕ) :
    leavingWords c p v r = hammingBall c r \ hammingBall (Function.update c p v) r := by
  ext w
  simp [mem_leavingWords, mem_hammingBall, hammingDist_comm]

/-- `enteringWords c p v r` is the set difference of closed Hamming balls
`hammingBall (Function.update c p v) r \ hammingBall c r`. -/
theorem enteringWords_eq_sdiff_hammingBall (c : ι → α) (p : ι) (v : α) (r : ℕ) :
    enteringWords c p v r = hammingBall (Function.update c p v) r \ hammingBall c r := by
  ext w
  simp [mem_enteringWords, mem_hammingBall, hammingDist_comm, and_comm]

private lemma card_subtype_ne (p : ι) : Fintype.card {j : ι // j ≠ p} = Fintype.card ι - 1 := by
  have h := Fintype.card_subtype (α := ι) (· ≠ p)
  rw [show (Finset.univ.filter fun j : ι ↦ j ≠ p) = Finset.univ.erase p by ext; simp [and_comm],
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at h; exact h

/-- Explicit bijection from words leaving the ball of `c` to words at distance `r` from `c` on
coordinates other than `p`. -/
def leavingWordsEquiv (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    {w // w ∈ leavingWords c p v r} ≃
      {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r} where
  toFun w := ⟨fun j ↦ w.1 j.1, by
    obtain ⟨hd, hp⟩ := (mem_leavingWords_iff hv).mp w.2
    exact (hammingDist_subtype_ne hp (fun _ _ ↦ rfl)).trans hd⟩
  invFun u := ⟨fun i ↦ if h : i = p then c p else u.1 ⟨i, h⟩,
    (mem_leavingWords_iff hv).mpr ⟨by
      have hd := hammingDist_extend_update c p (c p) u.1
      rw [Function.update_eq_self] at hd; exact hd.trans u.2, dite_eq_left rfl⟩⟩
  left_inv w := Subtype.ext (funext fun i ↦ by
    have hp := ((mem_leavingWords_iff hv).mp w.2).2
    dsimp only; split_ifs with h <;> [exact h ▸ hp.symm; rfl])
  right_inv u := Subtype.ext (funext fun j ↦ dite_eq_right j.2)

@[simp] theorem leavingWordsEquiv_coe_apply (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ)
    (w : {w // w ∈ leavingWords c p v r}) (j : {j : ι // j ≠ p}) :
    (leavingWordsEquiv c p hv r w).1 j = w.1 j.1 := by unfold leavingWordsEquiv; rfl

@[simp] theorem leavingWordsEquiv_symm_coe_apply (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p)
    (r : ℕ) (u : {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r}) (i : ι) :
    ((leavingWordsEquiv c p hv r).symm u).1 i = if h : i = p then c p else u.1 ⟨i, h⟩ := by
  unfold leavingWordsEquiv; rfl

/-- Explicit bijection from words entering the ball of `Function.update c p v` to words at
distance `r` from `c` on coordinates other than `p`. -/
def enteringWordsEquiv (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    {w // w ∈ enteringWords c p v r} ≃
      {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r} where
  toFun w := ⟨fun j ↦ w.1 j.1, by
    obtain ⟨hd, hp⟩ := (mem_enteringWords_iff hv).mp w.2
    exact (hammingDist_subtype_ne (hp.trans (Function.update_self p v c).symm)
      (fun j hj ↦ Function.update_of_ne hj v c)).trans hd⟩
  invFun u := ⟨fun i ↦ if h : i = p then v else u.1 ⟨i, h⟩,
    (mem_enteringWords_iff hv).mpr
      ⟨(hammingDist_extend_update c p v u.1).trans u.2, dite_eq_left rfl⟩⟩
  left_inv w := Subtype.ext (funext fun i ↦ by
    have hp := ((mem_enteringWords_iff hv).mp w.2).2
    dsimp only; split_ifs with h <;> [exact h ▸ hp.symm; rfl])
  right_inv u := Subtype.ext (funext fun j ↦ dite_eq_right j.2)

@[simp] theorem enteringWordsEquiv_coe_apply (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ)
    (w : {w // w ∈ enteringWords c p v r}) (j : {j : ι // j ≠ p}) :
    (enteringWordsEquiv c p hv r w).1 j = w.1 j.1 := by unfold enteringWordsEquiv; rfl

@[simp] theorem enteringWordsEquiv_symm_coe_apply (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p)
    (r : ℕ) (u : {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r}) (i : ι) :
    ((enteringWordsEquiv c p hv r).symm u).1 i = if h : i = p then v else u.1 ⟨i, h⟩ := by
  unfold enteringWordsEquiv; rfl

private lemma card_other_sphere (c : ι → α) (p : ι) (r : ℕ) :
    Fintype.card {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r} =
      hammingSphereVolume (Fintype.card α) (Fintype.card ι - 1) r := by
  let e : {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r} ≃
      {u // u ∈ hammingSphere (fun j : {j : ι // j ≠ p} ↦ c j.1) r} :=
    { toFun := fun u ↦ ⟨u.1, mem_hammingSphere.mpr (by rw [hammingDist_comm]; exact u.2)⟩
      invFun := fun u ↦ ⟨u.1, by rw [hammingDist_comm]; exact mem_hammingSphere.mp u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_hammingSphere, card_subtype_ne]

/-- Exact count of words leaving the ball of `c` under a nontrivial move. -/
theorem card_leavingWords (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    (leavingWords c p v r).card =
      hammingSphereVolume (Fintype.card α) (Fintype.card ι - 1) r := by
  rw [← Fintype.card_coe (leavingWords c p v r), Fintype.card_congr (leavingWordsEquiv c p hv r),
    card_other_sphere]

/-- Exact count of words entering the ball of `Function.update c p v`. -/
theorem card_enteringWords (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    (enteringWords c p v r).card =
      hammingSphereVolume (Fintype.card α) (Fintype.card ι - 1) r := by
  rw [← Fintype.card_coe (enteringWords c p v r),
    Fintype.card_congr (enteringWordsEquiv c p hv r), card_other_sphere]

/-- A nontrivial move updates `2 * S` counters, where `S = C(n - 1, r) * (q - 1)^r`. -/
theorem card_leavingWords_union_enteringWords (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    (leavingWords c p v r ∪ enteringWords c p v r).card =
      2 * hammingSphereVolume (Fintype.card α) (Fintype.card ι - 1) r := by
  rw [Finset.card_union_of_disjoint (disjoint_leavingWords_enteringWords c p v r),
    card_leavingWords c p hv r, card_enteringWords c p hv r, two_mul]

/-- Joint bijection identifying `leavingWords ∪ enteringWords` with
`Bool × {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r}`. -/
def updatedWordsEquiv (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    {w // w ∈ leavingWords c p v r ∪ enteringWords c p v r} ≃
      Bool × {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r} where
  toFun w :=
    if hw : w.1 ∈ leavingWords c p v r then (false, leavingWordsEquiv c p hv r ⟨w.1, hw⟩)
    else (true, enteringWordsEquiv c p hv r ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)
  invFun
    | (false, u) => ⟨((leavingWordsEquiv c p hv r).symm u).1,
        Finset.mem_union_left _ ((leavingWordsEquiv c p hv r).symm u).2⟩
    | (true, u) => ⟨((enteringWordsEquiv c p hv r).symm u).1,
        Finset.mem_union_right _ ((enteringWordsEquiv c p hv r).symm u).2⟩
  left_inv w := by
    by_cases hw : w.1 ∈ leavingWords c p v r <;>
      simp only [hw, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv
    | (false, u) => by
      have hw := ((leavingWordsEquiv c p hv r).symm u).2
      simp only [hw, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    | (true, u) => by
      have hwL := Finset.disjoint_right.mp (disjoint_leavingWords_enteringWords c p v r)
        ((enteringWordsEquiv c p hv r).symm u).2
      simp only [hwL, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

@[simp] theorem updatedWordsEquiv_symm_false_coe (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p)
    (r : ℕ) (u : {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r}) :
    ((updatedWordsEquiv c p hv r).symm (false, u)).1 =
      ((leavingWordsEquiv c p hv r).symm u).1 := by unfold updatedWordsEquiv; rfl

@[simp] theorem updatedWordsEquiv_symm_true_coe (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p)
    (r : ℕ) (u : {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r}) :
    ((updatedWordsEquiv c p hv r).symm (true, u)).1 =
      ((enteringWordsEquiv c p hv r).symm u).1 := by unfold updatedWordsEquiv; rfl

/-- Distinct update pairs `(b, u)` address distinct words in `ι → α`. -/
theorem updatedWordsEquiv_symm_val_injective (c : ι → α) (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    Function.Injective fun x :
        Bool × {u : {j : ι // j ≠ p} → α // hammingDist u (fun j ↦ c j.1) = r} ↦
      ((updatedWordsEquiv c p hv r).symm x).1 :=
  Subtype.val_injective.comp (updatedWordsEquiv c p hv r).symm.injective

end MoveSets

/-! ### Disagreement sets and evaluation counts (`lem:shared`, `sec:ls:eval`) -/

section SharedEvaluation
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Disagreement coordinate set $D(w) = \{j : w_j \ne c_j\}$ relative to codeword `c`. -/
def disagreementSet (c w : ι → α) : Finset ι := Finset.univ.filter fun j ↦ w j ≠ c j
theorem disagreementSet_def (c w : ι → α) :
    disagreementSet c w = Finset.univ.filter fun j ↦ w j ≠ c j := by unfold disagreementSet; rfl
@[simp, grind =] theorem mem_disagreementSet {c w : ι → α} {j : ι} :
    j ∈ disagreementSet c w ↔ w j ≠ c j := by rw [disagreementSet_def]; simp

/-- Cardinality of the disagreement set equals the Hamming distance `hammingDist w c`. -/
theorem card_disagreementSet (c w : ι → α) : (disagreementSet c w).card = hammingDist w c := by
  rw [disagreementSet_def]; rfl

private lemma coverageCount_erase_add_eq {C : Multiset (ι → α)} {c : ι → α} (hc : c ∈ C)
    (r : ℕ) (w : ι → α) :
    coverageCount C r w =
      coverageCount (C.erase c) r w + (if hammingDist w c ≤ r then 1 else 0) := by
  conv_lhs => rw [← Multiset.cons_erase hc]; exact coverageCount_cons c (C.erase c) r w

/-- Two-bit truncated counter `min (coverageCount C r w) 2` detects `cnt(w) = 0` and `cnt(w) = 1`
without loss of information. -/
theorem min_coverageCount_two_iff (C : Multiset (ι → α)) (r : ℕ) (w : ι → α) :
    (min (coverageCount C r w) 2 = 0 ↔ coverageCount C r w = 0) ∧
      (min (coverageCount C r w) 2 = 1 ↔ coverageCount C r w = 1) := by
  omega

variable [DecidableEq ι] [Fintype α]

/-- Disagreement-set characterization of leaving words. -/
theorem mem_leavingWords_iff_disagreement {c w : ι → α} {p : ι} {v : α} (hv : v ≠ c p) {r : ℕ} :
    w ∈ leavingWords c p v r ↔ (disagreementSet c w).card = r ∧ p ∉ disagreementSet c w := by
  rw [mem_leavingWords_iff hv, card_disagreementSet, mem_disagreementSet, not_not]

/-- Disagreement-set characterization of entering words. -/
theorem mem_enteringWords_iff_disagreement {c w : ι → α} {p : ι} {v : α} (hv : v ≠ c p) {r : ℕ} :
    w ∈ enteringWords c p v r ↔
      (disagreementSet c w).card = r + 1 ∧ p ∈ disagreementSet c w ∧ w p = v := by
  rw [mem_enteringWords_iff hv, card_disagreementSet, mem_disagreementSet]
  exact ⟨fun ⟨_, hwv⟩ ↦ have := hammingDist_update_eq_new hwv hv
      ⟨by omega, fun h ↦ hv (hwv.symm.trans h), hwv⟩,
    fun ⟨_, _, hwv⟩ ↦ have := hammingDist_update_eq_new hwv hv; ⟨by omega, hwv⟩⟩

/-- Number `T` of words at distance `r` from `c` covered solely by `c` (`cnt(w) = 1`). -/
def lossTotal (C : Multiset (ι → α)) (c : ι → α) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun w ↦ (disagreementSet c w).card = r ∧ coverageCount C r w = 1).card

theorem lossTotal_def (C : Multiset (ι → α)) (c : ι → α) (r : ℕ) :
    lossTotal C c r = (Finset.univ.filter fun w ↦
      (disagreementSet c w).card = r ∧ coverageCount C r w = 1).card := by unfold lossTotal; rfl

/-- Number `H_j` of words at distance `r` from `c` with `cnt(w) = 1` and `j ∈ D(w)`. -/
def lossShared (C : Multiset (ι → α)) (c : ι → α) (r : ℕ) (j : ι) : ℕ :=
  (Finset.univ.filter fun w ↦
    (disagreementSet c w).card = r ∧ coverageCount C r w = 1 ∧ j ∈ disagreementSet c w).card

theorem lossShared_def (C : Multiset (ι → α)) (c : ι → α) (r : ℕ) (j : ι) :
    lossShared C c r j = (Finset.univ.filter fun w ↦ (disagreementSet c w).card = r ∧
      coverageCount C r w = 1 ∧ j ∈ disagreementSet c w).card := by unfold lossShared; rfl

/-- `lossShared C c r j` never exceeds `lossTotal C c r`. -/
theorem lossShared_le_lossTotal (C : Multiset (ι → α)) (c : ι → α) (r : ℕ) (j : ι) :
    lossShared C c r j ≤ lossTotal C c r := by
  rw [lossShared_def, lossTotal_def]
  exact Finset.card_le_card fun w hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact ⟨hw.1, hw.2.1⟩

/-- The set of words whose coverage counter `coverageCount` changes when `c ∈ C` is moved at
coordinate `p` to `v` equals `leavingWords c p v r ∪ enteringWords c p v r`. -/
theorem filter_coverageCount_ne_eq_union {C : Multiset (ι → α)} {c : ι → α} (hc : c ∈ C)
    (p : ι) (v : α) (r : ℕ) :
    (Finset.univ.filter fun w ↦
      coverageCount (Function.update c p v ::ₘ C.erase c) r w ≠ coverageCount C r w) =
      leavingWords c p v r ∪ enteringWords c p v r := by
  ext w
  have hC := coverageCount_erase_add_eq hc r w
  have hC' := coverageCount_cons (Function.update c p v) (C.erase c) r w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    mem_leavingWords, mem_enteringWords]
  by_cases h1 : hammingDist w c ≤ r <;> by_cases h2 : hammingDist w (Function.update c p v) ≤ r <;>
    simp only [h1, h2, ↓reduceIte] at hC hC' <;> omega

/-- Replacing `c ∈ C` by `Function.update c p v` (`v ≠ c p`) changes `coverageCount` at
`2 * S` words, where `S = hammingSphereVolume (Fintype.card α) (Fintype.card ι - 1) r`. -/
theorem card_updated_counters_eq {C : Multiset (ι → α)} {c : ι → α} (hc : c ∈ C)
    (p : ι) {v : α} (hv : v ≠ c p) (r : ℕ) :
    (Finset.univ.filter fun w ↦
      coverageCount (Function.update c p v ::ₘ C.erase c) r w ≠ coverageCount C r w).card =
      2 * hammingSphereVolume (Fintype.card α) (Fintype.card ι - 1) r := by
  rw [filter_coverageCount_ne_eq_union hc p v r, card_leavingWords_union_enteringWords c p hv r]

/-- Simultaneous uncovered-loss formula: moving `c ∈ C` at coordinate `p` to `v ≠ c p` uncovers
`lossTotal C c r - lossShared C c r p` previously covered words. -/
theorem card_newly_uncovered_eq_sub {C : Multiset (ι → α)} {c : ι → α} (hc : c ∈ C)
    {p : ι} {v : α} (hv : v ≠ c p) (r : ℕ) :
    (Finset.univ.filter fun w ↦ 0 < coverageCount C r w ∧
        coverageCount (Function.update c p v ::ₘ C.erase c) r w = 0).card =
      lossTotal C c r - lossShared C c r p := by
  set c' := Function.update c p v
  have hfilt : (Finset.univ.filter fun w ↦
        0 < coverageCount C r w ∧ coverageCount (c' ::ₘ C.erase c) r w = 0) =
      (Finset.univ.filter fun w ↦
        ((disagreementSet c w).card = r ∧ coverageCount C r w = 1) ∧
          p ∉ disagreementSet c w) := by
    refine Finset.filter_congr fun w _ ↦ ?_
    have hC := coverageCount_erase_add_eq hc r w
    have hC' := coverageCount_cons c' (C.erase c) r w
    have hL : (hammingDist w c ≤ r ∧ r < hammingDist w c') ↔
        (disagreementSet c w).card = r ∧ p ∉ disagreementSet c w :=
      mem_leavingWords.symm.trans (mem_leavingWords_iff_disagreement hv)
    by_cases h1 : hammingDist w c ≤ r <;> by_cases h2 : hammingDist w c' ≤ r <;>
      simp only [h1, h2, ↓reduceIte] at hC hC'
    · exact ⟨fun _ ↦ by omega, fun ⟨_, hp⟩ ↦ absurd (hL.mpr ⟨by omega, hp⟩).2 (by omega)⟩
    · exact ⟨fun ⟨_, _⟩ ↦ by
          obtain ⟨hc', hp⟩ := hL.mp ⟨h1, by omega⟩; exact ⟨⟨hc', by omega⟩, hp⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ ⟨by omega, by omega⟩⟩
    all_goals exact ⟨fun _ ↦ by omega, fun ⟨⟨hc', _⟩, hp⟩ ↦ absurd (hL.mpr ⟨hc', hp⟩).1 h1⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun w ↦ (disagreementSet c w).card = r ∧ coverageCount C r w = 1)
    (fun w ↦ p ∈ disagreementSet c w)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hshared : (Finset.univ.filter fun w ↦ ((disagreementSet c w).card = r ∧
      coverageCount C r w = 1) ∧ p ∈ disagreementSet c w).card = lossShared C c r p := by
    rw [lossShared_def]; congr 1; exact Finset.filter_congr fun _ _ ↦ and_assoc
  rw [hfilt, lossTotal_def, ← hsplit, hshared, Nat.add_sub_cancel_left]

/-- Newly-covered gain formula: moving `c ∈ C` at coordinate `p` to `v ≠ c p` covers those
uncovered words `w` with `|D(w)| = r + 1`, `p ∈ D(w)`, and `w p = v`. -/
theorem card_newly_covered_eq {C : Multiset (ι → α)} {c : ι → α} (hc : c ∈ C)
    {p : ι} {v : α} (hv : v ≠ c p) (r : ℕ) :
    (Finset.univ.filter fun w ↦ coverageCount C r w = 0 ∧
        0 < coverageCount (Function.update c p v ::ₘ C.erase c) r w).card =
      (Finset.univ.filter fun w ↦ coverageCount C r w = 0 ∧
        (disagreementSet c w).card = r + 1 ∧ p ∈ disagreementSet c w ∧ w p = v).card := by
  set c' := Function.update c p v; congr 1; refine Finset.filter_congr fun w _ ↦ ?_
  have hC := coverageCount_erase_add_eq hc r w; have hC' := coverageCount_cons c' (C.erase c) r w
  have hE : (r < hammingDist w c ∧ hammingDist w c' ≤ r) ↔
      (disagreementSet c w).card = r + 1 ∧ p ∈ disagreementSet c w ∧ w p = v :=
    mem_enteringWords.symm.trans (mem_enteringWords_iff_disagreement hv)
  rw [← hE]
  by_cases h1 : hammingDist w c ≤ r <;> by_cases h2 : hammingDist w c' ≤ r <;>
    simp only [h1, h2, ↓reduceIte] at hC hC' <;>
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩

/-- Number of uncovered words `|U|` under a multiset code `C` at covering radius `r`. -/
def uncoveredCount (C : Multiset (ι → α)) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun w ↦ coverageCount C r w = 0).card
theorem uncoveredCount_def (C : Multiset (ι → α)) (r : ℕ) :
    uncoveredCount C r = (Finset.univ.filter fun w ↦ coverageCount C r w = 0).card := by
  unfold uncoveredCount; rfl

/-- Exact uncovered-word objective difference for a single-coordinate move. -/
theorem uncoveredCount_update_eq_add_sub {C : Multiset (ι → α)} {c : ι → α} (hc : c ∈ C)
    {p : ι} {v : α} (hv : v ≠ c p) (r : ℕ) :
    (uncoveredCount (Function.update c p v ::ₘ C.erase c) r : ℤ) =
      (uncoveredCount C r : ℤ) + ((lossTotal C c r - lossShared C c r p : ℕ) : ℤ) -
        ((Finset.univ.filter fun w ↦ coverageCount C r w = 0 ∧
          (disagreementSet c w).card = r + 1 ∧ p ∈ disagreementSet c w ∧ w p = v).card : ℤ) := by
  set c' := Function.update c p v
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun w ↦ coverageCount (c' ::ₘ C.erase c) r w = 0)
    (fun w ↦ coverageCount C r w = 0)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun w ↦ coverageCount C r w = 0)
    (fun w ↦ coverageCount (c' ::ₘ C.erase c) r w = 0)
  simp only [Finset.filter_filter, ← Nat.pos_iff_ne_zero] at h1 h2
  have hcomm : (Finset.univ.filter fun w ↦
      coverageCount (c' ::ₘ C.erase c) r w = 0 ∧ coverageCount C r w = 0) =
      (Finset.univ.filter fun w ↦
        coverageCount C r w = 0 ∧ coverageCount (c' ::ₘ C.erase c) r w = 0) :=
    Finset.filter_congr fun _ _ ↦ and_comm
  have hloss : (Finset.univ.filter fun w ↦
      coverageCount (c' ::ₘ C.erase c) r w = 0 ∧ 0 < coverageCount C r w).card =
      lossTotal C c r - lossShared C c r p := by
    rw [← card_newly_uncovered_eq_sub hc hv r]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ and_comm)
  have hgain : (Finset.univ.filter fun w ↦ coverageCount C r w = 0 ∧
      0 < coverageCount (c' ::ₘ C.erase c) r w).card = _ := card_newly_covered_eq hc hv r
  rw [hcomm] at h1; rw [uncoveredCount_def, uncoveredCount_def]; omega

end SharedEvaluation

/-! ### Structured restricted searches (`sec:ls:structure`) -/

section CosetUnions

/-- Union of cosets `⋃ x ∈ X, (x + L)` of a linear code `L`. -/
def cosetUnion {F ι : Type*} [Ring F] (X : Set (ι → F)) (L : LinearCode F ι) : Set (ι → F) :=
  {y | ∃ x ∈ X, y - x ∈ L}
theorem cosetUnion_def {F ι : Type*} [Ring F] (X : Set (ι → F)) (L : LinearCode F ι) :
    cosetUnion X L = {y | ∃ x ∈ X, y - x ∈ L} := by unfold cosetUnion; rfl
@[simp, grind =] theorem mem_cosetUnion {F ι : Type*} [Ring F] {X : Set (ι → F)}
    {L : LinearCode F ι} {y : ι → F} : y ∈ cosetUnion X L ↔ ∃ x ∈ X, y - x ∈ L := by
  rw [cosetUnion_def]; rfl
/-- A union of cosets of `L` over a nonempty set of representatives `X` is nonempty. -/
theorem nonempty_cosetUnion {F ι : Type*} [Ring F] {X : Set (ι → F)} (hX : X.Nonempty)
    (L : LinearCode F ι) : (cosetUnion X L).Nonempty := by
  obtain ⟨x, hx⟩ := hX; exact ⟨x, mem_cosetUnion.mpr ⟨x, hx, by simp [L.zero_mem]⟩⟩

variable {F ι ρ : Type*} [Field F] [Fintype F]

/-- Size of `X + L` when `X` has distinct cosets (`M = c * q^k`). -/
theorem natCard_cosetUnion [Finite ι] (X : Finset (ι → F)) (L : LinearCode F ι)
    (hX : Set.InjOn (Submodule.Quotient.mk : (ι → F) → (ι → F) ⧸ L) (X : Set (ι → F))) :
    Nat.card (cosetUnion (X : Set (ι → F)) L) =
      X.card * Fintype.card F ^ Module.finrank F L := by
  classical
  let _ := Fintype.ofFinite ι
  let e : (↥(X : Set (ι → F)) × ↥L) ≃ cosetUnion (X : Set (ι → F)) L :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, mem_cosetUnion.mpr ⟨p.1.1, p.1.2, by simp⟩⟩
      invFun := fun y ↦ let hx := (mem_cosetUnion.mp y.2).choose_spec
        (⟨_, hx.1⟩, ⟨y.1 - (mem_cosetUnion.mp y.2).choose, hx.2⟩)
      left_inv := fun ⟨⟨x, hx⟩, ⟨l, hl⟩⟩ ↦ by
        have hy : x + l ∈ cosetUnion (X : Set (ι → F)) L :=
          mem_cosetUnion.mpr ⟨x, hx, by simpa using hl⟩
        set x' := (mem_cosetUnion.mp hy).choose; have hspec := (mem_cosetUnion.mp hy).choose_spec
        have hdiff : x' - x ∈ L :=
          (show x' - x = l - ((x + l) - x') by abel) ▸ L.sub_mem hl hspec.2
        have heq : x' = x := hX hspec.1 hx ((Submodule.Quotient.eq L).mpr hdiff)
        exact Prod.ext (Subtype.ext heq) (Subtype.ext (by simp [x', heq]))
      right_inv := fun y ↦ Subtype.ext (by simp) }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := L)]

variable [Fintype ι]

/-- Covering-radius characterization for `cosetUnion X L` via coset weights. -/
theorem coveringRadius_cosetUnion_le_iff_cosetWeight [DecidableEq F] {X : Set (ι → F)}
    (hX : X.Nonempty) (L : LinearCode F ι) (r : ℕ) :
    coveringRadius (cosetUnion X L) ≤ r ↔
      ∀ u : (ι → F) ⧸ L, ∃ x ∈ X, L.cosetWeight (u - Submodule.Quotient.mk x) ≤ r := by
  rw [coveringRadius_le_iff (nonempty_cosetUnion hX L)]; constructor
  · intro h u; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L u
    obtain ⟨c, hc, hball⟩ := h y; obtain ⟨x, hx, hcx⟩ := mem_cosetUnion.mp hc; refine ⟨x, hx, ?_⟩
    rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf]
    refine (hammingDistInf_le hcx).trans ?_
    rw [hammingDist_eq_hammingNorm_sub, sub_sub_sub_cancel_right, ← hammingNorm_neg, neg_sub]
    simpa [hammingDist_eq_hammingNorm_sub] using mem_hammingBall.mp hball
  · intro h y; obtain ⟨x, hx, hwt⟩ := h (Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_sub, LinearCode.cosetWeight_mk_eq_hammingDistInf,
      hammingDistInf_le_iff ⟨0, L.zero_mem⟩] at hwt
    obtain ⟨l, hl, hdist⟩ := hwt
    refine ⟨x + l, mem_cosetUnion.mpr ⟨x, hx, by simpa using hl⟩, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_eq_hammingNorm_sub'] at hdist ⊢
    rwa [show y - (x + l) = -(l - (y - x)) by abel, hammingNorm_neg]

/-- Syndrome-space characterization for `cosetUnion X L` checked by parity-check matrix `H`. -/
theorem coveringRadius_cosetUnion_le_iff_syndrome [DecidableEq F] {X : Set (ι → F)}
    (hX : X.Nonempty) {L : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : L.IsParityCheckMatrix H) (r : ℕ) :
    coveringRadius (cosetUnion X L) ≤ r ↔ ∀ s : LinearMap.range H.mulVecLin,
      ∃ x ∈ X, L.cosetWeight (hH.syndromeQuotientEquiv.symm s - Submodule.Quotient.mk x) ≤ r := by
  rw [coveringRadius_cosetUnion_le_iff_cosetWeight hX L r]
  exact hH.syndromeQuotientEquiv.toEquiv.forall_congr_left.trans (forall_congr' fun _ ↦ by simp)

/-- Explicit syndrome-difference characterization for `cosetUnion X L` checked by `H`. -/
theorem coveringRadius_cosetUnion_le_iff_syndrome_exists [DecidableEq F] {X : Set (ι → F)}
    (hX : X.Nonempty) {L : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : L.IsParityCheckMatrix H) (r : ℕ) :
    coveringRadius (cosetUnion X L) ≤ r ↔ ∀ s : LinearMap.range H.mulVecLin,
      ∃ x ∈ X, ∃ e : ι → F, H *ᵥ e = s.1 - H *ᵥ x ∧ hammingNorm e ≤ r := by
  rw [coveringRadius_cosetUnion_le_iff_syndrome hX hH r]
  refine forall_congr' fun s ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hle; obtain ⟨e, heq, hlead⟩ := LinearCode.exists_isCosetLeader_mk_eq L
      (hH.syndromeQuotientEquiv.symm s - Submodule.Quotient.mk x)
    refine ⟨e, ?_, by rw [LinearCode.isCosetLeader_iff_cosetWeight.mp hlead, heq]; exact hle⟩
    have hmap := congrArg hH.syndromeQuotientEquiv heq
    rw [map_sub, LinearEquiv.apply_symm_apply] at hmap
    simpa [LinearCode.IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk] using
      congrArg Subtype.val hmap
  · rintro ⟨e, hmul, hnorm⟩
    have hmk : (Submodule.Quotient.mk e : (ι → F) ⧸ L) =
        hH.syndromeQuotientEquiv.symm s - Submodule.Quotient.mk x := by
      apply hH.syndromeQuotientEquiv.injective; apply Subtype.ext
      simp [LinearCode.IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk, hmul]
    rw [← hmk]; exact (LinearCode.cosetWeight_mk_le L e).trans hnorm

/-- Size of the syndrome space `LinearMap.range H.mulVecLin` is `q^{n - k}`. -/
theorem natCard_syndromeSpace {L : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : L.IsParityCheckMatrix H) :
    Nat.card (LinearMap.range H.mulVecLin) =
      Fintype.card F ^ (Fintype.card ι - Module.finrank F L) := by
  classical
  have hfin : Module.finrank F ((ι → F) ⧸ L) = Fintype.card ι - Module.finrank F L := by
    have h := Submodule.finrank_quotient_add_finrank L
    rw [Module.finrank_fintype_fun_eq_card] at h; omega
  rw [← Nat.card_congr hH.syndromeQuotientEquiv.toEquiv, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := (ι → F) ⧸ L), hfin]

end CosetUnions

/-! ### Codes invariant under translation by `1` (`sec:ls:structure`) -/

section TranslationInvariant

private theorem hammingDist_add_right {ι A : Type*} [Fintype ι] [AddCommGroup A]
    [DecidableEq A] (x y v : ι → A) : hammingDist (x + v) (y + v) = hammingDist x y := by
  simp only [hammingDist, Pi.add_apply, ne_eq, add_left_inj]

private theorem hammingDist_sub_right {ι A : Type*} [Fintype ι] [AddCommGroup A]
    [DecidableEq A] (x y v : ι → A) : hammingDist (x - v) (y - v) = hammingDist x y := by
  simp only [hammingDist, Pi.sub_apply, ne_eq, sub_left_inj]

private theorem mem_hammingBall_add_right {ι A : Type*} [Fintype ι] [Fintype A] [AddCommGroup A]
    [DecidableEq A] (x y v : ι → A) (r : ℕ) :
    y + v ∈ hammingBall (x + v) r ↔ y ∈ hammingBall x r := by
  simp only [mem_hammingBall, hammingDist_add_right]

/-- Words of length `n + 1` with `0`-th coordinate equal to `0`. -/
def zeroHeadWords (n : ℕ) (A : Type*) [Zero A] : Set (Fin (n + 1) → A) := {w | w 0 = 0}
theorem zeroHeadWords_def (n : ℕ) (A : Type*) [Zero A] :
    zeroHeadWords n A = {w | w 0 = 0} := by unfold zeroHeadWords; rfl
@[simp, grind =] theorem mem_zeroHeadWords {n : ℕ} {A : Type*} [Zero A] {w : Fin (n + 1) → A} :
    w ∈ zeroHeadWords n A ↔ w 0 = 0 := by rw [zeroHeadWords_def]; rfl

/-- Subtracting the constant word `w 0` from `w` yields an element of `zeroHeadWords n A`. -/
theorem sub_const_zero_mem_zeroHeadWords {n : ℕ} {A : Type*} [AddGroup A]
    (w : Fin (n + 1) → A) : w - Function.const (Fin (n + 1)) (w 0) ∈ zeroHeadWords n A := by
  simp [mem_zeroHeadWords]

/-- Equivalence between `zeroHeadWords n A` and `Fin n → A`. -/
def zeroHeadEquiv (n : ℕ) (A : Type*) [Zero A] : zeroHeadWords n A ≃ (Fin n → A) where
  toFun w := Fin.tail w.1
  invFun u := ⟨Fin.cons 0 u, by simp [mem_zeroHeadWords]⟩
  left_inv w := Subtype.ext (by simpa [mem_zeroHeadWords.mp w.2] using Fin.cons_self_tail w.1)
  right_inv u := funext fun i ↦ by simp [Fin.tail]
@[simp] theorem zeroHeadEquiv_apply (n : ℕ) (A : Type*) [Zero A] (w : zeroHeadWords n A) :
    zeroHeadEquiv n A w = Fin.tail w.1 := by unfold zeroHeadEquiv; rfl
@[simp] theorem zeroHeadEquiv_symm_coe (n : ℕ) (A : Type*) [Zero A] (u : Fin n → A) :
    ((zeroHeadEquiv n A).symm u).1 = Fin.cons 0 u := by unfold zeroHeadEquiv; rfl

/-- The zero-head representative space has cardinality `|A|^n` (`q^{len - 1}`). -/
theorem natCard_zeroHeadWords (n : ℕ) (A : Type*) [Zero A] [Fintype A] :
    Nat.card (zeroHeadWords n A) = Fintype.card A ^ n := by
  rw [Nat.card_congr (zeroHeadEquiv n A), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-- Subgroup of constant words in `Fin (n + 1) → A`. -/
def constAddSubgroup (n : ℕ) (A : Type*) [AddCommGroup A] :
    AddSubgroup (Fin (n + 1) → A) where
  carrier := Set.range (Function.const (Fin (n + 1)))
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩
@[simp, grind =] theorem mem_constAddSubgroup {n : ℕ} {A : Type*} [AddCommGroup A]
    {x : Fin (n + 1) → A} :
    x ∈ constAddSubgroup n A ↔ ∃ a : A, Function.const (Fin (n + 1)) a = x := by
  unfold constAddSubgroup; rfl

/-- Bijection identifying `zeroHeadWords n A` with `(Fin (n + 1) → A) ⧸ constAddSubgroup n A`. -/
def zeroHeadQuotientEquiv (n : ℕ) (A : Type*) [AddCommGroup A] :
    zeroHeadWords n A ≃ (Fin (n + 1) → A) ⧸ constAddSubgroup n A where
  toFun w := QuotientAddGroup.mk w.1
  invFun q :=
    ⟨Quotient.liftOn q (fun x ↦ x - Function.const (Fin (n + 1)) (x 0)) fun x y h ↦ by
      obtain ⟨a, ha⟩ := (QuotientAddGroup.leftRel_apply).mp h
      ext i; have h0 := congrFun ha.symm 0; have hi := congrFun ha.symm i
      simp only [Pi.add_apply, Pi.neg_apply, Function.const_apply] at h0 hi
      have hyx : -x i + y i = -x 0 + y 0 := hi.trans h0.symm
      calc x i - x 0 = x i - x 0 + ((-x i + y i) - (-x 0 + y 0)) := by
            rw [hyx, sub_self, add_zero]
        _ = y i - y 0 := by abel,
    Quotient.inductionOn q fun x ↦ sub_const_zero_mem_zeroHeadWords x⟩
  left_inv w := Subtype.ext (by simp [mem_zeroHeadWords.mp w.2])
  right_inv q := Quotient.inductionOn q fun x ↦ by
    change QuotientAddGroup.mk (x - Function.const (Fin (n + 1)) (x 0)) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]; refine mem_constAddSubgroup.mpr ⟨x 0, funext fun i ↦ ?_⟩
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Function.const_apply]; abel

/-- The quotient `(Fin (n + 1) → A) ⧸ constAddSubgroup n A` has cardinality `|A|^n`. -/
theorem natCard_quotient_constAddSubgroup (n : ℕ) (A : Type*) [AddCommGroup A] [Fintype A] :
    Nat.card ((Fin (n + 1) → A) ⧸ constAddSubgroup n A) = Fintype.card A ^ n := by
  rw [← Nat.card_congr (zeroHeadQuotientEquiv n A), natCard_zeroHeadWords]

/-- A code `C₀` invariant under all constant shifts has covering radius at most `r` iff it
covers `zeroHeadWords n A`. -/
theorem coveringRadius_le_iff_covers_zeroHeadWords {n : ℕ} {A : Type*} [AddCommGroup A]
    [Fintype A] [DecidableEq A] {C₀ : Set (Fin (n + 1) → A)} (hC₀ : C₀.Nonempty)
    (hinv : ∀ x ∈ C₀, ∀ a : A, x + Function.const (Fin (n + 1)) a ∈ C₀) (r : ℕ) :
    coveringRadius C₀ ≤ r ↔ ∀ w ∈ zeroHeadWords n A, ∃ c ∈ C₀, w ∈ hammingBall c r := by
  rw [coveringRadius_le_iff hC₀]; refine ⟨fun h w _ ↦ h w, fun h w ↦ ?_⟩
  obtain ⟨c, hc, hball⟩ :=
    h (w - Function.const (Fin (n + 1)) (w 0)) (sub_const_zero_mem_zeroHeadWords w)
  refine ⟨c + Function.const (Fin (n + 1)) (w 0), hinv c hc (w 0), ?_⟩
  simpa [sub_add_cancel] using
    (mem_hammingBall_add_right c _ (Function.const _ (w 0)) r).mpr hball

/-- Covering-radius reduction for `C = C₀ ∪ C₁` with `C₀` constant-shift invariant. -/
theorem coveringRadius_union_le_iff_of_constInvariant {n : ℕ} {A : Type*} [AddCommGroup A]
    [Fintype A] [DecidableEq A] {C₀ C₁ : Set (Fin (n + 1) → A)} (hC : (C₀ ∪ C₁).Nonempty)
    (hinv : ∀ x ∈ C₀, ∀ a : A, x + Function.const (Fin (n + 1)) a ∈ C₀) (r : ℕ) :
    coveringRadius (C₀ ∪ C₁) ≤ r ↔ ∀ w : Fin (n + 1) → A,
      (∃ c ∈ C₀, w - Function.const (Fin (n + 1)) (w 0) ∈ hammingBall c r) ∨
        (∃ c ∈ C₁, w ∈ hammingBall c r) := by
  rw [coveringRadius_le_iff hC]; refine forall_congr' fun w ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc | hc, hball⟩
    · refine Or.inl ⟨c - Function.const (Fin (n + 1)) (w 0), ?_, ?_⟩
      · exact (show c - Function.const _ (w 0) = c + Function.const _ (-w 0) by
          ext i; simp [sub_eq_add_neg]) ▸ hinv c hc (-w 0)
      · simpa [mem_hammingBall, hammingDist_sub_right] using hball
    · exact Or.inr ⟨c, hc, hball⟩
  · rintro (⟨c, hc, hball⟩ | ⟨c, hc, hball⟩)
    · refine ⟨c + Function.const (Fin (n + 1)) (w 0), Or.inl (hinv c hc (w 0)), ?_⟩
      simpa [sub_add_cancel] using
        (mem_hammingBall_add_right c _ (Function.const _ (w 0)) r).mpr hball
    · exact ⟨c, Or.inr hc, hball⟩

/-- Over `ZMod q` (`NeZero q`), invariance under `x ↦ x + 1` implies invariance under all
constant shifts. -/
theorem constAddInvariant_of_add_const_one {n q : ℕ} [NeZero q]
    {C₀ : Set (Fin (n + 1) → ZMod q)}
    (h1 : ∀ x ∈ C₀, x + Function.const (Fin (n + 1)) (1 : ZMod q) ∈ C₀) :
    ∀ x ∈ C₀, ∀ a : ZMod q, x + Function.const (Fin (n + 1)) a ∈ C₀ := by
  intro x hx a
  have hnat : ∀ k : ℕ, x + Function.const (Fin (n + 1)) (k : ZMod q) ∈ C₀ :=
    Nat.rec (by simpa using hx) fun k ih ↦ by
      rw [Nat.cast_succ, ← Function.const_add, ← add_assoc]; exact h1 _ ih
  simpa [ZMod.natCast_zmod_val] using hnat a.val

/-- Covering-radius reduction over `ZMod q` for `C₀` invariant under `x ↦ x + 1`. -/
theorem coveringRadius_zmod_le_iff_covers_zeroHeadWords {n q : ℕ} [NeZero q]
    {C₀ : Set (Fin (n + 1) → ZMod q)} (hC₀ : C₀.Nonempty)
    (h1 : ∀ x ∈ C₀, x + Function.const (Fin (n + 1)) (1 : ZMod q) ∈ C₀) (r : ℕ) :
    coveringRadius C₀ ≤ r ↔
      ∀ w ∈ zeroHeadWords n (ZMod q), ∃ c ∈ C₀, w ∈ hammingBall c r :=
  coveringRadius_le_iff_covers_zeroHeadWords hC₀ (constAddInvariant_of_add_const_one h1) r

/-- Covering-radius reduction over `ZMod q` for `C₀ ∪ C₁` with `C₀` invariant under `x ↦ x + 1`. -/
theorem coveringRadius_zmod_union_le_iff {n q : ℕ} [NeZero q]
    {C₀ C₁ : Set (Fin (n + 1) → ZMod q)} (hC : (C₀ ∪ C₁).Nonempty)
    (h1 : ∀ x ∈ C₀, x + Function.const (Fin (n + 1)) (1 : ZMod q) ∈ C₀) (r : ℕ) :
    coveringRadius (C₀ ∪ C₁) ≤ r ↔ ∀ w : Fin (n + 1) → ZMod q,
      (∃ c ∈ C₀, w - Function.const (Fin (n + 1)) (w 0) ∈ hammingBall c r) ∨
        (∃ c ∈ C₁, w ∈ hammingBall c r) :=
  coveringRadius_union_le_iff_of_constInvariant hC (constAddInvariant_of_add_const_one h1) r

end TranslationInvariant

end Papers.arxiv_2608_19872
