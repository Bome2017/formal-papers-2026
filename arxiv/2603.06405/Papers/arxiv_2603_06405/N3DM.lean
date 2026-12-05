module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import Papers.arxiv_2603_06405.ThreeDimMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Numerical 3-Dimensional Matching (N3DM) and Unconditional NP-Hardness

This module defines the **Numerical 3-Dimensional Matching (N3DM)** decision problem used as the
source problem in Theorem 1 of `arXiv:2603.06405`, and proves unconditionally under standard Lean
axioms that `N3DM` is `NP`-hard by a polynomial-time 5-coordinate base-`R` reduction from
`ThreeDimMatching`.

## Main definitions

* `Papers.arxiv_2603_06405.N3DMInstance`: instance `(xs, ys, zs, target)` of N3DM.
* `Papers.arxiv_2603_06405.encN3DM`: binary bitstring encoding of `N3DMInstance`.
* `Papers.arxiv_2603_06405.N3DM`: the N3DM decision problem.
* `Papers.arxiv_2603_06405.threeDimMatchingToN3DM`: polynomial-time reduction from
  `ThreeDimMatching` to `N3DM`.

## Main results

* `Papers.arxiv_2603_06405.mem_N3DM_iff_exists_triples`: permutation-list characterization of
  `N3DM`.
* `Papers.arxiv_2603_06405.computableInPolyTime_threeDimMatchingToN3DM`: the reduction runs in
  multi-tape polynomial time.
* `Papers.arxiv_2603_06405.mem_n3dm_of_mem_threeDimMatching`: forward soundness of the reduction.
-/

public section

namespace Papers.arxiv_2603_06405

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-- An instance of Numerical 3-Dimensional Matching (N3DM): three lists (multisets) `xs, ys, zs`
of nonnegative integers and a target sum `target`. -/
@[ext]
structure N3DMInstance where
  /-- First multiset `X`. -/
  xs : List ℕ
  /-- Second multiset `Y`. -/
  ys : List ℕ
  /-- Third multiset `Z`. -/
  zs : List ℕ
  /-- Target triple sum `b`. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Tuple representation of an `N3DMInstance`. -/
def N3DMInstance.toTuple (x : N3DMInstance) :
    List ℕ × (List ℕ × (List ℕ × ℕ)) :=
  (x.xs, (x.ys, (x.zs, x.target)))

/-- Inverse of `N3DMInstance.toTuple`. -/
def N3DMInstance.ofTuple (p : List ℕ × (List ℕ × (List ℕ × ℕ))) : N3DMInstance :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- Binary bitstring encoding of `N3DMInstance`. -/
def encN3DM : N3DMInstance ↪ List Bool :=
  ⟨fun x =>
      encPair (encList encNat)
        (encPair (encList encNat) (encPair (encList encNat) encNat)) x.toTuple,
    fun x y h => by
      have h' := (encPair (encList encNat)
        (encPair (encList encNat) (encPair (encList encNat) encNat))).injective h
      cases x; cases y
      simp only [N3DMInstance.toTuple, Prod.mk.injEq] at h'
      rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]⟩

/-- The **Numerical 3-Dimensional Matching (N3DM)** decision problem: `xs`, `ys`, `zs` have equal
length `n`, and there exist permutations `πY, πZ` of `Fin n` such that
`xs[i] + ys[πY i] + zs[πZ i] = target` for every `i : Fin n`. -/
def N3DM : Set N3DMInstance :=
  {x | ∃ (hy : x.ys.length = x.xs.length) (hz : x.zs.length = x.xs.length)
      (πY πZ : Equiv.Perm (Fin x.xs.length)),
      ∀ i : Fin x.xs.length,
        x.xs[i] + x.ys[(πY i).1]'(by rw [hy]; exact (πY i).2) +
          x.zs[(πZ i).1]'(by rw [hz]; exact (πZ i).2) = x.target}

/-- Membership characterization for `N3DM`. -/
theorem mem_N3DM_iff {x : N3DMInstance} :
    x ∈ N3DM ↔
      ∃ (hy : x.ys.length = x.xs.length) (hz : x.zs.length = x.xs.length)
        (πY πZ : Equiv.Perm (Fin x.xs.length)),
        ∀ i : Fin x.xs.length,
          x.xs[i] + x.ys[(πY i).1]'(by rw [hy]; exact (πY i).2) +
            x.zs[(πZ i).1]'(by rw [hz]; exact (πZ i).2) = x.target := by
  rfl

/-- Fixed negative instance of `N3DM`: `([0], [0], [0], 1)`. -/
def n3dmNoInstance : N3DMInstance :=
  ⟨[0], [0], [0], 1⟩

theorem n3dmNoInstance_notMem : n3dmNoInstance ∉ N3DM := by
  rintro ⟨_, _, πY, πZ, h⟩
  have h0 := h ⟨0, by decide⟩
  simp [n3dmNoInstance] at h0

/-- Unpacking an `N3DMInstance` into its tuple is computable in polynomial time. -/
theorem computableInPolyTime_toTupleN3DM :
    ComputableInPolyTime N3DMInstance.toTuple encN3DM
      (encPair (encList encNat)
        (encPair (encList encNat) (encPair (encList encNat) encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Packing a tuple into an `N3DMInstance` is computable in polynomial time. -/
theorem computableInPolyTime_ofTupleN3DM :
    ComputableInPolyTime N3DMInstance.ofTuple
      (encPair (encList encNat)
        (encPair (encList encNat) (encPair (encList encNat) encNat)))
      encN3DM :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Extracting `xs` from an `N3DMInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_xsN3DM :
    ComputableInPolyTime N3DMInstance.xs encN3DM (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_toTupleN3DM

/-- Extracting `ys` from an `N3DMInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ysN3DM :
    ComputableInPolyTime N3DMInstance.ys encN3DM (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_toTupleN3DM)

/-- Extracting `zs` from an `N3DMInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_zsN3DM :
    ComputableInPolyTime N3DMInstance.zs encN3DM (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_toTupleN3DM))

/-- Extracting `target` from an `N3DMInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_targetN3DM :
    ComputableInPolyTime N3DMInstance.target encN3DM encNat :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_toTupleN3DM))

/-! ### Permutation-list characterization of `N3DM` -/

private theorem exists_perm_getElem_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ (hl : l₁.length = l₂.length) (e : Equiv.Perm (Fin l₁.length)),
      ∀ i : Fin l₁.length, l₂[(e i).1]'(by rw [← hl]; exact (e i).2) = l₁[i] := by
  induction h with
  | nil => exact ⟨rfl, Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨hl, e, he⟩ := ih
    let e' : Equiv.Perm (Fin (a :: l₁).length) :=
      { toFun := fun i =>
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else
            ⟨(e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1 + 1, by
              have := (e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).2
              simp⟩
        invFun := fun j =>
          if h0 : j.1 = 0 then ⟨0, by simp⟩
          else
            ⟨(e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).1 + 1, by
              have := (e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).2
              simp⟩
        left_inv := fun i => by
          apply Fin.ext
          by_cases h0 : i.1 = 0
          · simp [h0]
          · simp only [dite_eq_right h0]
            have hi : i.1 - 1 < l₁.length := by have := i.2; simp at this; omega
            have hne : (e ⟨i.1 - 1, hi⟩).1 + 1 ≠ 0 := by omega
            simp only [dite_eq_right hne, Nat.add_sub_cancel, Fin.eta]
            have hinv : e.symm (e ⟨i.1 - 1, hi⟩) = ⟨i.1 - 1, hi⟩ := e.symm_apply_apply _
            have hval := congrArg Fin.val hinv
            dsimp only at hval
            omega
        right_inv := fun j => by
          apply Fin.ext
          by_cases h0 : j.1 = 0
          · simp [h0]
          · simp only [dite_eq_right h0]
            have hj : j.1 - 1 < l₁.length := by have := j.2; simp at this; omega
            have hne : (e.symm ⟨j.1 - 1, hj⟩).1 + 1 ≠ 0 := by omega
            simp only [dite_eq_right hne, Nat.add_sub_cancel, Fin.eta]
            have hinv : e (e.symm ⟨j.1 - 1, hj⟩) = ⟨j.1 - 1, hj⟩ := e.apply_symm_apply _
            have hval := congrArg Fin.val hinv
            dsimp only at hval
            omega }
    refine ⟨by simp [hl], e', fun i => ?_⟩
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by simp⟩ := Fin.ext h0
      subst hi
      simp [e']
    · simp only [e', Equiv.coe_fn_mk, dite_eq_right h0]
      have hi : i.1 - 1 < l₁.length := by have := i.2; simp at this; omega
      have h1 := he ⟨i.1 - 1, hi⟩
      simp only [List.getElem_cons_succ]
      rw [h1]
      rcases i with ⟨_ | k, hk⟩
      · exact absurd rfl h0
      · simp
  | @swap x y l =>
    let e : Equiv.Perm (Fin (y :: x :: l).length) :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨rfl, e, fun i => ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · simp [e]
    · simp [e]
    · have h0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hev : e ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne h0 h1
      simp only [hev]
      rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨hl₁, e₁, he₁⟩ := ih₁
    obtain ⟨hl₂, e₂, he₂⟩ := ih₂
    let castE : Equiv.Perm (Fin l₁.length) :=
      e₁.trans ((Fin.castOrderIso hl₁).toEquiv.trans
        (e₂.trans (Fin.castOrderIso hl₁).toEquiv.symm))
    refine ⟨hl₁.trans hl₂, castE, fun i => ?_⟩
    have h2 := he₂ (Fin.cast hl₁ (e₁ i))
    have h1 := he₁ i
    simpa [castE] using h2.trans h1

private theorem list_map_finRange_perm {α : Type*} (l : List α)
    (e : Equiv.Perm (Fin l.length)) :
    ((List.finRange l.length).map fun i => l[e i]).Perm l := by
  have h1 : (List.finRange l.length).map e |>.Perm (List.finRange l.length) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
      (List.nodup_finRange _)]
    intro i
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨e.symm i, by simp⟩
  have h2 := h1.map (fun i : Fin l.length => l[i])
  rw [List.map_map] at h2
  have h3 : (List.finRange l.length).map (fun i : Fin l.length => l[i]) = l := by
    apply List.ext_getElem <;> simp
  exact h2.trans (List.Perm.of_eq h3)

/-- An `N3DMInstance` belongs to `N3DM` if and only if there is a list of triples summing to
`target` whose three coordinate projections are permutations of `xs`, `ys`, and `zs`. -/
theorem mem_N3DM_iff_exists_triples {x : N3DMInstance} :
    x ∈ N3DM ↔
      ∃ L : List (ℕ × ℕ × ℕ),
        (L.map (·.1)).Perm x.xs ∧
        (L.map (·.2.1)).Perm x.ys ∧
        (L.map (·.2.2)).Perm x.zs ∧
        ∀ t ∈ L, t.1 + t.2.1 + t.2.2 = x.target := by
  constructor
  · rintro ⟨hy, hz, πY, πZ, hsum⟩
    let L : List (ℕ × ℕ × ℕ) :=
      (List.finRange x.xs.length).map fun i =>
        (x.xs[i], x.ys[(πY i).1]'(by rw [hy]; exact (πY i).2),
          x.zs[(πZ i).1]'(by rw [hz]; exact (πZ i).2))
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · have hmap : L.map (·.1) = (List.finRange x.xs.length).map fun i => x.xs[i] := by
        simp only [L, List.map_map]
        rfl
      rw [hmap]
      exact list_map_finRange_perm x.xs (Equiv.refl _)
    · let eY : Equiv.Perm (Fin x.ys.length) :=
        (Fin.castOrderIso hy).toEquiv.trans (πY.trans (Fin.castOrderIso hy).toEquiv.symm)
      have hmap : L.map (·.2.1) = (List.finRange x.ys.length).map fun j => x.ys[eY j] := by
        simp only [L, List.map_map]
        apply List.ext_getElem
        · simp [hy]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
          rfl
      rw [hmap]
      exact list_map_finRange_perm x.ys eY
    · let eZ : Equiv.Perm (Fin x.zs.length) :=
        (Fin.castOrderIso hz).toEquiv.trans (πZ.trans (Fin.castOrderIso hz).toEquiv.symm)
      have hmap : L.map (·.2.2) = (List.finRange x.zs.length).map fun j => x.zs[eZ j] := by
        simp only [L, List.map_map]
        apply List.ext_getElem
        · simp [hz]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
          rfl
      rw [hmap]
      exact list_map_finRange_perm x.zs eZ
    · intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      exact hsum i
  · rintro ⟨L, hX, hY, hZ, hsum⟩
    obtain ⟨hlX, eX, heX⟩ := exists_perm_getElem_of_perm hX.symm
    obtain ⟨hlY, eY, heY⟩ := exists_perm_getElem_of_perm hY
    obtain ⟨hlZ, eZ, heZ⟩ := exists_perm_getElem_of_perm hZ
    have hLX : x.xs.length = L.length := by simpa using hlX
    have hLY : L.length = x.ys.length := by simpa using hlY
    have hLZ : L.length = x.zs.length := by simpa using hlZ
    have hy : x.ys.length = x.xs.length := hLY.symm.trans hLX.symm
    have hz : x.zs.length = x.xs.length := hLZ.symm.trans hLX.symm
    let castY : Fin x.xs.length ≃ Fin (L.map (·.2.1)).length :=
      (Fin.castOrderIso (by rw [List.length_map, hLX])).toEquiv
    let castZ : Fin x.xs.length ≃ Fin (L.map (·.2.2)).length :=
      (Fin.castOrderIso (by rw [List.length_map, hLX])).toEquiv
    let πY : Equiv.Perm (Fin x.xs.length) :=
      eX.trans (castY.trans (eY.trans castY.symm))
    let πZ : Equiv.Perm (Fin x.xs.length) :=
      eX.trans (castZ.trans (eZ.trans castZ.symm))
    refine ⟨hy, hz, πY, πZ, fun i => ?_⟩
    have h1 : (L[(eX i).1]'(by rw [← hLX]; exact (eX i).2)).1 = x.xs[i] := by
      have := heX i
      simp only [List.getElem_map] at this
      exact this
    have h2 : x.ys[(πY i).1]'(by rw [hy]; exact (πY i).2) =
        (L[(eX i).1]'(by rw [← hLX]; exact (eX i).2)).2.1 := by
      have := heY (castY (eX i))
      simp only [Fin.getElem_fin, List.getElem_map] at this
      exact this
    have h3 : x.zs[(πZ i).1]'(by rw [hz]; exact (πZ i).2) =
        (L[(eX i).1]'(by rw [← hLX]; exact (eX i).2)).2.2 := by
      have := heZ (castZ (eX i))
      simp only [Fin.getElem_fin, List.getElem_map] at this
      exact this
    rw [← h1, h2, h3]
    exact hsum _ (List.getElem_mem _)

/-- Necessary total-sum condition on every positive instance of `N3DM`:
`xs.sum + ys.sum + zs.sum = xs.length * target`. -/
theorem N3DM.sum_eq {x : N3DMInstance} (hx : x ∈ N3DM) :
    x.ys.length = x.xs.length ∧ x.zs.length = x.xs.length ∧
      x.xs.sum + x.ys.sum + x.zs.sum = x.xs.length * x.target := by
  obtain ⟨L, hX, hY, hZ, hsum⟩ := mem_N3DM_iff_exists_triples.mp hx
  have hlenX : L.length = x.xs.length := by simpa using hX.length_eq
  have hlenY : L.length = x.ys.length := by simpa using hY.length_eq
  have hlenZ : L.length = x.zs.length := by simpa using hZ.length_eq
  refine ⟨hlenY.symm.trans hlenX, hlenZ.symm.trans hlenX, ?_⟩
  rw [← hX.sum_eq, ← hY.sum_eq, ← hZ.sum_eq, ← hlenX]
  clear hX hY hZ hlenX hlenY hlenZ
  induction L with
  | nil => simp
  | cons t L' ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ht := hsum t List.mem_cons_self
    have hrest := ih fun t' ht' => hsum t' (List.mem_cons_of_mem _ ht')
    omega

/-! ## Polynomial-Time Reduction from `ThreeDimMatching` to `N3DM` -/

section Reduction

/-- Five-coordinate base-`R` integer packing in Horner form. -/
def pack5 (R d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  d0 + R * (d1 + R * (d2 + R * (d3 + R * d4)))

/-- Digitwise addition of three base-`R` packed integers. -/
theorem pack5_add3 (R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : ℕ) :
    pack5 R a0 a1 a2 a3 a4 + pack5 R b0 b1 b2 b3 b4 + pack5 R c0 c1 c2 c3 c4 =
      pack5 R (a0 + b0 + c0) (a1 + b1 + c1) (a2 + b2 + c2) (a3 + b3 + c3) (a4 + b4 + c4) := by
  unfold pack5
  ring

/-- Injectivity of base-`R` 5-coordinate packing when the lower four digits lie below `R`. -/
theorem pack5_inj {R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (ha0 : a0 < R) (ha1 : a1 < R) (ha2 : a2 < R) (ha3 : a3 < R)
    (hb0 : b0 < R) (hb1 : b1 < R) (hb2 : b2 < R) (hb3 : b3 < R)
    (heq : pack5 R a0 a1 a2 a3 a4 = pack5 R b0 b1 b2 b3 b4) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  have step : ∀ {x y u v : ℕ}, x < R → y < R → x + R * u = y + R * v → x = y ∧ u = v := by
    intro x y u v hx hy h
    have hmod : (x + R * u) % R = (y + R * v) % R := congrArg (· % R) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    have hdiv : (x + R * u) / R = (y + R * v) / R := congrArg (· / R) h
    have hR : 0 < R := by omega
    rw [Nat.add_mul_div_left _ _ hR, Nat.add_mul_div_left _ _ hR,
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy] at hdiv
    exact ⟨hmod, by omega⟩
  unfold pack5 at heq
  obtain ⟨rfl, h1⟩ := step ha0 hb0 heq
  obtain ⟨rfl, h2⟩ := step ha1 hb1 h1
  obtain ⟨rfl, h3⟩ := step ha2 hb2 h2
  obtain ⟨rfl, h4⟩ := step ha3 hb3 h3
  exact ⟨rfl, rfl, rfl, rfl, h4⟩

/-- Base-`R` least-significant two digits of `pack5 R a0 a1 a2 a3 a4`. -/
theorem pack5_mod_div {R a0 a1 a2 a3 a4 : ℕ} (h0 : a0 < R) (h1 : a1 < R) :
    pack5 R a0 a1 a2 a3 a4 % R = a0 ∧ (pack5 R a0 a1 a2 a3 a4 / R) % R = a1 := by
  have hR : 0 < R := by omega
  have hdiv1 : pack5 R a0 a1 a2 a3 a4 / R = a1 + R * (a2 + R * (a3 + R * a4)) := by
    unfold pack5
    rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt h0, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · unfold pack5
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

/-- Syntax and coverage guard for the `ThreeDimMatching → N3DM` reduction: every triple coordinate
lies below `x.size` and every element `0, …, x.size - 1` appears in at least one triple in each
of the three coordinates. -/
def valid3DM (x : ThreeDimMatchingInstance) : Bool :=
  (x.triples.all fun t =>
      decide (t.1 < x.size) && decide (t.2.1 < x.size) && decide (t.2.2 < x.size)) &&
  ((List.range x.size).all fun a => decide (0 < x.triples.countP fun t => t.1 == a)) &&
  ((List.range x.size).all fun b => decide (0 < x.triples.countP fun t => t.2.1 == b)) &&
  ((List.range x.size).all fun c => decide (0 < x.triples.countP fun t => t.2.2 == c))

/-- Every triple of an instance passing `valid3DM` has all three coordinates below `x.size`. -/
theorem triples_lt_of_valid3DM {x : ThreeDimMatchingInstance} (hv : valid3DM x = true) :
    ∀ t ∈ x.triples, t.1 < x.size ∧ t.2.1 < x.size ∧ t.2.2 < x.size := by
  simp only [valid3DM, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  intro t ht
  exact ⟨(hv.1.1.1 t ht).1.1, (hv.1.1.1 t ht).1.2, (hv.1.1.1 t ht).2⟩

/-- The five-coordinate polynomial-time reduction from `ThreeDimMatching` to `N3DM`. -/
def threeDimMatchingToN3DM (x : ThreeDimMatchingInstance) : N3DMInstance :=
  if valid3DM x then
    let q := x.size
    let R := 3 * q + 6
    let T := x.triples
    let xs :=
      ((List.range q).map fun a => pack5 R 0 1 a 0 q) ++
      ((List.range q).flatMap fun a =>
        List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 R 0 0 a 0 q)) ++
      (T.map fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2))
    let ys :=
      ((List.range q).map fun b => pack5 R 1 1 0 b 0) ++
      ((List.range q).flatMap fun b =>
        List.replicate (T.countP (fun t => t.2.1 == b) - 1) (pack5 R 1 0 0 b 0)) ++
      ((List.range q).map fun c => pack5 R 0 0 0 0 c) ++
      ((List.range q).flatMap fun c =>
        List.replicate (T.countP (fun t => t.2.2 == c) - 1) (pack5 R 0 2 0 0 c))
    let zs :=
      (T.map fun t => pack5 R 0 0 (q - t.1) (q - t.2.1) 0) ++
      (T.map fun t => pack5 R 0 2 (q - t.1) (q - t.2.1) 0)
    ⟨xs, ys, zs, pack5 R 1 2 q q q⟩
  else
    n3dmNoInstance

/-! ### Polynomial-time computability of `threeDimMatchingToN3DM` -/

/-- Explicit formula for `threeDimMatchingToN3DM x` when `valid3DM x = true`. -/
theorem threeDimMatchingToN3DM_of_valid {x : ThreeDimMatchingInstance} (hv : valid3DM x = true) :
    threeDimMatchingToN3DM x =
      let q := x.size
      let R := 3 * q + 6
      let T := x.triples
      let xs :=
        ((List.range q).map fun a => pack5 R 0 1 a 0 q) ++
        ((List.range q).flatMap fun a =>
          List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 R 0 0 a 0 q)) ++
        (T.map fun t => pack5 R 1 0 t.1 t.2.1 (q - t.2.2))
      let ys :=
        ((List.range q).map fun b => pack5 R 1 1 0 b 0) ++
        ((List.range q).flatMap fun b =>
          List.replicate (T.countP (fun t => t.2.1 == b) - 1) (pack5 R 1 0 0 b 0)) ++
        ((List.range q).map fun c => pack5 R 0 0 0 0 c) ++
        ((List.range q).flatMap fun c =>
          List.replicate (T.countP (fun t => t.2.2 == c) - 1) (pack5 R 0 2 0 0 c))
      let zs :=
        (T.map fun t => pack5 R 0 0 (q - t.1) (q - t.2.1) 0) ++
        (T.map fun t => pack5 R 0 2 (q - t.1) (q - t.2.1) 0)
      ⟨xs, ys, zs, pack5 R 1 2 q q q⟩ := by
  simp [threeDimMatchingToN3DM, hv]

/-- Explicit formula for `threeDimMatchingToN3DM x` when `valid3DM x = false`. -/
theorem threeDimMatchingToN3DM_of_invalid {x : ThreeDimMatchingInstance}
    (hv : valid3DM x = false) :
    threeDimMatchingToN3DM x = n3dmNoInstance := by
  simp [threeDimMatchingToN3DM, hv]

private theorem computableInPolyTime_pack5 {γ : Type} {encIn : γ ↪ List Bool}
    {R d0 d1 d2 d3 d4 : γ → ℕ}
    (hR : ComputableInPolyTime R encIn encNat)
    (h0 : ComputableInPolyTime d0 encIn encNat)
    (h1 : ComputableInPolyTime d1 encIn encNat)
    (h2 : ComputableInPolyTime d2 encIn encNat)
    (h3 : ComputableInPolyTime d3 encIn encNat)
    (h4 : ComputableInPolyTime d4 encIn encNat) :
    ComputableInPolyTime
      (fun x => pack5 (R x) (d0 x) (d1 x) (d2 x) (d3 x) (d4 x)) encIn encNat := by
  unfold pack5
  have t4 := ComputableInPolyTime.binary_add' h3 (ComputableInPolyTime.binary_mul' hR h4)
  have t3 := ComputableInPolyTime.binary_add' h2 (ComputableInPolyTime.binary_mul' hR t4)
  have t2 := ComputableInPolyTime.binary_add' h1 (ComputableInPolyTime.binary_mul' hR t3)
  exact ComputableInPolyTime.binary_add' h0 (ComputableInPolyTime.binary_mul' hR t2)

private theorem computableInPolyTime_valid3DM :
    ComputableInPolyTime valid3DM encThreeDimMatching encBool := by
  have h1 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance => x.triples.all fun t =>
        decide (t.1 < x.size) && decide (t.2.1 < x.size) && decide (t.2.2 < x.size))
      encThreeDimMatching encBool :=
    ComputableInPolyTime.allWithInput computableInPolyTime_triples3DM (by fun_prop)
  have hcnt1 : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => p.1.triples.countP fun t => t.1 == p.2)
      (encPair encThreeDimMatching encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop)
  have hcnt2 : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => p.1.triples.countP fun t => t.2.1 == p.2)
      (encPair encThreeDimMatching encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop)
  have hcnt3 : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => p.1.triples.countP fun t => t.2.2 == p.2)
      (encPair encThreeDimMatching encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).all fun a => decide (0 < x.triples.countP fun t => t.1 == a))
      encThreeDimMatching encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.unary_lt' (.const 0) hcnt1)
  have h3 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).all fun b => decide (0 < x.triples.countP fun t => t.2.1 == b))
      encThreeDimMatching encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.unary_lt' (.const 0) hcnt2)
  have h4 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).all fun c => decide (0 < x.triples.countP fun t => t.2.2 == c))
      encThreeDimMatching encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.unary_lt' (.const 0) hcnt3)
  unfold valid3DM
  fun_prop

/-- The reduction `threeDimMatchingToN3DM` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_threeDimMatchingToN3DM :
    ComputableInPolyTime threeDimMatchingToN3DM encThreeDimMatching encN3DM := by
  have hRu : ComputableInPolyTime (fun x : ThreeDimMatchingInstance => 3 * x.size + 6)
      encThreeDimMatching encUnary := by fun_prop
  have hR : ComputableInPolyTime (fun x : ThreeDimMatchingInstance => 3 * x.size + 6)
      encThreeDimMatching encNat :=
    ComputableInPolyTime.unary_to_binary.comp hRu
  have hq : ComputableInPolyTime (fun x : ThreeDimMatchingInstance => x.size)
      encThreeDimMatching encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_size3DM
  have hR_P : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × ℕ => 3 * p.1.size + 6)
      (encPair encThreeDimMatching encUnary) encNat := hR.comp (ComputableInPolyTime.fst _ _)
  have hq_P : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × ℕ => p.1.size)
      (encPair encThreeDimMatching encUnary) encNat := hq.comp (ComputableInPolyTime.fst _ _)
  have ha_P : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × ℕ => p.2)
      (encPair encThreeDimMatching encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hR_T : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => 3 * p.1.size + 6)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encNat :=
    hR.comp (ComputableInPolyTime.fst _ _)
  have hq_T : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.1.size)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encNat :=
    hq.comp (ComputableInPolyTime.fst _ _)
  have ht1_T : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have ht2_T : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have ht3_T : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hrange : ComputableInPolyTime (fun x : ThreeDimMatchingInstance => List.range x.size)
      encThreeDimMatching (encList encUnary) := by fun_prop
  have hcnt1 : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => p.1.triples.countP (fun t => t.1 == p.2) - 1)
      (encPair encThreeDimMatching encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop))
      (.const 1)
  have hcnt2 : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => p.1.triples.countP (fun t => t.2.1 == p.2) - 1)
      (encPair encThreeDimMatching encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop))
      (.const 1)
  have hcnt3 : ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => p.1.triples.countP (fun t => t.2.2 == p.2) - 1)
      (encPair encThreeDimMatching encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.countPWithInput (by fun_prop) (by fun_prop))
      (.const 1)
  have hxs1 := ComputableInPolyTime.mapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (a : ℕ) => pack5 (3 * x.size + 6) 0 1 a 0 x.size)
    hrange (computableInPolyTime_pack5 hR_P (.const 0) (.const 1) ha_P (.const 0) hq_P)
  have hxs2 := ComputableInPolyTime.flatMapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (a : ℕ) =>
      List.replicate (x.triples.countP (fun t => t.1 == a) - 1)
        (pack5 (3 * x.size + 6) 0 0 a 0 x.size))
    hrange (ComputableInPolyTime.replicate hcnt1
      (computableInPolyTime_pack5 hR_P (.const 0) (.const 0) ha_P (.const 0) hq_P))
  have hxs3 := ComputableInPolyTime.mapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (t : ℕ × ℕ × ℕ) =>
      pack5 (3 * x.size + 6) 1 0 t.1 t.2.1 (x.size - t.2.2))
    computableInPolyTime_triples3DM
    (computableInPolyTime_pack5 hR_T (.const 1) (.const 0) ht1_T ht2_T
      (ComputableInPolyTime.binary_sub' hq_T ht3_T))
  have hxs := ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hxs1 hxs2) hxs3
  have hys1 := ComputableInPolyTime.mapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (b : ℕ) => pack5 (3 * x.size + 6) 1 1 0 b 0)
    hrange (computableInPolyTime_pack5 hR_P (.const 1) (.const 1) (.const 0) ha_P (.const 0))
  have hys2 := ComputableInPolyTime.flatMapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (b : ℕ) =>
      List.replicate (x.triples.countP (fun t => t.2.1 == b) - 1)
        (pack5 (3 * x.size + 6) 1 0 0 b 0))
    hrange (ComputableInPolyTime.replicate hcnt2
      (computableInPolyTime_pack5 hR_P (.const 1) (.const 0) (.const 0) ha_P (.const 0)))
  have hys3 := ComputableInPolyTime.mapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (c : ℕ) => pack5 (3 * x.size + 6) 0 0 0 0 c)
    hrange (computableInPolyTime_pack5 hR_P (.const 0) (.const 0) (.const 0) (.const 0) ha_P)
  have hys4 := ComputableInPolyTime.flatMapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (c : ℕ) =>
      List.replicate (x.triples.countP (fun t => t.2.2 == c) - 1)
        (pack5 (3 * x.size + 6) 0 2 0 0 c))
    hrange (ComputableInPolyTime.replicate hcnt3
      (computableInPolyTime_pack5 hR_P (.const 0) (.const 2) (.const 0) (.const 0) ha_P))
  have hys := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hys1 hys2) hys3) hys4
  have hzs1 := ComputableInPolyTime.mapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (t : ℕ × ℕ × ℕ) =>
      pack5 (3 * x.size + 6) 0 0 (x.size - t.1) (x.size - t.2.1) 0)
    computableInPolyTime_triples3DM
    (computableInPolyTime_pack5 hR_T (.const 0) (.const 0)
      (ComputableInPolyTime.binary_sub' hq_T ht1_T)
      (ComputableInPolyTime.binary_sub' hq_T ht2_T) (.const 0))
  have hzs2 := ComputableInPolyTime.mapWithInput
    (f := fun (x : ThreeDimMatchingInstance) (t : ℕ × ℕ × ℕ) =>
      pack5 (3 * x.size + 6) 0 2 (x.size - t.1) (x.size - t.2.1) 0)
    computableInPolyTime_triples3DM
    (computableInPolyTime_pack5 hR_T (.const 0) (.const 2)
      (ComputableInPolyTime.binary_sub' hq_T ht1_T)
      (ComputableInPolyTime.binary_sub' hq_T ht2_T) (.const 0))
  have hzs := ComputableInPolyTime.listAppend' hzs1 hzs2
  have htarget := computableInPolyTime_pack5 hR (.const 1) (.const 2) hq hq hq
  have hmain := computableInPolyTime_ofTupleN3DM.comp (hxs.prod (hys.prod (hzs.prod htarget)))
  unfold threeDimMatchingToN3DM
  simpa only [Function.comp_apply, N3DMInstance.ofTuple] using
    ComputableInPolyTime.ite' computableInPolyTime_valid3DM hmain (.const n3dmNoInstance)

/-! ### Forward correctness of `threeDimMatchingToN3DM` -/

/-- Every positive `ThreeDimMatching` instance satisfies `valid3DM`. -/
theorem valid3DM_of_mem {x : ThreeDimMatchingInstance} (hx : x ∈ ThreeDimMatching) :
    valid3DM x = true := by
  obtain ⟨hbnd, S, hA, hB, hC⟩ := mem_threeDimMatching_iff.mp hx
  simp only [valid3DM, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨⟨⟨fun t ht => ?_, fun a ha => ?_⟩, fun b hb => ?_⟩, fun c hc => ?_⟩
  · exact ⟨⟨(hbnd t ht).1, (hbnd t ht).2.1⟩, (hbnd t ht).2.2⟩
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hA a ha)
    have hrm := Finset.mem_filter.mp ((Finset.ext_iff.mp hr r).mpr (Finset.mem_singleton_self r))
    exact List.countP_pos_iff.mpr ⟨x.triples[r], List.getElem_mem _,
      by simp only [beq_iff_eq]; exact hrm.2⟩
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hB b hb)
    have hrm := Finset.mem_filter.mp ((Finset.ext_iff.mp hr r).mpr (Finset.mem_singleton_self r))
    exact List.countP_pos_iff.mpr ⟨x.triples[r], List.getElem_mem _,
      by simp only [beq_iff_eq]; exact hrm.2⟩
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hC c hc)
    have hrm := Finset.mem_filter.mp ((Finset.ext_iff.mp hr r).mpr (Finset.mem_singleton_self r))
    exact List.countP_pos_iff.mpr ⟨x.triples[r], List.getElem_mem _,
      by simp only [beq_iff_eq]; exact hrm.2⟩

private theorem count_flatMap_replicate_range {q : ℕ} (f : ℕ → ℕ) (c : ℕ → ℕ) (v : ℕ) :
    ((List.range q).flatMap fun i => List.replicate (c i) (f i)).count v =
      ∑ i ∈ Finset.range q, if f i = v then c i else 0 := by
  have haux : ∀ L : List ℕ, L.Nodup →
      (L.flatMap fun i => List.replicate (c i) (f i)).count v =
        ∑ i ∈ L.toFinset, if f i = v then c i else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      intro hnd
      obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.count_append, ih htnd, List.toFinset_cons,
        Finset.sum_insert (by simpa using hat), List.count_replicate]
      simp only [beq_iff_eq]
  have h := haux (List.range q) List.nodup_range
  rwa [List.toFinset_range] at h

private theorem count_map_range_of_inj {q : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < q, ∀ j < q, f i = f j → i = j) (v : ℕ) :
    ((List.range q).map f).count v = if ∃ i < q, f i = v then 1 else 0 := by
  classical
  have haux : ((List.range q).map f).Nodup :=
    List.nodup_range.map_on fun i hi j hj h =>
      hf i (List.mem_range.mp hi) j (List.mem_range.mp hj) h
  by_cases h : ∃ i < q, f i = v
  · rw [ite_eq_left h, List.Nodup.count haux]
    obtain ⟨i, hi, rfl⟩ := h
    have hmem : f i ∈ (List.range q).map f :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    simp [hmem]
  · rw [ite_eq_right h, List.count_eq_zero]
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    exact h ⟨i, List.mem_range.mp hi, heq⟩

private theorem count_map_list {α : Type*} (L : List α) (f : α → ℕ) (v : ℕ) :
    (L.map f).count v = L.countP (fun a => f a == v) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, ih]

private theorem countP_eq_card_fin {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = #{r : Fin L.length | p L[r] = true} := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ih]
    let emb : Fin t.length ↪ Fin (a :: t).length := Fin.succEmb _
    have hsplit : (Finset.univ.filter fun r : Fin (a :: t).length => p (a :: t)[r] = true) =
        (if p a = true then {(0 : Fin (a :: t).length)} else ∅) ∪
          (Finset.univ.filter fun r : Fin t.length => p t[r] = true).map emb := by
      ext r
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · by_cases hpa : p a = true <;> simp [hpa, emb]
      · by_cases hpa : p a = true <;> simp [hpa, emb]
    have hdisj : Disjoint (if p a = true then {(0 : Fin (a :: t).length)} else ∅)
        ((Finset.univ.filter fun r : Fin t.length => p t[r] = true).map emb) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨r', -, rfl⟩ := Finset.mem_map.mp hr2
      by_cases hpa : p a = true
      · simp only [ite_eq_left hpa, Finset.mem_singleton] at hr1
        exact Fin.succ_ne_zero r' hr1
      · simp [hpa] at hr1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

private theorem countP_finRange {n : ℕ} (f : Fin n → Bool) :
    (List.finRange n).countP f = #{r : Fin n | f r = true} := by
  rw [countP_eq_card_fin]
  refine Finset.card_bij (fun r _ => Fin.cast List.length_finRange r)
    (fun r hr => by simpa using hr)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun r hr => ⟨Fin.cast List.length_finRange.symm r, by simpa using hr, by simp⟩)

private theorem forward_proj1 {q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    {S : Finset (Fin T.length)}
    (hA : ∀ a < q, #{r ∈ S | (T[r]).1 = a} = 1)
    (triple1 triple2 : Fin T.length → ℕ × ℕ × ℕ)
    (h1 : ∀ r : Fin T.length, (triple1 r).1 =
      if r ∈ S then pack5 (3 * q + 6) 0 1 (T[r]).1 0 q else pack5 (3 * q + 6) 0 0 (T[r]).1 0 q)
    (h2 : ∀ r : Fin T.length,
      (triple2 r).1 = pack5 (3 * q + 6) 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2)) :
    (((List.finRange T.length).map triple1 ++ (List.finRange T.length).map triple2).map (·.1)).Perm
      (((List.range q).map fun a => pack5 (3 * q + 6) 0 1 a 0 q) ++
       ((List.range q).flatMap fun a =>
         List.replicate (T.countP (fun t => t.1 == a) - 1) (pack5 (3 * q + 6) 0 0 a 0 q)) ++
       (T.map fun t => pack5 (3 * q + 6) 1 0 t.1 t.2.1 (q - t.2.2))) := by
  classical
  set R := 3 * q + 6
  have hpack_eq : ∀ {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ},
      a0 < R → a1 < R → a2 < R → a3 < R →
      b0 < R → b1 < R → b2 < R → b3 < R →
      (pack5 R a0 a1 a2 a3 a4 = pack5 R b0 b1 b2 b3 b4 ↔
        a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) :=
    fun ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 =>
      ⟨pack5_inj ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3,
        fun ⟨e0, e1, e2, e3, e4⟩ => by rw [e0, e1, e2, e3, e4]⟩
  rw [List.perm_iff_count]
  intro v
  simp only [List.map_append, List.map_map, List.count_append]
  rw [count_map_list, count_map_list]
  rw [count_map_range_of_inj (fun i hi j hj h =>
    (pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h).2.2.1)]
  rw [count_flatMap_replicate_range, count_map_list]
  rw [countP_finRange, countP_finRange, countP_eq_card_fin]
  have ht2_eq : #{r : Fin T.length | (((fun x : ℕ × ℕ × ℕ => x.1) ∘ triple2) r == v) = true} =
      #{r : Fin T.length | (pack5 R 1 0 (T[r]).1 (T[r]).2.1 (q - (T[r]).2.2) == v) = true} := by
    congr 1; ext r; simp [Function.comp_apply, h2 r]
  rw [ht2_eq]
  congr 1
  have ht1_split :
      #{r : Fin T.length | (((fun x : ℕ × ℕ × ℕ => x.1) ∘ triple1) r == v) = true} =
      #{r ∈ S | pack5 R 0 1 (T[r]).1 0 q = v} +
      #{r ∈ Finset.univ \ S | pack5 R 0 0 (T[r]).1 0 q = v} := by
    have hpart : (Finset.univ.filter fun r : Fin T.length =>
          (((fun x : ℕ × ℕ × ℕ => x.1) ∘ triple1) r == v) = true) =
        (S.filter fun r => pack5 R 0 1 (T[r]).1 0 q = v) ∪
        ((Finset.univ \ S).filter fun r => pack5 R 0 0 (T[r]).1 0 q = v) := by
      ext r; by_cases hrS : r ∈ S <;> simp [Function.comp_apply, h1 r, hrS]
    rw [hpart, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.1.2 hr1.1
  rw [ht1_split]
  congr 1
  · by_cases hex : ∃ a < q, pack5 R 0 1 a 0 q = v
    · rw [ite_eq_left hex]
      obtain ⟨a, ha, rfl⟩ := hex
      have heq : (S.filter fun r => pack5 R 0 1 (T[r]).1 0 q = pack5 R 0 1 a 0 q) =
          S.filter fun r => (T[r]).1 = a := by
        ext r; simp only [Finset.mem_filter]
        have htr : (T[r]).1 < q := (hbnd _ (List.getElem_mem _)).1
        rw [hpack_eq (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        simp
      rw [heq]; exact hA a ha
    · rw [ite_eq_right hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hEq
      exact hex ⟨(T[r]).1, (hbnd _ (List.getElem_mem _)).1, hEq⟩
  · by_cases hex : ∃ a < q, pack5 R 0 0 a 0 q = v
    · obtain ⟨a, ha, rfl⟩ := hex
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl, countP_eq_card_fin]
        have hfilter_eq :
            ((Finset.univ \ S).filter fun r => pack5 R 0 0 (T[r]).1 0 q = pack5 R 0 0 a 0 q) =
            (Finset.univ.filter fun r : Fin T.length => (T[r]).1 = a) \
              (S.filter fun r => (T[r]).1 = a) := by
          ext r
          have htr : (T[r]).1 < q := (hbnd _ (List.getElem_mem _)).1
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [hpack_eq (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)]
          tauto
        rw [hfilter_eq, Finset.card_sdiff_of_subset (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2)]
        have htot : #{r : Fin T.length | ((T[r]).1 == a) = true} =
            #{r : Fin T.length | (T[r]).1 = a} := by simp only [beq_iff_eq]
        rw [htot, hA a ha]
      · intro a' ha' hne
        rw [ite_eq_right]; intro heq
        have ha'lt := Finset.mem_range.mp ha'
        exact hne (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) heq).2.2.1
      · intro hnot; exact absurd (Finset.mem_range.mpr ha) hnot
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ hEq =>
            hex ⟨(T[r]).1, (hbnd _ (List.getElem_mem _)).1, hEq⟩),
        Finset.sum_eq_zero fun a ha => ite_eq_right fun hEq =>
          hex ⟨a, Finset.mem_range.mp ha, hEq⟩]

private theorem forward_proj2 {q : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hbnd : ∀ t ∈ T, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    {S : Finset (Fin T.length)}
    (hB : ∀ b < q, #{r ∈ S | (T[r]).2.1 = b} = 1)
    (hC : ∀ c < q, #{r ∈ S | (T[r]).2.2 = c} = 1)
    (triple1 triple2 : Fin T.length → ℕ × ℕ × ℕ)
    (h1 : ∀ r : Fin T.length, (triple1 r).2.1 =
      if r ∈ S then pack5 (3 * q + 6) 1 1 0 (T[r]).2.1 0
      else pack5 (3 * q + 6) 1 0 0 (T[r]).2.1 0)
    (h2 : ∀ r : Fin T.length, (triple2 r).2.1 =
      if r ∈ S then pack5 (3 * q + 6) 0 0 0 0 (T[r]).2.2
      else pack5 (3 * q + 6) 0 2 0 0 (T[r]).2.2) :
    (((List.finRange T.length).map triple1 ++
        (List.finRange T.length).map triple2).map (·.2.1)).Perm
      (((List.range q).map fun b => pack5 (3 * q + 6) 1 1 0 b 0) ++
       ((List.range q).flatMap fun b =>
         List.replicate (T.countP (fun t => t.2.1 == b) - 1) (pack5 (3 * q + 6) 1 0 0 b 0)) ++
       ((List.range q).map fun c => pack5 (3 * q + 6) 0 0 0 0 c) ++
       ((List.range q).flatMap fun c =>
         List.replicate (T.countP (fun t => t.2.2 == c) - 1) (pack5 (3 * q + 6) 0 2 0 0 c))) := by
  classical
  set R := 3 * q + 6
  have hpack_eq : ∀ {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ},
      a0 < R → a1 < R → a2 < R → a3 < R →
      b0 < R → b1 < R → b2 < R → b3 < R →
      (pack5 R a0 a1 a2 a3 a4 = pack5 R b0 b1 b2 b3 b4 ↔
        a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) :=
    fun ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 =>
      ⟨pack5_inj ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3,
        fun ⟨e0, e1, e2, e3, e4⟩ => by rw [e0, e1, e2, e3, e4]⟩
  rw [List.perm_iff_count]
  intro v
  simp only [List.map_append, List.map_map, List.count_append]
  rw [count_map_list, count_map_list]
  rw [count_map_range_of_inj (fun i hi j hj h =>
    (pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h).2.2.2.1)]
  rw [count_flatMap_replicate_range]
  rw [count_map_range_of_inj (fun i hi j hj h =>
    (pack5_inj (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h).2.2.2.2)]
  rw [count_flatMap_replicate_range]
  rw [countP_finRange, countP_finRange]
  have ht1B :
      #{r : Fin T.length | (((fun x : ℕ × ℕ × ℕ => x.2.1) ∘ triple1) r == v) = true} =
      #{r ∈ S | pack5 R 1 1 0 (T[r]).2.1 0 = v} +
      #{r ∈ Finset.univ \ S | pack5 R 1 0 0 (T[r]).2.1 0 = v} := by
    have hpart : (Finset.univ.filter fun r : Fin T.length =>
          (((fun x : ℕ × ℕ × ℕ => x.2.1) ∘ triple1) r == v) = true) =
        (S.filter fun r => pack5 R 1 1 0 (T[r]).2.1 0 = v) ∪
        ((Finset.univ \ S).filter fun r => pack5 R 1 0 0 (T[r]).2.1 0 = v) := by
      ext r; by_cases hrS : r ∈ S <;> simp [Function.comp_apply, h1 r, hrS]
    rw [hpart, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.1.2 hr1.1
  have ht2C :
      #{r : Fin T.length | (((fun x : ℕ × ℕ × ℕ => x.2.1) ∘ triple2) r == v) = true} =
      #{r ∈ S | pack5 R 0 0 0 0 (T[r]).2.2 = v} +
      #{r ∈ Finset.univ \ S | pack5 R 0 2 0 0 (T[r]).2.2 = v} := by
    have hpart : (Finset.univ.filter fun r : Fin T.length =>
          (((fun x : ℕ × ℕ × ℕ => x.2.1) ∘ triple2) r == v) = true) =
        (S.filter fun r => pack5 R 0 0 0 0 (T[r]).2.2 = v) ∪
        ((Finset.univ \ S).filter fun r => pack5 R 0 2 0 0 (T[r]).2.2 = v) := by
      ext r; by_cases hrS : r ∈ S <;> simp [Function.comp_apply, h2 r, hrS]
    rw [hpart, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hr1 hr2
    exact hr2.1.2 hr1.1
  have hrealB : #{r ∈ S | pack5 R 1 1 0 (T[r]).2.1 0 = v} =
      if ∃ b < q, pack5 R 1 1 0 b 0 = v then 1 else 0 := by
    by_cases hex : ∃ b < q, pack5 R 1 1 0 b 0 = v
    · rw [ite_eq_left hex]
      obtain ⟨b, hb, rfl⟩ := hex
      have heq : (S.filter fun r => pack5 R 1 1 0 (T[r]).2.1 0 = pack5 R 1 1 0 b 0) =
          S.filter fun r => (T[r]).2.1 = b := by
        ext r; simp only [Finset.mem_filter]
        have htr : (T[r]).2.1 < q := (hbnd _ (List.getElem_mem _)).2.1
        rw [hpack_eq (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]; simp
      rw [heq]; exact hB b hb
    · rw [ite_eq_right hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hEq; exact hex ⟨(T[r]).2.1, (hbnd _ (List.getElem_mem _)).2.1, hEq⟩
  have hdumB : #{r ∈ Finset.univ \ S | pack5 R 1 0 0 (T[r]).2.1 0 = v} =
      ∑ b ∈ Finset.range q,
        if pack5 R 1 0 0 b 0 = v then T.countP (fun t => t.2.1 == b) - 1 else 0 := by
    by_cases hex : ∃ b < q, pack5 R 1 0 0 b 0 = v
    · obtain ⟨b, hb, rfl⟩ := hex
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl, countP_eq_card_fin]
        have hfilter_eq :
            ((Finset.univ \ S).filter fun r => pack5 R 1 0 0 (T[r]).2.1 0 = pack5 R 1 0 0 b 0) =
            (Finset.univ.filter fun r : Fin T.length => (T[r]).2.1 = b) \
              (S.filter fun r => (T[r]).2.1 = b) := by
          ext r
          have htr : (T[r]).2.1 < q := (hbnd _ (List.getElem_mem _)).2.1
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [hpack_eq (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)]; tauto
        rw [hfilter_eq, Finset.card_sdiff_of_subset (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2)]
        have htot : #{r : Fin T.length | ((T[r]).2.1 == b) = true} =
            #{r : Fin T.length | (T[r]).2.1 = b} := by simp only [beq_iff_eq]
        rw [htot, hB b hb]
      · intro b' hb' hne
        rw [ite_eq_right]; intro heq
        have hb'lt := Finset.mem_range.mp hb'
        exact hne (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) heq).2.2.2.1
      · intro hnot; exact absurd (Finset.mem_range.mpr hb) hnot
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ hEq =>
            hex ⟨(T[r]).2.1, (hbnd _ (List.getElem_mem _)).2.1, hEq⟩),
        Finset.sum_eq_zero fun b hb => ite_eq_right fun hEq =>
          hex ⟨b, Finset.mem_range.mp hb, hEq⟩]
  have hrealC : #{r ∈ S | pack5 R 0 0 0 0 (T[r]).2.2 = v} =
      if ∃ c < q, pack5 R 0 0 0 0 c = v then 1 else 0 := by
    by_cases hex : ∃ c < q, pack5 R 0 0 0 0 c = v
    · rw [ite_eq_left hex]
      obtain ⟨c, hc, rfl⟩ := hex
      have heq : (S.filter fun r => pack5 R 0 0 0 0 (T[r]).2.2 = pack5 R 0 0 0 0 c) =
          S.filter fun r => (T[r]).2.2 = c := by
        ext r; simp only [Finset.mem_filter]
        have htr : (T[r]).2.2 < q := (hbnd _ (List.getElem_mem _)).2.2
        rw [hpack_eq (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]; simp
      rw [heq]; exact hC c hc
    · rw [ite_eq_right hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hEq; exact hex ⟨(T[r]).2.2, (hbnd _ (List.getElem_mem _)).2.2, hEq⟩
  have hdumC : #{r ∈ Finset.univ \ S | pack5 R 0 2 0 0 (T[r]).2.2 = v} =
      ∑ c ∈ Finset.range q,
        if pack5 R 0 2 0 0 c = v then T.countP (fun t => t.2.2 == c) - 1 else 0 := by
    by_cases hex : ∃ c < q, pack5 R 0 2 0 0 c = v
    · obtain ⟨c, hc, rfl⟩ := hex
      rw [Finset.sum_eq_single c]
      · rw [ite_eq_left rfl, countP_eq_card_fin]
        have hfilter_eq :
            ((Finset.univ \ S).filter fun r => pack5 R 0 2 0 0 (T[r]).2.2 = pack5 R 0 2 0 0 c) =
            (Finset.univ.filter fun r : Fin T.length => (T[r]).2.2 = c) \
              (S.filter fun r => (T[r]).2.2 = c) := by
          ext r
          have htr : (T[r]).2.2 < q := (hbnd _ (List.getElem_mem _)).2.2
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [hpack_eq (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)]; tauto
        rw [hfilter_eq, Finset.card_sdiff_of_subset (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2)]
        have htot : #{r : Fin T.length | ((T[r]).2.2 == c) = true} =
            #{r : Fin T.length | (T[r]).2.2 = c} := by simp only [beq_iff_eq]
        rw [htot, hC c hc]
      · intro c' hc' hne
        rw [ite_eq_right]; intro heq
        have hc'lt := Finset.mem_range.mp hc'
        exact hne (pack5_inj (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) heq).2.2.2.2
      · intro hnot; exact absurd (Finset.mem_range.mpr hc) hnot
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ hEq =>
            hex ⟨(T[r]).2.2, (hbnd _ (List.getElem_mem _)).2.2, hEq⟩),
        Finset.sum_eq_zero fun c hc => ite_eq_right fun hEq =>
          hex ⟨c, Finset.mem_range.mp hc, hEq⟩]
  rw [ht1B, ht2C, hrealB, hdumB, hrealC, hdumC]
  omega

/-- Forward direction of `ThreeDimMatching → N3DM`: every positive 3DM instance maps into `N3DM`. -/
theorem mem_n3dm_of_mem_threeDimMatching {x : ThreeDimMatchingInstance}
    (hx : x ∈ ThreeDimMatching) : threeDimMatchingToN3DM x ∈ N3DM := by
  classical
  have hv : valid3DM x = true := valid3DM_of_mem hx
  set q := x.size
  set R := 3 * q + 6
  set T := x.triples
  obtain ⟨hbnd, S, hA, hB, hC⟩ := mem_threeDimMatching_iff.mp hx
  let triple1 (r : Fin T.length) : ℕ × ℕ × ℕ :=
    let t := T[r]
    if r ∈ S then
      (pack5 R 0 1 t.1 0 q, pack5 R 1 1 0 t.2.1 0, pack5 R 0 0 (q - t.1) (q - t.2.1) 0)
    else
      (pack5 R 0 0 t.1 0 q, pack5 R 1 0 0 t.2.1 0, pack5 R 0 2 (q - t.1) (q - t.2.1) 0)
  let triple2 (r : Fin T.length) : ℕ × ℕ × ℕ :=
    let t := T[r]
    if r ∈ S then
      (pack5 R 1 0 t.1 t.2.1 (q - t.2.2), pack5 R 0 0 0 0 t.2.2,
        pack5 R 0 2 (q - t.1) (q - t.2.1) 0)
    else
      (pack5 R 1 0 t.1 t.2.1 (q - t.2.2), pack5 R 0 2 0 0 t.2.2,
        pack5 R 0 0 (q - t.1) (q - t.2.1) 0)
  let L : List (ℕ × ℕ × ℕ) :=
    (List.finRange T.length).map triple1 ++ (List.finRange T.length).map triple2
  rw [mem_N3DM_iff_exists_triples, threeDimMatchingToN3DM_of_valid hv]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · exact forward_proj1 hbnd hA triple1 triple2
      (fun r => by dsimp only [triple1]; split_ifs <;> rfl)
      (fun r => by dsimp only [triple2]; split_ifs <;> rfl)
  · exact forward_proj2 hbnd hB hC triple1 triple2
      (fun r => by dsimp only [triple1]; split_ifs <;> rfl)
      (fun r => by dsimp only [triple2]; split_ifs <;> rfl)
  · rw [List.perm_iff_count]
    intro v
    simp only [L, List.map_append, List.map_map, List.count_append]
    rw [count_map_list, count_map_list, count_map_list, count_map_list]
    rw [countP_finRange, countP_finRange, countP_eq_card_fin, countP_eq_card_fin]
    have hsum1 :
        #{r : Fin T.length | (((fun x : ℕ × ℕ × ℕ => x.2.2) ∘ triple1) r == v) = true} +
        #{r : Fin T.length | (((fun x : ℕ × ℕ × ℕ => x.2.2) ∘ triple2) r == v) = true} =
        ∑ r : Fin T.length,
          ((if (triple1 r).2.2 = v then 1 else 0) + (if (triple2 r).2.2 = v then 1 else 0)) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_boole, Function.comp_apply]
    have hsum2 :
        #{r : Fin T.length | (pack5 R 0 0 (q - (T[r]).1) (q - (T[r]).2.1) 0 == v) = true} +
        #{r : Fin T.length | (pack5 R 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0 == v) = true} =
        ∑ r : Fin T.length,
          ((if pack5 R 0 0 (q - (T[r]).1) (q - (T[r]).2.1) 0 = v then 1 else 0) +
           (if pack5 R 0 2 (q - (T[r]).1) (q - (T[r]).2.1) 0 = v then 1 else 0)) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_boole]
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrS : r ∈ S <;> simp [triple1, triple2, hrS, Nat.add_comm]
  · intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp1
      have htr := hbnd _ (List.getElem_mem r.2)
      dsimp only [triple1]
      simp only [Fin.getElem_fin]
      split_ifs
      · rw [pack5_add3]; congr 1 <;> omega
      · rw [pack5_add3]; congr 1 <;> omega
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp2
      have htr := hbnd _ (List.getElem_mem r.2)
      dsimp only [triple2]
      simp only [Fin.getElem_fin]
      split_ifs
      · rw [pack5_add3]; congr 1 <;> omega
      · rw [pack5_add3]; congr 1 <;> omega

end Reduction

end Papers.arxiv_2603_06405
