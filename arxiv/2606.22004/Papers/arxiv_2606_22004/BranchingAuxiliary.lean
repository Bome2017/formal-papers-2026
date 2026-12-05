module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22004.RowExchangeAndBranching
public import Papers.arxiv_2606_22004.ExplicitF

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Auxiliary-Column Finite Branching Identity

This module establishes the purely finite `(N + k)`-column auxiliary extension of the Cauchy-type
branching rule for `F` and `G`: appending `k` auxiliary columns `r * zRt a` annihilates every
remainder stack `branchingFStack k M a m` (`stackPartition_branchingFStack_aux_eq_zero`), yielding
the exact finite identity `branching_rule_F_aux_exact`. When the spectral parameters `zRt` lie at
the poles `uRt j ^ 2 / r ^ 2`, all out-of-box terms `partitionF` vanish
(`partitionF_aux_eq_zero_of_outOfBox_at_poles`), recovering the closed `N`-column branching
identity `branching_rule_F_finite_at_poles` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22004.auxExtendU`, `Papers.arxiv_2606_22004.auxExtendUNat`:
  `(N + k)`-column auxiliary spectral vector extending `uRt` by `r * zRt a`.
* `Papers.arxiv_2606_22004.stackPartition_branchingFStack_aux_eq_zero`: exact vanishing of every
  branching remainder stack on the `(N + k)`-column auxiliary lattice.
* `Papers.arxiv_2606_22004.branching_rule_F_aux_exact`: exact finite `(N + k)`-column branching
  identity for `F` and `G`.
* `Papers.arxiv_2606_22004.partitionF_aux_eq_zero_of_outOfBox_at_poles`: vanishing of out-of-box
  `F` values at pole tuples `zRt a ^ 2 = uRt j ^ 2 / r ^ 2`.
* `Papers.arxiv_2606_22004.branching_rule_F_finite_at_poles`: closed finite `N`-column branching
  identity at pole tuples.

## Source correspondence

* `main.tex` (Section 3): auxiliary-column specialization of Proposition 3.2 and determinantal
  vanishing via Proposition 3.4.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section AuxiliaryExtension

variable {K : Type*} [Field K]

/-- Auxiliary `(N + k)`-column spectral vector appending `r * zRt a` (`a : Fin k`) to `uRt`. -/
def auxExtendU {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) : Fin (N + k) → K :=
  Fin.append uRt (fun a ↦ r * zRt a)

/-- Definitional equation for `auxExtendU`. -/
theorem auxExtendU_def {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) :
    auxExtendU uRt r zRt = Fin.append uRt (fun a ↦ r * zRt a) := by rfl

/-- Pointwise evaluation of `auxExtendU`. -/
theorem auxExtendU_apply {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K)
    (j : Fin (N + k)) :
    auxExtendU uRt r zRt j = Fin.append uRt (fun a ↦ r * zRt a) j := by rfl

/-- Evaluation of `auxExtendU` on the original `N` columns. -/
@[simp]
theorem auxExtendU_left {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) (j : Fin N) :
    auxExtendU uRt r zRt (Fin.castAdd k j) = uRt j := by
  rw [auxExtendU_apply, Fin.append_left]

/-- Evaluation of `auxExtendU` on the `k` auxiliary columns. -/
@[simp]
theorem auxExtendU_right {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) (a : Fin k) :
    auxExtendU uRt r zRt (Fin.natAdd N a) = r * zRt a := by
  rw [auxExtendU_apply, Fin.append_right]

/-- Every entry of `auxExtendU` is nonzero when `r`, `uRt`, and `zRt` are nonzero. -/
theorem auxExtendU_ne_zero {N k : ℕ} {uRt : Fin N → K} {r : K} {zRt : Fin k → K}
    (hr0 : r ≠ 0) (hu : ∀ j : Fin N, uRt j ≠ 0) (hz : ∀ a : Fin k, zRt a ≠ 0)
    (j : Fin (N + k)) : auxExtendU uRt r zRt j ≠ 0 := by
  rw [auxExtendU_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun a ↦ ?_) j
  · simpa using hu i
  · simpa using mul_ne_zero hr0 (hz a)

/-- `1`-indexed `ℕ → K` extension of `auxExtendU uRt r zRt`, padded by `1` outside `1..N+k`. -/
def auxExtendUNat {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) (n : ℕ) : K :=
  if h : 1 ≤ n ∧ n ≤ N + k then auxExtendU uRt r zRt ⟨n - 1, by omega⟩ else 1

/-- Definitional equation for `auxExtendUNat`. -/
theorem auxExtendUNat_def {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) :
    auxExtendUNat uRt r zRt = fun n ↦
      if h : 1 ≤ n ∧ n ≤ N + k then auxExtendU uRt r zRt ⟨n - 1, by omega⟩ else 1 := by rfl

/-- Pointwise evaluation of `auxExtendUNat`. -/
theorem auxExtendUNat_apply {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) (n : ℕ) :
    auxExtendUNat uRt r zRt n =
      if h : 1 ≤ n ∧ n ≤ N + k then auxExtendU uRt r zRt ⟨n - 1, by omega⟩ else 1 := by rfl

/-- On `1`-based indices `j.1 + 1` (`j : Fin (N + k)`), `auxExtendUNat` agrees with
`auxExtendU`. -/
@[simp]
theorem auxExtendUNat_succ_eq {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K)
    (j : Fin (N + k)) : auxExtendUNat uRt r zRt (j.1 + 1) = auxExtendU uRt r zRt j := by
  rw [auxExtendUNat_apply, dite_eq_left ⟨Nat.succ_pos j.1, j.isLt⟩]
  congr 1

/-- On the first `N` columns (`1`-indexed), `auxExtendUNat` agrees with `uRt`. -/
@[simp]
theorem auxExtendUNat_left {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) (j : Fin N) :
    auxExtendUNat uRt r zRt (j.1 + 1) = uRt j := by
  have h : (Fin.castAdd k j : Fin (N + k)).1 + 1 = j.1 + 1 := rfl
  rw [← h, auxExtendUNat_succ_eq, auxExtendU_left]

/-- On the `k` auxiliary columns (`1`-indexed), `auxExtendUNat` equals `r * zRt a`. -/
@[simp]
theorem auxExtendUNat_right {N k : ℕ} (uRt : Fin N → K) (r : K) (zRt : Fin k → K) (a : Fin k) :
    auxExtendUNat uRt r zRt (N + a.1 + 1) = r * zRt a := by
  have h : (Fin.natAdd N a : Fin (N + k)).1 + 1 = N + a.1 + 1 := rfl
  rw [← h, auxExtendUNat_succ_eq, auxExtendU_right]

/-- Every value of `auxExtendUNat` is nonzero when `r`, `uRt`, and `zRt` are nonzero. -/
theorem auxExtendUNat_ne_zero {N k : ℕ} {uRt : Fin N → K} {r : K} {zRt : Fin k → K}
    (hr0 : r ≠ 0) (hu : ∀ j : Fin N, uRt j ≠ 0) (hz : ∀ a : Fin k, zRt a ≠ 0) (n : ℕ) :
    auxExtendUNat uRt r zRt n ≠ 0 := by
  rw [auxExtendUNat_apply]
  split_ifs with h
  · exact auxExtendU_ne_zero hr0 hu hz ⟨n - 1, by omega⟩
  · exact one_ne_zero

end AuxiliaryExtension

section RemainderVanishing

variable {K : Type*} [Field K]

private lemma vertexEntry_lPrime_empty_eq_zero {r α u z : K} (hz : z ≠ 0) (hu : u = r * z) :
    vertexEntry (lPrimeMatrix r α (u / z)) false false false false = 0 := by
  rw [vertexEntry_lPrimeMatrix_empty, weightW1_apply, hu, mul_div_cancel_right₀ r hz, sub_self,
    mul_zero, zero_div, zero_div]

private lemma rowTransfer_right_false_eq {N' : ℕ}
    (M : Fin N' → Matrix (Bool × Bool) (Bool × Bool) K)
    (hM : ∀ j, IsParticleConserving (M j)) (B : ℕ) (hB : B ≤ N')
    (lBC : Bool) (bot top : Fin N' → Bool)
    (htop : ∀ j : Fin N', B ≤ j.1 → top j = false) :
    rowTransfer N' M lBC false bot top =
      if ∀ j : Fin N', B ≤ j.1 → bot j = false then
        rowTransfer B (fun j ↦ M ⟨j.1, by omega⟩) lBC false
            (fun j ↦ bot ⟨j.1, by omega⟩) (fun j ↦ top ⟨j.1, by omega⟩) *
          ∏ j : Fin (N' - B), vertexEntry (M ⟨B + j.1, by omega⟩) false false false false
      else 0 := by
  have hadd : B + (N' - B) = N' := Nat.add_sub_of_le hB
  rw [rowTransfer_cast hadd.symm M (fun j ↦ M (Fin.cast hadd j)) lBC false bot top
    (fun j ↦ bot (Fin.cast hadd j)) (fun j ↦ top (Fin.cast hadd j))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp), rowTransfer_add]
  have htt : (fun j : Fin (N' - B) ↦ top (Fin.cast hadd (Fin.natAdd B j))) = fun _ ↦ false :=
    funext fun j ↦ htop (Fin.cast hadd (Fin.natAdd B j)) (by simp)
  rw [htt]
  have hzr := fun x ↦ rowTransfer_zero_right false (N' - B)
    (fun j ↦ M (Fin.cast hadd (Fin.natAdd B j)))
    (fun j ↦ hM (Fin.cast hadd (Fin.natAdd B j))) x
    (fun j ↦ bot (Fin.cast hadd (Fin.natAdd B j)))
  simp only [Bool.false_eq_true, ↓reduceIte] at hzr
  simp_rw [hzr, Fintype.sum_bool]
  simp only [Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, zero_add, true_and]
  have hiff : ((fun j : Fin (N' - B) ↦ bot (Fin.cast hadd (Fin.natAdd B j))) = fun _ ↦ false) ↔
      (∀ j : Fin N', B ≤ j.1 → bot j = false) := by
    constructor
    · intro h j hj
      have hj' := congrFun h ⟨j.1 - B, by omega⟩
      have hj_eq : Fin.cast hadd (Fin.natAdd B ⟨j.1 - B, by omega⟩) = j :=
        Fin.ext (by simp; omega)
      rwa [hj_eq] at hj'
    · intro h; exact funext fun j ↦ h _ (by simp)
  split_ifs with h1 h2 h2
  · congr 1
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

private lemma rowTransfer_bot_false_of_right_false {N' : ℕ}
    (M : Fin N' → Matrix (Bool × Bool) (Bool × Bool) K)
    (hM : ∀ j, IsParticleConserving (M j)) (B : ℕ) (hB : B ≤ N')
    (lBC : Bool) (bot top : Fin N' → Bool)
    (htop : ∀ j : Fin N', B ≤ j.1 → top j = false)
    (hne : rowTransfer N' M lBC false bot top ≠ 0) :
    ∀ j : Fin N', B ≤ j.1 → bot j = false := by
  by_contra h
  rw [rowTransfer_right_false_eq M hM B hB lBC bot top htop,
    ite_eq_right_iff.mpr (fun hb ↦ absurd hb h)] at hne
  exact hne rfl

private lemma rowTransfer_lPrime_eq_zero_of_right_false_zero_w1 {N' : ℕ} {r α z : K}
    (uRt : Fin N' → K) (B : ℕ) (hB : B < N') (hz : z ≠ 0) (huB : uRt ⟨B, hB⟩ = r * z)
    (lBC : Bool) (bot top : Fin N' → Bool)
    (htop : ∀ j : Fin N', B ≤ j.1 → top j = false) :
    rowTransfer N' (fun j ↦ lPrimeMatrix r α (uRt j / z)) lBC false bot top = 0 := by
  rw [rowTransfer_right_false_eq (fun j ↦ lPrimeMatrix r α (uRt j / z))
    (fun _ ↦ isParticleConserving_lPrimeMatrix r α _) B (Nat.le_of_lt hB) lBC bot top htop]
  split_ifs with hbot
  · have h0 : vertexEntry (lPrimeMatrix r α (uRt ⟨B + 0, by omega⟩ / z))
        false false false false = 0 := by
      simpa using vertexEntry_lPrime_empty_eq_zero (α := α) hz huB
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (N' - B))) h0, mul_zero]
  · rfl

private lemma rowTransfer_lPrime_bot_false_of_zero_w1 {N' : ℕ} {r α z : K}
    (uRt : Fin N' → K) (B : ℕ) (hB : B < N') (hz : z ≠ 0) (huB : uRt ⟨B, hB⟩ = r * z)
    (lBC : Bool) (bot top : Fin N' → Bool)
    (htop : ∀ j : Fin N', B ≤ j.1 → top j = false)
    (hne : rowTransfer N' (fun j ↦ lPrimeMatrix r α (uRt j / z)) lBC true bot top ≠ 0) :
    ∀ j : Fin N', B + 1 ≤ j.1 → bot j = false := by
  rw [rowTransfer_def] at hne
  obtain ⟨h, _, hif⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hif with hbc
  · have hfac : ∀ j : Fin N', vertexEntry (lPrimeMatrix r α (uRt j / z))
        (h j.castSucc) (bot j) (h j.succ) (top j) ≠ 0 :=
      fun j ↦ Finset.prod_ne_zero_iff.mp hif j (Finset.mem_univ j)
    have hB1 : h ⟨B + 1, by omega⟩ = true := by
      rcases hr : h ⟨B + 1, by omega⟩ with _ | _
      · exfalso
        have hfB := hfac ⟨B, hB⟩
        have hcons := lPrimeMatrix_particle_conservation hfB
        have htopB : top ⟨B, hB⟩ = false := htop ⟨B, hB⟩ le_rfl
        have hsucc : h (⟨B, hB⟩ : Fin N').succ = false := hr
        rw [htopB, hsucc] at hcons hfB
        have hboth : h (⟨B, hB⟩ : Fin N').castSucc = false ∧ bot ⟨B, hB⟩ = false := by
          simpa using hcons
        rw [hboth.1, hboth.2, vertexEntry_lPrime_empty_eq_zero hz huB] at hfB
        exact hfB rfl
      · rfl
    have htrue : ∀ t : ℕ, B + 1 ≤ t → ∀ ht : t < N' + 1, h ⟨t, ht⟩ = true := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
          intro hm
          rcases Nat.eq_or_lt_of_le ht with heq | hlt
          · exact (congrArg h (Fin.ext heq.symm)).trans hB1
          · have hf := hfac ⟨m, by omega⟩
            have hcons := lPrimeMatrix_particle_conservation hf
            have hleft : h (⟨m, by omega⟩ : Fin N').castSucc = true :=
              ih (by omega) (by omega)
            have htopm : top ⟨m, by omega⟩ = false := htop ⟨m, by omega⟩ (by simp; omega)
            rw [hleft, htopm] at hcons
            rcases hr' : h ⟨m + 1, hm⟩ with _ | _
            · have hr'' : h (⟨m, by omega⟩ : Fin N').succ = false := hr'
              rw [hr''] at hcons
              cases hb : bot ⟨m, by omega⟩ <;> simp [hb] at hcons
            · rfl
    intro j hj
    have hf := hfac j
    have hcons := lPrimeMatrix_particle_conservation hf
    have hleft : h j.castSucc = true := htrue j.1 hj (by omega)
    have htopj : top j = false := htop j (by omega)
    rw [hleft, htopj] at hcons
    cases hb : bot j <;> cases hr' : h j.succ <;> simp [hb, hr'] at hcons ⊢
  · exact absurd rfl hif

private lemma list_getElem_append_eq' {α γ : Type*} (f : α → γ) (xs ys : List α)
    (i : Fin (xs ++ ys).length) :
    f (xs ++ ys)[i.1] = Fin.append (fun a : Fin xs.length ↦ f xs[a.1])
      (fun b : Fin ys.length ↦ f ys[b.1]) (Fin.cast List.length_append i) := by
  by_cases hi : i.1 < xs.length
  · have hcast : Fin.cast List.length_append i = Fin.castAdd ys.length ⟨i.1, hi⟩ := rfl
    rw [hcast, Fin.append_left, List.getElem_append_left hi]
  · have hlt : i.1 - xs.length < ys.length := by
      have := Nat.lt_of_lt_of_eq i.isLt List.length_append; omega
    have hcast : Fin.cast List.length_append i =
        Fin.natAdd xs.length ⟨i.1 - xs.length, hlt⟩ := Fin.ext (by simp; omega)
    rw [hcast, Fin.append_right, List.getElem_append_right (Nat.le_of_not_lt hi)]

private lemma stackPartition_append' (r α : K) {k M N' : ℕ}
    (uN : Fin N' → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (xs ys : List ((Fin k ⊕ Fin M) × Bool × Bool)) (botBC topBC : Fin N' → Bool) :
    stackPartition r α uN zRt vRt (xs ++ ys) botBC topBC =
      ∑ mid : Fin N' → Bool,
        stackPartition r α uN zRt vRt xs mid topBC *
          stackPartition r α uN zRt vRt ys botBC mid := by
  simp only [stackPartition_def]
  rw [rectPartition_cast List.length_append _ _ _ _ _ _
    (fun i ↦ list_getElem_append_eq' (fun e j ↦ rowSpecVerts r α uN zRt vRt e.1 j) xs ys i)
    (fun i ↦ list_getElem_append_eq' (fun e ↦ e.2.1) xs ys i)
    (fun i ↦ list_getElem_append_eq' (fun e ↦ e.2.2) xs ys i)
    botBC topBC, rectPartition_add]

private lemma stackPartition_singleton' (r α : K) {k M N' : ℕ}
    (uN : Fin N' → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (e : (Fin k ⊕ Fin M) × Bool × Bool) (botBC topBC : Fin N' → Bool) :
    stackPartition r α uN zRt vRt [e] botBC topBC =
      rowTransfer N' (rowSpecVerts r α uN zRt vRt e.1) e.2.1 e.2.2 botBC topBC := by
  simp only [stackPartition_def, List.length_singleton, rectPartition_one]; rfl

private lemma isParticleConserving_rowSpecVerts (r α : K) {k M N' : ℕ}
    (uN : Fin N' → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (tag : Fin k ⊕ Fin M) (j : Fin N') :
    IsParticleConserving (rowSpecVerts r α uN zRt vRt tag j) := by
  rw [rowSpecVerts_def]
  cases tag with
  | inl a => exact isParticleConserving_lPrimeMatrix r α _
  | inr m => exact isParticleConserving_lMatrix r α _

private lemma stackPartition_pre1_bot_false {r α : K} {k M N : ℕ}
    (uRt : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hz : ∀ i : Fin k, zRt i ≠ 0) :
    ∀ t : ℕ, t ≤ k → ∀ bot : Fin (N + k) → Bool,
      stackPartition r α (auxExtendU uRt r zRt) zRt vRt
          (((List.finRange k).take t).map (fun i ↦ (Sum.inl i, false, true)))
          bot (fun _ ↦ false) ≠ 0 →
        ∀ j : Fin (N + k), N + t ≤ j.1 → bot j = false := by
  intro t ht
  induction t with
  | zero =>
      intro bot hne j _
      simp only [List.take_zero, List.map_nil, stackPartition_def, List.length_nil,
        rectPartition_zero] at hne
      split_ifs at hne with hb
      · exact congrFun hb j
      · exact absurd rfl hne
  | succ t ih =>
      intro bot hne
      have htk : t < k := by omega
      have htake : ((List.finRange k).take (t + 1)).map
          (fun i : Fin k ↦ ((Sum.inl i : Fin k ⊕ Fin M), false, true)) =
          ((List.finRange k).take t).map (fun i ↦ (Sum.inl i, false, true)) ++
            [(Sum.inl ⟨t, htk⟩, false, true)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [htk]), Option.toList_some,
          List.map_append, List.map_singleton, List.getElem_finRange]
        rfl
      rw [htake, stackPartition_append'] at hne
      obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hmid_false := ih (Nat.le_of_lt htk) mid (mul_ne_zero_iff.mp hmid).1
      have hrow : rowTransfer (N + k)
          (fun j ↦ lPrimeMatrix r α (auxExtendU uRt r zRt j / zRt ⟨t, htk⟩))
          false true bot mid ≠ 0 := by
        simpa [stackPartition_singleton', rowSpecVerts_def] using (mul_ne_zero_iff.mp hmid).2
      have huB : auxExtendU uRt r zRt ⟨N + t, by omega⟩ = r * zRt ⟨t, htk⟩ :=
        auxExtendU_right uRt r zRt ⟨t, htk⟩
      exact rowTransfer_lPrime_bot_false_of_zero_w1 (auxExtendU uRt r zRt) (N + t) (by omega)
        (hz ⟨t, htk⟩) huB false bot mid hmid_false hrow

private lemma stackPartition_rightFalse_list_bot_false {r α : K} {k M N' : ℕ}
    (uN : Fin N' → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (B : ℕ) (hB : B ≤ N') (ys : List ((Fin k ⊕ Fin M) × Bool × Bool))
    (hys : ∀ e ∈ ys, e.2.2 = false) :
    ∀ bot top : Fin N' → Bool, (∀ j : Fin N', B ≤ j.1 → top j = false) →
      stackPartition r α uN zRt vRt ys bot top ≠ 0 →
        ∀ j : Fin N', B ≤ j.1 → bot j = false := by
  induction ys with
  | nil =>
      intro bot top htop hne j hj
      simp only [stackPartition_def, List.length_nil, rectPartition_zero] at hne
      split_ifs at hne with hb
      · rw [hb]; exact htop j hj
      · exact absurd rfl hne
  | cons e ys' ih =>
      intro bot top htop hne
      have hcons : e :: ys' = [e] ++ ys' := rfl
      rw [hcons, stackPartition_append'] at hne
      obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have he : e.2.2 = false := hys e (List.mem_cons_self ..)
      have hrow : rowTransfer N' (rowSpecVerts r α uN zRt vRt e.1) e.2.1 false mid top ≠ 0 := by
        rw [← he, ← stackPartition_singleton']; exact (mul_ne_zero_iff.mp hmid).1
      have hmid_false := rowTransfer_bot_false_of_right_false _
        (fun j ↦ isParticleConserving_rowSpecVerts r α uN zRt vRt e.1 j) B hB
        e.2.1 mid top htop hrow
      exact ih (fun e' he' ↦ hys e' (List.mem_cons_of_mem e he')) bot mid hmid_false
        (mul_ne_zero_iff.mp hmid).2

/-- On the `(N + k)`-column auxiliary lattice `auxExtendU uRt r zRt`, every remainder stack
`branchingFStack k M a m` in the finite Cauchy branching rule vanishes identically. -/
theorem stackPartition_branchingFStack_aux_eq_zero
    {r α : K} {k M N : ℕ} (uRt : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hz : ∀ i : Fin k, zRt i ≠ 0) (a : Fin k) (m : Fin M) (botBC : Fin (N + k) → Bool) :
    stackPartition r α (auxExtendU uRt r zRt) zRt vRt
      (branchingFStack k M a m) botBC (fun _ ↦ false) = 0 := by
  let pre₁ : List ((Fin k ⊕ Fin M) × Bool × Bool) :=
    ((List.finRange k).take a.1).map (fun i ↦ (Sum.inl i, false, true))
  let pre₂ : List ((Fin k ⊕ Fin M) × Bool × Bool) :=
    ((List.finRange M).take m.1).map (fun j ↦ (Sum.inr j, false, false))
  let post : List ((Fin k ⊕ Fin M) × Bool × Bool) :=
    [(Sum.inr m, false, true)] ++
      ((List.finRange M).drop (m.1 + 1)).map (fun j ↦ (Sum.inr j, false, false)) ++
      ((List.finRange k).drop (a.1 + 1)).map (fun i ↦ (Sum.inl i, false, true))
  have hsplit : branchingFStack k M a m =
      ((pre₁ ++ pre₂) ++ [(Sum.inl a, false, false)]) ++ post := by
    rw [branchingFStack_def]
    simp [pre₁, pre₂, post, List.append_assoc]
  rw [hsplit, stackPartition_append']
  refine Finset.sum_eq_zero fun mid₃ _ ↦ ?_
  have hzero : stackPartition r α (auxExtendU uRt r zRt) zRt vRt
      ((pre₁ ++ pre₂) ++ [(Sum.inl a, false, false)]) mid₃ (fun _ ↦ false) = 0 := by
    rw [stackPartition_append']
    refine Finset.sum_eq_zero fun mid₂ _ ↦ ?_
    by_cases h12 : stackPartition r α (auxExtendU uRt r zRt) zRt vRt
        (pre₁ ++ pre₂) mid₂ (fun _ ↦ false) = 0
    · rw [h12, zero_mul]
    · rw [stackPartition_append'] at h12
      obtain ⟨mid₁, _, hmid₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h12
      have hm1 : ∀ j : Fin (N + k), N + a.1 ≤ j.1 → mid₁ j = false :=
        stackPartition_pre1_bot_false uRt zRt vRt hz a.1 (Nat.le_of_lt a.isLt) mid₁
          (mul_ne_zero_iff.mp hmid₁).1
      have hpre₂_r : ∀ e ∈ pre₂, e.2.2 = false := by
        intro e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; rfl
      have hm2 : ∀ j : Fin (N + k), N + a.1 ≤ j.1 → mid₂ j = false :=
        stackPartition_rightFalse_list_bot_false (auxExtendU uRt r zRt) zRt vRt
          (N + a.1) (by omega) pre₂ hpre₂_r mid₂ mid₁ hm1 (mul_ne_zero_iff.mp hmid₁).2
      have hsing : stackPartition r α (auxExtendU uRt r zRt) zRt vRt
          [(Sum.inl a, false, false)] mid₃ mid₂ = 0 := by
        rw [stackPartition_singleton', rowSpecVerts_def]
        exact rowTransfer_lPrime_eq_zero_of_right_false_zero_w1 (auxExtendU uRt r zRt)
          (N + a.1) (by omega) (hz a) (auxExtendU_right uRt r zRt a) false mid₃ mid₂ hm2
      rw [hsing, mul_zero]
  rw [hzero, zero_mul]

end RemainderVanishing

section BranchingAuxAndPoles

variable {K : Type*} [Field K]

/-- Exact finite `(N + k)`-column branching rule for `F` and `G` on the auxiliary lattice
`auxExtendU uRt r zRt`, where all remainder stacks vanish identically. -/
theorem branching_rule_F_aux_exact
    {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N : ℕ} (uRt : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hu : ∀ j : Fin N, uRt j ≠ 0) (hz : ∀ a : Fin k, zRt a ≠ 0) (hv : ∀ m : Fin M, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j m, (uRt j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (y : Fin k → ℕ) (hy : IsBoundedPos N y) :
    (∑ w ∈ boundedPosFinset k (N + k),
      partitionF r α (auxExtendUNat uRt r zRt) zRt w *
        partitionG r α (auxExtendU uRt r zRt) vRt w y) =
      (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        partitionFFinite r α uRt zRt y := by
  have hu' : ∀ j, j < N + k → auxExtendUNat uRt r zRt (j + 1) ≠ 0 :=
    fun j _ ↦ auxExtendUNat_ne_zero hr0 hu hz (j + 1)
  have huv' : ∀ j, j < N + k → ∀ m : Fin M,
      (auxExtendUNat uRt r zRt (j + 1) / vRt m) ^ 2 - r ^ 2 ≠ 0 := by
    intro j hj m
    by_cases hjN : j < N
    · have hleft := auxExtendUNat_left uRt r zRt ⟨j, hjN⟩
      simpa [hleft] using huv ⟨j, hjN⟩ m
    · let a : Fin k := ⟨j - N, by omega⟩
      have hidx : j + 1 = N + a.1 + 1 := by dsimp [a]; omega
      rw [hidx, auxExtendUNat_right uRt r zRt a]
      have hfac : (r * zRt a / vRt m) ^ 2 - r ^ 2 =
          r ^ 2 * (zRt a / vRt m) ^ 2 * (1 - (vRt m / zRt a) ^ 2) := by
        field_simp [hv m, hz a]
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr0)
        (pow_ne_zero 2 (div_ne_zero (hz a) (hv m)))) (hvz m a)
  have hfin := branching_rule_F_finite hr1 hr0 hα (Nat.le_add_right N k)
    (auxExtendUNat uRt r zRt) zRt vRt hu' hz hv hvz huv' y hy
  have hu_eq : (fun j : Fin (N + k) ↦ auxExtendUNat uRt r zRt (j.1 + 1)) =
      auxExtendU uRt r zRt := funext (auxExtendUNat_succ_eq uRt r zRt)
  rw [hu_eq] at hfin
  have hrem : (∑ a : Fin k, ∑ m : Fin M,
      (∏ a' : Fin k, if a.1 < a'.1 then
          ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
        (∏ m' : Fin M, if m'.1 ≤ m.1 then
            couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
        (vRt m / zRt a) *
        stackPartition r α (auxExtendU uRt r zRt) zRt vRt
          (branchingFStack k M a m) (posIndicator (N + k) y) (fun _ ↦ false)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    rw [stackPartition_branchingFStack_aux_eq_zero uRt zRt vRt hz a m, mul_zero]
  have hFy : partitionF r α (auxExtendUNat uRt r zRt) zRt y =
      partitionFFinite r α uRt zRt y := by
    have hsup : Finset.univ.sup y ≤ N :=
      Finset.sup_le fun i _ ↦ ((isBoundedPos_iff N y).mp hy).2 i
    rw [← partitionF_eq_partitionFFinite_of_le r α (auxExtendUNat uRt r zRt) zRt y hsup]
    congr 1; exact funext (auxExtendUNat_left uRt r zRt)
  rw [hfin, hrem, sub_zero, hFy]

/-- At any pole tuple `zRt a ^ 2 = uRt j ^ 2 / r ^ 2` (`j : Fin N`), the auxiliary partition
function `partitionF` vanishes whenever a particle position exceeds `N`. -/
theorem partitionF_aux_eq_zero_of_outOfBox_at_poles
    {k N : ℕ} {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {uRt : Fin N → K} (hu : ∀ j : Fin N, uRt j ≠ 0)
    {zRt : Fin k → K} (hz : ∀ a : Fin k, zRt a ≠ 0)
    (hz_inj : Function.Injective (fun a ↦ zRt a ^ 2))
    (hpoles : ∀ a : Fin k, ∃ j : Fin N, zRt a ^ 2 = uRt j ^ 2 / r ^ 2)
    {w : Fin k → ℕ} (hw : IsStrictPos w) (hout : ∃ i : Fin k, N < w i) :
    partitionF r α (auxExtendUNat uRt r zRt) zRt w = 0 := by
  rw [partitionF_eq_formulaFDet hr1 hr0 hα
    (fun n _ ↦ auxExtendUNat_ne_zero hr0 hu hz n) hz hz_inj hw, formulaFDet_def]
  obtain ⟨i, hi⟩ := hout
  have hrow : ∀ a : Fin k, (Matrix.of fun b c : Fin k ↦
      (zRt c ^ 2) ^ (k - 1 - b.1) *
        phiF r α (auxExtendUNat uRt r zRt) (zRt c) (w b)) i a = 0 := by
    intro a
    obtain ⟨j, hj⟩ := hpoles a
    have hmem : j.1 + 1 ∈ Finset.Ico 1 (w i) :=
      Finset.mem_Ico.mpr ⟨Nat.succ_pos j.1, lt_of_le_of_lt j.isLt hi⟩
    have hfac0 : (auxExtendUNat uRt r zRt (j.1 + 1) ^ 2 - r ^ 2 * zRt a ^ 2) /
        (auxExtendUNat uRt r zRt (j.1 + 1) ^ 2 * (1 - r ^ 2)) = 0 := by
      rw [auxExtendUNat_left uRt r zRt j, hj,
        mul_div_cancel₀ _ (pow_ne_zero 2 hr0), sub_self, zero_div]
    have hphi0 : phiF r α (auxExtendUNat uRt r zRt) (zRt a) (w i) = 0 := by
      rw [phiF_def, Finset.prod_eq_zero hmem hfac0, mul_zero]
    simp [hphi0]
  rw [Matrix.det_eq_zero_of_row_eq_zero i hrow, mul_zero]

/-- Closed finite `N`-column branching identity for `partitionFFinite` and `partitionG` at any
pole tuple `zRt a ^ 2 = uRt j ^ 2 / r ^ 2` with distinct `zRt a ^ 2`. -/
theorem branching_rule_F_finite_at_poles
    {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N : ℕ} (uRt : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hu : ∀ j : Fin N, uRt j ≠ 0) (hz : ∀ a : Fin k, zRt a ≠ 0) (hv : ∀ m : Fin M, vRt m ≠ 0)
    (hz_inj : Function.Injective (fun a ↦ zRt a ^ 2))
    (hpoles : ∀ a : Fin k, ∃ j : Fin N, zRt a ^ 2 = uRt j ^ 2 / r ^ 2)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j m, (uRt j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (y : Fin k → ℕ) (hy : IsBoundedPos N y) :
    (∑ w ∈ boundedPosFinset k N,
      partitionFFinite r α uRt zRt w * partitionG r α uRt vRt w y) =
      (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        partitionFFinite r α uRt zRt y := by
  rw [← branching_rule_F_aux_exact hr1 hr0 hα uRt zRt vRt hu hz hv hvz huv y hy]
  have hsub : boundedPosFinset k N ⊆ boundedPosFinset k (N + k) := by
    intro w hw
    rw [mem_boundedPosFinset, isBoundedPos_iff] at hw ⊢
    exact ⟨hw.1, fun i ↦ (hw.2 i).trans (Nat.le_add_right N k)⟩
  have hsplit :
      (∑ w ∈ boundedPosFinset k (N + k),
        partitionF r α (auxExtendUNat uRt r zRt) zRt w *
          partitionG r α (auxExtendU uRt r zRt) vRt w y) =
      ∑ w ∈ boundedPosFinset k N,
        partitionF r α (auxExtendUNat uRt r zRt) zRt w *
          partitionG r α (auxExtendU uRt r zRt) vRt w y := by
    refine (Finset.sum_subset hsub fun w hw hnot ↦ ?_).symm
    rw [mem_boundedPosFinset, isBoundedPos_iff] at hw hnot
    have hout : ∃ i : Fin k, N < w i := by
      have hnb : ¬ ∀ i : Fin k, w i ≤ N := fun h ↦ hnot ⟨hw.1, h⟩
      push Not at hnb
      exact hnb
    rw [partitionF_aux_eq_zero_of_outOfBox_at_poles hr1 hr0 hα hu hz hz_inj hpoles
      ((isStrictPos_iff w).mpr hw.1) hout, zero_mul]
  rw [hsplit]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := (isBoundedPos_iff N w).mp ((mem_boundedPosFinset k N w).mp hw)
  have hy' := (isBoundedPos_iff N y).mp hy
  have hF : partitionFFinite r α uRt zRt w =
      partitionF r α (auxExtendUNat uRt r zRt) zRt w := by
    have hsup : Finset.univ.sup w ≤ N := Finset.sup_le fun i _ ↦ hw'.2 i
    rw [← partitionF_eq_partitionFFinite_of_le r α (auxExtendUNat uRt r zRt) zRt w hsup]
    congr 1; exact (funext (auxExtendUNat_left uRt r zRt)).symm
  have hG : partitionG r α uRt vRt w y = partitionG r α (auxExtendU uRt r zRt) vRt w y := by
    rw [auxExtendU_def, partitionG_right_extend r α uRt (fun a ↦ r * zRt a) vRt w y
      (fun i ↦ ⟨hw'.1.1 i, hw'.2 i⟩) (fun i ↦ ⟨hy'.1.1 i, hy'.2 i⟩)]
  rw [hF, hG]

end BranchingAuxAndPoles

end Papers.arxiv_2606_22004

end
