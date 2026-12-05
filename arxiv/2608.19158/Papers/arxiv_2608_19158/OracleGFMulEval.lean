module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OracleGFMul

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Classical Evaluation Soundness of `gfMulLayers`

This module proves `classicalRun_gfMulLayers`, establishing that running
`gfMulLayers (3 ^ s) aBase bBase outBase ancBase` on clean output and ancilla banks computes
`Cslib.reduceTrinomialCode s (Cslib.clmul a b)` into `[outBase, outBase + 2 * 3 ^ s)` while
preserving every wire outside `out ∪ anc`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2608_19158.classicalRun_gfMulLayers`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString

namespace Papers.arxiv_2608_19158

/-! ### Part 3: Classical Evaluation Soundness of `gfMulLayers` -/

private lemma readBit_classicalRun_eq_of_target_ne {m : ℕ} {gs : List GateCode} {q : ℕ}
    (hne : ∀ g ∈ gs, g.2.1 ≠ q) (x : Fin m → Bool) :
    readBit (GateCode.classicalRun gs x) q = readBit x q := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [GateCode.classicalRun_cons, ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg')]
    rw [GateCode.readBit_classicalStep]
    have hg : g.2.1 ≠ q := hne g (List.mem_cons_self ..)
    have hq : ¬(q = g.target ∧ g.target < m) := fun h ↦ hg h.1.symm
    rw [decide_eq_false hq, Bool.false_and, Bool.xor_false]

/-- **Exact algebraic soundness of `gfMulLayers`**: on clean output and ancilla banks (with `a`
and `b` allowed to overlap or coincide), running `gfMulLayers (3 ^ s) aBase bBase outBase ancBase`
computes `reduceTrinomialCode s (clmul (readNat x aBase (2 * 3 ^ s)) (readNat x bBase (2 * 3 ^ s)))`
into `[outBase, outBase + 2 * 3 ^ s)` and preserves every wire outside `out ∪ anc`. -/
theorem classicalRun_gfMulLayers {m s aBase bBase outBase ancBase : ℕ}
    (ha_lt : aBase + 2 * 3 ^ s ≤ m) (hb_lt : bBase + 2 * 3 ^ s ≤ m)
    (hout_lt : outBase + 2 * 3 ^ s ≤ m) (hanc_lt : ancBase + gfMulAncSize (3 ^ s) ≤ m)
    (ha_anc : aBase + 2 * 3 ^ s ≤ ancBase ∨ ancBase + gfMulAncSize (3 ^ s) ≤ aBase)
    (hb_anc : bBase + 2 * 3 ^ s ≤ ancBase ∨ ancBase + gfMulAncSize (3 ^ s) ≤ bBase)
    (hout_anc : outBase + 2 * 3 ^ s ≤ ancBase ∨ ancBase + gfMulAncSize (3 ^ s) ≤ outBase)
    {x : Fin m → Bool}
    (hclean_out : ∀ q, outBase ≤ q → q < outBase + 2 * 3 ^ s → readBit x q = false)
    (hclean_anc : ∀ q, ancBase ≤ q → q < ancBase + gfMulAncSize (3 ^ s) → readBit x q = false) :
    let xF := GateCode.classicalRun (gfMulLayers (3 ^ s) aBase bBase outBase ancBase).flatten x
    readNat xF outBase (2 * 3 ^ s) =
      reduceTrinomialCode s (clmul (readNat x aBase (2 * 3 ^ s)) (readNat x bBase (2 * 3 ^ s))) ∧
    ∀ q, (q < outBase ∨ outBase + 2 * 3 ^ s ≤ q) →
      (q < ancBase ∨ ancBase + gfMulAncSize (3 ^ s) ≤ q) →
      readBit xF q = readBit x q := by
  intro xF
  set r := 3 ^ s
  have hr : 1 ≤ r := Nat.one_le_pow s 3 (by norm_num)
  set D := 2 * r
  set L := Nat.clog 2 (max D 1)
  set cap := 2 * max D 1 + 2
  set P := cappedPow2 cap L
  set xorSz := max L 1 * P
  set xorD := if L = 0 then 1 else 2 * L
  have hcap : 2 ^ L ≤ cap := two_pow_clog_le_two_mul_add_two (max D 1)
  have hP : P = 2 ^ L := by dsimp only [P]; rw [cappedPow2_eq, min_eq_right hcap]
  have hDP : D ≤ P := by
    rw [hP]; exact le_trans (le_max_left D 1) (Nat.le_pow_clog one_lt_two (max D 1))
  have hP1 : 1 ≤ P := by omega
  have hDpos : 0 < D := by omega
  have h2DP : 2 * D * P = 2 * (D * P) := by ring
  have h4DP : 4 * D * P = 4 * (D * P) := by ring
  have h2Dx : 2 * D * xorSz = 2 * (D * xorSz) := by ring
  have hL1 : 1 ≤ L := by
    have : 2 ≤ max D 1 := by omega
    calc 1 = Nat.clog 2 2 := by decide
      _ ≤ Nat.clog 2 (max D 1) := Nat.clog_mono_right 2 this
  have hanc_eq : gfMulAncSize r = 4 * D * P + 2 * D * xorSz := rfl
  have houtside : ∀ q, (q < outBase ∨ outBase + D ≤ q) →
      (q < ancBase ∨ ancBase + gfMulAncSize r ≤ q) → readBit xF q = readBit x q := by
    intro q hq1 hq2
    refine readBit_classicalRun_eq_of_target_ne (fun g hg ↦ ?_) x
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
    rcases target_mem_gfMulLayers hr hl hgl with h | h <;> omega
  refine ⟨?_, houtside⟩
  -- Name the 8 stage code lists
  let fanA := transposeBlocks (L + 1)
    ((List.range D).map fun i ↦ fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L)
  let fanB := transposeBlocks (L + 1)
    ((List.range D).map fun j ↦ fanOutTreeLayers cap (bBase + j) (ancBase + D * P + j * P) L)
  let prodL : List GateCode :=
    (List.range (D * D)).map fun idx ↦
      (false, ancBase + 2 * D * P + (idx / D + idx % D) * P + idx / D,
        [ancBase + idx / D * P + idx % D, ancBase + D * P + idx % D * P + idx / D])
  let xorStage := transposeBlocks xorD
    ((List.range (2 * D)).map fun d ↦
      xorTreeLayers cap (ancBase + 2 * D * P + d * P) (ancBase + 4 * D * P + d * xorSz) L)
  let red1 : List GateCode :=
    (List.range D).map fun i ↦
      (false, outBase + i, [binTreeOutWire (ancBase + 4 * D * P + i * xorSz) P L])
  let red2 : List GateCode :=
    (List.range r).map fun i ↦
      (false, outBase + i, [binTreeOutWire (ancBase + 4 * D * P + (3 * r + i) * xorSz) P L])
  let red3 : List GateCode :=
    (List.range r).map fun i ↦
      (false, outBase + i, [binTreeOutWire (ancBase + 4 * D * P + (2 * r + i) * xorSz) P L])
  let red4 : List GateCode :=
    (List.range r).map fun i ↦
      (false, outBase + r + i, [binTreeOutWire (ancBase + 4 * D * P + (2 * r + i) * xorSz) P L])
  set x1 := GateCode.classicalRun fanA.flatten x
  set x2 := GateCode.classicalRun fanB.flatten x1
  set x3 := GateCode.classicalRun prodL x2
  set x4 := GateCode.classicalRun xorStage.flatten x3
  set x5 := GateCode.classicalRun red1 x4
  set x6 := GateCode.classicalRun red2 x5
  set x7 := GateCode.classicalRun red3 x6
  have hxF_eq : xF = GateCode.classicalRun red4 x7 := by
    dsimp only [xF, x7, x6, x5, x4, x3, x2, x1]
    change GateCode.classicalRun
      (fanA ++ fanB ++ [prodL] ++ xorStage ++ [red1, red2, red3, red4]).flatten x = _
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      GateCode.classicalRun_append]
  have hclean_anc' : ∀ q, ancBase ≤ q → q < ancBase + (4 * D * P + 2 * D * xorSz) →
      readBit x q = false := fun q h1 h2 ↦ hclean_anc q h1 (by rw [hanc_eq]; exact h2)
  have hanc_lt' : ancBase + (4 * D * P + 2 * D * xorSz) ≤ m := by rw [← hanc_eq]; exact hanc_lt
  have ha_anc' : aBase + D ≤ ancBase ∨ ancBase + (4 * D * P + 2 * D * xorSz) ≤ aBase := by
    rw [← hanc_eq]; exact ha_anc
  have hb_anc' : bBase + D ≤ ancBase ∨ ancBase + (4 * D * P + 2 * D * xorSz) ≤ bBase := by
    rw [← hanc_eq]; exact hb_anc
  have hout_anc' : outBase + D ≤ ancBase ∨ ancBase + (4 * D * P + 2 * D * xorSz) ≤ outBase := by
    rw [← hanc_eq]; exact hout_anc
  -- Stage 1: `x1` (`fanA`)
  have hx1_eq : ∀ q, readBit x1 q =
      if ancBase ≤ q ∧ q < ancBase + D * P then readBit x (aBase + (q - ancBase) / P)
      else readBit x q := by
    have htr1 : x1 = GateCode.classicalRun
        (((List.range D).map fun i ↦ fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L).flatMap
          List.flatten) x := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ x
      · intro B hB; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB; exact length_fanOutTreeLayers ..
      · intro B hB l hl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
        have hi' := List.mem_range.mp hi
        have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
        rw [Nat.add_mul, one_mul] at h1
        exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
          (by rw [← hP]; rcases ha_anc' with h | h <;> [exact Or.inl (by omega);
            exact Or.inr (by omega)])).1 l hl
      · intro B hB l hl g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
        have hi' := List.mem_range.mp hi
        have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
        rw [Nat.add_mul, one_mul] at h1
        exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
          (by rw [← hP]; rcases ha_anc' with h | h <;> [exact Or.inl (by omega);
            exact Or.inr (by omega)])).2 l hl g hg
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne ↦ ?_) List.nodup_range
        have hi₁' := List.mem_range.mp hi₁; have hi₂' := List.mem_range.mp hi₂
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_fanOutTreeLayers hcap hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_fanOutTreeLayers hcap hl₂ hg₂ hw₂
        rw [← hP] at h1 h2
        have hmul₁ : (i₁ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi₁'
        have hmul₂ : (i₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi₂'
        rw [Nat.add_mul, one_mul] at hmul₁ hmul₂
        rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · omega
        · rcases ha_anc' with h | h <;> omega
        · rcases ha_anc' with h | h <;> omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (i₁ + 1) * P ≤ i₂ * P := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (i₂ + 1) * P ≤ i₁ * P := Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, one_mul] at this; omega
    rw [htr1]
    have hind : ∀ k ≤ D, ∀ q,
        readBit (GateCode.classicalRun
          (((List.range k).map fun i ↦
            fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L).flatMap List.flatten) x) q =
          if ancBase ≤ q ∧ q < ancBase + k * P then readBit x (aBase + (q - ancBase) / P)
          else readBit x q := by
      intro k
      induction k with
      | zero => intro _ q; simp
      | succ k ih =>
        intro hk q
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, GateCode.classicalRun_append]
        have h1 : (k + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, one_mul] at h1
        have hrb := readBit_classicalRun_fanOutTreeLayers (m := m)
          (src := aBase + k) (dstBase := ancBase + k * P) hcap
          (by rw [← hP]; omega)
          (by rw [← hP]; rcases ha_anc' with h | h <;> [exact Or.inl (by omega);
            exact Or.inr (by omega)])
          (fun j hj ↦ by
            rw [ih (by omega), ite_eq_right (by rw [← hP] at hj; omega)]
            exact hclean_anc' _ (by omega) (by rw [← hP] at hj; omega)) q
        rw [hrb, ← hP]
        by_cases hin : ancBase + k * P ≤ q ∧ q < ancBase + k * P + P
        · rw [ite_eq_left hin,
            ite_eq_left (by rw [Nat.add_mul, one_mul]; omega :
              ancBase ≤ q ∧ q < ancBase + (k + 1) * P)]
          have hsrc : readBit (GateCode.classicalRun
              (((List.range k).map fun i ↦
                fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L).flatMap List.flatten) x)
              (aBase + k) = readBit x (aBase + k) := by
            rw [ih (by omega), ite_eq_right (by rcases ha_anc' with h | h <;> omega)]
          have hdiv : (q - ancBase) / P = k := by
            have hqeq : q - ancBase = (q - ancBase - k * P) + k * P := by omega
            rw [hqeq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          rw [hsrc, hdiv]
        · rw [ite_eq_right hin, ih (by omega)]
          have hiff : (ancBase ≤ q ∧ q < ancBase + k * P) ↔
              (ancBase ≤ q ∧ q < ancBase + (k + 1) * P) := by
            rw [Nat.add_mul, one_mul]; omega
          simp only [hiff]
    exact hind D le_rfl
  -- Stage 2: `x2` (`fanB`)
  have hx2_eq : ∀ q, readBit x2 q =
      if ancBase + D * P ≤ q ∧ q < ancBase + 2 * D * P then
        readBit x (bBase + (q - (ancBase + D * P)) / P)
      else readBit x1 q := by
    have htr2 : x2 = GateCode.classicalRun
        (((List.range D).map fun j ↦
          fanOutTreeLayers cap (bBase + j) (ancBase + D * P + j * P) L).flatMap
          List.flatten) x1 := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ x1
      · intro B hB; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB; exact length_fanOutTreeLayers ..
      · intro B hB l hl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have hj' := List.mem_range.mp hj
        have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
        rw [Nat.add_mul, one_mul] at h1
        exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
          (by rw [← hP]; rcases hb_anc' with h | h <;> [exact Or.inl (by omega);
            exact Or.inr (by omega)])).1 l hl
      · intro B hB l hl g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have hj' := List.mem_range.mp hj
        have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
        rw [Nat.add_mul, one_mul] at h1
        exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
          (by rw [← hP]; rcases hb_anc' with h | h <;> [exact Or.inl (by omega);
            exact Or.inr (by omega)])).2 l hl g hg
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
        have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_fanOutTreeLayers hcap hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_fanOutTreeLayers hcap hl₂ hg₂ hw₂
        rw [← hP] at h1 h2
        have hmul₁ : (j₁ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj₁'
        have hmul₂ : (j₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj₂'
        rw [Nat.add_mul, one_mul] at hmul₁ hmul₂
        rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · omega
        · rcases hb_anc' with h | h <;> omega
        · rcases hb_anc' with h | h <;> omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (j₁ + 1) * P ≤ j₂ * P := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (j₂ + 1) * P ≤ j₁ * P := Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, one_mul] at this; omega
    rw [htr2]
    have hind : ∀ k ≤ D, ∀ q,
        readBit (GateCode.classicalRun
          (((List.range k).map fun j ↦
            fanOutTreeLayers cap (bBase + j) (ancBase + D * P + j * P) L).flatMap
            List.flatten) x1) q =
          if ancBase + D * P ≤ q ∧ q < ancBase + D * P + k * P then
            readBit x (bBase + (q - (ancBase + D * P)) / P)
          else readBit x1 q := by
      intro k
      induction k with
      | zero => intro _ q; simp
      | succ k ih =>
        intro hk q
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, GateCode.classicalRun_append]
        have h1 : (k + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, one_mul] at h1
        have hrb := readBit_classicalRun_fanOutTreeLayers (m := m)
          (src := bBase + k) (dstBase := ancBase + D * P + k * P) hcap
          (by rw [← hP]; omega)
          (by rw [← hP]; rcases hb_anc' with h | h <;> [exact Or.inl (by omega);
            exact Or.inr (by omega)])
          (fun j hj ↦ by
            rw [ih (by omega), ite_eq_right (by rw [← hP] at hj; omega), hx1_eq,
              ite_eq_right (by omega)]
            exact hclean_anc' _ (by omega) (by rw [← hP] at hj; omega)) q
        rw [hrb, ← hP]
        by_cases hin : ancBase + D * P + k * P ≤ q ∧ q < ancBase + D * P + k * P + P
        · rw [ite_eq_left hin,
            ite_eq_left (by rw [Nat.add_mul, one_mul]; omega :
              ancBase + D * P ≤ q ∧ q < ancBase + D * P + (k + 1) * P)]
          have hsrc : readBit (GateCode.classicalRun
              (((List.range k).map fun j ↦
                fanOutTreeLayers cap (bBase + j) (ancBase + D * P + j * P) L).flatMap
                List.flatten) x1)
              (bBase + k) = readBit x (bBase + k) := by
            rw [ih (by omega), ite_eq_right (by rcases hb_anc' with h | h <;> omega),
              hx1_eq, ite_eq_right (by rcases hb_anc' with h | h <;> omega)]
          have hdiv : (q - (ancBase + D * P)) / P = k := by
            have hqeq : q - (ancBase + D * P) = (q - (ancBase + D * P) - k * P) + k * P := by omega
            rw [hqeq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          rw [hsrc, hdiv]
        · rw [ite_eq_right hin, ih (by omega)]
          have hiff : (ancBase + D * P ≤ q ∧ q < ancBase + D * P + k * P) ↔
              (ancBase + D * P ≤ q ∧ q < ancBase + D * P + (k + 1) * P) := by
            rw [Nat.add_mul, one_mul]; omega
          simp only [hiff]
    intro q
    have h := hind D le_rfl q
    have h2DP : ancBase + D * P + D * P = ancBase + 2 * D * P := by ring
    rwa [h2DP] at h
  -- Stage 3: `x3` (`prodL`)
  have hx3_eq : ∀ q, readBit x3 q =
      if ancBase + 2 * D * P ≤ q ∧ q < ancBase + 4 * D * P then
        let d := (q - (ancBase + 2 * D * P)) / P
        let i := (q - (ancBase + 2 * D * P)) % P
        if i < D ∧ i ≤ d ∧ d - i < D then
          readBit x (aBase + i) && readBit x (bBase + (d - i))
        else false
      else readBit x2 q := by
    intro q
    dsimp only [x3, prodL]
    have hdiv_mod_inj : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < P → r₂ < P →
        q₁ * P + r₁ = q₂ * P + r₂ → q₁ = q₂ ∧ r₁ = r₂ := fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
      have heq' : r₁ + q₁ * P = r₂ + q₂ * P := by omega
      have hrem : r₁ = r₂ := by
        have := congrArg (· % P) heq'
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at this
      have hquo : q₁ = q₂ := by
        have := congrArg (· / P) heq'
        rwa [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at this
      exact ⟨hquo, hrem⟩
    rw [readBit_classicalRun_toffoli_range (m := m) (n := D * D)
      (fun idx hidx ↦ by
        have hi : idx / D < D := Nat.div_lt_of_lt_mul hidx
        have hj : idx % D < D := Nat.mod_lt _ hDpos
        generalize idx / D = i at hi ⊢; generalize idx % D = j at hj ⊢
        have h1 : (i + j + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1
        have h2 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        omega)
      (fun idx₁ h₁ idx₂ h₂ heq ↦ by
        have hi₁ : idx₁ / D < D := Nat.div_lt_of_lt_mul h₁
        have hi₂ : idx₂ / D < D := Nat.div_lt_of_lt_mul h₂
        have hrec : idx₁ / D = idx₂ / D → idx₁ % D = idx₂ % D → idx₁ = idx₂ := fun hq hr' ↦ by
          rw [← Nat.div_add_mod idx₁ D, ← Nat.div_add_mod idx₂ D, hq, hr']
        generalize idx₁ / D = i₁ at hi₁ heq hrec
        generalize idx₁ % D = j₁ at heq hrec
        generalize idx₂ / D = i₂ at hi₂ heq hrec
        generalize idx₂ % D = j₂ at heq hrec
        obtain ⟨hs, hi⟩ := hdiv_mod_inj (by omega) (by omega) (by omega :
          (i₁ + j₁) * P + i₁ = (i₂ + j₂) * P + i₂)
        exact hrec hi (by omega))
      (fun idx₁ _ idx₂ hidx ↦ by
        have hi : idx₂ / D < D := Nat.div_lt_of_lt_mul hidx
        have hj : idx₂ % D < D := Nat.mod_lt _ hDpos
        generalize idx₁ / D = i₁; generalize idx₁ % D = j₁
        generalize idx₂ / D = i₂ at hi ⊢; generalize idx₂ % D = j₂ at hj ⊢
        have h1 : (i₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1; omega)
      (fun idx₁ _ idx₂ hidx ↦ by
        have hi : idx₂ / D < D := Nat.div_lt_of_lt_mul hidx
        have hj : idx₂ % D < D := Nat.mod_lt _ hDpos
        generalize idx₁ / D = i₁; generalize idx₁ % D = j₁
        generalize idx₂ / D = i₂ at hi ⊢; generalize idx₂ % D = j₂ at hj ⊢
        have h1 : (j₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at h1; omega)]
    by_cases hin : ancBase + 2 * D * P ≤ q ∧ q < ancBase + 4 * D * P
    · rw [ite_eq_left hin]
      set d := (q - (ancBase + 2 * D * P)) / P
      set i := (q - (ancBase + 2 * D * P)) % P
      have hclean_q : readBit x2 q = false := by
        rw [hx2_eq, ite_eq_right (by omega), hx1_eq, ite_eq_right (by omega)]
        exact hclean_anc' q (by omega) (by omega)
      by_cases hvalid : i < D ∧ i ≤ d ∧ d - i < D
      · rw [ite_eq_left hvalid]
        set j := d - i
        set idx₀ := i * D + j
        have hidx₀_lt : idx₀ < D * D := by
          have h1 : (i + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hvalid.1
          rw [Nat.add_mul, one_mul] at h1; omega
        have hidx₀_div : idx₀ / D = i := by
          rw [show idx₀ = j + i * D by omega, Nat.add_mul_div_right _ _ hDpos,
            Nat.div_eq_of_lt hvalid.2.2, zero_add]
        have hidx₀_mod : idx₀ % D = j := by
          rw [show idx₀ = j + i * D by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hvalid.2.2]
        have hdst₀ : ancBase + 2 * D * P + (idx₀ / D + idx₀ % D) * P + idx₀ / D = q := by
          rw [hidx₀_div, hidx₀_mod, show i + j = d by omega]
          have hdm := Nat.div_add_mod (q - (ancBase + 2 * D * P)) P
          rw [mul_comm] at hdm
          change d * P + i = q - (ancBase + 2 * D * P) at hdm
          omega
        cases hfind : (List.range (D * D)).find?
            (fun idx ↦ ancBase + 2 * D * P + (idx / D + idx % D) * P + idx / D == q) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hfind idx₀ (List.mem_range.mpr hidx₀_lt)
          simp [hdst₀] at this
        | some idx =>
          have hsat := List.find?_some hfind
          simp only [beq_iff_eq] at hsat
          have hidx_lt := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hi_lt : idx / D < D := Nat.div_lt_of_lt_mul hidx_lt
          have hj_lt : idx % D < D := Nat.mod_lt _ hDpos
          have hdm := Nat.div_add_mod (q - (ancBase + 2 * D * P)) P
          rw [mul_comm] at hdm
          change d * P + i = q - (ancBase + 2 * D * P) at hdm
          dsimp only
          generalize idx / D = i' at hi_lt hsat ⊢
          generalize idx % D = j' at hj_lt hsat ⊢
          obtain ⟨hs, hi_eq⟩ := hdiv_mod_inj (by omega) (by omega) (by omega :
            (i' + j') * P + i' = d * P + i)
          have hj_eq : j' = j := by omega
          rw [hclean_q, Bool.false_xor, hi_eq, hj_eq]
          have hfa : readBit x2 (ancBase + i * P + j) = readBit x (aBase + i) := by
            have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hvalid.1
            rw [Nat.add_mul, one_mul] at h1
            have hlt1 : ancBase + i * P + j < ancBase + D * P := by omega
            rw [hx2_eq, ite_eq_right (by omega), hx1_eq,
              ite_eq_left ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), hlt1⟩]
            have hdiv : (ancBase + i * P + j - ancBase) / P = i := by
              rw [add_assoc, Nat.add_sub_cancel_left, add_comm (i * P) j,
                Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            rw [hdiv]
          have hfb : readBit x2 (ancBase + D * P + j * P + i) = readBit x (bBase + j) := by
            have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hvalid.2.2
            rw [Nat.add_mul, one_mul] at h1
            have h2DP : ancBase + D * P + D * P = ancBase + 2 * D * P := by ring
            have hlt2 : ancBase + D * P + j * P + i < ancBase + 2 * D * P := by omega
            rw [hx2_eq,
              ite_eq_left ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), hlt2⟩]
            have hdiv : (ancBase + D * P + j * P + i - (ancBase + D * P)) / P = j := by
              rw [add_assoc (ancBase + D * P), Nat.add_sub_cancel_left, add_comm (j * P) i,
                Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
            rw [hdiv]
          rw [hfa, hfb]
      · rw [ite_eq_right hvalid]
        have hnone : ((List.range (D * D)).find?
            fun idx ↦ ancBase + 2 * D * P + (idx / D + idx % D) * P + idx / D == q) = none := by
          rw [List.find?_eq_none]; intro idx hidx
          have hidx' := List.mem_range.mp hidx
          have hi_lt : idx / D < D := Nat.div_lt_of_lt_mul hidx'
          have hj_lt : idx % D < D := Nat.mod_lt _ hDpos
          simp only [beq_iff_eq]; intro heq
          have hdm := Nat.div_add_mod (q - (ancBase + 2 * D * P)) P
          rw [mul_comm] at hdm
          change d * P + i = q - (ancBase + 2 * D * P) at hdm
          generalize idx / D = i' at hi_lt heq
          generalize idx % D = j' at hj_lt heq
          obtain ⟨hs, hi_eq⟩ := hdiv_mod_inj (by omega) (Nat.mod_lt _ (by omega)) (by omega :
            (i' + j') * P + i' = d * P + i)
          exact hvalid ⟨by omega, by omega, by omega⟩
        rw [hnone, hclean_q]
    · rw [ite_eq_right hin]
      have hnone : ((List.range (D * D)).find?
          fun idx ↦ ancBase + 2 * D * P + (idx / D + idx % D) * P + idx / D == q) = none := by
        rw [List.find?_eq_none]; intro idx hidx
        have hidx' := List.mem_range.mp hidx
        have hi_lt : idx / D < D := Nat.div_lt_of_lt_mul hidx'
        have hj_lt : idx % D < D := Nat.mod_lt _ hDpos
        simp only [beq_iff_eq]
        generalize idx / D = i' at hi_lt ⊢
        generalize idx % D = j' at hj_lt ⊢
        have h1 : (i' + j' + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1
        have h2 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        omega
      rw [hnone]
  -- Stage 4: `x4` (`xorStage`)
  set aVal := readNat x aBase D
  set bVal := readNat x bBase D
  have haVal_lt : aVal < 2 ^ D := readNat_lt x aBase D
  have hbVal_lt : bVal < 2 ^ D := readNat_lt x bBase D
  have hx4_out : ∀ d < 2 * D,
      readBit x4 (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) =
        (clmul aVal bVal).testBit d := by
    have htr4 : x4 = GateCode.classicalRun
        (((List.range (2 * D)).map fun d ↦
          xorTreeLayers cap (ancBase + 2 * D * P + d * P) (ancBase + 4 * D * P + d * xorSz)
            L).flatMap List.flatten) x3 := by
      refine classicalRun_transposeBlocks ?_ ?_ ?_ ?_ x3
      · intro B hB; obtain ⟨d, _, rfl⟩ := List.mem_map.mp hB
        simp only [xorTreeLayers_eq]
        split_ifs with h0
        · simp [xorD, h0]
        · simp only [xorD, h0, ↓reduceIte, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
          omega
      · intro B hB l hl
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
        have hd' := List.mem_range.mp hd
        have h1 : (d + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd'
        have h2 : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
        rw [Nat.add_mul, one_mul] at h1 h2
        have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        exact (isClassical_xorTreeLayers (m := m) hcap (by rw [← hP]; omega)
          (by rw [← hP]; omega) (Or.inl (by rw [← hP]; omega))).1 l hl
      · intro B hB l hl g hg
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
        have hd' := List.mem_range.mp hd
        have h1 : (d + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd'
        have h2 : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
        rw [Nat.add_mul, one_mul] at h1 h2
        have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        exact (isClassical_xorTreeLayers (m := m) hcap (by rw [← hP]; omega)
          (by rw [← hP]; omega) (Or.inl (by rw [← hP]; omega))).2 l hl g hg
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {d₁ d₂} hd₁ hd₂ hne ↦ ?_) List.nodup_range
        have hd₁' := List.mem_range.mp hd₁; have hd₂' := List.mem_range.mp hd₂
        intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
        have h1 := mem_gateCodeWires_xorTreeLayers hcap hl₁ hg₁ hw₁
        have h2 := mem_gateCodeWires_xorTreeLayers hcap hl₂ hg₂ hw₂
        rw [← hP] at h1 h2
        have h1p : (d₁ + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd₁'
        have h2p : (d₂ + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd₂'
        rw [Nat.add_mul, one_mul] at h1p h2p
        have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (d₁ + 1) * P ≤ d₂ * P := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (d₂ + 1) * P ≤ d₁ * P := Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, one_mul] at this; omega
        · omega
        · omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (d₁ + 1) * xorSz ≤ d₂ * xorSz := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, one_mul] at this; omega
          · have : (d₂ + 1) * xorSz ≤ d₁ * xorSz := Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, one_mul] at this; omega
    have hind : ∀ k ≤ 2 * D,
        (∀ d < k, readBit (GateCode.classicalRun
            (((List.range k).map fun d ↦
              xorTreeLayers cap (ancBase + 2 * D * P + d * P)
                (ancBase + 4 * D * P + d * xorSz) L).flatMap List.flatten) x3)
            (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) =
          (clmul aVal bVal).testBit d) ∧
        (∀ q, (q < ancBase + 4 * D * P ∨ ancBase + 4 * D * P + k * xorSz ≤ q) →
          readBit (GateCode.classicalRun
            (((List.range k).map fun d ↦
              xorTreeLayers cap (ancBase + 2 * D * P + d * P)
                (ancBase + 4 * D * P + d * xorSz) L).flatMap List.flatten) x3) q =
            readBit x3 q) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨fun d hd ↦ by omega, fun _ _ ↦ rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨ih_out, ih_fix⟩ := ih (by omega)
        have h1 : (k + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hk
        have h2 : (k + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, one_mul] at h1 h2
        have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        have hstep := readBit_classicalRun_xorTreeLayers (m := m) hcap
          (inBase := ancBase + 2 * D * P + k * P) (ancBase := ancBase + 4 * D * P + k * xorSz)
          (by rw [← hP]; omega) (Or.inl (by rw [← hP]; omega))
          (x := GateCode.classicalRun
            (((List.range k).map fun d ↦
              xorTreeLayers cap (ancBase + 2 * D * P + d * P)
                (ancBase + 4 * D * P + d * xorSz) L).flatMap List.flatten) x3)
          (fun q hq1 hq2 ↦ by
            rw [ih_fix q (Or.inr hq1), hx3_eq, ite_eq_right (by omega), hx2_eq,
              ite_eq_right (by omega), hx1_eq, ite_eq_right (by omega)]
            exact hclean_anc' q (by omega) (by rw [← hP] at hq2; omega))
        constructor
        · intro d hd
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, GateCode.classicalRun_append]
          by_cases hdk : d = k
          · subst hdk
            rw [hstep.1, testBit_clmul_eq_foldl_xor haVal_lt hbVal_lt hDP, ← hP]
            congr 1
            refine List.map_congr_left fun i hi ↦ ?_
            have hi' : i < P := List.mem_range.mp hi
            rw [ih_fix _ (Or.inl (by omega)), hx3_eq, ite_eq_left (by omega)]
            have hdiv : (ancBase + 2 * D * P + d * P + i - (ancBase + 2 * D * P)) / P = d := by
              rw [add_assoc (ancBase + 2 * D * P), Nat.add_sub_cancel_left, add_comm (d * P) i,
                Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi', zero_add]
            have hmod : (ancBase + 2 * D * P + d * P + i - (ancBase + 2 * D * P)) % P = i := by
              rw [add_assoc (ancBase + 2 * D * P), Nat.add_sub_cancel_left, add_comm (d * P) i,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
            simp only [hdiv, hmod]
            by_cases hvalid : i < D ∧ i ≤ d ∧ d - i < D
            · rw [ite_eq_left hvalid, ite_eq_left hvalid]
              dsimp only [aVal, bVal]
              rw [testBit_readNat, testBit_readNat, ite_eq_left hvalid.1, ite_eq_left hvalid.2.2]
            · rw [ite_eq_right hvalid, ite_eq_right hvalid]
          · have hbw := binTreeOutWire_bounds (ancBase + 4 * D * P + d * xorSz) P L hP1
            have hmul : (d + 1) * xorSz ≤ k * xorSz := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            rw [hstep.2 _ (Or.inl (by omega)), ih_out d (by omega)]
        · intro q hq
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, GateCode.classicalRun_append]
          rw [Nat.add_mul, one_mul] at hq
          rw [hstep.2 q (by rw [← hP]; omega), ih_fix q (by omega)]
    rw [htr4]
    exact (hind (2 * D) le_rfl).1
  have hx4_out_wire : ∀ q, (q < ancBase ∨ ancBase + gfMulAncSize r ≤ q) →
      readBit x4 q = readBit x q := fun q hq ↦ by
    have hx4_flat : x4 = GateCode.classicalRun
        (fanA ++ fanB ++ [prodL] ++ xorStage).flatten x := by
      dsimp only [x4, x3, x2, x1]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        GateCode.classicalRun_append]
    rw [hx4_flat]
    refine readBit_classicalRun_eq_of_target_ne (fun g hg ↦ ?_) x
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
    have hl' : l ∈ gfMulLayers r aBase bBase outBase ancBase := by
      simp only [gfMulLayers_eq]
      simp only [List.mem_append, List.mem_cons] at hl ⊢
      rcases hl with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    -- Every target in `fanA ++ fanB ++ [prodL] ++ xorStage` lies in `[ancBase, ancBase + ancSz)`
    have ht : ancBase ≤ g.2.1 ∧ g.2.1 < ancBase + gfMulAncSize r := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ((h | h) | rfl) | h
      · obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hgl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
        have hi' := List.mem_range.mp hi
        have hmul : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
        rw [Nat.add_mul, one_mul] at hmul
        simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl''
        rcases hl'' with rfl | ⟨k, hk, rfl⟩
        · rcases List.mem_singleton.mp hgl' with rfl; rw [hanc_eq]; dsimp only; omega
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hgl'
          have hu' := List.mem_range.mp hu
          have hpr : cappedPow2 cap k = 2 ^ k := by
            rw [cappedPow2_eq,
              min_eq_right (le_trans (Nat.pow_le_pow_right two_pos hk.le) hcap)]
          rw [hpr] at hu' ⊢
          have h2 : 2 * 2 ^ k ≤ 2 ^ L := by
            calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
              _ ≤ 2 ^ L := Nat.pow_le_pow_right two_pos hk
          rw [← hP] at h2; rw [hanc_eq]; dsimp only; omega
      · obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hgl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have hj' := List.mem_range.mp hj
        have hmul : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
        rw [Nat.add_mul, one_mul] at hmul
        simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl''
        rcases hl'' with rfl | ⟨k, hk, rfl⟩
        · rcases List.mem_singleton.mp hgl' with rfl; rw [hanc_eq]; dsimp only; omega
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hgl'
          have hu' := List.mem_range.mp hu
          have hpr : cappedPow2 cap k = 2 ^ k := by
            rw [cappedPow2_eq,
              min_eq_right (le_trans (Nat.pow_le_pow_right two_pos hk.le) hcap)]
          rw [hpr] at hu' ⊢
          have h2 : 2 * 2 ^ k ≤ 2 ^ L := by
            calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
              _ ≤ 2 ^ L := Nat.pow_le_pow_right two_pos hk
          rw [← hP] at h2; rw [hanc_eq]; dsimp only; omega
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hgl
        have hidx' := List.mem_range.mp hidx
        have hi : idx / D < D := Nat.div_lt_of_lt_mul hidx'
        have hj : idx % D < D := Nat.mod_lt _ hDpos
        rw [hanc_eq]; dsimp only
        generalize idx / D = i at hi ⊢; generalize idx % D = j at hj ⊢
        have h1 : (i + j + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1
        have h2 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
        omega
      · obtain ⟨B, hB, l', hl'', hgl'⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hgl
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
        have hd' := List.mem_range.mp hd
        have hmul : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
        rw [Nat.add_mul, one_mul] at hmul
        simp only [xorTreeLayers_eq] at hl''
        split_ifs at hl'' with h0
        · exfalso; omega
        · obtain ⟨k, hk, hl'''⟩ := List.mem_flatMap.mp hl''
          have hk' := List.mem_range.mp hk
          have hp : cappedPow2 cap (L - 1 - k) = 2 ^ (L - 1 - k) := by
            rw [cappedPow2_eq,
              min_eq_right (le_trans (Nat.pow_le_pow_right two_pos (by omega)) hcap)]
          have h2p : 2 ^ (L - 1 - k) ≤ P := by
            rw [hP]; exact Nat.pow_le_pow_right two_pos (by omega)
          have hkm : (k + 1) * P ≤ xorSz := by
            dsimp only [xorSz]; exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hkm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'''
          rcases hl''' with rfl | rfl <;> (
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hgl'
            have hu' := List.mem_range.mp hu
            rw [hp] at hu'; rw [hanc_eq]
            change ancBase ≤ ancBase + 4 * D * P + d * xorSz + k * P + u ∧
              ancBase + 4 * D * P + d * xorSz + k * P + u < ancBase + (4 * D * P + 2 * D * xorSz)
            omega)
    omega
  -- Helper for each of the 4 reduction CNOT layers
  have hred_step : ∀ (n offOut offSrc : ℕ) (ho : offOut + n ≤ D) (hs : offSrc + n ≤ 2 * D)
      (y : Fin m → Bool) (q : ℕ),
      readBit (GateCode.classicalRun ((List.range n).map fun i ↦
        (false, outBase + offOut + i,
          [binTreeOutWire (ancBase + 4 * D * P + (offSrc + i) * xorSz) P L])) y) q =
        if outBase + offOut ≤ q ∧ q < outBase + offOut + n then
          readBit y q ^^ readBit y (binTreeOutWire (ancBase + 4 * D * P +
            (offSrc + (q - (outBase + offOut))) * xorSz) P L)
        else readBit y q := by
    intro n offOut offSrc ho hs y q
    rw [readBit_classicalRun_cnot_range (m := m) (n := n)
      (fun i hi ↦ by omega) (fun _ _ _ _ h ↦ by omega)
      (fun i hi j hj ↦ by
        have hbw := binTreeOutWire_bounds
          (ancBase + 4 * D * P + (offSrc + j) * xorSz) P L hP1
        have hmul : (offSrc + j + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        rcases hout_anc' with h | h <;> omega)]
    by_cases hin : outBase + offOut ≤ q ∧ q < outBase + offOut + n
    · rw [ite_eq_left hin]
      set k := q - (outBase + offOut)
      have hfind : ((List.range n).find? fun j ↦ outBase + offOut + j == q) = some k := by
        cases hf : (List.range n).find? fun j ↦ outBase + offOut + j == q with
        | none =>
          exfalso; have := List.find?_eq_none.mp hf k (List.mem_range.mpr (by omega))
          simp [k] at this; omega
        | some j =>
          have hsat := List.find?_some hf; simp only [beq_iff_eq] at hsat; congr 1; omega
      rw [hfind]
    · rw [ite_eq_right hin]
      have hnone : ((List.range n).find? fun j ↦ outBase + offOut + j == q) = none := by
        rw [List.find?_eq_none]; intro j hj; have := List.mem_range.mp hj
        simp only [beq_iff_eq]; omega
      rw [hnone]
  have hbw_outside_out : ∀ d < 2 * D,
      binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L < outBase ∨
      outBase + D ≤ binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L := fun d hd ↦ by
    have hbw := binTreeOutWire_bounds (ancBase + 4 * D * P + d * xorSz) P L hP1
    have hmul : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd
    rw [Nat.add_mul, one_mul] at hmul
    rcases hout_anc' with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
  have hred_pres_bw : ∀ (n offOut offSrc : ℕ) (ho : offOut + n ≤ D) (hs : offSrc + n ≤ 2 * D)
      (y : Fin m → Bool) (d : ℕ) (hd : d < 2 * D),
      readBit (GateCode.classicalRun ((List.range n).map fun i ↦
        (false, outBase + offOut + i,
          [binTreeOutWire (ancBase + 4 * D * P + (offSrc + i) * xorSz) P L])) y)
        (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) =
      readBit y (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) := by
    intro n offOut offSrc ho hs y d hd
    rw [hred_step n offOut offSrc ho hs y, ite_eq_right]
    rcases hbw_outside_out d hd with h | h <;> omega
  have h5_bw : ∀ d < 2 * D, readBit x5 (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) =
      (clmul aVal bVal).testBit d := fun d hd ↦ by
    have h := hred_pres_bw D 0 0 (by omega) (by omega) x4 d hd
    simpa [x5, red1] using h.trans (hx4_out d hd)
  have h6_bw : ∀ d < 2 * D, readBit x6 (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) =
      (clmul aVal bVal).testBit d := fun d hd ↦ by
    have h := hred_pres_bw r 0 (3 * r) (by omega) (by omega) x5 d hd
    simpa [x6, red2] using h.trans (h5_bw d hd)
  have h7_bw : ∀ d < 2 * D, readBit x7 (binTreeOutWire (ancBase + 4 * D * P + d * xorSz) P L) =
      (clmul aVal bVal).testBit d := fun d hd ↦ by
    have h := hred_pres_bw r 0 (2 * r) (by omega) (by omega) x6 d hd
    simpa [x7, red3] using h.trans (h6_bw d hd)
  -- Final bit-by-bit check on `[outBase, outBase + D)`
  have hclmul_lt : clmul aVal bVal < 2 ^ (4 * 3 ^ s) := by
    have h := clmul_lt_two_pow_two_mul haVal_lt hbVal_lt
    rwa [show 2 * D = 4 * 3 ^ s by omega] at h
  refine readNat_eq_of_testBit (reduceTrinomialCode_lt s hclmul_lt) fun i hi ↦ ?_
  rw [testBit_reduceTrinomialCode s hclmul_lt hi, hxF_eq]
  have h4s := hred_step r r (2 * r) (by omega) (by omega) x7 (outBase + i)
  have h3s := hred_step r 0 (2 * r) (by omega) (by omega) x6 (outBase + i)
  have h2s := hred_step r 0 (3 * r) (by omega) (by omega) x5 (outBase + i)
  have h1s := hred_step D 0 0 (by omega) (by omega) x4 (outBase + i)
  have hclean_i : readBit x4 (outBase + i) = false := by
    rw [hx4_out_wire (outBase + i) (by
      rcases hout_anc with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))]
    exact hclean_out (outBase + i) (by omega) (by omega)
  change readBit (GateCode.classicalRun red4 x7) (outBase + i) = _
  have hr4 : readBit (GateCode.classicalRun red4 x7) (outBase + i) =
      (readBit x7 (outBase + i) ^^
        if r ≤ i then (clmul aVal bVal).testBit (2 * r + (i - r)) else false) := by
    change readBit (GateCode.classicalRun ((List.range r).map fun j ↦
      (false, outBase + r + j,
        [binTreeOutWire (ancBase + 4 * D * P + (2 * r + j) * xorSz) P L])) x7) (outBase + i) = _
    rw [h4s]
    by_cases hir : r ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left hir,
        show outBase + i - (outBase + r) = i - r by omega, h7_bw _ (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hir, Bool.xor_false]
  have hr3 : readBit x7 (outBase + i) =
      (readBit x6 (outBase + i) ^^
        if i < r then (clmul aVal bVal).testBit (2 * r + i) else false) := by
    change readBit (GateCode.classicalRun ((List.range r).map fun j ↦
      (false, outBase + 0 + j,
        [binTreeOutWire (ancBase + 4 * D * P + (2 * r + j) * xorSz) P L])) x6) (outBase + i) = _
    rw [h3s]
    by_cases hir : i < r
    · rw [ite_eq_left (by omega), ite_eq_left hir,
        show outBase + i - (outBase + 0) = i by omega, h6_bw _ (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hir, Bool.xor_false]
  have hr2 : readBit x6 (outBase + i) =
      (readBit x5 (outBase + i) ^^
        if i < r then (clmul aVal bVal).testBit (3 * r + i) else false) := by
    change readBit (GateCode.classicalRun ((List.range r).map fun j ↦
      (false, outBase + 0 + j,
        [binTreeOutWire (ancBase + 4 * D * P + (3 * r + j) * xorSz) P L])) x5) (outBase + i) = _
    rw [h2s]
    by_cases hir : i < r
    · rw [ite_eq_left (by omega), ite_eq_left hir,
        show outBase + i - (outBase + 0) = i by omega, h5_bw _ (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hir, Bool.xor_false]
  have hr1 : readBit x5 (outBase + i) = (clmul aVal bVal).testBit i := by
    have : readBit x5 (outBase + i) =
        readBit (GateCode.classicalRun ((List.range D).map fun j ↦
          (false, outBase + 0 + j,
            [binTreeOutWire (ancBase + 4 * D * P + (0 + j) * xorSz) P L])) x4) (outBase + i) := by
      simp [x5, red1]
    rw [this, h1s, ite_eq_left (by omega), hclean_i, Bool.false_xor,
      show 0 + (outBase + i - (outBase + 0)) = i by omega, hx4_out i (by omega)]
  rw [hr4, hr3, hr2, hr1]


end Papers.arxiv_2608_19158
