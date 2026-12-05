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

public import Papers.arxiv_2608_19158.QuantumAmplify
public import Papers.arxiv_2608_19158.QNCAmplifyCore

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Data.List.GetD

/-!
# Polylogarithmic-Depth Parallel Threshold Amplification: Soundness

This module proves exact acceptance-probability soundness for `qncAmplify C x k ℓ`:
`(qncAmplify C x k ℓ).acceptProb [] = binomTail k ℓ (C.acceptProb x)`.
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2608_19158.acceptProb_qncAmplify`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum

namespace Papers.arxiv_2608_19158

/-! ### Part 4: Exact Acceptance Probability `acceptProb_qncAmplify` -/

private lemma nat_div_mod_inj' {a₁ b₁ a₂ b₂ m : ℕ} (ha₁ : a₁ < m) (ha₂ : a₂ < m)
    (h : a₁ + b₁ * m = a₂ + b₂ * m) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm : 0 < m := by omega
  have hmod := congrArg (· % m) h
  have hdiv := congrArg (· / m) h
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  rw [Nat.add_mul_div_right _ _ hm, Nat.add_mul_div_right _ _ hm,
    Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at hdiv
  exact ⟨hmod, hdiv⟩

private lemma foldl_xor_eq_decide {α : Type*} (f : α → ℕ) (hf : Function.Injective f)
    (q : ℕ) (l : List α) (hnd : l.Nodup) (b : Bool) :
    l.foldl (fun acc a ↦ acc ^^ decide (q = f a)) b =
      (b ^^ decide (∃ a ∈ l, q = f a)) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
    rw [List.foldl_cons]
    rw [ih hl]
    by_cases hqa : q = f a
    · have hnot : ¬∃ x ∈ l, q = f x := by
        rintro ⟨x, hx, hqx⟩
        have hax : a = x := hf (hqa.symm.trans hqx)
        subst hax; exact ha hx
      have hex : ∃ x ∈ a :: l, q = f x := ⟨a, List.mem_cons_self .., hqa⟩
      rw [decide_eq_true hqa, decide_eq_false hnot, decide_eq_true hex, Bool.xor_false]
    · have hiff : (∃ x ∈ a :: l, q = f x) ↔ ∃ x ∈ l, q = f x := by
        constructor
        · rintro ⟨x, hx, hqx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hqx hqa
          · exact ⟨x, hx', hqx⟩
        · rintro ⟨x, hx, hqx⟩; exact ⟨x, List.mem_cons_of_mem a hx, hqx⟩
      rw [decide_eq_false hqa, Bool.xor_false]
      congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hiff.symm

private lemma binomTail_zero (k : ℕ) (p : ℝ) : binomTail k 0 p = 1 := by
  rw [binomTail_eq_sum]
  simp only [Nat.zero_le, ↓reduceIte]
  have h := Fintype.prod_sum (fun (_ : Fin k) (b : Bool) ↦ if b = true then p else 1 - p)
  rw [← h]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  simp

private lemma binomTail_gt {k ℓ : ℕ} (h : k < ℓ) (p : ℝ) : binomTail k ℓ p = 0 := by
  rw [binomTail_eq_sum]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hcard : (Finset.univ.filter fun j : Fin k ↦ c j = true).card ≤ k := by
    calc (Finset.univ.filter fun j : Fin k ↦ c j = true).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k
  exact ite_eq_right (by omega)

private lemma sum_mul_prod_fiberwise' {α κ R : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] {k : ℕ} (φ : α → κ) (f : α → R) (G : (Fin k → κ) → R) :
    ∑ y : Fin k → α, G (fun j ↦ φ (y j)) * ∏ j, f (y j) =
      ∑ b : Fin k → κ, G b * ∏ j, ∑ z ∈ Finset.univ.filter (fun z ↦ φ z = b j), f z := by
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun y : Fin k → α ↦ fun j ↦ φ (y j))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hset : Fintype.piFinset (fun j ↦ Finset.univ.filter fun z ↦ φ z = b j) =
      Finset.univ.filter fun y : Fin k → α ↦ (fun j ↦ φ (y j)) = b := by
    ext y; simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [(Finset.mem_filter.mp hy).2]

private lemma ampReadNat_const_bits {m base B c : ℕ} (hc : c < 2 ^ B)
    (x : Fin m → Bool)
    (hbits : ∀ b < B, readBit x (base + b) = decide ((c / 2 ^ b) % 2 = 1)) :
    ampReadNat x base B = c := by
  have hind : ∀ (n base c' : ℕ), c' < 2 ^ n →
      (∀ b < n, readBit x (base + b) = decide ((c' / 2 ^ b) % 2 = 1)) →
      ampReadNat x base n = c' := by
    intro n
    induction n with
    | zero => intro base c' hc' _; simp [ampReadNat_eq]; omega
    | succ n ih =>
      intro base c' hc' hb
      simp only [ampReadNat_eq]
      rw [Finset.sum_range_succ']
      have h0 : readBit x base = decide (c' % 2 = 1) := by
        simpa using hb 0 (Nat.zero_lt_succ _)
      have hrest : ∑ b ∈ Finset.range n,
          (if readBit x (base + (b + 1)) = true then 2 ^ (b + 1) else 0) =
          2 * ampReadNat x (base + 1) n := by
        simp only [ampReadNat_eq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show base + (b + 1) = base + 1 + b by omega, pow_succ]
        split_ifs <;> ring
      rw [hrest, ih (base + 1) (c' / 2) (by rw [pow_succ] at hc'; omega) (fun b hb' ↦ by
        have h := hb (b + 1) (by omega)
        rw [show base + (b + 1) = base + 1 + b by omega, pow_succ', ← Nat.div_div_eq_div_mul] at h
        exact h)]
      simp only [add_zero, pow_zero, h0, decide_eq_true_eq]
      split_ifs <;> omega
  exact hind B base c hc hbits

private lemma qncAmplify_copies_matrix {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) {k : ℕ}
    (hblk_le : ∀ j : Fin k, 1 + j.val * C.width + C.width ≤ ampWidth C.width k) :
    let w := C.width
    let M := ampWidth w k
    let blk (j : Fin k) : Fin w ↪ Fin M := blockEmb (1 + j.val * w) (hblk_le j)
    (Circuit.ofCodes M (ampCopiesLayers C k).flatten).matrix =
      Circuit.matrix (((List.finRange k).map blk).flatMap
        (Circuit.mapWires · (Circuit.ofCodes w C.layers.flatten))) := by
  have hwf := (LayeredCircuit.wellFormed_iff _ _).mp hC
  have hgsC : ∀ g ∈ C.layers.flatten, g.WellFormed C.width := by
    simpa only [LayeredCircuit.toCodes_eq] using LayeredCircuit.wellFormed_toCodes hC
  dsimp only
  set w := C.width
  set M := ampWidth w k
  let blk (j : Fin k) : Fin w ↪ Fin M := blockEmb (1 + j.val * w) (hblk_le j)
  let blocks : List (List (List GateCode)) :=
    (List.range k).map fun j ↦ C.layers.map fun L ↦ L.map (GateCode.shift (1 + j * w))
  have htr := ofCodes_transpose_eq_flatMap (m := M) C.layers.length blocks
    (fun bl hbl ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hbl; simp)
    (by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro a b ha hb hab l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ q hq₁ hq₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range] at hl₁ hl₂
      obtain ⟨L₁, hL₁, rfl⟩ := List.mem_map.mp hl₁
      obtain ⟨L₂, hL₂, rfl⟩ := List.mem_map.mp hl₂
      obtain ⟨g₁₀, hg₁₀, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨g₂₀, hg₂₀, rfl⟩ := List.mem_map.mp hg₂
      have hgw₁ := ((wellFormedGateLayer_iff _ _).mp (hwf.2.2 L₁ hL₁)).1 g₁₀ hg₁₀
      have hgw₂ := ((wellFormedGateLayer_iff _ _).mp (hwf.2.2 L₂ hL₂)).1 g₂₀ hg₂₀
      have hmem : ∀ (g : GateCode) (o q : ℕ), g.WellFormed w →
          q ∈ gateCodeWires (g.shift o) → o ≤ q ∧ q < o + w := by
        intro g o q hgw hq
        rcases g with ⟨_ | _, t, cs⟩
        · simp only [GateCode.shift, gateCodeWires_eq, List.mem_cons, List.mem_map] at hq
          rcases hq with rfl | ⟨c, hc, rfl⟩
          · have := hgw.2.2 t (List.mem_cons_self ..); omega
          · have := hgw.2.2 c (List.mem_cons_of_mem _ hc); omega
        · simp only [GateCode.shift, gateCodeWires_eq, hgw.2, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hq
          have := hgw.1; omega
      have hb₁ := hmem g₁₀ (1 + a * w) q hgw₁ hq₁
      have hb₂ := hmem g₂₀ (1 + b * w) q hgw₂ hq₂
      have : (a + 1) * w ≤ b * w := Nat.mul_le_mul_right _ hab
      nlinarith)
  have hlhs : ((List.range C.layers.length).map fun s ↦
        blocks.flatMap fun bl ↦ bl.getD s []).flatten = (ampCopiesLayers C k).flatten := by
    congr 1
    simp only [ampCopiesLayers_eq]
    refine List.ext_getElem (by simp) fun s hs _ ↦ ?_
    simp only [List.length_map, List.length_range] at hs
    simp only [List.getElem_map, List.getElem_range, blocks, List.flatMap_map]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simp [hs]), List.getElem_map]
  rw [hlhs] at htr
  rw [htr]
  congr 1
  rw [List.flatMap_map, Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range,
    List.flatMap_map, List.flatMap_map]
  congr 1 with j : 1
  have hflat : ∀ (ls : List (List GateCode)) (o : ℕ),
      (ls.map fun L ↦ L.map (GateCode.shift o)).flatten =
        ls.flatten.map (GateCode.shift o) := fun ls o ↦ by
    induction ls with
    | nil => rfl
    | cons L Ls ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
  rw [hflat C.layers (1 + j.val * w)]
  exact Circuit.ofCodes_map_shift (hblk_le j) hgsC

private lemma qncAmplify_adder_tree_step {w k r : ℕ} (hk1 : 1 ≤ k) (hr : r < ampLevels k)
    (leafVal : ℕ → ℕ) (hleaf_le : ∀ j, leafVal j ≤ 1)
    (hleaf_zero : ∀ j, k ≤ j → leafVal j = 0)
    (Yr : Fin (ampWidth w k) → Bool)
    (hhigh_t : ∀ r' ≤ ampLevels k, r < r' → ∀ idx < ampLeaves k, ∀ b < ampBits k,
      readBit Yr (ampTreeWire w k r' idx b) = false)
    (hhigh_c : ∀ r' < ampLevels k, r ≤ r' → ∀ idx < ampLeaves k, ∀ b ≤ ampBits k,
      readBit Yr (ampCarryWire w k r' idx b) = false)
    (hhigh_const : ∀ q, ampConstBase w k ≤ q → readBit Yr q = false)
    (hsum_r : ∀ idx < 2 ^ (ampLevels k - r),
      ampReadNat Yr (ampTreeWire w k r idx 0) (ampBits k) =
        ∑ t ∈ Finset.range (2 ^ r), leafVal (idx * 2 ^ r + t)) :
    let Ynext := GateCode.classicalRun (ampTreeLevelLayers w k r).flatten Yr
    (∀ r' ≤ ampLevels k, r + 1 < r' → ∀ idx < ampLeaves k, ∀ b < ampBits k,
      readBit Ynext (ampTreeWire w k r' idx b) = false) ∧
    (∀ r' < ampLevels k, r + 1 ≤ r' → ∀ idx < ampLeaves k, ∀ b ≤ ampBits k,
      readBit Ynext (ampCarryWire w k r' idx b) = false) ∧
    (∀ q, ampConstBase w k ≤ q → readBit Ynext q = false) ∧
    (readBit Ynext 0 = readBit Yr 0) ∧
    (∀ idx < 2 ^ (ampLevels k - (r + 1)),
      ampReadNat Ynext (ampTreeWire w k (r + 1) idx 0) (ampBits k) =
        ∑ t ∈ Finset.range (2 ^ (r + 1)), leafVal (idx * 2 ^ (r + 1) + t)) := by
  let M := ampWidth w k
  let L := ampLevels k
  let B := ampBits k
  let N := ampLeaves k
  have hN : N = 2 ^ L := ampLeaves_eq hk1
  have hkN : k ≤ N := le_ampLeaves hk1
  have hBpos : 0 < B := by simp only [B, ampBits_eq]; omega
  let pairs := cappedPow2 (2 * k) (L - 1 - r)
  have hpairs_eq : pairs = 2 ^ (L - 1 - r) := ampTreePairs_eq hk1 hr
  have hpairs2 : 2 * pairs ≤ N := ampTreePairs_mul_two_le hk1 hr
  have hrip_bounds : ∀ idx < pairs,
      ampTreeWire w k r (2 * idx) 0 + B ≤ M ∧
      ampTreeWire w k r (2 * idx + 1) 0 + B ≤ M ∧
      ampCarryWire w k r idx 0 + B + 1 ≤ M ∧
      ampTreeWire w k (r + 1) idx 0 + B ≤ M ∧
      ampTreeWire w k r (2 * idx) 0 + B ≤ ampTreeWire w k r (2 * idx + 1) 0 ∧
      ampTreeWire w k r (2 * idx + 1) 0 + B ≤ ampTreeWire w k (r + 1) idx 0 ∧
      ampTreeWire w k (r + 1) idx 0 + B ≤ ampCarryWire w k r idx 0 := by
    intro idx hidx
    have h1 := ampTreeWire_le_carryBase (w := w) (k := k) (r := r) hr.le
      (by omega : 2 * idx < N) (b := B - 1) (by omega)
    have h2 := ampTreeWire_le_carryBase (w := w) (k := k) (r := r) hr.le
      (by omega : 2 * idx + 1 < N) (b := B - 1) (by omega)
    have h3 := ampTreeWire_le_carryBase (w := w) (k := k) (r := r + 1) hr
      (by omega : idx < N) (b := B - 1) (by omega)
    have h4 := ampCarryWire_le_constBase (w := w) (k := k) hr
      (by omega : idx < N) (b := B) le_rfl
    have h5 := ampCarryBase_lt_width w k
    have h6 := ampConstBase_lt_width w k
    simp only [ampTreeWire_eq, ampCarryWire_eq] at h1 h2 h3 h4 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by nlinarith, ?_, by omega⟩
    have : r * N + (2 * idx + 1) + 1 ≤ (r + 1) * N + idx := by nlinarith
    have : (r * N + (2 * idx + 1) + 1) * B ≤ ((r + 1) * N + idx) * B :=
      Nat.mul_le_mul_right _ this
    nlinarith
  let addBlocks : List (List (List GateCode)) :=
    (List.range pairs).map fun idx ↦
      rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
        (ampTreeWire w k r (2 * idx + 1) 0)
        (ampCarryWire w k r idx 0) (ampTreeWire w k (r + 1) idx 0) B
  have hlen_rip : ∀ a b c s, (rippleAdderLayers a b c s B).length = 5 * B := by
    intro a b c s
    simp only [rippleAdderLayers_eq, List.length_flatMap, fullAdder5_eq, List.length_cons,
      List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    ring
  have htr := ofCodes_transpose_eq_flatMap (m := M) (5 * B) addBlocks
    (fun bl hbl ↦ by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hbl; exact hlen_rip ..)
    (by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ q hq₁ hq₂
      simp only [List.length_range] at hi₁ hi₂
      simp only [List.getElem_range] at hl₁ hl₂
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_iff_getElem.mp hl₁
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_iff_getElem.mp hl₂
      rw [← List.getD_eq_getElem _ [] hs₁] at hg₁
      rw [← List.getD_eq_getElem _ [] hs₂] at hg₂
      have h1 := mem_gateCodeWires_rippleAdder_getD hg₁ hq₁
      have h2 := mem_gateCodeWires_rippleAdder_getD hg₂ hq₂
      have hTree_disj : ∀ r₁ j₁ r₂ j₂, j₁ < N → j₂ < N → (r₁ ≠ r₂ ∨ j₁ ≠ j₂) →
          ¬(ampTreeWire w k r₁ j₁ 0 ≤ q ∧ q < ampTreeWire w k r₁ j₁ 0 + B ∧
            ampTreeWire w k r₂ j₂ 0 ≤ q ∧ q < ampTreeWire w k r₂ j₂ 0 + B) := by
        intro r₁ j₁ r₂ j₂ hj₁ hj₂ hne' ⟨ha1, ha2, hb1, hb2⟩
        simp only [ampTreeWire_eq, add_zero] at ha1 ha2 hb1 hb2
        have heq_slot : r₁ * N + j₁ = r₂ * N + j₂ := by
          by_contra hns
          rcases lt_or_gt_of_ne hns with hlt' | hgt'
          · have : (r₁ * N + j₁ + 1) * B ≤ (r₂ * N + j₂) * B := Nat.mul_le_mul_right _ hlt'
            nlinarith
          · have : (r₂ * N + j₂ + 1) * B ≤ (r₁ * N + j₁) * B := Nat.mul_le_mul_right _ hgt'
            nlinarith
        have hdm := nat_div_mod_inj' hj₁ hj₂ (by omega : j₁ + r₁ * N = j₂ + r₂ * N)
        rcases hne' with h | h
        · exact h hdm.2
        · exact h hdm.1
      have hTC : ∀ r₁ j₁, r₁ ≤ L → j₁ < N →
          ampTreeWire w k r₁ j₁ 0 + B ≤ ampCarryBase w k := fun r₁ j₁ hr₁ hj₁ ↦ by
        have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r₁) hr₁ hj₁ (b := B - 1) (by omega)
        simp only [ampTreeWire_eq] at this ⊢; omega
      have hCge : ∀ j₁, ampCarryBase w k ≤ ampCarryWire w k r j₁ 0 := fun j₁ ↦ by
        simp only [ampCarryWire_eq]; omega
      have hle_r : r ≤ L := hr.le
      have hle_r1 : r + 1 ≤ L := hr
      have h2i1 : 2 * i₁ < N := by omega
      have h2i1p : 2 * i₁ + 1 < N := by omega
      have hi1N : i₁ < N := by omega
      have h2i2 : 2 * i₂ < N := by omega
      have h2i2p : 2 * i₂ + 1 < N := by omega
      have hi2N : i₂ < N := by omega
      have hne_i : i₁ ≠ i₂ := by omega
      have hne_2 : 2 * i₁ ≠ 2 * i₂ := by omega
      have hne_2a : 2 * i₁ ≠ 2 * i₂ + 1 := by omega
      have hne_2b : 2 * i₁ + 1 ≠ 2 * i₂ := by omega
      have hne_2c : 2 * i₁ + 1 ≠ 2 * i₂ + 1 := by omega
      have hne_r : r ≠ r + 1 := by omega
      have hne_r' : r + 1 ≠ r := by omega
      clear hk1 hr leafVal hleaf_le hleaf_zero Yr hhigh_t hhigh_c hhigh_const hsum_r hN hkN
        hpairs_eq hpairs2 hrip_bounds addBlocks hlen_rip hg₁ hg₂ hq₁ hq₂ hi₁ hi₂
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
      · exact hTree_disj r (2 * i₁) r (2 * i₂) h2i1 h2i2 (Or.inr hne_2)
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · exact hTree_disj r (2 * i₁) r (2 * i₂ + 1) h2i1 h2i2p (Or.inr hne_2a)
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · have := hTC r (2 * i₁) hle_r h2i1; have := hCge i₂; omega
      · exact hTree_disj r (2 * i₁) (r + 1) i₂ h2i1 hi2N (Or.inl hne_r)
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · exact hTree_disj r (2 * i₁ + 1) r (2 * i₂) h2i1p h2i2 (Or.inr hne_2b)
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · exact hTree_disj r (2 * i₁ + 1) r (2 * i₂ + 1) h2i1p h2i2p (Or.inr hne_2c)
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · have := hTC r (2 * i₁ + 1) hle_r h2i1p; have := hCge i₂; omega
      · exact hTree_disj r (2 * i₁ + 1) (r + 1) i₂ h2i1p hi2N (Or.inl hne_r)
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · have := hTC r (2 * i₂) hle_r h2i2; have := hCge i₁; omega
      · have := hTC r (2 * i₂ + 1) hle_r h2i2p; have := hCge i₁; omega
      · simp only [ampCarryWire_eq, add_zero] at h1 h2
        have : (r * N + i₁ + 1) * (B + 1) ≤ (r * N + i₂) * (B + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith only [h1, h2, this]
      · have := hTC (r + 1) i₂ hle_r1 hi2N; have := hCge i₁; omega
      · exact hTree_disj (r + 1) i₁ r (2 * i₂) hi1N h2i2 (Or.inl hne_r')
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · exact hTree_disj (r + 1) i₁ r (2 * i₂ + 1) hi1N h2i2p (Or.inl hne_r')
          ⟨h1.1, h1.2, h2.1, h2.2⟩
      · have := hTC (r + 1) i₁ hle_r1 hi1N; have := hCge i₂; omega
      · exact hTree_disj (r + 1) i₁ (r + 1) i₂ hi1N hi2N (Or.inr hne_i)
          ⟨h1.1, h1.2, h2.1, h2.2⟩)
  have hlhs_r : ((List.range (5 * B)).map fun s ↦
        addBlocks.flatMap fun bl ↦ bl.getD s []).flatten =
      (ampTreeLevelLayers w k r).flatten := by
    simp [ampTreeLevelLayers_eq, addBlocks, pairs, B, L, List.flatMap_map]
  rw [hlhs_r, List.flatMap_map] at htr
  have hcl_seq : GateCode.IsClassical M ((List.range pairs).flatMap fun idx ↦
      (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
        (ampTreeWire w k r (2 * idx + 1) 0)
        (ampCarryWire w k r idx 0) (ampTreeWire w k (r + 1) idx 0) B).flatten) :=
    GateCode.IsClassical.flatMap fun idx hidx ↦ by
      rcases hrip_bounds idx (List.mem_range.mp hidx) with ⟨a, b, c, s, ab, bs, sc⟩
      exact isClassical_rippleAdderLayers a b c s (Or.inl ab) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl bs) (Or.inr sc)
  have hcl_lvl : GateCode.IsClassical M (ampTreeLevelLayers w k r).flatten := by
    intro g hg
    obtain ⟨layer, hlayer, hgL⟩ := List.mem_flatten.mp hg
    simp only [ampTreeLevelLayers_eq, List.mem_map, List.mem_range] at hlayer
    obtain ⟨s, _, rfl⟩ := hlayer
    obtain ⟨idx, hidx, hg'⟩ := List.mem_flatMap.mp hgL
    have hidx' := List.mem_range.mp hidx
    have hmem_flat : g ∈ (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
        (ampTreeWire w k r (2 * idx + 1) 0) (ampCarryWire w k r idx 0)
        (ampTreeWire w k (r + 1) idx 0) B).flatten := by
      by_cases hs : s < (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
          (ampTreeWire w k r (2 * idx + 1) 0) (ampCarryWire w k r idx 0)
          (ampTreeWire w k (r + 1) idx 0) B).length
      · rw [List.getD_eq_getElem _ _ hs] at hg'
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hs, hg'⟩
      · rw [List.getD_eq_default _ _ (not_lt.mp hs)] at hg'; simp at hg'
    exact hcl_seq g (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx', hmem_flat⟩)
  have hrun_eq : GateCode.classicalRun (ampTreeLevelLayers w k r).flatten Yr =
      (List.range pairs).foldl (fun z idx ↦
        GateCode.classicalRun (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
          (ampTreeWire w k r (2 * idx + 1) 0) (ampCarryWire w k r idx 0)
          (ampTreeWire w k (r + 1) idx 0) B).flatten z) Yr := by
    rw [← GateCode.classicalRun_flatMap]
    exact classicalRun_eq_of_matrix_eq hcl_lvl hcl_seq htr Yr
  have hfold : ∀ p' ≤ pairs,
      let Z := (List.range p').foldl (fun z idx ↦
        GateCode.classicalRun (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
          (ampTreeWire w k r (2 * idx + 1) 0) (ampCarryWire w k r idx 0)
          (ampTreeWire w k (r + 1) idx 0) B).flatten z) Yr
      (∀ q, (∀ idx < p', ¬(ampTreeWire w k (r + 1) idx 0 ≤ q ∧
          q < ampTreeWire w k (r + 1) idx 0 + B)) →
        (∀ idx < p', ¬(ampCarryWire w k r idx 0 + 1 ≤ q ∧
          q < ampCarryWire w k r idx 0 + B + 1)) →
        readBit Z q = readBit Yr q) ∧
      (∀ idx < p',
        ampReadNat Z (ampTreeWire w k (r + 1) idx 0) B =
          ∑ t ∈ Finset.range (2 ^ (r + 1)), leafVal (idx * 2 ^ (r + 1) + t)) := by
    intro p'
    induction p' with
    | zero =>
      intro _
      dsimp only
      rw [List.range_zero, List.foldl_nil]
      exact ⟨fun _ _ _ ↦ rfl, fun _ h ↦ by omega⟩
    | succ idx ihp =>
      intro hidx_le
      rcases ihp (by omega) with ⟨hpres_p, hsum_p⟩
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Z := (List.range idx).foldl (fun z idx' ↦
        GateCode.classicalRun (rippleAdderLayers (ampTreeWire w k r (2 * idx') 0)
          (ampTreeWire w k r (2 * idx' + 1) 0) (ampCarryWire w k r idx' 0)
          (ampTreeWire w k (r + 1) idx' 0) B).flatten z) Yr
      rcases hrip_bounds idx (by omega) with ⟨a, b, c, s, ab, bs, sc⟩
      have hZ_s0 : ∀ bit < B, readBit Z (ampTreeWire w k (r + 1) idx 0 + bit) = false := by
        intro bit hbit
        rw [hpres_p _ (fun j hj h ↦ ?_) (fun j hj h ↦ ?_)]
        · exact hhigh_t (r + 1) hr (by omega) idx (by omega) bit hbit
        · simp only [ampTreeWire_eq, add_zero] at h
          have : ((r + 1) * N + j + 1) * B ≤ ((r + 1) * N + idx) * B :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith only [h, hbit, this]
        · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r + 1) hr
            (by omega : idx < N) hbit
          simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
      have hZ_c0 : ∀ bit ≤ B, readBit Z (ampCarryWire w k r idx 0 + bit) = false := by
        intro bit hbit
        rw [hpres_p _ (fun j hj h ↦ ?_) (fun j hj h ↦ ?_)]
        · exact hhigh_c r hr le_rfl idx (by omega) bit hbit
        · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r + 1) hr
            (by omega : j < N) (b := B - 1) (by omega)
          simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
        · simp only [ampCarryWire_eq, add_zero] at h
          have : (r * N + j + 1) * (B + 1) ≤ (r * N + idx) * (B + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith only [h, hbit, this]
      have hrip := classicalRun_rippleAdderLayers a b c s (Or.inl ab) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl bs) (Or.inr sc) Z hZ_s0 hZ_c0
      have hZa : ampReadNat Z (ampTreeWire w k r (2 * idx) 0) B =
          ampReadNat Yr (ampTreeWire w k r (2 * idx) 0) B := by
        simp only [ampReadNat_eq]
        refine Finset.sum_congr rfl fun bit hbit ↦ ?_
        have hbit' := Finset.mem_range.mp hbit
        rw [hpres_p _ (fun j hj h ↦ ?_) (fun j hj h ↦ ?_)]
        · simp only [ampTreeWire_eq, add_zero] at h
          have h1 : r * N + 2 * idx + 1 ≤ (r + 1) * N + j := by nlinarith only [hpairs2, hidx_le]
          have h2 : (r * N + 2 * idx + 1) * B ≤ ((r + 1) * N + j) * B :=
            Nat.mul_le_mul_right _ h1
          nlinarith only [h, hbit', h2]
        · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r) hr.le
            (by omega : 2 * idx < N) hbit'
          simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
      have hZb : ampReadNat Z (ampTreeWire w k r (2 * idx + 1) 0) B =
          ampReadNat Yr (ampTreeWire w k r (2 * idx + 1) 0) B := by
        simp only [ampReadNat_eq]
        refine Finset.sum_congr rfl fun bit hbit ↦ ?_
        have hbit' := Finset.mem_range.mp hbit
        rw [hpres_p _ (fun j hj h ↦ ?_) (fun j hj h ↦ ?_)]
        · simp only [ampTreeWire_eq, add_zero] at h
          have h1 : r * N + (2 * idx + 1) + 1 ≤ (r + 1) * N + j := by
            nlinarith only [hpairs2, hidx_le]
          have h2 : (r * N + (2 * idx + 1) + 1) * B ≤ ((r + 1) * N + j) * B :=
            Nat.mul_le_mul_right _ h1
          nlinarith only [h, hbit', h2]
        · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r) hr.le
            (by omega : 2 * idx + 1 < N) hbit'
          simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
      refine ⟨fun q hq1 hq2 ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hrip.1 q (hq1 idx (by omega)) (hq2 idx (by omega)),
          hpres_p q (fun j hj' ↦ hq1 j (by omega)) (fun j hj' ↦ hq2 j (by omega))]
      · by_cases hji : j = idx
        · subst hji
          have hpow2 : 2 * 2 ^ (L - 1 - r) = 2 ^ (L - r) := by
            rw [show L - r = (L - 1 - r) + 1 by omega, pow_succ, mul_comm]
          have h2j0 : 2 * j < 2 ^ (L - r) := by omega
          have h2j1 : 2 * j + 1 < 2 ^ (L - r) := by omega
          have hsum_idx : ampReadNat Yr (ampTreeWire w k r (2 * j) 0) B +
              ampReadNat Yr (ampTreeWire w k r (2 * j + 1) 0) B =
              ∑ t ∈ Finset.range (2 ^ (r + 1)), leafVal (j * 2 ^ (r + 1) + t) := by
            rw [hsum_r (2 * j) h2j0, hsum_r (2 * j + 1) h2j1,
              show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; ring,
              Finset.sum_range_add]
            congr 1
            · refine Finset.sum_congr rfl fun t _ ↦ ?_
              congr 1; ring
            · refine Finset.sum_congr rfl fun t _ ↦ ?_
              congr 1; ring
          have hsum_lt : ∑ t ∈ Finset.range (2 ^ (r + 1)),
              leafVal (j * 2 ^ (r + 1) + t) < 2 ^ B := by
            have hle_k : ∑ t ∈ Finset.range (2 ^ (r + 1)),
                leafVal (j * 2 ^ (r + 1) + t) ≤ k := by
              let sh : ℕ ↪ ℕ := ⟨fun t ↦ j * 2 ^ (r + 1) + t, fun _ _ h ↦ by dsimp only at h; omega⟩
              have hsub : ((Finset.range (2 ^ (r + 1))).map sh).filter (· < k) ⊆
                  Finset.range k := fun x hx ↦
                Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
              calc
                ∑ t ∈ Finset.range (2 ^ (r + 1)), leafVal (j * 2 ^ (r + 1) + t)
                    = ∑ x ∈ (Finset.range (2 ^ (r + 1))).map sh, leafVal x := by
                      rw [Finset.sum_map]; rfl
                _ = ∑ x ∈ ((Finset.range (2 ^ (r + 1))).map sh).filter (· < k),
                      leafVal x := by
                    rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl fun x _ ↦ ?_
                    by_cases hxk : x < k
                    · simp [hxk]
                    · simp [hxk, hleaf_zero x (not_lt.mp hxk)]
                _ ≤ ∑ _x ∈ Finset.range k, 1 :=
                    Finset.sum_le_sum_of_subset hsub |>.trans
                      (Finset.sum_le_sum fun x _ ↦ hleaf_le x)
                _ = k := by simp
            exact lt_of_le_of_lt hle_k (k_lt_two_pow_ampBits hk1)
          have hcar := hrip.2
          rw [hZa, hZb, hsum_idx] at hcar
          have hcf : readBit (GateCode.classicalRun (rippleAdderLayers
              (ampTreeWire w k r (2 * j) 0) (ampTreeWire w k r (2 * j + 1) 0)
              (ampCarryWire w k r j 0) (ampTreeWire w k (r + 1) j 0) B).flatten Z)
              (ampCarryWire w k r j 0 + B) = false := by
            cases hc : readBit _ (ampCarryWire w k r j 0 + B)
            · rfl
            · simp only [hc, ↓reduceIte] at hcar; omega
          simpa only [hcf, Bool.false_eq_true, ↓reduceIte, add_zero] using hcar
        · rw [← hsum_p j (by omega)]
          simp only [ampReadNat_eq]
          refine Finset.sum_congr rfl fun bit hbit ↦ ?_
          have hbit' := Finset.mem_range.mp hbit
          rw [hrip.1 _ (fun h ↦ ?_) (fun h ↦ ?_)]
          · simp only [ampTreeWire_eq, add_zero] at h
            have : ((r + 1) * N + j + 1) * B ≤ ((r + 1) * N + idx) * B :=
              Nat.mul_le_mul_right _ (by omega)
            nlinarith only [h, hbit', this]
          · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r + 1) hr
              (by omega : j < N) hbit'
            simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
  rcases hfold pairs le_rfl with ⟨hpres_all, hsum_all⟩
  dsimp only
  rw [hrun_eq]
  refine ⟨fun r' hr' hgt idx hidx b hb ↦ ?_, fun r' hr' hge idx hidx b hb ↦ ?_,
    fun q hq ↦ ?_, ?_, fun idx hidx ↦ ?_⟩
  · rw [hpres_all _ (fun j hj h ↦ ?_) (fun j _ h ↦ ?_)]
    · exact hhigh_t r' hr' (by omega) idx hidx b hb
    · simp only [ampTreeWire_eq, add_zero] at h
      have h1 : (r + 1) * N + j + 1 ≤ r' * N + idx := by nlinarith only [hgt, hpairs2, hj]
      have h2 : ((r + 1) * N + j + 1) * B ≤ (r' * N + idx) * B := Nat.mul_le_mul_right _ h1
      nlinarith only [h, hb, h2]
    · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r') hr' hidx hb
      simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
  · rw [hpres_all _ (fun j hj h ↦ ?_) (fun j hj h ↦ ?_)]
    · exact hhigh_c r' hr' (by omega) idx hidx b hb
    · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r + 1) hr
        (by omega : j < N) (b := B - 1) (by omega)
      simp only [ampTreeWire_eq, ampCarryWire_eq] at this h; omega
    · simp only [ampCarryWire_eq, add_zero] at h
      have h1 : r * N + j + 1 ≤ r' * N + idx := by nlinarith only [hge, hpairs2, hj]
      have h2 : (r * N + j + 1) * (B + 1) ≤ (r' * N + idx) * (B + 1) := Nat.mul_le_mul_right _ h1
      nlinarith only [h, hb, h2]
  · rw [hpres_all _ (fun j hj h ↦ ?_) (fun j hj h ↦ ?_)]
    · exact hhigh_const q hq
    · have := ampTreeWire_le_carryBase (w := w) (k := k) (r := r + 1) hr
        (by omega : j < N) (b := B - 1) (by omega)
      simp only [ampTreeWire_eq, ampConstBase_eq] at this h hq; omega
    · have := ampCarryWire_le_constBase (w := w) (k := k) hr (by omega : j < N) (b := B) le_rfl
      simp only [ampCarryWire_eq] at this h; omega
  · rw [hpres_all _ (fun j _ h ↦ ?_) (fun j _ h ↦ ?_)]
    · simp only [ampTreeWire_eq, ampTreeBase_eq] at h; omega
    · simp only [ampCarryWire_eq, ampCarryBase_eq, ampTreeBase_eq] at h; omega
  · exact hsum_all idx (by rwa [hpairs_eq, show L - 1 - r = L - (r + 1) by omega])

private lemma qncAmplify_post_bit {w k ℓ : ℕ} (hwpos : 0 < w) (hk1 : 1 ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k)
    (hblk_le : ∀ j : Fin k, 1 + j.val * w + w ≤ ampWidth w k)
    (Y : Fin (ampWidth w k) → Bool)
    (hY_0_false : readBit Y 0 = false)
    (hYhigh : ∀ q, ampTreeBase w k ≤ q → readBit Y q = false) :
    let postLayers : List (List GateCode) :=
      [ampCopyOutLayer w k] ++ ampAdderTreeLayers w k ++ ampThresholdLayers w k ℓ
    let blk (j : Fin k) : Fin w ↪ Fin (ampWidth w k) := blockEmb (1 + j.val * w) (hblk_le j)
    readBit (GateCode.classicalRun postLayers.flatten Y) 0 =
      decide (ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ Y (blk j ⟨0, hwpos⟩) = true).card) := by
  dsimp only
  let M := ampWidth w k
  let L := ampLevels k
  let B := ampBits k
  let N := ampLeaves k
  let blk (j : Fin k) : Fin w ↪ Fin M := blockEmb (1 + j.val * w) (hblk_le j)
  have hN : N = 2 ^ L := ampLeaves_eq hk1
  have hkN : k ≤ N := le_ampLeaves hk1
  have hBpos : 0 < B := by simp only [B, ampBits_eq]; omega
  have hMpos : 0 < M := by
    simp only [M, ampWidth_eq, ampThreshCarryBase_eq, ampThreshSumBase_eq, ampConstBase_eq,
      ampCarryBase_eq,
      ampTreeBase_eq]; omega
  simp only [List.flatten_append, GateCode.classicalRun_append]
  -- 3a: `ampCopyOutLayer`
  set Y₀ := GateCode.classicalRun [ampCopyOutLayer w k].flatten Y
  have hcl_co : GateCode.IsClassical M [ampCopyOutLayer w k].flatten := by
    intro g hg
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ampCopyOutLayer_eq,
      List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    have h1 : 1 + j * w < ampTreeBase w k := by
      have : (j + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hj
      simp only [ampTreeBase_eq]; nlinarith
    have h2 : ampTreeWire w k 0 j 0 < M :=
      lt_of_lt_of_le (ampTreeWire_le_carryBase (w := w) (k := k) (r := 0) (Nat.zero_le _)
        (lt_of_lt_of_le hj hkN) hBpos) (ampCarryBase_lt_width w k).le
    have h3 : ampTreeBase w k ≤ ampTreeWire w k 0 j 0 := by simp only [ampTreeWire_eq]; omega
    have htb : ampTreeBase w k < M := by
      have := ampCarryBase_lt_width w k; simp only [ampCarryBase_eq] at this; omega
    refine ⟨rfl, by simp, by simp; omega, fun q hq ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega
  have hY₀_read : ∀ q, readBit Y₀ q =
      if ∃ j < k, q = ampTreeWire w k 0 j 0 then
        readBit Y (1 + ((q - ampTreeBase w k) / B) * w)
      else readBit Y q := by
    intro q
    have hnr : ∀ g ∈ [ampCopyOutLayer w k].flatten,
        ∀ g' ∈ [ampCopyOutLayer w k].flatten, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ampCopyOutLayer_eq,
        List.mem_map, List.mem_range] at hg hg'
      obtain ⟨j, _, rfl⟩ := hg; obtain ⟨j', hj', rfl⟩ := hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have : (j' + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hj'
      simp only [ampTreeWire_eq, ampTreeBase_eq]; nlinarith
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_co hnr]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ampCopyOutLayer_eq,
      List.foldl_map]
    by_cases hq : ∃ j < k, q = ampTreeWire w k 0 j 0
    · obtain ⟨j₀, hj₀, rfl⟩ := hq
      rw [ite_eq_left ⟨j₀, hj₀, rfl⟩,
        GateCode.foldl_xor_range k j₀ _ _ fun j _ hne ↦ ?_]
      · have hzero : readBit Y (ampTreeWire w k 0 j₀ 0) = false :=
          hYhigh _ (by simp only [ampTreeWire_eq]; omega)
        have hdiv : (ampTreeWire w k 0 j₀ 0 - ampTreeBase w k) / B = j₀ := by
          simp only [ampTreeWire_eq, zero_mul, zero_add, add_zero, Nat.add_sub_cancel_left]
          exact Nat.mul_div_cancel j₀ hBpos
        rw [hzero, hdiv]; simp [hj₀]
      · have hne' : ampTreeWire w k 0 j₀ 0 ≠ ampTreeWire w k 0 j 0 := fun heq ↦ by
          simp only [ampTreeWire_eq, zero_mul, zero_add, add_zero] at heq
          have : j₀ * B = j * B := by dsimp only [B] at *; omega
          exact hne (Nat.eq_of_mul_eq_mul_right hBpos this).symm
        simp [hne']
    · rw [ite_eq_right hq, GateCode.foldl_xor_range k k _ _ fun j hj _ ↦ ?_]
      · simp
      · have hne' : q ≠ ampTreeWire w k 0 j 0 := fun h ↦ hq ⟨j, hj, h⟩
        simp [hne']
  -- 3b: Binary adder tree induction across levels `r = 0 .. L`
  let leafVal (j : ℕ) : ℕ :=
    if hj : j < k then (if Y (blk ⟨j, hj⟩ ⟨0, hwpos⟩) then 1 else 0) else 0
  have hleaf_le : ∀ j, leafVal j ≤ 1 := fun j ↦ by unfold leafVal; split_ifs <;> omega
  have hleaf_zero : ∀ j, k ≤ j → leafVal j = 0 := fun j hj ↦ by
    unfold leafVal; simp [not_lt.mpr hj]
  have htree : ∀ r ≤ L,
      let Yr := GateCode.classicalRun
        ((List.range r).flatMap (ampTreeLevelLayers w k)).flatten Y₀
      (∀ r' ≤ L, r < r' → ∀ idx < N, ∀ b < B, readBit Yr (ampTreeWire w k r' idx b) = false) ∧
      (∀ r' < L, r ≤ r' → ∀ idx < N, ∀ b ≤ B, readBit Yr (ampCarryWire w k r' idx b) = false) ∧
      (∀ q, ampConstBase w k ≤ q → readBit Yr q = false) ∧
      (readBit Yr 0 = readBit Y 0) ∧
      (∀ idx < 2 ^ (L - r),
        ampReadNat Yr (ampTreeWire w k r idx 0) B =
          ∑ t ∈ Finset.range (2 ^ r), leafVal (idx * 2 ^ r + t)) := by
    intro r
    induction r with
    | zero =>
      intro _
      dsimp only
      rw [List.range_zero, List.flatMap_nil, List.flatten_nil, GateCode.classicalRun_nil]
      refine ⟨fun r' _ hr' idx hidx b hb ↦ ?_, fun r' _ _ idx hidx b hb ↦ ?_,
        fun q hq ↦ ?_, ?_, fun idx hidx ↦ ?_⟩
      · rw [hY₀_read, ite_eq_right, hYhigh _ (by simp only [ampTreeWire_eq]; omega)]
        rintro ⟨j, hj, heq⟩
        simp only [ampTreeWire_eq, zero_mul, zero_add, add_zero] at heq
        have h1 : (j + 1) * B ≤ N * B := Nat.mul_le_mul_right _ (by omega)
        have h2 : N * B ≤ (r' * N + idx) * B :=
          Nat.mul_le_mul_right _ (by nlinarith : N ≤ r' * N + idx)
        nlinarith only [heq, hb, h1, h2]
      · rw [hY₀_read, ite_eq_right, hYhigh _ (by
          simp only [ampCarryWire_eq, ampCarryBase_eq]; omega)]
        rintro ⟨j, hj, heq⟩
        have := ampTreeWire_le_carryBase (w := w) (k := k) (r := 0) (Nat.zero_le _)
          (lt_of_lt_of_le hj hkN) hBpos
        simp only [ampCarryWire_eq] at heq; omega
      · rw [hY₀_read, ite_eq_right, hYhigh _ (by
          simp only [ampConstBase_eq, ampCarryBase_eq] at hq; omega)]
        rintro ⟨j, hj, heq⟩
        have := ampTreeWire_le_carryBase (w := w) (k := k) (r := 0) (Nat.zero_le _)
          (lt_of_lt_of_le hj hkN) hBpos
        simp only [ampConstBase_eq] at hq; omega
      · rw [hY₀_read, ite_eq_right]
        rintro ⟨j, _, heq⟩; simp only [ampTreeWire_eq, ampTreeBase_eq] at heq; omega
      · simp only [pow_zero, Finset.range_one, Finset.sum_singleton, mul_one, add_zero]
        simp only [ampReadNat_eq]
        have hrest : ∑ b ∈ Finset.range (B - 1),
            (if readBit Y₀ (ampTreeWire w k 0 idx 0 + (b + 1)) = true then 2 ^ (b + 1) else 0) =
            0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb' := Finset.mem_range.mp hb
          have hnot : ¬∃ j < k, ampTreeWire w k 0 idx 0 + (b + 1) = ampTreeWire w k 0 j 0 := by
            rintro ⟨j, _, heq⟩
            simp only [ampTreeWire_eq, zero_mul, zero_add, add_zero] at heq
            have hmod := congrArg (· % B)
              (by dsimp only [B] at *; omega : idx * B + (b + 1) = j * B)
            rw [Nat.mul_mod_left, mul_comm idx B, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          rw [hY₀_read, ite_eq_right hnot, hYhigh _ (by simp only [ampTreeWire_eq]; omega)]
          simp
        have hB1 : B = (B - 1) + 1 := by omega
        conv_lhs => rw [hB1, Finset.sum_range_succ']
        rw [hrest, zero_add, pow_zero, add_zero, hY₀_read]
        by_cases hidxk : idx < k
        · have hex : ∃ j < k, ampTreeWire w k 0 idx 0 = ampTreeWire w k 0 j 0 := ⟨idx, hidxk, rfl⟩
          rw [ite_eq_left hex]
          have hdiv : (ampTreeWire w k 0 idx 0 - ampTreeBase w k) / B = idx := by
            simp only [ampTreeWire_eq, zero_mul, zero_add, add_zero, Nat.add_sub_cancel_left]
            exact Nat.mul_div_cancel idx hBpos
          rw [hdiv]
          have hbit : readBit Y (1 + idx * w) = Y (blk ⟨idx, hidxk⟩ ⟨0, hwpos⟩) := by
            rw [readBit_of_lt Y (by have h := hblk_le ⟨idx, hidxk⟩; dsimp only at h; omega)]
            congr 1; ext; change 1 + idx * w = 0 + (1 + idx * w); omega
          rw [hbit]; simp [leafVal, hidxk]
        · have hnot : ¬∃ j < k, ampTreeWire w k 0 idx 0 = ampTreeWire w k 0 j 0 := by
            rintro ⟨j, hj, heq⟩
            simp only [ampTreeWire_eq, zero_mul, zero_add, add_zero] at heq
            have := Nat.eq_of_mul_eq_mul_right hBpos
              (by dsimp only [B] at *; omega : idx * B = j * B)
            omega
          rw [ite_eq_right hnot, hYhigh _ (by simp only [ampTreeWire_eq]; omega)]
          simp [leafVal, hidxk]
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨hhigh_t, hhigh_c, hhigh_const, hzero0, hsum_r⟩
      dsimp only
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatten_append,
        GateCode.classicalRun_append]
      have hstep := qncAmplify_adder_tree_step (w := w) hk1 hr leafVal hleaf_le hleaf_zero _
        hhigh_t hhigh_c hhigh_const hsum_r
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1.trans hzero0, hstep.2.2.2.2⟩
  rcases htree L le_rfl with ⟨_, _, hYL_const, hYL_0, hYL_root⟩
  set YL := GateCode.classicalRun (ampAdderTreeLayers w k).flatten Y₀
  change ∀ q, ampConstBase w k ≤ q → readBit YL q = false at hYL_const
  change readBit YL 0 = readBit Y 0 at hYL_0
  have hroot_sum : ampReadNat YL (ampTreeWire w k L 0 0) B =
      (Finset.univ.filter fun j : Fin k ↦ Y (blk j ⟨0, hwpos⟩) = true).card := by
    have hr0 := hYL_root 0 (by simp)
    simp only [zero_mul, zero_add] at hr0
    change ampReadNat YL (ampTreeWire w k L 0 0) B = _ at hr0
    rw [hr0, Finset.card_filter]
    have hsub : Finset.range k ⊆ Finset.range (2 ^ L) :=
      Finset.range_mono (by rw [← hN]; exact hkN)
    rw [← Finset.sum_subset hsub (fun t _ htk ↦ by
      simp only [Finset.mem_range, not_lt] at htk; simp [leafVal, not_lt.mpr htk])]
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ leafVal t) k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [leafVal, j.isLt]
  -- 3c: `ampThresholdLayers`: init `c = 2^B - ℓ`, add to root, copy carry-out to wire `0`
  simp only [ampThresholdLayers_eq, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, GateCode.classicalRun_append]
  let c := cappedPow2 (4 * k + 4) B - ℓ
  have h2B : cappedPow2 (4 * k + 4) B = 2 ^ B := two_pow_ampBits_eq hk1
  have hc_eq : c = 2 ^ B - ℓ := by simp [c, h2B]
  have hc_lt : c < 2 ^ B := by have := k_lt_two_pow_ampBits hk1; dsimp only [B] at *; omega
  let initC : List GateCode :=
    ((List.range B).filter fun b ↦
      decide ((c / cappedPow2 (4 * k + 4) b) % 2 = 1)).map fun b ↦
      (false, ampConstBase w k + b, [])
  have hcl_initC : GateCode.IsClassical M initC := fun g hg ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
    exact ⟨rfl, by simp, by simp, fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [M, ampWidth_eq, ampThreshCarryBase_eq, ampThreshSumBase_eq]; omega⟩
  set Yc := GateCode.classicalRun initC YL
  have hYc_read : ∀ q, readBit Yc q =
      if ampConstBase w k ≤ q ∧ q < ampConstBase w k + B then
        decide ((c / 2 ^ (q - ampConstBase w k)) % 2 = 1)
      else readBit YL q := by
    intro q
    have hnr : ∀ g ∈ initC, ∀ g' ∈ initC, g.2.1 ∉ g'.2.2 := by
      intro _ _ g' hg'; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_initC hnr]
    simp only [initC, List.foldl_map, GateCode.target_mk, GateCode.controls_mk,
      List.all_nil, Bool.and_true]
    rw [foldl_xor_eq_decide (fun bit ↦ ampConstBase w k + bit)
      (fun _ _ h ↦ by dsimp only at h; omega) q _ ((List.nodup_range).filter _)]
    by_cases hqC : ampConstBase w k ≤ q ∧ q < ampConstBase w k + B
    · rw [ite_eq_left hqC, hYL_const q hqC.1, Bool.false_xor]
      set b₀ := q - ampConstBase w k
      have hb₀ : b₀ < B := by omega
      have hcapb : cappedPow2 (4 * k + 4) b₀ = 2 ^ b₀ := by
        have hle : 2 ^ b₀ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [← h2B] at hle
        have hle' : 2 ^ b₀ ≤ 4 * k + 4 :=
          le_trans hle (by rw [cappedPow2_eq]; exact min_le_left _ _)
        rw [cappedPow2_eq, min_eq_right hle']
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨bit, ⟨_, hdiv⟩, hqbit⟩
        have hbe : bit = b₀ := by omega
        subst hbe; rwa [hcapb] at hdiv
      · intro hdiv
        exact ⟨b₀, ⟨hb₀, by rwa [hcapb]⟩, by omega⟩
    · rw [ite_eq_right hqC]
      have hnot : ¬∃ bit ∈ (List.range B).filter (fun b ↦
          decide ((c / cappedPow2 (4 * k + 4) b) % 2 = 1)), q = ampConstBase w k + bit := by
        rintro ⟨bit, hbit, hqbit⟩
        have := List.mem_range.mp (List.mem_filter.mp hbit).1
        exact hqC ⟨by omega, by omega⟩
      rw [decide_eq_false hnot, Bool.xor_false]
  have hYc_root : ampReadNat Yc (ampTreeWire w k L 0 0) B =
      (Finset.univ.filter fun j : Fin k ↦ Y (blk j ⟨0, hwpos⟩) = true).card := by
    rw [← hroot_sum]
    simp only [ampReadNat_eq]
    refine Finset.sum_congr rfl fun bit hbit ↦ ?_
    have hbit' := Finset.mem_range.mp hbit
    have hlt := ampTreeWire_le_carryBase (w := w) (k := k) (r := L) le_rfl
      (lt_of_lt_of_le hk1 hkN) hbit'
    have hnot : ¬(ampConstBase w k ≤ ampTreeWire w k L 0 0 + bit ∧
        ampTreeWire w k L 0 0 + bit < ampConstBase w k + B) := by
      simp only [ampTreeWire_eq, ampConstBase_eq] at hlt ⊢
      dsimp only [B] at *; omega
    rw [hYc_read, ite_eq_right hnot]
  have hYc_c : ampReadNat Yc (ampConstBase w k) B = c :=
    ampReadNat_const_bits hc_lt Yc fun b hb ↦ by
      rw [hYc_read, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hroot_lt_const : ampTreeWire w k L 0 0 + B ≤ ampConstBase w k := by
    have := ampTreeWire_le_carryBase (w := w) (k := k) (r := L) le_rfl
      (lt_of_lt_of_le hk1 hkN) (b := B - 1) (by omega)
    simp only [ampTreeWire_eq, ampConstBase_eq] at this ⊢; simp only [B] at *; omega
  have hrip_th := classicalRun_rippleAdderLayers
    (m := M) (aBase := ampTreeWire w k L 0 0) (bBase := ampConstBase w k)
    (cBase := ampThreshCarryBase w k) (sBase := ampThreshSumBase w k) (B := B)
    (by simp only [M, ampWidth_eq, ampThreshCarryBase_eq,
      ampThreshSumBase_eq]; simp only [B]; omega)
    (by simp only [M, ampWidth_eq, ampThreshCarryBase_eq,
      ampThreshSumBase_eq]; simp only [B]; omega)
    (by simp only [M, ampWidth_eq, ampThreshCarryBase_eq,
      ampThreshSumBase_eq]; simp only [B]; omega)
    (by simp only [M, ampWidth_eq, ampThreshCarryBase_eq,
      ampThreshSumBase_eq]; simp only [B]; omega)
    (Or.inl hroot_lt_const)
    (Or.inl (by simp only [ampThreshCarryBase_eq, ampThreshSumBase_eq]; simp only [B]; omega))
    (Or.inl (by simp only [ampThreshSumBase_eq]; simp only [B]; omega))
    (Or.inl (by simp only [ampThreshCarryBase_eq, ampThreshSumBase_eq]; simp only [B]; omega))
    (Or.inl (by simp only [ampThreshSumBase_eq]; simp only [B]; omega))
    (Or.inr (by simp only [ampThreshCarryBase_eq]; simp only [B]; omega))
    Yc
    (fun b _ ↦ by
      rw [hYc_read, ite_eq_right (by simp only [ampThreshSumBase_eq]; simp only [B]; omega),
        hYL_const _ (by simp only [ampThreshSumBase_eq]; omega)])
    (fun b _ ↦ by
      rw [hYc_read,
        ite_eq_right (by simp only [ampThreshCarryBase_eq,
          ampThreshSumBase_eq]; simp only [B]; omega),
        hYL_const _ (by simp only [ampThreshCarryBase_eq, ampThreshSumBase_eq]; omega)])
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true]
  set Yt := GateCode.classicalRun (rippleAdderLayers
      (ampTreeWire w k L 0 0) (ampConstBase w k) (ampThreshCarryBase w k)
      (ampThreshSumBase w k) B).flatten Yc
  have hzero_th : readBit Yt 0 = false := by
    rw [hrip_th.1 0
        (by simp only [ampThreshSumBase_eq, ampConstBase_eq, ampCarryBase_eq,
          ampTreeBase_eq]; omega)
      (by simp only [ampThreshCarryBase_eq, ampThreshSumBase_eq, ampConstBase_eq, ampCarryBase_eq,
        ampTreeBase_eq]; omega),
      hYc_read, ite_eq_right (by
        simp only [ampConstBase_eq, ampCarryBase_eq, ampTreeBase_eq]; omega),
      hYL_0, hY_0_false]
  rw [hzero_th, Bool.false_xor]
  have hsum_th := hrip_th.2
  change ampReadNat Yt (ampThreshSumBase w k) B +
      (if readBit Yt (ampThreshCarryBase w k + B) = true then 2 ^ B else 0) =
      ampReadNat Yc (ampTreeWire w k L 0 0) B + ampReadNat Yc (ampConstBase w k) B at hsum_th
  rw [hYc_root, hYc_c, hc_eq] at hsum_th
  have hlt_s := ampReadNat_lt_two_pow Yt (ampThreshSumBase w k) B
  have hkB : k < 2 ^ B := k_lt_two_pow_ampBits hk1
  have hcard_le : (Finset.univ.filter fun j : Fin k ↦ Y (blk j ⟨0, hwpos⟩) = true).card ≤ k :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k)
  dsimp only [blk] at hsum_th hcard_le
  cases hcb : readBit Yt (ampThreshCarryBase w k + B)
  · simp only [hcb, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum_th
    exact (decide_eq_false (by omega)).symm
  · simp only [hcb, ↓reduceIte] at hsum_th
    exact (decide_eq_true (by omega)).symm

/-- Exact acceptance-probability soundness of `qncAmplify`:
`(qncAmplify C x k ℓ).acceptProb [] = binomTail k ℓ (C.acceptProb x)`. -/
theorem acceptProb_qncAmplify {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (k ℓ : ℕ) :
    (qncAmplify C x k ℓ).acceptProb [] = binomTail k ℓ (C.acceptProb x) := by
  have hwf := (LayeredCircuit.wellFormed_iff _ _).mp hC
  have hwpos : 0 < C.width := hwf.2.1
  simp only [qncAmplify_eq]
  split_ifs with h0 hk
  · subst h0
    rw [binomTail_zero, LayeredCircuit.acceptProb_eq, Cslib.Quantum.acceptProb]
    have hcl : GateCode.IsClassical 1 [[(false, 0, [])]].flatten := fun g hg ↦ by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at hg
      subst hg; exact ⟨rfl, by simp [GateCode.WellFormed]⟩
    rw [Circuit.run_ofCodes hcl, measureProb]
    have hrun : GateCode.classicalRun [[(false, 0, [])]].flatten (inputState 1 []) =
        fun _ ↦ true := by
      refine funext_readBit fun q ↦ ?_
      by_cases hq : q < 1
      · have hq0 : q = 0 := by omega
        subst hq0
        rw [List.flatten_cons, List.flatten_nil, List.append_nil, GateCode.classicalRun_cons,
          GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
          readBit_inputState_of_le (Nat.zero_le _), readBit_of_lt _ hq]
        decide
      · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]
    rw [hrun]
    have hmem : (fun _ : Fin 1 ↦ true) ∈ accepting 1 := by rw [mem_accepting Nat.zero_lt_one]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ true)]
    · simp [ket_apply]
    · intro y _ hy; simp [ket_apply, hy]
    · intro h; exact absurd hmem h
  · rw [binomTail_gt hk, LayeredCircuit.acceptProb_eq, Cslib.Quantum.acceptProb,
      List.flatten_nil, Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [mem_accepting Nat.zero_lt_one] at hy
    have hne : y ≠ inputState 1 [] := fun h ↦ by
      have h0' := congrFun h ⟨0, Nat.zero_lt_one⟩
      rw [hy] at h0'
      simp [inputState] at h0'
    simp [ket_apply, hne]
  · have hk1 : 1 ≤ k := by omega
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓk : ℓ ≤ k := by omega
    let w := C.width
    let M := ampWidth w k
    let B := ampBits k
    have hMpos : 0 < M := by
      simp only [M, ampWidth_eq, ampThreshCarryBase_eq, ampThreshSumBase_eq, ampConstBase_eq,
        ampCarryBase_eq,
        ampTreeBase_eq]; omega
    have hwf_amp := (LayeredCircuit.wellFormed_iff _ _).mp (wellFormed_qncAmplify hC k ℓ)
    simp only [qncAmplify_eq, h0, hk, ↓reduceIte] at hwf_amp
    have hcl_stage : ∀ {Ls : List (List GateCode)},
        (∀ L' ∈ Ls, L' ∈ ([ampInitLayer w k x] ++ ampCopiesLayers C k ++
          [ampCopyOutLayer w k] ++ ampAdderTreeLayers w k ++ ampThresholdLayers w k ℓ)) →
        (∀ g ∈ Ls.flatten, g.1 = false) →
        GateCode.IsClassical M Ls.flatten := fun hsub hfl g hg ↦ by
      obtain ⟨L', hL', hgL'⟩ := List.mem_flatten.mp hg
      exact ⟨hfl g hg, ((wellFormedGateLayer_iff _ _).mp (hwf_amp.2.2 L' (hsub L' hL'))).1 g hgL'⟩
    have hcl_init : GateCode.IsClassical M [ampInitLayer w k x].flatten :=
      hcl_stage (fun L' hL' ↦ by rw [List.mem_singleton.mp hL']; simp) fun g hg ↦ by
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ampInitLayer_eq,
          List.mem_flatMap, List.mem_map] at hg
        obtain ⟨_, _, _, _, rfl⟩ := hg; rfl
    let postLayers : List (List GateCode) :=
      [ampCopyOutLayer w k] ++ ampAdderTreeLayers w k ++ ampThresholdLayers w k ℓ
    have hcl_post : GateCode.IsClassical M postLayers.flatten :=
      hcl_stage (fun L' hL' ↦ by
        simp only [postLayers, List.mem_append, List.mem_singleton] at hL' ⊢; tauto)
        fun g hg ↦ by
          obtain ⟨L', hL', hgL'⟩ := List.mem_flatten.mp hg
          simp only [postLayers, List.mem_append, List.mem_singleton] at hL'
          rcases hL' with (rfl | hL') | hL'
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hgL'; rfl
          · obtain ⟨r, _, hL'⟩ := List.mem_flatMap.mp hL'
            obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL'
            obtain ⟨idx, _, hg'⟩ := List.mem_flatMap.mp hgL'
            by_cases hs : s < (rippleAdderLayers (ampTreeWire w k r (2 * idx) 0)
                (ampTreeWire w k r (2 * idx + 1) 0) (ampCarryWire w k r idx 0)
                (ampTreeWire w k (r + 1) idx 0) B).length
            · rw [List.getD_eq_getElem _ _ hs] at hg'
              obtain ⟨_, _, hL''⟩ := List.mem_flatMap.mp (List.getElem_mem hs)
              simp only [fullAdder5_eq, List.mem_cons, List.not_mem_nil, or_false] at hL''
              rcases hL'' with h | h | h | h | h <;> (rw [h] at hg'; rw [List.mem_singleton.mp hg'])
            · rw [List.getD_eq_default _ _ (not_lt.mp hs)] at hg'; simp at hg'
          · simp only [ampThresholdLayers_eq, List.mem_append, List.mem_singleton] at hL'
            rcases hL' with (rfl | hL') | rfl
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hgL'; rfl
            · obtain ⟨_, _, hL''⟩ := List.mem_flatMap.mp hL'
              simp only [fullAdder5_eq, List.mem_cons, List.not_mem_nil, or_false] at hL''
              rcases hL'' with rfl | rfl | rfl | rfl | rfl <;>
                rw [List.mem_singleton.mp hgL']
            · rw [List.mem_singleton.mp hgL']
    have hblk_le : ∀ j : Fin k, 1 + j.val * w + w ≤ M := fun j ↦ by
      have hmul : (j.val + 1) * w ≤ k * w := Nat.mul_le_mul_right _ j.isLt
      have htb : 1 + k * w ≤ M := by
        simp only [M, ampWidth_eq, ampThreshCarryBase_eq, ampThreshSumBase_eq, ampConstBase_eq,
          ampCarryBase_eq,
          ampTreeBase_eq]; omega
      nlinarith only [hmul, htb]
    let blk (j : Fin k) : Fin w ↪ Fin M := blockEmb (1 + j.val * w) (hblk_le j)
    let blks : Fin k × Fin w ↪ Fin M :=
      ⟨fun p ↦ blk p.1 p.2, fun p₁ p₂ heq ↦ by
        have hv : (p₁.2 : ℕ) + (1 + p₁.1.val * w) = p₂.2 + (1 + p₂.1.val * w) :=
          congrArg Fin.val heq
        have hdm := nat_div_mod_inj' p₁.2.isLt p₂.2.isLt
          (by omega : (p₁.2 : ℕ) + p₁.1.val * w = p₂.2 + p₂.1.val * w)
        exact Prod.ext (Fin.ext hdm.2) (Fin.ext hdm.1)⟩
    set X := GateCode.classicalRun [ampInitLayer w k x].flatten (inputState M []) with hXdef
    have hXread : ∀ q, readBit X q =
        if ∃ j < k, ∃ i < w, q = 1 + j * w + i then x.getD ((q - 1) % w) false else false := by
      intro q
      have hnr : ∀ g ∈ [ampInitLayer w k x].flatten,
          ∀ g' ∈ [ampInitLayer w k x].flatten, g.2.1 ∉ g'.2.2 := by
        intro _ _ g' hg'
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ampInitLayer_eq,
          List.mem_flatMap, List.mem_map] at hg'
        obtain ⟨_, _, _, _, rfl⟩ := hg'; simp
      rw [hXdef, GateCode.readBit_classicalRun_of_forall_notMem hcl_init hnr,
        readBit_inputState_of_le (Nat.zero_le _)]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ampInitLayer_eq,
        List.foldl_flatMap]
      have hinner : ∀ (b : Bool) (j : ℕ),
          (((List.range w).filter fun i ↦ x.getD i false).map
            fun i ↦ ((false, 1 + j * w + i, []) : GateCode)).foldl
              (fun acc g ↦
                acc ^^ (decide (q = GateCode.target g) &&
                  (GateCode.controls g).all (readBit (inputState M []))))
              b =
          (b ^^ decide (∃ i < w, x.getD i false = true ∧ q = 1 + j * w + i)) := by
        intro b j
        rw [List.foldl_map]
        have hfl := foldl_xor_eq_decide (fun i ↦ 1 + j * w + i)
          (fun _ _ h ↦ by dsimp only at h; omega) q
          ((List.range w).filter fun i ↦ x.getD i false) ((List.nodup_range).filter _) b
        simpa only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true,
          List.mem_filter, List.mem_range, and_assoc] using hfl
      simp only [hinner]
      by_cases hq : ∃ j < k, ∃ i < w, q = 1 + j * w + i
      · obtain ⟨j₀, hj₀, i₀, hi₀, rfl⟩ := hq
        rw [ite_eq_left ⟨j₀, hj₀, i₀, hi₀, rfl⟩,
          GateCode.foldl_xor_range k j₀ _ _ fun j _ hne ↦ ?_]
        · have hmod : (1 + j₀ * w + i₀ - 1) % w = i₀ := by
            rw [show 1 + j₀ * w + i₀ - 1 = i₀ + j₀ * w by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi₀]
          rw [hmod]
          cases hx : x.getD i₀ false
          · simp only [Bool.false_xor, hj₀, decide_true, Bool.true_and, decide_eq_false_iff_not]
            rintro ⟨i, _, hi1, hi2⟩
            have hi_eq : i = i₀ := by omega
            subst hi_eq; rw [hx] at hi1; exact Bool.false_ne_true hi1
          · simp only [Bool.false_xor, hj₀, decide_true, Bool.true_and, decide_eq_true_eq]
            exact ⟨i₀, hi₀, hx, rfl⟩
        · simp only [decide_eq_false_iff_not]
          rintro ⟨i, hi, _, heq⟩
          have hdm := nat_div_mod_inj' hi₀ hi (by omega : i₀ + j₀ * w = i + j * w)
          exact hne hdm.2.symm
      · rw [ite_eq_right hq, GateCode.foldl_xor_range k k _ _ fun j hj _ ↦ ?_]
        · simp
        · simp only [decide_eq_false_iff_not]
          rintro ⟨i, hi, _, heq⟩; exact hq ⟨j, hj, i, hi, heq⟩
    have hXblk : ∀ j : Fin k, X ∘ blk j = inputState w x := fun j ↦ by
      funext i
      rw [Function.comp_apply, ← readBit_of_lt X (blk j i).isLt, hXread]
      have hv : (blk j i : ℕ) = 1 + j.val * w + i.val := by
        change i.val + (1 + j.val * w) = 1 + j.val * w + i.val; omega
      rw [hv, ite_eq_left ⟨j.val, j.isLt, i.val, i.isLt, rfl⟩]
      have hmod : (1 + j.val * w + i.val - 1) % w = i.val := by
        rw [show 1 + j.val * w + i.val - 1 = i.val + j.val * w by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      rw [hmod]; rfl
    have hXhigh : ∀ q, ampTreeBase w k ≤ q → readBit X q = false := fun q hq ↦ by
      rw [hXread, ite_eq_right]
      rintro ⟨j, hj, i, hi, rfl⟩
      have : (j + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hj
      simp only [ampTreeBase_eq] at hq; nlinarith
    have hcopies_mat := qncAmplify_copies_matrix hC hblk_le
    dsimp only at hcopies_mat
    rw [LayeredCircuit.acceptProb_eq, Cslib.Quantum.acceptProb]
    simp only [List.flatten_append, Circuit.ofCodes_append, Circuit.run, Circuit.eval_append]
    rw [Circuit.eval_ofCodes_ket hcl_init, ← hXdef]
    have hassoc :
        Circuit.eval (Circuit.ofCodes M (ampThresholdLayers w k ℓ).flatten)
          (Circuit.eval (Circuit.ofCodes M (ampAdderTreeLayers w k).flatten)
            (Circuit.eval (Circuit.ofCodes M [ampCopyOutLayer w k].flatten)
              (Circuit.eval (Circuit.ofCodes M (ampCopiesLayers C k).flatten) (ket X)))) =
        Circuit.eval (Circuit.ofCodes M postLayers.flatten)
          (Circuit.eval (Circuit.ofCodes M (ampCopiesLayers C k).flatten) (ket X)) := by
      simp only [postLayers, List.flatten_append, Circuit.ofCodes_append, Circuit.eval_append]
    rw [hassoc, Circuit.measureProb_eval_ofCodes hcl_post]
    set a : (Fin w → Bool) → ℂ := fun z ↦
      (Circuit.run (Circuit.ofCodes w C.layers.flatten) (inputState w x)).ofLp z
    have hpw : ((List.finRange k).map blk).Pairwise fun e e' ↦ ∀ i i', e i ≠ e' i' := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp fun {j₁ j₂} hne i₁ i₂ heq ↦ hne ?_
      exact congrArg Prod.fst (blks.injective (show blks (j₁, i₁) = blks (j₂, i₂) from heq))
    have hamp : ∀ Y : Fin M → Bool,
        (Circuit.eval (Circuit.ofCodes M (ampCopiesLayers C k).flatten) (ket X)).ofLp Y =
          if AgreeOff blks Y X then ∏ j : Fin k, a (Y ∘ blk j) else 0 := by
      intro Y
      rw [Circuit.eval_ket_apply, hcopies_mat, Circuit.matrix_flatMap_mapWires _ _ hpw]
      have hcond : (∀ q, (∀ e ∈ (List.finRange k).map blk, ∀ i, e i ≠ q) → Y q = X q) ↔
          AgreeOff blks Y X := by
        simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, AgreeOff, Prod.forall, blks]
        rfl
      rw [if_congr hcond rfl rfl, List.map_map, ← Fin.prod_univ_def]
      refine if_congr Iff.rfl (Finset.prod_congr rfl fun j _ ↦ ?_) rfl
      simp only [Function.comp_apply, hXblk, a, Circuit.run, Circuit.eval_ket_apply]
      rfl
    have hnorm : ∀ Y : Fin M → Bool,
        ‖(if AgreeOff blks Y X then ∏ j : Fin k, a (Y ∘ blk j) else 0)‖ ^ 2 =
          if AgreeOff blks Y X then ∏ j : Fin k, ‖a (Y ∘ blk j)‖ ^ 2 else 0 := by
      intro Y; split_ifs <;> simp [norm_prod, ← Finset.prod_pow]
    simp only [hamp, hnorm]
    have hstep_sum :
        ∑ Y : Fin M → Bool,
          (if GateCode.classicalRun postLayers.flatten Y ∈ accepting M then
            if AgreeOff blks Y X then ∏ j : Fin k, ‖a (Y ∘ blk j)‖ ^ 2 else 0
          else 0) =
        ∑ u : Fin k → Fin w → Bool,
          if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ u j ⟨0, hwpos⟩ = true).card then
            ∏ j : Fin k, ‖a (u j)‖ ^ 2
          else 0 := by
      refine Eq.trans ?_
        (Fintype.sum_equiv (Equiv.curry (Fin k) (Fin w) Bool) _ _ fun _ ↦ rfl)
      refine Eq.trans (Finset.sum_congr rfl fun Y _ ↦ ?_)
        (sum_agreeOff_comp blks X _)
      by_cases hA : AgreeOff blks Y X
      · have hYh : ∀ q, ampTreeBase w k ≤ q → readBit Y q = false := fun q hq ↦ by
          rw [← hXhigh q hq]
          by_cases hqM : q < M
          · rw [readBit_of_lt _ hqM, readBit_of_lt _ hqM]
            exact hA ⟨q, hqM⟩ fun p hp ↦ by
              have hv : p.2.val + (1 + p.1.val * w) = q := congrArg Fin.val hp
              have : (p.1.val + 1) * w ≤ k * w := Nat.mul_le_mul_right _ p.1.isLt
              have := p.2.isLt
              simp only [ampTreeBase_eq] at hq; nlinarith
          · rw [readBit_of_le _ (not_lt.mp hqM), readBit_of_le _ (not_lt.mp hqM)]
        have hY0 : readBit Y 0 = false := by
          rw [readBit_of_lt Y hMpos, hA ⟨0, hMpos⟩ (fun p hp ↦ by
            have hv : p.2.val + (1 + p.1.val * w) = 0 := congrArg Fin.val hp; omega),
            ← readBit_of_lt X hMpos, hXread, ite_eq_right]
          rintro ⟨_, _, _, _, h⟩; omega
        have hacc : GateCode.classicalRun postLayers.flatten Y ∈ accepting M ↔
            ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ (Y ∘ blks) (j, ⟨0, hwpos⟩) = true).card := by
          rw [mem_accepting hMpos,
            ← readBit_of_lt (GateCode.classicalRun postLayers.flatten Y) hMpos,
            qncAmplify_post_bit hwpos hk1 hℓ1 hℓk hblk_le Y hY0 hYh, decide_eq_true_iff]
          rfl
        simp only [hA, ↓reduceIte]
        exact if_congr hacc rfl rfl
      · simp [hA]
    rw [hstep_sum]
    have hone : ∑ z : Fin w → Bool, ‖a z‖ ^ 2 = 1 := by
      rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
    have htrue : ∑ z ∈ Finset.univ.filter (fun z : Fin w → Bool ↦ z ⟨0, hwpos⟩ = true),
        ‖a z‖ ^ 2 = C.acceptProb x := by
      rw [LayeredCircuit.acceptProb_eq, Cslib.Quantum.acceptProb, measureProb]
      congr 1; ext z; simp [mem_accepting hwpos]
    have hfalse : ∑ z ∈ Finset.univ.filter (fun z : Fin w → Bool ↦ z ⟨0, hwpos⟩ = false),
        ‖a z‖ ^ 2 = 1 - C.acceptProb x := by
      rw [← hone, ← htrue,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun z : Fin w → Bool ↦ z ⟨0, hwpos⟩ = true)]
      simp
    have hfib := sum_mul_prod_fiberwise' (k := k) (fun z : Fin w → Bool ↦ z ⟨0, hwpos⟩)
      (fun z ↦ ‖a z‖ ^ 2)
      (fun b ↦ if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ b j = true).card then (1 : ℝ) else 0)
    simp only [boole_mul] at hfib
    rw [hfib, binomTail_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hℓb
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases b j
      exacts [hfalse, htrue]
    · rfl

end Papers.arxiv_2608_19158
