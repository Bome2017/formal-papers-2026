/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.GapMWCReduction
import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT

/-!
# NP-hardness of constant-factor `GapMWC` (Theorem 2.4 & Corollary 2.5)

This module proves unconditionally under standard Lean axioms:

* **Theorem 2.4 (`thm:known-gap`, Austrin–Khot 2014, `main.tex:151-154`)**: `(9 / 8)-GapMWC` is
  `NP`-hard under deterministic polynomial-time reductions (`gapMWC_npHard` and
  `exists_gapMWC_npHard`).
* **Corollary 2.5 (`coro:hardness-of-code`, `main.tex:157-161`)**: Unless `NP ⊆ BQP`, there is no
  `BQP` algorithm for `(9 / 8)-GapMWC` (`coro_hardness_of_code`).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.BitString Turing.MultiTapeTM Finset Matrix

/-! ### Symmetric tensor codeword dichotomy -/

private theorem two_mul_card_supp_union {L : ℕ} (c₁ c₂ : Fin L → ZMod 2) :
    2 * (univ.filter fun v : Fin L => c₁ v ≠ 0 ∨ c₂ v ≠ 0).card =
      hammingNorm c₁ + hammingNorm c₂ + hammingNorm (c₁ + c₂) := by
  simp only [hammingNorm, Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases zmod2_eq_zero_or_one (c₁ v) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c₂ v) with h2 | h2 <;>
    simp [h1, h2, Pi.add_apply, zmod2_add_self]

/-- **Rank-`≥ 2` weight lower bound for symmetric tensor codewords**: if `E : 𝔽₂^N → 𝔽₂^L` has
minimum distance `≥ d > 0` and `Z ∈ 𝔽₂^{N×N}` is symmetric and nonzero, then either `Z = x ⊗ x`
for some nonzero `x : Fin N → ZMod 2`, or `2 * wt(E Z Eᵀ) ≥ 3 * d²`. -/
theorem symmetric_tensor_dichotomy {N L d : ℕ}
    (E : Fin L → Fin N → ZMod 2) (hd : 0 < d)
    (hmin : ∀ x : Fin N → ZMod 2, x ≠ 0 →
      d ≤ hammingNorm (fun u : Fin L => ∑ a : Fin N, E u a * x a))
    (Z : Fin N → Fin N → ZMod 2) (hZsym : ∀ a b, Z a b = Z b a) (hZne : Z ≠ 0) :
    (∃ x : Fin N → ZMod 2, x ≠ 0 ∧ ∀ a b, Z a b = x a * x b) ∨
      3 * d ^ 2 ≤ 2 * (univ.filter fun p : Fin L × Fin L =>
        ∑ a : Fin N, ∑ b : Fin N, E p.1 a * Z a b * E p.2 b ≠ 0).card := by
  let encode (x : Fin N → ZMod 2) (u : Fin L) : ZMod 2 := ∑ a : Fin N, E u a * x a
  have henc_zero : encode 0 = 0 := by funext u; simp [encode]
  have henc_inj : Function.Injective encode := by
    intro x₁ x₂ h
    by_contra hne
    have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have hge := hmin (x₁ - x₂) hdiff
    have hzero : encode (x₁ - x₂) = 0 := by
      funext u
      have hu := congrFun h u
      simp only [encode, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [sub_eq_zero]
      exact hu
    have hnorm0 : hammingNorm (encode (x₁ - x₂)) = 0 := by simp [hzero]
    change d ≤ hammingNorm (encode (x₁ - x₂)) at hge
    omega
  let Y (u v : Fin L) : ZMod 2 := ∑ a : Fin N, ∑ b : Fin N, E u a * Z a b * E v b
  have hYsym (u v : Fin L) : Y u v = Y v u := by
    dsimp only [Y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hZsym a b]
    ring
  have hYrow_enc (u : Fin L) :
      Y u = encode (fun b => ∑ a : Fin N, E u a * Z a b) := by
    funext v
    simp only [Y, encode]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hYrow_wt (u : Fin L) (hu : Y u ≠ 0) : d ≤ hammingNorm (Y u) := by
    rw [hYrow_enc u] at hu ⊢
    refine hmin _ fun h0 => hu ?_
    rw [h0, henc_zero]
  have hYne : ∃ u₀ : Fin L, Y u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hZzero : ∀ a b, Z a b = 0 := by
      have hcol (v : Fin L) : (fun a => ∑ b : Fin N, Z a b * E v b) = 0 := by
        apply henc_inj
        rw [henc_zero]
        funext u
        have h0 := congrFun (hall u) v
        simp only [encode, Y, Pi.zero_apply] at h0 ⊢
        calc ∑ a, E u a * ∑ b, Z a b * E v b
            = ∑ a, ∑ b, E u a * Z a b * E v b := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := h0
      intro a
      have hrow : encode (fun b => Z a b) = 0 := by
        funext v
        have hv := congrFun (hcol v) a
        simp only [encode, Pi.zero_apply] at hv ⊢
        simpa [mul_comm] using hv
      exact congrFun (henc_inj (hrow.trans henc_zero.symm))
    exact hZne (funext fun a => funext fun b => hZzero a b)
  obtain ⟨u₀, hu₀⟩ := hYne
  let S : Finset (Fin L) := univ.filter fun u : Fin L => Y u ≠ 0
  have hwt_eq :
      (univ.filter fun p : Fin L × Fin L => Y p.1 p.2 ≠ 0).card =
        ∑ u ∈ S, hammingNorm (Y u) := by
    have h1 :
        (univ.filter fun p : Fin L × Fin L => Y p.1 p.2 ≠ 0).card =
          ∑ u : Fin L, hammingNorm (Y u) := by
      simp only [hammingNorm, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    rw [h1, ← Finset.sum_subset (Finset.subset_univ S)]
    intro u _ huS
    have h0 : Y u = 0 := by simpa [S] using huS
    simp [h0]
  by_cases hrank : ∃ u₁ ∈ S, Y u₁ ≠ Y u₀
  · right
    obtain ⟨u₁, hu₁S, hne⟩ := hrank
    have hu₁ : Y u₁ ≠ 0 := (Finset.mem_filter.mp hu₁S).2
    let U : Finset (Fin L) := univ.filter fun v : Fin L => Y u₀ v ≠ 0 ∨ Y u₁ v ≠ 0
    have hUS : U ⊆ S := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ v, ?_⟩
      rcases hv.2 with h0 | h1
      · intro hYv; exact h0 (by rw [hYsym u₀ v, hYv]; rfl)
      · intro hYv; exact h1 (by rw [hYsym u₁ v, hYv]; rfl)
    have hsum_ne : Y u₀ + Y u₁ ≠ 0 := by
      intro hsum
      apply hne
      funext v
      have hv := congrFun hsum v
      simp only [Pi.add_apply, Pi.zero_apply] at hv
      calc Y u₁ v = Y u₀ v + Y u₁ v + Y u₀ v := by
            rw [add_comm (Y u₀ v) (Y u₁ v), add_assoc, zmod2_add_self, add_zero]
        _ = Y u₀ v := by rw [hv, zero_add]
    have hsum_wt : d ≤ hammingNorm (Y u₀ + Y u₁) := by
      have hlin : Y u₀ + Y u₁ =
          encode (fun b => (∑ a : Fin N, E u₀ a * Z a b) + ∑ a : Fin N, E u₁ a * Z a b) := by
        funext v
        rw [Pi.add_apply, hYrow_enc u₀, hYrow_enc u₁]
        simp only [encode, mul_add, Finset.sum_add_distrib]
      rw [hlin] at hsum_ne ⊢
      refine hmin _ fun h0 => hsum_ne ?_
      rw [h0, henc_zero]
    have h2U : 3 * d ≤ 2 * U.card := by
      have h2 := two_mul_card_supp_union (Y u₀) (Y u₁)
      change 2 * U.card = hammingNorm (Y u₀) + hammingNorm (Y u₁) + hammingNorm (Y u₀ + Y u₁) at h2
      have hw0 := hYrow_wt u₀ hu₀
      have hw1 := hYrow_wt u₁ hu₁
      omega
    have h2S : 3 * d ≤ 2 * S.card := le_trans h2U (Nat.mul_le_mul_left 2 (Finset.card_le_card hUS))
    have hsum_ge : S.card * d ≤ ∑ u ∈ S, hammingNorm (Y u) := by
      calc S.card * d = ∑ _u ∈ S, d := by simp
        _ ≤ ∑ u ∈ S, hammingNorm (Y u) :=
            Finset.sum_le_sum fun u hu => hYrow_wt u (Finset.mem_filter.mp hu).2
    rw [hwt_eq]
    have hmul : 3 * d * d ≤ (2 * S.card) * d := Nat.mul_le_mul_right d h2S
    nlinarith
  · left
    push Not at hrank
    let c₀ : Fin L → ZMod 2 := Y u₀
    have hc₀_ne : c₀ ≠ 0 := hu₀
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin L, c₀ v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hc₀_ne (funext h)
    have hv₀_one : c₀ v₀ = 1 := by
      rcases zmod2_eq_zero_or_one (c₀ v₀) with h | h
      · exact absurd h hv₀
      · exact h
    have hu₀_mem : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩
    have hY_eq (u v : Fin L) : Y u v = (if u ∈ S then 1 else 0) * c₀ v := by
      by_cases hu : u ∈ S
      · rw [ite_eq_left hu, one_mul]
        exact congrFun (hrank u hu) v
      · rw [ite_eq_right hu, zero_mul]
        have h0 : Y u = 0 := by simpa [S] using hu
        exact congrFun h0 v
    have hv₀_mem : v₀ ∈ S := by
      have hsym := hYsym u₀ v₀
      rw [hY_eq u₀ v₀, hY_eq v₀ u₀, ite_eq_left hu₀_mem, one_mul, hv₀_one] at hsym
      by_contra hvnot
      rw [ite_eq_right hvnot, zero_mul] at hsym
      exact one_ne_zero hsym
    have hind (u : Fin L) : (if u ∈ S then (1 : ZMod 2) else 0) = c₀ u := by
      have hsym := hYsym u v₀
      rw [hY_eq u v₀, hY_eq v₀ u, hv₀_one, mul_one, ite_eq_left hv₀_mem, one_mul] at hsym
      exact hsym
    have hY_outer (u v : Fin L) : Y u v = c₀ u * c₀ v := by
      rw [hY_eq u v, hind u]
    let x : Fin N → ZMod 2 := fun b => ∑ a : Fin N, E u₀ a * Z a b
    have hc₀_eq : c₀ = encode x := hYrow_enc u₀
    have hx_ne : x ≠ 0 := fun h0 => hc₀_ne (by rw [hc₀_eq, h0, henc_zero])
    refine ⟨x, hx_ne, ?_⟩
    have hdiff_col (v : Fin L) :
        (fun a : Fin N => ∑ b : Fin N, (Z a b - x a * x b) * E v b) = 0 := by
      apply henc_inj
      rw [henc_zero]
      funext u
      have h1 : Y u v = encode x u * encode x v := by rw [hY_outer, hc₀_eq]
      have hexp :
          (∑ a : Fin N, E u a * ∑ b : Fin N, (Z a b - x a * x b) * E v b) =
            Y u v - encode x u * encode x v := by
        have hprod :
            encode x u * encode x v =
              ∑ a : Fin N, ∑ b : Fin N, E u a * (x a * x b * E v b) := by
          simp only [encode, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hprod]
        simp only [Y, sub_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simpa only [encode, Pi.zero_apply] using hexp.trans (sub_eq_zero.mpr h1)
    intro a
    have hdiff_row : encode (fun b => Z a b - x a * x b) = 0 := by
      funext v
      have hv := congrFun (hdiff_col v) a
      simp only [encode, Pi.zero_apply] at hv ⊢
      simpa [mul_comm] using hv
    have hzero := henc_inj (hdiff_row.trans henc_zero.symm)
    intro b
    exact sub_eq_zero.mp (congrFun hzero b)

private theorem fst_snd_lt_of_mem_basisPairs {N : ℕ} (hN : 0 < N) {pq : ℕ × ℕ}
    (h : pq ∈ basisPairs N) : pq.1 < N ∧ pq.2 < N := by
  rcases mem_basisPairs_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem polyTimeReducible_GapExactThreeSAT_GapMWC :
    PromiseProblem.PolyTimeReducible encCNF encGapMWCInstance
      (GapExactThreeSAT (1 - 1 / (3 * 2 ^ 77))) (GapMWC (9 / 8)) := by
  refine ⟨gapMWCReduction, computableInPolyTime_gapMWCReduction, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · -- YES case
    rw [yes_GapExactThreeSAT] at hφ
    obtain ⟨h3, σ, hsat⟩ := hφ
    rw [mem_yes_GapMWC]
    have hwf := gapMWCReduction_wellFormed φ
    let φ' := normCNF φ
    let vs := φ'.vars
    let n := vs.length
    let m := φ'.length
    let N := 1 + n + m
    let masks := poweringMasks N 16
    let L := masks.length
    let pairs := basisPairs N
    have hm_pos : 0 < m := length_normCNF_pos φ
    have hN2 : 2 ≤ N := by omega
    have hφ'_sat : ∃ σ' : ℕ → Bool, φ'.eval σ' = true ∧ ∀ c ∈ φ', c.length = 3 := by
      by_cases hemp : φ.isEmpty = true
      · have heq : φ' = [[(0, true), (0, true), (0, true)]] := normCNF_of_isEmpty hemp
        refine ⟨fun _ => true, ?_, ?_⟩
        · simp [heq, CNF.eval, Clause.eval, Literal.eval]
        · simp [heq]
      · have hpos : 0 < φ.length := by cases φ <;> simp_all
        have heq : φ' = φ := normCNF_eq_of_pos hpos
        exact ⟨σ, heq ▸ hsat, heq ▸ h3⟩
    obtain ⟨σ', hσ', h3'⟩ := hφ'_sat
    have hlit_mem (j : Fin m) (idx : ℕ) (hidx : idx < 3) :
        ((φ'.getD j.val []).getD idx (0, true)).1 ∈ vs := by
      let c := φ'.getD j.val []
      have hc_mem : c ∈ φ' := by
        dsimp only [c]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
        exact List.getElem_mem j.isLt
      have hclen : c.length = 3 := h3' _ hc_mem
      have hidx_lt : idx < c.length := by omega
      have hl_mem : c.getD idx (0, true) ∈ c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        exact List.getElem_mem hidx_lt
      exact CNF.mem_vars.mpr ⟨c, hc_mem, (c.getD idx (0, true)).2, hl_mem⟩
    let evalLit (l : Literal ℕ) : ZMod 2 :=
      if l.2 then 1 + boolToZMod2 (σ' l.1) else boolToZMod2 (σ' l.1)
    let x : Fin N → ZMod 2 := fun a =>
      if a.val = 0 then 1
      else if h1 : a.val - 1 < n then boolToZMod2 (σ' (vs[a.val - 1]'h1))
      else
        let j := a.val - (1 + n)
        let c := φ'.getD j []
        evalLit (c.getD 0 (0, true)) * evalLit (c.getD 1 (0, true))
    have hx0 : x ⟨0, by omega⟩ = 1 := by simp [x]
    have hx_var (v : ℕ) (hv : v ∈ vs) :
        x ⟨1 + varIdx vs v, by obtain ⟨hlt, _⟩ := varIdx_spec hv; omega⟩ = boolToZMod2 (σ' v) := by
      obtain ⟨hlt, heq⟩ := varIdx_spec hv
      have hlt' : varIdx vs v < n := hlt
      simp only [x, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
        Nat.add_sub_cancel_left, hlt', ↓reduceDIte, heq]
    have hx_aux (j : Fin m) :
        x ⟨1 + n + j.val, by omega⟩ =
          evalLit ((φ'.getD j.val []).getD 0 (0, true)) *
            evalLit ((φ'.getD j.val []).getD 1 (0, true)) := by
      have h1 : 1 + n + j.val ≠ 0 := by omega
      have h2 : ¬(1 + n + j.val - 1 < n) := by omega
      have h3 : 1 + n + j.val - (1 + n) = j.val := by omega
      simp only [x, h1, ↓reduceIte, h2, ↓reduceDIte, h3]
    have hrows_eq : (gapMWCReduction φ).rows = pairs.length := gapMWCReduction_rows φ
    let α : Fin (gapMWCReduction φ).rows → ZMod 2 := fun k =>
      let pq := pairs.getD k.val (0, 0)
      have hmem : pq ∈ pairs := by
        have hk : k.val < pairs.length := by rw [← hrows_eq]; exact k.isLt
        dsimp only [pq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk
      have hlt : pq.1 < N ∧ pq.2 < N := fst_snd_lt_of_mem_basisPairs (by omega) hmem
      x ⟨pq.1, hlt.1⟩ * x ⟨pq.2, hlt.2⟩
    let α' : Fin pairs.length → ZMod 2 := fun k =>
      α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩
    have hZ_outer (a b : Fin N) :
        (∑ k : Fin pairs.length, α' k *
          boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
            (pairs.getD k.val (0, 0)).2 a.val b.val)) = x a * x b := by
      have hpairs_nodup : pairs.Nodup := basisPairs_nodup N
      have hpair_eval (p' q' : ℕ) (hpq' : (p' = 0 ∧ q' = 0) ∨ (p' < q' ∧ q' < N)) :
          (∑ k : Fin pairs.length, α' k *
            boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
              (pairs.getD k.val (0, 0)).2 p' q')) =
          x ⟨p', by omega⟩ * x ⟨q', by omega⟩ := by
        have hmem : (p', q') ∈ pairs := mem_basisPairs_iff.mpr hpq'
        obtain ⟨k₀, hk₀, hget⟩ := List.getElem_of_mem hmem
        rw [Finset.sum_eq_single ⟨k₀, hk₀⟩]
        · have hgetD : pairs.getD k₀ (0, 0) = (p', q') := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀, Option.getD_some, hget]
          have hbe := basisMatEntry_at_basis (p := p') (q := q') (p' := p') (q' := q')
            (hpq'.imp id And.left) (hpq'.imp id And.left)
          simp only [α', α, hgetD, hbe, and_self, decide_true, boolToZMod2_true, mul_one]
        · intro k _ hne
          have hmemk : pairs.getD k.val (0, 0) ∈ pairs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
            exact List.getElem_mem k.isLt
          have hne_pair : pairs.getD k.val (0, 0) ≠ (p', q') := by
            intro heq
            have h1 : pairs[k.val]'k.isLt = pairs[k₀]'hk₀ := by
              rw [hget]
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt] using heq
            exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hpairs_nodup).mp h1))
          have hbe := basisMatEntry_at_basis
            (p := (pairs.getD k.val (0, 0)).1) (q := (pairs.getD k.val (0, 0)).2)
            (p' := p') (q' := q')
            ((mem_basisPairs_iff.mp hmemk).imp id And.left) (hpq'.imp id And.left)
          have hfalse : ¬((pairs.getD k.val (0, 0)).1 = p' ∧ (pairs.getD k.val (0, 0)).2 = q') :=
            fun ⟨h1, h2⟩ => hne_pair (Prod.ext h1 h2)
          rw [hbe, decide_eq_false hfalse, boolToZMod2_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      by_cases hab : a.val < b.val
      · exact hpair_eval a.val b.val (Or.inr ⟨hab, b.isLt⟩)
      · by_cases hba : b.val < a.val
        · have hsym :
              (∑ k : Fin pairs.length, α' k *
                boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                  (pairs.getD k.val (0, 0)).2 a.val b.val)) =
              ∑ k : Fin pairs.length, α' k *
                boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                  (pairs.getD k.val (0, 0)).2 b.val a.val) :=
            Finset.sum_congr rfl fun k _ => by rw [basisMatEntry_symm]
          rw [hsym, hpair_eval b.val a.val (Or.inr ⟨hba, a.isLt⟩), mul_comm]
        · have heq : a = b := Fin.ext (by omega)
          subst heq
          by_cases ha0 : a.val = 0
          · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [ha_eq]
            exact hpair_eval 0 0 (Or.inl ⟨rfl, rfl⟩)
          · have hdiag :
                (∑ k : Fin pairs.length, α' k *
                  boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                    (pairs.getD k.val (0, 0)).2 a.val a.val)) =
                ∑ k : Fin pairs.length, α' k *
                  boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                    (pairs.getD k.val (0, 0)).2 0 a.val) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hmemk : pairs.getD k.val (0, 0) ∈ pairs := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
                exact List.getElem_mem k.isLt
              have hdiag_k := basisMatEntry_diag
                (p := (pairs.getD k.val (0, 0)).1) (q := (pairs.getD k.val (0, 0)).2) (a := a.val)
                ((mem_basisPairs_iff.mp hmemk).imp id And.left)
              rw [hdiag_k, basisMatEntry_symm]
            rw [hdiag, hpair_eval 0 a.val (Or.inr ⟨by omega, a.isLt⟩), hx0, one_mul, zmod2_mul_self]
    have hlit_eval (l : Literal ℕ) (hl : l.1 ∈ vs) :
        ((litForm vs l).map fun a => if h : a < N then x ⟨a, h⟩ else 0).sum = evalLit l := by
      obtain ⟨hidx, _⟩ := varIdx_spec hl
      have h0N : (0 : ℕ) < N := by omega
      have hvN : 1 + varIdx vs l.1 < N := by omega
      cases hpol : l.2
      · simp only [litForm_apply, hpol, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, dite_eq_left hvN, evalLit, hx_var l.1 hl]
      · simp only [litForm_apply, hpol, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, dite_eq_left h0N, dite_eq_left hvN, evalLit, hx0, hx_var l.1 hl]
    have hlit_lt (l : Literal ℕ) (hl : l.1 ∈ vs) : ∀ a ∈ litForm vs l, a < N := by
      intro a ha
      obtain ⟨hidx, _⟩ := varIdx_spec hl
      rw [litForm_apply] at ha
      split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      · rcases ha with rfl | rfl <;> omega
      · subst ha; omega
    have hq_zero (j : Fin m) (s : Fin 2) :
        (let c := φ'.getD j.val []
         let l1 := c.getD 0 (0, true)
         let l2 := c.getD 1 (0, true)
         let l3 := c.getD 2 (0, true)
         let wj : Fin N := ⟨1 + n + j.val, by omega⟩
         if s.val = 0 then
           (∑ k : Fin pairs.length, α' k *
             boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
               (pairs.getD k.val (0, 0)).2 wj.val wj.val)) +
             ∑ k : Fin pairs.length, α' k *
               boolToZMod2 (quadFormEval (litForm vs l1) (litForm vs l2)
                 (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
         else
           ∑ k : Fin pairs.length, α' k *
             boolToZMod2 (quadFormEval [wj.val] (litForm vs l3)
               (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)) = 0 := by
      dsimp only
      let c := φ'.getD j.val []
      let l1 := c.getD 0 (0, true)
      let l2 := c.getD 1 (0, true)
      let l3 := c.getD 2 (0, true)
      let wj : Fin N := ⟨1 + n + j.val, by omega⟩
      have hm1 : l1.1 ∈ vs := hlit_mem j 0 (by decide)
      have hm2 : l2.1 ∈ vs := hlit_mem j 1 (by decide)
      have hm3 : l3.1 ∈ vs := hlit_mem j 2 (by decide)
      fin_cases s
      · simp only [↓reduceIte]
        rw [hZ_outer wj wj, sum_quadFormEval_outer α' x hZ_outer _ _
          (hlit_lt l1 hm1) (hlit_lt l2 hm2), hlit_eval l1 hm1, hlit_eval l2 hm2,
          zmod2_mul_self, hx_aux j, zmod2_add_self]
      · simp only [one_ne_zero, ↓reduceIte]
        rw [sum_quadFormEval_outer α' x hZ_outer _ _
          (fun a ha => by rw [List.mem_singleton.mp ha]; exact wj.isLt) (hlit_lt l3 hm3),
          hlit_eval l3 hm3]
        have hwj_lt : 1 + n + j.val < N := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          dite_eq_left hwj_lt, hx_aux j]
        have hc_mem : c ∈ φ' := by
          dsimp only [c]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
          exact List.getElem_mem j.isLt
        have hceval : c.eval σ' = true := (CNF.eval_eq_true_iff σ' φ').mp hσ' c hc_mem
        obtain ⟨l, hl_mem, hl_sat⟩ := (Clause.eval_eq_true_iff σ' c).mp hceval
        have hclen : c.length = 3 := h3' c hc_mem
        have hcases : l = l1 ∨ l = l2 ∨ l = l3 := by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl_mem
          have hidx3 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
          rcases hidx3 with rfl | rfl | rfl
          · left; simp [l1, List.getD_eq_getElem?_getD, hidx]
          · right; left; simp [l2, List.getD_eq_getElem?_getD, hidx]
          · right; right; simp [l3, List.getD_eq_getElem?_getD, hidx]
        have hl_zero (l' : Literal ℕ) (h : σ' l'.1 = l'.2) : evalLit l' = 0 := by
          dsimp only [evalLit]
          cases hb : l'.2
          · simp only [Bool.false_eq_true, ↓reduceIte, h, hb, boolToZMod2_false]
          · simp only [↓reduceIte, h, hb, boolToZMod2_true]
            decide
        rcases hcases with h | h | h <;> rw [h] at hl_sat
        · rw [hl_zero l1 hl_sat, zero_mul, zero_mul]
        · rw [hl_zero l2 hl_sat, mul_zero, zero_mul]
        · rw [hl_zero l3 hl_sat, mul_zero]
    have hwt := gapMWCReduction_codeword_weight φ α
    dsimp only at hwt
    have hqcard :
        (univ.filter fun p : Fin m × Fin 2 =>
          (let c := φ'.getD p.1.val []
           let l1 := c.getD 0 (0, true)
           let l2 := c.getD 1 (0, true)
           let l3 := c.getD 2 (0, true)
           let wj : Fin N := ⟨1 + n + p.1.val, by omega⟩
           if p.2.val = 0 then
             (∑ k : Fin pairs.length, α' k *
               boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                 (pairs.getD k.val (0, 0)).2 wj.val wj.val)) +
               ∑ k : Fin pairs.length, α' k *
                 boolToZMod2 (quadFormEval (litForm vs l1) (litForm vs l2)
                   (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
           else
             ∑ k : Fin pairs.length, α' k *
               boolToZMod2 (quadFormEval [wj.val] (litForm vs l3)
                 (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)) ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; push Not; exact hq_zero p.1 p.2
    let Ex : Fin L → ZMod 2 := fun u =>
      ∑ a : Fin N, boolToZMod2 ((masks.getD u.val []).getD a.val false) * x a
    have htensor_eq :
        (univ.filter fun p : Fin L × Fin L =>
          ∑ a : Fin N, ∑ b : Fin N,
            boolToZMod2 ((masks.getD p.1.val []).getD a.val false) *
              (∑ k : Fin pairs.length, α' k *
                boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                  (pairs.getD k.val (0, 0)).2 a.val b.val)) *
              boolToZMod2 ((masks.getD p.2.val []).getD b.val false) ≠ 0).card =
        hammingNorm Ex * hammingNorm Ex := by
      have hfac (u v : Fin L) :
          (∑ a : Fin N, ∑ b : Fin N,
            boolToZMod2 ((masks.getD u.val []).getD a.val false) *
              (∑ k : Fin pairs.length, α' k *
                boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                  (pairs.getD k.val (0, 0)).2 a.val b.val)) *
              boolToZMod2 ((masks.getD v.val []).getD b.val false)) = Ex u * Ex v := by
        simp_rw [hZ_outer]
        dsimp only [Ex]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hfac, mul_ne_zero_iff]
      have hprod :
          (univ.filter fun p : Fin L × Fin L => Ex p.1 ≠ 0 ∧ Ex p.2 ≠ 0) =
            (univ.filter fun u : Fin L => Ex u ≠ 0) ×ˢ (univ.filter fun v : Fin L => Ex v ≠ 0) := by
        ext ⟨u, v⟩; simp
      rw [hprod, Finset.card_product]
      rfl
    have hx_ne : x ≠ 0 := fun h0 => one_ne_zero (by rw [← hx0, h0]; rfl)
    have hEx_bounds := poweringMasks_weight_bounds hN2 x hx_ne
    have hwt_val : hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix) =
        hammingNorm Ex * hammingNorm Ex := by
      rw [hwt, htensor_eq, hqcard, mul_zero, add_zero]
    have hL_ge : 32 ≤ L := by
      have hw := smallBiasDegree_ge_five hN2
      have hL_eq : L = (2 ^ smallBiasDegree N 16) ^ 2 := (poweringMasks_size N 16).1
      have h32 : 2 ^ 5 ≤ 2 ^ smallBiasDegree N 16 := Nat.pow_le_pow_right (by decide) hw
      rw [hL_eq]; nlinarith
    have hEx_pos : 0 < hammingNorm Ex := by
      have h1 : 1 ≤ L / 32 := Nat.div_pos hL_ge (by decide)
      have hlo : 15 * (L / 32) ≤ hammingNorm Ex := hEx_bounds.1
      omega
    have hcw_ne : α ᵥ* (gapMWCReduction φ).toMatrix ≠ 0 := by
      intro h0
      have h0' : hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix) = 0 := by simp [h0]
      rw [hwt_val] at h0'
      exact absurd h0' (Nat.mul_pos hEx_pos hEx_pos).ne'
    have hcode_ne : (gapMWCReduction φ).code ≠ ⊥ := by
      intro hbot
      have hmem : α ᵥ* (gapMWCReduction φ).toMatrix ∈ (gapMWCReduction φ).code := by
        rw [GapMWCInstance.code_eq, Matrix.generatedBy_def, LinearMap.mem_range]
        exact ⟨α, rfl⟩
      rw [hbot] at hmem
      exact hcw_ne hmem
    refine ⟨hwf, hcode_ne, ?_⟩
    have hmin_le := (gapMWCReduction φ).minDist_le_hammingNorm_vecMul hcw_ne
    rw [hwt_val] at hmin_le
    have hsq_le : hammingNorm Ex * hammingNorm Ex ≤ (gapMWCReduction φ).threshold := by
      have h1024 := threshold_mul_1024 hN2
      dsimp only at h1024
      have h2 : hammingNorm Ex ≤ 17 * (L / 32) := hEx_bounds.2
      have hdiv32 : 32 * (L / 32) ≤ L := Nat.mul_div_le L 32
      have h1024_le : 1024 * (hammingNorm Ex * hammingNorm Ex) ≤ 289 * L ^ 2 := by
        nlinarith only [h2, hdiv32]
      rw [← gapMWCReduction_threshold φ] at h1024
      exact Nat.le_of_mul_le_mul_left (h1024_le.trans_eq h1024.symm) (by decide)
    exact le_trans hmin_le hsq_le
  · -- NO case
    rw [mem_no_GapExactThreeSAT (by norm_num)] at hφ
    obtain ⟨h3, hunsat⟩ := hφ
    rw [mem_no_GapMWC]
    have hwf := gapMWCReduction_wellFormed φ
    have hφ_pos : 0 < φ.length := CNF.length_pos_of_unsatVal_pos (by linarith)
    have hnorm_eq : normCNF φ = φ := normCNF_eq_of_pos hφ_pos
    let φ' := normCNF φ
    let vs := φ'.vars
    let n := vs.length
    let m := φ'.length
    let N := 1 + n + m
    let masks := poweringMasks N 16
    let L := masks.length
    let W2 := gapRepFactor * (L * L)
    let pairs := basisPairs N
    have hm_pos : 0 < m := length_normCNF_pos φ
    have hN2 : 2 ≤ N := by omega
    have hrows_eq : (gapMWCReduction φ).rows = pairs.length := gapMWCReduction_rows φ
    have hL_div32 : 32 * (L / 32) = L := by
      have hw := smallBiasDegree_ge_five hN2
      have hL_eq : L = (2 ^ smallBiasDegree N 16) ^ 2 := (poweringMasks_size N 16).1
      have h32 : 32 ∣ L := by
        rw [hL_eq, ← pow_mul]
        exact ⟨2 ^ (2 * smallBiasDegree N 16 - 5), by
          rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add,
            show 5 + (2 * smallBiasDegree N 16 - 5) = smallBiasDegree N 16 * 2 by omega]⟩
      exact Nat.mul_div_cancel' h32
    have hL_pos : 0 < L := by
      have h := (poweringMasks_size N 16).1
      change L = (2 ^ smallBiasDegree N 16) ^ 2 at h
      rw [h]; positivity
    have hd_pos : 0 < 15 * (L / 32) := by omega
    have hcode_ne : (gapMWCReduction φ).code ≠ ⊥ := by
      have h0lt : 0 < (gapMWCReduction φ).rows := by rw [hrows_eq]; exact basisPairs_pos N
      let α₀ : Fin (gapMWCReduction φ).rows → ZMod 2 := Pi.single ⟨0, h0lt⟩ 1
      have hwt0 := gapMWCReduction_codeword_weight φ α₀
      dsimp only at hwt0
      have hE0 :
          (univ.filter fun p : Fin L × Fin L =>
            ∑ a : Fin N, ∑ b : Fin N,
              boolToZMod2 ((masks.getD p.1.val []).getD a.val false) *
                (∑ k : Fin pairs.length,
                  α₀ ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
                    boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                      (pairs.getD k.val (0, 0)).2 a.val b.val)) *
                boolToZMod2 ((masks.getD p.2.val []).getD b.val false) ≠ 0).card > 0 := by
        let x₀ : Fin N → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
        have hx₀ : x₀ ≠ 0 := fun h0 =>
          (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [x₀] using congrFun h0 ⟨0, by omega⟩)
        have hb0 := poweringMasks_weight_bounds hN2 x₀ hx₀
        have hpos0 : 0 < hammingNorm (fun u : Fin L =>
            ∑ a : Fin N, boolToZMod2 ((masks.getD u.val []).getD a.val false) * x₀ a) := by
          dsimp only at hb0
          exact lt_of_lt_of_le hd_pos hb0.1
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos0
        have hu' : boolToZMod2 ((masks.getD u.val []).getD 0 false) ≠ 0 := by
          have := (Finset.mem_filter.mp hu).2
          simpa [x₀, Pi.single_apply] using this
        refine Finset.card_pos.mpr ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hZ0 (a b : Fin N) :
            (∑ k : Fin pairs.length,
              α₀ ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ *
                boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
                  (pairs.getD k.val (0, 0)).2 a.val b.val)) =
            if a.val = 0 ∧ b.val = 0 then 1 else 0 := by
          rw [Finset.sum_eq_single ⟨0, basisPairs_pos N⟩]
          · have hbp0 : pairs.getD 0 (0, 0) = (0, 0) := basisPairs_getD_zero N
            dsimp only [α₀]
            rw [Pi.single_eq_same, one_mul, hbp0, basisMatEntry_zero_zero]
            split_ifs with h
            · simp only [h, and_self, decide_true, boolToZMod2_true]
            · simp only [decide_eq_false h, boolToZMod2_false]
          · intro k _ hk
            have hk' :
                (⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩ :
                  Fin (gapMWCReduction φ).rows) ≠ ⟨0, h0lt⟩ :=
              fun h => hk (Fin.ext (congrArg (Fin.val (n := (gapMWCReduction φ).rows)) h))
            simp [α₀, Pi.single_eq_of_ne hk']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hZ0]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [and_self, ↓reduceIte, mul_one, ne_eq, mul_eq_zero, or_self]
            exact hu'
          · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp [show a.val ≠ 0 from fun h => ha (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro hbot
      have hmem : α₀ ᵥ* (gapMWCReduction φ).toMatrix ∈ (gapMWCReduction φ).code := by
        rw [GapMWCInstance.code_eq, Matrix.generatedBy_def, LinearMap.mem_range]
        exact ⟨α₀, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0' : hammingNorm (α₀ ᵥ* (gapMWCReduction φ).toMatrix) = 0 := by simp [hmem]
      have hgt0 : 0 < hammingNorm (α₀ ᵥ* (gapMWCReduction φ).toMatrix) := by
        rw [hwt0]
        exact Nat.lt_of_lt_of_le hE0 (Nat.le_add_right _ _)
      omega
    refine ⟨hwf, hcode_ne, by norm_num, ?_⟩
    obtain ⟨α, hcw_ne, hnorm_min⟩ :=
      (gapMWCReduction φ).exists_vecMul_hammingNorm_eq_minDist hcode_ne
    rw [← hnorm_min]
    have hwt := gapMWCReduction_codeword_weight φ α
    dsimp only at hwt
    let α' : Fin pairs.length → ZMod 2 := fun k =>
      α ⟨k.val, by rw [gapMWCReduction_rows]; exact k.isLt⟩
    let Z (a b : Fin N) : ZMod 2 :=
      ∑ k : Fin pairs.length, α' k *
        boolToZMod2 (basisMatEntry (pairs.getD k.val (0, 0)).1
          (pairs.getD k.val (0, 0)).2 a.val b.val)
    have hZsym (a b : Fin N) : Z a b = Z b a :=
      Finset.sum_congr rfl fun k _ => by rw [basisMatEntry_symm]
    have hZdiag (a : Fin N) : Z a a = Z a ⟨0, by omega⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmemk : pairs.getD k.val (0, 0) ∈ pairs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
        exact List.getElem_mem k.isLt
      have hdiag_k := basisMatEntry_diag
        (p := (pairs.getD k.val (0, 0)).1) (q := (pairs.getD k.val (0, 0)).2) (a := a.val)
        ((mem_basisPairs_iff.mp hmemk).imp id And.left)
      rw [hdiag_k]
    have hZne : Z ≠ 0 := by
      intro hZ0
      have hα0 : α = 0 := by
        funext k
        have hklt : k.val < pairs.length := by rw [← hrows_eq]; exact k.isLt
        have hmemk : pairs.getD k.val (0, 0) ∈ pairs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
          exact List.getElem_mem hklt
        have hlt : (pairs.getD k.val (0, 0)).1 < N ∧ (pairs.getD k.val (0, 0)).2 < N := by
          generalize pairs.getD k.val (0, 0) = pq' at hmemk ⊢
          rcases mem_basisPairs_iff.mp hmemk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hpairs_nodup : pairs.Nodup := basisPairs_nodup N
        have hval := congrFun (congrFun hZ0 ⟨(pairs.getD k.val (0, 0)).1, hlt.1⟩)
          ⟨(pairs.getD k.val (0, 0)).2, hlt.2⟩
        simp only [Z, α', Pi.zero_apply] at hval
        rw [Finset.sum_eq_single ⟨k.val, hklt⟩] at hval
        · have hbe := basisMatEntry_at_basis
            (p := (pairs.getD k.val (0, 0)).1) (q := (pairs.getD k.val (0, 0)).2)
            (p' := (pairs.getD k.val (0, 0)).1) (q' := (pairs.getD k.val (0, 0)).2)
            ((mem_basisPairs_iff.mp hmemk).imp id And.left)
            ((mem_basisPairs_iff.mp hmemk).imp id And.left)
          rw [hbe] at hval
          simp only [true_and, decide_true, boolToZMod2_true, mul_one] at hval
          exact hval
        · intro k' _ hk'
          have hmemk' : pairs.getD k'.val (0, 0) ∈ pairs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k'.isLt, Option.getD_some]
            exact List.getElem_mem k'.isLt
          have hne_pair : pairs.getD k'.val (0, 0) ≠ pairs.getD k.val (0, 0) := by
            intro heq
            have h1 : pairs[k'.val]'k'.isLt = pairs[k.val]'hklt := by
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k'.isLt,
                List.getElem?_eq_getElem hklt] using heq
            exact hk' (Fin.ext ((List.Nodup.getElem_inj_iff hpairs_nodup).mp h1))
          have hbe := basisMatEntry_at_basis
            (p := (pairs.getD k'.val (0, 0)).1) (q := (pairs.getD k'.val (0, 0)).2)
            (p' := (pairs.getD k.val (0, 0)).1) (q' := (pairs.getD k.val (0, 0)).2)
            ((mem_basisPairs_iff.mp hmemk').imp id And.left)
            ((mem_basisPairs_iff.mp hmemk).imp id And.left)
          have hfalse : ¬((pairs.getD k'.val (0, 0)).1 = (pairs.getD k.val (0, 0)).1 ∧
              (pairs.getD k'.val (0, 0)).2 = (pairs.getD k.val (0, 0)).2) :=
            fun ⟨h1, h2⟩ => hne_pair (Prod.ext h1 h2)
          rw [hbe, decide_eq_false hfalse, boolToZMod2_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hcw_ne (by simp [hα0])
    have hdich := symmetric_tensor_dichotomy
      (E := fun u : Fin L => fun a : Fin N => boolToZMod2 ((masks.getD u.val []).getD a.val false))
      hd_pos (fun x hx => (poweringMasks_weight_bounds hN2 x hx).1) Z hZsym hZne
    have h1024 := threshold_mul_1024 hN2
    dsimp only at h1024
    rw [← gapMWCReduction_threshold φ] at h1024
    have hthresh_real : ((gapMWCReduction φ).threshold : ℝ) = (289 / 1024 : ℝ) * (L : ℝ) ^ 2 := by
      have h1024r : (1024 : ℝ) * ((gapMWCReduction φ).threshold : ℝ) = 289 * (L : ℝ) ^ 2 := by
        exact_mod_cast h1024
      linarith
    rcases hdich with ⟨x, hx_ne, hZ_outer⟩ | hrank2
    · -- Rank-1 case
      have hx0 : x ⟨0, by omega⟩ = 1 := by
        obtain ⟨a, ha⟩ : ∃ a : Fin N, x a ≠ 0 := by
          by_contra h; push Not at h; exact hx_ne (funext h)
        have ha1 : x a = 1 := by
          rcases zmod2_eq_zero_or_one (x a) with h | h
          · exact absurd h ha
          · exact h
        have hd := hZdiag a
        rw [hZ_outer a a, hZ_outer a ⟨0, by omega⟩, ha1, one_mul, one_mul] at hd
        exact hd.symm
      let σ : ℕ → Bool := fun v =>
        if hv : v ∈ vs then
          zmod2ToBool (x ⟨1 + varIdx vs v, by obtain ⟨hlt, _⟩ := varIdx_spec hv; omega⟩)
        else false
      have hlit_mem (j : Fin m) (idx : ℕ) (hidx : idx < 3) :
          ((φ'.getD j.val []).getD idx (0, true)).1 ∈ vs := by
        let c := φ'.getD j.val []
        have hc_mem : c ∈ φ' := by
          dsimp only [c]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
          exact List.getElem_mem j.isLt
        have hclen : c.length = 3 := h3 _ (hnorm_eq ▸ hc_mem)
        have hidx_lt : idx < c.length := by omega
        have hl_mem : c.getD idx (0, true) ∈ c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact List.getElem_mem hidx_lt
        exact CNF.mem_vars.mpr ⟨c, hc_mem, (c.getD idx (0, true)).2, hl_mem⟩
      have hlit_lt (l : Literal ℕ) (hl : l.1 ∈ vs) : ∀ a ∈ litForm vs l, a < N := by
        intro a ha
        obtain ⟨hidx, _⟩ := varIdx_spec hl
        rw [litForm_apply] at ha
        split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        · rcases ha with rfl | rfl <;> omega
        · subst ha; omega
      have hlit_false_eval (l : Literal ℕ) (hl : l.1 ∈ vs) (hf : Literal.eval σ l = false) :
          ((litForm vs l).map fun a => if h : a < N then x ⟨a, h⟩ else 0).sum = 1 := by
        obtain ⟨hidx, _⟩ := varIdx_spec hl
        have h0N : (0 : ℕ) < N := by omega
        have hvN : 1 + varIdx vs l.1 < N := by omega
        have hσv : σ l.1 ≠ l.2 := by
          intro heq
          have := (Literal.eval_eq_true_iff σ l).mpr heq
          rw [hf] at this; exact Bool.false_ne_true this
        have hxv : zmod2ToBool (x ⟨1 + varIdx vs l.1, hvN⟩) = σ l.1 := by
          simp [σ, hl]
        cases hpol : l.2
        · have htrue : σ l.1 = true := Bool.eq_true_of_not_eq_false (hpol ▸ hσv)
          have hx1 : x ⟨1 + varIdx vs l.1, hvN⟩ = 1 := by
            rw [← boolToZMod2_zmod2ToBool (x ⟨1 + varIdx vs l.1, hvN⟩), hxv, htrue,
              boolToZMod2_true]
          simp only [litForm_apply, hpol, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero, dite_eq_left hvN, hx1]
        · have hfalse : σ l.1 = false := Bool.eq_false_of_not_eq_true (hpol ▸ hσv)
          have hx0' : x ⟨1 + varIdx vs l.1, hvN⟩ = 0 := by
            rw [← boolToZMod2_zmod2ToBool (x ⟨1 + varIdx vs l.1, hvN⟩), hxv, hfalse,
              boolToZMod2_false]
          simp only [litForm_apply, hpol, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, dite_eq_left h0N, dite_eq_left hvN, hx0, hx0']
      have hviol_ge :
          φ.countUnsat σ ≤
            (univ.filter fun p : Fin m × Fin 2 =>
              (let c := φ'.getD p.1.val []
               let l1 := c.getD 0 (0, true)
               let l2 := c.getD 1 (0, true)
               let l3 := c.getD 2 (0, true)
               let wj : Fin N := ⟨1 + n + p.1.val, by omega⟩
               if p.2.val = 0 then
                 Z wj wj + ∑ k : Fin pairs.length, α' k *
                   boolToZMod2 (quadFormEval (litForm vs l1) (litForm vs l2)
                     (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
               else
                 ∑ k : Fin pairs.length, α' k *
                   boolToZMod2 (quadFormEval [wj.val] (litForm vs l3)
                     (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)) ≠ 0).card := by
        have hcount_eq : φ.countUnsat σ =
            (univ.filter fun j : Fin m => (φ'.getD j.val []).eval σ = false).card := by
          conv_lhs => rw [← hnorm_eq]
          rw [CNF.countUnsat_eq_card σ (normCNF φ)]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
          rfl
        rw [hcount_eq]
        have hpick : ∀ j ∈ univ.filter (fun j : Fin m => (φ'.getD j.val []).eval σ = false),
            ∃ s : Fin 2,
              (let c := φ'.getD j.val []
               let l1 := c.getD 0 (0, true)
               let l2 := c.getD 1 (0, true)
               let l3 := c.getD 2 (0, true)
               let wj : Fin N := ⟨1 + n + j.val, by omega⟩
               if s.val = 0 then
                 Z wj wj + ∑ k : Fin pairs.length, α' k *
                   boolToZMod2 (quadFormEval (litForm vs l1) (litForm vs l2)
                     (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)
               else
                 ∑ k : Fin pairs.length, α' k *
                   boolToZMod2 (quadFormEval [wj.val] (litForm vs l3)
                     (pairs.getD k.val (0, 0)).1 (pairs.getD k.val (0, 0)).2)) ≠ 0 := by
          intro j hj
          have hcf : (φ'.getD j.val []).eval σ = false := (Finset.mem_filter.mp hj).2
          let c := φ'.getD j.val []
          let l1 := c.getD 0 (0, true)
          let l2 := c.getD 1 (0, true)
          let l3 := c.getD 2 (0, true)
          let wj : Fin N := ⟨1 + n + j.val, by omega⟩
          have hc_mem : c ∈ φ := by
            rw [← hnorm_eq]
            dsimp only [c]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
            exact List.getElem_mem j.isLt
          have hclen : c.length = 3 := h3 c hc_mem
          have hlf (idx : ℕ) (hidx : idx < 3) : Literal.eval σ (c.getD idx (0, true)) = false := by
            by_contra hne
            have ht : Literal.eval σ (c.getD idx (0, true)) = true :=
              Bool.eq_true_of_not_eq_false hne
            have hidx_lt : idx < c.length := by omega
            have hmem : c.getD idx (0, true) ∈ c := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
              exact List.getElem_mem hidx_lt
            have hct := (Clause.eval_eq_true_iff σ c).mpr
              ⟨_, hmem, (Literal.eval_eq_true_iff σ _).mp ht⟩
            rw [hcf] at hct; exact Bool.false_ne_true hct
          have hm1 := hlit_mem j 0 (by decide)
          have hm2 := hlit_mem j 1 (by decide)
          have hm3 := hlit_mem j 2 (by decide)
          have hf1 := hlit_false_eval l1 hm1 (hlf 0 (by decide))
          have hf2 := hlit_false_eval l2 hm2 (hlf 1 (by decide))
          have hf3 := hlit_false_eval l3 hm3 (hlf 2 (by decide))
          rcases zmod2_eq_zero_or_one (x wj) with hwx | hwx
          · refine ⟨0, ?_⟩
            dsimp only
            simp only [Fin.val_zero, ↓reduceIte]
            rw [hZ_outer wj wj,
              sum_quadFormEval_outer α' x hZ_outer _ _
                (hlit_lt l1 hm1) (hlit_lt l2 hm2), hf1, hf2, hwx]
            decide
          · refine ⟨1, ?_⟩
            dsimp only
            rw [ite_eq_right (by decide : (1 : Fin 2).val ≠ 0),
              sum_quadFormEval_outer α' x hZ_outer _ _
                (fun a ha => by rw [List.mem_singleton.mp ha]; exact wj.isLt) (hlit_lt l3 hm3), hf3]
            have hwj_lt : 1 + n + j.val < N := by omega
            have hwx' : x ⟨1 + n + j.val, hwj_lt⟩ = 1 := hwx
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              dite_eq_left hwj_lt, hwx', one_mul, ne_eq, one_ne_zero, not_false_eq_true]
        choose sChoice hsChoice using hpick
        refine Finset.card_le_card_of_injOn (fun j =>
          if hj : j ∈ univ.filter (fun j : Fin m => (φ'.getD j.val []).eval σ = false) then
            (j, sChoice j hj)
          else (j, 0)) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe] at hj ⊢
          dsimp only
          rw [dite_eq_left hj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsChoice j hj⟩
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_coe] at hj₁ hj₂
          dsimp only at h
          rw [dite_eq_left hj₁, dite_eq_left hj₂] at h
          exact (Prod.mk.injEq ..).mp h |>.1
      let Ex : Fin L → ZMod 2 := fun u =>
        ∑ a : Fin N, boolToZMod2 ((masks.getD u.val []).getD a.val false) * x a
      have htensor_eq :
          (univ.filter fun p : Fin L × Fin L =>
            ∑ a : Fin N, ∑ b : Fin N,
              boolToZMod2 ((masks.getD p.1.val []).getD a.val false) * Z a b *
                boolToZMod2 ((masks.getD p.2.val []).getD b.val false) ≠ 0).card =
          hammingNorm Ex * hammingNorm Ex := by
        have hfac (u v : Fin L) :
            (∑ a : Fin N, ∑ b : Fin N,
              boolToZMod2 ((masks.getD u.val []).getD a.val false) * Z a b *
                boolToZMod2 ((masks.getD v.val []).getD b.val false)) = Ex u * Ex v := by
          simp_rw [hZ_outer]
          dsimp only [Ex]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hfac, mul_ne_zero_iff]
        have hprod :
            (univ.filter fun p : Fin L × Fin L => Ex p.1 ≠ 0 ∧ Ex p.2 ≠ 0) =
              (univ.filter fun u : Fin L => Ex u ≠ 0) ×ˢ
                (univ.filter fun v : Fin L => Ex v ≠ 0) := by
          ext ⟨u, v⟩; simp
        rw [hprod, Finset.card_product]
        rfl
      have hEx_lo : 15 * (L / 32) ≤ hammingNorm Ex := (poweringMasks_weight_bounds hN2 x hx_ne).1
      have htensor_ge : (225 / 1024 : ℝ) * (L : ℝ) ^ 2 ≤ (hammingNorm Ex * hammingNorm Ex : ℝ) := by
        have h1 : (15 : ℝ) * ((L / 32 : ℕ) : ℝ) ≤ (hammingNorm Ex : ℝ) := by exact_mod_cast hEx_lo
        have h2 : (32 : ℝ) * ((L / 32 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hL_div32
        have h0 : (0 : ℝ) ≤ (L / 32 : ℕ) := Nat.cast_nonneg _
        nlinarith only [h1, h2, h0]
      have hunsat_σ : (1 / (3 * 2 ^ 77) : ℝ) ≤ (φ.countUnsat σ : ℝ) / (m : ℝ) := by
        have := (CNF.le_unsatVal_iff (φ := φ)).mp
          (by linarith only [hunsat] : (1 / (3 * 2 ^ 77) : ℝ) ≤ φ.unsatVal) σ
        simpa only [m, φ', hnorm_eq] using this
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hcount_ge : (1 / (3 * 2 ^ 77) : ℝ) * (m : ℝ) ≤ (φ.countUnsat σ : ℝ) := by
        rwa [le_div_iff₀ (by linarith only [hm_real] : (0 : ℝ) < m)] at hunsat_σ
      have hW2_real : (W2 : ℝ) = (3 * 2 ^ 75 : ℝ) * (L : ℝ) ^ 2 := by
        have : W2 = (3 * 2 ^ 75) * (L * L) := by simp [W2, gapRepFactor_eq]
        rw [this]; push_cast; ring
      have heq_ge : (256 / 1024 : ℝ) * (L : ℝ) ^ 2 ≤ (W2 : ℝ) * (φ.countUnsat σ : ℝ) := by
        rw [hW2_real]
        have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hcount_ge, hm_real, hL2]
      have hwt_real : ((hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix)) : ℝ) ≥
          (hammingNorm Ex * hammingNorm Ex : ℝ) + (W2 : ℝ) * (φ.countUnsat σ : ℝ) := by
        have hnat : hammingNorm Ex * hammingNorm Ex + W2 * φ.countUnsat σ ≤
            hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix) := by
          rw [hwt]
          change _ ≤ _ + W2 * _
          rw [htensor_eq]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left W2 hviol_ge) _
        exact_mod_cast hnat
      have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
      rw [hthresh_real]
      linarith only [htensor_ge, heq_ge, hwt_real, hL2_pos]
    · -- Rank ≥ 2 case
      have hwt_ge :
          (univ.filter fun p : Fin L × Fin L =>
            ∑ a : Fin N, ∑ b : Fin N,
              boolToZMod2 ((masks.getD p.1.val []).getD a.val false) * Z a b *
                boolToZMod2 ((masks.getD p.2.val []).getD b.val false) ≠ 0).card ≤
          hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix) := by
        rw [hwt]
        exact Nat.le_add_right _ _
      have hrank2_real : (3 : ℝ) * (15 * ((L / 32 : ℕ) : ℝ)) ^ 2 ≤
          2 * ((hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix)) : ℝ) := by
        have h1 : 3 * (15 * (L / 32)) ^ 2 ≤ 2 * hammingNorm (α ᵥ* (gapMWCReduction φ).toMatrix) :=
          le_trans hrank2 (Nat.mul_le_mul_left 2 hwt_ge)
        exact_mod_cast h1
      have h2 : (32 : ℝ) * ((L / 32 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hL_div32
      have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
      rw [hthresh_real]
      nlinarith only [hrank2_real, h2, hL2_pos]

/-! ### Theorem 2.4 & Corollary 2.5 -/

/-- **Theorem 2.4 (`thm:known-gap`, Austrin–Khot 2014, `main.tex:151-154`)**: `(9 / 8)-GapMWC` is
`NP`-hard under deterministic polynomial-time reductions. -/
theorem gapMWC_npHard :
    PromiseProblem.NPHard encGapMWCInstance (GapMWC (9 / 8)) :=
  GapExactThreeSAT_npHard.trans polyTimeReducible_GapExactThreeSAT_GapMWC

/-- **Theorem 2.4 (existential form, `main.tex:151-154`)**: There exists a constant `λ > 1` such
that `λ-GapMWC` is `NP`-hard. -/
theorem exists_gapMWC_npHard :
    ∃ lam : ℝ, 1 < lam ∧ PromiseProblem.NPHard encGapMWCInstance (GapMWC lam) :=
  ⟨9 / 8, by norm_num, gapMWC_npHard⟩

/-- **Corollary 2.5 (`coro:hardness-of-code`, `main.tex:157-161`)**: Unless `NP ⊆ BQP`, there is
no `BQP` algorithm for `(9 / 8)-GapMWC`. -/
theorem coro_hardness_of_code (hBQP : GapMWC (9 / 8) ∈ PromiseBQP encGapMWCInstance)
    {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ BQP enc :=
  npHard_NP_subset_BQP_of_mem_PromiseBQP gapMWC_npHard hBQP enc

end Papers.arxiv_2606_19545
