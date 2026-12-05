module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.Symmetries
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Non-Vacuity and Boundary Witnesses

Concrete finite-period non-vacuity witnesses for $\mathcal{NOS}_k(n)$ and finite witnesses
documenting boundary behavior and parity clauses in Lemma 2.2 of Mitchell and Wild
(*New upper bounds for the period of a negative orientable sequence*, `arXiv:2602.04433v3`).

## Main declarations

* `Papers.arxiv_2602_04433.isNegOrientableSeq_of_fin_cycle`: cyclic `Fin m`-window criterion
  for `IsNegOrientableSeq`
* `Papers.arxiv_2602_04433.exists_nos_three_two`,
  `Papers.arxiv_2602_04433.exists_nos_four_two`,
  `Papers.arxiv_2602_04433.exists_nos_three_three`,
  `Papers.arxiv_2602_04433.isNegOrientableSeq_not_trivial`,
  `Papers.arxiv_2602_04433.exists_nos_of_lt_k_two_le_n`: non-vacuity and non-triviality
  witnesses for `IsNegOrientableSeq`
* `Papers.arxiv_2602_04433.lemma22_iv_n1_boundary`,
  `Papers.arxiv_2602_04433.lemma22_vii_n1_boundary`,
  `Papers.arxiv_2602_04433.lemma22_viii_n1_boundary`,
  `Papers.arxiv_2602_04433.lemma22_ix_n1_boundary`: boundary behavior of Lemma 2.2 at `n = 1`
* `Papers.arxiv_2602_04433.lemma22_vii_odd_even_witness`: witness `(0, 2, 0)` over `ZMod 4`
  confirming the odd-`n`, even-`k` clause of Lemma 2.2(vii)

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Lemma 2.2 and Table 2.

## Formalization notes

* Lemma 2.2 in `arXiv:2602.04433v3` states `n ≥ 1` in its preamble, whereas Section 2.1 defines
  uniform, alternating, negatively-alternating, left-sns, and right-sns tuples under `n ≥ 2`. The
  `n = 1` boundary witnesses below record the resulting counts on `1`-tuples.
* `lemma22_vii_odd_even_witness` verifies that `(0, 2, 0)` over `ZMod 4` is alternating and
  negasymmetric without being negatively-alternating, confirming the v3 clause in Lemma 2.2(vii)
  ("but they are not if `n` is odd and `k` is even").
-/

public section

namespace Papers.arxiv_2602_04433

open scoped Finset

section NonVacuityWitnesses

/-- A finite cycle `w : Fin m → ZMod k` extends periodically to an `IsNegOrientableSeq n m`
whenever its `m` cyclic `n`-windows are pairwise distinct and disjoint from all negated-reversed
cyclic `n`-windows. -/
theorem isNegOrientableSeq_of_fin_cycle {k n m : ℕ} (hk : 1 < k) (hn : 1 < n) (hm : 0 < m)
    (w : Fin m → ZMod k)
    (hwin : ∀ i j : Fin m,
      (∀ r : Fin n, w ⟨(i.1 + r.1) % m, Nat.mod_lt _ hm⟩ =
        w ⟨(j.1 + r.1) % m, Nat.mod_lt _ hm⟩) → i = j)
    (hneg : ∀ i j : Fin m, ∃ r : Fin n,
      w ⟨(i.1 + r.1) % m, Nat.mod_lt _ hm⟩ ≠
        -(w ⟨(j.1 + (n - 1 - r.1)) % m, Nat.mod_lt _ hm⟩)) :
    IsNegOrientableSeq n m
      (fun i : ℤ ↦ w ⟨(i % (m : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos i (Int.natCast_pos.mpr hm)
        have hnn := Int.emod_nonneg i (Int.ne_of_gt (Int.natCast_pos.mpr hm))
        omega⟩) := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hm_ne : (m : ℤ) ≠ 0 := Int.ne_of_gt hm_pos
  let idx : ℤ → Fin m := fun i ↦ ⟨(i % (m : ℤ)).toNat, by
    have hlt := Int.emod_lt_of_pos i hm_pos
    have hnn := Int.emod_nonneg i hm_ne
    omega⟩
  let s : ℤ → ZMod k := fun i ↦ w (idx i)
  have hidx_cast (x : ℤ) : ((idx x).1 : ℤ) = x % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x hm_ne)
  have hidx_shift (i : ℤ) (r : ℕ) :
      idx (i + (r : ℤ)) = ⟨((idx i).1 + r) % m, Nat.mod_lt _ hm⟩ := by
    ext
    have hmod : i + (r : ℤ) ≡ ((idx i).1 : ℤ) + (r : ℤ) [ZMOD (m : ℤ)] :=
      ((Int.mod_modEq i (m : ℤ)).symm.trans (by rw [hidx_cast])).add_right (r : ℤ)
    rw [Int.ModEq] at hmod
    have hnat : ((idx i).1 : ℤ) + (r : ℤ) = (((idx i).1 + r : ℕ) : ℤ) := by push_cast; ring
    have heq : (i + (r : ℤ)) % (m : ℤ) = ((((idx i).1 + r) % m : ℕ) : ℤ) := by
      rw [hmod, hnat, Int.natCast_mod]
    change ((i + (r : ℤ)) % (m : ℤ)).toNat = ((idx i).1 + r) % m
    rw [heq, Int.toNat_natCast]
  have hs_shift (i : ℤ) (r : ℕ) :
      s (i + (r : ℤ)) = w ⟨((idx i).1 + r) % m, Nat.mod_lt _ hm⟩ := by
    dsimp only [s]; rw [hidx_shift]
  refine ⟨⟨hk, hn, hm, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i j heq ↦ ?_⟩
  · change s (i + (m : ℤ)) = s i
    dsimp only [s]; congr 1; ext
    simp [idx, Int.add_emod_right]
  · have hall : ∀ r : Fin n, w ⟨((idx i).1 + r.1) % m, Nat.mod_lt _ hm⟩ =
        w ⟨((idx j).1 + r.1) % m, Nat.mod_lt _ hm⟩ := by
      intro r
      have hget := congrArg (fun v : DeBruijnVertex (ZMod k) n ↦
        v.val[r.1]'(by rw [v.length_val]; exact r.2)) hij
      rw [biSliceVertex_getElem _ i r.2, biSliceVertex_getElem _ j r.2] at hget
      change s (i + (r.1 : ℤ)) = s (j + (r.1 : ℤ)) at hget
      rwa [hs_shift i r.1, hs_shift j r.1] at hget
    have heq_idx := hwin (idx i) (idx j) hall
    have hcast_eq : ((idx i).1 : ℤ) = ((idx j).1 : ℤ) :=
      congrArg (fun x : Fin m ↦ (x.1 : ℤ)) heq_idx
    rw [hidx_cast, hidx_cast] at hcast_eq
    exact hcast_eq
  · obtain ⟨r, hr⟩ := hneg (idx i) (idx j)
    apply hr
    have hget := congrArg (fun v : DeBruijnVertex (ZMod k) n ↦
      v.val[r.1]'(by rw [v.length_val]; exact r.2)) heq
    rw [biSliceVertex_getElem _ i r.2, negRevTuple_getElem _ r.2,
      biSliceVertex_getElem _ j (by omega)] at hget
    change s (i + (r.1 : ℤ)) = -(s (j + ((n - 1 - r.1 : ℕ) : ℤ))) at hget
    rwa [hs_shift i r.1, hs_shift j (n - 1 - r.1)] at hget

/-- Optimal `NOS_3(2)` witness of period `3` (Table 2, `w = ![0, 1, 1]` over `ZMod 3`). -/
theorem exists_nos_three_two : ∃ s : ℤ → ZMod 3, IsNegOrientableSeq 2 3 s :=
  ⟨_, isNegOrientableSeq_of_fin_cycle (by decide) (by decide) (by decide)
    (![0, 1, 1] : Fin 3 → ZMod 3) (by decide) (by decide)⟩

/-- Optimal `NOS_4(2)` witness of period `5` (Table 2, `w = ![0, 1, 1, 2, 1]` over `ZMod 4`). -/
theorem exists_nos_four_two : ∃ s : ℤ → ZMod 4, IsNegOrientableSeq 2 5 s :=
  ⟨_, isNegOrientableSeq_of_fin_cycle (by decide) (by decide) (by decide)
    (![0, 1, 1, 2, 1] : Fin 5 → ZMod 4) (by decide) (by decide)⟩

/-- Optimal `NOS_3(3)` witness of period `10` (Table 2, `w = ![0, 0, 1, 0, 1, 1, 1, 2, 1, 1]`). -/
theorem exists_nos_three_three : ∃ s : ℤ → ZMod 3, IsNegOrientableSeq 3 10 s :=
  ⟨_, isNegOrientableSeq_of_fin_cycle (by decide) (by decide) (by decide)
    (![0, 0, 1, 0, 1, 1, 1, 2, 1, 1] : Fin 10 → ZMod 3) (by decide) (by decide)⟩

/-- Non-triviality witness for `IsNegOrientableSeq`: there exists a sequence of period `m > 1`
containing `[0, 1]` as a `2`-window, while the constant `0` sequence over `ZMod 3` is not a
negative orientable sequence. -/
theorem isNegOrientableSeq_not_trivial :
    (∃ (m : ℕ) (s : ℤ → ZMod 3) (i : ℤ), 1 < m ∧ IsNegOrientableSeq 2 m s ∧
      biSliceVertex s i 2 = DeBruijnVertex.mk ([0, 1] : List (ZMod 3)) rfl) ∧
      ¬ IsNegOrientableSeq 2 3 (fun _ : ℤ ↦ (0 : ZMod 3)) := by
  refine ⟨⟨3, _, 0, by decide, isNegOrientableSeq_of_fin_cycle (by decide) (by decide) (by decide)
    (![0, 1, 1] : Fin 3 → ZMod 3) (by decide) (by decide), ?_⟩, ?_⟩
  · ext1
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [biSliceVertex_val, List.length_ofFn] at hj
    rw [biSliceVertex_getElem _ 0 hj]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  · intro h
    exact h.ne_negRevTuple 0 0 (by decide)

/-- Universal non-vacuity witness: for every `2 < k` and `2 ≤ n`, the period-`3` sequence
`0, 1, 1, 0, 1, 1, ...` over `ZMod k` is a negative orientable sequence of order `n` and period
`3`. -/
theorem exists_nos_of_lt_k_two_le_n {k n : ℕ} (hk : 2 < k) (hn : 2 ≤ n) :
    ∃ s : ℤ → ZMod k, IsNegOrientableSeq n 3 s := by
  have nz : NeZero k := ⟨by omega⟩
  let s : ℤ → ZMod k := fun i ↦ if i % 3 = 0 then 0 else 1
  have h10 : (1 : ZMod k) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have hv1 : ((1 : ℕ) : ZMod k).val = 1 := ZMod.val_natCast_of_lt (by omega)
    rw [Nat.cast_one] at hv1
    rw [hv1, ZMod.val_zero] at hv
    omega
  have h1m1 : (1 : ZMod k) ≠ -(1 : ZMod k) := by
    intro h
    have h2 : ((2 : ℕ) : ZMod k) = 0 := by
      calc ((2 : ℕ) : ZMod k) = 1 + 1 := by norm_num
        _ = 0 := eq_neg_iff_add_eq_zero.mp h
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hv
    omega
  have hs_zero (x : ℤ) : s x = 0 ↔ x % 3 = 0 := by
    dsimp only [s]; split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false h10 h
  refine ⟨s, ⟨⟨by omega, by omega, by decide, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i j heq ↦ ?_⟩⟩
  · dsimp only [s]; simp [Int.add_emod_right]
  · have hget (r : ℕ) (hr : r < n) : s (i + (r : ℤ)) = s (j + (r : ℤ)) := by
      have hg := congrArg (fun v : DeBruijnVertex (ZMod k) n ↦
        v.val[r]'(by rw [v.length_val]; exact hr)) hij
      rwa [biSliceVertex_getElem _ i hr, biSliceVertex_getElem _ j hr] at hg
    have hm0 : i % 3 = 0 ↔ j % 3 = 0 := by
      simpa [hs_zero] using congrArg (· = (0 : ZMod k)) (hget 0 (by omega))
    have hm1 : (i + 1) % 3 = 0 ↔ (j + 1) % 3 = 0 := by
      simpa [hs_zero] using congrArg (· = (0 : ZMod k)) (hget 1 (by omega))
    rw [Int.ModEq]; omega
  · have hcontra (r : ℕ) (hr : r < n) (hsr : s (i + (r : ℤ)) = 1) : False := by
      have hget := congrArg (fun v : DeBruijnVertex (ZMod k) n ↦
        v.val[r]'(by rw [v.length_val]; exact hr)) heq
      rw [biSliceVertex_getElem _ i hr, negRevTuple_getElem _ hr,
        biSliceVertex_getElem _ j (by omega), hsr] at hget
      dsimp only [s] at hget
      split_ifs at hget
      · rw [neg_zero] at hget; exact h10 hget
      · exact h1m1 hget
    by_cases hi0 : i % 3 = 0
    · refine hcontra 1 (by omega) ?_
      dsimp only [s]; rw [ite_eq_right_iff.mpr (by omega)]
    · refine hcontra 0 (by omega) ?_
      dsimp only [s]; simp [hi0]

end NonVacuityWitnesses

section BoundaryWitnesses

/-- **Boundary note (Lemma 2.2(iv) at `n = 1`)**: Section 2.1 defines `uniform` and
`negatively-alternating` under `n ≥ 2`. Over `ZMod 3`, every `1`-tuple satisfies both predicates
vacuously, so the `n = 1` count is `3` rather than `1`. -/
theorem lemma22_iv_n1_boundary :
    #{u : DeBruijnVertex (ZMod 3) 1 | IsUniform u ∧ IsNegativelyAlternating u} = 3 ∧
      (3 ≠ 1) := by
  have hf : (Finset.univ.filter fun u : DeBruijnVertex (ZMod 3) 1 ↦
      IsUniform u ∧ IsNegativelyAlternating u) = Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨isUniform_one u, isNegativelyAlternating_one u⟩
  rw [hf, Finset.card_univ, DeBruijnVertex.card, ZMod.card]
  exact ⟨rfl, by decide⟩

/-- **Boundary note (Lemma 2.2(vii) at `n = 1`)**: Section 2.1 defines `alternating` under
`n ≥ 2`. Over `ZMod 4`, no `1`-tuple is alternating, so the `n = 1` count is `0` rather than `2`. -/
theorem lemma22_vii_n1_boundary :
    #{u : DeBruijnVertex (ZMod 4) 1 | IsAlternating u ∧ IsNegasymmetric u} = 0 ∧ (0 ≠ 2) := by
  have hf : (Finset.univ.filter fun u : DeBruijnVertex (ZMod 4) 1 ↦
      IsAlternating u ∧ IsNegasymmetric u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro u _ ⟨ha, _⟩
    exact absurd ha.1 (by omega)
  rw [hf, Finset.card_empty]
  exact ⟨rfl, by decide⟩

/-- **Boundary note (Lemma 2.2(viii) at `n = 1`)**: Section 2.1 defines `left-sns` under `n ≥ 2`.
Over `ZMod 3`, no `1`-tuple is left-semi-negasymmetric, so the `n = 1` count is `0` rather than
`3`. -/
theorem lemma22_viii_n1_boundary :
    #{u : DeBruijnVertex (ZMod 3) 1 | IsLeftSns u} = 0 ∧ (0 ≠ 3) := by
  have hf : (Finset.univ.filter fun u : DeBruijnVertex (ZMod 3) 1 ↦ IsLeftSns u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro u _ hl
    exact absurd hl.1 (by omega)
  rw [hf, Finset.card_empty]
  exact ⟨rfl, by decide⟩

/-- **Boundary note (Lemma 2.2(ix) at `n = 1`)**: Section 2.1 defines `left-sns` under `n ≥ 2`.
Over `ZMod 3`, no `1`-tuple is left-semi-negasymmetric, so the `n = 1` count of non-uniform
left-sns `1`-tuples is `0` rather than `3 - 1 = 2`. -/
theorem lemma22_ix_n1_boundary :
    #{u : DeBruijnVertex (ZMod 3) 1 | ¬ IsUniform u ∧ IsLeftSns u} = 0 ∧
      (0 ≠ 3 ^ ((1 + 1) / 2) - 1) := by
  have hf : (Finset.univ.filter fun u : DeBruijnVertex (ZMod 3) 1 ↦
      ¬ IsUniform u ∧ IsLeftSns u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro u _ ⟨_, hl⟩
    exact absurd hl.1 (by omega)
  rw [hf, Finset.card_empty]
  exact ⟨rfl, by decide⟩

/-- **Lemma 2.2(vii) odd-`n`, even-`k` witness**: `(0, 2, 0)` over `ZMod 4` (`n = 3`, `k = 4`)
is alternating and negasymmetric without being negatively-alternating, confirming the v3 clause
("but they are not if `n` is odd and `k` is even"). -/
theorem lemma22_vii_odd_even_witness :
    let u : DeBruijnVertex (ZMod 4) 3 := DeBruijnVertex.mk ([0, 2, 0] : List (ZMod 4)) rfl;
    IsAlternating u ∧ IsNegasymmetric u ∧ ¬ IsNegativelyAlternating u := by
  decide

end BoundaryWitnesses

end Papers.arxiv_2602_04433
