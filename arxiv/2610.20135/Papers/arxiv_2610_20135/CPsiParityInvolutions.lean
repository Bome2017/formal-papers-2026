module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.CPsiParitySetup
public import Papers.arxiv_2610_20135.Defs

import Papers.arxiv_2610_20135.QuadraticPrelims

/-!
# Involutions on Positive and Negative Shift Sets for `c_ψ(n) (mod 2)`

Wang-style involution parity theorems `card_uPos_modEq_two` and `card_uNeg_modEq_two` reducing
the filtered cardinalities of `uPosSet N` and `uNegSet N` modulo `2` to diagonal quadratic-pair
and divisor-pair counts.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `card_uPos_modEq_two`: modulo-`2` reduction of `(uPosSet N).filter ...`.
* `card_uNeg_modEq_two`: modulo-`2` reduction of `(uNegSet N).filter ...`.

## Source correspondence

Supporting involution lemmas for Section 2 (`\label{thm:d}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

/-- Modulo-`2` reduction of the positive-shift set via an involution fixing `s = t` and
`t = 2s`. -/
lemma card_uPos_modEq_two (N : ℕ) :
    ((uPosSet N).filter fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ)).card ≡
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (6 * p.2 + 5) = 2 * N).card +
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        p.1 * (6 * p.2 + 5) = N).card [MOD 2] := by
  set Apos := (uPosSet N).filter fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ)
  set Bpos := (uPosSet N).filter fun x ↦ 2 * (x.1.2 : ℤ) + 1 ≤ x.2
  set Cpos := (uPosSet N).filter fun x ↦ x.1.2 ≤ x.1.1
  set Dpos := (uPosSet N).filter fun x ↦ x.1.1 + 1 ≤ x.1.2
  have hAB : (uPosSet N).card = Apos.card + Bpos.card := by
    have hB : (uPosSet N).filter (fun x ↦ ¬ x.2 ≤ 2 * (x.1.2 : ℤ)) = Bpos := by
      ext x; simp [Bpos]
    rw [← Finset.card_filter_add_card_filter_not (fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ)) (s := uPosSet N),
      hB]
  have hCD : (uPosSet N).card = Cpos.card + Dpos.card := by
    have hD : (uPosSet N).filter (fun x ↦ ¬ x.1.2 ≤ x.1.1) = Dpos := by
      ext x; simp [Dpos]
    rw [← Finset.card_filter_add_card_filter_not (fun x ↦ x.1.2 ≤ x.1.1) (s := uPosSet N), hD]
  have hBD : Bpos.card = Dpos.card := by
    refine Finset.card_nbij'
      (fun x ↦ ((x.1.1, x.1.2 + x.1.1), x.2 - 4 * (x.1.2 : ℤ) - 2 * (x.1.1 : ℤ)))
      (fun y ↦ ((y.1.1, y.1.2 - y.1.1), y.2 + 4 * (y.1.2 : ℤ) - 2 * (y.1.1 : ℤ)))
      ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_mem, hk_ge⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      obtain ⟨hbox, hk_lo, heq⟩ := Finset.mem_filter.mp hx_mem
      obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
      obtain ⟨ht_box, hs_box⟩ := Finset.mem_product.mp hts_box
      have ht1 := (Finset.mem_Icc.mp ht_box).1
      have hs1 := (Finset.mem_Icc.mp hs_box).1
      set s' := x.1.2 + x.1.1
      set k' := x.2 - 4 * (x.1.2 : ℤ) - 2 * (x.1.1 : ℤ)
      have hk'_lo : -2 * (s' : ℤ) + 1 ≤ k' := by dsimp [s', k']; omega
      have heq' : 6 * (s' : ℤ) ^ 2 + 3 * (x.1.1 : ℤ) * k' +
          (pentagonal (x.1.1 : ℤ) : ℤ) = (N : ℤ) := by
        dsimp [s', k']; linarith
      have hb := pos_box_bounds ht1 (by omega : 1 ≤ s') hk'_lo heq'
      have hs'_1 : 1 ≤ s' := by omega
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, hb.1⟩,
          Finset.mem_Icc.mpr ⟨hs'_1, hb.2.1⟩⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk'_lo, heq'⟩, ?_⟩)
      dsimp only [s']; omega
    · intro y hy
      obtain ⟨hy_mem, hs_gt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      obtain ⟨hbox, hk_lo, heq⟩ := Finset.mem_filter.mp hy_mem
      obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
      obtain ⟨ht_box, _⟩ := Finset.mem_product.mp hts_box
      have ht1 := (Finset.mem_Icc.mp ht_box).1
      set s := y.1.2 - y.1.1
      have hs1 : 1 ≤ s := by dsimp [s]; omega
      have hs_cast : (s : ℤ) = (y.1.2 : ℤ) - (y.1.1 : ℤ) := by omega
      set k := y.2 + 4 * (y.1.2 : ℤ) - 2 * (y.1.1 : ℤ)
      have hk_lo' : -2 * (s : ℤ) + 1 ≤ k := by dsimp [k]; omega
      have hk_ge : 2 * (s : ℤ) + 1 ≤ k := by dsimp [k]; omega
      have heq' : 6 * (s : ℤ) ^ 2 + 3 * (y.1.1 : ℤ) * k +
          (pentagonal (y.1.1 : ℤ) : ℤ) = (N : ℤ) := by
        rw [hs_cast]; dsimp [k]; linarith
      have hb := pos_box_bounds ht1 hs1 hk_lo' heq'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, hb.1⟩,
          Finset.mem_Icc.mpr ⟨hs1, hb.2.1⟩⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_lo', heq'⟩, ?_⟩)
      exact hk_ge
    · intro x _
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; push_cast; ring)
    · intro y hy
      obtain ⟨_, hs_gt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hs_cast : ((y.1.2 - y.1.1 : ℕ) : ℤ) = (y.1.2 : ℤ) - (y.1.1 : ℤ) := by omega
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; rw [hs_cast]; ring)
  have hAC : Apos.card = Cpos.card := by omega
  let f : (ℕ × ℕ) × ℤ → (ℕ × ℕ) × ℤ := fun x ↦
    if x.1.2 < x.1.1 then ((x.1.1, x.1.1 - x.1.2), x.2 + 4 * (x.1.2 : ℤ) - 2 * (x.1.1 : ℤ))
    else x
  have hmod := even_card_of_involutive Cpos f (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · set Cfix := Cpos.filter fun x ↦ f x = x
    set C1 := Cfix.filter fun x ↦ x.1.2 = x.1.1
    set C3 := Cfix.filter fun x ↦ x.1.1 = 2 * x.1.2
    have hCfix_split : Cfix.card = C1.card + C3.card := by
      have hunion : Cfix = C1 ∪ C3 := by
        ext x
        simp only [C1, C3, Cfix, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hxC, hfx⟩ ↦ ?_, by rintro (h | h) <;> exact h.1⟩
        have hle := (Finset.mem_filter.mp hxC).2
        by_cases hlt : x.1.2 < x.1.1
        · have hfx' := hfx
          dsimp only [f] at hfx'
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hfx'
          have hs_eq : x.1.1 - x.1.2 = x.1.2 := congrArg (fun y ↦ y.1.2) hfx'
          exact Or.inr ⟨⟨hxC, hfx⟩, by omega⟩
        · exact Or.inl ⟨⟨hxC, hfx⟩, by omega⟩
      have hdisj : Disjoint C1 C3 := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [C1, C3, Cfix, Finset.mem_filter] at h1 h2
        have hx_mem := (Finset.mem_filter.mp h1.1.1).1
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hx_mem).1).1).2).1
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hC1_eq : C1.card = ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (6 * p.2 + 5) = 2 * N).card := by
      refine Finset.card_nbij'
        (fun x ↦ (x.1.1, (x.2 + 2 * (x.1.1 : ℤ) - 1).toNat))
        (fun p ↦ ((p.1, p.1), (p.2 : ℤ) - 2 * (p.1 : ℤ) + 1)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxFix, hst⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        obtain ⟨hbox, hk_lo, heq⟩ := Finset.mem_filter.mp hxU
        obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
        obtain ⟨ht_box, _⟩ := Finset.mem_product.mp hts_box
        have ht_icc := Finset.mem_Icc.mp ht_box
        rw [hst] at hk_lo heq
        set j := (x.2 + 2 * (x.1.1 : ℤ) - 1).toNat
        have hj_cast : (j : ℤ) = x.2 + 2 * (x.1.1 : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        have hid := pos_identity_2N x.1.1 x.1.1 x.2
        rw [heq] at hid
        have heq_p : 3 * x.1.1 ^ 2 + x.1.1 * (6 * j + 5) = 2 * N := by
          zify
          rw [hj_cast]
          linarith [show 3 * (2 * (x.1.1 : ℤ) - (x.1.1 : ℤ)) ^ 2 +
            6 * (x.1.1 : ℤ) * (x.2 + 2 * (x.1.1 : ℤ) - 1) + 5 * (x.1.1 : ℤ) =
            3 * (x.1.1 : ℤ) ^ 2 + (x.1.1 : ℤ) * (6 * (x.2 + 2 * (x.1.1 : ℤ) - 1) + 5) by ring]
        have hj_lt : j < N := by
          have h1 : 3 * x.1.1 ^ 2 ≥ 3 := by nlinarith [ht_icc.1]
          have h2 : x.1.1 * (6 * j + 5) ≥ 1 * (6 * j + 5) := Nat.mul_le_mul_right _ ht_icc.1
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ht_box, Finset.mem_range.mpr hj_lt⟩, heq_p⟩)
      · intro p hp
        obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hp1_box, _⟩ := Finset.mem_product.mp hp_box
        have hp1 := Finset.mem_Icc.mp hp1_box
        set k : ℤ := (p.2 : ℤ) - 2 * (p.1 : ℤ) + 1
        have hk_lo : -2 * (p.1 : ℤ) + 1 ≤ k := by dsimp [k]; omega
        have heq_z : 6 * (p.1 : ℤ) ^ 2 + 3 * (p.1 : ℤ) * k +
            (pentagonal (p.1 : ℤ) : ℤ) = (N : ℤ) := by
          have hid := pos_identity_2N p.1 p.1 k
          have heqz : 3 * (p.1 : ℤ) ^ 2 + (p.1 : ℤ) * (6 * (p.2 : ℤ) + 5) = 2 * (N : ℤ) := by
            exact_mod_cast heq
          have halg : 3 * (2 * (p.1 : ℤ) - (p.1 : ℤ)) ^ 2 +
              6 * (p.1 : ℤ) * (k + 2 * (p.1 : ℤ) - 1) + 5 * (p.1 : ℤ) =
              3 * (p.1 : ℤ) ^ 2 + (p.1 : ℤ) * (6 * (p.2 : ℤ) + 5) := by
            dsimp [k]; ring
          linarith
        have hb := pos_box_bounds hp1.1 hp1.1 hk_lo heq_z
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨hp1_box, hp1_box⟩, Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩,
            hk_lo, heq_z⟩, le_rfl⟩, ?_⟩, rfl⟩)
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
      · intro x hx
        obtain ⟨hxFix, hst⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        have hk_lo := (Finset.mem_filter.mp hxU).2.1
        rw [hst] at hk_lo
        refine Prod.ext (Prod.ext rfl hst.symm) ?_
        dsimp only
        have hj_cast : (((x.2 + 2 * (x.1.1 : ℤ) - 1).toNat : ℕ) : ℤ) =
            x.2 + 2 * (x.1.1 : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        linarith
      · intro p _; exact Prod.ext rfl (by dsimp only; omega)
    have hC3_eq : C3.card = ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        p.1 * (6 * p.2 + 5) = N).card := by
      refine Finset.card_nbij'
        (fun x ↦ (x.1.2, (x.2 + 2 * (x.1.2 : ℤ) - 1).toNat))
        (fun p ↦ ((2 * p.1, p.1), (p.2 : ℤ) - 2 * (p.1 : ℤ) + 1)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxFix, ht2s⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        obtain ⟨hbox, hk_lo, heq⟩ := Finset.mem_filter.mp hxU
        obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
        obtain ⟨ht_box, _⟩ := Finset.mem_product.mp hts_box
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hts_box).2).1
        set j := (x.2 + 2 * (x.1.2 : ℤ) - 1).toNat
        have hj_cast : (j : ℤ) = x.2 + 2 * (x.1.2 : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        have hid := pos_identity_2N x.1.1 x.1.2 x.2
        rw [heq, ht2s] at hid
        have heq_p : x.1.2 * (6 * j + 5) = N := by
          zify
          rw [hj_cast]
          have hzero : 3 * (2 * (x.1.2 : ℤ) - ((2 * x.1.2 : ℕ) : ℤ)) ^ 2 = 0 := by
            push_cast; ring
          have h6 : 6 * ((2 * x.1.2 : ℕ) : ℤ) * (x.2 + 2 * (x.1.2 : ℤ) - 1) +
              5 * ((2 * x.1.2 : ℕ) : ℤ) =
              2 * ((x.1.2 : ℤ) * (6 * (x.2 + 2 * (x.1.2 : ℤ) - 1) + 5)) := by
            push_cast; ring
          linarith
        have hsN : x.1.2 ≤ N := by nlinarith [hs1]
        have hj_lt : j < N := by
          have : 6 * j < N := by
            have : 1 * (6 * j) ≤ x.1.2 * (6 * j) := Nat.mul_le_mul_right _ hs1
            nlinarith
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsN⟩,
            Finset.mem_range.mpr hj_lt⟩, heq_p⟩)
      · intro p hp
        obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hp1_box, _⟩ := Finset.mem_product.mp hp_box
        have hp1 := Finset.mem_Icc.mp hp1_box
        set k : ℤ := (p.2 : ℤ) - 2 * (p.1 : ℤ) + 1
        have hk_lo : -2 * (p.1 : ℤ) + 1 ≤ k := by dsimp [k]; omega
        have heq_z : 6 * (p.1 : ℤ) ^ 2 + 3 * ((2 * p.1 : ℕ) : ℤ) * k +
            (pentagonal ((2 * p.1 : ℕ) : ℤ) : ℤ) = (N : ℤ) := by
          have hid := pos_identity_2N (2 * p.1) p.1 k
          have heqz : (p.1 : ℤ) * (6 * (p.2 : ℤ) + 5) = (N : ℤ) := by exact_mod_cast heq
          have halg : 3 * (2 * (p.1 : ℤ) - ((2 * p.1 : ℕ) : ℤ)) ^ 2 +
              6 * ((2 * p.1 : ℕ) : ℤ) * (k + 2 * (p.1 : ℤ) - 1) +
              5 * ((2 * p.1 : ℕ) : ℤ) = 2 * ((p.1 : ℤ) * (6 * (p.2 : ℤ) + 5)) := by
            dsimp [k]; ring
          linarith
        have h2p1 : 1 ≤ 2 * p.1 := by omega
        have hb := pos_box_bounds h2p1 hp1.1 hk_lo heq_z
        have hp_le_2p : p.1 ≤ 2 * p.1 := by omega
        have hp_lt_2p : p.1 < 2 * p.1 := by omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h2p1, hb.1⟩, hp1_box⟩,
            Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_lo, heq_z⟩, hp_le_2p⟩, ?_⟩, rfl⟩)
        dsimp only [f]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt_2p h]
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only; omega
        · dsimp only; push_cast; ring
      · intro x hx
        obtain ⟨hxFix, ht2s⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        have hk_lo := (Finset.mem_filter.mp hxU).2.1
        refine Prod.ext (Prod.ext ht2s.symm rfl) ?_
        dsimp only
        have hj_cast : (((x.2 + 2 * (x.1.2 : ℤ) - 1).toNat : ℕ) : ℤ) =
            x.2 + 2 * (x.1.2 : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        linarith
      · intro p _; exact Prod.ext rfl (by dsimp only; omega)
    rw [hAC, ← hC1_eq, ← hC3_eq, ← hCfix_split]
    exact hmod
  · obtain ⟨hxU, hle⟩ := Finset.mem_filter.mp hx
    obtain ⟨hbox, hk_lo, heq⟩ := Finset.mem_filter.mp hxU
    obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
    obtain ⟨ht_box, hs_box⟩ := Finset.mem_product.mp hts_box
    have ht1 := (Finset.mem_Icc.mp ht_box).1
    have hs1 := (Finset.mem_Icc.mp hs_box).1
    dsimp only [f]
    split_ifs with hlt
    · set s' := x.1.1 - x.1.2
      have hs'_1 : 1 ≤ s' := by dsimp [s']; omega
      have hs'_le : s' ≤ x.1.1 := by dsimp [s']; omega
      have hs'_cast : (s' : ℤ) = (x.1.1 : ℤ) - (x.1.2 : ℤ) := by omega
      set k' := x.2 + 4 * (x.1.2 : ℤ) - 2 * (x.1.1 : ℤ)
      have hk'_lo : -2 * (s' : ℤ) + 1 ≤ k' := by rw [hs'_cast]; dsimp [k']; omega
      have heq' : 6 * (s' : ℤ) ^ 2 + 3 * (x.1.1 : ℤ) * k' +
          (pentagonal (x.1.1 : ℤ) : ℤ) = (N : ℤ) := by
        rw [hs'_cast]; dsimp [k']; linarith
      have hb := pos_box_bounds ht1 hs'_1 hk'_lo heq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, hb.1⟩,
          Finset.mem_Icc.mpr ⟨hs'_1, hb.2.1⟩⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk'_lo, heq'⟩, hs'_le⟩
    · exact hx
  · obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hbox, _, _⟩ := Finset.mem_filter.mp hxU
    obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
    have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hts_box).2).1
    dsimp only [f]
    split_ifs with h1 h2
    · have hs'_cast : ((x.1.1 - x.1.2 : ℕ) : ℤ) = (x.1.1 : ℤ) - (x.1.2 : ℤ) := by omega
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; rw [hs'_cast]; ring)
    · dsimp only at h2; omega
    · rfl

/-- Modulo-`2` reduction of the negative-shift set via an involution fixing `s = u` and
`u = 2s`. -/
lemma card_uNeg_modEq_two (N : ℕ) :
    ((uNegSet N).filter fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2).card ≡
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (6 * p.2 + 1) = 2 * N).card +
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        p.1 * (6 * p.2 + 1) = N).card [MOD 2] := by
  set Aneg := (uNegSet N).filter fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2
  set Bneg := (uNegSet N).filter fun x ↦ x.2 ≤ -2 * (x.1.2 : ℤ)
  set Cneg := (uNegSet N).filter fun x ↦ x.1.2 ≤ x.1.1
  set Dneg := (uNegSet N).filter fun x ↦ x.1.1 + 1 ≤ x.1.2
  have hAB : (uNegSet N).card = Aneg.card + Bneg.card := by
    have hB : (uNegSet N).filter (fun x ↦ ¬ -2 * (x.1.2 : ℤ) + 1 ≤ x.2) = Bneg := by
      ext x; simp [Bneg]
    rw [← Finset.card_filter_add_card_filter_not (fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2)
      (s := uNegSet N), hB]
  have hCD : (uNegSet N).card = Cneg.card + Dneg.card := by
    have hD : (uNegSet N).filter (fun x ↦ ¬ x.1.2 ≤ x.1.1) = Dneg := by
      ext x; simp [Dneg]
    rw [← Finset.card_filter_add_card_filter_not (fun x ↦ x.1.2 ≤ x.1.1) (s := uNegSet N), hD]
  have hBD : Bneg.card = Dneg.card := by
    refine Finset.card_nbij'
      (fun x ↦ ((x.1.1, x.1.2 + x.1.1), x.2 + 4 * (x.1.2 : ℤ) + 2 * (x.1.1 : ℤ)))
      (fun y ↦ ((y.1.1, y.1.2 - y.1.1), y.2 - 4 * (y.1.2 : ℤ) + 2 * (y.1.1 : ℤ)))
      ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_mem, hk_le⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      obtain ⟨hbox, _, heq⟩ := Finset.mem_filter.mp hx_mem
      obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
      obtain ⟨hu_box, hs_box⟩ := Finset.mem_product.mp hus_box
      have hu1 := (Finset.mem_Icc.mp hu_box).1
      have hs1 := (Finset.mem_Icc.mp hs_box).1
      set s' := x.1.2 + x.1.1
      have hs'_1 : 1 ≤ s' := by dsimp [s']; omega
      set k' := x.2 + 4 * (x.1.2 : ℤ) + 2 * (x.1.1 : ℤ)
      have hk'_hi : k' ≤ 2 * (s' : ℤ) := by dsimp [s', k']; omega
      have heq' : 6 * (s' : ℤ) ^ 2 - 3 * (x.1.1 : ℤ) * k' +
          (pentagonal (-(x.1.1 : ℤ)) : ℤ) = (N : ℤ) := by
        dsimp [s', k']; linarith
      have hb := neg_box_bounds hu1 hs'_1 hk'_hi heq'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hb.1⟩,
          Finset.mem_Icc.mpr ⟨hs'_1, hb.2.1⟩⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk'_hi, heq'⟩, ?_⟩)
      dsimp only [s']; omega
    · intro y hy
      obtain ⟨hy_mem, hs_gt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      obtain ⟨hbox, hk_hi, heq⟩ := Finset.mem_filter.mp hy_mem
      obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
      obtain ⟨hu_box, _⟩ := Finset.mem_product.mp hus_box
      have hu1 := (Finset.mem_Icc.mp hu_box).1
      set s := y.1.2 - y.1.1
      have hs1 : 1 ≤ s := by dsimp [s]; omega
      have hs_cast : (s : ℤ) = (y.1.2 : ℤ) - (y.1.1 : ℤ) := by omega
      set k := y.2 - 4 * (y.1.2 : ℤ) + 2 * (y.1.1 : ℤ)
      have hk_hi' : k ≤ 2 * (s : ℤ) := by dsimp [k]; omega
      have hk_le : k ≤ -2 * (s : ℤ) := by dsimp [k]; omega
      have heq' : 6 * (s : ℤ) ^ 2 - 3 * (y.1.1 : ℤ) * k +
          (pentagonal (-(y.1.1 : ℤ)) : ℤ) = (N : ℤ) := by
        rw [hs_cast]; dsimp [k]; linarith
      have hb := neg_box_bounds hu1 hs1 hk_hi' heq'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hb.1⟩,
          Finset.mem_Icc.mpr ⟨hs1, hb.2.1⟩⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_hi', heq'⟩, ?_⟩)
      exact hk_le
    · intro x _
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; push_cast; ring)
    · intro y hy
      obtain ⟨_, hs_gt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hs_cast : ((y.1.2 - y.1.1 : ℕ) : ℤ) = (y.1.2 : ℤ) - (y.1.1 : ℤ) := by omega
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; rw [hs_cast]; ring)
  have hAC : Aneg.card = Cneg.card := by omega
  let f : (ℕ × ℕ) × ℤ → (ℕ × ℕ) × ℤ := fun x ↦
    if x.1.2 < x.1.1 then ((x.1.1, x.1.1 - x.1.2), x.2 - 4 * (x.1.2 : ℤ) + 2 * (x.1.1 : ℤ))
    else x
  have hmod := even_card_of_involutive Cneg f (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · set Cfix := Cneg.filter fun x ↦ f x = x
    set C2 := Cfix.filter fun x ↦ x.1.2 = x.1.1
    set C4 := Cfix.filter fun x ↦ x.1.1 = 2 * x.1.2
    have hCfix_split : Cfix.card = C2.card + C4.card := by
      have hunion : Cfix = C2 ∪ C4 := by
        ext x
        simp only [C2, C4, Cfix, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hxC, hfx⟩ ↦ ?_, by rintro (h | h) <;> exact h.1⟩
        have hle := (Finset.mem_filter.mp hxC).2
        by_cases hlt : x.1.2 < x.1.1
        · have hfx' := hfx
          dsimp only [f] at hfx'
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hfx'
          have hs_eq : x.1.1 - x.1.2 = x.1.2 := congrArg (fun y ↦ y.1.2) hfx'
          exact Or.inr ⟨⟨hxC, hfx⟩, by omega⟩
        · exact Or.inl ⟨⟨hxC, hfx⟩, by omega⟩
      have hdisj : Disjoint C2 C4 := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [C2, C4, Cfix, Finset.mem_filter] at h1 h2
        have hx_mem := (Finset.mem_filter.mp h1.1.1).1
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hx_mem).1).1).2).1
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hC2_eq : C2.card = ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (6 * p.2 + 1) = 2 * N).card := by
      refine Finset.card_nbij'
        (fun x ↦ (x.1.1, (2 * (x.1.1 : ℤ) - x.2).toNat))
        (fun p ↦ ((p.1, p.1), 2 * (p.1 : ℤ) - (p.2 : ℤ))) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxFix, hsu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        obtain ⟨hbox, hk_hi, heq⟩ := Finset.mem_filter.mp hxU
        obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
        obtain ⟨hu_box, _⟩ := Finset.mem_product.mp hus_box
        have hu1 := (Finset.mem_Icc.mp hu_box).1
        rw [hsu] at hk_hi heq
        set j := (2 * (x.1.1 : ℤ) - x.2).toNat
        have hj_cast : (j : ℤ) = 2 * (x.1.1 : ℤ) - x.2 := Int.toNat_of_nonneg (by omega)
        have hid := neg_identity_2N x.1.1 x.1.1 x.2
        rw [heq] at hid
        have heq_p : 3 * x.1.1 ^ 2 + x.1.1 * (6 * j + 1) = 2 * N := by
          zify
          rw [hj_cast]
          linarith [show 3 * (2 * (x.1.1 : ℤ) - (x.1.1 : ℤ)) ^ 2 +
            6 * (x.1.1 : ℤ) * (2 * (x.1.1 : ℤ) - x.2) + (x.1.1 : ℤ) =
            3 * (x.1.1 : ℤ) ^ 2 + (x.1.1 : ℤ) * (6 * (2 * (x.1.1 : ℤ) - x.2) + 1) by ring]
        have huN : x.1.1 ≤ N := by nlinarith [hu1]
        have hj_lt : j < N := by
          have h1 : 3 * x.1.1 ^ 2 ≥ 3 := by nlinarith [hu1]
          have h2 : x.1.1 * (6 * j + 1) ≥ 1 * (6 * j + 1) := Nat.mul_le_mul_right _ hu1
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huN⟩,
            Finset.mem_range.mpr hj_lt⟩, heq_p⟩)
      · intro p hp
        obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hp1_box, _⟩ := Finset.mem_product.mp hp_box
        have hp1 := Finset.mem_Icc.mp hp1_box
        set k : ℤ := 2 * (p.1 : ℤ) - (p.2 : ℤ)
        have hk_hi : k ≤ 2 * (p.1 : ℤ) := by dsimp [k]; omega
        have heq_z : 6 * (p.1 : ℤ) ^ 2 - 3 * (p.1 : ℤ) * k +
            (pentagonal (-(p.1 : ℤ)) : ℤ) = (N : ℤ) := by
          have hid := neg_identity_2N p.1 p.1 k
          have heqz : 3 * (p.1 : ℤ) ^ 2 + (p.1 : ℤ) * (6 * (p.2 : ℤ) + 1) = 2 * (N : ℤ) := by
            exact_mod_cast heq
          have halg : 3 * (2 * (p.1 : ℤ) - (p.1 : ℤ)) ^ 2 +
              6 * (p.1 : ℤ) * (2 * (p.1 : ℤ) - k) + (p.1 : ℤ) =
              3 * (p.1 : ℤ) ^ 2 + (p.1 : ℤ) * (6 * (p.2 : ℤ) + 1) := by
            dsimp [k]; ring
          linarith
        have hb := neg_box_bounds hp1.1 hp1.1 hk_hi heq_z
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.1, hb.1⟩,
              Finset.mem_Icc.mpr ⟨hp1.1, hb.2.1⟩⟩,
              Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_hi, heq_z⟩, le_rfl⟩, ?_⟩, rfl⟩)
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
      · intro x hx
        obtain ⟨hxFix, hsu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        have hk_hi := (Finset.mem_filter.mp hxU).2.1
        rw [hsu] at hk_hi
        refine Prod.ext (Prod.ext rfl hsu.symm) ?_
        dsimp only
        have hj_cast : (((2 * (x.1.1 : ℤ) - x.2).toNat : ℕ) : ℤ) =
            2 * (x.1.1 : ℤ) - x.2 := Int.toNat_of_nonneg (by omega)
        linarith
      · intro p _; exact Prod.ext rfl (by dsimp only; omega)
    have hC4_eq : C4.card = ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        p.1 * (6 * p.2 + 1) = N).card := by
      refine Finset.card_nbij'
        (fun x ↦ (x.1.2, (2 * (x.1.2 : ℤ) - x.2).toNat))
        (fun p ↦ ((2 * p.1, p.1), 2 * (p.1 : ℤ) - (p.2 : ℤ))) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxFix, hu2s⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        obtain ⟨hbox, hk_hi, heq⟩ := Finset.mem_filter.mp hxU
        obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hus_box).2).1
        set j := (2 * (x.1.2 : ℤ) - x.2).toNat
        have hj_cast : (j : ℤ) = 2 * (x.1.2 : ℤ) - x.2 := Int.toNat_of_nonneg (by omega)
        have hid := neg_identity_2N x.1.1 x.1.2 x.2
        rw [heq, hu2s] at hid
        have heq_p : x.1.2 * (6 * j + 1) = N := by
          zify
          rw [hj_cast]
          have hzero : 3 * (2 * (x.1.2 : ℤ) - ((2 * x.1.2 : ℕ) : ℤ)) ^ 2 = 0 := by
            push_cast; ring
          have h6 : 6 * ((2 * x.1.2 : ℕ) : ℤ) * (2 * (x.1.2 : ℤ) - x.2) +
              ((2 * x.1.2 : ℕ) : ℤ) =
              2 * ((x.1.2 : ℤ) * (6 * (2 * (x.1.2 : ℤ) - x.2) + 1)) := by
            push_cast; ring
          linarith
        have hsN : x.1.2 ≤ N := by nlinarith [hs1]
        have hj_lt : j < N := by
          have : 6 * j < N := by
            have : 1 * (6 * j) ≤ x.1.2 * (6 * j) := Nat.mul_le_mul_right _ hs1
            nlinarith
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsN⟩,
            Finset.mem_range.mpr hj_lt⟩, heq_p⟩)
      · intro p hp
        obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨hp1_box, _⟩ := Finset.mem_product.mp hp_box
        have hp1 := Finset.mem_Icc.mp hp1_box
        set k : ℤ := 2 * (p.1 : ℤ) - (p.2 : ℤ)
        have hk_hi : k ≤ 2 * (p.1 : ℤ) := by dsimp [k]; omega
        have heq_z : 6 * (p.1 : ℤ) ^ 2 - 3 * ((2 * p.1 : ℕ) : ℤ) * k +
            (pentagonal (-((2 * p.1 : ℕ) : ℤ)) : ℤ) = (N : ℤ) := by
          have hid := neg_identity_2N (2 * p.1) p.1 k
          have heqz : (p.1 : ℤ) * (6 * (p.2 : ℤ) + 1) = (N : ℤ) := by exact_mod_cast heq
          have halg : 3 * (2 * (p.1 : ℤ) - ((2 * p.1 : ℕ) : ℤ)) ^ 2 +
              6 * ((2 * p.1 : ℕ) : ℤ) * (2 * (p.1 : ℤ) - k) + ((2 * p.1 : ℕ) : ℤ) =
              2 * ((p.1 : ℤ) * (6 * (p.2 : ℤ) + 1)) := by
            dsimp [k]; ring
          linarith
        have h2p1 : 1 ≤ 2 * p.1 := by omega
        have hb := neg_box_bounds h2p1 hp1.1 hk_hi heq_z
        have hp_le_2p : p.1 ≤ 2 * p.1 := by omega
        have hp_lt_2p : p.1 < 2 * p.1 := by omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h2p1, hb.1⟩,
              Finset.mem_Icc.mpr ⟨hp1.1, hb.2.1⟩⟩,
              Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_hi, heq_z⟩, hp_le_2p⟩, ?_⟩, rfl⟩)
        dsimp only [f]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt_2p h]
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only; omega
        · dsimp only; push_cast; ring
      · intro x hx
        obtain ⟨hxFix, hu2s⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hxFix
        obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hxC
        have hk_hi := (Finset.mem_filter.mp hxU).2.1
        refine Prod.ext (Prod.ext hu2s.symm rfl) ?_
        dsimp only
        have hj_cast : (((2 * (x.1.2 : ℤ) - x.2).toNat : ℕ) : ℤ) =
            2 * (x.1.2 : ℤ) - x.2 := Int.toNat_of_nonneg (by omega)
        linarith
      · intro p _; exact Prod.ext rfl (by dsimp only; omega)
    rw [hAC, ← hC2_eq, ← hC4_eq, ← hCfix_split]
    exact hmod
  · obtain ⟨hxU, hle⟩ := Finset.mem_filter.mp hx
    obtain ⟨hbox, hk_hi, heq⟩ := Finset.mem_filter.mp hxU
    obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
    obtain ⟨hu_box, hs_box⟩ := Finset.mem_product.mp hus_box
    have hu1 := (Finset.mem_Icc.mp hu_box).1
    have hs1 := (Finset.mem_Icc.mp hs_box).1
    dsimp only [f]
    split_ifs with hlt
    · set s' := x.1.1 - x.1.2
      have hs'_1 : 1 ≤ s' := by dsimp [s']; omega
      have hs'_le : s' ≤ x.1.1 := by dsimp [s']; omega
      have hs'_cast : (s' : ℤ) = (x.1.1 : ℤ) - (x.1.2 : ℤ) := by omega
      set k' := x.2 - 4 * (x.1.2 : ℤ) + 2 * (x.1.1 : ℤ)
      have hk'_hi : k' ≤ 2 * (s' : ℤ) := by rw [hs'_cast]; dsimp [k']; omega
      have heq' : 6 * (s' : ℤ) ^ 2 - 3 * (x.1.1 : ℤ) * k' +
          (pentagonal (-(x.1.1 : ℤ)) : ℤ) = (N : ℤ) := by
        have hsq : (s' : ℤ) ^ 2 = ((x.1.1 : ℤ) - (x.1.2 : ℤ)) ^ 2 := by rw [hs'_cast]
        dsimp [k']; rw [hsq]; linarith
      have hb := neg_box_bounds hu1 hs'_1 hk'_hi heq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hb.1⟩,
          Finset.mem_Icc.mpr ⟨hs'_1, hb.2.1⟩⟩,
          Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk'_hi, heq'⟩, hs'_le⟩
    · exact hx
  · obtain ⟨hxU, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hbox, _, _⟩ := Finset.mem_filter.mp hxU
    obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
    have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hus_box).2).1
    dsimp only [f]
    split_ifs with h1 h2
    · have hs'_cast : ((x.1.1 - x.1.2 : ℕ) : ℤ) = (x.1.1 : ℤ) - (x.1.2 : ℤ) := by omega
      exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) (by dsimp only; rw [hs'_cast]; ring)
    · dsimp only at h2; omega
    · rfl

end Papers.arxiv_2610_20135
