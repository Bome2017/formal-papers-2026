module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_02541.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_02541.AnalyticPrimes
import Papers.arxiv_2606_02541.DenseAPFree
import Papers.arxiv_2606_02541.ShiftedProduct
import Papers.arxiv_2606_02541.SuperExpBounds

/-!
# Product Bounds for van der Waerden Numbers and Canonical Lower Bound

This module formalizes Section 6 (and the polynomial-exponent canonical lower bound noted in
Section 1.1) of Jacob Fox and Zach Hunter, *Three-color van der Waerden numbers grow
super-exponentially* (`arXiv:2606.02541`), all proved under standard Lean axioms:

1. **Cyclic colorings from interval colorings**:
   `exists_zmod_kapFreeColoring_of_le_two_mul_vdw`, splitting `ZMod N` (`1 ≤ N ≤ 2 * w(k; r) - 2`)
   into two intervals of lengths `⌈N / 2⌉` and `⌊N / 2⌋` via `isKAPFree_zmod_of_Ico`.
2. **Product lower bound**: `vanDerWaerden_product_gt` and
   `vanDerWaerden_product_ge`, choosing distinct primes `N₁, N₂` in `[w(k; rᵢ), 2 * w(k; rᵢ) - 2]`
   via `exists_two_primes_in_Icc_sub_two` and forming the `4 * r₁ * r₂`-coloring on
   `ZMod (N₁ * N₂) ≃+ ZMod N₁ × ZMod N₂`.
3. **Iterated-logarithm lower bounds for `w(k; r)` and `H(k)`**:
   `vanDerWaerden_ge_rpow_logStar` (`w(k; r) ≥ r ^ (c * k * logStar k)` for `r ≥ 3`, `k ≥ 1`) and
   `canonicalVanDerWaerden_ge_rpow_logStar` (`H(k) ≥ k ^ (c * k * logStar k)` for `k ≥ 1`).
4. **Intended-domain non-vacuity checks**: explicit non-constant `3`-AP-free colorings on
   `ZMod 16` and `ZMod (11 * 13)` together with negative checks showing constant colorings fail.

## Main declarations

- `Papers.arxiv_2606_02541.exists_zmod_kapFreeColoring_of_le_two_mul_vdw`:
  `(2 * r)`-coloring of `ZMod N` avoiding monochromatic `k`-APs for `1 ≤ N ≤ 2 * w(k; r) - 2`.
- `Papers.arxiv_2606_02541.vanDerWaerden_product_gt`,
  `Papers.arxiv_2606_02541.vanDerWaerden_product_ge`:
  `w(k; r₁) * w(k; r₂) ≤ w(k; 4 * r₁ * r₂)` for `k ≥ 3` and `r₁, r₂ ≥ 2`.
- `Papers.arxiv_2606_02541.vanDerWaerden_ge_rpow_logStar`:
  uniform constant `c > 0` with `r ^ (c * k * logStar k) ≤ w(k; r)` for `r ≥ 3`, `k ≥ 1`.
- `Papers.arxiv_2606_02541.canonicalVanDerWaerden_ge_rpow_logStar`:
  uniform constant `c > 0` with `k ^ (c * k * logStar k) ≤ H(k)` for `k ≥ 1`.

## Source correspondence

- `main_5_.tex` (Section 1.1, L264; Section 6, L630–650):
  - `\label{colorcycfromint}`:
    `Papers.arxiv_2606_02541.exists_zmod_kapFreeColoring_of_le_two_mul_vdw`.
  - `\label{productvdwbound}`: `Papers.arxiv_2606_02541.vanDerWaerden_product_ge`.
  - Section 6 consequence `w(k; r) ≥ r ^ (c k log^* k)` (L649):
    `Papers.arxiv_2606_02541.vanDerWaerden_ge_rpow_logStar`.
  - Section 1.1 / Section 6 canonical bound `H(k) ≥ k ^ (c k log^* k)` (L264, L649):
    `Papers.arxiv_2606_02541.canonicalVanDerWaerden_ge_rpow_logStar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset

/-! ### 1. Exact two-term van der Waerden numbers -/

section TwoTerm

private lemma le_vanDerWaerden_two (r : ℕ) : r + 1 ≤ Nat.vanDerWaerden r 2 := by
  suffices hlt : r < Nat.vanDerWaerden r 2 by omega
  rw [Nat.lt_vanDerWaerden_iff, Nat.not_isArithProgRamsey_iff]
  refine ⟨id, ?_⟩
  rintro ⟨i, a, d, hd, hu⟩
  obtain ⟨_, hc0⟩ := hu 0 (by dsimp only; omega)
  obtain ⟨_, hc1⟩ := hu 1 (by dsimp only; omega)
  have heq : a + 0 * d = a + 1 * d := congrArg Fin.val (hc0.trans hc1.symm)
  omega

private lemma vanDerWaerden_two_right (r : ℕ) : Nat.vanDerWaerden r 2 = r + 1 := by
  refine le_antisymm ?_ (le_vanDerWaerden_two r)
  rcases r with _ | r
  · simp
  · rw [Nat.vanDerWaerden_le_iff]
    intro c
    have hcard : Fintype.card (Fin (r + 1)) < Fintype.card (Fin (r + 2)) := by simp
    obtain ⟨x, y, hxy, hcxy⟩ := Fintype.exists_ne_map_eq_of_card_lt c hcard
    have hval_ne : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
    have hxlt := x.isLt
    have hylt := y.isLt
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · refine ⟨c x, x.1, y.1 - x.1, by omega, fun u hu ↦ ?_⟩
      dsimp only at hu
      rcases u with _ | _ | u
      · have h0 : x.1 + 0 * (y.1 - x.1) = x.1 := by simp
        refine ⟨by rw [h0]; exact hxlt, congrArg c (Fin.ext (by dsimp only; exact h0))⟩
      · have h1 : x.1 + 1 * (y.1 - x.1) = y.1 := by omega
        refine ⟨by rw [h1]; exact hylt,
          (congrArg c (Fin.ext (by dsimp only; exact h1))).trans hcxy.symm⟩
      · omega
    · refine ⟨c y, y.1, x.1 - y.1, by omega, fun u hu ↦ ?_⟩
      dsimp only at hu
      rcases u with _ | _ | u
      · have h0 : y.1 + 0 * (x.1 - y.1) = y.1 := by simp
        refine ⟨by rw [h0]; exact hylt, congrArg c (Fin.ext (by dsimp only; exact h0))⟩
      · have h1 : y.1 + 1 * (x.1 - y.1) = x.1 := by omega
        refine ⟨by rw [h1]; exact hxlt,
          (congrArg c (Fin.ext (by dsimp only; exact h1))).trans hcxy⟩
      · omega

end TwoTerm

/-! ### 2. Cyclic colorings from interval colorings -/

section CyclicFromInterval

private lemma isKAPFree_fin_val_image {N r k : ℕ} {c : Fin N → Fin r}
    (hc : ¬ Nat.HasMonoArithProg N (fun _ : Fin r ↦ k) c) (i : Fin r) :
    IsKAPFree k
      (((Finset.univ.filter fun x : Fin N ↦ c x = i).image Fin.val : Finset ℕ) : Set ℕ) := by
  intro a d hd
  by_contra h_all
  push Not at h_all
  apply hc
  refine ⟨i, a, d, Nat.pos_of_ne_zero hd, fun u hu ↦ ?_⟩
  have hmem := h_all ⟨u, hu⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨x, hx, hxv⟩
  have hcx : c x = i := (Finset.mem_filter.mp hx).2
  have hxlt : a + u * d < N := hxv ▸ x.isLt
  refine ⟨hxlt, ?_⟩
  have hxeq : (⟨a + u * d, hxlt⟩ : Fin N) = x := Fin.ext hxv.symm
  simpa [hxeq] using hcx

/-- Cyclic `k`-AP-free `(2 * r)`-coloring of `ZMod N` for every `1 ≤ N ≤ 2 * w(k; r) - 2`. -/
theorem exists_zmod_kapFreeColoring_of_le_two_mul_vdw {N r k : ℕ}
    (hN : 1 ≤ N) (hN_ub : N ≤ 2 * Nat.vanDerWaerden r k - 2) :
    ∃ c : ZMod N → Fin (2 * r), IsKAPFreeColoring k c := by
  have hvdw_ge2 : 2 ≤ Nat.vanDerWaerden r k := by omega
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    rw [Nat.vanDerWaerden_zero_left] at hvdw_ge2
    omega
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · rw [Nat.vanDerWaerden_zero_right hr1] at hvdw_ge2; omega
    · rw [Nat.vanDerWaerden_one_right] at hvdw_ge2; omega
    · omega
  let N₁ : ℕ := (N + 1) / 2
  let N₂ : ℕ := N / 2
  have hN12 : N₁ + N₂ = N := by dsimp only [N₁, N₂]; omega
  have hN1_lt : N₁ < Nat.vanDerWaerden r k := by dsimp only [N₁]; omega
  have hN2_lt : N₂ < Nat.vanDerWaerden r k := by dsimp only [N₂]; omega
  rw [Nat.lt_vanDerWaerden_iff, Nat.not_isArithProgRamsey_iff] at hN1_lt hN2_lt
  obtain ⟨c₁, hc₁⟩ := hN1_lt
  obtain ⟨c₂, hc₂⟩ := hN2_lt
  have : NeZero N := ⟨by omega⟩
  let S₁ : Fin r → Finset (ZMod N) := fun i ↦
    ((Finset.univ.filter fun x : Fin N₁ ↦ c₁ x = i).image Fin.val).image
      (fun x ↦ ((0 + x : ℕ) : ZMod N))
  let S₂ : Fin r → Finset (ZMod N) := fun i ↦
    ((Finset.univ.filter fun x : Fin N₂ ↦ c₂ x = i).image Fin.val).image
      (fun x ↦ ((N₁ + x : ℕ) : ZMod N))
  have hS₁_free : ∀ i : Fin r, IsKAPFree k (S₁ i : Set (ZMod N)) := fun i ↦ by
    refine isKAPFree_zmod_of_Ico (l := 0) (L := N₁) hk2 hN (by omega) le_rfl
      (fun x hx ↦ ?_) (isKAPFree_fin_val_image hc₁ i)
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact Finset.mem_range.mpr y.isLt
  have hS₂_free : ∀ i : Fin r, IsKAPFree k (S₂ i : Set (ZMod N)) := fun i ↦ by
    refine isKAPFree_zmod_of_Ico (l := N₁) (L := N₂) hk2 hN hN12.le
      (by dsimp only [N₂]; omega) (fun x hx ↦ ?_) (isKAPFree_fin_val_image hc₂ i)
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact Finset.mem_range.mpr y.isLt
  let c : ZMod N → Fin (2 * r) := fun x ↦
    if hx : x.val < N₁ then ⟨(c₁ ⟨x.val, hx⟩).1, by have := (c₁ ⟨x.val, hx⟩).isLt; omega⟩
    else ⟨r + (c₂ ⟨x.val - N₁, by have := ZMod.val_lt x; omega⟩).1, by
      have := (c₂ ⟨x.val - N₁, by have := ZMod.val_lt x; omega⟩).isLt; omega⟩
  refine ⟨c, fun col ↦ ?_⟩
  by_cases hcol : col.1 < r
  · let i : Fin r := ⟨col.1, hcol⟩
    refine (hS₁_free i).subset fun x hx ↦ ?_
    change c x = col at hx
    dsimp only [c] at hx
    split_ifs at hx with hxN₁
    · have hval : (c₁ ⟨x.val, hxN₁⟩).1 = col.1 := congrArg Fin.val hx
      have hci : c₁ ⟨x.val, hxN₁⟩ = i := Fin.ext hval
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.val, Finset.mem_image.mpr
        ⟨⟨x.val, hxN₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, rfl⟩, ?_⟩)
      simp
    · have hval : r + (c₂ ⟨x.val - N₁, by have := ZMod.val_lt x; omega⟩).1 = col.1 :=
        congrArg Fin.val hx
      omega
  · let i : Fin r := ⟨col.1 - r, by omega⟩
    refine (hS₂_free i).subset fun x hx ↦ ?_
    change c x = col at hx
    dsimp only [c] at hx
    split_ifs at hx with hxN₁
    · have hval : (c₁ ⟨x.val, hxN₁⟩).1 = col.1 := congrArg Fin.val hx
      have hlt := (c₁ ⟨x.val, hxN₁⟩).isLt
      omega
    · have hval : r + (c₂ ⟨x.val - N₁, by have := ZMod.val_lt x; omega⟩).1 = col.1 :=
        congrArg Fin.val hx
      have hci : c₂ ⟨x.val - N₁, by have := ZMod.val_lt x; omega⟩ = i :=
        Fin.ext (by change (c₂ ⟨x.val - N₁, _⟩).1 = col.1 - r; omega)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.val - N₁, Finset.mem_image.mpr
        ⟨⟨x.val - N₁, by have := ZMod.val_lt x; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, rfl⟩, ?_⟩)
      have hadd : N₁ + (x.val - N₁) = x.val := by omega
      rw [hadd, ZMod.natCast_zmod_val]

end CyclicFromInterval

/-! ### 3. Product lower bound -/

section ProductBound

/-- Strict product lower bound `w(k; r₁) * w(k; r₂) < w(k; 4 * r₁ * r₂)` for `k ≥ 3` and
`r₁, r₂ ≥ 2`. -/
theorem vanDerWaerden_product_gt {k r₁ r₂ : ℕ} (hk : 3 ≤ k) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) :
    Nat.vanDerWaerden r₁ k * Nat.vanDerWaerden r₂ k < Nat.vanDerWaerden (4 * r₁ * r₂) k := by
  have hw₁_ge9 : 9 ≤ Nat.vanDerWaerden r₁ k := calc
    9 = Nat.vanDerWaerden 2 3 := Nat.vanDerWaerden_two_three.symm
    _ ≤ Nat.vanDerWaerden r₁ 3 := Nat.vanDerWaerden_mono_left (by omega) hr₁ 3
    _ ≤ Nat.vanDerWaerden r₁ k := Nat.vanDerWaerden_mono_right r₁ hk
  have hw₂_ge9 : 9 ≤ Nat.vanDerWaerden r₂ k := calc
    9 = Nat.vanDerWaerden 2 3 := Nat.vanDerWaerden_two_three.symm
    _ ≤ Nat.vanDerWaerden r₂ 3 := Nat.vanDerWaerden_mono_left (by omega) hr₂ 3
    _ ≤ Nat.vanDerWaerden r₂ k := Nat.vanDerWaerden_mono_right r₂ hk
  obtain ⟨N₁, _, hN₁_prime, _, _, hN₁_lo, hN₁_ub, _, _⟩ :=
    exists_two_primes_in_Icc_sub_two hw₁_ge9
  obtain ⟨p₁, p₂, hp₁, hp₂, hp_ne, hp₁_lo, hp₁_ub, hp₂_lo, hp₂_ub⟩ :=
    exists_two_primes_in_Icc_sub_two hw₂_ge9
  let N₂ : ℕ := if p₁ ≠ N₁ then p₁ else p₂
  have hN₂_prime : N₂.Prime := by dsimp only [N₂]; split_ifs <;> assumption
  have hN₁₂_ne : N₁ ≠ N₂ := by
    dsimp only [N₂]; split_ifs with h
    · exact h.symm
    · exact fun heq ↦ hp_ne (by omega)
  have hN₂_lo : Nat.vanDerWaerden r₂ k ≤ N₂ := by
    dsimp only [N₂]; split_ifs <;> assumption
  have hN₂_ub : N₂ ≤ 2 * Nat.vanDerWaerden r₂ k - 2 := by
    dsimp only [N₂]; split_ifs <;> assumption
  obtain ⟨c₁, hc₁⟩ := exists_zmod_kapFreeColoring_of_le_two_mul_vdw
    (by omega : 1 ≤ N₁) hN₁_ub
  obtain ⟨c₂, hc₂⟩ := exists_zmod_kapFreeColoring_of_le_two_mul_vdw
    (by omega : 1 ≤ N₂) hN₂_ub
  have hk1 : 1 ≤ k := by omega
  have hprod_no_mono := simpleProductColoringFin_no_mono_ap hk1
    ((isKAPFreeColoring_iff_forall hk1).mp hc₁)
    ((isKAPFreeColoring_iff_forall hk1).mp hc₂)
  have hprod_free : IsKAPFreeColoring k (simpleProductColoringFin c₁ c₂) :=
    (isKAPFreeColoring_iff_forall hk1).mpr hprod_no_mono
  have hcop : N₁.Coprime N₂ := (Nat.coprime_primes hN₁_prime hN₂_prime).mpr hN₁₂_ne
  let e : ZMod (N₁ * N₂) ≃+ ZMod N₁ × ZMod N₂ := (ZMod.chineseRemainder hcop).toAddEquiv
  have hcomp_free : IsKAPFreeColoring k (simpleProductColoringFin c₁ c₂ ∘ e) :=
    (isKAPFreeColoring_comp_addEquiv e (simpleProductColoringFin c₁ c₂)).mpr hprod_free
  let f : Fin ((2 * r₁) * (2 * r₂)) → Fin (4 * r₁ * r₂) :=
    fun y ↦ ⟨y.1, by have hy := y.isLt; linarith⟩
  have hf_inj : Function.Injective f := fun x y h ↦ by
    have hv : (f x).1 = (f y).1 := congrArg Fin.val h
    exact Fin.ext hv
  have hcast_free : IsKAPFreeColoring k (f ∘ (simpleProductColoringFin c₁ c₂ ∘ e)) := by
    intro col a d hd
    by_cases him : ∃ y, f y = col
    · obtain ⟨y, rfl⟩ := him
      obtain ⟨j, hj⟩ := hcomp_free y a d hd
      exact ⟨j, fun hEq ↦ hj (hf_inj hEq)⟩
    · refine ⟨⟨0, by omega⟩, fun hEq ↦ him ⟨_, hEq⟩⟩
  have hlt := lt_vanDerWaerden_of_isKAPFreeColoring_zmod (by omega : 2 ≤ k) hcast_free
  exact lt_of_le_of_lt (Nat.mul_le_mul hN₁_lo hN₂_lo) hlt

/-- Product lower bound `w(k; r₁) * w(k; r₂) ≤ w(k; 4 * r₁ * r₂)` for `k ≥ 3` and
`r₁, r₂ ≥ 2`. -/
theorem vanDerWaerden_product_ge {k r₁ r₂ : ℕ} (hk : 3 ≤ k) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) :
    Nat.vanDerWaerden r₁ k * Nat.vanDerWaerden r₂ k ≤ Nat.vanDerWaerden (4 * r₁ * r₂) k :=
  (vanDerWaerden_product_gt hk hr₁ hr₂).le

end ProductBound

/-! ### 4. Iterated-logarithm lower bounds for `w(k; r)` and `H(k)` -/

section IteratedLogBounds

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
  linarith

private lemma logStar_two_le : logStar 2 ≤ 1 := by
  refine logStar_le_iff.mpr ⟨1, le_rfl, ?_⟩
  rw [Real.iteratedLog_succ, Real.iteratedLog_zero]
  exact log_two_lt_one.le

private lemma logStar_three_le : logStar 3 ≤ 2 := by
  refine logStar_le_iff.mpr ⟨2, le_rfl, ?_⟩
  rw [Real.iteratedLog_succ, Real.iteratedLog_succ, Real.iteratedLog_zero]
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_le2 : Real.log (3 : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog_log3 : Real.log (Real.log (3 : ℝ)) ≤ Real.log 2 :=
    (Real.log_le_log_iff hlog3_pos (by norm_num)).mpr hlog3_le2
  exact hlog_log3.trans log_two_lt_one.le

/-- Uniform iterated-logarithm lower bound `r ^ (c * k * logStar k) ≤ w(k; r)` for all
`r ≥ 3` and `k ≥ 1`. -/
theorem vanDerWaerden_ge_rpow_logStar :
    ∃ c : ℝ, 0 < c ∧ ∀ r k : ℕ, 3 ≤ r → 1 ≤ k →
      (r : ℝ) ^ (c * (k : ℝ) * (logStar k : ℝ)) ≤ (Nat.vanDerWaerden r k : ℝ) := by
  obtain ⟨k₀, _, hsuper⟩ := vanDerWaerden_three_gt_superexp
  let K : ℕ := max k₀ 3
  let c : ℝ := min (1 / 24 : ℝ) (1 / ((K : ℝ) * ((logStar K : ℝ) + 1)))
  have hK_den_pos : 0 < (K : ℝ) * ((logStar K : ℝ) + 1) := by positivity
  have hc_pos : 0 < c := lt_min (by norm_num) (one_div_pos.mpr hK_den_pos)
  have hc24 : c ≤ 1 / 24 := min_le_left _ _
  have hcK : c ≤ 1 / ((K : ℝ) * ((logStar K : ℝ) + 1)) := min_le_right _ _
  refine ⟨c, hc_pos, fun r k hr hk ↦ ?_⟩
  by_cases hkK : k < K
  · have hk_leK : k ≤ K := hkK.le
    have hlog_le : (logStar k : ℝ) ≤ (logStar K : ℝ) := by
      exact_mod_cast logStar_mono hk hk_leK
    have hexp_le1 : c * (k : ℝ) * (logStar k : ℝ) ≤ 1 := by
      calc c * (k : ℝ) * (logStar k : ℝ)
          ≤ c * (K : ℝ) * ((logStar K : ℝ) + 1) := by
            have hk_r : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_leK
            have hl_r : (logStar k : ℝ) ≤ (logStar K : ℝ) + 1 := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left hk_r hc_pos.le) hl_r
              (by positivity) (by positivity)
        _ = c * ((K : ℝ) * ((logStar K : ℝ) + 1)) := by ring
        _ ≤ (1 / ((K : ℝ) * ((logStar K : ℝ) + 1))) * ((K : ℝ) * ((logStar K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcK hK_den_pos.le
        _ = 1 := one_div_mul_cancel hK_den_pos.ne'
    by_cases hk1 : k = 1
    · rw [hk1]; simp
    · have hk2 : 2 ≤ k := by omega
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hpow1 : (r : ℝ) ^ (c * (k : ℝ) * (logStar k : ℝ)) ≤ (r : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hr1 hexp_le1
      have hvdw_ge : r ≤ Nat.vanDerWaerden r k := calc
        r ≤ r + 1 := Nat.le_succ r
        _ = Nat.vanDerWaerden r 2 := (vanDerWaerden_two_right r).symm
        _ ≤ Nat.vanDerWaerden r k := Nat.vanDerWaerden_mono_right r hk2
      have hvdw_r : (r : ℝ) ≤ (Nat.vanDerWaerden r k : ℝ) := by exact_mod_cast hvdw_ge
      exact hpow1.trans hvdw_r
  · push Not at hkK
    have hk_k0 : k₀ ≤ k := (le_max_left k₀ 3).trans hkK
    have hk3 : 3 ≤ k := (le_max_right k₀ 3).trans hkK
    have hvdw3_lt := hsuper k hk_k0
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr36 : r < 36
      · have hr_le64 : (r : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by
          have : (r : ℝ) ≤ 64 := by exact_mod_cast (by omega : r ≤ 64)
          linarith [show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num]
        have hexp_nn : 0 ≤ c * (k : ℝ) * (logStar k : ℝ) := by positivity
        have h6c : 6 * (c * (k : ℝ) * (logStar k : ℝ)) ≤ (k : ℝ) * (logStar k : ℝ) / 4 := by
          have hkl_nn : 0 ≤ (k : ℝ) * (logStar k : ℝ) := by positivity
          calc 6 * (c * (k : ℝ) * (logStar k : ℝ))
              = (6 * c) * ((k : ℝ) * (logStar k : ℝ)) := by ring
            _ ≤ (1 / 4 : ℝ) * ((k : ℝ) * (logStar k : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) hkl_nn
            _ = (k : ℝ) * (logStar k : ℝ) / 4 := by ring
        have hpow_le : (r : ℝ) ^ (c * (k : ℝ) * (logStar k : ℝ)) ≤
            (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) := by
          calc (r : ℝ) ^ (c * (k : ℝ) * (logStar k : ℝ))
              ≤ ((2 : ℝ) ^ (6 : ℝ)) ^ (c * (k : ℝ) * (logStar k : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hr_le64 hexp_nn
            _ = (2 : ℝ) ^ (6 * (c * (k : ℝ) * (logStar k : ℝ))) := by
                rw [← Real.rpow_mul zero_lt_two.le]
            _ ≤ (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two h6c
        have hvdw_mono : (Nat.vanDerWaerden 3 k : ℝ) ≤ (Nat.vanDerWaerden r k : ℝ) := by
          exact_mod_cast Nat.vanDerWaerden_mono_left (by omega : 1 ≤ 3) hr k
        exact hpow_le.trans (hvdw3_lt.le.trans hvdw_mono)
      · push Not at hr36
        let r₂ : ℕ := r / 12
        have hr2_ge3 : 3 ≤ r₂ := by dsimp only [r₂]; omega
        have hr2_lt : r₂ < r := by dsimp only [r₂]; omega
        have hr_le_16 : r ≤ 16 * r₂ := by dsimp only [r₂]; omega
        have h12r2_le : 4 * 3 * r₂ ≤ r := by dsimp only [r₂]; omega
        have hih := ih r₂ hr2_lt hr2_ge3
        let e : ℝ := c * (k : ℝ) * (logStar k : ℝ)
        have he_nn : 0 ≤ e := by positivity
        have hr_le_16r : (r : ℝ) ≤ (16 : ℝ) * (r₂ : ℝ) := by exact_mod_cast hr_le_16
        have h16_pow : (16 : ℝ) ^ e ≤ (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) := by
          have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          have h4c : 4 * e ≤ (k : ℝ) * (logStar k : ℝ) / 4 := by
            have hkl_nn : 0 ≤ (k : ℝ) * (logStar k : ℝ) := by positivity
            calc 4 * e = (4 * c) * ((k : ℝ) * (logStar k : ℝ)) := by dsimp only [e]; ring
              _ ≤ (1 / 4 : ℝ) * ((k : ℝ) * (logStar k : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hkl_nn
              _ = (k : ℝ) * (logStar k : ℝ) / 4 := by ring
          calc (16 : ℝ) ^ e = ((2 : ℝ) ^ (4 : ℝ)) ^ e := by rw [h16_eq]
            _ = (2 : ℝ) ^ (4 * e) := by rw [← Real.rpow_mul zero_lt_two.le]
            _ ≤ (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two h4c
        have hprod_nat : Nat.vanDerWaerden 3 k * Nat.vanDerWaerden r₂ k ≤
            Nat.vanDerWaerden r k :=
          (vanDerWaerden_product_ge hk3 (by omega : 2 ≤ 3) (by omega : 2 ≤ r₂)).trans
            (Nat.vanDerWaerden_mono_left (by omega : 1 ≤ 4 * 3 * r₂) h12r2_le k)
        calc (r : ℝ) ^ e
            ≤ ((16 : ℝ) * (r₂ : ℝ)) ^ e := Real.rpow_le_rpow (by positivity) hr_le_16r he_nn
          _ = (16 : ℝ) ^ e * (r₂ : ℝ) ^ e := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ ((k : ℝ) * (logStar k : ℝ) / 4) * (Nat.vanDerWaerden r₂ k : ℝ) :=
              mul_le_mul h16_pow hih (by positivity) (by positivity)
          _ ≤ (Nat.vanDerWaerden 3 k : ℝ) * (Nat.vanDerWaerden r₂ k : ℝ) :=
              mul_le_mul_of_nonneg_right hvdw3_lt.le (by positivity)
          _ ≤ (Nat.vanDerWaerden r k : ℝ) := by exact_mod_cast hprod_nat

/-- Uniform iterated-logarithm lower bound `k ^ (c * k * logStar k) ≤ H(k)` on canonical
van der Waerden numbers for all `k ≥ 1`. -/
theorem canonicalVanDerWaerden_ge_rpow_logStar :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (c * (k : ℝ) * (logStar k : ℝ)) ≤ (canonicalVanDerWaerden k : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hvdw⟩ := vanDerWaerden_ge_rpow_logStar
  let c : ℝ := min (c₁ / 2) (1 / 3)
  have hc_pos : 0 < c := lt_min (by linarith) (by norm_num)
  have hc_half : c ≤ c₁ / 2 := min_le_left _ _
  have hc_third : c ≤ 1 / 3 := min_le_right _ _
  refine ⟨c, hc_pos, fun k hk ↦ ?_⟩
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · interval_cases k
    · simp
    · have hk_ge1 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
      have hl2 : (logStar 2 : ℝ) ≤ 1 := by exact_mod_cast logStar_two_le
      have hexp : c * (2 : ℝ) * (logStar 2 : ℝ) ≤ 1 := by
        calc c * (2 : ℝ) * (logStar 2 : ℝ) ≤ (1 / 3 : ℝ) * 2 * 1 := by nlinarith
          _ ≤ 1 := by norm_num
      calc (2 : ℝ) ^ (c * (2 : ℝ) * (logStar 2 : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge1 hexp
        _ = (canonicalVanDerWaerden 2 : ℝ) := by simp
    · have hl3 : (logStar 3 : ℝ) ≤ 2 := by exact_mod_cast logStar_three_le
      have hexp : c * (3 : ℝ) * (logStar 3 : ℝ) ≤ 2 := by
        calc c * (3 : ℝ) * (logStar 3 : ℝ) ≤ (1 / 3 : ℝ) * 3 * 2 := by nlinarith
          _ = 2 := by norm_num
      have hH3 : (9 : ℝ) ≤ (canonicalVanDerWaerden 3 : ℝ) := by
        have hle := vanDerWaerden_sub_one_le_canonicalVanDerWaerden (by norm_num : 1 ≤ 3)
        rw [show 3 - 1 = 2 by rfl, Nat.vanDerWaerden_two_three] at hle
        exact_mod_cast hle
      calc (3 : ℝ) ^ (c * (3 : ℝ) * (logStar 3 : ℝ)) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
        _ = 9 := by norm_num
        _ ≤ (canonicalVanDerWaerden 3 : ℝ) := hH3
  · have hr3 : 3 ≤ k - 1 := by omega
    have hvdw_k := hvdw (k - 1) k hr3 hk
    have hk_sq : k ≤ (k - 1) ^ 2 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk4
      rw [show 4 + m - 1 = m + 3 by omega]
      nlinarith
    have hk_sq_r : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hk_sq
    have hk_half : (k : ℝ) ^ (1 / 2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have h1 : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (((k - 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hk_sq_r (by norm_num)
      have h2 : (((k - 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ((k - 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ))]
        norm_num
      exact h1.trans_eq h2
    have hexp_le : c * (k : ℝ) * (logStar k : ℝ) ≤ (c₁ / 2) * (k : ℝ) * (logStar k : ℝ) := by
      have hkl_nn : 0 ≤ (k : ℝ) * (logStar k : ℝ) := by positivity
      calc c * (k : ℝ) * (logStar k : ℝ) = c * ((k : ℝ) * (logStar k : ℝ)) := by ring
        _ ≤ (c₁ / 2) * ((k : ℝ) * (logStar k : ℝ)) := mul_le_mul_of_nonneg_right hc_half hkl_nn
        _ = (c₁ / 2) * (k : ℝ) * (logStar k : ℝ) := by ring
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hH_ge : (Nat.vanDerWaerden (k - 1) k : ℝ) ≤ (canonicalVanDerWaerden k : ℝ) := by
      exact_mod_cast vanDerWaerden_sub_one_le_canonicalVanDerWaerden hk
    calc (k : ℝ) ^ (c * (k : ℝ) * (logStar k : ℝ))
        ≤ (k : ℝ) ^ ((c₁ / 2) * (k : ℝ) * (logStar k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hk1_r hexp_le
      _ = ((k : ℝ) ^ (1 / 2 : ℝ)) ^ (c₁ * (k : ℝ) * (logStar k : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; ring_nf
      _ ≤ ((k - 1 : ℕ) : ℝ) ^ (c₁ * (k : ℝ) * (logStar k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hk_half (by positivity)
      _ ≤ (Nat.vanDerWaerden (k - 1) k : ℝ) := hvdw_k
      _ ≤ (canonicalVanDerWaerden k : ℝ) := hH_ge

end IteratedLogBounds

/-! ### 5. Intended-domain non-vacuity checks -/

section NonVacuity

/-- Negative witness: every constant coloring on `ZMod N` (`2 ≤ N`) fails
`IsKAPFreeColoring k` for any `k : ℕ`. -/
theorem not_isKAPFreeColoring_const_zmod {N k : ℕ} {κ : Type*} (hN : 2 ≤ N) (a : κ) :
    ¬ IsKAPFreeColoring k (fun _ : ZMod N ↦ a) := by
  intro hc
  have : NeZero N := ⟨by omega⟩
  have h1ne0 : (1 : ZMod N) ≠ 0 := fun h0 ↦ by
    have hd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h0)
    have := Nat.le_of_dvd Nat.zero_lt_one hd
    omega
  obtain ⟨_, hj⟩ := hc a 0 1 h1ne0
  exact hj rfl

/-- Positive witness: `ZMod 16` admits a non-constant `3`-AP-free `4`-coloring
(matching `1 ≤ 16 ≤ 2 * w(3; 2) - 2 = 16`). -/
theorem exists_nonconst_kapFreeColoring_zmod_sixteen :
    ∃ c : ZMod 16 → Fin 4, IsKAPFreeColoring 3 c ∧ ∃ x y : ZMod 16, c x ≠ c y := by
  have hub : 16 ≤ 2 * Nat.vanDerWaerden 2 3 - 2 := by rw [Nat.vanDerWaerden_two_three]
  obtain ⟨c, hc⟩ := exists_zmod_kapFreeColoring_of_le_two_mul_vdw (by norm_num : 1 ≤ 16) hub
  refine ⟨c, hc, ?_⟩
  by_contra hconst
  push Not at hconst
  have hceq : c = fun _ ↦ c 0 := funext fun x ↦ hconst x 0
  exact not_isKAPFreeColoring_const_zmod (by norm_num : 2 ≤ 16) (c 0) (hceq ▸ hc)

/-- Positive witness: `ZMod (11 * 13)` admits a non-constant `3`-AP-free `16`-coloring built by
applying the cyclic construction on the distinct primes `11, 13 ∈ [w(3; 2), 2 * w(3; 2) - 2]` and
taking the simple product coloring across `ZMod.chineseRemainder`. -/
theorem exists_nonconst_kapFreeColoring_zmod_143 :
    ∃ c : ZMod (11 * 13) → Fin 16,
      IsKAPFreeColoring 3 c ∧ ∃ x y : ZMod (11 * 13), c x ≠ c y := by
  have hub11 : 11 ≤ 2 * Nat.vanDerWaerden 2 3 - 2 := by
    rw [Nat.vanDerWaerden_two_three]; norm_num
  have hub13 : 13 ≤ 2 * Nat.vanDerWaerden 2 3 - 2 := by
    rw [Nat.vanDerWaerden_two_three]; norm_num
  obtain ⟨c₁, hc₁⟩ := exists_zmod_kapFreeColoring_of_le_two_mul_vdw (by norm_num : 1 ≤ 11) hub11
  obtain ⟨c₂, hc₂⟩ := exists_zmod_kapFreeColoring_of_le_two_mul_vdw (by norm_num : 1 ≤ 13) hub13
  have hprod_no_mono := simpleProductColoringFin_no_mono_ap (by norm_num : 1 ≤ 3)
    ((isKAPFreeColoring_iff_forall (by norm_num : 1 ≤ 3)).mp hc₁)
    ((isKAPFreeColoring_iff_forall (by norm_num : 1 ≤ 3)).mp hc₂)
  have hprod_free : IsKAPFreeColoring 3 (simpleProductColoringFin c₁ c₂) :=
    (isKAPFreeColoring_iff_forall (by norm_num : 1 ≤ 3)).mpr hprod_no_mono
  have hcop : Nat.Coprime 11 13 := by norm_num
  let e : ZMod (11 * 13) ≃+ ZMod 11 × ZMod 13 := (ZMod.chineseRemainder hcop).toAddEquiv
  let f : Fin ((2 * 2) * (2 * 2)) → Fin 16 := fun y ↦ ⟨y.1, by omega⟩
  have hf_inj : Function.Injective f := fun x y h ↦ by
    have hv : (f x).1 = (f y).1 := congrArg Fin.val h
    exact Fin.ext hv
  let c : ZMod (11 * 13) → Fin 16 := f ∘ (simpleProductColoringFin c₁ c₂ ∘ e)
  have hcomp_free : IsKAPFreeColoring 3 (simpleProductColoringFin c₁ c₂ ∘ e) :=
    (isKAPFreeColoring_comp_addEquiv e _).mpr hprod_free
  have hc : IsKAPFreeColoring 3 c := by
    intro col a d hd
    by_cases him : ∃ y, f y = col
    · obtain ⟨y, rfl⟩ := him
      obtain ⟨j, hj⟩ := hcomp_free y a d hd
      exact ⟨j, fun hEq ↦ hj (hf_inj hEq)⟩
    · refine ⟨⟨0, by omega⟩, fun hEq ↦ him ⟨_, hEq⟩⟩
  refine ⟨c, hc, ?_⟩
  by_contra hconst
  push Not at hconst
  have hceq : c = fun _ ↦ c 0 := funext fun x ↦ hconst x 0
  exact not_isKAPFreeColoring_const_zmod (by norm_num : 2 ≤ 11 * 13) (c 0) (hceq ▸ hc)

/-- Negative witness on `ZMod 9` and `ZMod 16`: constant `3`-colorings and `4`-colorings are not
`3`-AP-free. -/
theorem not_isKAPFreeColoring_const_zmod_nine_and_sixteen :
    ¬ IsKAPFreeColoring 3 (fun _ : ZMod 9 ↦ (0 : Fin 3)) ∧
    ¬ IsKAPFreeColoring 3 (fun _ : ZMod 16 ↦ (0 : Fin 4)) :=
  ⟨not_isKAPFreeColoring_const_zmod (by norm_num) 0,
   not_isKAPFreeColoring_const_zmod (by norm_num) 0⟩

end NonVacuity

end Papers.arxiv_2606_02541
