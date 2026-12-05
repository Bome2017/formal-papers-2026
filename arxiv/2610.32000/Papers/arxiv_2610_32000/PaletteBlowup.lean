module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonbin Kim, "Polychromatic blocks and
   explicit lower bounds for multicolour van der Waerden numbers", arXiv:2610.32000v1,
   https://arxiv.org/abs/2610.32000v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32000.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polychromatic Blow-Up Recurrences and Modulus Limits

This module formalizes the general palette blow-up construction, the polychromatic block
recurrence, its classical special cases (Blankenship--Cummings--Taranchuk, pigeonhole blocks,
and Xu's product), the mod-`3` shift construction, and the modulus upper bounds limiting the
method via `W(2, k)` from Seonbin Kim, *Polychromatic blocks and explicit lower bounds for
multicolour van der Waerden numbers* (`main.tex`).

## Main declarations

- **Palette blow-up**: `paletteBlowupColoring`, `paletteBlowupColoring_def`,
  `paletteBlowupColoring_apply`, `paletteBlowupColoring_mem`, `paletteBlowupColoring_mul_add`,
  `not_hasMonoArithProg_paletteBlowupColoring`, `lt_vanDerWaerden_of_palette_coloring`,
  `lt_vanDerWaerden_of_palette`.
- **Polychromatic block recurrence and mod-`3` shift**: `ceilDiv`, `ceilDiv_def`, `ceilDiv_one`,
  `ceilDiv_self`, `le_mul_ceilDiv`, `ceilDiv_lt_of_two_le`, `ceilDiv_eq_natCeil`,
  `lt_vanDerWaerden_of_isKPolychromatic`, `lt_vanDerWaerden_pred_of_isKPolychromatic`,
  `modThreeShiftColoring`, `modThreeShiftColoring_def`, `modThreeShiftColoring_apply`,
  `modThreeShiftColoring_mul_add`, `not_hasMonoArithProg_modThreeShiftColoring`,
  `lt_vanDerWaerden_modThreeShift`.
- **Special cases**: `isKPolychromatic_id_prime`, `lt_vanDerWaerden_bct`,
  `isKPolychromatic_mod_of_lt`, `lt_vanDerWaerden_pigeonhole`, `lt_vanDerWaerden_xu_product`.
- **Modulus upper bounds**: `lt_vanDerWaerden_of_palette_limits`,
  `mul_le_vanDerWaerden_sub_one_of_isKPolychromatic`,
  `le_vanDerWaerden_sub_one_div_of_isKPolychromatic`,
  `le_vanDerWaerden_sub_one_div_of_isKPolychromatic_real`,
  `mul_vanDerWaerden_sub_one_le_sq_div`, `mul_vanDerWaerden_sub_one_le_sq_div_real`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{thm:palette}`): `paletteBlowupColoring`,
  `not_hasMonoArithProg_paletteBlowupColoring`, `lt_vanDerWaerden_of_palette_coloring`,
  `lt_vanDerWaerden_of_palette`.
- Section 2 (`\label{cor:block}` and the mod-`3` shift remark): `ceilDiv`,
  `lt_vanDerWaerden_of_isKPolychromatic`, `lt_vanDerWaerden_pred_of_isKPolychromatic`,
  `modThreeShiftColoring`, `not_hasMonoArithProg_modThreeShiftColoring`.
- Section 2 (Special cases — BCT, pigeonhole blocks, and Xu's product):
  `isKPolychromatic_id_prime`, `lt_vanDerWaerden_bct`, `isKPolychromatic_mod_of_lt`,
  `lt_vanDerWaerden_pigeonhole`, `lt_vanDerWaerden_xu_product`.
- Section 6 (`\label{prop:limits}`): `lt_vanDerWaerden_of_palette_limits`,
  `mul_le_vanDerWaerden_sub_one_of_isKPolychromatic`,
  `le_vanDerWaerden_sub_one_div_of_isKPolychromatic`,
  `le_vanDerWaerden_sub_one_div_of_isKPolychromatic_real`,
  `mul_vanDerWaerden_sub_one_le_sq_div`, `mul_vanDerWaerden_sub_one_le_sq_div_real`.
-/

@[expose] public section

namespace Papers.arxiv_2610_32000

/-! ### 1. Palette blow-up -/

/-- The palette blow-up colouring on `Fin (q * n)` induced by `s`-element palettes
`S : ZMod q → Finset (Fin r)`, bijections `φ u : Fin s ≃ S u`, and a base colouring
`β : Fin n → Fin s`: `χ(q * t + u) = φ_u(β(t))`. -/
def paletteBlowupColoring {q n r s : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (S : ZMod q → Finset (Fin r)) (φ : ∀ u : ZMod q, Fin s ≃ S u)
    (β : Fin n → Fin s) (x : Fin (q * n)) : Fin r :=
  (φ (x.1 : ZMod q)
    (β ⟨x.1 / q, by
      have hle : x.1 ≤ q * (n - 1) + (q - 1) := by
        have hqn : q * n = q * (n - 1) + q := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        have hx2 := x.2
        omega
      calc
        x.1 / q ≤ (q * (n - 1) + (q - 1)) / q := Nat.div_le_div_right hle
        _ = n - 1 := by rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
        _ < n := Nat.sub_lt hn Nat.zero_lt_one⟩)).1

/-- Definitional formula for `paletteBlowupColoring`. -/
theorem paletteBlowupColoring_def {q n r s : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (S : ZMod q → Finset (Fin r)) (φ : ∀ u : ZMod q, Fin s ≃ S u)
    (β : Fin n → Fin s) (x : Fin (q * n)) :
    paletteBlowupColoring hq hn S φ β x =
      (φ (x.1 : ZMod q) (β ⟨x.1 / q, Nat.div_lt_of_lt_mul x.2⟩)).1 := rfl

/-- Evaluation of `paletteBlowupColoring` at `x : Fin (q * n)`. -/
@[simp, grind =] theorem paletteBlowupColoring_apply {q n r s : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (S : ZMod q → Finset (Fin r)) (φ : ∀ u : ZMod q, Fin s ≃ S u)
    (β : Fin n → Fin s) (x : Fin (q * n)) :
    paletteBlowupColoring hq hn S φ β x =
      (φ (x.1 : ZMod q) (β ⟨x.1 / q, Nat.div_lt_of_lt_mul x.2⟩)).1 := rfl

/-- Every output colour of `paletteBlowupColoring` at `x` lies in `S (x.1 : ZMod q)`. -/
theorem paletteBlowupColoring_mem {q n r s : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (S : ZMod q → Finset (Fin r)) (φ : ∀ u : ZMod q, Fin s ≃ S u)
    (β : Fin n → Fin s) (x : Fin (q * n)) :
    paletteBlowupColoring hq hn S φ β x ∈ S (x.1 : ZMod q) :=
  (φ (x.1 : ZMod q) _).2

/-- Block-coordinate formula `χ(q * t + u) = φ_u(β(t))` for `paletteBlowupColoring`. -/
theorem paletteBlowupColoring_mul_add {q n r s : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (S : ZMod q → Finset (Fin r)) (φ : ∀ u : ZMod q, Fin s ≃ S u)
    (β : Fin n → Fin s) (t : Fin n) {u : ℕ} (hu : u < q) :
    paletteBlowupColoring hq hn S φ β
        ⟨q * t.1 + u, by
          calc
            q * t.1 + u < q * t.1 + q := Nat.add_lt_add_left hu _
            _ = q * (t.1 + 1) := (Nat.mul_succ q t.1).symm
            _ ≤ q * n := Nat.mul_le_mul_left q t.2⟩ =
      (φ (u : ZMod q) (β t)).1 := by
  let eval : ZMod q → Fin s → Fin r := fun v y ↦ (φ v y).1
  change eval ((q * t.1 + u : ℕ) : ZMod q) (β ⟨(q * t.1 + u) / q, _⟩) = eval (u : ZMod q) (β t)
  have hmod : ((q * t.1 + u : ℕ) : ZMod q) = (u : ZMod q) := by simp [Nat.cast_add, Nat.cast_mul]
  have hdiv : (q * t.1 + u) / q = t.1 := by
    rw [add_comm, mul_comm q t.1, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu, zero_add]
  have hlt : (q * t.1 + u) / q < n := by rw [hdiv]; exact t.2
  have hfin : (⟨(q * t.1 + u) / q, hlt⟩ : Fin n) = t := Fin.ext hdiv
  rw [hmod, hfin]

/-- If `S` satisfies the palette condition for length `k` and `β : Fin n → Fin s` avoids
monochromatic `k`-APs, then `paletteBlowupColoring hq hn S φ β` avoids monochromatic `k`-APs. -/
theorem not_hasMonoArithProg_paletteBlowupColoring {q n r s k : ℕ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {S : ZMod q → Finset (Fin r)} (hS : SatisfiesPaletteCond (s := s) (k := k) S)
    (φ : ∀ u : ZMod q, Fin s ≃ S u) {β : Fin n → Fin s}
    (hβ : ¬ Nat.HasMonoArithProg n (fun _ ↦ k) β) :
    ¬ Nat.HasMonoArithProg (q * n) (fun _ ↦ k) (paletteBlowupColoring hq hn S φ β) := by
  rintro ⟨c, a, D, hD, hprog⟩
  by_cases hd : (D : ZMod q) = 0
  · obtain ⟨D', hD'⟩ := (ZMod.natCast_eq_zero_iff D q).mp hd
    have hD'_pos : 0 < D' := by
      rcases Nat.eq_zero_or_pos D' with rfl | hpos
      · simp at hD'; omega
      · exact hpos
    let u : ZMod q := (a : ZMod q)
    let a' : ℕ := a / q
    have ha'_lt : a' < n := Nat.div_lt_of_lt_mul (by simpa using (hprog 0 hk).1)
    let j : Fin s := β ⟨a', ha'_lt⟩
    have hc_eq : (φ u j).1 = c := by
      simpa [u, a', j, paletteBlowupColoring_apply] using (hprog 0 hk).2
    refine hβ ⟨j, a', D', hD'_pos, fun i hi ↦ ?_⟩
    obtain ⟨hlt, hcol⟩ := hprog i hi
    have h_eq : a + i * D = q * (i * D') + a := by rw [hD']; ring
    have hdiv : (a + i * D) / q = a' + i * D' := by
      rw [h_eq, add_comm, mul_comm q (i * D'), Nat.add_mul_div_right _ _ hq]
    have hlt_n : a' + i * D' < n := hdiv ▸ Nat.div_lt_of_lt_mul hlt
    refine ⟨hlt_n, ?_⟩
    have hmod : ((a + i * D : ℕ) : ZMod q) = u := by simp [u, hD', Nat.cast_add, Nat.cast_mul]
    let eval : ZMod q → Fin s → Fin r := fun v y ↦ (φ v y).1
    have hdiv_lt : (a + i * D) / q < n := Nat.div_lt_of_lt_mul hlt
    have heval : eval ((a + i * D : ℕ) : ZMod q) (β ⟨(a + i * D) / q, hdiv_lt⟩) = c := hcol
    have hfin : (⟨(a + i * D) / q, hdiv_lt⟩ : Fin n) = ⟨a' + i * D', hlt_n⟩ := Fin.ext hdiv
    rw [hmod, hfin] at heval
    exact (φ u).injective (Subtype.ext (heval.trans hc_eq.symm))
  · refine hS.2 c (a : ZMod q) (D : ZMod q) hd fun i ↦ ?_
    obtain ⟨hlt, hcol⟩ := hprog i.1 i.2
    have hmem := paletteBlowupColoring_mem hq hn S φ β ⟨a + i.1 * D, hlt⟩
    rw [hcol] at hmem
    simpa [Nat.cast_add, Nat.cast_mul] using hmem

/-- Any palette map `S : ZMod q → Finset (Fin r)` satisfying the palette condition of size `s`
for length `k` combines with any `k`-AP-free `s`-colouring of length `n` to give
`q * n < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_of_palette_coloring {q n r s k : ℕ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {S : ZMod q → Finset (Fin r)} (hS : SatisfiesPaletteCond (s := s) (k := k) S)
    {β : Fin n → Fin s} (hβ : ¬ Nat.HasMonoArithProg n (fun _ ↦ k) β) :
    q * n < Nat.vanDerWaerden r k := by
  let φ : ∀ u : ZMod q, Fin s ≃ S u := fun u ↦ (Finset.equivFinOfCardEq (hS.1 u)).symm
  exact lt_vanDerWaerden_of_not_hasMonoArithProg
    (not_hasMonoArithProg_paletteBlowupColoring hq hn hk hS φ hβ)

/-- Palette blow-up recurrence: if `S : ZMod q → Finset (Fin r)` satisfies the palette condition
of size `s ≥ 1` for length `k ≥ 1`, then `q * (Nat.vanDerWaerden s k - 1) < Nat.vanDerWaerden r k`.
-/
theorem lt_vanDerWaerden_of_palette {q r s k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : 1 ≤ s)
    {S : ZMod q → Finset (Fin r)} (hS : SatisfiesPaletteCond (s := s) (k := k) S) :
    q * (Nat.vanDerWaerden s k - 1) < Nat.vanDerWaerden r k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.vanDerWaerden_one_right, Nat.sub_self, mul_zero]
    exact one_le_vanDerWaerden r 1 le_rfl
  · have hn : 1 ≤ Nat.vanDerWaerden s k - 1 := by
      have h2 := two_le_vanDerWaerden s k hs hk2; omega
    obtain ⟨β, hβ⟩ := exists_coloring_lt_vanDerWaerden s k hk
    exact lt_vanDerWaerden_of_palette_coloring hq hn hk hS hβ

/-! ### 2. Polychromatic block recurrence and mod-3 shift -/

/-- Ceiling integer division `(r + h - 1) / h` on natural numbers. -/
def ceilDiv (r h : ℕ) : ℕ := (r + h - 1) / h

/-- Definitional formula for `ceilDiv`. -/
theorem ceilDiv_def (r h : ℕ) : ceilDiv r h = (r + h - 1) / h := rfl

/-- Dividing by `1` in `ceilDiv` returns `r`. -/
@[simp, grind =] theorem ceilDiv_one (r : ℕ) : ceilDiv r 1 = r := by simp [ceilDiv]

/-- Dividing `h` by itself with `1 ≤ h` gives `ceilDiv h h = 1`. -/
@[simp] theorem ceilDiv_self {h : ℕ} (hh : 1 ≤ h) : ceilDiv h h = 1 := by
  rw [ceilDiv_def, show h + h - 1 = h * 1 + (h - 1) by omega,
    Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega)]

/-- Upper product bound `r ≤ h * ceilDiv r h` whenever `1 ≤ h`. -/
theorem le_mul_ceilDiv {r h : ℕ} (hh : 1 ≤ h) : r ≤ h * ceilDiv r h := by
  have hmod := Nat.mod_lt (r + h - 1) hh
  have hdiv := Nat.div_add_mod (r + h - 1) h
  rw [ceilDiv_def]; omega

/-- For `2 ≤ h ≤ r`, `ceilDiv r h` is strictly less than `r`. -/
theorem ceilDiv_lt_of_two_le {r h : ℕ} (hh : 2 ≤ h) (hhr : h ≤ r) : ceilDiv r h < r := by
  rw [ceilDiv_def, Nat.div_lt_iff_lt_mul (by omega)]
  have h1 : 2 * r ≤ r * h := by rw [mul_comm 2 r]; exact Nat.mul_le_mul_left r hh
  omega

/-- Identification of `ceilDiv r h` with `⌈(r : ℝ) / h⌉₊` whenever `1 ≤ h`. -/
theorem ceilDiv_eq_natCeil {r h : ℕ} (hh : 1 ≤ h) : ceilDiv r h = ⌈(r : ℝ) / h⌉₊ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [ceilDiv_def, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp
  · have hpos_mul : 0 < h * ceilDiv r h := lt_of_lt_of_le hr (le_mul_ceilDiv hh)
    have hne : ceilDiv r h ≠ 0 := fun h0 ↦ by simp [h0] at hpos_mul
    symm; rw [Nat.ceil_eq_iff hne]
    have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hh_pos]
      have hdiv : h * ceilDiv r h ≤ r + h - 1 := Nat.mul_div_le (r + h - 1) h
      have hnat : (ceilDiv r h - 1) * h < r := by
        rw [Nat.sub_mul, one_mul, mul_comm (ceilDiv r h) h]; omega
      exact_mod_cast hnat
    · rw [div_le_iff₀ hh_pos]
      exact_mod_cast (mul_comm h (ceilDiv r h) ▸ le_mul_ceilDiv hh)

/-- Polychromatic block recurrence: every `k`-polychromatic `h`-colouring of `ZMod q` (`1 ≤ h ≤ r`,
`1 ≤ q`, `1 ≤ k`) yields `q * (Nat.vanDerWaerden (r - ceilDiv r h) k - 1) < Nat.vanDerWaerden r k`.
-/
theorem lt_vanDerWaerden_of_isKPolychromatic {q r h k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hh : 1 ≤ h) (hhr : h ≤ r)
    {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m) :
    q * (Nat.vanDerWaerden (r - ceilDiv r h) k - 1) < Nat.vanDerWaerden r k := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · rw [ceilDiv_one, Nat.sub_self, Nat.vanDerWaerden_zero_left, Nat.sub_self, mul_zero]
    exact one_le_vanDerWaerden r k hk
  · classical
    set s : ℕ := r - ceilDiv r h
    have hs : 1 ≤ s := by have hlt := ceilDiv_lt_of_two_le hh2 hhr; omega
    let B : Fin h → Finset (Fin r) := fun j ↦ Finset.univ.filter (fun c : Fin r ↦ c.1 % h = j.1)
    have hB_card : ∀ j : Fin h, (B j).card ≤ ceilDiv r h := by
      intro j
      let f : Fin r → Fin (ceilDiv r h) := fun c ↦
        ⟨c.1 / h, (Nat.div_lt_iff_lt_mul hh).mpr
          (Nat.lt_of_lt_of_le (lt_of_lt_of_le c.2 (le_mul_ceilDiv hh))
            (Nat.mul_comm h (ceilDiv r h)).le)⟩
      have hinj : Set.InjOn f (B j : Set (Fin r)) := by
        intro c₁ hc₁ c₂ hc₂ hEq
        have hc₁' : c₁.1 % h = j.1 := (Finset.mem_filter.mp hc₁).2
        have hc₂' : c₂.1 % h = j.1 := (Finset.mem_filter.mp hc₂).2
        have hdiv : c₁.1 / h = c₂.1 / h := congrArg Fin.val hEq
        exact Fin.ext (by
          rw [← Nat.div_add_mod c₁.1 h, ← Nat.div_add_mod c₂.1 h, hdiv, hc₁', hc₂'])
      simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    have hex : ∀ u : ZMod q, ∃ T ⊆ (B (m u))ᶜ, T.card = s := fun u ↦ by
      refine Finset.exists_subset_card_eq ?_
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.sub_le_sub_left (hB_card (m u)) r
    let S : ZMod q → Finset (Fin r) := fun u ↦ (hex u).choose
    have hS : SatisfiesPaletteCond (s := s) (k := k) S := by
      refine ⟨fun u ↦ (hex u).choose_spec.2, fun c a d hd hmem ↦ ?_⟩
      let j : Fin h := ⟨c.1 % h, Nat.mod_lt c.1 hh⟩
      obtain ⟨i, hi⟩ := hm a d hd j
      have hcomp := (hex (a + (i.1 : ZMod q) * d)).choose_spec.1 (hmem i)
      rw [hi] at hcomp
      exact Finset.mem_compl.mp hcomp (Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩)
    exact lt_vanDerWaerden_of_palette hq hk hs hS

/-- Colour-stripping specialization (`h = r`) of the polychromatic block recurrence: any
`k`-polychromatic `r`-colouring of `ZMod q` gives
`q * (Nat.vanDerWaerden (r - 1) k - 1) < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_pred_of_isKPolychromatic {q r k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hr : 1 ≤ r)
    {m : ZMod q → Fin r} (hm : IsKPolychromatic (k := k) m) :
    q * (Nat.vanDerWaerden (r - 1) k - 1) < Nat.vanDerWaerden r k := by
  have h := lt_vanDerWaerden_of_isKPolychromatic hq hk hr le_rfl hm
  rwa [ceilDiv_self hr] at h

/-- The mod-`3` shift colouring on `Fin (q * n)` formed from a ternary colouring
`m : ZMod q → Fin 3` and a binary base colouring `β : Fin n → Fin 2` by
`χ(q * t + u) = m(u) + 1 + β(t)` in `Fin 3`. -/
def modThreeShiftColoring {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (m : ZMod q → Fin 3) (β : Fin n → Fin 2) (x : Fin (q * n)) : Fin 3 :=
  m (x.1 : ZMod q) + 1 +
    ⟨(β ⟨x.1 / q, by
      have hle : x.1 ≤ q * (n - 1) + (q - 1) := by
        have hqn : q * n = q * (n - 1) + q := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        have hx2 := x.2
        omega
      calc
        x.1 / q ≤ (q * (n - 1) + (q - 1)) / q := Nat.div_le_div_right hle
        _ = n - 1 := by rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
        _ < n := Nat.sub_lt hn Nat.zero_lt_one⟩).1, by omega⟩

/-- Definitional formula for `modThreeShiftColoring`. -/
theorem modThreeShiftColoring_def {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (m : ZMod q → Fin 3) (β : Fin n → Fin 2) (x : Fin (q * n)) :
    modThreeShiftColoring hq hn m β x =
      m (x.1 : ZMod q) + 1 +
        ⟨(β ⟨x.1 / q, Nat.div_lt_of_lt_mul x.2⟩).1, by omega⟩ := rfl

/-- Evaluation of `modThreeShiftColoring` at `x : Fin (q * n)`. -/
@[simp, grind =] theorem modThreeShiftColoring_apply {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (m : ZMod q → Fin 3) (β : Fin n → Fin 2) (x : Fin (q * n)) :
    modThreeShiftColoring hq hn m β x =
      m (x.1 : ZMod q) + 1 +
        ⟨(β ⟨x.1 / q, Nat.div_lt_of_lt_mul x.2⟩).1, by omega⟩ := rfl

/-- Block-coordinate formula `χ(q * t + u) = m(u) + 1 + β(t)` for `modThreeShiftColoring`. -/
theorem modThreeShiftColoring_mul_add {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (m : ZMod q → Fin 3) (β : Fin n → Fin 2) (t : Fin n) {u : ℕ} (hu : u < q) :
    modThreeShiftColoring hq hn m β
        ⟨q * t.1 + u, by
          calc
            q * t.1 + u < q * t.1 + q := Nat.add_lt_add_left hu _
            _ = q * (t.1 + 1) := (Nat.mul_succ q t.1).symm
            _ ≤ q * n := Nat.mul_le_mul_left q t.2⟩ =
      m (u : ZMod q) + 1 + ⟨(β t).1, by omega⟩ := by
  rw [modThreeShiftColoring_apply]
  have hmod : ((q * t.1 + u : ℕ) : ZMod q) = (u : ZMod q) := by simp [Nat.cast_add, Nat.cast_mul]
  have hdiv : (q * t.1 + u) / q = t.1 := by
    rw [add_comm, mul_comm q t.1, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hu, zero_add]
  have hlt : (q * t.1 + u) / q < n := by rw [hdiv]; exact t.2
  have hfin : (⟨(q * t.1 + u) / q, hlt⟩ : Fin n) = t := Fin.ext hdiv
  have hval : (⟨(β ⟨(q * t.1 + u) / q, hlt⟩).1, by omega⟩ : Fin 3) =
      ⟨(β t).1, by omega⟩ := Fin.ext (congrArg (Fin.val (n := 2)) (congrArg β hfin))
  rw [hmod, hval]

/-- If `m : ZMod q → Fin 3` is `k`-polychromatic and `β : Fin n → Fin 2` avoids monochromatic
`k`-APs, then `modThreeShiftColoring hq hn m β` avoids monochromatic `k`-APs on `Fin (q * n)`. -/
theorem not_hasMonoArithProg_modThreeShiftColoring {q n k : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {m : ZMod q → Fin 3} (hm : IsKPolychromatic (k := k) m)
    {β : Fin n → Fin 2} (hβ : ¬ Nat.HasMonoArithProg n (fun _ ↦ k) β) :
    ¬ Nat.HasMonoArithProg (q * n) (fun _ ↦ k) (modThreeShiftColoring hq hn m β) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (Nat.HasMonoArithProg.of_zero (i := (0 : Fin 2)) rfl) hβ
  · let S : ZMod q → Finset (Fin 3) := fun u ↦ Finset.univ.erase (m u)
    have hS : SatisfiesPaletteCond (s := 2) (k := k) S := by
      refine ⟨fun u ↦ by simp [S], fun c a d hd hmem ↦ ?_⟩
      obtain ⟨i, hi⟩ := hm a d hd c
      have hci := hmem i
      simp [S, hi] at hci
    have hne : ∀ (u : ZMod q) (y : Fin 2), m u + 1 + ⟨y.1, by omega⟩ ≠ m u := by
      intro u y hEq
      have h0 : (1 : Fin 3) + ⟨y.1, by omega⟩ = 0 := by
        simpa [add_assoc] using congrArg (· - m u) hEq
      fin_cases y <;> simp at h0
    let f : ∀ u : ZMod q, Fin 2 → S u :=
      fun u y ↦ ⟨m u + 1 + ⟨y.1, by omega⟩, Finset.mem_erase.mpr ⟨hne u y, Finset.mem_univ _⟩⟩
    have hf_inj : ∀ u : ZMod q, Function.Injective (f u) := by
      intro u y₁ y₂ hEq
      have h2 : (⟨y₁.1, by omega⟩ : Fin 3) = ⟨y₂.1, by omega⟩ :=
        add_left_cancel (congrArg Subtype.val hEq)
      exact Fin.ext (congrArg (Fin.val (n := 3)) h2)
    let φ : ∀ u : ZMod q, Fin 2 ≃ S u := fun u ↦
      Equiv.ofBijective (f u) ((Fintype.bijective_iff_injective_and_card (f u)).mpr
        ⟨hf_inj u, by simp [S]⟩)
    have hEq_col : modThreeShiftColoring hq hn m β = paletteBlowupColoring hq hn S φ β :=
      funext fun _ ↦ rfl
    rw [hEq_col]
    exact not_hasMonoArithProg_paletteBlowupColoring hq hn hk hS φ hβ

/-- Every `k`-polychromatic ternary block `m : ZMod q → Fin 3` together with a `k`-AP-free
binary colouring `β : Fin n → Fin 2` yields `q * n < Nat.vanDerWaerden 3 k`. -/
theorem lt_vanDerWaerden_modThreeShift {q n k : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {m : ZMod q → Fin 3} (hm : IsKPolychromatic (k := k) m)
    {β : Fin n → Fin 2} (hβ : ¬ Nat.HasMonoArithProg n (fun _ ↦ k) β) :
    q * n < Nat.vanDerWaerden 3 k :=
  lt_vanDerWaerden_of_not_hasMonoArithProg (not_hasMonoArithProg_modThreeShiftColoring hq hn hm hβ)

/-! ### 3. Special cases: BCT, pigeonhole blocks, and Xu's product -/

/-- For a prime `p ≤ k`, the canonical residue colouring on `ZMod p` is `k`-polychromatic. -/
theorem isKPolychromatic_id_prime {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    IsKPolychromatic (k := k) (fun x : ZMod p ↦ ⟨x.val, @ZMod.val_lt p ⟨hp.ne_zero⟩ x⟩) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a d hd c
  let x : ZMod p := ((c.1 : ZMod p) - a) * d⁻¹
  refine ⟨⟨x.val, lt_of_lt_of_le (ZMod.val_lt x) hpk⟩, Fin.ext ?_⟩
  dsimp only
  have hcast : a + ((x.val : ℕ) : ZMod p) * d = (c.1 : ZMod p) := by
    rw [ZMod.natCast_zmod_val]; simp [x, mul_assoc, inv_mul_cancel₀ hd]
  rw [hcast, ZMod.val_natCast_of_lt c.2]

/-- Blankenship--Cummings--Taranchuk (BCT) recurrence: for any prime `p ≤ k` and `p ≤ r`,
`p * (Nat.vanDerWaerden (r - ceilDiv r p) k - 1) < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_bct {p r k : ℕ} (hp : p.Prime) (hpk : p ≤ k) (hpr : p ≤ r) :
    p * (Nat.vanDerWaerden (r - ceilDiv r p) k - 1) < Nat.vanDerWaerden r k :=
  lt_vanDerWaerden_of_isKPolychromatic hp.one_le (hp.one_le.trans hpk) hp.one_le hpr
    (isKPolychromatic_id_prime hp hpk)

/-- Pigeonhole block criterion: for a prime `q` and `1 ≤ h ≤ q`, if `q - q / h < k`, then the
remainder colouring `x ↦ x.val % h` on `ZMod q` is `k`-polychromatic. -/
theorem isKPolychromatic_mod_of_lt {q h k : ℕ} (hq : q.Prime) (hh1 : 1 ≤ h) (hhq : h ≤ q)
    (hlt : q - q / h < k) :
    IsKPolychromatic (k := k) (fun x : ZMod q ↦ ⟨x.val % h, Nat.mod_lt _ (by omega)⟩) := by
  have : Fact q.Prime := ⟨hq⟩
  intro a d hd c
  by_contra! havoid
  let N : ℕ := min k q
  let prog : Fin N → ZMod q := fun i ↦ a + (i.1 : ZMod q) * d
  have hprog_inj : Function.Injective prog := by
    intro i j hEq
    have hcast : (i.1 : ZMod q) = (j.1 : ZMod q) := mul_right_cancel₀ hd (add_left_cancel hEq)
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 (min_le_right k q)),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 (min_le_right k q))] at hval
    exact Fin.ext hval
  let A : Finset (ZMod q) := Finset.univ.image prog
  have hA_card : A.card = N := by rw [Finset.card_image_of_injective _ hprog_inj, Finset.card_fin]
  let C : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ x.val % h = c.1)
  let rep : Fin (q / h) → ZMod q := fun t ↦ ((t.1 * h + c.1 : ℕ) : ZMod q)
  have hrep_lt : ∀ t : Fin (q / h), t.1 * h + c.1 < q := fun t ↦ by
    have ht : (t.1 + 1) * h ≤ (q / h) * h := Nat.mul_le_mul_right h t.2
    have hmul : (q / h) * h ≤ q := Nat.div_mul_le_self q h
    linarith [c.2]
  have hrep_inj : Function.Injective rep := by
    intro t₁ t₂ hEq
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (hrep_lt t₁), ZMod.val_natCast_of_lt (hrep_lt t₂)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hh1 (by omega))
  have hrep_mem : ∀ t : Fin (q / h), rep t ∈ C := fun t ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ZMod.val_natCast_of_lt (hrep_lt t), mul_comm t.1 h, Nat.mul_add_mod,
        Nat.mod_eq_of_lt c.2]⟩
  have hC_card : q / h ≤ C.card := by
    simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (q / h)))) rep
      (fun t _ ↦ hrep_mem t) (fun t₁ _ t₂ _ hEq ↦ hrep_inj hEq)
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    exact havoid ⟨i.1, lt_of_lt_of_le i.2 (min_le_left k q)⟩
      (Fin.ext (Finset.mem_filter.mp hxC).2)
  have hsum : A.card + C.card ≤ q := by
    calc
      A.card + C.card = (A ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
      _ = q := ZMod.card q
  have hdiv_pos : 1 ≤ q / h := Nat.div_pos hhq hh1
  omega

/-- Pigeonhole block recurrence: for a prime `q` with `1 ≤ h ≤ q`, `h ≤ r`, and `q - q / h < k`,
`q * (Nat.vanDerWaerden (r - ceilDiv r h) k - 1) < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_pigeonhole {q r h k : ℕ} (hq : q.Prime) (hh1 : 1 ≤ h) (hhq : h ≤ q)
    (hhr : h ≤ r) (hlt : q - q / h < k) :
    q * (Nat.vanDerWaerden (r - ceilDiv r h) k - 1) < Nat.vanDerWaerden r k :=
  lt_vanDerWaerden_of_isKPolychromatic hq.one_le (by omega) hh1 hhr
    (isKPolychromatic_mod_of_lt hq hh1 hhq hlt)

/-- Xu's product recurrence: if `m : ZMod p → Fin a` avoids monochromatic `k`-term arithmetic
progressions in `ZMod p` (`1 ≤ p`, `1 ≤ a`, `1 ≤ t`, `1 ≤ k`), then
`p * (Nat.vanDerWaerden t k - 1) < Nat.vanDerWaerden (a * t) k`. -/
theorem lt_vanDerWaerden_xu_product {p a t k : ℕ}
    (hp : 1 ≤ p) (ha : 1 ≤ a) (ht : 1 ≤ t) (hk : 1 ≤ k)
    {m : ZMod p → Fin a} (hm : AvoidsMonoKArithProgZMod (k := k) m) :
    p * (Nat.vanDerWaerden t k - 1) < Nat.vanDerWaerden (a * t) k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.vanDerWaerden_one_right, Nat.sub_self, mul_zero]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_vanDerWaerden (Nat.mul_pos ha ht) 1)
  · let S : ZMod p → Finset (Fin (a * t)) :=
      fun u ↦ Finset.univ.filter (fun c : Fin (a * t) ↦ c.1 / t = (m u).1)
    have hS_card : ∀ u : ZMod p, (S u).card = t := by
      intro u
      let f : Fin t → Fin (a * t) := fun j ↦
        ⟨j.1 + t * (m u).1, by
          have h2 : t * ((m u).1 + 1) ≤ t * a := Nat.mul_le_mul_left t (m u).2
          rw [mul_comm t a] at h2
          linarith [j.2]⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ hEq ↦ by
        have hval : j₁.1 + t * (m u).1 = j₂.1 + t * (m u).1 := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      have hS_eq : S u = Finset.univ.image f := by
        ext c
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hc ↦ ⟨⟨c.1 % t, Nat.mod_lt c.1 ht⟩, Fin.ext (by dsimp [f]; rw [← hc,
          Nat.mod_add_div])⟩, ?_⟩
        rintro ⟨j, rfl⟩
        dsimp [f]
        rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt j.2, zero_add]
      rw [hS_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hS : SatisfiesPaletteCond (s := t) (k := k) S := by
      refine ⟨hS_card, fun c u₀ d hd hmem ↦ ?_⟩
      have h0 : c ∈ S (u₀ + ((⟨0, hk⟩ : Fin k).1 : ZMod p) * d) := hmem ⟨0, hk⟩
      have hc0 : c.1 / t = (m u₀).1 := by simpa [S] using h0
      refine hm u₀ d hd fun i ↦ Fin.ext ?_
      exact ((Finset.mem_filter.mp (hmem i)).2).symm.trans hc0
    exact lt_vanDerWaerden_of_palette hp hk ht hS

/-! ### 4. Modulus upper bounds -/

/-- General modulus limit: if `S : ZMod q → Finset (Fin r)` satisfies the palette condition of
size `s ≥ 1` for length `k ≥ 1` (`1 ≤ q`), then `(k - 1) * q < Nat.vanDerWaerden (r - s + 1) k`. -/
theorem lt_vanDerWaerden_of_palette_limits {q r s k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : 1 ≤ s)
    {S : ZMod q → Finset (Fin r)} (hS : SatisfiesPaletteCond (s := s) (k := k) S) :
    (k - 1) * q < Nat.vanDerWaerden (r - s + 1) k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, zero_mul]
    exact one_le_vanDerWaerden (r - s + 1) 1 le_rfl
  · have hsr : s ≤ r := hS.s_le_r
    let T : Finset (Fin r) := Finset.univ.filter (fun c : Fin r ↦ c.1 < r - s + 1)
    have hT_card : T.card = r - s + 1 := by
      let g : Fin (r - s + 1) → Fin r := fun c ↦ ⟨c.1, lt_of_lt_of_le c.2 (by omega)⟩
      have hg_inj : Function.Injective g :=
        fun c₁ c₂ hEq ↦ Fin.ext (congrArg (Fin.val (n := r)) hEq)
      have hT_eq : T = Finset.univ.image g := by
        ext c
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hc ↦ ⟨⟨c.1, hc⟩, Fin.ext rfl⟩, fun ⟨c', hc'⟩ ↦ hc' ▸ c'.2⟩
      rw [hT_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hex : ∀ u : ZMod q, ∃ c : Fin (r - s + 1), (⟨c.1, by omega⟩ : Fin r) ∈ S u := by
      intro u
      by_contra! hdisj
      have hsub : S u ⊆ Tᶜ := fun x hx ↦ Finset.mem_compl.mpr fun hxT ↦
        hdisj ⟨x.1, (Finset.mem_filter.mp hxT).2⟩ hx
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_compl, Fintype.card_fin, hT_card, hS.1 u] at hcard
      omega
    let S' : ZMod q → Finset (Fin (r - s + 1)) := fun u ↦ {(hex u).choose}
    have hS' : SatisfiesPaletteCond (s := 1) (k := k) S' := by
      refine ⟨fun _ ↦ Finset.card_singleton _, fun c a d hd hmem ↦ ?_⟩
      refine hS.2 ⟨c.1, by omega⟩ a d hd fun i ↦ ?_
      have hci : c = (hex (a + (i.1 : ZMod q) * d)).choose := Finset.mem_singleton.mp (hmem i)
      have hfin : (⟨c.1, by omega⟩ : Fin r) = ⟨(hex (a + (i.1 : ZMod q) * d)).choose.1, by omega⟩ :=
        Fin.ext (congrArg (Fin.val (n := r - s + 1)) hci)
      rw [hfin]
      exact (hex (a + (i.1 : ZMod q) * d)).choose_spec
    let β : Fin (k - 1) → Fin 1 := fun _ ↦ 0
    have hβ : ¬ Nat.HasMonoArithProg (k - 1) (fun _ ↦ k) β := by
      rintro ⟨_, a, D, hD, hprog⟩
      obtain ⟨hlast, _⟩ := hprog (k - 1) (Nat.sub_lt hk Nat.zero_lt_one)
      have hmul : k - 1 ≤ (k - 1) * D := Nat.le_mul_of_pos_right (k - 1) hD
      omega
    rw [mul_comm]
    exact lt_vanDerWaerden_of_palette_coloring hq (by omega) hk hS' hβ

/-- Every `k`-polychromatic `h`-colouring of `ZMod q` (`2 ≤ h`, `1 ≤ q`, `1 ≤ k`) satisfies
`(k - 1) * q ≤ Nat.vanDerWaerden 2 k - 1`. -/
theorem mul_le_vanDerWaerden_sub_one_of_isKPolychromatic {q h k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hh : 2 ≤ h)
    {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m) :
    (k - 1) * q ≤ Nat.vanDerWaerden 2 k - 1 := by
  let S : ZMod q → Finset (Fin h) := fun u ↦ Finset.univ.erase (m u)
  have hS : SatisfiesPaletteCond (s := h - 1) (k := k) S := by
    refine ⟨fun u ↦ by simp [S], fun c a d hd hmem ↦ ?_⟩
    obtain ⟨i, hi⟩ := hm a d hd c
    have hci := hmem i
    simp [S, hi] at hci
  have hlim := lt_vanDerWaerden_of_palette_limits hq hk (show 1 ≤ h - 1 by omega) hS
  rw [show h - (h - 1) + 1 = 2 by omega] at hlim
  omega

/-- Modulus upper bound in `ℕ`: every `k`-polychromatic `h`-colouring of `ZMod q` (`2 ≤ h`,
`2 ≤ k`, `1 ≤ q`) satisfies `q ≤ (Nat.vanDerWaerden 2 k - 1) / (k - 1)`. -/
theorem le_vanDerWaerden_sub_one_div_of_isKPolychromatic {q h k : ℕ}
    (hq : 1 ≤ q) (hk : 2 ≤ k) (hh : 2 ≤ h)
    {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m) :
    q ≤ (Nat.vanDerWaerden 2 k - 1) / (k - 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hk), mul_comm]
  exact mul_le_vanDerWaerden_sub_one_of_isKPolychromatic hq (by omega) hh hm

/-- Modulus upper bound in `ℝ`: every `k`-polychromatic `h`-colouring of `ZMod q` (`2 ≤ h`,
`2 ≤ k`, `1 ≤ q`) satisfies `(q : ℝ) ≤ ((Nat.vanDerWaerden 2 k : ℝ) - 1) / ((k : ℝ) - 1)`. -/
theorem le_vanDerWaerden_sub_one_div_of_isKPolychromatic_real {q h k : ℕ}
    (hq : 1 ≤ q) (hk : 2 ≤ k) (hh : 2 ≤ h)
    {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m) :
    (q : ℝ) ≤ ((Nat.vanDerWaerden 2 k : ℝ) - 1) / ((k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hk_pos, mul_comm]
  have hnat := mul_le_vanDerWaerden_sub_one_of_isKPolychromatic hq (by omega) hh hm
  have hW : 1 ≤ Nat.vanDerWaerden 2 k := one_le_vanDerWaerden 2 k (by omega)
  have hcast : (((k - 1) * q : ℕ) : ℝ) ≤ ((Nat.vanDerWaerden 2 k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hW, Nat.cast_one] at hcast

/-- Three-colour blow-up ceiling in `ℕ`: every `k`-polychromatic `h`-colouring of `ZMod q`
(`2 ≤ h`, `2 ≤ k`, `1 ≤ q`) satisfies
`q * (Nat.vanDerWaerden 2 k - 1) ≤ (Nat.vanDerWaerden 2 k - 1) ^ 2 / (k - 1)`. -/
theorem mul_vanDerWaerden_sub_one_le_sq_div {q h k : ℕ}
    (hq : 1 ≤ q) (hk : 2 ≤ k) (hh : 2 ≤ h)
    {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m) :
    q * (Nat.vanDerWaerden 2 k - 1) ≤ (Nat.vanDerWaerden 2 k - 1) ^ 2 / (k - 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hk)]
  have hmul := mul_le_vanDerWaerden_sub_one_of_isKPolychromatic hq (by omega) hh hm
  calc
    q * (Nat.vanDerWaerden 2 k - 1) * (k - 1)
      = ((k - 1) * q) * (Nat.vanDerWaerden 2 k - 1) := by ring
    _ ≤ (Nat.vanDerWaerden 2 k - 1) * (Nat.vanDerWaerden 2 k - 1) := Nat.mul_le_mul_right _ hmul
    _ = (Nat.vanDerWaerden 2 k - 1) ^ 2 := (sq _).symm

/-- Three-colour blow-up ceiling in `ℝ`: every `k`-polychromatic `h`-colouring of `ZMod q`
(`2 ≤ h`, `2 ≤ k`, `1 ≤ q`) satisfies
`(q : ℝ) * ((Nat.vanDerWaerden 2 k : ℝ) - 1) ≤`
`((Nat.vanDerWaerden 2 k : ℝ) - 1) ^ 2 / ((k : ℝ) - 1)`. -/
theorem mul_vanDerWaerden_sub_one_le_sq_div_real {q h k : ℕ}
    (hq : 1 ≤ q) (hk : 2 ≤ k) (hh : 2 ≤ h)
    {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m) :
    (q : ℝ) * ((Nat.vanDerWaerden 2 k : ℝ) - 1) ≤
      ((Nat.vanDerWaerden 2 k : ℝ) - 1) ^ 2 / ((k : ℝ) - 1) := by
  have h1 : (0 : ℝ) ≤ (Nat.vanDerWaerden 2 k : ℝ) - 1 := by
    have hW : (1 : ℝ) ≤ (Nat.vanDerWaerden 2 k : ℝ) := by
      exact_mod_cast one_le_vanDerWaerden 2 k (by omega)
    linarith
  have hdiv := le_vanDerWaerden_sub_one_div_of_isKPolychromatic_real hq hk hh hm
  calc
    (q : ℝ) * ((Nat.vanDerWaerden 2 k : ℝ) - 1)
      ≤ (((Nat.vanDerWaerden 2 k : ℝ) - 1) / ((k : ℝ) - 1)) *
          ((Nat.vanDerWaerden 2 k : ℝ) - 1) := mul_le_mul_of_nonneg_right hdiv h1
    _ = ((Nat.vanDerWaerden 2 k : ℝ) - 1) ^ 2 / ((k : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, sq]

end Papers.arxiv_2610_32000
