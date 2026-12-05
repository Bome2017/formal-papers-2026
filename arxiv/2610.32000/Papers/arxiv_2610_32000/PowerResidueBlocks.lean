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
public import Papers.arxiv_2610_32000.PaletteBlowup
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Power-Residue Polychromatic Blocks, Arc Palettes, and Table Recurrences

Formalization of Sections 3 and 5 of Seonbin Kim, *Polychromatic blocks and explicit lower bounds
for multicolour van der Waerden numbers* (`main.tex`).

## Main declarations
- **Window criterion**: `zmodToFin`, `indexMod`, `discreteIndex`, `finIndexMod{,_eq_discreteIndex}`,
  `powerResidueColoring`, `powerResidueShift`, `isKPolychromatic_powerResidue_of_le`,
  `isKPolychromatic_powerResidue_iff_{window,cyclicWindow,of_two_le}`, `isPrimitiveRoot_pow_div`,
  `pow_div_eq_root_pow`, `powerResidueColoring_three_eq_piecewise`.
- **Arc palettes**: `arcPalette`, `card_arcPalette`, `satisfiesPaletteCond_arcPalette_iff`,
  `lt_vanDerWaerden_of_arcPalette`, `satisfiesPaletteCond_arcPalette_pred{_zero,}_iff`.
- **Certificates & recurrences**: `checkPRWindowBool`, `exists_isKPolychromatic_of_decidableWindow`,
  `exists_isKPolychromatic_*`, `isKPolychromatic_pigeonhole_*`, `lt_vanDerWaerden_*`.

## Source correspondence
Section 3 (`\label{lem:window}`, cubic roots, `\label{lem:arc}`), Section 5 (`Table~\ref{tab:main}`,
`Table~\ref{tab:multi4}`, `Table~\ref{tab:multi56}`, `q ≤ 229`).
-/

@[expose] public section

namespace Papers.arxiv_2610_32000

/-! ### 1. Discrete index and power-residue window criterion -/

/-- Canonical coercion `ZMod h → Fin h` for `1 ≤ h`. -/
def zmodToFin {h : ℕ} (hh : 1 ≤ h) (x : ZMod h) : Fin h := ⟨x.val, @ZMod.val_lt h ⟨by omega⟩ x⟩
@[simp] theorem zmodToFin_val {h : ℕ} (hh : 1 ≤ h) (x : ZMod h) : (zmodToFin hh x).1 = x.val := rfl
theorem zmodToFin_injective {h : ℕ} (hh : 1 ≤ h) : Function.Injective (zmodToFin hh) :=
  have _ : NeZero h := ⟨by omega⟩; fun _ _ hxy ↦ ZMod.val_injective h (congrArg Fin.val hxy)
theorem zmodToFin_surjective {h : ℕ} (hh : 1 ≤ h) : Function.Surjective (zmodToFin hh) := fun c ↦
  ⟨(c.1 : ZMod h), Fin.ext (by simp [ZMod.val_natCast_of_lt c.2])⟩
private lemma one_le_of_dvd_prime_sub_one {q e : ℕ} [Fact q.Prime] (he : e ∣ q - 1) : 1 ≤ e :=
  Nat.pos_of_dvd_of_pos he (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt)

section
variable {q : ℕ} [Fact q.Prime] (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- Homomorphism `(ZMod q)ˣ →* Multiplicative (ZMod e)` sending primitive root `g` to `1`. -/
noncomputable def indexMod (e : ℕ) (he : e ∣ q - 1) : (ZMod q)ˣ →* Multiplicative (ZMod e) :=
  monoidHomOfForallMemZpowers hg (g' := Multiplicative.ofAdd (1 : ZMod e)) (by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    exact dvd_trans (orderOf_dvd_of_pow_eq_one (by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl)) he)
@[simp] theorem indexMod_apply_gen (e : ℕ) (he : e ∣ q - 1) :
    indexMod g hg e he g = Multiplicative.ofAdd (1 : ZMod e) :=
  monoidHomOfForallMemZpowers_apply_gen hg _

/-- Discrete index modulo `e` on `ZMod q` relative to primitive root `g` (`0` at `0`). -/
noncomputable def discreteIndex (e : ℕ) (he : e ∣ q - 1) (y : ZMod q) : ZMod e :=
  let _ := Classical.propDecidable; if h : ∃ u : (ZMod q)ˣ, (u : ZMod q) = y
  then Multiplicative.toAdd (indexMod g hg e he h.choose) else 0
@[simp] theorem discreteIndex_units (e : ℕ) (he : e ∣ q - 1) (u : (ZMod q)ˣ) :
    discreteIndex g hg e he (u : ZMod q) = Multiplicative.toAdd (indexMod g hg e he u) := by
  dsimp [discreteIndex]; split_ifs with h
  exacts [by rw [Units.val_injective h.choose_spec], absurd ⟨u, rfl⟩ h]
@[simp] theorem discreteIndex_zero (e : ℕ) (he : e ∣ q - 1) : discreteIndex g hg e he 0 = 0 := by
  dsimp [discreteIndex]; split_ifs with h; exacts [absurd h.choose_spec h.choose.ne_zero, rfl]
@[simp] theorem discreteIndex_one (e : ℕ) (he : e ∣ q - 1) : discreteIndex g hg e he 1 = 0 := by
  simpa using discreteIndex_units g hg e he 1
@[simp] theorem discreteIndex_pow_gen (e : ℕ) (he : e ∣ q - 1) (a : ℕ) :
    discreteIndex g hg e he ((g : ZMod q) ^ a) = (a : ZMod e) := by
  rw [← Units.val_pow_eq_pow_val, discreteIndex_units, map_pow, indexMod_apply_gen]; simp
theorem discreteIndex_mul (e : ℕ) (he : e ∣ q - 1) {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0) :
    discreteIndex g hg e he (x * y) = discreteIndex g hg e he x + discreteIndex g hg e he y := by
  rw [show x * y = ((Units.mk0 x hx * Units.mk0 y hy : (ZMod q)ˣ) : ZMod q) from rfl,
    discreteIndex_units, map_mul, toAdd_mul, ← discreteIndex_units, ← discreteIndex_units]; rfl
theorem discreteIndex_surjective (e : ℕ) (he : e ∣ q - 1) (s : ZMod e) :
    ∃ d : ZMod q, d ≠ 0 ∧ discreteIndex g hg e he d = s := by
  have _ : NeZero e := ⟨Nat.ne_of_gt (one_le_of_dvd_prime_sub_one he)⟩
  exact ⟨((g ^ s.val : (ZMod q)ˣ) : ZMod q), Units.ne_zero _, by
    rw [Units.val_pow_eq_pow_val, discreteIndex_pow_gen, ZMod.natCast_zmod_val]⟩

/-- Power-residue `h`-colouring sending `0` to `z` and `y ≠ 0` to `σ (idx y)`. -/
noncomputable def powerResidueColoring {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h) (z : Fin h)
    (y : ZMod q) : Fin h := if y = 0 then z else σ (discreteIndex g hg e he y)
@[simp] theorem powerResidueColoring_zero {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h)
    (z : Fin h) : powerResidueColoring g hg he σ z 0 = z := by simp [powerResidueColoring]
@[simp] theorem powerResidueColoring_of_ne_zero {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h)
    (z : Fin h) {y : ZMod q} (hy : y ≠ 0) : powerResidueColoring g hg he σ z y =
      σ (discreteIndex g hg e he y) := by simp [powerResidueColoring, hy]
/-- Shifted colouring `f_s(y)` sending `0` to `z` and `y ≠ 0` to `σ (s + idx y)`. -/
noncomputable def powerResidueShift {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h) (z : Fin h)
    (s : ZMod e) (y : ZMod q) : Fin h := if y = 0 then z else σ (s + discreteIndex g hg e he y)
@[simp] theorem powerResidueShift_zero {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h) (z : Fin h)
    (s : ZMod e) : powerResidueShift g hg he σ z s 0 = z := by simp [powerResidueShift]
@[simp] theorem powerResidueShift_of_ne_zero {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h)
    (z : Fin h) (s : ZMod e) {y : ZMod q} (hy : y ≠ 0) : powerResidueShift g hg he σ z s y =
      σ (s + discreteIndex g hg e he y) := by simp [powerResidueShift, hy]

private lemma powerResidueColoring_mul {e h : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h) (z : Fin h)
    {d y : ZMod q} (hd : d ≠ 0) : powerResidueColoring g hg he σ z (d * y) =
      powerResidueShift g hg he σ z (discreteIndex g hg e he d) y := by
  by_cases hy : y = 0 <;> simp [hy, mul_ne_zero hd, discreteIndex_mul g hg e he hd]

/-- Power-residue window criterion: `powerResidueColoring` is `k`-polychromatic iff every cyclic
length-`k` window under every shift `s` meets every colour. -/
theorem isKPolychromatic_powerResidue_iff_window {e h k : ℕ} (he : e ∣ q - 1) (σ : ZMod e → Fin h)
    (z : Fin h) : IsKPolychromatic (k := k) (powerResidueColoring g hg he σ z) ↔
      ∀ (s : ZMod e) (u : ZMod q) (c : Fin h),
        ∃ i : Fin k, powerResidueShift g hg he σ z s (u + (i.1 : ZMod q)) = c := by
  refine ⟨fun hm s u c ↦ ?_, fun hw a d hd c ↦ ?_⟩
  · obtain ⟨d, hd, hds⟩ := discreteIndex_surjective g hg e he s; obtain ⟨i, hi⟩ := hm (d * u) d hd c
    exact ⟨i, by simpa [show d * u + (i.1 : ZMod q) * d = d * (u + (i.1 : ZMod q)) by ring,
      powerResidueColoring_mul g hg he σ z hd, hds] using hi⟩
  · obtain ⟨i, hi⟩ := hw (discreteIndex g hg e he d) (a * d⁻¹) c
    exact ⟨i, by rwa [show a + (i.1 : ZMod q) * d = d * (a * d⁻¹ + (i.1 : ZMod q)) by
      field_simp, powerResidueColoring_mul g hg he σ z hd]⟩

/-- Cyclic-window formulation of `isKPolychromatic_powerResidue_iff_window`. -/
theorem isKPolychromatic_powerResidue_iff_cyclicWindow {e h k : ℕ} (he : e ∣ q - 1)
    (σ : ZMod e → Fin h) (z : Fin h) :
    IsKPolychromatic (k := k) (powerResidueColoring g hg he σ z) ↔ ∀ (s : ZMod e) (u : ZMod q)
      (c : Fin h), ∃ y ∈ cyclicWindow q k u, powerResidueShift g hg he σ z s y = c := by
  simp only [isKPolychromatic_powerResidue_iff_window, mem_cyclicWindow_iff]
  exact ⟨fun hw s u c ↦ let ⟨i, hi⟩ := hw s u c; ⟨_, ⟨i.1, i.2, rfl⟩, hi⟩,
    fun hw s u c ↦ let ⟨_, ⟨i, hk, rfl⟩, hi⟩ := hw s u c; ⟨⟨i, hk⟩, hi⟩⟩

/-- When `e = h ≥ 2` and `σ = zmodToFin`, `k`-polychromaticity reduces to unshifted windows. -/
theorem isKPolychromatic_powerResidue_iff_of_two_le {e k : ℕ} (he : e ∣ q - 1) (he2 : 2 ≤ e)
    (z : Fin e) : IsKPolychromatic (k := k) (powerResidueColoring g hg he (zmodToFin (by omega)) z)
      ↔ ∀ (u : ZMod q) (c : ZMod e), ∃ i : Fin k,
          u + (i.1 : ZMod q) ≠ 0 ∧ discreteIndex g hg e he (u + (i.1 : ZMod q)) = c := by
  have he1 : 1 ≤ e := Nat.le_trans (by decide) he2; have _ : NeZero e := ⟨Nat.ne_of_gt he1⟩
  rw [isKPolychromatic_powerResidue_iff_window]; refine ⟨fun hw u c ↦ ?_, fun hwin s u c ↦ ?_⟩
  · have h1 : (1 : ZMod e) ≠ 0 := by let _ : Fact (1 < e) := ⟨he2⟩; exact one_ne_zero
    obtain ⟨i, hi⟩ := hw ((z.1 : ZMod e) + 1 - c) u (zmodToFin he1 ((z.1 : ZMod e) + 1))
    by_cases hy0 : u + (i.1 : ZMod q) = 0
    · exact absurd (add_left_cancel (a := (z.1 : ZMod e)) (by simpa [hy0, ZMod.natCast_zmod_val]
        using (congrArg (fun x : Fin e ↦ (x.1 : ZMod e)) hi).symm)) h1
    · rw [powerResidueShift_of_ne_zero g hg he _ _ _ hy0] at hi
      exact ⟨i, hy0, by linear_combination zmodToFin_injective he1 hi⟩
  · obtain ⟨i, hy0, hi⟩ := hwin u ((c.1 : ZMod e) - s)
    exact ⟨i, by simp [hy0, hi, zmodToFin, ZMod.val_natCast_of_lt c.2]⟩

/-- Any prime `q ≤ k` makes `powerResidueColoring` with `σ = zmodToFin` `k`-polychromatic. -/
theorem isKPolychromatic_powerResidue_of_le {e k : ℕ} (he : e ∣ q - 1) (hqk : q ≤ k) (z : Fin e) :
    IsKPolychromatic (k := k) (powerResidueColoring g hg he
      (zmodToFin (Nat.pos_of_dvd_of_pos he (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt)))
      z) := by
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [isKPolychromatic_powerResidue_iff_window]; intro s u c
  obtain ⟨c', rfl⟩ := zmodToFin_surjective (one_le_of_dvd_prime_sub_one he) c
  obtain ⟨d, hd, hds⟩ := discreteIndex_surjective g hg e he (c' - s)
  exact ⟨⟨(d - u).val, lt_of_lt_of_le (ZMod.val_lt _) hqk⟩, by simp [hd, hds]⟩

/-- For `e ∣ q - 1`, `(g : ZMod q) ^ ((q - 1) / e)` is a primitive `e`-th root of unity. -/
theorem isPrimitiveRoot_pow_div {e : ℕ} (he : e ∣ q - 1) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsPrimitiveRoot ((g : ZMod q) ^ ((q - 1) / e)) e := by
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff]
  refine ⟨by rw [← pow_mul, Nat.div_mul_cancel he, ← hord, pow_orderOf_eq_one], fun l hl ↦ ?_⟩
  have hdvd : q - 1 ∣ (q - 1) / e * l := by
    nth_rw 1 [← hord]; exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul] at hl; exact hl)
  nth_rw 1 [← Nat.div_mul_cancel he] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.div_pos (Nat.le_of_dvd
    (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt) he) (one_le_of_dvd_prime_sub_one he)) hdvd

/-- Character-power identity: `y ^ ((q - 1) / e) = ω ^ (discreteIndex g hg e he y).val`. -/
theorem pow_div_eq_root_pow {e : ℕ} (he : e ∣ q - 1) {y : ZMod q} (hy : y ≠ 0) :
    y ^ ((q - 1) / e) = ((g : ZMod q) ^ ((q - 1) / e)) ^ (discreteIndex g hg e he y).val := by
  obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
  have hay : (g : ZMod q) ^ a = y := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ha
  rw [← hay, ← pow_mul, mul_comm a, pow_mul, discreteIndex_pow_gen, ZMod.val_natCast]
  nth_rw 1 [show a = a % e + e * (a / e) by rw [add_comm, Nat.div_add_mod]]
  rw [pow_add, pow_mul, (isPrimitiveRoot_pow_div g he hg).pow_eq_one, one_pow, mul_one]

/-- Specialization of `isPrimitiveRoot_pow_div` to `e = 3`. -/
theorem isPrimitiveRoot_pow_div_three (h3 : 3 ∣ q - 1) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsPrimitiveRoot ((g : ZMod q) ^ ((q - 1) / 3)) 3 := isPrimitiveRoot_pow_div g h3 hg
/-- Cubic power identity: `y ^ ((q - 1) / 3) = ω ^ (discreteIndex g hg 3 h3 y).val`. -/
theorem pow_div_three_eq (h3 : 3 ∣ q - 1) {y : ZMod q} (hy : y ≠ 0) :
    y ^ ((q - 1) / 3) = ((g : ZMod q) ^ ((q - 1) / 3)) ^ (discreteIndex g hg 3 h3 y).val :=
  pow_div_eq_root_pow g hg h3 hy
/-- Explicit piecewise formula for the cubic-residue colouring via `y ^ ((q - 1) / 3)`. -/
theorem powerResidueColoring_three_eq_piecewise (h3 : 3 ∣ q - 1) (y : ZMod q) :
    let ω : ZMod q := (g : ZMod q) ^ ((q - 1) / 3)
    powerResidueColoring g hg h3 id 0 y = if y = 0 then 0 else if y ^ ((q - 1) / 3) = 1
      then 0 else if y ^ ((q - 1) / 3) = ω then 1 else 2 := by
  intro ω; by_cases hy : y = 0; · subst hy; simp [powerResidueColoring]
  have hω := isPrimitiveRoot_pow_div_three g h3 hg
  have hω2ω : ω ^ 2 ≠ ω := fun h ↦ absurd (hω.pow_inj (by decide : 2 < 3) (by decide : 1 < 3)
    (by simpa [ω] using h)) (by decide)
  rw [powerResidueColoring_of_ne_zero g hg h3 id 0 hy, id, pow_div_three_eq g hg h3 hy,
    ite_eq_right hy]
  have hlt := ZMod.val_lt (discreteIndex g hg 3 h3 y)
  have hc := (ZMod.natCast_zmod_val (discreteIndex g hg 3 h3 y)).symm
  generalize (discreteIndex g hg 3 h3 y).val = n at hlt hc ⊢
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  exacts [by rw [hc]; simp, by rw [hc]; simp [ω, hω.ne_one (by decide)],
    by rw [hc, ite_eq_right (hω.pow_ne_one_of_pos_of_lt (by decide) (by decide)),
      ite_eq_right hω2ω]; rfl]

/-! ### 2. Cyclic arc palettes -/

/-- Cyclic arc palette `S : ZMod q → Finset (Fin r)`. -/
noncomputable def arcPalette {r s : ℕ} (hr : r ∣ q - 1) (a : (ZMod r)ˣ) (z : ZMod r)
    (y : ZMod q) : Finset (Fin r) :=
  (cyclicArc r s (if y = 0 then z else a.1 * discreteIndex g hg r hr y)).image
    (zmodToFin (Nat.pos_of_dvd_of_pos hr (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt)))
private lemma mem_arcPalette_iff {r s : ℕ} (hr : r ∣ q - 1) (a : (ZMod r)ˣ) (z : ZMod r)
    (y : ZMod q) (c : Fin r) : c ∈ arcPalette (s := s) g hg hr a z y ↔
      (c.1 : ZMod r) ∈ cyclicArc r s (if y = 0 then z else a.1 * discreteIndex g hg r hr y) := by
  have _ : NeZero r := ⟨Nat.ne_of_gt (one_le_of_dvd_prime_sub_one hr)⟩
  rw [arcPalette, Finset.mem_image]
  exact ⟨fun ⟨c', hc', hEq⟩ ↦ by simpa [← hEq, ZMod.natCast_zmod_val] using hc',
    fun hc ↦ ⟨(c.1 : ZMod r), hc, Fin.ext (by simp [ZMod.val_natCast_of_lt c.2])⟩⟩
/-- Every palette `arcPalette ... y` has cardinality `s` when `s ≤ r`. -/
theorem card_arcPalette {r s : ℕ} (hr : r ∣ q - 1) (hsr : s ≤ r) (a : (ZMod r)ˣ) (z : ZMod r)
    (y : ZMod q) : (arcPalette (s := s) g hg hr a z y).card = s := by
  rw [arcPalette, Finset.card_image_of_injective _
    (zmodToFin_injective (one_le_of_dvd_prime_sub_one hr)), card_cyclicArc_of_le hsr]

private lemma mem_cyclicArc_add_iff {r s : ℕ} (t b x : ZMod r) :
    x ∈ cyclicArc r s (t + b) ↔ x ∈ (cyclicArc r s b).image (t + ·) := by
  simp only [mem_cyclicArc_iff, Finset.mem_image]; exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨b + j, ⟨j, hj, rfl⟩,
    by linear_combination h⟩, fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ ⟨j, hj, by linear_combination h⟩⟩
private lemma mem_cyclicArc_flip_iff {r s : ℕ} (hs : 1 ≤ s) (x b : ZMod r) :
    x ∈ cyclicArc r s b ↔ b ∈ cyclicArc r s (x - ((s - 1 : ℕ) : ZMod r)) := by
  simp only [mem_cyclicArc_iff]
  have hsum : ∀ j < s, ((s - 1 - j : ℕ) : ZMod r) + j = ((s - 1 : ℕ) : ZMod r) := fun j hj ↦ by
    rw [← Nat.cast_add, show s - 1 - j + j = s - 1 by omega]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨s - 1 - j, by omega, by linear_combination -h + hsum j hj⟩,
    fun ⟨j, hj, hb⟩ ↦ ⟨s - 1 - j, by omega, by linear_combination -hb + hsum j hj⟩⟩

/-- Cyclic arc palette criterion characterizing `SatisfiesPaletteCond` via `0`-free and
`0`-containing cyclic windows. -/
theorem satisfiesPaletteCond_arcPalette_iff {r s k : ℕ} (hr : r ∣ q - 1) (hs1 : 1 ≤ s)
    (hsr : s < r) (a : (ZMod r)ˣ) (z : ZMod r) :
    SatisfiesPaletteCond (s := s) (k := k) (arcPalette (s := s) g hg hr a z) ↔
      (∀ u : ZMod q, 0 ∉ cyclicWindow q k u → ∀ c₀ : ZMod r, ¬ ((cyclicWindow q k u).image
        (fun y ↦ a.1 * discreteIndex g hg r hr y) ⊆ cyclicArc r s c₀)) ∧
      (∀ u : ZMod q, 0 ∈ cyclicWindow q k u → ∀ t : ZMod r, ¬ ∃ c ∈ cyclicArc r s z,
        ∀ y ∈ (cyclicWindow q k u).erase 0,
          c ∈ (cyclicArc r s (a.1 * discreteIndex g hg r hr y)).image (t + ·)) := by
  have hr1 := one_le_of_dvd_prime_sub_one hr; have _ : NeZero r := ⟨Nat.ne_of_gt hr1⟩
  let ψ : ZMod q → ZMod r := fun y ↦ a.1 * discreteIndex g hg r hr y
  have hmul : ∀ {d y : ZMod q} {c : ZMod r}, d ≠ 0 → (c ∈ cyclicArc r s (if d * y = 0 then z
      else ψ (d * y)) ↔ if y = 0 then c ∈ cyclicArc r s z
        else c ∈ (cyclicArc r s (ψ y)).image (ψ d + ·)) := fun {d y c} hd ↦ by
    by_cases hy : y = 0; · simp [hy]
    dsimp only [ψ]; rw [ite_eq_right (mul_ne_zero hd hy), ite_eq_right hy,
      discreteIndex_mul g hg r hr hd hy, mul_add, mem_cyclicArc_add_iff]
  have hprog : (∀ (c : Fin r) (a' d : ZMod q), d ≠ 0 →
      ¬ ∀ i : Fin k, c ∈ arcPalette (s := s) g hg hr a z (a' + (i.1 : ZMod q) * d)) ↔
      (∀ (t : ZMod r) (u : ZMod q), ¬ ∃ c : ZMod r, ∀ i : Fin k, if u + (i.1 : ZMod q) = 0 then
        c ∈ cyclicArc r s z else c ∈ (cyclicArc r s (ψ (u + (i.1 : ZMod q)))).image (t + ·)) :=
    ⟨fun hstar t u ⟨c, hc⟩ ↦ let ⟨d, hd, hds⟩ := discreteIndex_surjective g hg r hr (a⁻¹.1 * t)
      hstar (zmodToFin hr1 c) (d * u) d hd fun i ↦ by
        rw [show d * u + (i.1 : ZMod q) * d = d * (u + (i.1 : ZMod q)) by ring, mem_arcPalette_iff,
          zmodToFin_val, ZMod.natCast_zmod_val, hmul hd]; simpa [ψ, hds, ← mul_assoc] using hc i,
     fun hwin c a' d hd hmem ↦ hwin (ψ d) (a' * d⁻¹) ⟨(c.1 : ZMod r), fun i ↦ (hmul hd).mp (by
       simpa [show a' + (i.1 : ZMod q) * d = d * (a' * d⁻¹ + (i.1 : ZMod q)) by field_simp]
         using (mem_arcPalette_iff g hg hr a z _ c).mp (hmem i))⟩⟩
  rw [satisfiesPaletteCond_iff, and_iff_right (card_arcPalette g hg hr (le_of_lt hsr) a z), hprog]
  refine ⟨fun hwin ↦ ⟨fun u hu0 c₀ hsub ↦ hwin 0 u ⟨c₀ + ((s - 1 : ℕ) : ZMod r), fun i ↦ by
    have hmW : u + (i.1 : ZMod q) ∈ cyclicWindow q k u := mem_cyclicWindow_iff.mpr ⟨i.1, i.2, rfl⟩
    rw [ite_eq_right (fun h : u + (i.1 : ZMod q) = 0 ↦ hu0 (h ▸ hmW)), ← mem_cyclicArc_add_iff,
      zero_add, mem_cyclicArc_flip_iff hs1]; simpa using hsub (Finset.mem_image_of_mem ψ hmW)⟩,
    fun u _ t ⟨c, hc0, hc⟩ ↦ hwin t u ⟨c, fun i ↦ ?_⟩⟩, fun ⟨hno, hyes⟩ t u ⟨c, hc⟩ ↦ ?_⟩
  · split_ifs with hy0
    exacts [hc0, hc _ (Finset.mem_erase.mpr ⟨hy0, mem_cyclicWindow_iff.mpr ⟨i.1, i.2, rfl⟩⟩)]
  · by_cases hu0 : 0 ∈ cyclicWindow q k u
    · obtain ⟨i₀, hi₀k, hi₀⟩ := mem_cyclicWindow_iff.mp hu0
      refine hyes u hu0 t ⟨c, by simpa [hi₀] using hc ⟨i₀, hi₀k⟩, fun y hy ↦ by
        obtain ⟨hy0, ⟨i, hik, rfl⟩⟩ := by simpa [Finset.mem_erase, mem_cyclicWindow_iff] using hy
        simpa [hy0] using hc ⟨i, hik⟩⟩
    · refine hno u hu0 (c - t - ((s - 1 : ℕ) : ZMod r)) fun b hb ↦ ?_
      obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i, hik, rfl⟩ := mem_cyclicWindow_iff.mp hyW; have hci := hc ⟨i, hik⟩
      rw [ite_eq_right (fun h : u + (i : ZMod q) = 0 ↦ hu0 (h ▸ hyW)), ← mem_cyclicArc_add_iff,
        mem_cyclicArc_flip_iff hs1, show c - ((s - 1 : ℕ) : ZMod r) =
          t + (c - t - ((s - 1 : ℕ) : ZMod r)) by ring, mem_cyclicArc_add_iff] at hci
      simpa using hci

/-- Lower bound `q * (Nat.vanDerWaerden s k - 1) < Nat.vanDerWaerden r k` from the cyclic arc
palette conditions. -/
theorem lt_vanDerWaerden_of_arcPalette {r s k : ℕ} (hr : r ∣ q - 1) (hs1 : 1 ≤ s) (hsr : s < r)
    (hk : 1 ≤ k) (a : (ZMod r)ˣ) (z : ZMod r)
    (h1 : ∀ u : ZMod q, 0 ∉ cyclicWindow q k u → ∀ c₀ : ZMod r,
      ¬ ((cyclicWindow q k u).image (fun y ↦ a.1 * discreteIndex g hg r hr y) ⊆ cyclicArc r s c₀))
    (h2 : ∀ u : ZMod q, 0 ∈ cyclicWindow q k u → ∀ t : ZMod r, ¬ ∃ c ∈ cyclicArc r s z,
      ∀ y ∈ (cyclicWindow q k u).erase 0,
        c ∈ (cyclicArc r s (a.1 * discreteIndex g hg r hr y)).image (t + ·)) :
    q * (Nat.vanDerWaerden s k - 1) < Nat.vanDerWaerden r k :=
  lt_vanDerWaerden_of_palette (Fact.out : q.Prime).one_le hk hs1
    ((satisfiesPaletteCond_arcPalette_iff g hg hr hs1 hsr a z).mpr ⟨h1, h2⟩)

/-- Specialization `s = r - 1` of `arcPalette` reduces `SatisfiesPaletteCond` to
`IsKPolychromatic` of the plain `e = h = r` power-residue colouring. -/
theorem satisfiesPaletteCond_arcPalette_pred_iff {r k : ℕ} (hr : r ∣ q - 1) (hr2 : 2 ≤ r)
    (a : (ZMod r)ˣ) (z : ZMod r) :
    SatisfiesPaletteCond (s := r - 1) (k := k) (arcPalette (s := r - 1) g hg hr a z) ↔
      IsKPolychromatic (k := k) (powerResidueColoring g hg hr (zmodToFin (by omega))
        (zmodToFin (by omega) ((a⁻¹ : (ZMod r)ˣ).1 * z))) := by
  have hr1 : 1 ≤ r := Nat.le_trans (by decide) hr2; have _ : NeZero r := ⟨Nat.ne_of_gt hr1⟩
  have harc : ∀ b : ZMod r, cyclicArc r (r - 1) b = Finset.univ.erase (b - 1) := fun b ↦
    Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr ⟨by
      rintro rfl; obtain ⟨j, hj, hbj⟩ := mem_cyclicArc_iff.mp hx
      have hv := congrArg ZMod.val (show (j : ZMod r) = ((r - 1 : ℕ) : ZMod r) by
        rw [Nat.cast_sub hr1, Nat.cast_one, ZMod.natCast_self]; linear_combination hbj)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega,
      Finset.mem_univ _⟩) (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, card_cyclicArc_of_le (by omega)])
  let e : Fin r ≃ Fin r := ⟨fun c ↦ zmodToFin hr1 (a.1 * (c.1 : ZMod r) - 1),
    fun c ↦ zmodToFin hr1 ((a⁻¹ : (ZMod r)ˣ).1 * ((c.1 : ZMod r) + 1)),
    fun c ↦ Fin.ext (by simp [← mul_assoc, ZMod.val_natCast_of_lt c.2]),
    fun c ↦ Fin.ext (by simp [← mul_assoc, ZMod.val_natCast_of_lt c.2])⟩
  let m₀ := powerResidueColoring g hg hr (zmodToFin hr1) (zmodToFin hr1 ((a⁻¹ : (ZMod r)ˣ).1 * z))
  let m : ZMod q → Fin r := e ∘ m₀
  have hS : ∀ y : ZMod q, arcPalette (s := r - 1) g hg hr a z y = Finset.univ.erase (m y) := by
    intro y; ext c
    have hmy : m y = zmodToFin hr1 ((if y = 0 then z else a.1 * discreteIndex g hg r hr y) - 1) :=
      by by_cases hy : y = 0 <;> dsimp [m, m₀, e] <;> [simp [hy, ← mul_assoc]; simp [hy]]
    rw [mem_arcPalette_iff, harc, hmy]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, not_iff_not]
    exact ⟨fun hc ↦ Fin.ext (by rw [← hc]; simp [ZMod.val_natCast_of_lt c.2]), fun hc ↦ by
      simpa [ZMod.natCast_zmod_val] using congrArg (fun t : Fin r ↦ (t.1 : ZMod r)) hc⟩
  rw [satisfiesPaletteCond_iff]; refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hm0 ↦ ⟨card_arcPalette g hg hr
    (by omega) a z, fun c a' d hd hmem ↦ ?_⟩⟩
  · change IsKPolychromatic (k := k) m₀
    rw [show m₀ = e.symm ∘ m from funext fun y ↦ (e.symm_apply_apply _).symm]
    refine IsKPolychromatic.comp_equiv e.symm fun a' d hd c ↦ ?_
    have h := hp c a' d hd; push Not at h
    exact let ⟨i, hi⟩ := h; ⟨i, Eq.symm (by simpa [hS] using hi)⟩
  · obtain ⟨i, hi⟩ := (hm0.comp_equiv e) a' d hd c
    exact (Finset.mem_erase.mp (hS _ ▸ hmem i)).1 hi.symm

/-- At `z = 0` and `s = r - 1`, `SatisfiesPaletteCond` matches the `0`-at-`0` colouring. -/
theorem satisfiesPaletteCond_arcPalette_pred_zero_iff {r k : ℕ} (hr : r ∣ q - 1) (hr2 : 2 ≤ r)
    (a : (ZMod r)ˣ) :
    SatisfiesPaletteCond (s := r - 1) (k := k) (arcPalette (s := r - 1) g hg hr a 0) ↔
      IsKPolychromatic (k := k)
        (powerResidueColoring g hg hr (zmodToFin (by omega)) ⟨0, by omega⟩) := by
  simpa [zmodToFin] using satisfiesPaletteCond_arcPalette_pred_iff (k := k) g hg hr hr2 a 0

end

/-- Computable index modulo `e` scanning `Fin (q - 1)` for powers of `g : ZMod q`. -/
def finIndexMod (q : ℕ) (g : ZMod q) (e : ℕ) [NeZero e] (y : ZMod q) : Fin e :=
  match (List.finRange (q - 1)).find? (fun a : Fin (q - 1) ↦ g ^ a.1 = y) with
  | some a => ⟨a.1 % e, Nat.mod_lt a.1 (NeZero.pos e)⟩ | none => 0

theorem finIndexMod_eq_discreteIndex {q e : ℕ} [Fact q.Prime] [NeZero e] {g : (ZMod q)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (he : e ∣ q - 1) {y : ZMod q} (hy : y ≠ 0) :
    ((finIndexMod q (g : ZMod q) e y).1 : ZMod e) = discreteIndex g hg e he y := by
  have hq : q.Prime := Fact.out; dsimp [finIndexMod]
  cases hf : (List.finRange (q - 1)).find? (fun a : Fin (q - 1) ↦ (g : ZMod q) ^ a.1 = y) with
  | some a => rw [← (by simpa using List.find?_some hf : (g : ZMod q) ^ a.1 = y),
      discreteIndex_pow_gen, ZMod.natCast_mod]
  | none =>
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
    have hpow : (g : ZMod q) ^ (n % (q - 1)) = y := by
      dsimp only at hn; rw [← pow_mod_orderOf, orderOf_eq_card_of_forall_mem_zpowers hg,
        Nat.card_eq_fintype_card, ZMod.card_units] at hn
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hn
    exact absurd (List.find?_eq_none.mp hf ⟨n % (q - 1),
      Nat.mod_lt n (Nat.sub_pos_of_lt hq.one_lt)⟩ (List.mem_finRange _)) (by simp [hpow])

end Papers.arxiv_2610_32000
end

/-! ### 3. Small-modulus kernel certificates (`q ≤ 229`) and pigeonhole blocks -/

public section

namespace Papers.arxiv_2610_32000

private def checkRangeBool (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo => if hi ≤ lo then true
    else checkRangeBool f hi d lo && checkRangeBool f hi d (lo + 2 ^ d)
private def colorMask (q exp target : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if 0 < lo && lo < q && (lo ^ exp) % q == target then 1 <<< lo else 0
  | d + 1, lo => if q ≤ lo then 0
    else colorMask q exp target d lo ||| colorMask q exp target d (lo + 2 ^ d)
private def orShifts (d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc | k + 1, acc => orShifts d k (acc ||| (d >>> k))
private def checkAllColors (q exp w depth k fullQ : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => let mc := colorMask q exp ((w ^ c) % q) depth 0
    ((orShifts (mc ||| (mc <<< q)) k 0 &&& fullQ) == fullQ) &&
      checkAllColors q exp w depth k fullQ c

/-- Bit-packed kernel checker verifying `g` is a primitive root mod `q` and every cyclic
length-`k` window covers all `e` power-residue classes (`q ≤ 2 ^ depth`, `k ≤ q`). -/
def checkPRWindowBool (q depth e g k : ℕ) : Bool :=
  let g0 := g % q; let exp := (q - 1) / e; let w := (g0 ^ exp) % q
  1 < q && q ≤ 2 ^ depth && k ≤ q && 0 < g0 &&
    checkRangeBool (fun i ↦ i == 0 || (q - 1) % i != 0 || (g0 ^ i) % q != 1) (q - 1) depth 1 &&
    checkAllColors q exp w depth k (2 ^ q - 1) e

private lemma checkRangeBool_spec (f : ℕ → Bool) (hi : ℕ) :
    ∀ d lo, checkRangeBool f hi d lo = true → ∀ i, lo ≤ i → i < min hi (lo + 2 ^ d) → f i = true
  | 0, lo, hf, i, hlo, hlt => by
    obtain rfl : i = lo := by omega
    dsimp [checkRangeBool] at hf; split_ifs at hf; exacts [hf, by omega]
  | d + 1, lo, hf, i, hlo, hlt => by
    simp only [checkRangeBool] at hf; split_ifs at hf; · omega
    simp only [Bool.and_eq_true] at hf; rcases lt_or_ge i (lo + 2 ^ d) with h1 | h2
    exacts [checkRangeBool_spec f hi d lo hf.1 i hlo (by omega),
      checkRangeBool_spec f hi d (lo + 2 ^ d) hf.2 i h2 (by rw [Nat.pow_succ] at hlt; omega)]
private lemma testBit_one_shiftLeft {a b : ℕ} (h : (1 <<< a).testBit b = true) : b = a := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h; by_contra hne
  exact Bool.false_ne_true ((by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt
    (Nat.one_lt_pow (by omega) (by decide))]; simp : Nat.testBit 1 (b - a) = false) ▸ h.2)
private lemma testBit_colorMask (q exp target : ℕ) : ∀ d lo y,
    (colorMask q exp target d lo).testBit y = true → 0 < y ∧ y < q ∧ (y ^ exp) % q = target
  | 0, lo, y, h => by
    dsimp [colorMask] at h; split_ifs at h with hc
    exacts [by obtain rfl := testBit_one_shiftLeft h; simpa [and_assoc] using hc, by simp at h]
  | d + 1, lo, y, h => by
    dsimp [colorMask] at h; split_ifs at h; · simp at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (testBit_colorMask q exp target d lo y) (testBit_colorMask q exp target d _ y)
private lemma testBit_orShifts (dc : ℕ) : ∀ k acc u, (orShifts dc k acc).testBit u = true →
    acc.testBit u = true ∨ ∃ j < k, dc.testBit (u + j) = true
  | 0, _, _, h => Or.inl h
  | k + 1, acc, u, h => (testBit_orShifts dc k (acc ||| (dc >>> k)) u h).elim (fun ha ↦ by
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at ha
      exact ha.elim Or.inl fun hk ↦ Or.inr ⟨k, Nat.lt_succ_self k, by simpa [add_comm] using hk⟩)
      fun ⟨j, hj, hb⟩ ↦ Or.inr ⟨j, Nat.lt_succ_of_lt hj, hb⟩
private lemma testBit_or_shiftLeft_mod {q exp target depth k u j : ℕ} (hkq : k ≤ q) (huq : u < q)
    (hjk : j < k) (h : ((colorMask q exp target depth 0) |||
      ((colorMask q exp target depth 0) <<< q)).testBit (u + j) = true) :
    (colorMask q exp target depth 0).testBit ((u + j) % q) = true := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h; rcases lt_or_ge (u + j) q with hsm | hlg
  · rw [Nat.mod_eq_of_lt hsm]; exact h.elim id fun h2 ↦ by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2; omega
  · rw [Nat.mod_eq_sub_mod hlg, Nat.mod_eq_of_lt (by omega)]; exact h.elim
      (fun h1 ↦ by obtain ⟨_, _, _⟩ := testBit_colorMask q exp target depth 0 _ h1; omega)
      (fun h2 ↦ by rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h2; exact h2.2)
private lemma checkAllColors_spec (q exp w depth k fullQ : ℕ) :
    ∀ e, checkAllColors q exp w depth k fullQ e = true → ∀ c < e,
      let mc := colorMask q exp ((w ^ c) % q) depth 0
      (orShifts (mc ||| (mc <<< q)) k 0 &&& fullQ) = fullQ
  | 0, _, _, hc => by omega
  | e + 1, h, c, hc => by
    simp only [checkAllColors, Bool.and_eq_true, beq_iff_eq] at h
    exact (Nat.lt_succ_iff_lt_or_eq.mp hc).elim
      (checkAllColors_spec q exp w depth k fullQ e h.2 c) (fun hEq ↦ hEq ▸ h.1)

private lemma primRoot_of_checkRange {q depth gNat : ℕ} [Fact q.Prime] (hq1 : 1 < q)
    (hq_pow : q ≤ 2 ^ depth) (hg0 : ((gNat % q : ℕ) : ZMod q) ≠ 0)
    (hprim : checkRangeBool (fun i ↦ i == 0 || (q - 1) % i != 0 || ((gNat % q) ^ i) % q != 1)
      (q - 1) depth 1 = true) :
    ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers (Units.mk0 ((gNat % q : ℕ) : ZMod q) hg0) := by
  let g : (ZMod q)ˣ := Units.mk0 ((gNat % q : ℕ) : ZMod q) hg0; have hq : q.Prime := Fact.out
  have hord_eq : orderOf g = q - 1 := le_antisymm
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (ZMod.orderOf_units_dvd_card_sub_one g))
    (Nat.not_lt.mp fun hlt ↦ by
      have hbad := checkRangeBool_spec _ (q - 1) depth 1 hprim (orderOf g) (orderOf_pos g)
        (lt_min hlt (lt_of_lt_of_le hlt (by omega)))
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hbad
      have hv := congrArg ZMod.val (show (((gNat % q) ^ orderOf g % q : ℕ) : ZMod q) = 1 by
        rw [ZMod.natCast_mod, Nat.cast_pow]; change (g : ZMod q) ^ orderOf g = 1
        rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one])
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos), ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt hq1] at hv
      rcases hbad with (h0 | hmod) | hneq; exacts [(orderOf_pos g).ne' h0,
        hmod (Nat.mod_eq_zero_of_dvd (ZMod.orderOf_units_dvd_card_sub_one g)), hneq hv])
  exact fun x ↦ (Subgroup.eq_top_of_card_eq (Subgroup.zpowers g) (by
    rw [Nat.card_zpowers, hord_eq, Nat.card_eq_fintype_card, ZMod.card_units])).symm ▸ trivial

/-- Bridge from `checkPRWindowBool` to `IsKPolychromatic`. -/
theorem exists_isKPolychromatic_of_decidableWindow (q depth e gNat k : ℕ) [Fact q.Prime]
    (he : e ∣ q - 1) (he2 : 2 ≤ e) (hcheck : checkPRWindowBool q depth e gNat k = true) :
    ∃ (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g), IsKPolychromatic (k := k)
        (powerResidueColoring g hg he (zmodToFin (by omega)) ⟨0, by omega⟩) := by
  have hq : q.Prime := Fact.out; have hq0 : 0 < q := hq.pos
  simp only [checkPRWindowBool, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hq1, hq_pow⟩, hkq⟩, _⟩, hprim⟩, hcols⟩
  have hg0 : ((gNat % q : ℕ) : ZMod q) ≠ 0 := fun h0 ↦ absurd (congrArg ZMod.val h0) (by
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt gNat hq0), ZMod.val_zero]; omega)
  let g : (ZMod q)ˣ := Units.mk0 ((gNat % q : ℕ) : ZMod q) hg0
  have hg_gen := primRoot_of_checkRange hq1 hq_pow hg0 hprim; refine ⟨g, hg_gen, ?_⟩
  rw [isKPolychromatic_powerResidue_iff_of_two_le g hg_gen he he2]; intro u c
  have _ : NeZero e := ⟨by omega⟩; have hu_lt := ZMod.val_lt u; have hc_lt := ZMod.val_lt c
  let exp := (q - 1) / e; let w := ((gNat % q) ^ exp) % q
  let mc := colorMask q exp ((w ^ c.val) % q) depth 0
  have hbit_and : ((orShifts (mc ||| (mc <<< q)) k 0) &&& (2 ^ q - 1)).testBit u.val = true := by
    rw [checkAllColors_spec q exp w depth k (2 ^ q - 1) e hcols c.val hc_lt,
      Nat.testBit_two_pow_sub_one]; simp [hu_lt]
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit_and
  rcases testBit_orShifts _ k 0 u.val hbit_and.1 with h0 | ⟨j, hjk, hbit_dc⟩; · simp at h0
  set y := (u.val + j) % q
  obtain ⟨hy0, _, hpow_nat⟩ := testBit_colorMask q exp ((w ^ c.val) % q) depth 0 y
    (testBit_or_shiftLeft_mod hkq hu_lt hjk hbit_dc)
  have hy_zmod : u + (j : ZMod q) = (y : ZMod q) := by
    rw [← ZMod.natCast_zmod_val u, ← Nat.cast_add, ZMod.natCast_mod]
  have hy_ne : u + (j : ZMod q) ≠ 0 := fun h0 ↦ absurd (congrArg ZMod.val (hy_zmod ▸ h0)) (by
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq0), ZMod.val_zero]; omega)
  have hpow_zmod : (u + (j : ZMod q)) ^ exp = ((g : ZMod q) ^ exp) ^ c.val := by
    have hcast := congrArg ((↑) : ℕ → ZMod q) hpow_nat
    rw [ZMod.natCast_mod, Nat.cast_pow, ← hy_zmod] at hcast; dsimp only [w] at hcast
    rwa [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow] at hcast
  exact ⟨⟨j, hjk⟩, hy_ne, ZMod.val_injective e ((isPrimitiveRoot_pow_div g he hg_gen).pow_inj
    (ZMod.val_lt _) hc_lt ((pow_div_eq_root_pow g hg_gen he hy_ne).symm.trans hpow_zmod))⟩

/-! #### Kernel-verified blocks (`q ≤ 229`) and pigeonhole certificates -/

private lemma mk_pr_cert (q depth e g k : ℕ) (hq : q.Prime := by norm_num)
    (he : e ∣ q - 1 := by decide) (he2 : 2 ≤ e := by decide)
    (hc : checkPRWindowBool q depth e g k = true := by decide) :
    have _ : Fact q.Prime := ⟨hq⟩
    ∃ (g₀ : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g₀), IsKPolychromatic (k := k)
      (powerResidueColoring g₀ hg he (zmodToFin (by omega)) ⟨0, by omega⟩) :=
  let _ : Fact q.Prime := ⟨hq⟩; exists_isKPolychromatic_of_decidableWindow q depth e g k he he2 hc

/-- Cubic (`h = 3`) polychromatic block at `q = 97`, `k = 9`. -/
theorem exists_isKPolychromatic_cubic_97_9 : have _ : Fact (Nat.Prime 97) := ⟨by norm_num⟩
    ∃ g : (ZMod 97)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 9)
      (powerResidueColoring g hg (by decide : 3 ∣ 97 - 1) id 0) := mk_pr_cert 97 7 3 5 9
/-- Cubic (`h = 3`) polychromatic block at `q = 97`, `k = 10`. -/
theorem exists_isKPolychromatic_cubic_97_10 : have _ : Fact (Nat.Prime 97) := ⟨by norm_num⟩
    ∃ g : (ZMod 97)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 10)
      (powerResidueColoring g hg (by decide : 3 ∣ 97 - 1) id 0) :=
  let ⟨g, hg, hm⟩ := exists_isKPolychromatic_cubic_97_9; ⟨g, hg, hm.mono_k (by decide)⟩
/-- Quartic (`h = 4`) polychromatic block at `q = 13`, `k = 9`. -/
theorem exists_isKPolychromatic_quartic_13_9 : have _ : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    ∃ g : (ZMod 13)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 9)
      (powerResidueColoring g hg (by decide : 4 ∣ 13 - 1) id 0) := mk_pr_cert 13 4 4 2 9
/-- Quartic (`h = 4`) polychromatic block at `q = 29`, `k = 10`. -/
theorem exists_isKPolychromatic_quartic_29_10 : have _ : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    ∃ g : (ZMod 29)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 10)
      (powerResidueColoring g hg (by decide : 4 ∣ 29 - 1) id 0) := mk_pr_cert 29 5 4 2 10
/-- Quartic (`h = 4`) polychromatic block at `q = 61`, `k = 11`. -/
theorem exists_isKPolychromatic_quartic_61_11 : have _ : Fact (Nat.Prime 61) := ⟨by norm_num⟩
    ∃ g : (ZMod 61)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 11)
      (powerResidueColoring g hg (by decide : 4 ∣ 61 - 1) id 0) := mk_pr_cert 61 6 4 2 11
/-- Quartic (`h = 4`) polychromatic block at `q = 229`, `k = 14`. -/
theorem exists_isKPolychromatic_quartic_229_14 : have _ : Fact (Nat.Prime 229) := ⟨by norm_num⟩
    ∃ g : (ZMod 229)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 14)
      (powerResidueColoring g hg (by decide : 4 ∣ 229 - 1) id 0) := mk_pr_cert 229 8 4 6 14
/-- Quintic (`h = 5`) polychromatic block at `q = 11`, `k = 10`. -/
theorem exists_isKPolychromatic_quintic_11_10 : have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∃ g : (ZMod 11)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 10)
      (powerResidueColoring g hg (by decide : 5 ∣ 11 - 1) id 0) := mk_pr_cert 11 4 5 2 10
/-- Quintic (`h = 5`) polychromatic block at `q = 61`, `k = 16`. -/
theorem exists_isKPolychromatic_quintic_61_16 : have _ : Fact (Nat.Prime 61) := ⟨by norm_num⟩
    ∃ g : (ZMod 61)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 16)
      (powerResidueColoring g hg (by decide : 5 ∣ 61 - 1) id 0) := mk_pr_cert 61 6 5 2 16
/-- Quintic (`h = 5`) polychromatic block at `q = 211`, `k = 18`. -/
theorem exists_isKPolychromatic_quintic_211_18 : have _ : Fact (Nat.Prime 211) := ⟨by norm_num⟩
    ∃ g : (ZMod 211)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 18)
      (powerResidueColoring g hg (by decide : 5 ∣ 211 - 1) id 0) := mk_pr_cert 211 8 5 2 18
/-- Sextic (`h = 6`) polychromatic block at `q = 7`, `k = 9`. -/
theorem exists_isKPolychromatic_sextic_7_9 : have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    ∃ g : (ZMod 7)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 9)
      (powerResidueColoring g hg (by decide : 6 ∣ 7 - 1) id 0) :=
  let ⟨g, hg, hm⟩ := mk_pr_cert 7 3 6 3 7; ⟨g, hg, hm.mono_k (by decide)⟩
/-- Sextic (`h = 6`) polychromatic block at `q = 13`, `k = 12`. -/
theorem exists_isKPolychromatic_sextic_13_12 : have _ : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    ∃ g : (ZMod 13)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 12)
      (powerResidueColoring g hg (by decide : 6 ∣ 13 - 1) id 0) := mk_pr_cert 13 4 6 2 12
/-- Sextic (`h = 6`) polychromatic block at `q = 19`, `k = 14`. -/
theorem exists_isKPolychromatic_sextic_19_14 : have _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    ∃ g : (ZMod 19)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 14)
      (powerResidueColoring g hg (by decide : 6 ∣ 19 - 1) id 0) := mk_pr_cert 19 5 6 2 14
/-- Sextic (`h = 6`) polychromatic block at `q = 43`, `k = 16`. -/
theorem exists_isKPolychromatic_sextic_43_16 : have _ : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    ∃ g : (ZMod 43)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 16)
      (powerResidueColoring g hg (by decide : 6 ∣ 43 - 1) id 0) := mk_pr_cert 43 6 6 3 16
/-- Sextic (`h = 6`) polychromatic block at `q = 67`, `k = 19`. -/
theorem exists_isKPolychromatic_sextic_67_19 : have _ : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ g : (ZMod 67)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 19)
      (powerResidueColoring g hg (by decide : 6 ∣ 67 - 1) id 0) := mk_pr_cert 67 7 6 2 19
/-- Sextic (`h = 6`) polychromatic block at `q = 151`, `k = 21`. -/
theorem exists_isKPolychromatic_sextic_151_21 : have _ : Fact (Nat.Prime 151) := ⟨by norm_num⟩
    ∃ g : (ZMod 151)ˣ, ∃ hg : ∀ x, x ∈ Subgroup.zpowers g, IsKPolychromatic (k := 21)
      (powerResidueColoring g hg (by decide : 6 ∣ 151 - 1) id 0) := mk_pr_cert 151 8 6 6 21

/-- Pigeonhole block (`h = 5`, `q = 7`, `k = 9`). -/
theorem isKPolychromatic_pigeonhole_5_7_9 :
    IsKPolychromatic (k := 9) (fun x : ZMod 7 ↦ (⟨x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) :=
  isKPolychromatic_mod_of_lt (by norm_num) (by decide) (by decide) (by decide)
/-- Pigeonhole block (`h = 5`, `q = 13`, `k = 12`). -/
theorem isKPolychromatic_pigeonhole_5_13_12 : IsKPolychromatic (k := 12)
    (fun x : ZMod 13 ↦ (⟨x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) :=
  isKPolychromatic_mod_of_lt (by norm_num) (by decide) (by decide) (by decide)
/-- Pigeonhole block (`h = 5`, `q = 17`, `k = 15`). -/
theorem isKPolychromatic_pigeonhole_5_17_15 : IsKPolychromatic (k := 15)
    (fun x : ZMod 17 ↦ (⟨x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) :=
  isKPolychromatic_mod_of_lt (by norm_num) (by decide) (by decide) (by decide)
/-- Pigeonhole block (`h = 6`, `q = 11`, `k = 11`). -/
theorem isKPolychromatic_pigeonhole_6_11_11 : IsKPolychromatic (k := 11)
    (fun x : ZMod 11 ↦ (⟨x.val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)) :=
  isKPolychromatic_mod_of_lt (by norm_num) (by decide) (by decide) (by decide)

/-! ### 4. Conditional table recurrences and concrete combined lower bounds -/

private lemma lt_vdw_pred_step {q r k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hr : 1 ≤ r)
    {m : ZMod q → Fin r} (hm : IsKPolychromatic (k := k) m)
    (hn : n < Nat.vanDerWaerden (r - 1) k) : q * n < Nat.vanDerWaerden r k :=
  lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.le_pred_of_lt hn))
    (lt_vanDerWaerden_pred_of_isKPolychromatic hq hk hr hm)
/-- General block blow-up step from a `k`-polychromatic `h`-colouring of `ZMod q`. -/
theorem lt_vanDerWaerden_block_step {q r h k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hhr : h ≤ r) {m : ZMod q → Fin h} (hm : IsKPolychromatic (k := k) m)
    (hn : n < Nat.vanDerWaerden (r - ceilDiv r h) k) : q * n < Nat.vanDerWaerden r k :=
  lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.le_pred_of_lt hn))
    (lt_vanDerWaerden_of_isKPolychromatic hq hk hh hhr hm)
/-- General palette blow-up step from `SatisfiesPaletteCond` of size `s`. -/
theorem lt_vanDerWaerden_palette_step {q r s k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : 1 ≤ s)
    {S : ZMod q → Finset (Fin r)} (hS : SatisfiesPaletteCond (s := s) (k := k) S)
    (hn : n < Nat.vanDerWaerden s k) : q * n < Nat.vanDerWaerden r k :=
  lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.le_pred_of_lt hn))
    (lt_vanDerWaerden_of_palette hq hk hs hS)
/-- Three-colour (`r = 3`, `h = 3`) recurrence: `q * n < Nat.vanDerWaerden 3 k`. -/
theorem lt_vanDerWaerden_three_of_cubic {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {m : ZMod q → Fin 3} (hm : IsKPolychromatic (k := k) m) (hn : n < Nat.vanDerWaerden 2 k) :
    q * n < Nat.vanDerWaerden 3 k := lt_vdw_pred_step hq hk (by decide) hm hn
/-- Four-colour (`r = 4`, `h = 4`) recurrence: `q * n < Nat.vanDerWaerden 4 k`. -/
theorem lt_vanDerWaerden_four_of_quartic {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {m : ZMod q → Fin 4} (hm : IsKPolychromatic (k := k) m) (hn : n < Nat.vanDerWaerden 3 k) :
    q * n < Nat.vanDerWaerden 4 k := lt_vdw_pred_step hq hk (by decide) hm hn
/-- Five-colour (`r = 5`, `h = 5`) recurrence: `q * n < Nat.vanDerWaerden 5 k`. -/
theorem lt_vanDerWaerden_five_of_quintic {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {m : ZMod q → Fin 5} (hm : IsKPolychromatic (k := k) m) (hn : n < Nat.vanDerWaerden 4 k) :
    q * n < Nat.vanDerWaerden 5 k := lt_vdw_pred_step hq hk (by decide) hm hn
/-- Five-colour `(5, 3)` arc recurrence (`k = 12..15`): `q * n < Nat.vanDerWaerden 5 k`. -/
theorem lt_vanDerWaerden_five_of_arc {q k n : ℕ} [Fact q.Prime] (g : (ZMod q)ˣ)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hr : 5 ∣ q - 1) (hk : 1 ≤ k) (a : (ZMod 5)ˣ) (z : ZMod 5)
    (h1 : ∀ u : ZMod q, 0 ∉ cyclicWindow q k u → ∀ c₀ : ZMod 5,
      ¬ ((cyclicWindow q k u).image (fun y ↦ a.1 * discreteIndex g hg 5 hr y) ⊆ cyclicArc 5 3 c₀))
    (h2 : ∀ u : ZMod q, 0 ∈ cyclicWindow q k u → ∀ t : ZMod 5, ¬ ∃ c ∈ cyclicArc 5 3 z,
      ∀ y ∈ (cyclicWindow q k u).erase 0,
        c ∈ (cyclicArc 5 3 (a.1 * discreteIndex g hg 5 hr y)).image (t + ·))
    (hn : n < Nat.vanDerWaerden 3 k) : q * n < Nat.vanDerWaerden 5 k :=
  lt_vanDerWaerden_palette_step (Fact.out : q.Prime).one_le hk (by decide)
    ((satisfiesPaletteCond_arcPalette_iff g hg hr (by decide) (by decide) a z).mpr ⟨h1, h2⟩) hn
/-- Six-colour (`r = 6`, `h = 6`) recurrence: `q * n < Nat.vanDerWaerden 6 k`. -/
theorem lt_vanDerWaerden_six_of_sextic {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {m : ZMod q → Fin 6} (hm : IsKPolychromatic (k := k) m) (hn : n < Nat.vanDerWaerden 5 k) :
    q * n < Nat.vanDerWaerden 6 k := lt_vdw_pred_step hq hk (by decide) hm hn
/-- Concrete bound at `(3, 9)` from `q = 97`: `97 * n < Nat.vanDerWaerden 3 9`. -/
theorem lt_vanDerWaerden_three_nine {n : ℕ} (hn : n < Nat.vanDerWaerden 2 9) :
    97 * n < Nat.vanDerWaerden 3 9 := let ⟨_, _, hm⟩ := exists_isKPolychromatic_cubic_97_9
  lt_vanDerWaerden_three_of_cubic (by decide) (by decide) hm hn
/-- Concrete bound at `(3, 10)` from `q = 97`: `97 * n < Nat.vanDerWaerden 3 10`. -/
theorem lt_vanDerWaerden_three_ten {n : ℕ} (hn : n < Nat.vanDerWaerden 2 10) :
    97 * n < Nat.vanDerWaerden 3 10 := let ⟨_, _, hm⟩ := exists_isKPolychromatic_cubic_97_10
  lt_vanDerWaerden_three_of_cubic (by decide) (by decide) hm hn
/-- Concrete bound at `(4, 11)` from `q = 61`: `61 * n < Nat.vanDerWaerden 4 11`. -/
theorem lt_vanDerWaerden_four_eleven {n : ℕ} (hn : n < Nat.vanDerWaerden 3 11) :
    61 * n < Nat.vanDerWaerden 4 11 := let ⟨_, _, hm⟩ := exists_isKPolychromatic_quartic_61_11
  lt_vanDerWaerden_four_of_quartic (by decide) (by decide) hm hn
/-- Combined `(4, 11)` bound from a `k = 11` cubic block and `n₂ < Nat.vanDerWaerden 2 11`. -/
theorem lt_vanDerWaerden_four_eleven_of_cubic {q₃ n₂ : ℕ} (hq₃ : 1 ≤ q₃)
    {m₃ : ZMod q₃ → Fin 3} (hm₃ : IsKPolychromatic (k := 11) m₃)
    (hn₂ : n₂ < Nat.vanDerWaerden 2 11) : 61 * (q₃ * n₂) < Nat.vanDerWaerden 4 11 :=
  lt_vanDerWaerden_four_eleven (lt_vanDerWaerden_three_of_cubic hq₃ (by decide) hm₃ hn₂)
/-- Concrete bound at `(5, 9)` from `q = 7`: `7 * n < Nat.vanDerWaerden 5 9`. -/
theorem lt_vanDerWaerden_five_nine {n : ℕ} (hn : n < Nat.vanDerWaerden 4 9) :
    7 * n < Nat.vanDerWaerden 5 9 :=
  lt_vanDerWaerden_five_of_quintic (by decide) (by decide) isKPolychromatic_pigeonhole_5_7_9 hn
/-- Concrete bound at `(6, 9)` from `q = 7`: `7 * n < Nat.vanDerWaerden 6 9`. -/
theorem lt_vanDerWaerden_six_nine {n : ℕ} (hn : n < Nat.vanDerWaerden 5 9) :
    7 * n < Nat.vanDerWaerden 6 9 := let ⟨_, _, hm⟩ := exists_isKPolychromatic_sextic_7_9
  lt_vanDerWaerden_six_of_sextic (by decide) (by decide) hm hn
/-- Combined `(6, 9)` bound: `q₂ * (97 * n₂) < Nat.vanDerWaerden 6 9`. -/
theorem lt_vanDerWaerden_six_nine_of_two {q₂ n₂ : ℕ} (hq₂ : 1 ≤ q₂)
    {m₂ : ZMod q₂ → Fin 2} (hm₂ : IsKPolychromatic (k := 9) m₂)
    (hn₂ : n₂ < Nat.vanDerWaerden 2 9) : q₂ * (97 * n₂) < Nat.vanDerWaerden 6 9 :=
  lt_vanDerWaerden_block_step hq₂ (by decide) (by decide) (by decide) hm₂
    (by have h := lt_vanDerWaerden_three_nine hn₂; rw [ceilDiv_def]; simpa using h)

end Papers.arxiv_2610_32000
end
