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

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Core Definitions for Polychromatic Blocks and Van der Waerden Bounds

This module establishes the core cyclic arithmetic-progression, polychromatic-colouring,
palette-condition, cyclic-window/arc, and van der Waerden bridge definitions for Seonbin Kim,
*Polychromatic blocks and explicit lower bounds for multicolour van der Waerden numbers*
(`main.tex`).

## Main declarations

- **Arithmetic progressions and polychromatic blocks**: `arithProgTermZMod`,
  `arithProgTermZMod_def`, `arithProgTermZMod_zero`, `arithProgTermZMod_succ`,
  `arithProgTermZMod_add`, `IsKPolychromatic`, `isKPolychromatic_def`, `isKPolychromatic_iff`,
  `IsKPolychromatic.mono_k`, `IsKPolychromatic.comp_equiv`, `isKPolychromatic_iff_image_eq_univ`,
  `IsKPolychromatic.h_le_k_of_ne_one`, `AvoidsMonoKArithProgZMod`, `avoidsMonoKArithProgZMod_def`,
  `avoidsMonoKArithProgZMod_iff`, `AvoidsMonoKArithProgZMod.mono_k`,
  `AvoidsMonoKArithProgZMod.comp_equiv`, `IsKPolychromatic.avoidsMonoKArithProgZMod`,
  `isKPolychromatic_two_iff_avoidsMono`.
- **Palettes, cyclic windows, and cyclic arcs**: `SatisfiesPaletteCond`,
  `satisfiesPaletteCond_def`, `satisfiesPaletteCond_iff`, `SatisfiesPaletteCond.mono_k`,
  `SatisfiesPaletteCond.s_le_r`, `cyclicWindow`, `cyclicWindow_def`, `mem_cyclicWindow_iff`,
  `cyclicWindow_zero`, `cyclicWindow_mono`, `card_cyclicWindow_le`, `card_cyclicWindow_of_le`,
  `cyclicArc`, `cyclicArc_def`, `mem_cyclicArc_iff`, `cyclicArc_zero`, `cyclicArc_mono`,
  `card_cyclicArc_le`, `card_cyclicArc_of_le`.
- **Bridges to `Nat.vanDerWaerden`**: `lt_vanDerWaerden_of_not_hasMonoArithProg`,
  `lt_vanDerWaerden_of_not_hasMonoArithProg_iccOne`, `lt_vanDerWaerden_of_forall_ne`,
  `one_le_vanDerWaerden`, `two_le_vanDerWaerden`, `exists_coloring_lt_vanDerWaerden`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (strict lower-bound convention `W(r, k) > N`):
  `lt_vanDerWaerden_of_not_hasMonoArithProg`, `lt_vanDerWaerden_of_not_hasMonoArithProg_iccOne`,
  `one_le_vanDerWaerden`, `two_le_vanDerWaerden`, `exists_coloring_lt_vanDerWaerden`.
- Section 2 (cyclic `k`-APs, `k`-polychromatic colourings, and `\label{thm:palette}` condition
  `(\star)`): `arithProgTermZMod`, `IsKPolychromatic`, `AvoidsMonoKArithProgZMod`,
  `isKPolychromatic_two_iff_avoidsMono`, `SatisfiesPaletteCond`.
- Section 3 (`\label{lem:window}` monotonicity and cyclic windows; `\label{lem:arc}` cyclic
  intervals): `IsKPolychromatic.mono_k`, `SatisfiesPaletteCond.mono_k`, `cyclicWindow`,
  `cyclicArc`.
-/

@[expose] public section

namespace Papers.arxiv_2610_32000

/-! ### 1. Arithmetic progressions and polychromatic colourings in `ZMod q` -/

/-- The `i`-th term `a + i * d` of an arithmetic progression in `ZMod q` with initial point `a`
and common difference `d`. -/
def arithProgTermZMod {q : ℕ} (a d : ZMod q) (i : ℕ) : ZMod q :=
  a + (i : ZMod q) * d

/-- Definitional formula for `arithProgTermZMod`. -/
theorem arithProgTermZMod_def {q : ℕ} (a d : ZMod q) (i : ℕ) :
    arithProgTermZMod a d i = a + (i : ZMod q) * d := rfl

/-- The `0`-th term of a cyclic arithmetic progression is its initial element `a`. -/
@[simp, grind =] theorem arithProgTermZMod_zero {q : ℕ} (a d : ZMod q) :
    arithProgTermZMod a d 0 = a := by
  simp [arithProgTermZMod]

/-- Advancing the step index by `1` adds the common difference `d`. -/
@[simp, grind =] theorem arithProgTermZMod_succ {q : ℕ} (a d : ZMod q) (i : ℕ) :
    arithProgTermZMod a d (i + 1) = arithProgTermZMod a d i + d := by
  simp [arithProgTermZMod, Nat.cast_add, add_mul, add_assoc]

/-- Shifting the step index by `j` starts a progression at `arithProgTermZMod a d i`. -/
theorem arithProgTermZMod_add {q : ℕ} (a d : ZMod q) (i j : ℕ) :
    arithProgTermZMod a d (i + j) = arithProgTermZMod (arithProgTermZMod a d i) d j := by
  simp [arithProgTermZMod, Nat.cast_add, add_mul, add_assoc]

/-- An `h`-colouring `m : ZMod q → Fin h` is `k`-polychromatic if every `k`-term arithmetic
progression in `ZMod q` with nonzero common difference meets every colour `c : Fin h`. -/
def IsKPolychromatic {q h k : ℕ} (m : ZMod q → Fin h) : Prop :=
  ∀ (a d : ZMod q), d ≠ 0 → ∀ c : Fin h, ∃ i : Fin k, m (a + (i.1 : ZMod q) * d) = c

/-- Definitional equality for `IsKPolychromatic`. -/
theorem isKPolychromatic_def {q h k : ℕ} (m : ZMod q → Fin h) :
    IsKPolychromatic (k := k) m =
      (∀ (a d : ZMod q), d ≠ 0 → ∀ c : Fin h, ∃ i : Fin k, m (a + (i.1 : ZMod q) * d) = c) :=
  rfl

/-- Unfolding equivalence for `IsKPolychromatic`. -/
@[simp, grind =] theorem isKPolychromatic_iff {q h k : ℕ} {m : ZMod q → Fin h} :
    IsKPolychromatic (k := k) m ↔
      ∀ (a d : ZMod q), d ≠ 0 → ∀ c : Fin h, ∃ i : Fin k, m (a + (i.1 : ZMod q) * d) = c :=
  Iff.rfl

/-- Monotonicity of `IsKPolychromatic` in the progression length `k`: every `k₁`-polychromatic
colouring is `k₂`-polychromatic whenever `k₁ ≤ k₂`. -/
theorem IsKPolychromatic.mono_k {q h k₁ k₂ : ℕ} {m : ZMod q → Fin h} (hk : k₁ ≤ k₂)
    (hm : IsKPolychromatic (k := k₁) m) : IsKPolychromatic (k := k₂) m := by
  intro a d hd c
  obtain ⟨i, hi⟩ := hm a d hd c
  exact ⟨Fin.castLE hk i, by simpa using hi⟩

/-- Reindexing the colour palette by an equivalence preserves `IsKPolychromatic`. -/
theorem IsKPolychromatic.comp_equiv {q h h' k : ℕ} {m : ZMod q → Fin h}
    (e : Fin h ≃ Fin h') (hm : IsKPolychromatic (k := k) m) :
    IsKPolychromatic (k := k) (e ∘ m) := by
  intro a d hd c'
  obtain ⟨i, hi⟩ := hm a d hd (e.symm c')
  exact ⟨i, by simp [hi]⟩

/-- Characterization of `IsKPolychromatic` via surjectivity of the image `Finset` along each
nonzero-difference `k`-term arithmetic progression. -/
theorem isKPolychromatic_iff_image_eq_univ {q h k : ℕ} [DecidableEq (Fin h)]
    {m : ZMod q → Fin h} :
    IsKPolychromatic (k := k) m ↔
      ∀ (a d : ZMod q), d ≠ 0 →
        Finset.univ.image (fun i : Fin k ↦ m (a + (i.1 : ZMod q) * d)) = Finset.univ := by
  simp only [isKPolychromatic_iff, Finset.eq_univ_iff_forall, Finset.mem_image,
    Finset.mem_univ, true_and]

/-- Whenever `q ≠ 1`, any `k`-polychromatic `h`-colouring of `ZMod q` requires `h ≤ k`. -/
theorem IsKPolychromatic.h_le_k_of_ne_one {q h k : ℕ} {m : ZMod q → Fin h}
    (hq : q ≠ 1) (hm : IsKPolychromatic (k := k) m) : h ≤ k := by
  have hd : (1 : ZMod q) ≠ 0 := by
    intro h0
    rcases q with _ | _ | q
    · exact one_ne_zero h0
    · exact hq rfl
    · have h1 : ((1 : ℕ) : ZMod (q + 1 + 1)) = 0 := by simpa using h0
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      exact one_ne_zero hval
  have himg := isKPolychromatic_iff_image_eq_univ.mp hm 0 1 hd
  calc
    h = (Finset.univ : Finset (Fin h)).card := (Finset.card_fin h).symm
    _ = (Finset.univ.image (fun i : Fin k ↦ m (0 + (i.1 : ZMod q) * 1))).card := by rw [himg]
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := Finset.card_fin k

/-- An `h`-colouring `m : ZMod q → Fin h` avoids monochromatic `k`-term arithmetic progressions in
`ZMod q` if no `k`-term arithmetic progression with nonzero common difference is constant under
`m`. -/
def AvoidsMonoKArithProgZMod {q h k : ℕ} (m : ZMod q → Fin h) : Prop :=
  ∀ (a d : ZMod q), d ≠ 0 → ¬ ∀ i : Fin k, m (a + (i.1 : ZMod q) * d) = m a

/-- Definitional equality for `AvoidsMonoKArithProgZMod`. -/
theorem avoidsMonoKArithProgZMod_def {q h k : ℕ} (m : ZMod q → Fin h) :
    AvoidsMonoKArithProgZMod (k := k) m =
      (∀ (a d : ZMod q), d ≠ 0 → ¬ ∀ i : Fin k, m (a + (i.1 : ZMod q) * d) = m a) := rfl

/-- Unfolding equivalence for `AvoidsMonoKArithProgZMod`. -/
@[simp, grind =] theorem avoidsMonoKArithProgZMod_iff {q h k : ℕ} {m : ZMod q → Fin h} :
    AvoidsMonoKArithProgZMod (k := k) m ↔
      ∀ (a d : ZMod q), d ≠ 0 → ¬ ∀ i : Fin k, m (a + (i.1 : ZMod q) * d) = m a := Iff.rfl

/-- Monotonicity of `AvoidsMonoKArithProgZMod` in the progression length `k`: avoiding
monochromatic `k₁`-APs implies avoiding monochromatic `k₂`-APs whenever `k₁ ≤ k₂`. -/
theorem AvoidsMonoKArithProgZMod.mono_k {q h k₁ k₂ : ℕ} {m : ZMod q → Fin h} (hk : k₁ ≤ k₂)
    (hm : AvoidsMonoKArithProgZMod (k := k₁) m) : AvoidsMonoKArithProgZMod (k := k₂) m := by
  intro a d hd hmono
  exact hm a d hd fun i ↦ hmono (Fin.castLE hk i)

/-- Reindexing the colour palette by an equivalence preserves `AvoidsMonoKArithProgZMod`. -/
theorem AvoidsMonoKArithProgZMod.comp_equiv {q h h' k : ℕ} {m : ZMod q → Fin h}
    (e : Fin h ≃ Fin h') (hm : AvoidsMonoKArithProgZMod (k := k) m) :
    AvoidsMonoKArithProgZMod (k := k) (e ∘ m) := by
  intro a d hd hmono
  exact hm a d hd fun i ↦ e.injective (hmono i)

/-- Every `k`-polychromatic `h`-colouring with `2 ≤ h` avoids monochromatic `k`-term arithmetic
progressions in `ZMod q`. -/
theorem IsKPolychromatic.avoidsMonoKArithProgZMod {q h k : ℕ} {m : ZMod q → Fin h}
    (hh : 2 ≤ h) (hm : IsKPolychromatic (k := k) m) :
    AvoidsMonoKArithProgZMod (k := k) m := by
  intro a d hd hmono
  let c : Fin h := if m a = ⟨0, by omega⟩ then ⟨1, hh⟩ else ⟨0, by omega⟩
  have hc : c ≠ m a := by
    dsimp [c]
    split_ifs with h0
    · intro hEq
      have hval := congrArg Fin.val (h0.symm.trans hEq.symm)
      simp at hval
    · exact Ne.symm h0
  obtain ⟨i, hi⟩ := hm a d hd c
  exact hc (hi.symm.trans (hmono i))

/-- For `2` colours and `1 ≤ k`, a colouring `m : ZMod q → Fin 2` is `k`-polychromatic if and only
if it avoids monochromatic `k`-term arithmetic progressions in `ZMod q`. -/
theorem isKPolychromatic_two_iff_avoidsMono {q k : ℕ} (hk : 1 ≤ k) (m : ZMod q → Fin 2) :
    IsKPolychromatic (k := k) m ↔ AvoidsMonoKArithProgZMod (k := k) m := by
  refine ⟨fun hm ↦ hm.avoidsMonoKArithProgZMod le_rfl, fun hav a d hd c ↦ ?_⟩
  by_cases hma : m a = c
  · refine ⟨⟨0, hk⟩, ?_⟩
    simpa using hma
  · have hex : ∃ i : Fin k, m (a + (i.1 : ZMod q) * d) ≠ m a := by
      have hnot := hav a d hd
      push Not at hnot
      exact hnot
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hm1 := (m (a + (i.1 : ZMod q) * d)).2
    have hm2 := (m a).2
    have hc2 := c.2
    have hi' : (m (a + (i.1 : ZMod q) * d)).1 ≠ (m a).1 := fun h ↦ hi (Fin.ext h)
    have hma' : (m a).1 ≠ c.1 := fun h ↦ hma (Fin.ext h)
    exact Fin.ext (by omega)

/-! ### 2. Palette condition, cyclic windows, and cyclic arcs -/

/-- The palette condition `(*)` on a map `S : ZMod q → Finset (Fin r)`: every residue `u : ZMod q`
is assigned an `s`-element subset `S u ⊆ Fin r`, and for every colour `c : Fin r` the colour locus
`{u : ZMod q | c ∈ S u}` contains no `k`-term arithmetic progression with nonzero difference. -/
def SatisfiesPaletteCond {q r s k : ℕ} (S : ZMod q → Finset (Fin r)) : Prop :=
  (∀ u : ZMod q, (S u).card = s) ∧
    ∀ (c : Fin r) (a d : ZMod q), d ≠ 0 → ¬ ∀ i : Fin k, c ∈ S (a + (i.1 : ZMod q) * d)

/-- Definitional equality for `SatisfiesPaletteCond`. -/
theorem satisfiesPaletteCond_def {q r s k : ℕ} (S : ZMod q → Finset (Fin r)) :
    SatisfiesPaletteCond (s := s) (k := k) S =
      ((∀ u : ZMod q, (S u).card = s) ∧
        ∀ (c : Fin r) (a d : ZMod q), d ≠ 0 →
          ¬ ∀ i : Fin k, c ∈ S (a + (i.1 : ZMod q) * d)) := rfl

/-- Unfolding equivalence for `SatisfiesPaletteCond`. -/
@[simp, grind =] theorem satisfiesPaletteCond_iff {q r s k : ℕ}
    {S : ZMod q → Finset (Fin r)} :
    SatisfiesPaletteCond (s := s) (k := k) S ↔
      (∀ u : ZMod q, (S u).card = s) ∧
        ∀ (c : Fin r) (a d : ZMod q), d ≠ 0 →
          ¬ ∀ i : Fin k, c ∈ S (a + (i.1 : ZMod q) * d) := Iff.rfl

/-- Monotonicity of `SatisfiesPaletteCond` in the progression length `k`: if `S` satisfies the
palette condition for length `k₁`, it also satisfies it for every `k₂ ≥ k₁`. -/
theorem SatisfiesPaletteCond.mono_k {q r s k₁ k₂ : ℕ} {S : ZMod q → Finset (Fin r)}
    (hk : k₁ ≤ k₂) (hS : SatisfiesPaletteCond (s := s) (k := k₁) S) :
    SatisfiesPaletteCond (s := s) (k := k₂) S := by
  refine ⟨hS.1, fun c a d hd hmem ↦ hS.2 c a d hd fun i ↦ ?_⟩
  exact hmem (Fin.castLE hk i)

/-- The palette size `s` is at most the ambient number of colours `r`. -/
theorem SatisfiesPaletteCond.s_le_r {q r s k : ℕ} {S : ZMod q → Finset (Fin r)}
    (hS : SatisfiesPaletteCond (s := s) (k := k) S) : s ≤ r := by
  calc
    s = (S 0).card := (hS.1 0).symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ (S 0)
    _ = r := Finset.card_fin r

/-- The cyclic window `{u, u + 1, ..., u + k - 1}` of `k` consecutive residues in `ZMod q`
starting at `u`. -/
def cyclicWindow (q k : ℕ) (u : ZMod q) : Finset (ZMod q) :=
  (Finset.range k).image (fun i : ℕ ↦ u + (i : ZMod q))

/-- Definitional formula for `cyclicWindow`. -/
theorem cyclicWindow_def (q k : ℕ) (u : ZMod q) :
    cyclicWindow q k u = (Finset.range k).image (fun i : ℕ ↦ u + (i : ZMod q)) := rfl

/-- Membership characterization for `cyclicWindow`. -/
@[simp, grind =] theorem mem_cyclicWindow_iff {q k : ℕ} {u x : ZMod q} :
    x ∈ cyclicWindow q k u ↔ ∃ i : ℕ, i < k ∧ u + (i : ZMod q) = x := by
  simp [cyclicWindow]

/-- A cyclic window of length `0` is empty. -/
@[simp] theorem cyclicWindow_zero (q : ℕ) (u : ZMod q) : cyclicWindow q 0 u = ∅ := by
  simp [cyclicWindow]

/-- Cyclic windows are monotone in the window length `k`. -/
theorem cyclicWindow_mono {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : ZMod q) :
    cyclicWindow q k₁ u ⊆ cyclicWindow q k₂ u :=
  Finset.image_subset_image (Finset.range_mono hk)

/-- The cardinality of `cyclicWindow q k u` is at most `k`. -/
theorem card_cyclicWindow_le (q k : ℕ) (u : ZMod q) : (cyclicWindow q k u).card ≤ k := by
  rw [cyclicWindow_def]
  exact Finset.card_image_le.trans_eq (Finset.card_range k)

/-- When `k ≤ q`, the cyclic window `cyclicWindow q k u` has exact cardinality `k`. -/
theorem card_cyclicWindow_of_le {q k : ℕ} {u : ZMod q} (hk : k ≤ q) :
    (cyclicWindow q k u).card = k := by
  rw [cyclicWindow_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hiq : i < q := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have hjq : j < q := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  have hcast : (i : ZMod q) = (j : ZMod q) := add_left_cancel hij
  simpa [ZMod.val_natCast_of_lt hiq, ZMod.val_natCast_of_lt hjq] using congrArg ZMod.val hcast

/-- The cyclic arc `{c, c + 1, ..., c + s - 1}` of `s` consecutive colours in `ZMod r` starting
at `c`. -/
def cyclicArc (r s : ℕ) (c : ZMod r) : Finset (ZMod r) :=
  (Finset.range s).image (fun j : ℕ ↦ c + (j : ZMod r))

/-- Definitional formula for `cyclicArc`. -/
theorem cyclicArc_def (r s : ℕ) (c : ZMod r) :
    cyclicArc r s c = (Finset.range s).image (fun j : ℕ ↦ c + (j : ZMod r)) := rfl

/-- Membership characterization for `cyclicArc`. -/
@[simp, grind =] theorem mem_cyclicArc_iff {r s : ℕ} {c x : ZMod r} :
    x ∈ cyclicArc r s c ↔ ∃ j : ℕ, j < s ∧ c + (j : ZMod r) = x := by
  exact mem_cyclicWindow_iff

/-- A cyclic arc of length `0` is empty. -/
@[simp] theorem cyclicArc_zero (r : ℕ) (c : ZMod r) : cyclicArc r 0 c = ∅ := by
  exact cyclicWindow_zero r c

/-- Cyclic arcs are monotone in the arc length `s`. -/
theorem cyclicArc_mono {r s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (c : ZMod r) :
    cyclicArc r s₁ c ⊆ cyclicArc r s₂ c :=
  cyclicWindow_mono hs c

/-- The cardinality of `cyclicArc r s c` is at most `s`. -/
theorem card_cyclicArc_le (r s : ℕ) (c : ZMod r) : (cyclicArc r s c).card ≤ s :=
  card_cyclicWindow_le r s c

/-- When `s ≤ r`, the cyclic arc `cyclicArc r s c` has exact cardinality `s`. -/
theorem card_cyclicArc_of_le {r s : ℕ} {c : ZMod r} (hs : s ≤ r) :
    (cyclicArc r s c).card = s :=
  card_cyclicWindow_of_le hs

/-! ### 3. Bridge lemmas to `Nat.vanDerWaerden` -/

/-- Any `r`-colouring `χ : Fin N → Fin r` avoiding monochromatic `k`-term arithmetic progressions
yields the strict lower bound `N < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_of_not_hasMonoArithProg {N r k : ℕ} {χ : Fin N → Fin r}
    (h : ¬ Nat.HasMonoArithProg N (fun _ ↦ k) χ) : N < Nat.vanDerWaerden r k :=
  Nat.lt_vanDerWaerden_iff.mpr (Nat.not_isArithProgRamsey_iff.mpr ⟨χ, h⟩)

/-- Any `r`-colouring `χ` of `{1, ..., N}` avoiding positive-step monochromatic `k`-term
arithmetic progressions yields the strict lower bound `N < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_of_not_hasMonoArithProg_iccOne {N r k : ℕ}
    {χ : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r}
    (h : ¬ ∃ (i : Fin r) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
      ∀ u : ℕ, u < k → ∃ hmem : 1 ≤ a + u * d ∧ a + u * d ≤ N, χ ⟨a + u * d, hmem⟩ = i) :
    N < Nat.vanDerWaerden r k := by
  refine lt_vanDerWaerden_of_not_hasMonoArithProg (χ := χ ∘ Nat.finEquivIccOne N) ?_
  rwa [Nat.hasMonoArithProg_comp_finEquivIccOne_iff]

/-- If every `k`-term arithmetic progression `a, a + D, ..., a + (k - 1) D` (`D > 0`,
`a + (k - 1) D < N`) in `Fin N` fails to be monochromatic of colour `c` under `χ` (for `1 ≤ k`),
then `N < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_of_forall_ne {N r k : ℕ} (hk : 1 ≤ k) {χ : Fin N → Fin r}
    (h : ∀ (c : Fin r) (a D : ℕ), 0 < D → (hlast : a + (k - 1) * D < N) →
      ∃ i : Fin k, χ ⟨a + i.1 * D,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right D (by omega)) a) hlast⟩ ≠ c) :
    N < Nat.vanDerWaerden r k := by
  refine lt_vanDerWaerden_of_not_hasMonoArithProg (χ := χ) ?_
  rintro ⟨c, a, D, hD, hprog⟩
  obtain ⟨hlast, _⟩ := hprog (k - 1) (Nat.sub_lt hk Nat.zero_lt_one)
  obtain ⟨i, hi⟩ := h c a D hD hlast
  obtain ⟨_, hci⟩ := hprog i.1 i.2
  exact hi (by simpa using hci)

/-- For every `r : ℕ` and positive progression length `1 ≤ k`, `1 ≤ Nat.vanDerWaerden r k`. -/
theorem one_le_vanDerWaerden (r k : ℕ) (hk : 1 ≤ k) : 1 ≤ Nat.vanDerWaerden r k := by
  have hne : Nat.vanDerWaerden r k ≠ 0 := by
    rw [Nat.vanDerWaerden_def, ne_eq, Nat.multicolorVanDerWaerden_eq_zero_iff]
    rintro ⟨_, h0⟩
    omega
  omega

/-- For `1 ≤ r` and `2 ≤ k`, `2 ≤ Nat.vanDerWaerden r k`. -/
theorem two_le_vanDerWaerden (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    2 ≤ Nat.vanDerWaerden r k :=
  hk.trans (Nat.le_vanDerWaerden hr k)

/-- For every `s : ℕ` and `1 ≤ k`, there exists an extremal `s`-colouring
`β : Fin (Nat.vanDerWaerden s k - 1) → Fin s` avoiding monochromatic `k`-term arithmetic
progressions. -/
theorem exists_coloring_lt_vanDerWaerden (s k : ℕ) (hk : 1 ≤ k) :
    ∃ β : Fin (Nat.vanDerWaerden s k - 1) → Fin s,
      ¬ Nat.HasMonoArithProg (Nat.vanDerWaerden s k - 1) (fun _ ↦ k) β := by
  have hlt : Nat.vanDerWaerden s k - 1 < Nat.vanDerWaerden s k := by
    have h1 := one_le_vanDerWaerden s k hk
    omega
  exact Nat.not_isArithProgRamsey_iff.mp (Nat.lt_vanDerWaerden_iff.mp hlt)

end Papers.arxiv_2610_32000
