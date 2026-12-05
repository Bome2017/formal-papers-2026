module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05056.DoubleBoxColoring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Even-Order Double-Box Colorings $\varphi$ and $\varphi_0$ and Lower Bounds for $J(n, 2)$

This module instantiates the parameterized double-box coloring engine (`DoubleBoxColoring`) to
construct the two explicit complete proper edge-colorings $\varphi$ and $\varphi_0$ of
`johnsonGraph (ZMod n) 2` for even `n ≥ 6` from Araujo-Pardo, Dalfó, and Reyes,
*On the achromatic index of Johnson graphs $J(n, 2)$* (`arXiv:2608.05056v1`, Subsection 2.1,
lines 709–960):

1. **General even-$n \ge 6$ double-box coloring $\varphi$ (`evenDoubleBoxColoring`)**:
   Assigns two extra colors $c, d$ (`0, 1 : Fin 2`) to the designated central edges
   `{i₀(i₀ + 1), i₀(i₀ + 2)}` and `{i₀(i₀ + 1), (i₀ + 1)(i₀ + 3)}` for every $i_0 \in I$,
   characterizes the special matching color classes $\mathcal{C}_c$ and $\mathcal{C}_d$, proves
   properness and completeness with $n(n - 3) + 2$ colors, and deduces
   $n(n - 3) + 2 \le \alpha_2(J(n, 2))$.
2. **Divisible-by-$6$ modified coloring $\varphi_0$ (`dvdSixDoubleBoxColoring`)**:
   Whenever $n \ge 6$ and $6 \mid n$, distributes three extra colors $c, d, e$ (`0, 1, 2 : Fin 3`)
   across triples of consecutive double-boxes $\mathcal{DB}_{i(i + 1)}$,
   $\mathcal{DB}_{(i + 2)(i + 3)}$, $\mathcal{DB}_{(i + 4)(i + 5)}$ ($i \equiv 0 \pmod 6$) via
   cross-double-box endpoints, verifies the six explicit special-edge formulas, proves properness
   and completeness with $n(n - 3) + 3$ colors (in particular a $21$-complete coloring of
   $J(6, 2)$), and deduces $n(n - 3) + 3 \le \alpha_2(J(n, 2))$.

## Main declarations

- **General even-$n \ge 6$ coloring $\varphi$**:
  `Papers.arxiv_2608_05056.evenSpecTarget`, `Papers.arxiv_2608_05056.evenSpecColor`,
  `Papers.arxiv_2608_05056.evenDoubleBoxColoring`,
  `Papers.arxiv_2608_05056.evenDoubleBoxColoring_special_edges`,
  `Papers.arxiv_2608_05056.evenDoubleBoxColoring_eq_inr_zero_iff`,
  `Papers.arxiv_2608_05056.evenDoubleBoxColoring_eq_inr_one_iff`,
  `Papers.arxiv_2608_05056.isProperEdgeColoring_evenDoubleBoxColoring`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_evenDoubleBoxColoring`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_two_even`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_even`.
- **Divisible-by-$6$ modified coloring $\varphi_0$**:
  `Papers.arxiv_2608_05056.dvdSixOffset`, `Papers.arxiv_2608_05056.dvdSixColor`,
  `Papers.arxiv_2608_05056.dvdSixSpecTarget`, `Papers.arxiv_2608_05056.dvdSixSpecColor`,
  `Papers.arxiv_2608_05056.dvdSixDoubleBoxColoring`,
  `Papers.arxiv_2608_05056.dvdSixDoubleBoxColoring_special_edges`,
  `Papers.arxiv_2608_05056.isProperEdgeColoring_dvdSixDoubleBoxColoring`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_dvdSixDoubleBoxColoring`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_two_dvd_six`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_fin_six_two_twentyOne`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_dvd_six`.

## Source correspondence

Corresponds to `FINALOnlyJhonsonGraphs_250726_.tex`
(`arXiv:2608.05056v1`):
- Theorem `\label{lower}` (lines 261–277, even $n \ge 6$ cases) and Subsection 2.1:
  - Double-box coloring $\varphi$ with $n(n - 3) + 2$ colors and special matchings
    $\mathcal{C}_c, \mathcal{C}_d$ (lines 721–894):
    `Papers.arxiv_2608_05056.evenDoubleBoxColoring`,
    `Papers.arxiv_2608_05056.evenDoubleBoxColoring_special_edges`,
    `Papers.arxiv_2608_05056.evenDoubleBoxColoring_eq_inr_zero_iff`,
    `Papers.arxiv_2608_05056.evenDoubleBoxColoring_eq_inr_one_iff`,
    `Papers.arxiv_2608_05056.isCompleteEdgeColoring_evenDoubleBoxColoring`,
    `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_even`.
  - Modified coloring $\varphi_0$ for $n \equiv 0 \pmod 6$ with $n(n - 3) + 3$ colors and $J(6, 2)$
    $21$-coloring (`\label{fig:j(6,2)21}`, lines 903–959):
    `Papers.arxiv_2608_05056.dvdSixDoubleBoxColoring`,
    `Papers.arxiv_2608_05056.dvdSixDoubleBoxColoring_special_edges`,
    `Papers.arxiv_2608_05056.isCompleteEdgeColoring_dvdSixDoubleBoxColoring`,
    `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_fin_six_two_twentyOne`,
    `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_dvd_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

section MainLowerBounds

private lemma zmod_add_nat_mem_boxVerts {n k : ℕ} (heven : Even n)
    (hk1 : 2 ≤ k) (hk2 : k + 1 < n) {i₀ : ZMod n}
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) :
    i₀ + (k : ZMod n) ≠ i₀ ∧ i₀ + (k : ZMod n) ≠ evenPair heven i₀ := by
  rw [evenPair_eq_add_one_of_castHom_eq_zero heven hi₀]
  refine ⟨?_, ?_⟩
  · intro h
    exact zmod_natCast_ne_zero (n := n) (k := k) (by omega) (by omega)
      (by calc (k : ZMod n) = (i₀ + k) - i₀ := by ring
        _ = 0 := sub_eq_zero.mpr h)
  · intro h
    have h' : ((k - 1 : ℕ) : ZMod n) = 0 := by
      have hk1' : 1 ≤ k := by omega
      rw [Nat.cast_sub hk1', Nat.cast_one]
      calc (k : ZMod n) - 1 = (i₀ + k) - (i₀ + 1) := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact zmod_natCast_ne_zero (n := n) (k := k - 1) (by omega) (by omega) h'

private lemma zmod_sub_nat_mem_boxVerts {n k : ℕ} (heven : Even n)
    (hk1 : 1 ≤ k) (hk2 : k + 1 < n) {i₀ : ZMod n}
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) :
    i₀ - (k : ZMod n) ≠ i₀ ∧ i₀ - (k : ZMod n) ≠ evenPair heven i₀ := by
  rw [evenPair_eq_add_one_of_castHom_eq_zero heven hi₀]
  refine ⟨?_, ?_⟩
  · intro h
    exact zmod_natCast_ne_zero (n := n) (k := k) (by omega) (by omega)
      (by calc (k : ZMod n) = i₀ - (i₀ - k) := by ring
        _ = 0 := sub_eq_zero.mpr h.symm)
  · intro h
    have h' : ((k + 1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      calc (k : ZMod n) + 1 = (i₀ + 1) - (i₀ - k) := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    exact zmod_natCast_ne_zero (n := n) (k := k + 1) (by omega) (by omega) h'

/-! ### 1. General Even-$n \ge 6$ Double-Box Coloring $\varphi$ -/

/-- Designated target vertex in `boxVerts heven i₀` for the two special central edges of
$\varphi$: `i₀ + 2` on side `false` (joining `i₀(i₀ + 1)` to `i₀(i₀ + 2)`) and `i₀ + 3` on side
`true` (joining `i₀(i₀ + 1)` to `(i₀ + 1)(i₀ + 3)`). -/
def evenSpecTarget {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (i₀ : ZMod n)
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) (s : Bool) :
    boxVerts heven i₀ :=
  if s then
    ⟨i₀ + 3, by simpa using zmod_add_nat_mem_boxVerts heven (k := 3) (by omega) (by omega) hi₀⟩
  else
    ⟨i₀ + 2, by simpa using zmod_add_nat_mem_boxVerts heven (k := 2) (by omega) (by omega) hi₀⟩

/-- Special color assignment for $\varphi$: `0` ($c$) on side `false` and `1` ($d$) on side `true`.
-/
@[expose] def evenSpecColor {n : ℕ} : ZMod n → Bool → Fin 2 :=
  fun _ s ↦ if s then 1 else 0

/-- Explicit double-box edge-coloring $\varphi$ of `johnsonGraph (ZMod n) 2` using
$n(n - 3) + 2$ colors for even `n ≥ 6`. -/
noncomputable def evenDoubleBoxColoring {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n) :
    (johnsonGraph (ZMod n) 2).EdgeLabeling ((ZMod n × Fin (n - 3)) ⊕ Fin 2) :=
  doubleBoxColoring hn heven 2 (evenSpecTarget hn heven) evenSpecColor

/-- For every parity-`0` representative `i₀ ∈ I`, $\varphi$ assigns color `Sum.inr 0` ($c$) to
`(i₀(i₀ + 1), i₀(i₀ + 2))` and color `Sum.inr 1` ($d$) to `(i₀(i₀ + 1), (i₀ + 1)(i₀ + 3))`. -/
theorem evenDoubleBoxColoring_special_edges {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) :
    evenDoubleBoxColoring hn heven
        (doubleBoxEdge heven i₀ false (evenSpecTarget hn heven i₀ hi₀ false)) = Sum.inr 0 ∧
      evenDoubleBoxColoring hn heven
        (doubleBoxEdge heven i₀ true (evenSpecTarget hn heven i₀ hi₀ true)) = Sum.inr 1 :=
  ⟨doubleBoxColoring_special hn heven 2 (evenSpecTarget hn heven) evenSpecColor i₀ hi₀ false,
   doubleBoxColoring_special hn heven 2 (evenSpecTarget hn heven) evenSpecColor i₀ hi₀ true⟩

/-- Exact characterization of the special color class $\mathcal{C}_c$ (`Sum.inr 0`) of $\varphi$:
$\mathcal{C}_c = \{(i_0(i_0 + 1), i_0(i_0 + 2)) : i_0 \in I\}$. -/
theorem evenDoubleBoxColoring_eq_inr_zero_iff {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (e : (johnsonGraph (ZMod n) 2).edgeSet) :
    evenDoubleBoxColoring hn heven e = Sum.inr 0 ↔
      ∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0),
        e = doubleBoxEdge heven i₀ false (evenSpecTarget hn heven i₀ hi₀ false) := by
  rw [evenDoubleBoxColoring, doubleBoxColoring_eq_inr_iff]
  constructor
  · rintro ⟨i₀, hi₀, s, hs, rfl⟩
    cases s
    · exact ⟨i₀, hi₀, rfl⟩
    · dsimp only [evenSpecColor] at hs
      exact absurd hs (by decide)
  · rintro ⟨i₀, hi₀, rfl⟩
    exact ⟨i₀, hi₀, false, rfl, rfl⟩

/-- Exact characterization of the special color class $\mathcal{C}_d$ (`Sum.inr 1`) of $\varphi$:
$\mathcal{C}_d = \{(i_0(i_0 + 1), (i_0 + 1)(i_0 + 3)) : i_0 \in I\}$. -/
theorem evenDoubleBoxColoring_eq_inr_one_iff {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (e : (johnsonGraph (ZMod n) 2).edgeSet) :
    evenDoubleBoxColoring hn heven e = Sum.inr 1 ↔
      ∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0),
        e = doubleBoxEdge heven i₀ true (evenSpecTarget hn heven i₀ hi₀ true) := by
  rw [evenDoubleBoxColoring, doubleBoxColoring_eq_inr_iff]
  constructor
  · rintro ⟨i₀, hi₀, s, hs, rfl⟩
    cases s
    · dsimp only [evenSpecColor] at hs
      exact absurd hs (by decide)
    · exact ⟨i₀, hi₀, rfl⟩
  · rintro ⟨i₀, hi₀, rfl⟩
    exact ⟨i₀, hi₀, true, rfl, rfl⟩

private lemma evenSpec_match {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (i₁ : ZMod n) (hi₁ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₁ = 0) (s₁ : Bool)
    (i₂ : ZMod n) (hi₂ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₂ = 0) (s₂ : Bool)
    (hcol : evenSpecColor i₁ s₁ = evenSpecColor i₂ s₂)
    (hpair : specialVert heven i₁ s₁ (evenSpecTarget hn heven i₁ hi₁ s₁) =
      specialVert heven i₂ s₂ (evenSpecTarget hn heven i₂ hi₂ s₂)) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  have hs : s₁ = s₂ := by
    dsimp only [evenSpecColor] at hcol
    cases s₁ <;> cases s₂ <;> first | rfl | exact absurd hcol (by decide)
  subst hs
  refine ⟨?_, rfl⟩
  rw [specialVert_def, specialVert_def, pairSubtype_eq_iff] at hpair
  dsimp only [evenSpecTarget] at hpair
  cases s₁
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpair
    rcases hpair with ⟨hi, _⟩ | ⟨h12, h21⟩
    · exact hi
    · have h4 : ((4 : ℕ) : ZMod n) = 0 := by
        calc ((4 : ℕ) : ZMod n) = ((i₁ + 2) - i₂) + ((i₂ + 2) - i₁) := by push_cast; ring
          _ = 0 := by rw [sub_eq_zero.mpr h12.symm, sub_eq_zero.mpr h21, add_zero]
      exact absurd h4 (zmod_natCast_ne_zero (n := n) (k := 4) (by omega) (by omega))
  · simp only [↓reduceIte, evenPair_eq_add_one_of_castHom_eq_zero heven hi₁,
      evenPair_eq_add_one_of_castHom_eq_zero heven hi₂] at hpair
    rcases hpair with ⟨hi, _⟩ | ⟨h12, h21⟩
    · exact add_right_cancel hi
    · have h4 : ((4 : ℕ) : ZMod n) = 0 := by
        calc ((4 : ℕ) : ZMod n) = ((i₁ + 3) - (i₂ + 1)) + ((i₂ + 3) - (i₁ + 1)) := by
              push_cast; ring
          _ = 0 := by rw [sub_eq_zero.mpr h12.symm, sub_eq_zero.mpr h21, add_zero]
      exact absurd h4 (zmod_natCast_ne_zero (n := n) (k := 4) (by omega) (by omega))

/-- For even `n ≥ 6`, `evenDoubleBoxColoring hn heven` ($\varphi$) is a proper edge-coloring of
`johnsonGraph (ZMod n) 2`. -/
theorem isProperEdgeColoring_evenDoubleBoxColoring {n : ℕ} (hn : 6 ≤ n) [NeZero n]
    (heven : Even n) :
    (johnsonGraph (ZMod n) 2).IsProperEdgeColoring (evenDoubleBoxColoring hn heven) :=
  isProperEdgeColoring_doubleBoxColoring hn heven 2 (evenSpecTarget hn heven) evenSpecColor
    (fun _ _ ↦ by dsimp only [evenSpecColor]; decide) (evenSpec_match hn heven)

/-- For even `n ≥ 6`, `evenDoubleBoxColoring hn heven` ($\varphi$) is a complete proper
edge-coloring of `johnsonGraph (ZMod n) 2` using $n(n - 3) + 2$ colors. -/
theorem isCompleteEdgeColoring_evenDoubleBoxColoring {n : ℕ} (hn : 6 ≤ n) [NeZero n]
    (heven : Even n) :
    (johnsonGraph (ZMod n) 2).IsCompleteEdgeColoring (evenDoubleBoxColoring hn heven) := by
  refine isCompleteEdgeColoring_doubleBoxColoring hn heven 2 (evenSpecTarget hn heven)
    evenSpecColor (by decide) (fun _ _ ↦ by dsimp only [evenSpecColor]; decide)
    (evenSpec_match hn heven) ?_ ?_
  · intro q₁ q₂ hne
    refine ⟨0, map_zero _, ?_⟩
    fin_cases q₁ <;> fin_cases q₂ <;> simp_all [evenSpecColor]
  · intro q r
    left
    fin_cases q
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- For every even `n ≥ 6`, `johnsonGraph (Fin n) 2` admits a complete proper
`(n * (n - 3) + 2)`-edge-coloring. -/
theorem isCompletelyEdgeColorable_johnsonGraph_two_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (johnsonGraph (Fin n) 2).IsCompletelyEdgeColorable (n * (n - 3) + 2) := by
  have : NeZero n := ⟨by omega⟩
  exact isCompletelyEdgeColorable_johnsonGraph_fin_of_zmod
    (isCompleteEdgeColoring_evenDoubleBoxColoring hn heven)

/-- For every even `n ≥ 6`, the achromatic index of `johnsonGraph (Fin n) 2` is at least
`n * (n - 3) + 2`. -/
theorem lowerBound_johnsonGraph_two_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    ((n * (n - 3) + 2 : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex :=
  (isCompletelyEdgeColorable_johnsonGraph_two_even hn heven).le_achromaticIndex

/-! ### 2. Divisible-by-$6$ Modified Double-Box Coloring $\varphi_0$ -/

private lemma mod6to2_comp_mod6 {n : ℕ} (h6 : 6 ∣ n) (heven : Even n) (x : ZMod n) :
    ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (ZMod.castHom h6 (ZMod 6) x) =
      ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simp

private lemma mod6_of_castHom_eq_zero {n : ℕ} (h6 : 6 ∣ n) (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0) :
    ZMod.castHom h6 (ZMod 6) x = 0 ∨
      ZMod.castHom h6 (ZMod 6) x = 2 ∨
      ZMod.castHom h6 (ZMod 6) x = 4 := by
  have h := mod6to2_comp_mod6 h6 heven x
  rw [hx] at h
  generalize ha : ZMod.castHom h6 (ZMod 6) x = a at h
  fin_cases a <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact absurd h (by decide)

private lemma castHom_eq_zero_of_mod6_even {n : ℕ} (h6 : 6 ∣ n) (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom h6 (ZMod 6) x = 0 ∨
      ZMod.castHom h6 (ZMod 6) x = 2 ∨
      ZMod.castHom h6 (ZMod 6) x = 4) :
    ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0 := by
  rw [← mod6to2_comp_mod6 h6 heven x]
  rcases hx with h | h | h <;> rw [h] <;> decide

private lemma castHom_ne_zero_of_mod6_odd {n : ℕ} (h6 : 6 ∣ n) (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom h6 (ZMod 6) x = 1 ∨
      ZMod.castHom h6 (ZMod 6) x = 3 ∨
      ZMod.castHom h6 (ZMod 6) x = 5) :
    ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x ≠ 0 := by
  rw [← mod6to2_comp_mod6 h6 heven x]
  rcases hx with h | h | h <;> rw [h] <;> decide

/-- Target-index offset in `ZMod n` for the six special central edges of $\varphi_0$ across each
triple of consecutive double-boxes $\mathcal{DB}_{i(i + 1)}$, $\mathcal{DB}_{(i + 2)(i + 3)}$,
$\mathcal{DB}_{(i + 4)(i + 5)}$ ($i \equiv 0 \pmod 6$). -/
def dvdSixOffset {n : ℕ} (a : ZMod 6) (s : Bool) : ZMod n :=
  match a.val, s with
  | 0, false => 4
  | 0, true => 2
  | 2, false => 3
  | 2, true => -2
  | 4, false => -1
  | 4, true => -3
  | _, _ => 2

private lemma zmod6_cases (a : ZMod 6) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma dvdSixTarget_mem_boxVerts {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (a : ZMod 6)
    (s : Bool) {i₀ : ZMod n}
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) :
    i₀ + dvdSixOffset a s ≠ i₀ ∧ i₀ + dvdSixOffset a s ≠ evenPair heven i₀ := by
  have h2 : i₀ + (2 : ZMod n) ≠ i₀ ∧ i₀ + (2 : ZMod n) ≠ evenPair heven i₀ := by
    simpa using zmod_add_nat_mem_boxVerts heven (k := 2) (by omega) (by omega) hi₀
  rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> cases s
  · change i₀ + 4 ≠ i₀ ∧ i₀ + 4 ≠ evenPair heven i₀
    simpa using zmod_add_nat_mem_boxVerts heven (k := 4) (by omega) (by omega) hi₀
  · exact h2
  · exact h2
  · exact h2
  · change i₀ + 3 ≠ i₀ ∧ i₀ + 3 ≠ evenPair heven i₀
    simpa using zmod_add_nat_mem_boxVerts heven (k := 3) (by omega) (by omega) hi₀
  · change i₀ + (-2) ≠ i₀ ∧ i₀ + (-2) ≠ evenPair heven i₀
    simpa [sub_eq_add_neg] using
      zmod_sub_nat_mem_boxVerts heven (k := 2) (by omega) (by omega) hi₀
  · exact h2
  · exact h2
  · change i₀ + (-1) ≠ i₀ ∧ i₀ + (-1) ≠ evenPair heven i₀
    simpa [sub_eq_add_neg] using
      zmod_sub_nat_mem_boxVerts heven (k := 1) (by omega) (by omega) hi₀
  · change i₀ + (-3) ≠ i₀ ∧ i₀ + (-3) ≠ evenPair heven i₀
    simpa [sub_eq_add_neg] using
      zmod_sub_nat_mem_boxVerts heven (k := 3) (by omega) (by omega) hi₀
  · exact h2
  · exact h2

/-- Special color assignment in `Fin 3` (`0 = c, 1 = d, 2 = e`) for $\varphi_0$:
$\mathcal{DB}_{i(i + 1)}$ receives $\{c, d\}$, $\mathcal{DB}_{(i + 2)(i + 3)}$ receives $\{c, e\}$,
and $\mathcal{DB}_{(i + 4)(i + 5)}$ receives $\{d, e\}$. -/
def dvdSixColor (a : ZMod 6) (s : Bool) : Fin 3 :=
  match a.val, s with
  | 0, false => 0 | 0, true => 1
  | 2, false => 0 | 2, true => 2
  | 4, false => 1 | 4, true => 2
  | _, false => 0 | _, true => 1

/-- Designated target vertex in `boxVerts heven i₀` for $\varphi_0$ when `6 ∣ n`. -/
def dvdSixSpecTarget {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) (heven : Even n) (i₀ : ZMod n)
    (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0) (s : Bool) :
    boxVerts heven i₀ :=
  ⟨i₀ + dvdSixOffset (ZMod.castHom h6 (ZMod 6) i₀) s,
    dvdSixTarget_mem_boxVerts hn heven (ZMod.castHom h6 (ZMod 6) i₀) s hi₀⟩

/-- Special color assignment on `ZMod n × Bool` for $\varphi_0` when `6 ∣ n`. -/
def dvdSixSpecColor {n : ℕ} (h6 : 6 ∣ n) (i₀ : ZMod n) (s : Bool) : Fin 3 :=
  dvdSixColor (ZMod.castHom h6 (ZMod 6) i₀) s

/-- Explicit modified double-box edge-coloring $\varphi_0$ of `johnsonGraph (ZMod n) 2` using
$n(n - 3) + 3$ colors whenever `n ≥ 6` and `6 ∣ n`. -/
noncomputable def dvdSixDoubleBoxColoring {n : ℕ} (hn : 6 ≤ n) [NeZero n] (h6 : 6 ∣ n)
    (heven : Even n) :
    (johnsonGraph (ZMod n) 2).EdgeLabeling ((ZMod n × Fin (n - 3)) ⊕ Fin 3) :=
  doubleBoxColoring hn heven 3 (dvdSixSpecTarget hn h6 heven) (dvdSixSpecColor h6)

private lemma dvdSixColor_vals :
    dvdSixColor 0 false = 0 ∧ dvdSixColor 0 true = 1 ∧
    dvdSixColor 2 false = 0 ∧ dvdSixColor 2 true = 2 ∧
    dvdSixColor 4 false = 1 ∧ dvdSixColor 4 true = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma dvdSixOffset_vals {n : ℕ} :
    dvdSixOffset (n := n) 0 false = 4 ∧ dvdSixOffset (n := n) 0 true = 2 ∧
    dvdSixOffset (n := n) 2 false = 3 ∧ dvdSixOffset (n := n) 2 true = -2 ∧
    dvdSixOffset (n := n) 4 false = -1 ∧ dvdSixOffset (n := n) 4 true = -3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit verification of the six special-edge formulas defining $\varphi_0$ for every
`i : ZMod n` with `i ≡ 0 (mod 6)`:
- $\varphi_0(i(i + 1), i(i + 4)) = \varphi_0((i + 2)(i + 3), (i + 2)(i + 5)) = c$ (`Sum.inr 0`),
- $\varphi_0(i(i + 1), (i + 1)(i + 2)) = \varphi_0((i + 4)(i + 5), (i + 4)(i + 3)) = d$
  (`Sum.inr 1`),
- $\varphi_0((i + 2)(i + 3), (i + 3)i) = \varphi_0((i + 4)(i + 5), (i + 5)(i + 1)) = e$
  (`Sum.inr 2`),
together with exact endpoint identifications `(dvdSixSpecTarget ...).1`. -/
theorem dvdSixDoubleBoxColoring_special_edges {n : ℕ} (hn : 6 ≤ n) [NeZero n] (h6 : 6 ∣ n)
    (heven : Even n) (i : ZMod n) (hi6 : ZMod.castHom h6 (ZMod 6) i = 0) :
    let hi0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i = 0 := by
      rw [← ZMod.castHom_comp (by decide : 2 ∣ 6) h6, RingHom.comp_apply, hi6, map_zero]
    let hi2 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (i + 2) = 0 := by
      rw [← ZMod.castHom_comp (by decide : 2 ∣ 6) h6, RingHom.comp_apply, map_add, hi6, zero_add,
        map_ofNat]
      decide
    let hi4 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (i + 4) = 0 := by
      rw [← ZMod.castHom_comp (by decide : 2 ∣ 6) h6, RingHom.comp_apply, map_add, hi6, zero_add,
        map_ofNat]
      decide
    ((dvdSixSpecTarget hn h6 heven i hi0 false).1 = i + 4 ∧
      dvdSixDoubleBoxColoring hn h6 heven
        (doubleBoxEdge heven i false (dvdSixSpecTarget hn h6 heven i hi0 false)) = Sum.inr 0) ∧
    ((dvdSixSpecTarget hn h6 heven (i + 2) hi2 false).1 = i + 5 ∧
      dvdSixDoubleBoxColoring hn h6 heven
        (doubleBoxEdge heven (i + 2) false (dvdSixSpecTarget hn h6 heven (i + 2) hi2 false)) =
          Sum.inr 0) ∧
    ((dvdSixSpecTarget hn h6 heven i hi0 true).1 = i + 2 ∧
      dvdSixDoubleBoxColoring hn h6 heven
        (doubleBoxEdge heven i true (dvdSixSpecTarget hn h6 heven i hi0 true)) = Sum.inr 1) ∧
    ((dvdSixSpecTarget hn h6 heven (i + 4) hi4 false).1 = i + 3 ∧
      dvdSixDoubleBoxColoring hn h6 heven
        (doubleBoxEdge heven (i + 4) false (dvdSixSpecTarget hn h6 heven (i + 4) hi4 false)) =
          Sum.inr 1) ∧
    ((dvdSixSpecTarget hn h6 heven (i + 2) hi2 true).1 = i ∧
      dvdSixDoubleBoxColoring hn h6 heven
        (doubleBoxEdge heven (i + 2) true (dvdSixSpecTarget hn h6 heven (i + 2) hi2 true)) =
          Sum.inr 2) ∧
    ((dvdSixSpecTarget hn h6 heven (i + 4) hi4 true).1 = i + 1 ∧
      dvdSixDoubleBoxColoring hn h6 heven
        (doubleBoxEdge heven (i + 4) true (dvdSixSpecTarget hn h6 heven (i + 4) hi4 true)) =
          Sum.inr 2) := by
  intro hi0 hi2 hi4
  have hm2 : ZMod.castHom h6 (ZMod 6) (i + 2) = 2 := by rw [map_add, hi6, zero_add, map_ofNat]
  have hm4 : ZMod.castHom h6 (ZMod 6) (i + 4) = 4 := by rw [map_add, hi6, zero_add, map_ofNat]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [dvdSixSpecTarget, hi6, dvdSixOffset_vals.1]
  · rw [dvdSixDoubleBoxColoring, doubleBoxColoring_special, dvdSixSpecColor, hi6]
    rfl
  · simp only [dvdSixSpecTarget, hm2, dvdSixOffset_vals.2.2.1]; ring
  · rw [dvdSixDoubleBoxColoring, doubleBoxColoring_special, dvdSixSpecColor, hm2]
    rfl
  · simp [dvdSixSpecTarget, hi6, dvdSixOffset_vals.2.1]
  · rw [dvdSixDoubleBoxColoring, doubleBoxColoring_special, dvdSixSpecColor, hi6]
    rfl
  · simp only [dvdSixSpecTarget, hm4, dvdSixOffset_vals.2.2.2.2.1]; ring
  · rw [dvdSixDoubleBoxColoring, doubleBoxColoring_special, dvdSixSpecColor, hm4]
    rfl
  · simp only [dvdSixSpecTarget, hm2, dvdSixOffset_vals.2.2.2.1]; ring
  · rw [dvdSixDoubleBoxColoring, doubleBoxColoring_special, dvdSixSpecColor, hm2]
    rfl
  · simp only [dvdSixSpecTarget, hm4, dvdSixOffset_vals.2.2.2.2.2]; ring
  · rw [dvdSixDoubleBoxColoring, doubleBoxColoring_special, dvdSixSpecColor, hm4]
    rfl

private lemma dvdSix_castHom_dvdSixOffset {n : ℕ} (h6 : 6 ∣ n) (a : ZMod 6) (s : Bool) :
    ZMod.castHom h6 (ZMod 6) (dvdSixOffset (n := n) a s) =
      match a.val, s with
      | 0, false => 4 | 0, true => 2
      | 2, false => 3 | 2, true => 4
      | 4, false => 5 | 4, true => 3
      | _, _ => 2 := by
  have h2 : ZMod.castHom h6 (ZMod 6) (2 : ZMod n) = 2 := by rw [map_ofNat]
  rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> cases s
  · change ZMod.castHom h6 (ZMod 6) 4 = 4; rw [map_ofNat]
  · exact h2
  · exact h2
  · exact h2
  · change ZMod.castHom h6 (ZMod 6) 3 = 3; rw [map_ofNat]
  · change ZMod.castHom h6 (ZMod 6) (-2) = 4; rw [map_neg, map_ofNat]; decide
  · exact h2
  · exact h2
  · change ZMod.castHom h6 (ZMod 6) (-1) = 5; rw [map_neg, map_one]; decide
  · change ZMod.castHom h6 (ZMod 6) (-3) = 3; rw [map_neg, map_ofNat]; decide
  · exact h2
  · exact h2

private lemma dvdSixSpec_ne {n : ℕ} (h6 : 6 ∣ n) (i₀ : ZMod n) :
    dvdSixSpecColor h6 i₀ false ≠ dvdSixSpecColor h6 i₀ true := by
  dsimp only [dvdSixSpecColor]
  generalize ha : ZMod.castHom h6 (ZMod 6) i₀ = a
  fin_cases a <;> decide

private lemma dvdSixSpec_match {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) (heven : Even n)
    (i₁ : ZMod n) (hi₁ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₁ = 0) (s₁ : Bool)
    (i₂ : ZMod n) (hi₂ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₂ = 0) (s₂ : Bool)
    (hcol : dvdSixSpecColor h6 i₁ s₁ = dvdSixSpecColor h6 i₂ s₂)
    (hpair : specialVert heven i₁ s₁ (dvdSixSpecTarget hn h6 heven i₁ hi₁ s₁) =
      specialVert heven i₂ s₂ (dvdSixSpecTarget hn h6 heven i₂ hi₂ s₂)) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  let mod6 : ZMod n →+* ZMod 6 := ZMod.castHom h6 (ZMod 6)
  have ha₁ := mod6_of_castHom_eq_zero h6 heven hi₁
  have ha₂ := mod6_of_castHom_eq_zero h6 heven hi₂
  have hpr₁ : evenPair heven i₁ = i₁ + 1 := evenPair_eq_add_one_of_castHom_eq_zero heven hi₁
  have hpr₂ : evenPair heven i₂ = i₂ + 1 := evenPair_eq_add_one_of_castHom_eq_zero heven hi₂
  rw [specialVert_def, specialVert_def, pairSubtype_eq_iff] at hpair
  dsimp only [dvdSixSpecTarget, dvdSixSpecColor] at hcol hpair
  rcases ha₁ with h1 | h1 | h1 <;> rcases ha₂ with h2 | h2 | h2 <;>
    cases s₁ <;> cases s₂ <;>
    rw [h1, h2] at hcol hpair <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hpr₁, hpr₂, dvdSixColor_vals] at hcol hpair <;>
    first
    | exact absurd hcol (by decide)
    | (rcases hpair with ⟨hr, _⟩ | ⟨hrt, _⟩
       · first
         | exact ⟨hr, rfl⟩
         | exact ⟨add_right_cancel hr, rfl⟩
         | (have hm := congrArg mod6 hr
            dsimp only [mod6] at hm
            simp only [map_add, map_one, h1, h2] at hm
            exact absurd hm (by decide))
       · have hm := congrArg mod6 hrt
         dsimp only [mod6] at hm
         simp only [map_add, map_one, dvdSix_castHom_dvdSixOffset, h1, h2] at hm
         exact absurd hm (by decide))

/-- Whenever `n ≥ 6` and `6 ∣ n`, `dvdSixDoubleBoxColoring hn h6 heven` ($\varphi_0$) is a proper
edge-coloring of `johnsonGraph (ZMod n) 2`. -/
theorem isProperEdgeColoring_dvdSixDoubleBoxColoring {n : ℕ} (hn : 6 ≤ n) [NeZero n]
    (h6 : 6 ∣ n) (heven : Even n) :
    (johnsonGraph (ZMod n) 2).IsProperEdgeColoring (dvdSixDoubleBoxColoring hn h6 heven) :=
  isProperEdgeColoring_doubleBoxColoring hn heven 3 (dvdSixSpecTarget hn h6 heven)
    (dvdSixSpecColor h6) (fun i₀ _ ↦ dvdSixSpec_ne h6 i₀) (dvdSixSpec_match hn h6 heven)

/-- Whenever `n ≥ 6` and `6 ∣ n`, `dvdSixDoubleBoxColoring hn h6 heven` ($\varphi_0$) is a complete
proper edge-coloring of `johnsonGraph (ZMod n) 2` using $n(n - 3) + 3$ colors. -/
theorem isCompleteEdgeColoring_dvdSixDoubleBoxColoring {n : ℕ} (hn : 6 ≤ n) [NeZero n]
    (h6 : 6 ∣ n) (heven : Even n) :
    (johnsonGraph (ZMod n) 2).IsCompleteEdgeColoring (dvdSixDoubleBoxColoring hn h6 heven) := by
  let mod6 : ZMod n →+* ZMod 6 := ZMod.castHom h6 (ZMod 6)
  refine isCompleteEdgeColoring_doubleBoxColoring hn heven 3 (dvdSixSpecTarget hn h6 heven)
    (dvdSixSpecColor h6) (by decide) (fun i₀ _ ↦ dvdSixSpec_ne h6 i₀)
    (dvdSixSpec_match hn h6 heven) ?_ ?_
  · intro q₁ q₂ hne
    have h2m : mod6 (2 : ZMod n) = 2 := map_ofNat mod6 2
    have h4m : mod6 (4 : ZMod n) = 4 := map_ofNat mod6 4
    have h2_0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) 2 = 0 :=
      castHom_eq_zero_of_mod6_even h6 heven (Or.inr (Or.inl h2m))
    have h4_0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) 4 = 0 :=
      castHom_eq_zero_of_mod6_even h6 heven (Or.inr (Or.inr h4m))
    fin_cases q₁ <;> fin_cases q₂
    · exact absurd rfl hne
    · exact ⟨0, map_zero _, Or.inl ⟨by simp [dvdSixSpecColor, dvdSixColor_vals],
        by simp [dvdSixSpecColor, dvdSixColor_vals]⟩⟩
    · exact ⟨2, h2_0, Or.inl ⟨by simp [dvdSixSpecColor, mod6, h2m, dvdSixColor_vals],
        by simp [dvdSixSpecColor, mod6, h2m, dvdSixColor_vals]⟩⟩
    · exact ⟨0, map_zero _, Or.inr ⟨by simp [dvdSixSpecColor, dvdSixColor_vals],
        by simp [dvdSixSpecColor, dvdSixColor_vals]⟩⟩
    · exact absurd rfl hne
    · exact ⟨4, h4_0, Or.inl ⟨by simp [dvdSixSpecColor, mod6, h4m, dvdSixColor_vals],
        by simp [dvdSixSpecColor, mod6, h4m, dvdSixColor_vals]⟩⟩
    · exact ⟨2, h2_0, Or.inr ⟨by simp [dvdSixSpecColor, mod6, h2m, dvdSixColor_vals],
        by simp [dvdSixSpecColor, mod6, h2m, dvdSixColor_vals]⟩⟩
    · exact ⟨4, h4_0, Or.inr ⟨by simp [dvdSixSpecColor, mod6, h4m, dvdSixColor_vals],
        by simp [dvdSixSpecColor, mod6, h4m, dvdSixColor_vals]⟩⟩
    · exact absurd rfl hne
  · intro q r
    have hec_even : ∀ a : ZMod 6, mod6 r = a → a = 0 ∨ a = 2 ∨ a = 4 →
        evenCenter heven r = r := fun a hma ha ↦
      evenCenter_eq_self_of_castHom_eq_zero heven
        (castHom_eq_zero_of_mod6_even h6 heven (hma ▸ ha))
    have hec_odd : ∀ a : ZMod 6, mod6 r = a → a = 1 ∨ a = 3 ∨ a = 5 →
        evenCenter heven r = r - 1 := fun a hma ha ↦
      evenCenter_eq_sub_one_of_castHom_ne_zero heven
        (castHom_ne_zero_of_mod6_odd h6 heven (hma ▸ ha))
    have hit_cent_even : ∀ (a : ZMod 6) (s : Bool) (q' : Fin 3),
        mod6 r = a → a = 0 ∨ a = 2 ∨ a = 4 → dvdSixColor a s = q' →
        dvdSixSpecColor h6 (evenCenter heven r) s = q' := fun a s q' hma ha hq ↦ by
      dsimp only [dvdSixSpecColor]
      change dvdSixColor (mod6 (evenCenter heven r)) s = q'
      rw [hec_even a hma ha, hma, hq]
    have hit_cent_odd : ∀ (a a' : ZMod 6) (s : Bool) (q' : Fin 3),
        mod6 r = a → a = 1 ∨ a = 3 ∨ a = 5 → a - 1 = a' → dvdSixColor a' s = q' →
        dvdSixSpecColor h6 (evenCenter heven r) s = q' := fun a a' s q' hma ha ha' hq ↦ by
      dsimp only [dvdSixSpecColor]
      change dvdSixColor (mod6 (evenCenter heven r)) s = q'
      rw [hec_odd a hma ha, map_sub, map_one, hma, ha', hq]
    have hit_tgt : ∀ (d : ZMod n) (a0 : ZMod 6) (s0 : Bool) (q' : Fin 3),
        mod6 (r - d) = a0 → a0 = 0 ∨ a0 = 2 ∨ a0 = 4 →
        dvdSixColor a0 s0 = q' → dvdSixOffset (n := n) a0 s0 = d →
        ∃ (i₀ : ZMod n) (hi₀ : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀ = 0)
          (s : Bool), dvdSixSpecColor h6 i₀ s = q' ∧
            r = (dvdSixSpecTarget hn h6 heven i₀ hi₀ s).1 := by
      intro d a0 s0 q' hm ha0 hq ho
      refine ⟨r - d, castHom_eq_zero_of_mod6_even h6 heven (hm ▸ ha0), s0, ?_, ?_⟩
      · dsimp only [dvdSixSpecColor]; change dvdSixColor (mod6 (r - d)) s0 = q'; rw [hm, hq]
      · dsimp only [dvdSixSpecTarget]; change r = r - d + dvdSixOffset (mod6 (r - d)) s0
        rw [hm, ho]; ring
    have hmod := zmod6_cases (mod6 r)
    fin_cases q <;> rcases hmod with hma | hma | hma | hma | hma | hma
    · exact Or.inl ⟨false, hit_cent_even 0 false 0 hma (Or.inl rfl) dvdSixColor_vals.1⟩
    · exact Or.inl ⟨false, hit_cent_odd 1 0 false 0 hma (Or.inl rfl) (by decide) dvdSixColor_vals.1⟩
    · exact Or.inl ⟨false,
        hit_cent_even 2 false 0 hma (Or.inr (Or.inl rfl)) dvdSixColor_vals.2.2.1⟩
    · exact Or.inl ⟨false,
        hit_cent_odd 3 2 false 0 hma (Or.inr (Or.inl rfl)) (by decide) dvdSixColor_vals.2.2.1⟩
    · exact Or.inr (hit_tgt 4 0 false 0 (by rw [map_sub, map_ofNat, hma]; decide) (Or.inl rfl)
        dvdSixColor_vals.1 dvdSixOffset_vals.1)
    · exact Or.inr (hit_tgt 3 2 false 0 (by rw [map_sub, map_ofNat, hma]; decide)
        (Or.inr (Or.inl rfl)) dvdSixColor_vals.2.2.1 dvdSixOffset_vals.2.2.1)
    · exact Or.inl ⟨true, hit_cent_even 0 true 1 hma (Or.inl rfl) dvdSixColor_vals.2.1⟩
    · exact Or.inl ⟨true, hit_cent_odd 1 0 true 1 hma (Or.inl rfl) (by decide) dvdSixColor_vals.2.1⟩
    · exact Or.inr (hit_tgt 2 0 true 1 (by rw [map_sub, map_ofNat, hma]; decide) (Or.inl rfl)
        dvdSixColor_vals.2.1 dvdSixOffset_vals.2.1)
    · exact Or.inr (hit_tgt (-1) 4 false 1
        (by rw [sub_neg_eq_add, map_add, map_one, hma]; decide) (Or.inr (Or.inr rfl))
        dvdSixColor_vals.2.2.2.2.1 dvdSixOffset_vals.2.2.2.2.1)
    · exact Or.inl ⟨false,
        hit_cent_even 4 false 1 hma (Or.inr (Or.inr rfl)) dvdSixColor_vals.2.2.2.2.1⟩
    · exact Or.inl ⟨false, hit_cent_odd 5 4 false 1 hma (Or.inr (Or.inr rfl)) (by decide)
        dvdSixColor_vals.2.2.2.2.1⟩
    · exact Or.inr (hit_tgt (-2) 2 true 2
        (by rw [sub_neg_eq_add, map_add, map_ofNat, hma]; decide) (Or.inr (Or.inl rfl))
        dvdSixColor_vals.2.2.2.1 dvdSixOffset_vals.2.2.2.1)
    · exact Or.inr (hit_tgt (-3) 4 true 2
        (by rw [sub_neg_eq_add, map_add, map_ofNat, hma]; decide) (Or.inr (Or.inr rfl))
        dvdSixColor_vals.2.2.2.2.2 dvdSixOffset_vals.2.2.2.2.2)
    · exact Or.inl ⟨true,
        hit_cent_even 2 true 2 hma (Or.inr (Or.inl rfl)) dvdSixColor_vals.2.2.2.1⟩
    · exact Or.inl ⟨true,
        hit_cent_odd 3 2 true 2 hma (Or.inr (Or.inl rfl)) (by decide) dvdSixColor_vals.2.2.2.1⟩
    · exact Or.inl ⟨true,
        hit_cent_even 4 true 2 hma (Or.inr (Or.inr rfl)) dvdSixColor_vals.2.2.2.2.2⟩
    · exact Or.inl ⟨true, hit_cent_odd 5 4 true 2 hma (Or.inr (Or.inr rfl)) (by decide)
        dvdSixColor_vals.2.2.2.2.2⟩

/-- Whenever `n ≥ 6` and `6 ∣ n`, `johnsonGraph (Fin n) 2` admits a complete proper
`(n * (n - 3) + 3)`-edge-coloring. -/
theorem isCompletelyEdgeColorable_johnsonGraph_two_dvd_six {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    (johnsonGraph (Fin n) 2).IsCompletelyEdgeColorable (n * (n - 3) + 3) := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) h6)
  have : NeZero n := ⟨by omega⟩
  exact isCompletelyEdgeColorable_johnsonGraph_fin_of_zmod
    (isCompleteEdgeColoring_dvdSixDoubleBoxColoring hn h6 heven)

/-- Concrete `n = 6` instantiation: `johnsonGraph (Fin 6) 2` admits a `21`-complete proper
edge-coloring. -/
theorem isCompletelyEdgeColorable_johnsonGraph_fin_six_two_twentyOne :
    (johnsonGraph (Fin 6) 2).IsCompletelyEdgeColorable 21 := by
  simpa using isCompletelyEdgeColorable_johnsonGraph_two_dvd_six (n := 6) (by decide) (by decide)

/-- Whenever `n ≥ 6` and `6 ∣ n`, the achromatic index of `johnsonGraph (Fin n) 2` is at least
`n * (n - 3) + 3`. -/
theorem lowerBound_johnsonGraph_two_dvd_six {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    ((n * (n - 3) + 3 : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex :=
  (isCompletelyEdgeColorable_johnsonGraph_two_dvd_six hn h6).le_achromaticIndex

end MainLowerBounds

end Papers.arxiv_2608_05056
