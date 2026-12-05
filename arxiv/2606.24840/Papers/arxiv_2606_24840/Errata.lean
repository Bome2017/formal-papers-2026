module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.SymplecticColumns
public import Papers.arxiv_2606_24840.ExpandingGeneral
public import Papers.arxiv_2606_24840.InverseSingleBlock
public import Papers.arxiv_2606_24840.InverseBlockFactors

/-!
# Source Statement Notes: Counterexamples and Sharp Repairs

This module formalizes compiling counterexamples on canonical `TauCeti.BoundedSSYT` and
`Young.SymplecticTableau` carriers, together with the corresponding sharp repaired statements,
for the five source statement notes in
`azenhas_reduc-6-7-26v2-replace.tex` (`arXiv:2606.24840` v2;
Corollary 1 (a) at `\label{symplecticcolumn}`, `L279`, was updated in `v2` to
`SpT_{2n}(\varpi_1) = SST_{2n}(\varpi_1)`):

1. **Corollary 5 (1) (`\label{empty0}`, `L883`)**: counterexamples to
   `(1, 2, ..., l) = ∅` for even `2 ≤ l ≤ 2 * n` (starting at `n = 1, l = 2`), together with
   the sharp conjunction `T.rem = List.range' 1 l ∧ T.red.1.colList = []`.
2. **Worked example after Theorem `\label{thm:noconsecutive}`, Item (3) (`L1290–1300`)**:
   verification that the printed `W_{12}` has cardinality `14 ≠ 12`, disagrees with
   `W_{10} ∪ {25, 26}`, and expands to height `20 ≠ 18`, together with the repaired 12-element pool
   stopping at `24` and height-18 tableau.
3. **Worked example after Theorem `\label{lem:reductionsurj2}`, Item (3) (`L1724–1731`)**:
   verification that with `l₁ = 4, l₂ = 4`, the printed `l_{t+1} = l - t - 8 = 0` contradicts
   `16 - 6 - 8 = 2 ≠ 0` and the printed column (omitting `(21, 22)`) has length `14 ≠ 16`,
   together with the repaired height-16 tableau.
4. **Single-block Theorems `\label{thm:xA}` (`L1350–1404`) and `\label{thm:xAy}` (`L1488–1588`) at
   `t₁ = 0`**: verification that when `t₁ = 0` (`A₁` empty, allowed by `2 ≤ t₁ + p₀` and
   `2 ≤ t₁ + p₀ + p₁`, with `L1404` stating `t₁ = 0` recovers Theorem `\ref{thm:noconsecutive}`),
   the odd parameter `a₁` does not appear in `a`, so both `a₁ ≥ t₁ + 2p₀ + 1` and the
   `a₁`-dependent formulas for `tilde_l₁` and `y₀` fail on genuine symplectic columns in
   `SpT_8(ϖ_2)`, together with the sharp nonempty-block (`2 ≤ t₁`) theorems and empty-block
   (`t₁ = 0`) corollaries.
5. **Post-block upper endpoints in Theorem `\label{thm:intervals}` (`L1964–1967`, formerly
   `\label{thm:reductionfactos}`)**: verification that the printed post-block intervals
   `(a_j + 1 + t_j - 1, ..., a_j + 1 + t_j - 1 + l_{j+1})` have inclusive upper endpoint
   `a_j + t_j + l_{j+1}` (length `l_{j+1} + 1` rather than `l_{j+1}`), failing both target height
   `l` and `redCol T = a` on genuine 2-block columns, together with the sharp repaired
   `expandBlockFactors` formula.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. Corollary 5 (1) (`\label{empty0}`, L883) -/

/-- Counterexample at `n = 1, l = 2` for Corollary 5 (1) (`\label{empty0}`, `L883` of
`azenhas_reduc-6-7-26v2-replace.tex`): `T = (1, 2) ∈ SST_2(ϖ_2)` satisfies `T.rem = [1, 2] ≠ []`
and `T.rem ≠ T.red.1.colList`, refuting `(1, ..., l) = red(1, ..., l) = ∅`. -/
theorem erratum_empty0_one_counterexample :
    ∃ T : BoundedSSYT (2 * 1) (YoungDiagram.vertical 2),
      T.colList = [1, 2] ∧ T.rem = [1, 2] ∧ T.rem ≠ [] ∧
      T.red.1.colList = [] ∧ T.rem ≠ T.red.1.colList := by
  let T : BoundedSSYT (2 * 1) (YoungDiagram.vertical 2) :=
    ofColList (n := 1) (l := 2) (a := [1, 2]) (by decide)
  have hcol : T.colList = [1, 2] := colList_ofColList _
  have hrem : T.rem = [1, 2] := by
    rw [BoundedSSYT.rem_def, hcol]
    simpa [List.range'] using (empty0_one (l := 2) (by decide)).1
  have hred : T.red.1.colList = [] := by
    rw [BoundedSSYT.colList_red, hcol]
    simpa [List.range'] using (empty0_one (l := 2) (by decide)).2
  exact ⟨T, hcol, hrem, by simp [hrem], hred, by simp [hrem, hred]⟩

/-- Parametric counterexample for Corollary 5 (1) (`\label{empty0}`, `L883`) across all even
`2 ≤ l ≤ 2 * n`: `(1, ..., l)` has nonempty removal word `List.range' 1 l ≠ []` distinct from
`T.red.1.colList = []`. -/
theorem erratum_empty0_one_counterexample_family {n l : ℕ}
    (hl2 : 2 ≤ l) (hle : l ≤ 2 * n) (hl_even : Even l) :
    let T := ofColList (isStrictBoundedColumn_range'_one hle)
    T.rem = List.range' 1 l ∧ T.rem ≠ [] ∧ T.red.1.colList = [] ∧
      T.rem ≠ T.red.1.colList := by
  intro T
  rcases empty0_one_tableau hle hl_even with ⟨hrem, hred⟩
  have hne : List.range' 1 l ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_range', List.length_nil] at hlen
    omega
  refine ⟨hrem, ?_, hred, ?_⟩
  · dsimp only [T]; rw [hrem]; exact hne
  · dsimp only [T]; rw [hred, hrem]; exact hne

/-- Sharp conjunction for the initial even-height column `(1, 2, ..., l)` (`\label{empty0}` (1),
`L883`): for every `l ≤ 2 * n` even, `T = (1, 2, ..., l)` satisfies
`T.rem = (1, 2, ..., l) ∧ T.red.1.colList = []`. -/
theorem erratum_empty0_one_repair {n l : ℕ} (hle : l ≤ 2 * n) (hl_even : Even l) :
    let T := ofColList (isStrictBoundedColumn_range'_one hle)
    T.rem = List.range' 1 l ∧ T.red.1.colList = [] :=
  empty0_one_tableau hle hl_even

/-! ### 2. Worked Example after `\label{thm:noconsecutive}`, Item (3) (L1290–1300) -/

/-- Counterexample and refutation of the 14-element printed pool in Item (3) of the worked example
after `\label{thm:noconsecutive}` (`L1290–1300` of `azenhas_reduc-6-7-26v2-replace.tex`,
`n = 15, l = 18`, `a' = [2, 6, 7, 9, 14, 16]`, `t' = 6`, target `l - t' = 12`): the printed
`W_printed` has length `14 ≠ 12`, disagrees with `W₁₀ ∪ {25, 26}` (since `21`..`24` are outside
`W₁₀ ∪ {25, 26}`), and gives a column of length `20 ≠ 18` whose removal word has length
`14 ≠ 12`. -/
theorem erratum_example_L717_three_counterexample :
    let a' := [2, 6, 7, 9, 14, 16]
    let W₁₀ := [3, 4, 11, 12, 17, 18, 19, 20, 25, 26]
    let W_printed := [3, 4, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
    let T_printed :=
      [2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
    W_printed.length = 14 ∧ W_printed.length ≠ 12 ∧
      (21 ∈ W_printed ∧ 21 ∉ W₁₀ ++ [25, 26]) ∧
      T_printed.length = 20 ∧ T_printed.length ≠ 18 ∧
      (∀ T : BoundedSSYT (2 * 15) (YoungDiagram.vertical 18), T.colList ≠ T_printed) ∧
      ∃ T₂₀ : BoundedSSYT (2 * 15) (YoungDiagram.vertical 20),
        T₂₀.colList = T_printed ∧ T₂₀.rem = W_printed ∧ T₂₀.rem.length = 14 ∧
        T₂₀.red.1.colList = a' := by
  intro a' W₁₀ W_printed T_printed
  let T₂₀ : BoundedSSYT (2 * 15) (YoungDiagram.vertical 20) :=
    ofColList (n := 15) (l := 20) (a := T_printed) (by decide)
  have hcol20 : T₂₀.colList = T_printed := colList_ofColList _
  have hrem20 : T₂₀.rem = W_printed := by
    rw [BoundedSSYT.rem_def, hcol20]; decide
  have hred20 : T₂₀.red.1.colList = a' := by
    rw [BoundedSSYT.colList_red, hcol20]; decide
  refine ⟨rfl, by decide, ⟨by decide, by decide⟩, rfl, by decide, ?_, ?_⟩
  · intro T heq
    have hlen := T.length_colList
    rw [heq] at hlen
    exact absurd hlen (by decide)
  · exact ⟨T₂₀, hcol20, hrem20, by rw [hrem20]; decide, hred20⟩

/-- Sharp repair for Item (3) after `\label{thm:noconsecutive}` (`L1290–1300`, `n = 15, l = 18,
t' = 6`): stopping the greedy prefix of `freePool 15 a'` at `12` entries stops at `24`, giving
`expPool 15 18 a'` of length `12` and the height-`18` tableau `T` with `T.redSigma` equal to
`⟨⟨6, _⟩, G'⟩`. -/
theorem erratum_example_L717_three_repair :
    let a' := [2, 6, 7, 9, 14, 16]
    let W₁₂ := [3, 4, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24]
    let T_col := [2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    expPool 15 18 a' = W₁₂ ∧ W₁₂.length = 12 ∧ expCol 15 18 a' = T_col ∧
      ∃ (G' : SymplecticTableau 15 (YoungDiagram.vertical 6))
        (T : BoundedSSYT (2 * 15) (YoungDiagram.vertical 18)),
        G'.1.colList = a' ∧ T.colList = T_col ∧ T.rem = W₁₂ ∧ T.rem.length = 12 ∧
        T.red.1.colList = a' ∧ T = expColTableau (n := 15) (l := 18) (t := 6)
          (by decide) (by decide) (by decide) G' := by
  intro a' W₁₂ T_col
  have ha'_strict : IsStrictBoundedColumn 15 6 a' := by decide
  have ha'_sym : IsSymplecticCol a' := by decide
  let G' : SymplecticTableau 15 (YoungDiagram.vertical 6) :=
    (SymplecticTableau.colEquiv 15 6).symm ⟨a', ha'_strict, ha'_sym⟩
  have hG' : G'.1.colList = a' := by simp [G']
  let T : BoundedSSYT (2 * 15) (YoungDiagram.vertical 18) :=
    expColTableau (n := 15) (l := 18) (t := 6) (by decide) (by decide) (by decide) G'
  have hexp_pool : expPool 15 18 a' = W₁₂ := by decide
  have hexp_col : expCol 15 18 a' = T_col := by decide
  have hcolT : T.colList = T_col := by
    rw [colList_expColTableau, hG', hexp_col]
  have hremT : T.rem = W₁₂ := by
    rw [rem_expColTableau, hG', hexp_pool]
  have hredT : T.red.1.colList = a' := by
    rw [red_colList_expColTableau, hG']
  exact ⟨hexp_pool, rfl, hexp_col, G', T, hG', hcolT, hremT, by rw [hremT]; rfl, hredT, rfl⟩

/-! ### 3. Worked Example after `\label{lem:reductionsurj2}`, Item (3) (L1724–1731) -/

/-- Counterexample and refutation of the printed tail width and 14-entry two-block column in Item
(3) of the worked example after `\label{lem:reductionsurj2}` (`L1724–1731` of
`azenhas_reduc-6-7-26v2-replace.tex`, `n = 12, l = 16, t = 6`, `a = [9, 10, 11, 12, 19, 20]`):
with `l₁ = 4` and `l₂ = 4`, the printed formula `l_{t+1} = l - t - 8 = 0` fails since
`16 - 6 - 8 = 2 ≠ 0`, and omitting `(21, 22)` yields a printed column of length `14 ≠ 16` that
does not inhabit `BoundedSSYT 24 (YoungDiagram.vertical 16)` (reducing in `vertical 14` with
removal length `8 ≠ 10`). -/
theorem erratum_example_L1145_three_counterexample :
    let a := [9, 10, 11, 12, 19, 20]
    let T_printed := [1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20]
    16 - 6 - 8 = 2 ∧ 16 - 6 - 8 ≠ 0 ∧
      T_printed.length = 14 ∧ T_printed.length ≠ 16 ∧
      (∀ T : BoundedSSYT (2 * 12) (YoungDiagram.vertical 16), T.colList ≠ T_printed) ∧
      ∃ T₁₄ : BoundedSSYT (2 * 12) (YoungDiagram.vertical 14),
        T₁₄.colList = T_printed ∧ T₁₄.rem.length = 8 ∧ T₁₄.rem.length ≠ 10 ∧
        T₁₄.red.1.colList = a := by
  intro a T_printed
  let T₁₄ : BoundedSSYT (2 * 12) (YoungDiagram.vertical 14) :=
    ofColList (n := 12) (l := 14) (a := T_printed) (by decide)
  have hcol14 : T₁₄.colList = T_printed := colList_ofColList _
  have hrem14 : T₁₄.rem.length = 8 := by
    rw [BoundedSSYT.rem_def, hcol14]; decide
  have hred14 : T₁₄.red.1.colList = a := by
    rw [BoundedSSYT.colList_red, hcol14]; decide
  refine ⟨rfl, by decide, rfl, by decide, ?_, T₁₄, hcol14, hrem14, by omega, hred14⟩
  intro T heq
  have hlen := T.length_colList
  rw [heq] at hlen
  exact absurd hlen (by decide)

/-- Sharp repair for Item (3) after `\label{lem:reductionsurj2}` (`L1724–1731`, `n = 12, l = 16`,
`a = [9, 10, 11, 12, 19, 20]`): with `l₁ = 4, l₂ = 4`, the trailing width is
`l_tail = 16 - 6 - 8 = 2`, so appending `[21, 22]` gives `expCol 12 16 a` of length `16` and
realizes the inverse reduction in `BoundedSSYT (2 * 12) (YoungDiagram.vertical 16)`. -/
theorem erratum_example_L1145_three_repair :
    let a := [9, 10, 11, 12, 19, 20]
    let W_repaired := [1, 2, 3, 4, 13, 14, 15, 16, 21, 22]
    let T_repaired := [1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22]
    expPool 12 16 a = W_repaired ∧ W_repaired.length = 10 ∧ expCol 12 16 a = T_repaired ∧
      ∃ (G : SymplecticTableau 12 (YoungDiagram.vertical 6))
        (T : BoundedSSYT (2 * 12) (YoungDiagram.vertical 16)),
        G.1.colList = a ∧ T.colList = T_repaired ∧ T.rem = W_repaired ∧ T.rem.length = 10 ∧
        T.red.1.colList = a ∧ T = expColTableau (n := 12) (l := 16) (t := 6)
          (by decide) (by decide) (by decide) G := by
  intro a W_repaired T_repaired
  have ha_strict : IsStrictBoundedColumn 12 6 a := by decide
  have ha_sym : IsSymplecticCol a := by decide
  let G : SymplecticTableau 12 (YoungDiagram.vertical 6) :=
    (SymplecticTableau.colEquiv 12 6).symm ⟨a, ha_strict, ha_sym⟩
  have hG : G.1.colList = a := by simp [G]
  let T : BoundedSSYT (2 * 12) (YoungDiagram.vertical 16) :=
    expColTableau (n := 12) (l := 16) (t := 6) (by decide) (by decide) (by decide) G
  have hexp_pool : expPool 12 16 a = W_repaired := by decide
  have hexp_col : expCol 12 16 a = T_repaired := by decide
  have hcolT : T.colList = T_repaired := by
    rw [colList_expColTableau, hG, hexp_col]
  have hremT : T.rem = W_repaired := by
    rw [rem_expColTableau, hG, hexp_pool]
  have hredT : T.red.1.colList = a := by
    rw [red_colList_expColTableau, hG]
  exact ⟨hexp_pool, rfl, hexp_col, G, T, hG, hcolT, hremT, by rw [hremT]; rfl, hredT, rfl⟩

/-! ### 4. Theorems `\label{thm:xA}` (L1350–1404) and `\label{thm:xAy}` (L1488–1588) at `t₁ = 0` -/

/-- Counterexample for the empty-block (`t₁ = 0`) boundary case of Theorem `\label{thm:xA}`
(`L1350–1404` of `azenhas_reduc-6-7-26v2-replace.tex`, where `2 ≤ t₁ + p₀` allows `t₁ = 0` and
`L1404` claims `t₁ = 0` recovers Theorem `\ref{thm:noconsecutive}` with `tilde_l₁ = l - p₀`). At
`n = 4, l = 4, t₁ = 0, p₀ = 2`, `xs = [4, 6]`, `G` is a genuine symplectic column in
`SymplecticTableau 4 (YoungDiagram.vertical 2)` satisfying `2 ≤ t₁ + p₀ ≤ min l (2 * n - l)`,
`Even (l - (t₁ + p₀))`, and `s(x_i) ∉ G.1.colList`, with `G.1.colList = xs ++ List.range' a₁ 0`
for every `a₁`. Odd `a₁ = 1` refutes `t₁ + 2 * p₀ + 1 ≤ a₁` (`5 ≤ 1`), while odd `a₁ = 5` gives
`tilde_l₁ = 0 ≠ 2 = l - p₀` and unsorted `T_printed = [4, 6, 5, 6]`, which cannot represent any
tableau in `BoundedSSYT 8 (YoungDiagram.vertical 4)`. -/
theorem erratum_single_block_t_zero_left_counterexample :
    let xs := [4, 6]
    ∃ G : SymplecticTableau 4 (YoungDiagram.vertical 2),
      2 ≤ 0 + 2 ∧ 0 + 2 ≤ min 4 (2 * 4 - 4) ∧ Even (4 - (0 + 2)) ∧ Even 0 ∧
      xs.length = 2 ∧
      (∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList) ∧
      (G.1.colList = xs ++ List.range' 1 0 ∧ ¬ Even 1 ∧ ¬ (0 + 2 * 2 + 1 ≤ 1)) ∧
      (let a₁ := 5
       let tilde_l₁ := min (a₁ - 0 - 2 * 2 - 1) (4 - 0 - 2)
       let tilde_l_tail := 4 - 0 - 2 - tilde_l₁
       let T_printed := wordExpand 1 xs tilde_l₁ ++ List.range' a₁ 0 ++
         List.range' (a₁ + 0) tilde_l_tail
       G.1.colList = xs ++ List.range' a₁ 0 ∧ ¬ Even a₁ ∧ 0 + 2 * 2 + 1 ≤ a₁ ∧
       tilde_l₁ = 0 ∧ tilde_l₁ ≠ 4 - 2 ∧
       T_printed = [4, 6, 5, 6] ∧ ¬ T_printed.Pairwise (· < ·) ∧
       (∀ T : BoundedSSYT (2 * 4) (YoungDiagram.vertical 4), T.colList ≠ T_printed) ∧
       expCol 4 4 G.1.colList = [1, 2, 4, 6]) := by
  intro xs
  have hstrict : IsStrictBoundedColumn 4 2 xs := by decide
  have hsym : IsSymplecticCol xs := by decide
  let G : SymplecticTableau 4 (YoungDiagram.vertical 2) :=
    (SymplecticTableau.colEquiv 4 2).symm ⟨xs, hstrict, hsym⟩
  have hG : G.1.colList = xs := by simp [G]
  refine ⟨G, by decide, by decide, by decide, by decide, rfl, ?_, ?_, ?_⟩
  · rw [hG]; decide
  · rw [hG]; exact ⟨rfl, by decide, by decide⟩
  · dsimp only
    rw [hG]
    refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro T heq
    have hpair := T.pairwise_lt_colList
    rw [heq] at hpair
    exact absurd hpair (by decide)

/-- Counterexample for the empty-block (`t₁ = 0`) boundary case of Theorem `\label{thm:xAy}`
(`L1488–1588` of `azenhas_reduc-6-7-26v2-replace.tex`, where `2 ≤ t₁ + p₀ + p₁` allows `t₁ = 0`).
At `n = 4, l = 4, t₁ = 0, p₀ = 1, p₁ = 1`, `xs = [4], ys = [6]`, `G` is a genuine symplectic column
in `SymplecticTableau 4 (YoungDiagram.vertical 2)` satisfying all hypotheses at `t₁ = 0`. Odd
`a₁ = 1` refutes `t₁ + 2 * p₀ + 1 ≤ a₁` (`3 ≤ 1`), while odd `a₁ = 3` (`3 ≤ 3`) gives
`tilde_l₁ = 0`, `y₀ = 2`, `tilde_l₂ = 2`, and unsorted `T_printed = [4, 3, 4, 6]`, which cannot
represent any tableau in `BoundedSSYT 8 (YoungDiagram.vertical 4)`. -/
theorem erratum_single_block_t_zero_two_sided_counterexample :
    let xs := [4]
    let ys := [6]
    ∃ G : SymplecticTableau 4 (YoungDiagram.vertical 2),
      2 ≤ 0 + 1 + 1 ∧ 0 + 1 + 1 ≤ min 4 (2 * 4 - 4) ∧ Even (4 - (0 + 1 + 1)) ∧ Even 0 ∧
      xs.length = 1 ∧ ys.length = 1 ∧
      (∀ x ∈ xs, Nat.paritySwap x ∉ G.1.colList) ∧
      (∀ y ∈ ys, Nat.paritySwap y ∉ G.1.colList) ∧
      (G.1.colList = xs ++ List.range' 1 0 ++ ys ∧ ¬ Even 1 ∧ ¬ (0 + 2 * 1 + 1 ≤ 1)) ∧
      (let a₁ := 3
       let tilde_l₁ := min (a₁ - 0 - 2 * 1 - 1) (4 - 0 - 1 - 1)
       let y₀ := a₁ + 0 - 1
       let tilde_l₂ := 4 - 0 - 1 - 1 - tilde_l₁
       let T_printed := wordExpand 1 xs tilde_l₁ ++ List.range' a₁ 0 ++
         wordExpand (y₀ + 1) ys tilde_l₂
       G.1.colList = xs ++ List.range' a₁ 0 ++ ys ∧ ¬ Even a₁ ∧ 0 + 2 * 1 + 1 ≤ a₁ ∧
       tilde_l₁ = 0 ∧ y₀ = 2 ∧ tilde_l₂ = 2 ∧
       T_printed = [4, 3, 4, 6] ∧ ¬ T_printed.Pairwise (· < ·) ∧
       (∀ T : BoundedSSYT (2 * 4) (YoungDiagram.vertical 4), T.colList ≠ T_printed) ∧
       expCol 4 4 G.1.colList = [1, 2, 4, 6]) := by
  intro xs ys
  have hstrict : IsStrictBoundedColumn 4 2 [4, 6] := by decide
  have hsym : IsSymplecticCol [4, 6] := by decide
  let G : SymplecticTableau 4 (YoungDiagram.vertical 2) :=
    (SymplecticTableau.colEquiv 4 2).symm ⟨[4, 6], hstrict, hsym⟩
  have hG : G.1.colList = [4, 6] := by simp [G]
  refine ⟨G, by decide, by decide, by decide, by decide, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hG]; decide
  · rw [hG]; decide
  · rw [hG]; exact ⟨rfl, by decide, by decide⟩
  · dsimp only
    rw [hG]
    refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, by decide⟩
    intro T heq
    have hpair := T.pairwise_lt_colList
    rw [heq] at hpair
    exact absurd hpair (by decide)

/-- Sharp repair for the `t₁ = 0` boundary case of `\label{thm:xA}` (`L1350–1404`) and
`\label{thm:xAy}` (`L1488–1588`) on `[4, 6]` (`n = 4, l = 4, p₀ = 2` and `p₀ = 1, p₁ = 1`): both
`cor_left_word_empty_block` and `cor_two_sided_empty_block` avoid the unconstrained parameter `a₁`
and recover `wordExpand 1 [4, 6] 2 = [1, 2, 4, 6] = expCol 4 4 [4, 6]`. -/
theorem erratum_single_block_t_zero_repair :
    let a := [4, 6]
    let T_repaired := [1, 2, 4, 6]
    wordExpand 1 a (4 - 2) = T_repaired ∧
    wordExpand 1 ([4] ++ [6]) (4 - (1 + 1)) = T_repaired ∧
    expCol 4 4 a = T_repaired ∧
    ∃ (G : SymplecticTableau 4 (YoungDiagram.vertical 2))
      (T : BoundedSSYT (2 * 4) (YoungDiagram.vertical 4)),
      G.1.colList = a ∧ T.colList = T_repaired ∧ T.rem = [1, 2] ∧
      T.red.1.colList = a ∧ T = expColTableau (n := 4) (l := 4) (t := 2)
        (by decide) (by decide) (by decide) G := by
  intro a T_repaired
  have hstrict : IsStrictBoundedColumn 4 2 a := by decide
  have hsym : IsSymplecticCol a := by decide
  let G : SymplecticTableau 4 (YoungDiagram.vertical 2) :=
    (SymplecticTableau.colEquiv 4 2).symm ⟨a, hstrict, hsym⟩
  have hG : G.1.colList = a := by simp [G]
  let T : BoundedSSYT (2 * 4) (YoungDiagram.vertical 4) :=
    expColTableau (n := 4) (l := 4) (t := 2) (by decide) (by decide) (by decide) G
  have hcolT : T.colList = T_repaired := by
    rw [colList_expColTableau, hG]; decide
  have hremT : T.rem = [1, 2] := by
    rw [rem_expColTableau, hG]; decide
  have hredT : T.red.1.colList = a := by
    rw [red_colList_expColTableau, hG]
  exact ⟨by decide, by decide, by decide, G, T, hG, hcolT, hremT, hredT, rfl⟩

/-! ### 5. Post-Block Upper Endpoints in Theorem `\label{thm:intervals}` (L1964–1967) -/

/-- Counterexample for the printed post-block upper endpoints `a_j + 1 + t_j - 1 + l_{j+1}` in
Theorem `\label{thm:intervals}` (`L1964–1967` of `azenhas_reduc-6-7-26v2-replace.tex`, formerly
`\label{thm:reductionfactos}`): for `n = 12, l = 16, k = 2`, `blks = [(9, 2), (17, 4)]`,
`a = [9, 10, 17, 18, 19, 20]`, `G` satisfies every hypothesis of the `k`-block theorem with
`l₁ = 6`, `l₂ = 2`, and `l_tail = 2`, yet the inclusive intervals `[a₁ + t₁ .. a₁ + t₁ + l₂] =
[11, 12, 13]` and `[a₂ + t₂ .. a₂ + t₂ + l_tail] = [21, 22, 23]` produce `T_printed` of length
`18 ≠ 16`, which cannot inhabit `BoundedSSYT 24 (YoungDiagram.vertical 16)` and reduces in
`vertical 18` to `[9, 10, 13, 17, 18, 23] ≠ a`. -/
theorem erratum_thm_intervals_endpoint_counterexample :
    let blks : List (ℕ × ℕ) := [(9, 2), (17, 4)]
    let a := [9, 10, 17, 18, 19, 20]
    let l₁ := factorWidth blks 16 0
    let l₂ := factorWidth blks 16 1
    let l_tail := factorWidth blks 16 2
    let seg₁_printed := List.range' (9 + 1 + 2 - 1) ((9 + 1 + 2 - 1 + l₂) - (9 + 1 + 2 - 1) + 1)
    let seg₂_printed :=
      List.range' (17 + 1 + 4 - 1) ((17 + 1 + 4 - 1 + l_tail) - (17 + 1 + 4 - 1) + 1)
    let T_printed := List.range' 1 l₁ ++ List.range' 9 2 ++ seg₁_printed ++
      List.range' 17 4 ++ seg₂_printed
    ∃ G : SymplecticTableau 12 (YoungDiagram.vertical (blockTotalLen blks)),
      blks ≠ [] ∧
      (∀ p ∈ blks, ¬ Even p.1 ∧ Even p.2 ∧ 2 ≤ p.2) ∧
      (∀ j (hj : j + 1 < blks.length), blks[j].1 + blks[j].2 + 2 ≤ blks[j + 1].1) ∧
      blockTotalLen blks ≤ min 16 (2 * 12 - 16) ∧ Even (16 - blockTotalLen blks) ∧
      G.1.colList = blks.flatMap (fun p ↦ List.range' p.1 p.2) ∧ G.1.colList = a ∧
      l₁ = 6 ∧ l₂ = 2 ∧ l_tail = 2 ∧
      seg₁_printed = [11, 12, 13] ∧ seg₂_printed = [21, 22, 23] ∧
      T_printed.length = 18 ∧ T_printed.length ≠ 16 ∧
      (∀ T : BoundedSSYT (2 * 12) (YoungDiagram.vertical 16), T.colList ≠ T_printed) ∧
      ∃ T₁₈ : BoundedSSYT (2 * 12) (YoungDiagram.vertical 18),
        T₁₈.colList = T_printed ∧ T₁₈.red.1.colList = [9, 10, 13, 17, 18, 23] ∧
        T₁₈.red.1.colList ≠ a := by
  intro blks a l₁ l₂ l_tail seg₁_printed seg₂_printed T_printed
  have hstrict : IsStrictBoundedColumn 12 (blockTotalLen blks) a := by decide
  have hsym : IsSymplecticCol a := by decide
  let G : SymplecticTableau 12 (YoungDiagram.vertical (blockTotalLen blks)) :=
    (SymplecticTableau.colEquiv 12 (blockTotalLen blks)).symm ⟨a, hstrict, hsym⟩
  have hG : G.1.colList = a := by simp [G]
  let T₁₈ : BoundedSSYT (2 * 12) (YoungDiagram.vertical 18) :=
    ofColList (n := 12) (l := 18) (a := T_printed) (by decide)
  have hcol18 : T₁₈.colList = T_printed := colList_ofColList _
  have hred18 : T₁₈.red.1.colList = [9, 10, 13, 17, 18, 23] := by
    rw [BoundedSSYT.colList_red, hcol18]; decide
  refine ⟨G, by decide, by decide, ?_, by decide, by decide, ?_, hG,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    T₁₈, hcol18, hred18, by rw [hred18]; decide⟩
  · intro j hj
    have hj0 : j = 0 := by simp [blks] at hj; omega
    subst hj0
    simp [blks]
  · rw [hG]; rfl
  · intro T heq
    have hlen := T.length_colList
    rw [heq] at hlen
    exact absurd hlen (by decide)

/-- Sharp repair for the post-block upper endpoints of Theorem `\label{thm:intervals}`
(`L1964–1967` of `azenhas_reduc-6-7-26v2-replace.tex`, formerly `\label{thm:reductionfactos}`) on
`blks = [(9, 2), (17, 4)]` at `n = 12, l = 16`: using `List.range' (a_j + t_j) l_{j+1}` (inclusive
upper endpoint `a_j + t_j + l_{j+1} - 1`) in `expandBlockFactors` yields `[11, 12]` and `[21, 22]`,
giving height `16` and `T.red.1.colList = [9, 10, 17, 18, 19, 20]`. -/
theorem erratum_thm_intervals_endpoint_repair :
    let blks : List (ℕ × ℕ) := [(9, 2), (17, 4)]
    let a := [9, 10, 17, 18, 19, 20]
    let T_repaired := [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22]
    expandBlockFactors blks 16 = T_repaired ∧ expCol 12 16 a = T_repaired ∧
    ∃ (G : SymplecticTableau 12 (YoungDiagram.vertical 6))
      (T : BoundedSSYT (2 * 12) (YoungDiagram.vertical 16)),
      G.1.colList = a ∧ T.colList = T_repaired ∧
      T.rem = [1, 2, 3, 4, 5, 6, 11, 12, 21, 22] ∧
      T.red.1.colList = a ∧ T = expColTableau (n := 12) (l := 16) (t := 6)
        (by decide) (by decide) (by decide) G := by
  intro blks a T_repaired
  have hstrict : IsStrictBoundedColumn 12 6 a := by decide
  have hsym : IsSymplecticCol a := by decide
  let G : SymplecticTableau 12 (YoungDiagram.vertical 6) :=
    (SymplecticTableau.colEquiv 12 6).symm ⟨a, hstrict, hsym⟩
  have hG : G.1.colList = a := by simp [G]
  let T : BoundedSSYT (2 * 12) (YoungDiagram.vertical 16) :=
    expColTableau (n := 12) (l := 16) (t := 6) (by decide) (by decide) (by decide) G
  have hcolT : T.colList = T_repaired := by
    rw [colList_expColTableau, hG]; decide
  have hremT : T.rem = [1, 2, 3, 4, 5, 6, 11, 12, 21, 22] := by
    rw [rem_expColTableau, hG]; decide
  have hredT : T.red.1.colList = a := by
    rw [red_colList_expColTableau, hG]
  exact ⟨by decide, by decide, G, T, hG, hcolT, hremT, hredT, rfl⟩

end Papers.arxiv_2606_24840
