module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Jurga, Dmytro Karvatskyi, "From
   Dimension Drop to Aperiodic Order", arXiv:2609.24623 (v1), https://arxiv.org/abs/2609.24623v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24623.Defs
public import Papers.arxiv_2609_24623.VileDopey

/-!
# Arithmetic and Substitution Properties of the Parameter Tiling (`Section 4`)

This module formalizes Section 4 (`\S\ref{tilingprops}`) of Natalia Jurga and Dmytro Karvatskyi,
*"From Dimension Drop to Aperiodic Order"* (`arXiv:2609.24623v1`), inside
`namespace Papers.arxiv_2609_24623` under standard Lean axioms:

1. **Quaternary substitution fixed point (`Lemma 4.3`)**:
   the quaternary block substitution `quatSubst` (`1 ↦ 1 0 1 1`, `0 ↦ 1 0 1 0`), its 1-indexed
   sequence operator `substSeq1`, the block identity `vileChar_block_eq_quatSubst`, and the fixed
   point theorem `substSeq1_vileChar`.
2. **Non-periodicity of the characteristic sequence (`Corollary 4.4`)**:
   `vileChar_not_periodic`, showing `(vileChar n)_{n ≥ 1}` has no positive period.
3. **Symmetry and row/column dichotomy (`Proposition 4.5` and `Lemma 4.6`)**:
   diagonal symmetry `paramTiling_symmetric` and row/column characterizations
   `paramTiling_row_of_dopey`, `paramTiling_row_of_vile`, `paramTiling_col_of_dopey`,
   `paramTiling_col_of_vile`, `paramTiling_row_dichotomy`, `paramTiling_col_dichotomy`.
4. **Aperiodicity of the parameter tiling (`Theorem 4.7`)**:
   `paramTiling_aperiodic`, proving that `paramTiling` admits no nonzero translational period
   `(a, b) ∈ ℕ² \ {(0, 0)}` on `ℕ_{≥ 1}²`.
5. **Quaternary 2D substitution structure (`Theorem 4.8`)**:
   the 2D block substitution `tilingBlockSubst` and `substTiling2D`, the fixed point theorem
   `substTiling2D_paramTiling`, and explicit `4 × 4` block matrices on `V × V`, `V × D`, `D × V`,
   and `D × D`.
6. **Four-state factor substitution (`Corollary 4.9`)**:
   the four-state alphabet `TilingAlphabet := Fin 2 × Fin 2`, the 1D and 2D substitutions
   `sigmaOne`, `sigmaBlock`, and `substPairTiling2D`, the pair tiling `pairTiling`, its fixed
   point property `substPairTiling2D_pairTiling`, and the factor coding identity
   `factorCoding_pairTiling`.

## Main declarations

- `Papers.arxiv_2609_24623.quatSubst`, `Papers.arxiv_2609_24623.substSeq1`,
  `Papers.arxiv_2609_24623.vileChar_block_eq_quatSubst`,
  `Papers.arxiv_2609_24623.substSeq1_vileChar`
- `Papers.arxiv_2609_24623.vileChar_not_periodic`
- `Papers.arxiv_2609_24623.paramTiling_symmetric`,
  `Papers.arxiv_2609_24623.paramTiling_row_of_dopey`,
  `Papers.arxiv_2609_24623.paramTiling_row_of_vile`,
  `Papers.arxiv_2609_24623.paramTiling_col_of_dopey`,
  `Papers.arxiv_2609_24623.paramTiling_col_of_vile`,
  `Papers.arxiv_2609_24623.paramTiling_row_dichotomy`,
  `Papers.arxiv_2609_24623.paramTiling_col_dichotomy`
- `Papers.arxiv_2609_24623.paramTiling_aperiodic`
- `Papers.arxiv_2609_24623.tilingBlockSubst`, `Papers.arxiv_2609_24623.tilingBlockRule`,
  `Papers.arxiv_2609_24623.substTiling2D`,
  `Papers.arxiv_2609_24623.paramTiling_block_eq`,
  `Papers.arxiv_2609_24623.paramTiling_block_rule_eq`,
  `Papers.arxiv_2609_24623.substTiling2D_paramTiling`,
  `Papers.arxiv_2609_24623.tilingBlockSubst_vile_vile`,
  `Papers.arxiv_2609_24623.tilingBlockSubst_vile_dopey`,
  `Papers.arxiv_2609_24623.tilingBlockSubst_dopey_vile`,
  `Papers.arxiv_2609_24623.tilingBlockSubst_dopey_dopey`
- `Papers.arxiv_2609_24623.TilingAlphabet`, `Papers.arxiv_2609_24623.sigmaOne`,
  `Papers.arxiv_2609_24623.sigmaBlock`, `Papers.arxiv_2609_24623.factorCoding`,
  `Papers.arxiv_2609_24623.pairTiling`, `Papers.arxiv_2609_24623.substPairTiling2D`,
  `Papers.arxiv_2609_24623.pairTiling_block_eq`,
  `Papers.arxiv_2609_24623.substPairTiling2D_pairTiling`,
  `Papers.arxiv_2609_24623.factorCoding_pairTiling`

## Source correspondence

- `aperiodic3.tex` (`arXiv:2609.24623v1`), Section 4
  (`\S\ref{tilingprops}`):
  - Lemma 4.3: `quatSubst`, `substSeq1`, `vileChar_block_eq_quatSubst`, `substSeq1_vileChar`.
  - Corollary 4.4: `vileChar_not_periodic`.
  - Proposition 4.5: `paramTiling_symmetric`.
  - Lemma 4.6: `paramTiling_row_of_dopey`, `paramTiling_row_of_vile`, `paramTiling_col_of_dopey`,
    `paramTiling_col_of_vile`, `paramTiling_row_dichotomy`, `paramTiling_col_dichotomy`.
  - Theorem 4.7: `paramTiling_aperiodic`.
  - Theorem 4.8: `tilingBlockSubst`, `tilingBlockRule`, `substTiling2D`,
    `paramTiling_block_eq`, `paramTiling_block_rule_eq`, `substTiling2D_paramTiling`, and the four
    `4 × 4` block matrices.
  - Corollary 4.9: `TilingAlphabet`, `sigmaOne`, `sigmaBlock`,
    `factorCoding`, `pairTiling`, `substPairTiling2D`, `pairTiling_block_eq`,
    `substPairTiling2D_pairTiling`, `factorCoding_pairTiling`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24623

/-! ### Section 4.1: Quaternary substitution fixed point and non-periodicity (`Lemma 4.3`,
`Corollary 4.4`) -/

section CharacteristicSubstitution

/-- Quaternary substitution block `b ↦ (1, 0, 1, b)` sending `1 ↦ 1 0 1 1` and `0 ↦ 1 0 1 0`.
-/
def quatSubst (b : ℕ) : Fin 4 → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => b

/-- Definitional unfolding of `quatSubst`. -/
lemma quatSubst_def (b : ℕ) : quatSubst b = ![1, 0, 1, b] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] lemma quatSubst_zero (b : ℕ) : quatSubst b 0 = 1 := by rfl
@[simp, grind =] lemma quatSubst_one (b : ℕ) : quatSubst b 1 = 0 := by rfl
@[simp, grind =] lemma quatSubst_two (b : ℕ) : quatSubst b 2 = 1 := by rfl
@[simp, grind =] lemma quatSubst_three (b : ℕ) : quatSubst b 3 = b := by rfl

/-- 1-indexed quaternary substitution operator acting on sequences `s : ℕ → ℕ` (with `0 ↦ 0`).
-/
def substSeq1 (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else quatSubst (s ((n - 1) / 4 + 1)) ⟨(n - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `substSeq1`. -/
lemma substSeq1_def (s : ℕ → ℕ) (n : ℕ) :
    substSeq1 s n =
      if n = 0 then 0
      else quatSubst (s ((n - 1) / 4 + 1)) ⟨(n - 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Lemma 4.3 (block form): for every `n > 0` and `i : Fin 4`,
`vileChar (4 * n - 3 + i.1) = quatSubst (vileChar n) i`. -/
theorem vileChar_block_eq_quatSubst {n : ℕ} (hn : 0 < n) (i : Fin 4) :
    vileChar (4 * n - 3 + i.1) = quatSubst (vileChar n) i := by
  fin_cases i
  · simpa using vileChar_four_mul_sub_three hn
  · have h : 4 * n - 3 + 1 = 4 * n - 2 := by omega
    rw [h]; exact vileChar_four_mul_sub_two hn
  · have h : 4 * n - 3 + 2 = 4 * n - 1 := by omega
    rw [h]; exact vileChar_four_mul_sub_one hn
  · have h : 4 * n - 3 + 3 = 4 * n := by omega
    rw [h]; exact vileChar_four_mul hn

private lemma vileChar_zero : vileChar 0 = 0 := by
  rw [vileChar_def]
  split_ifs with h
  · exact absurd (mem_vileSet_iff.mp h).1 (by decide)
  · rfl

/-- Lemma 4.3: the characteristic sequence `vileChar` is a fixed point of the quaternary
substitution `substSeq1`. -/
theorem substSeq1_vileChar : substSeq1 vileChar = vileChar := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [substSeq1_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), vileChar_zero]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [substSeq1_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
    set q : ℕ := (n - 1) / 4 + 1
    set r : ℕ := (n - 1) % 4
    have hq : 0 < q := by omega
    have hqr : 4 * q - 3 + r = n := by omega
    have hblk := vileChar_block_eq_quatSubst hq ⟨r, Nat.mod_lt _ (by decide)⟩
    simpa [q, r, hqr] using hblk.symm

/-- Corollary 4.4: the characteristic sequence `vileChar` has no
positive period `t > 0` on `ℕ_{≥ 1}`. -/
theorem vileChar_not_periodic :
    ∀ t : ℕ, 0 < t → ¬ ∀ n : ℕ, 0 < n → vileChar (n + t) = vileChar n := by
  intro t ht hper
  have heq : vileChar (2 * t) = vileChar t := by
    have h := hper t ht
    rwa [show t + t = 2 * t by omega] at h
  by_cases htV : t ∈ vileSet
  · have h2tD : 2 * t ∈ dopeySet := (vileSet_iff_two_mul_dopeySet ht).mp htV
    have h0 : vileChar (2 * t) = 0 := (vileChar_eq_zero_iff (by omega)).mpr h2tD
    have h1 : vileChar t = 1 := vileChar_eq_one_iff.mpr htV
    omega
  · have htD : t ∈ dopeySet := mem_dopeySet_iff.mpr ⟨ht, htV⟩
    have h2tV : 2 * t ∈ vileSet := by
      by_contra h2t_notV
      have h2tD : 2 * t ∈ dopeySet := mem_dopeySet_iff.mpr ⟨by omega, h2t_notV⟩
      exact htV ((vileSet_iff_two_mul_dopeySet ht).mpr h2tD)
    have h1 : vileChar (2 * t) = 1 := vileChar_eq_one_iff.mpr h2tV
    have h0 : vileChar t = 0 := (vileChar_eq_zero_iff ht).mpr htD
    omega

end CharacteristicSubstitution

/-! ### Section 4.2: Symmetry, row/column dichotomy, and aperiodicity (`Proposition 4.5`,
`Lemma 4.6`, `Theorem 4.7`) -/

section TilingAperiodicity

/-- Proposition 4.5: the parameter tiling is symmetric with respect to the main diagonal
`y = x`. -/
theorem paramTiling_symmetric : ∀ x y : ℕ, paramTiling x y = paramTiling y x :=
  paramTiling_comm

/-- Lemma 4.6 (row, dopey case): if `x ∈ dopeySet`, then row `x` of `paramTiling` equals the
characteristic sequence `vileChar`. -/
theorem paramTiling_row_of_dopey {x : ℕ} (hx : x ∈ dopeySet) (y : ℕ) :
    paramTiling x y = vileChar y := by
  have hx0 : vileChar x = 0 := (vileChar_eq_zero_iff (mem_dopeySet_iff.mp hx).1).mpr hx
  rcases vileChar_eq_zero_or_one y with hy0 | hy1
  · rw [hy0, paramTiling_eq_zero_iff.mpr (hx0.trans hy0.symm)]
  · rw [hy1, paramTiling_eq_one_iff.mpr (by rw [hx0, hy1]; decide)]

/-- Lemma 4.6 (row, vile case): if `x ∈ vileSet`, then row `x` of `paramTiling` equals the
complement `1 - vileChar`. -/
theorem paramTiling_row_of_vile {x : ℕ} (hx : x ∈ vileSet) (y : ℕ) :
    paramTiling x y = 1 - vileChar y := by
  have hx1 : vileChar x = 1 := vileChar_eq_one_iff.mpr hx
  rcases vileChar_eq_zero_or_one y with hy0 | hy1
  · rw [hy0, paramTiling_eq_one_iff.mpr (by rw [hx1, hy0]; decide)]
  · rw [hy1, paramTiling_eq_zero_iff.mpr (hx1.trans hy1.symm)]

/-- Lemma 4.6 (column, dopey case): if `y ∈ dopeySet`, then column `y` of `paramTiling` equals
`vileChar`. -/
theorem paramTiling_col_of_dopey {y : ℕ} (hy : y ∈ dopeySet) (x : ℕ) :
    paramTiling x y = vileChar x := by
  rw [paramTiling_symmetric, paramTiling_row_of_dopey hy x]

/-- Lemma 4.6 (column, vile case): if `y ∈ vileSet`, then column `y` of `paramTiling` equals
`1 - vileChar`. -/
theorem paramTiling_col_of_vile {y : ℕ} (hy : y ∈ vileSet) (x : ℕ) :
    paramTiling x y = 1 - vileChar x := by
  rw [paramTiling_symmetric, paramTiling_row_of_vile hy x]

/-- Lemma 4.6 (row dichotomy): for every `x > 0`, row `x` of `paramTiling` is either `vileChar`
or `1 - vileChar`. -/
theorem paramTiling_row_dichotomy {x : ℕ} (hx : 0 < x) :
    (∀ y : ℕ, paramTiling x y = vileChar y) ∨
      (∀ y : ℕ, paramTiling x y = 1 - vileChar y) := by
  by_cases hxV : x ∈ vileSet
  · exact Or.inr (paramTiling_row_of_vile hxV)
  · exact Or.inl (paramTiling_row_of_dopey (mem_dopeySet_iff.mpr ⟨hx, hxV⟩))

/-- Lemma 4.6 (column dichotomy): for every `y > 0`, column `y` of `paramTiling` is either
`vileChar` or `1 - vileChar`. -/
theorem paramTiling_col_dichotomy {y : ℕ} (hy : 0 < y) :
    (∀ x : ℕ, paramTiling x y = vileChar x) ∨
      (∀ x : ℕ, paramTiling x y = 1 - vileChar x) := by
  by_cases hyV : y ∈ vileSet
  · exact Or.inr (paramTiling_col_of_vile hyV)
  · exact Or.inl (paramTiling_col_of_dopey (mem_dopeySet_iff.mpr ⟨hy, hyV⟩))

private lemma paramTiling_aperiodic_aux {a b : ℕ} (ha : 0 < a)
    (hper : ∀ x y : ℕ, 0 < x → 0 < y → paramTiling (x + a) (y + b) = paramTiling x y) :
    False := by
  have h2D : (2 : ℕ) ∈ dopeySet := two_mem_dopeySet
  have hcol2 : ∀ x : ℕ, paramTiling x 2 = vileChar x := paramTiling_col_of_dopey h2D
  by_cases hbV : 2 + b ∈ vileSet
  · have hcomp : ∀ x : ℕ, 0 < x → vileChar x = 1 - vileChar (x + a) := by
      intro x hx
      have h1 := hper x 2 hx (by decide)
      rw [hcol2 x, paramTiling_col_of_vile hbV (x + a)] at h1
      exact h1.symm
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1V : (1 : ℕ) ∈ vileSet := one_mem_vileSet
      have h1aV : 1 + (k + k) ∈ vileSet :=
        odd_mem_vileSet (by omega) ⟨k, by omega⟩
      have hc1 : vileChar 1 = 1 := vileChar_eq_one_iff.mpr h1V
      have hc1a : vileChar (1 + (k + k)) = 1 := vileChar_eq_one_iff.mpr h1aV
      have hcontra := hcomp 1 (by decide)
      omega
    · have h4V : (4 : ℕ) ∈ vileSet := four_mem_vileSet
      have h4aV : 4 + (2 * k + 1) ∈ vileSet :=
        odd_mem_vileSet (by omega) ⟨k + 2, by omega⟩
      have hc4 : vileChar 4 = 1 := vileChar_eq_one_iff.mpr h4V
      have hc4a : vileChar (4 + (2 * k + 1)) = 1 := vileChar_eq_one_iff.mpr h4aV
      have hcontra := hcomp 4 (by decide)
      omega
  · have hbD : 2 + b ∈ dopeySet := mem_dopeySet_iff.mpr ⟨by omega, hbV⟩
    refine vileChar_not_periodic a ha fun x hx ↦ ?_
    have h1 := hper x 2 hx (by decide)
    rwa [hcol2 x, paramTiling_col_of_dopey hbD (x + a)] at h1

/-- Theorem 4.7: the parameter tiling `paramTiling` is aperiodic; there
is no nonzero translation vector `(a, b)` in `ℕ²` satisfying
`paramTiling (x + a) (y + b) = paramTiling x y` for all `x, y > 0`. -/
theorem paramTiling_aperiodic :
    ¬ ∃ (a b : ℕ), (0 < a ∨ 0 < b) ∧
      ∀ x y : ℕ, 0 < x → 0 < y → paramTiling (x + a) (y + b) = paramTiling x y := by
  rintro ⟨a, b, hab, hper⟩
  rcases hab with ha | hb
  · exact paramTiling_aperiodic_aux ha hper
  · refine @paramTiling_aperiodic_aux b a hb fun x y hx hy ↦ ?_
    rw [paramTiling_symmetric, paramTiling_symmetric x y]
    exact hper y x hy hx

end TilingAperiodicity

/-! ### Section 4.3: Quaternary 2D substitution structure (`Theorem 4.8`) -/

section TilingSubstitution

/-- 2D quaternary block substitution sending colors `(cx, cy)` to the `4 × 4` binary block
`if quatSubst cx i ≠ quatSubst cy j then 1 else 0`. -/
def tilingBlockSubst (cx cy : ℕ) (i j : Fin 4) : ℕ :=
  if quatSubst cx i ≠ quatSubst cy j then 1 else 0

/-- Definitional unfolding of `tilingBlockSubst`. -/
lemma tilingBlockSubst_def (cx cy : ℕ) (i j : Fin 4) :
    tilingBlockSubst cx cy i j = if quatSubst cx i ≠ quatSubst cy j then 1 else 0 := by rfl

/-- Explicit four-case quaternary substitution rule on `(x, y) ∈ ℕ²` partitioned by
`V × V`, `V × D`, `D × V`, and `D × D` (`Theorem 4.8`). -/
noncomputable def tilingBlockRule (x y : ℕ) (i j : Fin 4) : ℕ :=
  @ite ℕ (x ∈ vileSet) (Classical.propDecidable _)
    (@ite ℕ (y ∈ vileSet) (Classical.propDecidable _)
      (tilingBlockSubst 1 1 i j) (tilingBlockSubst 1 0 i j))
    (@ite ℕ (y ∈ vileSet) (Classical.propDecidable _)
      (tilingBlockSubst 0 1 i j) (tilingBlockSubst 0 0 i j))

/-- Definitional unfolding of `tilingBlockRule`. -/
lemma tilingBlockRule_def (x y : ℕ) (i j : Fin 4) :
    tilingBlockRule x y i j =
      @ite ℕ (x ∈ vileSet) (Classical.propDecidable _)
        (@ite ℕ (y ∈ vileSet) (Classical.propDecidable _)
          (tilingBlockSubst 1 1 i j) (tilingBlockSubst 1 0 i j))
        (@ite ℕ (y ∈ vileSet) (Classical.propDecidable _)
          (tilingBlockSubst 0 1 i j) (tilingBlockSubst 0 0 i j)) := by
  rfl

/-- Agreement of `tilingBlockRule x y` with `tilingBlockSubst (vileChar x) (vileChar y)`. -/
lemma tilingBlockRule_eq_tilingBlockSubst (x y : ℕ) (i j : Fin 4) :
    tilingBlockRule x y i j = tilingBlockSubst (vileChar x) (vileChar y) i j := by
  rw [tilingBlockRule_def, vileChar_def, vileChar_def]
  split_ifs <;> rfl

/-- 1-indexed 2D quaternary substitution tiling generated by `tilingBlockRule` on `ℕ_{≥ 1}²`
(taking `0` on coordinate axes `x = 0 ∨ y = 0`). -/
noncomputable def substTiling2D (x y : ℕ) : ℕ :=
  if x = 0 ∨ y = 0 then 0
  else
    tilingBlockRule
      ((x - 1) / 4 + 1)
      ((y - 1) / 4 + 1)
      ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(y - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `substTiling2D`. -/
lemma substTiling2D_def (x y : ℕ) :
    substTiling2D x y =
      if x = 0 ∨ y = 0 then 0
      else
        tilingBlockRule
          ((x - 1) / 4 + 1)
          ((y - 1) / 4 + 1)
          ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩
          ⟨(y - 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Theorem 4.8 (block form): for all `x, y > 0` and `i, j : Fin 4`,
`paramTiling (4 * x - 3 + i.1) (4 * y - 3 + j.1) = tilingBlockSubst (vileChar x) (vileChar y) i j`.
-/
theorem paramTiling_block_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (i j : Fin 4) :
    paramTiling (4 * x - 3 + i.1) (4 * y - 3 + j.1) =
      tilingBlockSubst (vileChar x) (vileChar y) i j := by
  rw [paramTiling_def, vileChar_block_eq_quatSubst hx i, vileChar_block_eq_quatSubst hy j,
    tilingBlockSubst_def]

/-- Theorem 4.8 (four-case rule form): for all `x, y > 0` and `i, j : Fin 4`,
`paramTiling (4 * x - 3 + i.1) (4 * y - 3 + j.1) = tilingBlockRule x y i j`. -/
theorem paramTiling_block_rule_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (i j : Fin 4) :
    paramTiling (4 * x - 3 + i.1) (4 * y - 3 + j.1) = tilingBlockRule x y i j := by
  rw [paramTiling_block_eq hx hy i j, tilingBlockRule_eq_tilingBlockSubst]

/-- Theorem 4.8: on `ℕ_{≥ 1}²`, the parameter tiling `paramTiling` coincides with the 2D
quaternary substitution tiling `substTiling2D`. -/
theorem substTiling2D_paramTiling {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    substTiling2D x y = paramTiling x y := by
  have h0 : ¬ (x = 0 ∨ y = 0) := by omega
  rw [substTiling2D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
    tilingBlockRule_eq_tilingBlockSubst]
  set qx : ℕ := (x - 1) / 4 + 1
  set qy : ℕ := (y - 1) / 4 + 1
  set rx : ℕ := (x - 1) % 4
  set ry : ℕ := (y - 1) % 4
  have hqx : 0 < qx := by omega
  have hqy : 0 < qy := by omega
  have hrx : rx < 4 := Nat.mod_lt _ (by decide)
  have hry : ry < 4 := Nat.mod_lt _ (by decide)
  have hxeq : 4 * qx - 3 + rx = x := by omega
  have hyeq : 4 * qy - 3 + ry = y := by omega
  have hblk := paramTiling_block_eq hqx hqy ⟨rx, hrx⟩ ⟨ry, hry⟩
  simpa [qx, qy, rx, ry, hxeq, hyeq] using hblk.symm

/-- Theorem 4.8 (`V × V` block matrix): when `x, y ∈ vileSet` (`vileChar x = 1`,
`vileChar y = 1`), `tilingBlockSubst 1 1` matches the `V × V` block in Theorem 4.8. -/
theorem tilingBlockSubst_vile_vile (i j : Fin 4) :
    tilingBlockSubst 1 1 i j =
      (![![0, 1, 0, 0],
         ![1, 0, 1, 1],
         ![0, 1, 0, 0],
         ![0, 1, 0, 0]] : Fin 4 → Fin 4 → ℕ) i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Theorem 4.8 (`V × D` block matrix): when `x ∈ vileSet` and `y ∈ dopeySet` (`vileChar x = 1`,
`vileChar y = 0`), `tilingBlockSubst 1 0` matches the `V × D` block in Theorem 4.8. -/
theorem tilingBlockSubst_vile_dopey (i j : Fin 4) :
    tilingBlockSubst 1 0 i j =
      (![![0, 1, 0, 1],
         ![1, 0, 1, 0],
         ![0, 1, 0, 1],
         ![0, 1, 0, 1]] : Fin 4 → Fin 4 → ℕ) i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Theorem 4.8 (`D × V` block matrix): when `x ∈ dopeySet` and `y ∈ vileSet` (`vileChar x = 0`,
`vileChar y = 1`), `tilingBlockSubst 0 1` matches the `D × V` block in Theorem 4.8. -/
theorem tilingBlockSubst_dopey_vile (i j : Fin 4) :
    tilingBlockSubst 0 1 i j =
      (![![0, 1, 0, 0],
         ![1, 0, 1, 1],
         ![0, 1, 0, 0],
         ![1, 0, 1, 1]] : Fin 4 → Fin 4 → ℕ) i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Theorem 4.8 (`D × D` block matrix): when `x, y ∈ dopeySet` (`vileChar x = 0`,
`vileChar y = 0`), `tilingBlockSubst 0 0` matches the `D × D` block in Theorem 4.8. -/
theorem tilingBlockSubst_dopey_dopey (i j : Fin 4) :
    tilingBlockSubst 0 0 i j =
      (![![0, 1, 0, 1],
         ![1, 0, 1, 0],
         ![0, 1, 0, 1],
         ![1, 0, 1, 0]] : Fin 4 → Fin 4 → ℕ) i j := by
  fin_cases i <;> fin_cases j <;> decide

end TilingSubstitution

/-! ### Section 4.4: Four-state factor substitution (`Corollary 4.9`) -/

section FactorSubstitution

/-- The four-state alphabet `𝒜 = Fin 2 × Fin 2` indexing pairs `(c(x), c(y))`. -/
abbrev TilingAlphabet : Type := Fin 2 × Fin 2

/-- 1D quaternary substitution `σ : Fin 2 → Fin 4 → Fin 2` (`1 ↦ 1 0 1 1`, `0 ↦ 1 0 1 0`). -/
def sigmaOne (a : Fin 2) : Fin 4 → Fin 2
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => a

/-- Definitional unfolding of `sigmaOne`. -/
lemma sigmaOne_def (a : Fin 2) : sigmaOne a = ![1, 0, 1, a] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] lemma sigmaOne_zero (a : Fin 2) : sigmaOne a 0 = 1 := by rfl
@[simp, grind =] lemma sigmaOne_one (a : Fin 2) : sigmaOne a 1 = 0 := by rfl
@[simp, grind =] lemma sigmaOne_two (a : Fin 2) : sigmaOne a 2 = 1 := by rfl
@[simp, grind =] lemma sigmaOne_three (a : Fin 2) : sigmaOne a 3 = a := by rfl

/-- Constant-length `4 × 4` block substitution `Σ(a, b)_{i,j} = (σ(a)_i, σ(b)_j)` on
`TilingAlphabet`. -/
def sigmaBlock (ab : TilingAlphabet) (i j : Fin 4) : TilingAlphabet :=
  (sigmaOne ab.1 i, sigmaOne ab.2 j)

/-- Definitional unfolding of `sigmaBlock`. -/
lemma sigmaBlock_def (ab : TilingAlphabet) (i j : Fin 4) :
    sigmaBlock ab i j = (sigmaOne ab.1 i, sigmaOne ab.2 j) := by rfl

@[simp, grind =] lemma sigmaBlock_apply (a b : Fin 2) (i j : Fin 4) :
    sigmaBlock (a, b) i j = (sigmaOne a i, sigmaOne b j) := by rfl

/-- Factor coding `ψ : TilingAlphabet → {0, 1}` sending `(1, 1), (0, 0) ↦ 0` and
`(1, 0), (0, 1) ↦ 1`. -/
def factorCoding (ab : TilingAlphabet) : ℕ :=
  if ab.1 ≠ ab.2 then 1 else 0

/-- Definitional unfolding of `factorCoding`. -/
lemma factorCoding_def (ab : TilingAlphabet) :
    factorCoding ab = if ab.1 ≠ ab.2 then 1 else 0 := by rfl

@[simp, grind =] lemma factorCoding_one_one : factorCoding (1, 1) = 0 := by decide
@[simp, grind =] lemma factorCoding_zero_zero : factorCoding (0, 0) = 0 := by decide
@[simp, grind =] lemma factorCoding_one_zero : factorCoding (1, 0) = 1 := by decide
@[simp, grind =] lemma factorCoding_zero_one : factorCoding (0, 1) = 1 := by decide

/-- Four-state pair tiling `(x, y) ↦ (c(x) mod 2, c(y) mod 2)` in `TilingAlphabet`. -/
noncomputable def pairTiling (x y : ℕ) : TilingAlphabet :=
  (⟨vileChar x % 2, Nat.mod_lt _ (by decide)⟩, ⟨vileChar y % 2, Nat.mod_lt _ (by decide)⟩)

/-- Definitional unfolding of `pairTiling`. -/
lemma pairTiling_def (x y : ℕ) :
    pairTiling x y =
      (⟨vileChar x % 2, Nat.mod_lt _ (by decide)⟩, ⟨vileChar y % 2, Nat.mod_lt _ (by decide)⟩) :=
  by rfl

/-- 1-indexed 2D substitution operator generated by `sigmaBlock` on `ℕ → ℕ → TilingAlphabet`
(taking `(0, 0)` on coordinate axes `x = 0 ∨ y = 0`). -/
def substPairTiling2D (G : ℕ → ℕ → TilingAlphabet) (x y : ℕ) : TilingAlphabet :=
  if x = 0 ∨ y = 0 then (0, 0)
  else
    sigmaBlock
      (G ((x - 1) / 4 + 1) ((y - 1) / 4 + 1))
      ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(y - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `substPairTiling2D`. -/
lemma substPairTiling2D_def (G : ℕ → ℕ → TilingAlphabet) (x y : ℕ) :
    substPairTiling2D G x y =
      if x = 0 ∨ y = 0 then (0, 0)
      else
        sigmaBlock
          (G ((x - 1) / 4 + 1) ((y - 1) / 4 + 1))
          ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩
          ⟨(y - 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

private lemma sigmaOne_val_eq_quatSubst {b : ℕ} (hb : b = 0 ∨ b = 1) (i : Fin 4) :
    (sigmaOne ⟨b % 2, Nat.mod_lt _ (by decide)⟩ i).1 = quatSubst b i := by
  rcases hb with rfl | rfl <;> fin_cases i <;> decide

/-- Corollary 4.9 (block form): for all `x, y > 0` and `i, j : Fin 4`,
`pairTiling (4 * x - 3 + i.1) (4 * y - 3 + j.1) = sigmaBlock (pairTiling x y) i j`. -/
theorem pairTiling_block_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (i j : Fin 4) :
    pairTiling (4 * x - 3 + i.1) (4 * y - 3 + j.1) = sigmaBlock (pairTiling x y) i j := by
  rw [pairTiling_def, pairTiling_def, sigmaBlock_apply,
    vileChar_block_eq_quatSubst hx i, vileChar_block_eq_quatSubst hy j]
  ext
  · simp [sigmaOne_val_eq_quatSubst (vileChar_eq_zero_or_one x) i,
      (show quatSubst (vileChar x) i < 2 by
        rcases vileChar_eq_zero_or_one x with h | h <;> rw [h] <;> fin_cases i <;> decide)]
  · simp [sigmaOne_val_eq_quatSubst (vileChar_eq_zero_or_one y) j,
      (show quatSubst (vileChar y) j < 2 by
        rcases vileChar_eq_zero_or_one y with h | h <;> rw [h] <;> fin_cases j <;> decide)]

/-- Corollary 4.9 (fixed point of `Σ`): on `ℕ_{≥ 1}²`, `pairTiling` is a fixed point of the
`4 × 4` block substitution `substPairTiling2D`. -/
theorem substPairTiling2D_pairTiling {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    substPairTiling2D pairTiling x y = pairTiling x y := by
  have h0 : ¬ (x = 0 ∨ y = 0) := by omega
  rw [substPairTiling2D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
  set qx : ℕ := (x - 1) / 4 + 1
  set qy : ℕ := (y - 1) / 4 + 1
  set rx : ℕ := (x - 1) % 4
  set ry : ℕ := (y - 1) % 4
  have hblk := pairTiling_block_eq (by omega : 0 < qx) (by omega : 0 < qy)
    ⟨rx, Nat.mod_lt _ (by decide)⟩ ⟨ry, Nat.mod_lt _ (by decide)⟩
  have hxeq : 4 * qx - 3 + rx = x := by omega
  have hyeq : 4 * qy - 3 + ry = y := by omega
  have hblk' : pairTiling x y = sigmaBlock (pairTiling qx qy)
      ⟨rx, Nat.mod_lt _ (by decide)⟩ ⟨ry, Nat.mod_lt _ (by decide)⟩ := by
    simpa [qx, qy, rx, ry, hxeq, hyeq] using hblk
  rw [hblk']

/-- Corollary 4.9 (factor coding): applying `factorCoding` entrywise to `pairTiling` recovers
`paramTiling`. -/
theorem factorCoding_pairTiling : ∀ x y : ℕ, factorCoding (pairTiling x y) = paramTiling x y := by
  intro x y
  rw [factorCoding_def, pairTiling_def, paramTiling_def]
  rcases vileChar_eq_zero_or_one x with hx | hx <;>
    rcases vileChar_eq_zero_or_one y with hy | hy <;>
    simp [hx, hy]

end FactorSubstitution

/-- Concrete witness verifying the 2D substitution tiling `substTiling2D`, the four-state pair
tiling `pairTiling`, its fixed-point equation `substPairTiling2D_pairTiling`, and factor coding
`factorCoding_pairTiling` at `(4, 6)` (`V × D`) and `(8, 6)` (`D × D`). -/
theorem witness_tiling_blocks :
    substTiling2D 4 6 = 1 ∧
      substTiling2D 8 6 = 0 ∧
      pairTiling 1 2 = (1, 0) ∧
      substPairTiling2D pairTiling 4 6 = pairTiling 4 6 ∧
      factorCoding (pairTiling 4 6) = paramTiling 4 6 := by
  have h1V : (1 : ℕ) ∈ vileSet := one_mem_vileSet
  have h2D : (2 : ℕ) ∈ dopeySet := two_mem_dopeySet
  have hc1 : vileChar 1 = 1 := vileChar_eq_one_iff.mpr h1V
  have hc2 : vileChar 2 = 0 := (vileChar_eq_zero_iff (by decide)).mpr h2D
  have h46 : substTiling2D 4 6 = 1 := by
    rw [substTiling2D_paramTiling (by decide) (by decide)]
    conv_lhs =>
      rw [show (4 : ℕ) = 4 * 1 - 3 + (3 : Fin 4).1 by decide,
        show (6 : ℕ) = 4 * 2 - 3 + (1 : Fin 4).1 by decide]
    rw [paramTiling_block_eq (by decide) (by decide), hc1, hc2, tilingBlockSubst_vile_dopey]
    decide
  have h86 : substTiling2D 8 6 = 0 := by
    rw [substTiling2D_paramTiling (by decide) (by decide)]
    conv_lhs =>
      rw [show (8 : ℕ) = 4 * 2 - 3 + (3 : Fin 4).1 by decide,
        show (6 : ℕ) = 4 * 2 - 3 + (1 : Fin 4).1 by decide]
    rw [paramTiling_block_eq (by decide) (by decide), hc2, tilingBlockSubst_dopey_dopey]
    decide
  have hp12 : pairTiling 1 2 = (1, 0) := by
    ext <;> simp [pairTiling_def, hc1, hc2]
  exact ⟨h46, h86, hp12, substPairTiling2D_pairTiling (by decide) (by decide),
    factorCoding_pairTiling 4 6⟩

end Papers.arxiv_2609_24623
