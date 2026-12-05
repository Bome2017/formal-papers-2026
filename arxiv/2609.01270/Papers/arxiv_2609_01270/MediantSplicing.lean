module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikihiro Fujiwara, "Farey Structure in
   Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge",
   arXiv:2609.01270, https://arxiv.org/abs/2609.01270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01270.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Index Correspondence, Mediant Splicing, Carry Factorization, and Affine Conventions

This module formalizes the Section 2 running example, Section 3, and
Section 4 of Mikihiro Fujiwara, *Farey Structure in Modulo Krinkle
Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge* (`arXiv:2609.01270`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01270.runningExample_dirCount`, `runningExample_coreWord`,
  `runningExample_lowerWord`, `runningExample_upperWord`, `runningExample_carryWord`,
  `runningExample_areFareyAdjacent`, `runningExample_isReducedParam_mediant`,
  `runningExample_isReducedParam`, `runningExample_prototile_vertex_count`,
  `runningExample_mediant_prototile_vertex_count`:
  verification of the $(2, 5)$ and $(1, 3) \oplus (2, 5) = (3, 8)$ running example.
- `Papers.arxiv_2609_01270.AreFareyAdjacent.dirIndex_left`, `AreFareyAdjacent.dirIndex_right`,
  `AreFareyAdjacent.floor_rat_left`, `AreFareyAdjacent.floor_rat_right`,
  `AreFareyAdjacent.star_det`, `Papers.arxiv_2609_01270.index_correspondence`:
  closed-form direction-index and floor identities for Farey mediants.
- `Papers.arxiv_2609_01270.take_lowerEdges_eq_coreEdges`,
  `coreEdges_mediant_eq_fanTwistCoreEdges`, `lowerEdges_mediant_eq_fanTwistSpliceEdges`,
  `lowerPath_mediant_eq_fanTwistSplicePath`, `Papers.arxiv_2609_01270.mediant_splicing`,
  `Papers.arxiv_2609_01270.mediant_splicing_take_lowerEdges`,
  `Papers.arxiv_2609_01270.mediant_splicing_take_lowerEdges_append`:
  mediant splicing of lower boundary paths via progressive fan-twist edge rotations.
- `Papers.arxiv_2609_01270.carryWord_mediant_eq_append`,
  `Papers.arxiv_2609_01270.lowerChristoffel_mediant_eq_append`:
  concatenation of binary carry words and Borel--Laubie standard factorization.
- `Papers.arxiv_2609_01270.affineDirCount`, `Papers.arxiv_2609_01270.offsetDirCount`,
  `affineDirCount_left_rot`, `affineDirCount_right_rot`, `affineDirCount_terminal_rot`,
  `offsetDirCount_left_rot`, `offsetDirCount_right_rot`, `offsetDirCount_terminal_rot`:
  offset $n = 2(t k - m)$ and general affine $n = \alpha k + \beta m$ direction conventions.

## Source correspondence

- `main.tex`, `\label{sec:prelim}` (lines 197--215):
  `runningExample_dirCount`, `runningExample_coreWord`, `runningExample_lowerWord`,
  `runningExample_upperWord`, `runningExample_carryWord`, `runningExample_areFareyAdjacent`,
  `runningExample_isReducedParam_mediant`, `runningExample_isReducedParam`,
  `runningExample_prototile_vertex_count`, `runningExample_mediant_prototile_vertex_count`.
- `main.tex`, `\label{eq:star}` (lines 224--278): `index_correspondence` and
  `AreFareyAdjacent` projections.
- `main.tex`, `\label{thm:splice}` (lines 282--315):
  `mediant_splicing`, `mediant_splicing_take_lowerEdges`,
  `mediant_splicing_take_lowerEdges_append`, and component angle/edge/path identities.
- `main.tex`, `\label{cor:standard}` (lines 317--330):
  `carryWord_mediant_eq_append`, `lowerChristoffel_mediant_eq_append`.
- `main.tex`, `\label{rem:offset}` (lines 332--365):
  `affineDirCount*`, `offsetDirCount*`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_01270

/-! ### Running Example for $(m, k) = (2, 5)$ and $(1, 3) \oplus (2, 5) = (3, 8)$ -/

/-- For $(m, k) = (2, 5)$ and $t = 3$, the circular direction system has size $n = 15$. -/
theorem runningExample_dirCount : dirCount 3 5 = 15 := by rw [dirCount_apply]

/-- Core direction word $s = (0, 2, 4, 1, 3)$ for $(m, k) = (2, 5)$. -/
theorem runningExample_coreWord : coreWord 2 5 = [0, 2, 4, 1, 3] := by
  simp [coreWord_def, List.range_succ]

/-- Lower boundary word $\ell = (0, 2, 4, 1, 3, 5)$ for $(m, k) = (2, 5)$. -/
theorem runningExample_lowerWord : lowerWord 2 5 = [0, 2, 4, 1, 3, 5] := by
  rw [lowerWord_def, runningExample_coreWord]; rfl

/-- Upper boundary word $u = (5, 2, 4, 1, 3, 0)$ for $(m, k) = (2, 5)$. -/
theorem runningExample_upperWord : upperWord 2 5 = [5, 2, 4, 1, 3, 0] := by
  rw [upperWord_def, runningExample_coreWord]; rfl

/-- Binary carry word $c(2, 5) = (0, 0, 1, 0, 1)$. -/
theorem runningExample_carryWord : carryWord 2 5 = [0, 0, 1, 0, 1] := by
  simp [carryWord_def, List.range_succ]

/-- The parameter pairs $(1, 3)$ and $(2, 5)$ are Farey-adjacent ($2 \cdot 3 - 1 \cdot 5 = 1$). -/
theorem runningExample_areFareyAdjacent : AreFareyAdjacent 1 3 2 5 := by
  rw [areFareyAdjacent_iff_nat, isReducedParam_iff, isReducedParam_iff]; decide

/-- The mediant $(3, 8)$ of $(1, 3)$ and $(2, 5)$ is an admissible reduced parameter. -/
theorem runningExample_isReducedParam_mediant : IsReducedParam 3 8 := by
  simpa using runningExample_areFareyAdjacent.mediant_isReducedParam

/-- The running-example parameter pair $(2, 5)$ is an admissible reduced parameter. -/
theorem runningExample_isReducedParam : IsReducedParam 2 5 :=
  (areFareyAdjacent_iff.mp runningExample_areFareyAdjacent).2.1

/-- The $(2, 5)$-prototile ($t = 3$) has $12$ boundary edges (a $12$-gon). -/
theorem runningExample_prototile_vertex_count :
    (lowerEdges 3 2 5).length + (upperEdges 3 2 5).length = 12 := by
  rw [lowerEdges_def, upperEdges_def, List.length_map, List.length_map,
    length_lowerWord, length_upperWord]

/-- The mediant $(3, 8)$-prototile ($t = 3$) has $18$ boundary edges (an $18$-gon). -/
theorem runningExample_mediant_prototile_vertex_count :
    (lowerEdges 3 3 8).length + (upperEdges 3 3 8).length = 18 := by
  rw [lowerEdges_def, upperEdges_def, List.length_map, List.length_map,
    length_lowerWord, length_upperWord]

/-! ### Index Correspondence Lemma -/

private theorem one_le_left {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) : 1 ≤ k₁ :=
  (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1).1

private theorem one_le_right {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) : 1 ≤ k₂ :=
  (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1).1

private theorem floor_rat_nat_div {a b : ℕ} (hb : 1 ≤ b) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℕ) := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ hb_pos, div_lt_iff₀ hb_pos]
  have hdiv := Nat.div_add_mod a b
  have hmod : a % b < b := Nat.mod_lt a (by omega)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b,
    by exact_mod_cast (by nlinarith : a < (a / b + 1) * b)⟩

/-- Subtraction-free mediant determinant identity $m_1 (k_1 + k_2) + 1 = k_1 (m_1 + m_2)$. -/
theorem AreFareyAdjacent.star_det_nat {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    m₁ * (k₁ + k₂) + 1 = k₁ * (m₁ + m₂) := by
  rcases areFareyAdjacent_iff_nat.mp h with ⟨_, _, hdet⟩; nlinarith

/-- Integer mediant determinant identity $k_1 m - m_1 k = m_2 k_1 - m_1 k_2 = 1$. -/
theorem AreFareyAdjacent.star_det {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    (k₁ : ℤ) * ((m₁ + m₂ : ℕ) : ℤ) - (m₁ : ℤ) * ((k₁ + k₂ : ℕ) : ℤ) =
        (m₂ : ℤ) * (k₁ : ℤ) - (m₁ : ℤ) * (k₂ : ℤ) ∧
      (k₁ : ℤ) * ((m₁ + m₂ : ℕ) : ℤ) - (m₁ : ℤ) * ((k₁ + k₂ : ℕ) : ℤ) = 1 := by
  rcases areFareyAdjacent_iff.mp h with ⟨_, _, hdet⟩
  push_cast; constructor <;> linarith

private theorem left_num_identity {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (j : ℕ) :
    k₁ * (j * (m₁ + m₂)) =
      k₁ * (((j * m₁) / k₁) * (k₁ + k₂)) + ((k₁ + k₂) * dirIndex m₁ k₁ j + j) := by
  rcases areFareyAdjacent_iff_nat.mp h with ⟨_, _, hdet⟩
  have hdiv := Nat.div_add_mod (j * m₁) k₁
  rw [dirIndex_apply]
  calc
    k₁ * (j * (m₁ + m₂)) = j * m₁ * k₁ + j * (m₂ * k₁) := by ring
    _ = j * m₁ * k₁ + j * (m₁ * k₂ + 1) := by rw [← hdet]
    _ = (j * m₁) * (k₁ + k₂) + j := by ring
    _ = (k₁ * ((j * m₁) / k₁) + (j * m₁) % k₁) * (k₁ + k₂) + j := by rw [hdiv]
    _ = k₁ * (((j * m₁) / k₁) * (k₁ + k₂)) + ((k₁ + k₂) * ((j * m₁) % k₁) + j) := by ring

/-- Exact divisibility $k_1 \mid (k_1 + k_2) s^{(1)}_j + j$ for Farey-adjacent parameters. -/
theorem AreFareyAdjacent.dvd_left_num {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (j : ℕ) : k₁ ∣ (k₁ + k₂) * dirIndex m₁ k₁ j + j := by
  refine ⟨j * (m₁ + m₂) - ((j * m₁) / k₁) * (k₁ + k₂), ?_⟩
  have hid := left_num_identity h j; have hk₁ := one_le_left h
  have hle : ((j * m₁) / k₁) * (k₁ + k₂) ≤ j * (m₁ + m₂) :=
    Nat.le_of_mul_le_mul_left (by omega : k₁ * (((j * m₁) / k₁) * (k₁ + k₂)) ≤ _) (by omega)
  rw [Nat.mul_sub_left_distrib]; omega

private theorem left_div_mod_identity {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {j : ℕ} (hj : j < k₁) :
    j * (m₁ + m₂) =
        (k₁ + k₂) * ((j * m₁) / k₁) + ((k₁ + k₂) * dirIndex m₁ k₁ j + j) / k₁ ∧
      ((k₁ + k₂) * dirIndex m₁ k₁ j + j) / k₁ < k₁ + k₂ := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  have hmul_div := Nat.mul_div_cancel' (h.dvd_left_num j)
  have hid := left_num_identity h j
  rw [← hmul_div, ← Nat.mul_add k₁] at hid
  have heq : j * (m₁ + m₂) =
      (k₁ + k₂) * ((j * m₁) / k₁) + ((k₁ + k₂) * dirIndex m₁ k₁ j + j) / k₁ := by
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k₁) hid; linarith
  have hs_lt : dirIndex m₁ k₁ j < k₁ := by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)
  have hnum_lt : k₁ * (((k₁ + k₂) * dirIndex m₁ k₁ j + j) / k₁) < k₁ * (k₁ + k₂) := by
    rw [hmul_div]; nlinarith
  exact ⟨heq, Nat.lt_of_mul_lt_mul_left hnum_lt⟩

/-- Closed-form left core direction index $s_j = ((k_1 + k_2) s^{(1)}_j + j) / k_1$ ($j < k_1$). -/
theorem AreFareyAdjacent.dirIndex_left {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {j : ℕ} (hj : j < k₁) :
    dirIndex (m₁ + m₂) (k₁ + k₂) j = ((k₁ + k₂) * dirIndex m₁ k₁ j + j) / k₁ := by
  rcases left_div_mod_identity h hj with ⟨heq, hlt⟩
  rw [dirIndex_apply, heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Cleared-denominator left core index identity $k_1 s_j = (k_1 + k_2) s^{(1)}_j + j$. -/
theorem AreFareyAdjacent.mul_dirIndex_left {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {j : ℕ} (hj : j < k₁) :
    k₁ * dirIndex (m₁ + m₂) (k₁ + k₂) j = (k₁ + k₂) * dirIndex m₁ k₁ j + j := by
  rw [h.dirIndex_left hj]; exact Nat.mul_div_cancel' (h.dvd_left_num j)

/-- Natural-number quotient preservation on the left half $0 \le j < k_1$. -/
theorem AreFareyAdjacent.div_left {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {j : ℕ} (hj : j < k₁) : (j * (m₁ + m₂)) / (k₁ + k₂) = (j * m₁) / k₁ := by
  rcases left_div_mod_identity h hj with ⟨heq, hlt⟩
  have hk₁ := one_le_left h
  rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]

/-- Rational floor identity $\lfloor j m / k \rfloor = \lfloor j m_1 / k_1 \rfloor$ ($j < k_1$). -/
theorem AreFareyAdjacent.floor_rat_left {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {j : ℕ} (hj : j < k₁) :
    ⌊((j : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) / ((k₁ + k₂ : ℕ) : ℚ)⌋ =
      ⌊((j : ℚ) * (m₁ : ℚ)) / (k₁ : ℚ)⌋ := by
  have hk₁ := one_le_left h
  rw [← Nat.cast_mul, ← Nat.cast_mul, floor_rat_nat_div (by omega), floor_rat_nat_div hk₁,
    h.div_left hj]

/-- Nonnegativity bound $i \le (k_1 + k_2) s^{(2)}_i$ on the right half $0 \le i < k_2$. -/
theorem AreFareyAdjacent.le_mul_dirIndex_right {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) {i : ℕ} (hi : i < k₂) :
    i ≤ (k₁ + k₂) * dirIndex m₂ k₂ i := by
  have hk₁ := one_le_left h
  rcases isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1 with ⟨_, _, hcop₂⟩
  by_cases hi0 : i = 0
  · subst hi0; omega
  · have hs_pos : 1 ≤ dirIndex m₂ k₂ i := by
      rw [dirIndex_apply]; by_contra h0
      have hdvd : k₂ ∣ i * m₂ := Nat.dvd_of_mod_eq_zero (by omega)
      have hle : k₂ ≤ i := Nat.le_of_dvd (by omega) (hcop₂.symm.dvd_of_dvd_mul_right hdvd)
      omega
    nlinarith

private theorem right_num_identity {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (i : ℕ) :
    k₂ * (i * (m₁ + m₂)) + i =
      k₂ * (((i * m₂) / k₂) * (k₁ + k₂)) + (k₁ + k₂) * dirIndex m₂ k₂ i := by
  rcases areFareyAdjacent_iff_nat.mp h with ⟨_, _, hdet⟩
  have hdiv := Nat.div_add_mod (i * m₂) k₂
  rw [dirIndex_apply]
  calc
    k₂ * (i * (m₁ + m₂)) + i = i * (m₁ * k₂ + 1) + i * m₂ * k₂ := by ring
    _ = i * (m₂ * k₁) + i * m₂ * k₂ := by rw [hdet]
    _ = (i * m₂) * (k₁ + k₂) := by ring
    _ = (k₂ * ((i * m₂) / k₂) + (i * m₂) % k₂) * (k₁ + k₂) := by rw [hdiv]
    _ = k₂ * (((i * m₂) / k₂) * (k₁ + k₂)) + (k₁ + k₂) * ((i * m₂) % k₂) := by ring

/-- Integer divisibility $k_2 \mid (k_1 + k_2) s^{(2)}_i - i$ for Farey-adjacent parameters. -/
theorem AreFareyAdjacent.dvd_right_num_int {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (i : ℕ) :
    (k₂ : ℤ) ∣ ((k₁ + k₂ : ℕ) : ℤ) * (dirIndex m₂ k₂ i : ℤ) - (i : ℤ) := by
  let q' := (i * m₂) / k₂
  refine ⟨(i : ℤ) * ((m₁ + m₂ : ℕ) : ℤ) - (q' : ℤ) * ((k₁ + k₂ : ℕ) : ℤ), ?_⟩
  have hid : ((k₂ * (i * (m₁ + m₂)) + i : ℕ) : ℤ) =
      ((k₂ * (q' * (k₁ + k₂)) + (k₁ + k₂) * dirIndex m₂ k₂ i : ℕ) : ℤ) := by
    exact_mod_cast right_num_identity h i
  simp only [Nat.cast_add, Nat.cast_mul] at hid ⊢; linarith

/-- Natural-number divisibility $k_2 \mid (k_1 + k_2) s^{(2)}_i - i$ for $0 \le i < k_2$. -/
theorem AreFareyAdjacent.dvd_right_num {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i < k₂) : k₂ ∣ (k₁ + k₂) * dirIndex m₂ k₂ i - i := by
  have hdvd_int := h.dvd_right_num_int i
  rw [← Nat.cast_mul, ← Int.ofNat_sub (h.le_mul_dirIndex_right hi)] at hdvd_int
  exact Int.ofNat_dvd.mp hdvd_int

private theorem right_div_mod_identity {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i < k₂) :
    (k₁ + i) * (m₁ + m₂) =
        (k₁ + k₂) * (m₁ + (i * m₂) / k₂) + (1 + ((k₁ + k₂) * dirIndex m₂ k₂ i - i) / k₂) ∧
      1 + ((k₁ + k₂) * dirIndex m₂ k₂ i - i) / k₂ < k₁ + k₂ := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  have hle := h.le_mul_dirIndex_right hi
  have hmul_div := Nat.mul_div_cancel' (h.dvd_right_num hi)
  have hid := right_num_identity h i
  have hid_sub : k₂ * (i * (m₁ + m₂)) =
      k₂ * (((i * m₂) / k₂) * (k₁ + k₂) + ((k₁ + k₂) * dirIndex m₂ k₂ i - i) / k₂) := by
    rw [Nat.mul_add k₂, hmul_div]; omega
  have hi_eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k₂) hid_sub
  have hstar := h.star_det_nat
  have hs_lt : dirIndex m₂ k₂ i < k₂ := by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)
  have hrem_lt : k₂ * (1 + ((k₁ + k₂) * dirIndex m₂ k₂ i - i) / k₂) < k₂ * (k₁ + k₂) := by
    rw [Nat.mul_add k₂, mul_one, hmul_div]; nlinarith
  exact ⟨by nlinarith, Nat.lt_of_mul_lt_mul_left hrem_lt⟩

/-- Closed-form right core index $s_{k_1 + i} = 1 + ((k_1 + k_2) s^{(2)}_i - i) / k_2$. -/
theorem AreFareyAdjacent.dirIndex_right {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i < k₂) :
    dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) = 1 + ((k₁ + k₂) * dirIndex m₂ k₂ i - i) / k₂ := by
  rcases right_div_mod_identity h hi with ⟨heq, hlt⟩
  rw [dirIndex_apply, heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Integer form of the closed-form right core direction index for $0 \le i < k_2$. -/
theorem AreFareyAdjacent.dirIndex_right_int {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i < k₂) :
    (dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) : ℤ) =
      1 + (((k₁ + k₂ : ℕ) : ℤ) * (dirIndex m₂ k₂ i : ℤ) - (i : ℤ)) / (k₂ : ℤ) := by
  rw [h.dirIndex_right hi, Nat.cast_add, Nat.cast_one, Int.natCast_ediv,
    Int.ofNat_sub (h.le_mul_dirIndex_right hi), Nat.cast_mul]

/-- Cleared-denominator right core index identity $k_2 s_{k_1 + i} + i = k_2 + k s^{(2)}_i$. -/
theorem AreFareyAdjacent.mul_dirIndex_right {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i < k₂) :
    k₂ * dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) + i = k₂ + (k₁ + k₂) * dirIndex m₂ k₂ i := by
  have hle := h.le_mul_dirIndex_right hi
  have hmul_div := Nat.mul_div_cancel' (h.dvd_right_num hi)
  rw [h.dirIndex_right hi, Nat.mul_add k₂, mul_one, hmul_div]; omega

/-- Natural-number quotient shift on the right half $0 \le i \le k_2$. -/
theorem AreFareyAdjacent.div_right {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i ≤ k₂) : ((k₁ + i) * (m₁ + m₂)) / (k₁ + k₂) = m₁ + (i * m₂) / k₂ := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  by_cases hlt : i < k₂
  · rcases right_div_mod_identity h hlt with ⟨heq, hrem⟩
    rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]
  · rw [show i = k₂ by omega, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]

/-- Rational floor shift $\lfloor (k_1 + i) m / k \rfloor = m_1 + \lfloor i m_2 / k_2 \rfloor$
for $0 \le i \le k_2$. -/
theorem AreFareyAdjacent.floor_rat_right {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    {i : ℕ} (hi : i ≤ k₂) :
    ⌊(((k₁ + i : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) / ((k₁ + k₂ : ℕ) : ℚ)⌋ =
      (m₁ : ℤ) + ⌊((i : ℚ) * (m₂ : ℚ)) / (k₂ : ℚ)⌋ := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  rw [← Nat.cast_mul, ← Nat.cast_mul, floor_rat_nat_div (by omega), floor_rat_nat_div hk₂,
    h.div_right hi, Nat.cast_add]

/-- Complete index correspondence between $(m_1 + m_2, k_1 + k_2)$ and its Farey-adjacent
parents $(m_1, k_1)$ and $(m_2, k_2)$: closed-form modular indices with exact numerator
divisibility, floor identities across the full range, and the mediant determinant identity. -/
theorem index_correspondence {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    (∀ j < k₁,
      k₁ ∣ (k₁ + k₂) * dirIndex m₁ k₁ j + j ∧
      dirIndex (m₁ + m₂) (k₁ + k₂) j = ((k₁ + k₂) * dirIndex m₁ k₁ j + j) / k₁ ∧
      ⌊((j : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) / ((k₁ + k₂ : ℕ) : ℚ)⌋ =
        ⌊((j : ℚ) * (m₁ : ℚ)) / (k₁ : ℚ)⌋) ∧
    (∀ i < k₂,
      i ≤ (k₁ + k₂) * dirIndex m₂ k₂ i ∧
      k₂ ∣ (k₁ + k₂) * dirIndex m₂ k₂ i - i ∧
      dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) =
        1 + ((k₁ + k₂) * dirIndex m₂ k₂ i - i) / k₂) ∧
    (∀ i ≤ k₂,
      ⌊(((k₁ + i : ℕ) : ℚ) * ((m₁ + m₂ : ℕ) : ℚ)) / ((k₁ + k₂ : ℕ) : ℚ)⌋ =
        (m₁ : ℤ) + ⌊((i : ℚ) * (m₂ : ℚ)) / (k₂ : ℚ)⌋) ∧
    ((k₁ : ℤ) * ((m₁ + m₂ : ℕ) : ℤ) - (m₁ : ℤ) * ((k₁ + k₂ : ℕ) : ℤ) =
        (m₂ : ℤ) * (k₁ : ℤ) - (m₁ : ℤ) * (k₂ : ℤ) ∧
      (k₁ : ℤ) * ((m₁ + m₂ : ℕ) : ℤ) - (m₁ : ℤ) * ((k₁ + k₂ : ℕ) : ℤ) = 1) :=
  ⟨fun j hj ↦ ⟨h.dvd_left_num j, h.dirIndex_left hj, h.floor_rat_left hj⟩,
   fun _ hi ↦ ⟨h.le_mul_dirIndex_right hi, h.dvd_right_num hi, h.dirIndex_right hi⟩,
   fun _ hi ↦ h.floor_rat_right hi,
   h.star_det⟩

/-! ### Mediant Splicing -/

/-- Fan-twist angle decomposition for the left core edges $0 \le j < k_1$ of the mediant. -/
theorem mediant_left_core_angle {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) {j : ℕ} (hj : j < k₁) :
    2 * Real.pi * (dirIndex (m₁ + m₂) (k₁ + k₂) j : ℝ) / ((t * (k₁ + k₂) : ℕ) : ℝ) =
      2 * Real.pi * (dirIndex m₁ k₁ j : ℝ) / ((t * k₁ : ℕ) : ℝ) +
        (j : ℝ) * (2 * Real.pi / ((k₁ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ))) := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk₁0 : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : ((k₁ + k₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (k₁ : ℝ) * (dirIndex (m₁ + m₂) (k₁ + k₂) j : ℝ) =
      ((k₁ + k₂ : ℕ) : ℝ) * (dirIndex m₁ k₁ j : ℝ) + (j : ℝ) := by
    exact_mod_cast h.mul_dirIndex_left hj
  rw [Nat.cast_mul t (k₁ + k₂), Nat.cast_mul t k₁]
  field_simp; linear_combination hmul

/-- Fan-twist angle decomposition for the right core edges $k_1 + i$ ($0 \le i < k_2$). -/
theorem mediant_right_core_angle {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) {i : ℕ} (hi : i < k₂) :
    2 * Real.pi * (dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) : ℝ) / ((t * (k₁ + k₂) : ℕ) : ℝ) =
      2 * Real.pi * (dirIndex m₂ k₂ i : ℝ) / ((t * k₂ : ℕ) : ℝ) +
        2 * Real.pi / ((t * (k₁ + k₂) : ℕ) : ℝ) -
        (i : ℝ) * (2 * Real.pi / ((k₂ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ))) := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk₂0 : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : ((k₁ + k₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (k₂ : ℝ) * (dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) : ℝ) + (i : ℝ) =
      (k₂ : ℝ) + ((k₁ + k₂ : ℕ) : ℝ) * (dirIndex m₂ k₂ i : ℝ) := by
    exact_mod_cast h.mul_dirIndex_right hi
  rw [Nat.cast_mul t (k₁ + k₂), Nat.cast_mul t k₂]
  field_simp; linear_combination hmul

/-- Direction invariance of the terminal edge (angle $2\pi / t$) across the mediant and both
Farey parents. -/
theorem mediant_terminal_dirVec (t : ℕ) {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    dirVec (t * (k₁ + k₂)) (k₁ + k₂) = unitVec (2 * Real.pi / (t : ℝ)) ∧
      dirVec (t * k₁) k₁ = unitVec (2 * Real.pi / (t : ℝ)) ∧
      dirVec (t * k₂) k₂ = unitVec (2 * Real.pi / (t : ℝ)) := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  have hterm : ∀ {k : ℕ}, 1 ≤ k → dirVec (t * k) k = unitVec (2 * Real.pi / (t : ℝ)) :=
    fun hk ↦ by simpa using dirVec_mul_right (t := t) hk 1
  exact ⟨hterm (by omega), hterm hk₁, hterm hk₂⟩

/-- The first $k$ edges of `lowerEdges t m k` are `coreEdges t m k`. -/
theorem take_lowerEdges_eq_coreEdges (t m k : ℕ) :
    (lowerEdges t m k).take k = coreEdges t m k := by
  rw [lowerEdges_def, lowerWord_def, List.map_append, List.take_left' (by simp), ← coreEdges_def]

/-- The core edge list of $(m_1 + m_2, k_1 + k_2)$ equals the fan-twist splice of the core edge
lists of $(m_1, k_1)$ and $(m_2, k_2)$. -/
theorem coreEdges_mediant_eq_fanTwistCoreEdges {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    coreEdges t (m₁ + m₂) (k₁ + k₂) = fanTwistCoreEdges t m₁ k₁ m₂ k₂ := by
  rw [fanTwistCoreEdges_def, fanTwistCoreSplice_def]
  refine List.ext_getElem (by simp) fun idx hidx₁ hidx₂ => ?_
  rw [length_coreEdges] at hidx₁
  by_cases hlt : idx < k₁
  · rw [List.getElem_append_left (by simpa using hlt), getElem_coreEdges _ _ _ hidx₁,
      getElem_fanTwistLeftEdges _ _ _ _ (by simpa using hlt), getElem_coreEdges _ _ _ hlt,
      dirVec_eq_unitVec, dirVec_eq_unitVec, planeRot_unitVec, mediant_left_core_angle h ht hlt]
  · have hge : k₁ ≤ idx := by omega
    have hi : idx - k₁ < k₂ := by omega
    rw [List.getElem_append_right (by simpa using hge), getElem_coreEdges _ _ _ hidx₁,
      show dirIndex (m₁ + m₂) (k₁ + k₂) idx =
        dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + (idx - k₁)) by congr 1; omega]
    simp only [length_fanTwistLeftEdges, length_coreEdges]
    rw [getElem_fanTwistRightEdges _ _ _ _ (by simpa using hi), getElem_coreEdges _ _ _ hi,
      dirVec_eq_unitVec, dirVec_eq_unitVec, planeRot_unitVec, ← add_sub_assoc,
      mediant_right_core_angle h ht hi]

/-- The lower boundary edge list of $(m_1 + m_2, k_1 + k_2)$ equals the full fan-twist spliced
edge list of $(m_1, k_1)$ and $(m_2, k_2)$. -/
theorem lowerEdges_mediant_eq_fanTwistSpliceEdges {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    lowerEdges t (m₁ + m₂) (k₁ + k₂) = fanTwistSpliceEdges t m₁ k₁ m₂ k₂ := by
  rw [lowerEdges_def, lowerWord_def, List.map_append, List.map_singleton, ← coreEdges_def,
    coreEdges_mediant_eq_fanTwistCoreEdges h ht, fanTwistSpliceEdges_def]

/-- The lower boundary polygonal path of $(m_1 + m_2, k_1 + k_2)$ coincides vertex by vertex
with the fan-twist spliced lower path of $(m_1, k_1)$ and $(m_2, k_2)$. -/
theorem lowerPath_mediant_eq_fanTwistSplicePath {t m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    lowerPath t (m₁ + m₂) (k₁ + k₂) = fanTwistSplicePath t m₁ k₁ m₂ k₂ := by
  rw [lowerPath_def, fanTwistSplicePath_def, lowerEdges_mediant_eq_fanTwistSpliceEdges h ht]

/-- Every edge vector in `fanTwistSpliceEdges t m₁ k₁ m₂ k₂` has unit Euclidean norm. -/
theorem norm_mem_fanTwistSpliceEdges (t m₁ k₁ m₂ k₂ : ℕ)
    {e : EuclideanSpace ℝ (Fin 2)} (he : e ∈ fanTwistSpliceEdges t m₁ k₁ m₂ k₂) : ‖e‖ = 1 := by
  rw [fanTwistSpliceEdges_def, fanTwistCoreEdges_def, fanTwistCoreSplice_def, List.mem_append,
    List.mem_append, List.mem_singleton] at he
  rcases he with (heLeft | heRight) | rfl
  · rcases List.mem_iff_getElem.mp heLeft with ⟨j, hj, rfl⟩
    rw [length_fanTwistLeftEdges] at hj
    rw [getElem_fanTwistLeftEdges _ _ _ _ hj, norm_planeRot,
      getElem_coreEdges _ _ _ (by simpa using hj), norm_dirVec]
  · rcases List.mem_iff_getElem.mp heRight with ⟨i, hi, rfl⟩
    rw [length_fanTwistRightEdges] at hi
    rw [getElem_fanTwistRightEdges _ _ _ _ hi, norm_planeRot,
      getElem_coreEdges _ _ _ (by simpa using hi), norm_dirVec]
  · exact norm_dirVec _ _

/-- Mediant splicing: for Farey-adjacent parameters $(m_1, k_1)$ and $(m_2, k_2)$ and common
$t \ge 2$, the lower path of the mediant $(m_1 + m_2, k_1 + k_2)$-prototile coincides vertex by
vertex with the fan-twist splice of the parent core edges plus the common terminal edge of angle
$2\pi / t$, with all edges preserving unit length. -/
theorem mediant_splicing {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) (ht : 2 ≤ t) :
    lowerPath t (m₁ + m₂) (k₁ + k₂) = fanTwistSplicePath t m₁ k₁ m₂ k₂ ∧
      lowerEdges t (m₁ + m₂) (k₁ + k₂) = fanTwistSpliceEdges t m₁ k₁ m₂ k₂ ∧
      coreEdges t (m₁ + m₂) (k₁ + k₂) = fanTwistCoreEdges t m₁ k₁ m₂ k₂ ∧
      dirVec (t * (k₁ + k₂)) (k₁ + k₂) = unitVec (2 * Real.pi / (t : ℝ)) ∧
      dirVec (t * k₁) k₁ = unitVec (2 * Real.pi / (t : ℝ)) ∧
      dirVec (t * k₂) k₂ = unitVec (2 * Real.pi / (t : ℝ)) ∧
      ∀ e ∈ fanTwistSpliceEdges t m₁ k₁ m₂ k₂, ‖e‖ = 1 := by
  rcases mediant_terminal_dirVec t h with ⟨hterm, hterm₁, hterm₂⟩
  exact ⟨lowerPath_mediant_eq_fanTwistSplicePath h ht,
    lowerEdges_mediant_eq_fanTwistSpliceEdges h ht,
    coreEdges_mediant_eq_fanTwistCoreEdges h ht,
    hterm, hterm₁, hterm₂, fun _ he ↦ norm_mem_fanTwistSpliceEdges t m₁ k₁ m₂ k₂ he⟩

/-- Splicing the first $k_1$ edges of `lowerEdges t m₁ k₁` and the first $k_2$ edges of
`lowerEdges t m₂ k₂` via `fanTwistCoreSplice` yields `fanTwistCoreEdges t m₁ k₁ m₂ k₂`. -/
theorem mediant_splicing_take_lowerEdges (t m₁ k₁ m₂ k₂ : ℕ) :
    fanTwistCoreSplice t k₁ k₂ ((lowerEdges t m₁ k₁).take k₁) ((lowerEdges t m₂ k₂).take k₂) =
      fanTwistCoreEdges t m₁ k₁ m₂ k₂ := by
  rw [take_lowerEdges_eq_coreEdges, take_lowerEdges_eq_coreEdges, fanTwistCoreEdges_def]

/-- Concatenating the left fan-twist of `(lowerEdges t m₁ k₁).take k₁` and the right fan-twist
of `(lowerEdges t m₂ k₂).take k₂` yields `fanTwistCoreEdges t m₁ k₁ m₂ k₂`. -/
theorem mediant_splicing_take_lowerEdges_append (t m₁ k₁ m₂ k₂ : ℕ) :
    fanTwistLeftEdges t k₁ k₂ ((lowerEdges t m₁ k₁).take k₁) ++
        fanTwistRightEdges t k₁ k₂ ((lowerEdges t m₂ k₂).take k₂) =
      fanTwistCoreEdges t m₁ k₁ m₂ k₂ := by
  rw [← fanTwistCoreSplice_def, mediant_splicing_take_lowerEdges]

/-! ### Standard Factorization of Carry and Christoffel Words -/

/-- Concatenation $c(m_1 + m_2, k_1 + k_2) = c(m_1, k_1) c(m_2, k_2)$ of binary carry words
under Farey mediant addition. -/
theorem carryWord_mediant_eq_append {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    carryWord (m₁ + m₂) (k₁ + k₂) = carryWord m₁ k₁ ++ carryWord m₂ k₂ := by
  have hk₁ := one_le_left h; have hk₂ := one_le_right h
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  rw [length_carryWord] at hj₁
  by_cases hlt : j < k₁
  · rw [List.getElem_append_left (by simpa using hlt), getElem_carryWord _ _ hj₁,
      getElem_carryWord _ _ hlt, carryLetter_apply, carryLetter_apply, h.div_left hlt]
    by_cases hsucc : j + 1 < k₁
    · rw [h.div_left hsucc]
    · rw [show j + 1 = k₁ by omega, Nat.mul_div_right _ (by omega)]
      simpa using congr_arg (· - (j * m₁) / k₁) (h.div_right (i := 0) (by omega))
  · have hge : k₁ ≤ j := by omega
    have hi : j - k₁ < k₂ := by omega
    rw [List.getElem_append_right (by simpa using hge), getElem_carryWord _ _ hj₁,
      show carryLetter (m₁ + m₂) (k₁ + k₂) j =
        carryLetter (m₁ + m₂) (k₁ + k₂) (k₁ + (j - k₁)) by congr 1; omega]
    simp only [length_carryWord]
    rw [getElem_carryWord _ _ hi, carryLetter_apply, carryLetter_apply, Nat.add_assoc,
      h.div_right (by omega : j - k₁ + 1 ≤ k₂), h.div_right (by omega : j - k₁ ≤ k₂),
      Nat.add_sub_add_left]

/-- Borel--Laubie standard factorization of the lower Christoffel word associated to a mediant
of Farey-adjacent parameters. -/
theorem lowerChristoffel_mediant_eq_append {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    List.lowerChristoffel (k₁ + k₂ - (m₁ + m₂)) (m₁ + m₂) =
      List.lowerChristoffel (k₁ - m₁) m₁ ++ List.lowerChristoffel (k₂ - m₂) m₂ := by
  rcases isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1 with ⟨hk₁, hm₁, _⟩
  rcases isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1 with ⟨hk₂, hm₂, _⟩
  rcases isReducedParam_iff.mp h.mediant_isReducedParam with ⟨hk, hm, _⟩
  have hinj : Function.Injective Bool.toNat := fun a b hab ↦ by cases a <;> cases b <;> simp_all
  refine List.map_injective_iff.mpr hinj ?_
  rw [List.map_append, ← carryWord_eq_map_lowerChristoffel hk hm,
    ← carryWord_eq_map_lowerChristoffel hk₁ hm₁, ← carryWord_eq_map_lowerChristoffel hk₂ hm₂]
  exact carryWord_mediant_eq_append h

/-! ### Offset and Affine Direction-System Conventions -/

/-- General affine direction-system size $n = \alpha k + \beta m$ for fixed $\alpha, \beta$. -/
def affineDirCount (α β : ℤ) (m k : ℕ) : ℤ := α * (k : ℤ) + β * (m : ℤ)

/-- Definitional unfolding of `affineDirCount`. -/
theorem affineDirCount_def (α β : ℤ) (m k : ℕ) :
    affineDirCount α β m k = α * (k : ℤ) + β * (m : ℤ) := by rfl

/-- Evaluation of `affineDirCount`. -/
@[simp, grind =] theorem affineDirCount_apply (α β : ℤ) (m k : ℕ) :
    affineDirCount α β m k = α * (k : ℤ) + β * (m : ℤ) := by rfl

/-- The standard convention $n = t k$ has $(\alpha, \beta) = (t, 0)$ in `affineDirCount`. -/
theorem dirCount_eq_affineDirCount (t m k : ℕ) :
    (dirCount t k : ℤ) = affineDirCount (t : ℤ) 0 m k := by
  simp [dirCount_apply, affineDirCount_apply]

/-- Offset direction-system size $n = 2 (t k - m)$. -/
def offsetDirCount (t m k : ℕ) : ℤ := 2 * ((t : ℤ) * (k : ℤ) - (m : ℤ))

/-- Definitional unfolding of `offsetDirCount`. -/
theorem offsetDirCount_def (t m k : ℕ) :
    offsetDirCount t m k = 2 * ((t : ℤ) * (k : ℤ) - (m : ℤ)) := by rfl

/-- Evaluation of `offsetDirCount`. -/
@[simp, grind =] theorem offsetDirCount_apply (t m k : ℕ) :
    offsetDirCount t m k = 2 * ((t : ℤ) * (k : ℤ) - (m : ℤ)) := by rfl

/-- The offset convention $n = 2(t k - m)$ has $(\alpha, \beta) = (2t, -2)$ in `affineDirCount`. -/
theorem offsetDirCount_eq_affineDirCount (t m k : ℕ) :
    offsetDirCount t m k = affineDirCount (2 * (t : ℤ)) (-2) m k := by
  rw [offsetDirCount_apply, affineDirCount_apply]; ring

/-- Positivity $2(t k - m) > 0$ of `offsetDirCount` for $t \ge 2$ and reduced $(m, k)$. -/
theorem offsetDirCount_pos {t m k : ℕ} (ht : 2 ≤ t) (h : IsReducedParam m k) :
    0 < offsetDirCount t m k := by
  rcases isReducedParam_iff.mp h with ⟨hk, hmk, _⟩
  rw [offsetDirCount_apply]
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hmk' : (m : ℤ) ≤ (k : ℤ) := by exact_mod_cast hmk
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  nlinarith

private theorem offset_affine_ne_zero {t m k : ℕ} (ht : 2 ≤ t) (h : IsReducedParam m k) :
    affineDirCount (2 * (t : ℤ)) (-2) m k ≠ 0 := by
  rw [← offsetDirCount_eq_affineDirCount]; exact (offsetDirCount_pos ht h).ne'

/-- Additivity of `affineDirCount` under mediant addition $(m_1 + m_2, k_1 + k_2)$. -/
theorem affineDirCount_add (α β : ℤ) (m₁ k₁ m₂ k₂ : ℕ) :
    affineDirCount α β (m₁ + m₂) (k₁ + k₂) =
      affineDirCount α β m₁ k₁ + affineDirCount α β m₂ k₂ := by
  simp only [affineDirCount_apply, Nat.cast_add]; ring

/-- Additivity of `offsetDirCount` under mediant addition $(m_1 + m_2, k_1 + k_2)$. -/
theorem offsetDirCount_add (t m₁ k₁ m₂ k₂ : ℕ) :
    offsetDirCount t (m₁ + m₂) (k₁ + k₂) = offsetDirCount t m₁ k₁ + offsetDirCount t m₂ k₂ := by
  simp only [offsetDirCount_eq_affineDirCount]
  exact affineDirCount_add (2 * (t : ℤ)) (-2) m₁ k₁ m₂ k₂

/-- Constant left Farey residue $k n_1 - k_1 n = -\beta$ for $n = \alpha k + \beta m$. -/
theorem affineDirCount_left_residue (α β : ℤ) {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    ((k₁ + k₂ : ℕ) : ℤ) * affineDirCount α β m₁ k₁ -
        (k₁ : ℤ) * affineDirCount α β (m₁ + m₂) (k₁ + k₂) = -β := by
  have hdet := h.star_det.2; simp only [affineDirCount_apply]; linear_combination -β * hdet

/-- Constant right Farey residue $k n_2 - k_2 n = \beta$ for $n = \alpha k + \beta m$. -/
theorem affineDirCount_right_residue (α β : ℤ) {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    ((k₁ + k₂ : ℕ) : ℤ) * affineDirCount α β m₂ k₂ -
        (k₂ : ℤ) * affineDirCount α β (m₁ + m₂) (k₁ + k₂) = β := by
  rcases areFareyAdjacent_iff.mp h with ⟨_, _, hdet⟩
  simp only [affineDirCount_apply, Nat.cast_add]; linear_combination β * hdet

/-- Constant left Farey residue $k n_1 - k_1 n = 2$ for the offset convention $n = 2(t k - m)$. -/
theorem offsetDirCount_left_residue (t : ℕ) {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    ((k₁ + k₂ : ℕ) : ℤ) * offsetDirCount t m₁ k₁ -
        (k₁ : ℤ) * offsetDirCount t (m₁ + m₂) (k₁ + k₂) = 2 := by
  rw [offsetDirCount_eq_affineDirCount, offsetDirCount_eq_affineDirCount]
  exact affineDirCount_left_residue (2 * (t : ℤ)) (-2) h

/-- Constant right Farey residue $k n_2 - k_2 n = -2$ for the offset convention $n = 2(t k - m)$. -/
theorem offsetDirCount_right_residue (t : ℕ) {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    ((k₁ + k₂ : ℕ) : ℤ) * offsetDirCount t m₂ k₂ -
        (k₂ : ℤ) * offsetDirCount t (m₁ + m₂) (k₁ + k₂) = -2 := by
  rw [offsetDirCount_eq_affineDirCount, offsetDirCount_eq_affineDirCount]
  exact affineDirCount_right_residue (2 * (t : ℤ)) (-2) h

/-- Closed-form edge rotation difference on the left half $0 \le j < k_1$ under a general
nonzero affine convention $n = \alpha k + \beta m$. -/
theorem affineDirCount_left_rot {α β : ℤ} {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (hn₁ : affineDirCount α β m₁ k₁ ≠ 0) (hn : affineDirCount α β (m₁ + m₂) (k₁ + k₂) ≠ 0)
    {j : ℕ} (hj : j < k₁) :
    2 * Real.pi * (dirIndex (m₁ + m₂) (k₁ + k₂) j : ℝ) /
        (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) -
      2 * Real.pi * (dirIndex m₁ k₁ j : ℝ) / (affineDirCount α β m₁ k₁ : ℝ) =
      2 * Real.pi *
        ((j : ℝ) / ((k₁ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ)) -
          (β : ℝ) * (dirIndex m₁ k₁ j : ℝ) /
            ((k₁ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) *
              (affineDirCount α β m₁ k₁ : ℝ))) := by
  have hk₁ := one_le_left h; have hk₁0 : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₁0 : (affineDirCount α β m₁ k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  have hn0 : (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmul : (k₁ : ℝ) * (dirIndex (m₁ + m₂) (k₁ + k₂) j : ℝ) =
      ((k₁ + k₂ : ℕ) : ℝ) * (dirIndex m₁ k₁ j : ℝ) + (j : ℝ) := by
    exact_mod_cast h.mul_dirIndex_left hj
  have hres : ((k₁ + k₂ : ℕ) : ℝ) * (affineDirCount α β m₁ k₁ : ℝ) -
      (k₁ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) = -(β : ℝ) := by
    exact_mod_cast affineDirCount_left_residue α β h
  field_simp
  linear_combination (affineDirCount α β m₁ k₁ : ℝ) * hmul + (dirIndex m₁ k₁ j : ℝ) * hres

/-- Closed-form edge rotation difference on the right half $0 \le i < k_2$ under a general
nonzero affine convention $n = \alpha k + \beta m$. -/
theorem affineDirCount_right_rot {α β : ℤ} {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (hn₂ : affineDirCount α β m₂ k₂ ≠ 0) (hn : affineDirCount α β (m₁ + m₂) (k₁ + k₂) ≠ 0)
    {i : ℕ} (hi : i < k₂) :
    2 * Real.pi * (dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) : ℝ) /
        (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) -
      2 * Real.pi * (dirIndex m₂ k₂ i : ℝ) / (affineDirCount α β m₂ k₂ : ℝ) =
      2 * Real.pi *
        (1 / (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) -
          (i : ℝ) / ((k₂ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ)) +
          (β : ℝ) * (dirIndex m₂ k₂ i : ℝ) /
            ((k₂ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) *
              (affineDirCount α β m₂ k₂ : ℝ))) := by
  have hk₂ := one_le_right h; have hk₂0 : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂0 : (affineDirCount α β m₂ k₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₂
  have hn0 : (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmul : (k₂ : ℝ) * (dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) : ℝ) + (i : ℝ) =
      (k₂ : ℝ) + ((k₁ + k₂ : ℕ) : ℝ) * (dirIndex m₂ k₂ i : ℝ) := by
    exact_mod_cast h.mul_dirIndex_right hi
  have hres : ((k₁ + k₂ : ℕ) : ℝ) * (affineDirCount α β m₂ k₂ : ℝ) -
      (k₂ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) = (β : ℝ) := by
    exact_mod_cast affineDirCount_right_residue α β h
  field_simp
  linear_combination (affineDirCount α β m₂ k₂ : ℝ) * hmul + (dirIndex m₂ k₂ i : ℝ) * hres

/-- Terminal-edge rotation $-2\pi \beta / (n n_1)$ relative to the first parent under a general
nonzero affine convention $n = \alpha k + \beta m$. -/
theorem affineDirCount_terminal_rot {α β : ℤ} {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (hn₁ : affineDirCount α β m₁ k₁ ≠ 0) (hn : affineDirCount α β (m₁ + m₂) (k₁ + k₂) ≠ 0) :
    2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) / (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) -
      2 * Real.pi * (k₁ : ℝ) / (affineDirCount α β m₁ k₁ : ℝ) =
      -2 * Real.pi * (β : ℝ) /
        ((affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) * (affineDirCount α β m₁ k₁ : ℝ)) := by
  have hn₁0 : (affineDirCount α β m₁ k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  have hn0 : (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hres : ((k₁ + k₂ : ℕ) : ℝ) * (affineDirCount α β m₁ k₁ : ℝ) -
      (k₁ : ℝ) * (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) = -(β : ℝ) := by
    exact_mod_cast affineDirCount_left_residue α β h
  field_simp; linear_combination hres

/-- Under a nonzero affine convention $n = \alpha k + \beta m$, the terminal edge is
direction-invariant (equivalently, the $\beta$-dependent deviation term vanishes identically)
iff $\beta = 0$. -/
theorem affineDirCount_terminal_rot_eq_zero_iff {α β : ℤ} {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (hn₁ : affineDirCount α β m₁ k₁ ≠ 0) (hn : affineDirCount α β (m₁ + m₂) (k₁ + k₂) ≠ 0) :
    2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) / (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) -
        2 * Real.pi * (k₁ : ℝ) / (affineDirCount α β m₁ k₁ : ℝ) = 0 ↔ β = 0 := by
  rw [affineDirCount_terminal_rot h hn₁ hn, div_eq_zero_iff]
  have hn₁0 : (affineDirCount α β m₁ k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  have hn0 : (affineDirCount α β (m₁ + m₂) (k₁ + k₂) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hpi : -2 * Real.pi ≠ 0 := by linarith [Real.pi_pos]
  simp only [mul_ne_zero hn0 hn₁0, or_false, mul_eq_zero, hpi, false_or, Int.cast_eq_zero]

/-- Closed-form left core edge rotation under the offset convention $n = 2(t k - m)$ ($t \ge 2$). -/
theorem offsetDirCount_left_rot {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) {j : ℕ} (hj : j < k₁) :
    2 * Real.pi * (dirIndex (m₁ + m₂) (k₁ + k₂) j : ℝ) /
        (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) -
      2 * Real.pi * (dirIndex m₁ k₁ j : ℝ) / (offsetDirCount t m₁ k₁ : ℝ) =
      2 * Real.pi *
        ((j : ℝ) / ((k₁ : ℝ) * (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ)) +
          2 * (dirIndex m₁ k₁ j : ℝ) /
            ((k₁ : ℝ) * (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) *
              (offsetDirCount t m₁ k₁ : ℝ))) := by
  have hrot := affineDirCount_left_rot h (offset_affine_ne_zero ht (areFareyAdjacent_iff.mp h).1)
    (offset_affine_ne_zero ht h.mediant_isReducedParam) hj
  simp only [← offsetDirCount_eq_affineDirCount] at hrot; convert hrot using 2; ring

/-- Closed-form right core edge rotation under the offset convention $n = 2(t k - m)$
($t \ge 2$). -/
theorem offsetDirCount_right_rot {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) {i : ℕ} (hi : i < k₂) :
    2 * Real.pi * (dirIndex (m₁ + m₂) (k₁ + k₂) (k₁ + i) : ℝ) /
        (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) -
      2 * Real.pi * (dirIndex m₂ k₂ i : ℝ) / (offsetDirCount t m₂ k₂ : ℝ) =
      2 * Real.pi *
        (1 / (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) -
          (i : ℝ) / ((k₂ : ℝ) * (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ)) -
          2 * (dirIndex m₂ k₂ i : ℝ) /
            ((k₂ : ℝ) * (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) *
              (offsetDirCount t m₂ k₂ : ℝ))) := by
  have hrot := affineDirCount_right_rot h
    (offset_affine_ne_zero ht (areFareyAdjacent_iff.mp h).2.1)
    (offset_affine_ne_zero ht h.mediant_isReducedParam) hi
  simp only [← offsetDirCount_eq_affineDirCount] at hrot; convert hrot using 2; ring

/-- Terminal-edge rotation $4\pi / (n n_1)$ relative to the first parent under the offset
convention $n = 2(t k - m)$ ($t \ge 2$). -/
theorem offsetDirCount_terminal_rot {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) :
    2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) / (offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) -
      2 * Real.pi * (k₁ : ℝ) / (offsetDirCount t m₁ k₁ : ℝ) =
      4 * Real.pi /
        ((offsetDirCount t (m₁ + m₂) (k₁ + k₂) : ℝ) * (offsetDirCount t m₁ k₁ : ℝ)) := by
  have hrot := affineDirCount_terminal_rot h
    (offset_affine_ne_zero ht (areFareyAdjacent_iff.mp h).1)
    (offset_affine_ne_zero ht h.mediant_isReducedParam)
  simp only [← offsetDirCount_eq_affineDirCount] at hrot; convert hrot using 1; ring

end Papers.arxiv_2609_01270
