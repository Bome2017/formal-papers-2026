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
public import PaperLib.MeasureTheory.Geometric.FourCornerCantor

/-!
# Vile and Dopey Numbers, Parameter Tiling `T`, and Projection Representations of `E(x, y)`

This module formalizes the arithmetic sets $V$ and $D$, the characteristic function $c$, the
parameter tiling $T$, the four-corner Cantor set projection representations of $E(x, y)$, and the
recursive arithmetic properties of $V$, $D$, and $c$ from Natalia Jurga and Dmytro Karvatskyi,
*"From Dimension Drop to Aperiodic Order"* (`arXiv:2609.24623v1`), inside
`namespace Papers.arxiv_2609_24623` under standard Lean axioms:

1. **Vile and dopey numbers, characteristic function, and parameter tiling (`vileSet`, `dopeySet`,
   `vileChar`, `paramTiling`)**:
   partition of positive natural numbers into $V$ (last nonzero quaternary digit in $\{1, 3\}$,
   equivalently even $2$-adic valuation) and $D$ (last nonzero quaternary digit $2$, equivalently
   odd $2$-adic valuation), characteristic function $c : \mathbb{N} \to \{0, 1\}$, two-colouring
   $T(x, y) \in \{0, 1\}$ (Definition 1.1), and initial terms
   $1, 3, 4, 5, 7, 9 \in V$ and $2, 6, 8, 10 \in D$.
2. **Projection representations of `E(x, y)` (`biGeomSet_eq_mul_slantProj`,
   `biGeomSet_eq_sqrt_mul_orthoProj`, `biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet`,
   `biGeomSet_eq_nat_mul_quatProjSet`)**:
   identities $E(x, y) = y \pi_{x/y}(\frac{1}{3} C) = \sqrt{x^2 + y^2}\, P_{x/y}(\frac{1}{3} C)$
   from Section 2.3, together with rational scaling formulas
   $E(x, y) = \frac{y}{3} \pi_{p/q}(C)$ for $x/y = p/q$ and $E(gp, gq) = g K_{p,q}$.
3. **Arithmetic and recursive properties (`Lemma 4.1` and `Corollary 4.2`)**:
   doubling and quadrupling laws $n \in V \iff 2n \in D$, $n \in V \iff 4n \in V$,
   $n \in D \iff 4n \in D$, membership of odd positives in $V$ and $4n - 2$ in $D$, and the
   quaternary block recursion $(c(4n - 3), c(4n - 2), c(4n - 1), c(4n)) = (1, 0, 1, c(n))$.

## Main declarations

- `Papers.arxiv_2609_24623.vileSet`, `Papers.arxiv_2609_24623.dopeySet`,
  `Papers.arxiv_2609_24623.vileChar`, `Papers.arxiv_2609_24623.paramTiling`
- `Papers.arxiv_2609_24623.mem_vileSet_iff_even_padicValNat`,
  `Papers.arxiv_2609_24623.mem_vileSet_iff_mod_four`,
  `Papers.arxiv_2609_24623.mem_dopeySet_iff_lastNonzeroQuatDigit`,
  `Papers.arxiv_2609_24623.mem_dopeySet_iff_odd_padicValNat`,
  `Papers.arxiv_2609_24623.disjoint_vileSet_dopeySet`,
  `Papers.arxiv_2609_24623.vileSet_union_dopeySet`
- `Papers.arxiv_2609_24623.one_div_three_smul_fourCornerCantorSet`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_mul_slantProj`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_sqrt_mul_orthoProj`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_nat_mul_quatProjSet`
- `Papers.arxiv_2609_24623.vileSet_iff_two_mul_dopeySet`,
  `Papers.arxiv_2609_24623.vileSet_iff_four_mul_vileSet`,
  `Papers.arxiv_2609_24623.dopeySet_iff_four_mul_dopeySet`,
  `Papers.arxiv_2609_24623.odd_mem_vileSet`,
  `Papers.arxiv_2609_24623.four_mul_sub_two_mem_dopeySet`,
  `Papers.arxiv_2609_24623.vileChar_four_mul_sub_three`,
  `Papers.arxiv_2609_24623.vileChar_four_mul_sub_two`,
  `Papers.arxiv_2609_24623.vileChar_four_mul_sub_one`,
  `Papers.arxiv_2609_24623.vileChar_four_mul`

## Source correspondence

- `aperiodic3.tex` (`arXiv:2609.24623v1`):
  - Section 1.1 & Definition 1.1: `vileSet`, `dopeySet`, `vileChar`,
    `paramTiling`, initial terms `1, 3, 4, 5, 7, 9 ∈ vileSet` and `2, 6, 8, 10 ∈ dopeySet`.
  - Section 2.3: `biGeomSet_eq_mul_slantProj`,
    `biGeomSet_eq_sqrt_mul_orthoProj`, `biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet`,
    `biGeomSet_eq_nat_mul_quatProjSet`.
  - Lemma 4.1: `vileSet_iff_two_mul_dopeySet`,
    `vileSet_iff_four_mul_vileSet`, `dopeySet_iff_four_mul_dopeySet`, `odd_mem_vileSet`,
    `four_mul_sub_two_mem_dopeySet`.
  - Corollary 4.2: `vileChar_four_mul_sub_three`,
    `vileChar_four_mul_sub_two`, `vileChar_four_mul_sub_one`, `vileChar_four_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24623

open PaperLib
open scoped Pointwise

/-! ### Section 1.1: Vile and dopey numbers, characteristic function, and parameter tiling -/

section VileDopeyTiling

/-- The set `V` of vile numbers: positive natural numbers whose last nonzero quaternary digit is
odd (`1` or `3`). -/
def vileSet : Set ℕ := {n : ℕ | 0 < n ∧ Odd (Nat.lastNonzeroQuatDigit n)}

/-- Definitional unfolding of `vileSet`. -/
lemma vileSet_def :
    vileSet = {n : ℕ | 0 < n ∧ Odd (Nat.lastNonzeroQuatDigit n)} := by rfl

/-- Membership characterization of `vileSet`. -/
@[simp, grind =]
lemma mem_vileSet_iff {n : ℕ} :
    n ∈ vileSet ↔ 0 < n ∧ Odd (Nat.lastNonzeroQuatDigit n) := Iff.rfl

/-- For `n > 0`, `n ∈ vileSet` if and only if `padicValNat 2 n` is even. -/
theorem mem_vileSet_iff_even_padicValNat {n : ℕ} (hn : 0 < n) :
    n ∈ vileSet ↔ Even (padicValNat 2 n) := by
  rw [mem_vileSet_iff, and_iff_right hn, Nat.odd_lastNonzeroQuatDigit_iff_even_multiplicity hn]

/-- When `4` does not divide `n`, `n ∈ vileSet` if and only if `n % 4 = 1` or `n % 4 = 3`. -/
theorem mem_vileSet_iff_mod_four {n : ℕ} (hn : n % 4 ≠ 0) :
    n ∈ vileSet ↔ n % 4 = 1 ∨ n % 4 = 3 := by
  have hpos : 0 < n := by omega
  rw [mem_vileSet_iff, and_iff_right hpos, Nat.lastNonzeroQuatDigit_eq_mod_four hn, Nat.odd_iff]
  omega

/-- The set `D` of dopey numbers: positive natural numbers not in `vileSet`. -/
def dopeySet : Set ℕ := {n : ℕ | 0 < n ∧ n ∉ vileSet}

/-- Definitional unfolding of `dopeySet`. -/
lemma dopeySet_def : dopeySet = {n : ℕ | 0 < n ∧ n ∉ vileSet} := by rfl

/-- Membership characterization of `dopeySet`. -/
@[simp, grind =]
lemma mem_dopeySet_iff {n : ℕ} : n ∈ dopeySet ↔ 0 < n ∧ n ∉ vileSet := Iff.rfl

/-- For `n > 0`, `n ∈ dopeySet` if and only if its last nonzero quaternary digit is `2`. -/
theorem mem_dopeySet_iff_lastNonzeroQuatDigit {n : ℕ} (hn : 0 < n) :
    n ∈ dopeySet ↔ Nat.lastNonzeroQuatDigit n = 2 := by
  rw [mem_dopeySet_iff, and_iff_right hn, mem_vileSet_iff]
  rcases Nat.lastNonzeroQuatDigit_eq_one_two_or_three hn with h | h | h <;> rw [h]
  · exact iff_of_false (fun h' ↦ h' ⟨hn, ⟨0, rfl⟩⟩) (by omega)
  · exact iff_of_true (by rintro ⟨_, k, hk⟩; omega) rfl
  · exact iff_of_false (fun h' ↦ h' ⟨hn, ⟨1, rfl⟩⟩) (by omega)

/-- For `n > 0`, `n ∈ dopeySet` if and only if `padicValNat 2 n` is odd. -/
theorem mem_dopeySet_iff_odd_padicValNat {n : ℕ} (hn : 0 < n) :
    n ∈ dopeySet ↔ Odd (padicValNat 2 n) := by
  rw [mem_dopeySet_iff, and_iff_right hn, mem_vileSet_iff_even_padicValNat hn,
    Nat.not_even_iff_odd]

/-- `vileSet` and `dopeySet` are disjoint. -/
theorem disjoint_vileSet_dopeySet : Disjoint vileSet dopeySet :=
  Set.disjoint_left.mpr fun _ hnV hnD ↦ hnD.2 hnV

/-- `vileSet` and `dopeySet` partition the positive natural numbers `{n : ℕ | 0 < n}`. -/
theorem vileSet_union_dopeySet : vileSet ∪ dopeySet = {n : ℕ | 0 < n} := by
  ext n
  refine ⟨fun h ↦ h.elim (fun hV ↦ hV.1) (fun hD ↦ hD.1), fun hn ↦ ?_⟩
  by_cases hV : n ∈ vileSet
  · exact Or.inl hV
  · exact Or.inr ⟨hn, hV⟩

/-- Characteristic function `c : ℕ → {0, 1}` of `vileSet`. -/
noncomputable def vileChar (n : ℕ) : ℕ :=
  @ite ℕ (n ∈ vileSet) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `vileChar`. -/
lemma vileChar_def (n : ℕ) :
    vileChar n = @ite ℕ (n ∈ vileSet) (Classical.propDecidable _) 1 0 := by rfl

/-- `vileChar n = 1` if and only if `n ∈ vileSet`. -/
@[simp, grind =]
theorem vileChar_eq_one_iff {n : ℕ} : vileChar n = 1 ↔ n ∈ vileSet := by
  rw [vileChar_def]; split_ifs with h <;> simp [h]

/-- For `n > 0`, `vileChar n = 0` if and only if `n ∈ dopeySet`. -/
theorem vileChar_eq_zero_iff {n : ℕ} (hn : 0 < n) : vileChar n = 0 ↔ n ∈ dopeySet := by
  rw [vileChar_def, mem_dopeySet_iff, and_iff_right hn]; split_ifs with h <;> simp [h]

/-- `vileChar n` is always bounded above by `1`. -/
theorem vileChar_le_one (n : ℕ) : vileChar n ≤ 1 := by
  rw [vileChar_def]; split_ifs <;> omega

/-- `vileChar n` takes values in `{0, 1}`. -/
theorem vileChar_eq_zero_or_one (n : ℕ) : vileChar n = 0 ∨ vileChar n = 1 := by
  rw [vileChar_def]; split_ifs <;> simp

/-- `0 < vileChar n` if and only if `n ∈ vileSet`. -/
theorem vileChar_pos_mem_iff {n : ℕ} : 0 < vileChar n ↔ n ∈ vileSet := by
  rw [vileChar_def]; split_ifs with h <;> simp [h]

/-- Definition 1.1: the parameter tiling `T : ℕ → ℕ → ℕ` taking value `1`
(black) when `vileChar x ≠ vileChar y` and `0` (white) when `vileChar x = vileChar y`. -/
noncomputable def paramTiling (x y : ℕ) : ℕ := if vileChar x ≠ vileChar y then 1 else 0

/-- Definitional unfolding of `paramTiling`. -/
lemma paramTiling_def (x y : ℕ) :
    paramTiling x y = if vileChar x ≠ vileChar y then 1 else 0 := by rfl

/-- `paramTiling x y = 1` if and only if `vileChar x ≠ vileChar y`. -/
@[simp, grind =]
theorem paramTiling_eq_one_iff {x y : ℕ} :
    paramTiling x y = 1 ↔ vileChar x ≠ vileChar y := by
  rw [paramTiling_def]; split_ifs with h <;> simp [h]

/-- `paramTiling x y = 0` if and only if `vileChar x = vileChar y`. -/
@[simp, grind =]
theorem paramTiling_eq_zero_iff {x y : ℕ} :
    paramTiling x y = 0 ↔ vileChar x = vileChar y := by
  rw [paramTiling_def]
  split_ifs with h
  · exact iff_of_false id h
  · exact iff_of_true rfl (not_ne_iff.mp h)

/-- `paramTiling x y` takes values in `{0, 1}`. -/
theorem paramTiling_eq_zero_or_one (x y : ℕ) :
    paramTiling x y = 0 ∨ paramTiling x y = 1 := by
  rw [paramTiling_def]; split_ifs <;> simp

/-- Symmetry of the parameter tiling with respect to the diagonal `y = x`. -/
theorem paramTiling_comm (x y : ℕ) : paramTiling x y = paramTiling y x := by
  rw [paramTiling_def, paramTiling_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd (Ne.symm h2) h1
  · rfl

/-- `paramTiling x y = 1` whenever one of `x, y` lies in `vileSet` and the other in `dopeySet`. -/
theorem paramTiling_eq_one_of_mem {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    paramTiling x y = 1 := by
  rw [paramTiling_eq_one_iff]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [vileChar_eq_one_iff.mpr hx, (vileChar_eq_zero_iff hy.1).mpr hy]; decide
  · rw [(vileChar_eq_zero_iff hx.1).mpr hx, vileChar_eq_one_iff.mpr hy]; decide

/-- `paramTiling x y = 0` whenever `x` and `y` both lie in `vileSet` or both lie in `dopeySet`. -/
theorem paramTiling_eq_zero_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    paramTiling x y = 0 := by
  rw [paramTiling_eq_zero_iff]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [vileChar_eq_one_iff.mpr hx, vileChar_eq_one_iff.mpr hy]
  · rw [(vileChar_eq_zero_iff hx.1).mpr hx, (vileChar_eq_zero_iff hy.1).mpr hy]

/-- Initial vile number `1 ∈ vileSet`. -/
theorem one_mem_vileSet : 1 ∈ vileSet :=
  (mem_vileSet_iff_mod_four (by decide)).mpr (Or.inl rfl)

/-- Initial vile number `3 ∈ vileSet`. -/
theorem three_mem_vileSet : 3 ∈ vileSet :=
  (mem_vileSet_iff_mod_four (by decide)).mpr (Or.inr rfl)

/-- Initial vile number `4 ∈ vileSet`. -/
theorem four_mem_vileSet : 4 ∈ vileSet := by
  refine ⟨by decide, ?_⟩
  rw [show (4 : ℕ) = 4 * 1 by rfl, Nat.lastNonzeroQuatDigit_four_mul,
    Nat.lastNonzeroQuatDigit_eq_mod_four (by decide)]
  exact ⟨0, rfl⟩

/-- Initial vile number `5 ∈ vileSet`. -/
theorem five_mem_vileSet : 5 ∈ vileSet :=
  (mem_vileSet_iff_mod_four (by decide)).mpr (Or.inl rfl)

/-- Initial vile number `7 ∈ vileSet`. -/
theorem seven_mem_vileSet : 7 ∈ vileSet :=
  (mem_vileSet_iff_mod_four (by decide)).mpr (Or.inr rfl)

/-- Initial vile number `9 ∈ vileSet`. -/
theorem nine_mem_vileSet : 9 ∈ vileSet :=
  (mem_vileSet_iff_mod_four (by decide)).mpr (Or.inl rfl)

/-- Initial dopey number `2 ∈ dopeySet`. -/
theorem two_mem_dopeySet : 2 ∈ dopeySet :=
  (mem_dopeySet_iff_lastNonzeroQuatDigit (by decide)).mpr
    (Nat.lastNonzeroQuatDigit_eq_mod_four (by decide))

/-- Initial dopey number `6 ∈ dopeySet`. -/
theorem six_mem_dopeySet : 6 ∈ dopeySet :=
  (mem_dopeySet_iff_lastNonzeroQuatDigit (by decide)).mpr
    (Nat.lastNonzeroQuatDigit_eq_mod_four (by decide))

/-- Initial dopey number `8 ∈ dopeySet`. -/
theorem eight_mem_dopeySet : 8 ∈ dopeySet := by
  rw [mem_dopeySet_iff_lastNonzeroQuatDigit (by decide), show (8 : ℕ) = 4 * 2 by rfl,
    Nat.lastNonzeroQuatDigit_four_mul, Nat.lastNonzeroQuatDigit_eq_mod_four (by decide)]

/-- Initial dopey number `10 ∈ dopeySet`. -/
theorem ten_mem_dopeySet : 10 ∈ dopeySet :=
  (mem_dopeySet_iff_lastNonzeroQuatDigit (by decide)).mpr
    (Nat.lastNonzeroQuatDigit_eq_mod_four (by decide))

end VileDopeyTiling

/-! ### Section 2.3: Projection representations of `E(x, y)` -/

section ProjectionRepresentations

private def quatFst (d : Fin 4) : Bool := d = 1 ∨ d = 3
private def quatSnd (d : Fin 4) : Bool := d = 2 ∨ d = 3
private def quatEncode (a b : Bool) : Fin 4 :=
  if b then (if a then 3 else 2) else (if a then 1 else 0)

private lemma quatFst_quatEncode (a b : Bool) : quatFst (quatEncode a b) = a := by
  cases a <;> cases b <;> decide

private lemma quatSnd_quatEncode (a b : Bool) : quatSnd (quatEncode a b) = b := by
  cases a <;> cases b <;> decide

private lemma summable_bit_three_div_pow_four (ε : ℕ → Bool) :
    Summable fun n : ℕ ↦ if ε n then (3 : ℝ) / 4 ^ (n + 1) else 0 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (3 / 4))
  have h4 : (3 : ℝ) / 4 ^ (n + 1) = (3 / 4) * (1 / 4 : ℝ) ^ n := by
    rw [pow_succ', one_div, inv_pow]; ring
  split_ifs <;> [exact h4.le; positivity]

private lemma biGeomEval_eq_linear (x y : ℝ) (d : ℕ → Fin 4) :
    biGeomEval x y d =
      x * ((∑' n : ℕ, if quatFst (d n) then (3 : ℝ) / 4 ^ (n + 1) else 0) / 3) +
        y * ((∑' n : ℕ, if quatSnd (d n) then (3 : ℝ) / 4 ^ (n + 1) else 0) / 3) := by
  rw [biGeomEval_def,
    show ∀ a b : ℝ, x * (a / 3) + y * (b / 3) = (x / 3) * a + (y / 3) * b from fun a b ↦ by ring,
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_bit_three_div_pow_four (fun n ↦ quatFst (d n))).mul_left (x / 3)).tsum_add
      ((summable_bit_three_div_pow_four (fun n ↦ quatSnd (d n))).mul_left (y / 3))]
  congr 1; ext n; generalize hd : d n = j; fin_cases j <;> simp [quatFst, quatSnd] <;> ring

private lemma biGeomSet_eq_linear_fourCornerCantorSet (x y : ℝ) :
    biGeomSet x y =
      (fun p : ℝ × ℝ ↦ x * (p.1 / 3) + y * (p.2 / 3)) '' Real.fourCornerCantorSet := by
  ext z
  simp only [mem_biGeomSet_iff, Set.mem_image, Real.mem_fourCornerCantorSet_iff,
    Real.mem_quarterCantorSet_iff]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨(∑' n : ℕ, if quatFst (d n) then (3 : ℝ) / 4 ^ (n + 1) else 0,
        ∑' n : ℕ, if quatSnd (d n) then (3 : ℝ) / 4 ^ (n + 1) else 0),
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, (biGeomEval_eq_linear x y d).symm⟩
  · rintro ⟨⟨u, v⟩, ⟨⟨ε₁, rfl⟩, ⟨ε₂, rfl⟩⟩, rfl⟩
    refine ⟨fun n ↦ quatEncode (ε₁ n) (ε₂ n), ?_⟩
    rw [biGeomEval_eq_linear]; simp_rw [quatFst_quatEncode, quatSnd_quatEncode]

/-- Pointwise scaling `(1 / 3 : ℝ) • Real.fourCornerCantorSet` coincides with coordinatewise
division by `3`. -/
theorem one_div_three_smul_fourCornerCantorSet :
    (1 / 3 : ℝ) • Real.fourCornerCantorSet =
      (fun p : ℝ × ℝ ↦ (p.1 / 3, p.2 / 3)) '' Real.fourCornerCantorSet := by
  have hpt : ∀ p : ℝ × ℝ, (1 / 3 : ℝ) • p = (p.1 / 3, p.2 / 3) := fun ⟨a, b⟩ ↦ by
    ext <;> simp [div_eq_mul_inv, mul_comm]
  ext q; simp only [Set.mem_smul_set, Set.mem_image, hpt]

private lemma slantProj_smul_fourCornerCantorSet (c τ : ℝ) :
    Real.slantProj τ '' (c • Real.fourCornerCantorSet) =
      (c * ·) '' (Real.slantProj τ '' Real.fourCornerCantorSet) := by
  have hpt : ∀ p : ℝ × ℝ, Real.slantProj τ (c • p) = c * Real.slantProj τ p :=
    fun ⟨a, b⟩ ↦ by simp [Real.slantProj_apply]; ring
  ext z; simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨Real.slantProj τ p, ⟨p, hp, rfl⟩, (hpt p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨c • p, ⟨p, hp, rfl⟩, hpt p⟩

/-- Section 2.3: for `y ≠ 0`, `E(x, y) = y · π_{x/y}((1/3) C)`. -/
theorem biGeomSet_eq_mul_slantProj {x y : ℝ} (hy : y ≠ 0) :
    biGeomSet x y =
      (y * ·) '' (Real.slantProj (x / y) '' ((1 / 3 : ℝ) • Real.fourCornerCantorSet)) := by
  rw [biGeomSet_eq_linear_fourCornerCantorSet, one_div_three_smul_fourCornerCantorSet,
    ← Set.image_comp, ← Set.image_comp]
  refine Set.image_congr fun p _ ↦ ?_
  simp only [Function.comp_apply, Real.slantProj_apply]; field_simp [hy]

/-- Section 2.3: for `0 < y`, `E(x, y) = √(x² + y²) · P_{x/y}((1/3) C)`. -/
theorem biGeomSet_eq_sqrt_mul_orthoProj {x y : ℝ} (hy : 0 < y) :
    biGeomSet x y =
      (Real.sqrt (x ^ 2 + y ^ 2) * ·) ''
        (Real.orthoProj (x / y) '' ((1 / 3 : ℝ) • Real.fourCornerCantorSet)) := by
  rw [biGeomSet_eq_mul_slantProj hy.ne', ← Set.image_comp, ← Set.image_comp]
  have hsqrt : y * Real.sqrt (1 + (x / y) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hrad : y ^ 2 * (1 + (x / y) ^ 2) = x ^ 2 + y ^ 2 := by field_simp [hy.ne']; ring
    calc y * Real.sqrt (1 + (x / y) ^ 2)
        = Real.sqrt (y ^ 2) * Real.sqrt (1 + (x / y) ^ 2) := by rw [Real.sqrt_sq hy.le]
      _ = Real.sqrt (y ^ 2 * (1 + (x / y) ^ 2)) := (Real.sqrt_mul (sq_nonneg y) _).symm
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hrad]
  refine Set.image_congr fun q _ ↦ ?_
  simp only [Function.comp_apply]
  rw [Real.slantProj_eq_sqrt_mul_orthoProj (x / y) q, ← mul_assoc, hsqrt]

/-- Rational projection identity: for positive naturals `x, y, p, q` with `x * q = p * y`,
`E(x, y) = (y / 3) · π_{p/q}(C)`. -/
theorem biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet
    {x y p q : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q) (hrat : x * q = p * y) :
    biGeomSet (x : ℝ) y =
      (((y : ℝ) / 3) * ·) '' (Real.slantProj ((p : ℝ) / q) '' Real.fourCornerCantorSet) := by
  have hxy : 0 < (x : ℝ) / y := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)
  have hpq : 0 < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv : (x : ℝ) / y = (p : ℝ) / q := by
    apply Real.log_injOn_pos hxy hpq
    rw [Real.log_div hx0 hy0, Real.log_div hp0 hq0, sub_eq_sub_iff_add_eq_add,
      ← Real.log_mul hx0 hq0, ← Real.log_mul hp0 hy0, ← Nat.cast_mul, ← Nat.cast_mul, hrat]
  rw [biGeomSet_eq_mul_slantProj hy0, hdiv, slantProj_smul_fourCornerCantorSet, ← Set.image_comp]
  exact Set.image_congr fun z _ ↦ by simp only [Function.comp_apply]; ring

/-- Identification of `biGeomSet (g * p) (g * q)` with `g · K_{p,q}`. -/
theorem biGeomSet_eq_nat_mul_quatProjSet {g p q : ℕ} :
    biGeomSet ((g * p : ℕ) : ℝ) ((g * q : ℕ) : ℝ) = ((g : ℝ) * ·) '' Real.quatProjSet p q := by
  have hbase : biGeomSet (p : ℝ) (q : ℝ) = Real.quatProjSet p q := by
    have heval : biGeomEval (p : ℝ) (q : ℝ) = Real.quatProjMap p q := by
      ext d; rw [biGeomEval_def, Real.quatProjMap_def]; congr 1; ext n
      generalize hd : d n = j; fin_cases j <;> simp [Nat.cast_add]
    rw [biGeomSet_def, Real.quatProjSet_def, heval]
  rw [Nat.cast_mul, Nat.cast_mul, biGeomSet_smul, hbase]

end ProjectionRepresentations

/-! ### Section 4.1: Arithmetic and recursive properties (`Lemma 4.1` and `Corollary 4.2`) -/

section ArithmeticProperties

/-- Lemma 4.1(i): `n ∈ vileSet` if and only if `2 * n ∈ dopeySet`. -/
theorem vileSet_iff_two_mul_dopeySet {n : ℕ} (hn : 0 < n) :
    n ∈ vileSet ↔ 2 * n ∈ dopeySet := by
  rw [mem_vileSet_iff_even_padicValNat hn, mem_dopeySet_iff_odd_padicValNat (by omega),
    Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_base_mul (by norm_num) hn.ne']
  rcases Nat.even_or_odd (multiplicity 2 n) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact iff_of_true ⟨k, hk⟩ ⟨k, by omega⟩
  · exact iff_of_false (fun ⟨m, hm⟩ ↦ by omega) (fun ⟨m, hm⟩ ↦ by omega)

/-- Lemma 4.1(ii): `n ∈ vileSet` if and only if `4 * n ∈ vileSet`. -/
theorem vileSet_iff_four_mul_vileSet {n : ℕ} (hn : 0 < n) :
    n ∈ vileSet ↔ 4 * n ∈ vileSet := by
  rw [mem_vileSet_iff, mem_vileSet_iff, Nat.lastNonzeroQuatDigit_four_mul]
  exact ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨hn, h.2⟩⟩

/-- Lemma 4.1(iii): `n ∈ dopeySet` if and only if `4 * n ∈ dopeySet`. -/
theorem dopeySet_iff_four_mul_dopeySet {n : ℕ} (hn : 0 < n) :
    n ∈ dopeySet ↔ 4 * n ∈ dopeySet := by
  rw [mem_dopeySet_iff, mem_dopeySet_iff, ← vileSet_iff_four_mul_vileSet hn]
  exact ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨hn, h.2⟩⟩

/-- Lemma 4.1(iv): every odd positive integer belongs to `vileSet`. -/
theorem odd_mem_vileSet {n : ℕ} (hn : 0 < n) (hodd : Odd n) : n ∈ vileSet := by
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hmod4 : n % 4 ≠ 0 := by omega
  refine mem_vileSet_iff.mpr ⟨hn, ?_⟩
  rw [Nat.lastNonzeroQuatDigit_eq_mod_four hmod4, Nat.odd_iff]; omega

/-- Lemma 4.1(v): `4 * n - 2` belongs to `dopeySet` for all `n > 0`. -/
theorem four_mul_sub_two_mem_dopeySet {n : ℕ} (hn : 0 < n) : 4 * n - 2 ∈ dopeySet := by
  have hpos : 0 < 4 * n - 2 := by omega
  have hmod : (4 * n - 2) % 4 = 2 := by omega
  rw [mem_dopeySet_iff_lastNonzeroQuatDigit hpos,
    Nat.lastNonzeroQuatDigit_eq_mod_four (by omega), hmod]

/-- Corollary 4.2(1): `vileChar (4 * n - 3) = 1`. -/
theorem vileChar_four_mul_sub_three {n : ℕ} (hn : 0 < n) : vileChar (4 * n - 3) = 1 :=
  vileChar_eq_one_iff.mpr (odd_mem_vileSet (by omega) ⟨2 * n - 2, by omega⟩)

/-- Corollary 4.2(2): `vileChar (4 * n - 2) = 0`. -/
theorem vileChar_four_mul_sub_two {n : ℕ} (hn : 0 < n) : vileChar (4 * n - 2) = 0 :=
  (vileChar_eq_zero_iff (by omega)).mpr (four_mul_sub_two_mem_dopeySet hn)

/-- Corollary 4.2(3): `vileChar (4 * n - 1) = 1`. -/
theorem vileChar_four_mul_sub_one {n : ℕ} (hn : 0 < n) : vileChar (4 * n - 1) = 1 :=
  vileChar_eq_one_iff.mpr (odd_mem_vileSet (by omega) ⟨2 * n - 1, by omega⟩)

/-- Corollary 4.2(4): `vileChar (4 * n) = vileChar n`. -/
theorem vileChar_four_mul {n : ℕ} (hn : 0 < n) : vileChar (4 * n) = vileChar n := by
  rw [vileChar_def, vileChar_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((vileSet_iff_four_mul_vileSet hn).mpr h1) h2
  · exact absurd ((vileSet_iff_four_mul_vileSet hn).mp h2) h1
  · rfl

end ArithmeticProperties

end Papers.arxiv_2609_24623
