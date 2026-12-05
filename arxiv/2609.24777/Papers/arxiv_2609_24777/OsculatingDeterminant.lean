module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Tâm Quang Trinh, "Free Immersions in
   Critical Dimension from Lie Groups", arXiv:2609.24777, https://arxiv.org/abs/2609.24777.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Osculating Determinant for the $P^3 \times S^1 \to \mathbb{R}^{14}$ Construction

Formalizes Section 3.1 and Section 3.2 of Minh-Tâm Quang Trinh,
*Free Immersions in Critical Dimension from Lie Groups* (`arXiv:2609.24777v2`):
1. Classification of non-negative integer multisets $(\ell_1, \dots, \ell_k)$ with
   $\sum_i (2\ell_i + 1) = 14$ and multiplicity of $0$ at most $2$.
2. Explicit generators $X_1, X_2, X_3 \in \mathfrak{gl}_{14}(\mathbb{R})$ for the representation
   $R = \rho_2 \oplus \rho_3 \oplus \rho_0^2$ of $\mathrm{SO}(3)$, their $\mathfrak{so}(3)$
   bracket relations, and all twelve quadratic product matrices $X_{\alpha\beta}^{(\ell)}$
   for $\ell \in \{2, 3\}$.
3. The five-parameter trigonometric curve $v(z) \in \mathbb{R}^{14}$, its first and second
   derivatives $v'(z)$ and $v''(z)$, and entry-by-entry verification of the $14 \times 14$
   osculating matrix $M(z)$.
4. Exact symbolic evaluation $\det M(z) = -\frac{50625}{2} a b \alpha^4 \beta^6 \gamma^2$ for all
   $a, b, \alpha, \beta, \gamma, z \in \mathbb{R}$, proving linear independence of the $14$
   osculating columns whenever $a, b, \alpha, \beta, \gamma \neq 0$.
5. Generalization to arbitrary weight pairs $(j_2, j_3) \in \{1, 2\} \times \{1, 2, 3\}$ and
   proof that $j_2 = j_3$ forces linear dependence of the osculating columns.

See `README.md` (`## Formalization Notes`) for notes on Section 3.1
(`irrepDimPartition_classification`,
`irrepDimPartition_four_summands`, `irrepDimPartition_rho0_rho6_counterexample`) and Remark 14
(`genX_mulVec_genX_two_ansatzVGeneral`, `remark14_order_counterexample`).

All declarations live in `namespace Papers.«arxiv-2609.24777»` under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_24777

open scoped Matrix

/-! ### 1. Irrep Dimension Partition Classification -/

/-- The five 4-element sorted multisets of odd dimensions summing to `14` with at most two `1`s. -/
def validIrrepDimMultisets : List (List ℕ) :=
  [[1, 1, 3, 9], [1, 1, 5, 7], [1, 3, 3, 7], [1, 3, 5, 5], [3, 3, 3, 5]]

private lemma multiset_eq_sum_replicate_lt_seven (L : Multiset ℕ) (h : ∀ l ∈ L, l < 7) :
    L = ∑ i ∈ Finset.range 7, Multiset.replicate (L.count i) i := by
  ext x
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hx : x < 7
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hbx; simp [hbx]
    · intro hmem; exact absurd (Finset.mem_range.mpr hx) hmem
  · have hcx : L.count x = 0 := Multiset.count_eq_zero.mpr (fun hm => hx (h x hm))
    rw [hcx, Finset.sum_eq_zero]
    intro b hb
    have hbx : b ≠ x := fun hEq => hx (hEq ▸ Finset.mem_range.mp hb)
    simp [hbx]

private lemma sort_ofList_eq (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    (Multiset.ofList l).sort (· ≤ ·) = l :=
  List.mergeSort_eq_self _ hl

private lemma coeff_cases_14 {c0 c1 c2 c3 c4 c5 c6 : ℕ}
    (hzero : c0 ≤ 2)
    (hsum : c0 + 3 * c1 + 5 * c2 + 7 * c3 + 9 * c4 + 11 * c5 + 13 * c6 = 14) :
    (c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 1) ∨
    (c0 = 0 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 1 ∧ c6 = 0) ∨
    (c0 = 0 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 1 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 2 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 2 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 1 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 2 ∧ c1 = 0 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 1 ∧ c1 = 1 ∧ c2 = 2 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 0 ∧ c1 = 3 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c0 = 2 ∧ c1 = 4 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) := by
  rcases (by omega : c6 = 0 ∨ c6 = 1) with rfl | rfl
  · rcases (by omega : c5 = 0 ∨ c5 = 1) with rfl | rfl
    · rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl
      · rcases (by omega : c3 = 0 ∨ c3 = 1 ∨ c3 = 2) with rfl | rfl | rfl
        · rcases (by omega : c2 = 0 ∨ c2 = 1 ∨ c2 = 2) with rfl | rfl | rfl
          · right; right; right; right; right; right; right; right; right; omega
          · right; right; right; right; right; right; right; right; left; omega
          · right; right; right; right; right; right; right; left; omega
        · rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl
          · right; right; right; right; right; right; left; omega
          · right; right; right; right; right; left; omega
        · right; right; right; left; omega
      · have hc2 : c2 ≤ 1 := by linarith
        rcases ((by omega : c2 ≤ 1 → c2 = 0 ∨ c2 = 1) hc2) with rfl | rfl
        · right; right; right; right; left
          have : c3 = 0 := by omega
          omega
        · right; right; left
          have : c3 = 0 := by linarith
          have : c1 = 0 := by linarith
          have : c0 = 0 := by linarith
          simp_all
    · right; left
      have : c4 = 0 := by omega
      have : c3 = 0 := by omega
      have : c2 = 0 := by omega
      omega
  · left
    have : c5 = 0 := by omega
    have : c4 = 0 := by omega
    have : c3 = 0 := by omega
    have : c2 = 0 := by omega
    omega

/-- Any multiset `L` of non-negative integers with `∑ l ∈ L, (2 * l + 1) = 14` and `L.count 0 ≤ 2`
produces one of the ten sorted dimension lists: four 2-summand partitions (`[1, 13]`, `[3, 11]`,
`[5, 9]`, `[7, 7]`), the five 4-summand lists in `validIrrepDimMultisets`, or the 6-summand
partition `[1, 1, 3, 3, 3, 3]`. -/
theorem irrepDimPartition_classification (L : Multiset ℕ)
    (hsum : (L.map (fun l => 2 * l + 1)).sum = 14) (hzero : L.count 0 ≤ 2) :
    (L.map (fun l => 2 * l + 1)).sort (· ≤ ·) ∈
      [1, 13] :: [3, 11] :: [5, 9] :: [7, 7] :: [1, 1, 3, 3, 3, 3] :: validIrrepDimMultisets := by
  have hlt : ∀ l ∈ L, l < 7 := by
    intro l hl
    have hmem : 2 * l + 1 ∈ L.map (fun x => 2 * x + 1) := Multiset.mem_map.mpr ⟨l, hl, rfl⟩
    have hle : 2 * l + 1 ≤ (L.map (fun x => 2 * x + 1)).sum := Multiset.le_sum_of_mem hmem
    omega
  have hdecomp := multiset_eq_sum_replicate_lt_seven L hlt
  have hsum_eq :
      L.count 0 + 3 * L.count 1 + 5 * L.count 2 + 7 * L.count 3 +
        9 * L.count 4 + 11 * L.count 5 + 13 * L.count 6 = 14 := by
    have hmap : (L.map (fun l => 2 * l + 1)).sum =
        ((∑ i ∈ Finset.range 7, Multiset.replicate (L.count i) i).map
          (fun l => 2 * l + 1)).sum := by conv_lhs => rw [hdecomp]
    rw [hmap] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Multiset.map_add,
      Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    linarith
  have hL_dims :
      (L.map (fun l => 2 * l + 1)) =
        Multiset.replicate (L.count 0) 1 + Multiset.replicate (L.count 1) 3 +
        Multiset.replicate (L.count 2) 5 + Multiset.replicate (L.count 3) 7 +
        Multiset.replicate (L.count 4) 9 + Multiset.replicate (L.count 5) 11 +
        Multiset.replicate (L.count 6) 13 := by
    conv_lhs => rw [hdecomp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Multiset.map_add,
      Multiset.map_replicate]
  generalize L.count 0 = c0, L.count 1 = c1, L.count 2 = c2, L.count 3 = c3,
    L.count 4 = c4, L.count 5 = c5, L.count 6 = c6 at hzero hsum_eq hL_dims
  rw [hL_dims]
  rcases coeff_cases_14 hzero hsum_eq with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
    ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ | ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
    ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ | ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
    ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ | ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
    ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ | ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ |
    ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (1 ::ₘ 13 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [1, 13] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (3 ::ₘ 11 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [3, 11] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (5 ::ₘ 9 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [5, 9] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (7 ::ₘ 7 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [7, 7] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (1 ::ₘ 1 ::ₘ 3 ::ₘ 9 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [1, 1, 3, 9] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (1 ::ₘ 1 ::ₘ 5 ::ₘ 7 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [1, 1, 5, 7] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (1 ::ₘ 3 ::ₘ 3 ::ₘ 7 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [1, 3, 3, 7] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (1 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [1, 3, 5, 5] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0 : Multiset ℕ) = Multiset.ofList [3, 3, 3, 5] from rfl,
      sort_ofList_eq _ (by decide)]; decide
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      Multiset.zero_add, Multiset.add_zero]
    rw [show (1 ::ₘ 1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) =
        Multiset.ofList [1, 1, 3, 3, 3, 3] from rfl,
      sort_ofList_eq _ (by decide)]; decide

/-- When `L` has four irreducible summands (`L.card = 4`), the sorted dimension list is one of the
exact five tuples in `validIrrepDimMultisets`. -/
theorem irrepDimPartition_four_summands (L : Multiset ℕ)
    (hsum : (L.map (fun l => 2 * l + 1)).sum = 14) (hzero : L.count 0 ≤ 2)
    (hcard : L.card = 4) :
    (L.map (fun l => 2 * l + 1)).sort (· ≤ ·) ∈ validIrrepDimMultisets := by
  have h10 := irrepDimPartition_classification L hsum hzero
  have hlen : ((L.map (fun l => 2 * l + 1)).sort (· ≤ ·)).length = 4 := by
    rw [Multiset.length_sort, Multiset.card_map, hcard]
  simp only [List.mem_cons] at h10
  rcases h10 with h | h | h | h | h | hmem
  all_goals
    try (rw [h] at hlen; simp at hlen)
  exact hmem

/-- The 2-summand partition `ρ₀ ⊕ ρ₆` (`L = {0, 6}`) has dimensions summing to `14` and
multiplicity of `0` equal to `1 ≤ 2`, yielding `[1, 13]`. -/
theorem irrepDimPartition_rho0_rho6_counterexample :
    let L : Multiset ℕ := Multiset.ofList [0, 6]
    (L.map (fun l => 2 * l + 1)).sum = 14 ∧ L.count 0 ≤ 2 ∧
      (L.map (fun l => 2 * l + 1)).sort (· ≤ ·) ∉ validIrrepDimMultisets := by
  intro L
  have hsort : (L.map (fun l => 2 * l + 1)).sort (· ≤ ·) = [1, 13] :=
    sort_ofList_eq [1, 13] (by decide)
  refine ⟨by decide, by decide, ?_⟩
  rw [hsort]; decide

/-! ### 2. Explicit Generators $X_1, X_2, X_3$ and Quadratic Products -/

/-- The representation matrices `dρ₂(ξ₁), dρ₂(ξ₂), dρ₂(ξ₃) ∈ gl₅(ℝ)` of the 5-dimensional
irreducible representation `ρ₂` of `so(3)`. -/
def dRhoMat2 : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ
  | 0 => !![0, 1, 0, 0, 0; -3, 0, 0, 0, -(1 / 2 : ℝ); 0, 0, 0, (1 / 2 : ℝ), 0;
            0, 0, -2, 0, 0; 0, 2, 0, 0, 0]
  | 1 => !![0, 0, 1, 0, 0; 0, 0, 0, (1 / 2 : ℝ), 0; -3, 0, 0, 0, (1 / 2 : ℝ);
            0, -2, 0, 0, 0; 0, 0, -2, 0, 0]
  | 2 => !![0, 0, 0, 0, 0; 0, 0, -1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, -2; 0, 0, 0, 2, 0]

/-- The representation matrices `dρ₃(ξ₁), dρ₃(ξ₂), dρ₃(ξ₃) ∈ gl₇(ℝ)` of the 7-dimensional
irreducible representation `ρ₃` of `so(3)`. -/
def dRhoMat3 : Fin 3 → Matrix (Fin 7) (Fin 7) ℝ
  | 0 => !![0, (3 / 2 : ℝ), 0, 0, 0, 0, 0; -4, 0, 0, 0, -1, 0, 0; 0, 0, 0, 1, 0, 0, 0;
            0, 0, -(5 / 2 : ℝ), 0, 0, 0, -(1 / 2 : ℝ); 0, (5 / 2 : ℝ), 0, 0, 0, (1 / 2 : ℝ), 0;
            0, 0, 0, 0, -3, 0, 0; 0, 0, 0, 3, 0, 0, 0]
  | 1 => !![0, 0, (3 / 2 : ℝ), 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; -4, 0, 0, 0, 1, 0, 0;
            0, -(5 / 2 : ℝ), 0, 0, 0, (1 / 2 : ℝ), 0; 0, 0, -(5 / 2 : ℝ), 0, 0, 0, (1 / 2 : ℝ);
            0, 0, 0, -3, 0, 0, 0; 0, 0, 0, 0, -3, 0, 0]
  | 2 => !![0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0;
            0, 0, 0, 0, -2, 0, 0; 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, -3;
            0, 0, 0, 0, 0, 3, 0]

/-- Index equivalence identifying `(Fin 5 ⊕ Fin 7) ⊕ Fin 2` with `Fin 14`. -/
def blockEquiv14 : (Fin 5 ⊕ Fin 7) ⊕ Fin 2 ≃ Fin 14 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv

/-- Concatenate vectors in `ℝ⁵`, `ℝ⁷`, and `ℝ²` into `ℝ¹⁴`. -/
def concat14 (u : Fin 5 → ℝ) (v : Fin 7 → ℝ) (w : Fin 2 → ℝ) : Fin 14 → ℝ :=
  fun i => (blockEquiv14.symm i).elim (fun ij => ij.elim u v) w

/-- Embed `5 × 5` and `7 × 7` blocks into `14 × 14` with a `2 × 2` zero block. -/
def block14 (A : Matrix (Fin 5) (Fin 5) ℝ) (B : Matrix (Fin 7) (Fin 7) ℝ) :
    Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.reindex blockEquiv14 blockEquiv14
    (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 0)

/-- The generators `X₁, X₂, X₃ ∈ gl₁₄(ℝ)` for `R = ρ₂ ⊕ ρ₃ ⊕ ρ₀²`, assembled as block-diagonal
matrices `dRhoMat2 α ⊕ dRhoMat3 α ⊕ 0₂` via `Matrix.fromBlocks`. -/
def genX (α : Fin 3) : Matrix (Fin 14) (Fin 14) ℝ :=
  block14 (dRhoMat2 α) (dRhoMat3 α)

private lemma fin7_sum (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private lemma block14_mul (A A' : Matrix (Fin 5) (Fin 5) ℝ) (B B' : Matrix (Fin 7) (Fin 7) ℝ) :
    block14 A B * block14 A' B' = block14 (A * A') (B * B') := by
  simp only [block14, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp

private lemma block14_sub (A A' : Matrix (Fin 5) (Fin 5) ℝ) (B B' : Matrix (Fin 7) (Fin 7) ℝ) :
    block14 A B - block14 A' B' = block14 (A - A') (B - B') := by
  ext i j
  simp only [block14, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize blockEquiv14.symm i = x, blockEquiv14.symm j = y
  rcases x with (x2 | x3) | x0 <;> rcases y with (y2 | y3) | y0 <;> simp

private lemma genX_mulVec_concat14 (α : Fin 3) (u : Fin 5 → ℝ) (v : Fin 7 → ℝ) (w : Fin 2 → ℝ) :
    genX α *ᵥ concat14 u v w = concat14 (dRhoMat2 α *ᵥ u) (dRhoMat3 α *ᵥ v) 0 := by
  ext i
  simp only [genX, block14, Matrix.reindex_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  rw [← blockEquiv14.sum_comp]
  simp only [concat14, Equiv.symm_apply_apply]
  generalize blockEquiv14.symm i = x
  rcases x with (i2 | i3) | i0 <;>
    simp [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
    rfl

private lemma genX_mul_mulVec_concat14 (α β : Fin 3)
    (u : Fin 5 → ℝ) (v : Fin 7 → ℝ) (w : Fin 2 → ℝ) :
    (genX α * genX β) *ᵥ concat14 u v w =
      concat14 ((dRhoMat2 α * dRhoMat2 β) *ᵥ u) ((dRhoMat3 α * dRhoMat3 β) *ᵥ v) 0 := by
  rw [← Matrix.mulVec_mulVec, genX_mulVec_concat14, genX_mulVec_concat14,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma dRhoMat2_bracket_01 :
    dRhoMat2 0 * dRhoMat2 1 - dRhoMat2 1 * dRhoMat2 0 = dRhoMat2 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

private lemma dRhoMat2_bracket_12 :
    dRhoMat2 1 * dRhoMat2 2 - dRhoMat2 2 * dRhoMat2 1 = dRhoMat2 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

private lemma dRhoMat2_bracket_20 :
    dRhoMat2 2 * dRhoMat2 0 - dRhoMat2 0 * dRhoMat2 2 = dRhoMat2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

private lemma dRhoMat3_bracket_01 :
    dRhoMat3 0 * dRhoMat3 1 - dRhoMat3 1 * dRhoMat3 0 = dRhoMat3 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

private lemma dRhoMat3_bracket_12 :
    dRhoMat3 1 * dRhoMat3 2 - dRhoMat3 2 * dRhoMat3 1 = dRhoMat3 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

private lemma dRhoMat3_bracket_20 :
    dRhoMat3 2 * dRhoMat3 0 - dRhoMat3 0 * dRhoMat3 2 = dRhoMat3 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

theorem genX_bracket_01 : genX 0 * genX 1 - genX 1 * genX 0 = genX 2 := by
  simp only [genX, block14_mul, block14_sub, dRhoMat2_bracket_01, dRhoMat3_bracket_01]

theorem genX_bracket_12 : genX 1 * genX 2 - genX 2 * genX 1 = genX 0 := by
  simp only [genX, block14_mul, block14_sub, dRhoMat2_bracket_12, dRhoMat3_bracket_12]

theorem genX_bracket_20 : genX 2 * genX 0 - genX 0 * genX 2 = genX 1 := by
  simp only [genX, block14_mul, block14_sub, dRhoMat2_bracket_20, dRhoMat3_bracket_20]

/-- Quadratic product `X₁₁⁽²⁾ = dρ₂(ξ₁)²`. -/
theorem dRhoMat2_mul_00 : dRhoMat2 0 * dRhoMat2 0 =
    !![-3, 0, 0, 0, -(1 / 2 : ℝ); 0, -4, 0, 0, 0; 0, 0, -1, 0, 0;
       0, 0, 0, -1, 0; -6, 0, 0, 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

/-- Quadratic product `X₁₂⁽²⁾ = dρ₂(ξ₁) dρ₂(ξ₂)`. -/
theorem dRhoMat2_mul_01 : dRhoMat2 0 * dRhoMat2 1 =
    !![0, 0, 0, (1 / 2 : ℝ), 0; 0, 0, -2, 0, 0; 0, -1, 0, 0, 0;
       6, 0, 0, 0, -1; 0, 0, 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

/-- Quadratic product `X₁₃⁽²⁾ = dρ₂(ξ₁) dρ₂(ξ₃)`. -/
theorem dRhoMat2_mul_02 : dRhoMat2 0 * dRhoMat2 2 =
    !![0, 0, -1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1; 0, -2, 0, 0, 0; 0, 0, -2, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2]

/-- Quadratic product `X₂₂⁽²⁾ = dρ₂(ξ₂)²`. -/
theorem dRhoMat2_mul_11 : dRhoMat2 1 * dRhoMat2 1 =
    !![-3, 0, 0, 0, (1 / 2 : ℝ); 0, -1, 0, 0, 0; 0, 0, -4, 0, 0;
       0, 0, 0, -1, 0; 6, 0, 0, 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

/-- Quadratic product `X₂₃⁽²⁾ = dρ₂(ξ₂) dρ₂(ξ₃)`. -/
theorem dRhoMat2_mul_12 : dRhoMat2 1 * dRhoMat2 2 =
    !![0, 1, 0, 0, 0; 0, 0, 0, 0, -1; 0, 0, 0, 1, 0; 0, 0, 2, 0, 0; 0, -2, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2]

/-- Quadratic product `X₃₃⁽²⁾ = dρ₂(ξ₃)²`. -/
theorem dRhoMat2_mul_22 : dRhoMat2 2 * dRhoMat2 2 =
    !![0, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, -4, 0; 0, 0, 0, 0, -4] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat2] <;> norm_num

/-- Quadratic product `X₁₁⁽³⁾ = dρ₃(ξ₁)²`. -/
theorem dRhoMat3_mul_00 : dRhoMat3 0 * dRhoMat3 0 =
    !![-6, 0, 0, 0, -(3 / 2 : ℝ), 0, 0; 0, -(17 / 2 : ℝ), 0, 0, 0, -(1 / 2 : ℝ), 0;
       0, 0, -(5 / 2 : ℝ), 0, 0, 0, -(1 / 2 : ℝ); 0, 0, 0, -4, 0, 0, 0;
       -10, 0, 0, 0, -4, 0, 0; 0, -(15 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ), 0;
       0, 0, -(15 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

/-- Quadratic product `X₁₂⁽³⁾ = dρ₃(ξ₁) dρ₃(ξ₂)`. -/
theorem dRhoMat3_mul_01 : dRhoMat3 0 * dRhoMat3 1 =
    !![0, 0, 0, (3 / 2 : ℝ), 0, 0, 0; 0, 0, -(7 / 2 : ℝ), 0, 0, 0, -(1 / 2 : ℝ);
       0, -(5 / 2 : ℝ), 0, 0, 0, (1 / 2 : ℝ), 0; 10, 0, 0, 0, -1, 0, 0;
       0, 0, 0, 1, 0, 0, 0; 0, 0, (15 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ);
       0, -(15 / 2 : ℝ), 0, 0, 0, (3 / 2 : ℝ), 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

/-- Quadratic product `X₁₃⁽³⁾ = dρ₃(ξ₁) dρ₃(ξ₃)`. -/
theorem dRhoMat3_mul_02 : dRhoMat3 0 * dRhoMat3 2 =
    !![0, 0, -(3 / 2 : ℝ), 0, 0, 0, 0; 0, 0, 0, -2, 0, 0, 0; 0, 0, 0, 0, -2, 0, 0;
       0, -(5 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ), 0; 0, 0, -(5 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ);
       0, 0, 0, -6, 0, 0, 0; 0, 0, 0, 0, -6, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

/-- Quadratic product `X₂₂⁽³⁾ = dρ₃(ξ₂)²`. -/
theorem dRhoMat3_mul_11 : dRhoMat3 1 * dRhoMat3 1 =
    !![-6, 0, 0, 0, (3 / 2 : ℝ), 0, 0; 0, -(5 / 2 : ℝ), 0, 0, 0, (1 / 2 : ℝ), 0;
       0, 0, -(17 / 2 : ℝ), 0, 0, 0, (1 / 2 : ℝ); 0, 0, 0, -4, 0, 0, 0;
       10, 0, 0, 0, -4, 0, 0; 0, (15 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ), 0;
       0, 0, (15 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

/-- Quadratic product `X₂₃⁽³⁾ = dρ₃(ξ₂) dρ₃(ξ₃)`. -/
theorem dRhoMat3_mul_12 : dRhoMat3 1 * dRhoMat3 2 =
    !![0, (3 / 2 : ℝ), 0, 0, 0, 0, 0; 0, 0, 0, 0, -2, 0, 0; 0, 0, 0, 2, 0, 0, 0;
       0, 0, (5 / 2 : ℝ), 0, 0, 0, -(3 / 2 : ℝ); 0, -(5 / 2 : ℝ), 0, 0, 0, (3 / 2 : ℝ), 0;
       0, 0, 0, 0, 6, 0, 0; 0, 0, 0, -6, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

/-- Quadratic product `X₃₃⁽³⁾ = dρ₃(ξ₃)²`. -/
theorem dRhoMat3_mul_22 : dRhoMat3 2 * dRhoMat3 2 =
    !![0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0;
       0, 0, 0, -4, 0, 0, 0; 0, 0, 0, 0, -4, 0, 0; 0, 0, 0, 0, 0, -9, 0;
       0, 0, 0, 0, 0, 0, -9] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, fin7_sum, dRhoMat3] <;> norm_num

/-! ### 3. Five-Parameter Curve $v(z)$ and $14 \times 14$ Osculating Matrix $M(z)$ -/

/-- The `V₂` component `v₂(z) = (a, 0, 0, α cos z, α sin z)` of the curve Ansatz. -/
def ansatzV2 (a α z : ℝ) : Fin 5 → ℝ := ![a, 0, 0, α * Real.cos z, α * Real.sin z]

/-- The `V₃` component `v₃(z) = (b, β cos z, β sin z, 0, 0, 0, 0)` of the Ansatz. -/
def ansatzV3 (b β z : ℝ) : Fin 7 → ℝ := ![b, β * Real.cos z, β * Real.sin z, 0, 0, 0, 0]

/-- The five-parameter trigonometric curve `v(z) ∈ ℝ¹⁴`. -/
def ansatzV (a b α β γ z : ℝ) : Fin 14 → ℝ :=
  ![a, 0, 0, α * Real.cos z, α * Real.sin z, b, β * Real.cos z, β * Real.sin z,
    0, 0, 0, 0, γ * Real.cos z, γ * Real.sin z]

/-- First derivative `v'(z)` of `ansatzV a b α β γ` with respect to `z`. -/
def ansatzV' (a b α β γ z : ℝ) : Fin 14 → ℝ :=
  let _ := (a, b)
  ![0, 0, 0, -α * Real.sin z, α * Real.cos z, 0, -β * Real.sin z, β * Real.cos z,
    0, 0, 0, 0, -γ * Real.sin z, γ * Real.cos z]

/-- Second derivative `v''(z)` of `ansatzV a b α β γ` with respect to `z`. -/
def ansatzV'' (a b α β γ z : ℝ) : Fin 14 → ℝ :=
  let _ := (a, b)
  ![0, 0, 0, -α * Real.cos z, -α * Real.sin z, 0, -β * Real.cos z, -β * Real.sin z,
    0, 0, 0, 0, -γ * Real.cos z, -γ * Real.sin z]

private lemma ansatzV_eq_concat14 (a b α β γ z : ℝ) :
    ansatzV a b α β γ z =
      concat14 (ansatzV2 a α z) (ansatzV3 b β z) ![γ * Real.cos z, γ * Real.sin z] := by
  ext i; fin_cases i <;> rfl

private lemma ansatzV'_eq_concat14 (a b α β γ z : ℝ) :
    ansatzV' a b α β γ z =
      concat14 ![0, 0, 0, -α * Real.sin z, α * Real.cos z]
        ![0, -β * Real.sin z, β * Real.cos z, 0, 0, 0, 0]
        ![-γ * Real.sin z, γ * Real.cos z] := by
  ext i; fin_cases i <;> rfl

private lemma ansatzV''_eq_concat14 (a b α β γ z : ℝ) :
    ansatzV'' a b α β γ z =
      concat14 ![0, 0, 0, -α * Real.cos z, -α * Real.sin z]
        ![0, -β * Real.cos z, -β * Real.sin z, 0, 0, 0, 0]
        ![-γ * Real.cos z, -γ * Real.sin z] := by
  ext i; fin_cases i <;> rfl

private lemma hasDerivAt_const_mul_cos (c z : ℝ) :
    HasDerivAt (fun t => c * Real.cos t) (-c * Real.sin z) z := by
  simpa [neg_mul, mul_neg] using (Real.hasDerivAt_cos z).const_mul c

private lemma hasDerivAt_const_mul_sin (c z : ℝ) :
    HasDerivAt (fun t => c * Real.sin t) (c * Real.cos z) z :=
  (Real.hasDerivAt_sin z).const_mul c

private lemma hasDerivAt_neg_const_mul_sin (c z : ℝ) :
    HasDerivAt (fun t => -c * Real.sin t) (-c * Real.cos z) z := by
  simpa [neg_mul] using (Real.hasDerivAt_sin z).const_mul (-c)

theorem hasDerivAt_ansatzV (a b α β γ z : ℝ) :
    HasDerivAt (ansatzV a b α β γ) (ansatzV' a b α β γ z) z := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;>
    simp only [ansatzV, ansatzV'] <;>
    first
    | exact hasDerivAt_const z _
    | exact hasDerivAt_const_mul_cos _ z
    | exact hasDerivAt_const_mul_sin _ z

theorem hasDerivAt_ansatzV' (a b α β γ z : ℝ) :
    HasDerivAt (ansatzV' a b α β γ) (ansatzV'' a b α β γ z) z := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;>
    simp only [ansatzV', ansatzV''] <;>
    first
    | exact hasDerivAt_const z _
    | exact hasDerivAt_neg_const_mul_sin _ z
    | exact hasDerivAt_const_mul_cos _ z

/-- The 14 osculating column vectors
`v', v'', X₁ v, X₂ v, X₃ v, X₁ v', X₂ v', X₃ v', X₁₁ v, X₁₂ v, X₁₃ v, X₂₂ v, X₂₃ v, X₃₃ v`. -/
def osculatingCols (a b α β γ z : ℝ) : Fin 14 → Fin 14 → ℝ :=
  let v := ansatzV a b α β γ z; let v' := ansatzV' a b α β γ z; let v'' := ansatzV'' a b α β γ z
  ![v', v'', genX 0 *ᵥ v, genX 1 *ᵥ v, genX 2 *ᵥ v, genX 0 *ᵥ v', genX 1 *ᵥ v', genX 2 *ᵥ v',
    (genX 0 * genX 0) *ᵥ v, (genX 0 * genX 1) *ᵥ v, (genX 0 * genX 2) *ᵥ v,
    (genX 1 * genX 1) *ᵥ v, (genX 1 * genX 2) *ᵥ v, (genX 2 * genX 2) *ᵥ v]

/-- The `14 × 14` osculating matrix `M(z)` whose columns are `osculatingCols a b α β γ z`. -/
def osculatingMat (a b α β γ z : ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of (fun i j => osculatingCols a b α β γ z j i)

/-- The explicit `14 × 14` osculating matrix evaluated entry-by-entry on `ansatzV`. -/
def osculatingMatExplicit (a b α β γ z : ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  let c := Real.cos z; let s := Real.sin z
  !![0, 0, 0, 0, 0, 0, 0, 0, -3 * a - α * s / 2, α * c / 2, 0, -3 * a + α * s / 2, 0, 0;
     0, 0, -3 * a - α * s / 2, α * c / 2, 0, -α * c / 2, -α * s / 2, 0, 0, 0, -α * c, 0, -α * s, 0;
     0, 0, α * c / 2, -3 * a + α * s / 2, 0, -α * s / 2, α * c / 2, 0, 0, 0, -α * s, 0, α * c, 0;
     -α * s, -α * c, 0, 0, -2 * α * s, 0, 0, -2 * α * c, -α * c, 6 * a - α * s, 0, -α * c, 0,
       -4 * α * c;
     α * c, -α * s, 0, 0, 2 * α * c, 0, 0, -2 * α * s, -6 * a - α * s, α * c, 0, 6 * a - α * s, 0,
       -4 * α * s;
     0, 0, 3 * β * c / 2, 3 * β * s / 2, 0, -3 * β * s / 2, 3 * β * c / 2, 0, -6 * b, 0,
       -3 * β * s / 2, -6 * b, 3 * β * c / 2, 0;
     -β * s, -β * c, -4 * b, 0, -β * s, 0, 0, -β * c, -17 * β * c / 2, -7 * β * s / 2, 0,
       -5 * β * c / 2, 0, -β * c;
     β * c, -β * s, 0, -4 * b, β * c, 0, 0, -β * s, -5 * β * s / 2, -5 * β * c / 2, 0,
       -17 * β * s / 2, 0, -β * s;
     0, 0, -5 * β * s / 2, -5 * β * c / 2, 0, -5 * β * c / 2, 5 * β * s / 2, 0, 0, 10 * b,
       -5 * β * c / 2, 0, 5 * β * s / 2, 0;
     0, 0, 5 * β * c / 2, -5 * β * s / 2, 0, -5 * β * s / 2, -5 * β * c / 2, 0, -10 * b, 0,
       -5 * β * s / 2, 10 * b, -5 * β * c / 2, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -15 * β * c / 2, 15 * β * s / 2, 0, 15 * β * c / 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -15 * β * s / 2, -15 * β * c / 2, 0, 15 * β * s / 2, 0, 0;
     -γ * s, -γ * c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     γ * c, -γ * s, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma dRhoMat2_mulVec_v2 (a α z : ℝ) :
    (dRhoMat2 0 *ᵥ ansatzV2 a α z = ![0, -3 * a - α * Real.sin z / 2, α * Real.cos z / 2, 0, 0]) ∧
    (dRhoMat2 1 *ᵥ ansatzV2 a α z = ![0, α * Real.cos z / 2, -3 * a + α * Real.sin z / 2, 0, 0]) ∧
    (dRhoMat2 2 *ᵥ ansatzV2 a α z = ![0, 0, 0, -2 * α * Real.sin z, 2 * α * Real.cos z]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [dRhoMat2, ansatzV2, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private lemma dRhoMat3_mulVec_v3 (b β z : ℝ) :
    (dRhoMat3 0 *ᵥ ansatzV3 b β z = ![3 * β * Real.cos z / 2, -4 * b, 0,
      -5 * β * Real.sin z / 2, 5 * β * Real.cos z / 2, 0, 0]) ∧
    (dRhoMat3 1 *ᵥ ansatzV3 b β z = ![3 * β * Real.sin z / 2, 0, -4 * b,
      -5 * β * Real.cos z / 2, -5 * β * Real.sin z / 2, 0, 0]) ∧
    (dRhoMat3 2 *ᵥ ansatzV3 b β z = ![0, -β * Real.sin z, β * Real.cos z, 0, 0, 0, 0]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [dRhoMat3, ansatzV3, Matrix.mulVec, dotProduct, fin7_sum] <;> ring

private lemma dRhoMat2_mulVec_v2' (α z : ℝ) :
    (dRhoMat2 0 *ᵥ ![0, 0, 0, -α * Real.sin z, α * Real.cos z] =
      ![0, -α * Real.cos z / 2, -α * Real.sin z / 2, 0, 0]) ∧
    (dRhoMat2 1 *ᵥ ![0, 0, 0, -α * Real.sin z, α * Real.cos z] =
      ![0, -α * Real.sin z / 2, α * Real.cos z / 2, 0, 0]) ∧
    (dRhoMat2 2 *ᵥ ![0, 0, 0, -α * Real.sin z, α * Real.cos z] =
      ![0, 0, 0, -2 * α * Real.cos z, -2 * α * Real.sin z]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [dRhoMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private lemma dRhoMat3_mulVec_v3' (β z : ℝ) :
    (dRhoMat3 0 *ᵥ ![0, -β * Real.sin z, β * Real.cos z, 0, 0, 0, 0] =
      ![-3 * β * Real.sin z / 2, 0, 0, -5 * β * Real.cos z / 2, -5 * β * Real.sin z / 2, 0, 0]) ∧
    (dRhoMat3 1 *ᵥ ![0, -β * Real.sin z, β * Real.cos z, 0, 0, 0, 0] =
      ![3 * β * Real.cos z / 2, 0, 0, 5 * β * Real.sin z / 2, -5 * β * Real.cos z / 2, 0, 0]) ∧
    (dRhoMat3 2 *ᵥ ![0, -β * Real.sin z, β * Real.cos z, 0, 0, 0, 0] =
      ![0, -β * Real.cos z, -β * Real.sin z, 0, 0, 0, 0]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [dRhoMat3, Matrix.mulVec, dotProduct, fin7_sum] <;> ring

private lemma dRhoMat2_sq_mulVec_v2 (a α z : ℝ) :
    ((dRhoMat2 0 * dRhoMat2 0) *ᵥ ansatzV2 a α z =
      ![-3 * a - α * Real.sin z / 2, 0, 0, -α * Real.cos z, -6 * a - α * Real.sin z]) ∧
    ((dRhoMat2 0 * dRhoMat2 1) *ᵥ ansatzV2 a α z =
      ![α * Real.cos z / 2, 0, 0, 6 * a - α * Real.sin z, α * Real.cos z]) ∧
    ((dRhoMat2 0 * dRhoMat2 2) *ᵥ ansatzV2 a α z =
      ![0, -α * Real.cos z, -α * Real.sin z, 0, 0]) ∧
    ((dRhoMat2 1 * dRhoMat2 1) *ᵥ ansatzV2 a α z =
      ![-3 * a + α * Real.sin z / 2, 0, 0, -α * Real.cos z, 6 * a - α * Real.sin z]) ∧
    ((dRhoMat2 1 * dRhoMat2 2) *ᵥ ansatzV2 a α z =
      ![0, -α * Real.sin z, α * Real.cos z, 0, 0]) ∧
    ((dRhoMat2 2 * dRhoMat2 2) *ᵥ ansatzV2 a α z =
      ![0, 0, 0, -4 * α * Real.cos z, -4 * α * Real.sin z]) := by
  rw [dRhoMat2_mul_00, dRhoMat2_mul_01, dRhoMat2_mul_02, dRhoMat2_mul_11,
    dRhoMat2_mul_12, dRhoMat2_mul_22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [ansatzV2, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private lemma dRhoMat3_sq_mulVec_v3 (b β z : ℝ) :
    ((dRhoMat3 0 * dRhoMat3 0) *ᵥ ansatzV3 b β z = ![-6 * b, -17 * β * Real.cos z / 2,
      -5 * β * Real.sin z / 2, 0, -10 * b, -15 * β * Real.cos z / 2, -15 * β * Real.sin z / 2]) ∧
    ((dRhoMat3 0 * dRhoMat3 1) *ᵥ ansatzV3 b β z = ![0, -7 * β * Real.sin z / 2,
      -5 * β * Real.cos z / 2, 10 * b, 0, 15 * β * Real.sin z / 2, -15 * β * Real.cos z / 2]) ∧
    ((dRhoMat3 0 * dRhoMat3 2) *ᵥ ansatzV3 b β z =
      ![-3 * β * Real.sin z / 2, 0, 0, -5 * β * Real.cos z / 2, -5 * β * Real.sin z / 2, 0, 0]) ∧
    ((dRhoMat3 1 * dRhoMat3 1) *ᵥ ansatzV3 b β z = ![-6 * b, -5 * β * Real.cos z / 2,
      -17 * β * Real.sin z / 2, 0, 10 * b, 15 * β * Real.cos z / 2, 15 * β * Real.sin z / 2]) ∧
    ((dRhoMat3 1 * dRhoMat3 2) *ᵥ ansatzV3 b β z =
      ![3 * β * Real.cos z / 2, 0, 0, 5 * β * Real.sin z / 2, -5 * β * Real.cos z / 2, 0, 0]) ∧
    ((dRhoMat3 2 * dRhoMat3 2) *ᵥ ansatzV3 b β z =
      ![0, -β * Real.cos z, -β * Real.sin z, 0, 0, 0, 0]) := by
  rw [dRhoMat3_mul_00, dRhoMat3_mul_01, dRhoMat3_mul_02, dRhoMat3_mul_11,
    dRhoMat3_mul_12, dRhoMat3_mul_22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [ansatzV3, Matrix.mulVec, dotProduct, fin7_sum] <;> ring

theorem osculatingMat_eq_explicit (a b α β γ z : ℝ) :
    osculatingMat a b α β γ z = osculatingMatExplicit a b α β γ z := by
  obtain ⟨h20, h21, h22⟩ := dRhoMat2_mulVec_v2 a α z
  obtain ⟨h30, h31, h32⟩ := dRhoMat3_mulVec_v3 b β z
  obtain ⟨h20', h21', h22'⟩ := dRhoMat2_mulVec_v2' α z
  obtain ⟨h30', h31', h32'⟩ := dRhoMat3_mulVec_v3' β z
  obtain ⟨h200, h201, h202, h211, h212, h222⟩ := dRhoMat2_sq_mulVec_v2 a α z
  obtain ⟨h300, h301, h302, h311, h312, h322⟩ := dRhoMat3_sq_mulVec_v3 b β z
  ext i j
  simp only [osculatingMat, osculatingCols, Matrix.of_apply, ansatzV_eq_concat14,
    ansatzV'_eq_concat14, ansatzV''_eq_concat14, genX_mulVec_concat14, genX_mul_mulVec_concat14,
    h20, h21, h22, h30, h31, h32, h20', h21', h22', h30', h31', h32',
    h200, h201, h202, h211, h212, h222, h300, h301, h302, h311, h312, h322]
  fin_cases j <;> fin_cases i <;>
    (dsimp only [osculatingMatExplicit, concat14, blockEquiv14]; rfl)

/-! ### 4. Constant Osculating Determinant Theorem -/

private def eRow1 : Fin 2 ⊕ Fin 12 ≃ Fin 14 := (Equiv.sumComm (Fin 2) (Fin 12)).trans finSumFinEquiv
private def eCol1 : Fin 2 ⊕ Fin 12 ≃ Fin 14 := finSumFinEquiv

private def eRow2 : Fin 3 ⊕ Fin 9 ≃ Fin 12 where
  toFun | .inl 0 => 0 | .inl 1 => 10 | .inl 2 => 11 | .inr k => ⟨k + 1, by omega⟩
  invFun | 0 => .inl 0 | 10 => .inl 1 | 11 => .inl 2
         | ⟨k + 1, _⟩ => .inr ⟨k % 9, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def eCol2 : Fin 3 ⊕ Fin 9 ≃ Fin 12 where
  toFun | .inl 0 => 6 | .inl 1 => 7 | .inl 2 => 9 | .inr 6 => 8 | .inr 7 => 10 | .inr 8 => 11
        | .inr k => ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  invFun | 6 => .inl 0 | 7 => .inl 1 | 9 => .inl 2 | 8 => .inr 6 | 10 => .inr 7 | 11 => .inr 8
         | ⟨k, _⟩ => .inr ⟨k % 9, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def eRow3 : Fin 2 ⊕ Fin 7 ≃ Fin 9 where
  toFun | .inl 0 => 0 | .inl 1 => 1 | .inr k => ⟨k + 2, by omega⟩
  invFun | 0 => .inl 0 | 1 => .inl 1 | ⟨k + 2, _⟩ => .inr ⟨k % 7, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def eCol3 : Fin 2 ⊕ Fin 7 ≃ Fin 9 where
  toFun | .inl 0 => 6 | .inl 1 => 7 | .inr 6 => 8 | .inr k => ⟨k % 9, Nat.mod_lt _ (by decide)⟩
  invFun | 6 => .inl 0 | 7 => .inl 1 | 8 => .inr 6
         | ⟨k, _⟩ => .inr ⟨k % 7, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def eRow4 : Fin 2 ⊕ Fin 5 ≃ Fin 7 where
  toFun | .inl 0 => 5 | .inl 1 => 6 | .inr k => ⟨k % 7, Nat.mod_lt _ (by decide)⟩
  invFun | 5 => .inl 0 | 6 => .inl 1 | ⟨k, _⟩ => .inr ⟨k % 5, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def eCol4 : Fin 2 ⊕ Fin 5 ≃ Fin 7 where
  toFun | .inl 0 => 3 | .inl 1 => 4 | .inr 3 => 5 | .inr 4 => 6
        | .inr k => ⟨k % 7, Nat.mod_lt _ (by decide)⟩
  invFun | 3 => .inl 0 | 4 => .inl 1 | 5 => .inr 3 | 6 => .inr 4
         | ⟨k, _⟩ => .inr ⟨k % 5, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def subM12 (a b α β c s : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  !![0, 0, 0, 0, 0, 0, -3 * a - α * s / 2, α * c / 2, 0, -3 * a + α * s / 2, 0, 0;
     -3 * a - α * s / 2, α * c / 2, 0, -α * c / 2, -α * s / 2, 0, 0, 0, -α * c, 0, -α * s, 0;
     α * c / 2, -3 * a + α * s / 2, 0, -α * s / 2, α * c / 2, 0, 0, 0, -α * s, 0, α * c, 0;
     0, 0, -2 * α * s, 0, 0, -2 * α * c, -α * c, 6 * a - α * s, 0, -α * c, 0, -4 * α * c;
     0, 0, 2 * α * c, 0, 0, -2 * α * s, -6 * a - α * s, α * c, 0, 6 * a - α * s, 0, -4 * α * s;
     3 * β * c / 2, 3 * β * s / 2, 0, -3 * β * s / 2, 3 * β * c / 2, 0, -6 * b, 0,
       -3 * β * s / 2, -6 * b, 3 * β * c / 2, 0;
     -4 * b, 0, -β * s, 0, 0, -β * c, -17 * β * c / 2, -7 * β * s / 2, 0, -5 * β * c / 2, 0, -β * c;
     0, -4 * b, β * c, 0, 0, -β * s, -5 * β * s / 2, -5 * β * c / 2, 0, -17 * β * s / 2, 0, -β * s;
     -5 * β * s / 2, -5 * β * c / 2, 0, -5 * β * c / 2, 5 * β * s / 2, 0, 0, 10 * b,
       -5 * β * c / 2, 0, 5 * β * s / 2, 0;
     5 * β * c / 2, -5 * β * s / 2, 0, -5 * β * s / 2, -5 * β * c / 2, 0, -10 * b, 0,
       -5 * β * s / 2, 10 * b, -5 * β * c / 2, 0;
     0, 0, 0, 0, 0, 0, -15 * β * c / 2, 15 * β * s / 2, 0, 15 * β * c / 2, 0, 0;
     0, 0, 0, 0, 0, 0, -15 * β * s / 2, -15 * β * c / 2, 0, 15 * β * s / 2, 0, 0]

private def subM9 (a b α β c s : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  !![-3 * a - α * s / 2, α * c / 2, 0, -α * c / 2, -α * s / 2, 0, -α * c, -α * s, 0;
     α * c / 2, -3 * a + α * s / 2, 0, -α * s / 2, α * c / 2, 0, -α * s, α * c, 0;
     0, 0, -2 * α * s, 0, 0, -2 * α * c, 0, 0, -4 * α * c;
     0, 0, 2 * α * c, 0, 0, -2 * α * s, 0, 0, -4 * α * s;
     3 * β * c / 2, 3 * β * s / 2, 0, -3 * β * s / 2, 3 * β * c / 2, 0, -3 * β * s / 2,
       3 * β * c / 2, 0;
     -4 * b, 0, -β * s, 0, 0, -β * c, 0, 0, -β * c;
     0, -4 * b, β * c, 0, 0, -β * s, 0, 0, -β * s;
     -5 * β * s / 2, -5 * β * c / 2, 0, -5 * β * c / 2, 5 * β * s / 2, 0, -5 * β * c / 2,
       5 * β * s / 2, 0;
     5 * β * c / 2, -5 * β * s / 2, 0, -5 * β * s / 2, -5 * β * c / 2, 0, -5 * β * s / 2,
       -5 * β * c / 2, 0]

private def subM7 (b α β c s : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 0, -2 * α * s, 0, 0, -2 * α * c, -4 * α * c;
     0, 0, 2 * α * c, 0, 0, -2 * α * s, -4 * α * s;
     3 * β * c / 2, 3 * β * s / 2, 0, -3 * β * s / 2, 3 * β * c / 2, 0, 0;
     -4 * b, 0, -β * s, 0, 0, -β * c, -β * c;
     0, -4 * b, β * c, 0, 0, -β * s, -β * s;
     -5 * β * s / 2, -5 * β * c / 2, 0, -5 * β * c / 2, 5 * β * s / 2, 0, 0;
     5 * β * c / 2, -5 * β * s / 2, 0, -5 * β * s / 2, -5 * β * c / 2, 0, 0]

private def subM5 (b α β c s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, -2 * α * s, -2 * α * c, -4 * α * c; 0, 0, 2 * α * c, -2 * α * s, -4 * α * s;
     3 * β * c, 3 * β * s, 0, 0, 0; -4 * b, 0, -β * s, -β * c, -β * c;
     0, -4 * b, β * c, -β * s, -β * s]

private lemma det_subblock5 (b α β c s : ℝ) :
    (subM5 b α β c s).det = 48 * b * α ^ 2 * β ^ 2 * (c ^ 2 + s ^ 2) ^ 2 := by
  have hsucc5 : ∀ (p : Fin 5) (i : Fin 4), Fin.succAbove p i =
      ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4], ![0, 1, 2, 3]] p i := by
    decide
  have hsucc4 : ∀ (p : Fin 4) (i : Fin 3), Fin.succAbove p i =
      ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] p i := by
    decide
  set M5 := subM5 b α β c s
  have hcol : M5.det = (M5.updateCol 4 (fun k => M5 k 4 + (-1 : ℝ) • M5 k 3)).det := by
    rw [Matrix.det_updateCol_add_smul_self]; decide
  rw [hcol, Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsub2 : ((M5.updateCol 4 (fun k => M5 k 4 + (-1 : ℝ) • M5 k 3)).submatrix
      (Fin.succAbove 2) Fin.succ).det = 16 * b * α ^ 2 * β * c * (c ^ 2 + s ^ 2) := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    repeat rw [Matrix.det_fin_three]
    simp [M5, subM5, hsucc5, hsucc4]; norm_num; ring
  have hsub3 : ((M5.updateCol 4 (fun k => M5 k 4 + (-1 : ℝ) • M5 k 3)).submatrix
      (Fin.succAbove 3) Fin.succ).det = 12 * α ^ 2 * β ^ 2 * s ^ 2 * (c ^ 2 + s ^ 2) := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    repeat rw [Matrix.det_fin_three]
    simp [M5, subM5, hsucc5, hsucc4]; ring
  rw [hsub2, hsub3]; simp [M5, subM5]; ring

private def subM9' (a b α β c s : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  !![-3 * a - α * s / 2, α * c / 2, 0, -α * c / 2, -α * s / 2, 0, -α * c / 2, -α * s / 2, 0;
     α * c / 2, -3 * a + α * s / 2, 0, -α * s / 2, α * c / 2, 0, -α * s / 2, α * c / 2, 0;
     0, 0, -2 * α * s, 0, 0, -2 * α * c, 0, 0, -4 * α * c;
     0, 0, 2 * α * c, 0, 0, -2 * α * s, 0, 0, -4 * α * s;
     3 * β * c / 2, 3 * β * s / 2, 0, -3 * β * s / 2, 3 * β * c / 2, 0, 0, 0, 0;
     -4 * b, 0, -β * s, 0, 0, -β * c, 0, 0, -β * c;
     0, -4 * b, β * c, 0, 0, -β * s, 0, 0, -β * s;
     -5 * β * s / 2, -5 * β * c / 2, 0, -5 * β * c / 2, 5 * β * s / 2, 0, 0, 0, 0;
     5 * β * c / 2, -5 * β * s / 2, 0, -5 * β * s / 2, -5 * β * c / 2, 0, 0, 0, 0]

private lemma subM9_update_eq (a b α β c s : ℝ) :
    let M0 := subM9 a b α β c s
    let M1 := M0.updateCol 6 (fun k => M0 k 6 + (-1 : ℝ) • M0 k 3)
    M1.updateCol 7 (fun k => M1 k 7 + (-1 : ℝ) • M1 k 4) = subM9' a b α β c s := by
  dsimp only; ext i j
  fin_cases j
  case «0» | «1» | «2» | «3» | «4» | «5» | «8» => fin_cases i <;> rfl
  all_goals
    fin_cases i <;> simp [subM9, subM9'] <;> ring

private lemma det_subM9_eq (a b α β c s : ℝ) :
    (subM9 a b α β c s).det = (subM9' a b α β c s).det := by
  calc (subM9 a b α β c s).det
    _ = ((subM9 a b α β c s).updateCol 6
          (fun k => subM9 a b α β c s k 6 + (-1 : ℝ) • subM9 a b α β c s k 3)).det := by
        symm; exact Matrix.det_updateCol_add_smul_self _ (by decide) (-1 : ℝ)
    _ = (((subM9 a b α β c s).updateCol 6
          (fun k => subM9 a b α β c s k 6 + (-1 : ℝ) • subM9 a b α β c s k 3)).updateCol 7
          (fun k => ((subM9 a b α β c s).updateCol 6
            (fun k => subM9 a b α β c s k 6 + (-1 : ℝ) • subM9 a b α β c s k 3)) k 7 +
            (-1 : ℝ) • ((subM9 a b α β c s).updateCol 6
            (fun k => subM9 a b α β c s k 6 + (-1 : ℝ) • subM9 a b α β c s k 3)) k 4)).det := by
        symm; exact Matrix.det_updateCol_add_smul_self _ (by decide) (-1 : ℝ)
    _ = (subM9' a b α β c s).det := congrArg Matrix.det (subM9_update_eq a b α β c s)

private def subM7' (b α β c s : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 0, -2 * α * s, 0, 0, -2 * α * c, -4 * α * c;
     0, 0, 2 * α * c, 0, 0, -2 * α * s, -4 * α * s;
     3 * β * c, 3 * β * s, 0, -3 * β * s / 2, 3 * β * c / 2, 0, 0;
     -4 * b, 0, -β * s, 0, 0, -β * c, -β * c;
     0, -4 * b, β * c, 0, 0, -β * s, -β * s;
     0, 0, 0, -5 * β * c / 2, 5 * β * s / 2, 0, 0;
     0, 0, 0, -5 * β * s / 2, -5 * β * c / 2, 0, 0]

private lemma subM7_update_eq (b α β c s : ℝ) :
    let M0 := subM7 b α β c s
    let M1 := M0.updateCol 0 (fun k => M0 k 0 + (1 : ℝ) • M0 k 4)
    M1.updateCol 1 (fun k => M1 k 1 + (-1 : ℝ) • M1 k 3) = subM7' b α β c s := by
  dsimp only; ext i j
  fin_cases j
  case «2» | «3» | «4» | «5» | «6» => fin_cases i <;> rfl
  all_goals
    fin_cases i <;> simp [subM7, subM7'] <;> ring

private lemma det_subM7_eq (b α β c s : ℝ) :
    (subM7 b α β c s).det = (subM7' b α β c s).det := by
  calc (subM7 b α β c s).det
    _ = ((subM7 b α β c s).updateCol 0
          (fun k => subM7 b α β c s k 0 + (1 : ℝ) • subM7 b α β c s k 4)).det := by
        symm; exact Matrix.det_updateCol_add_smul_self _ (by decide) (1 : ℝ)
    _ = (((subM7 b α β c s).updateCol 0
          (fun k => subM7 b α β c s k 0 + (1 : ℝ) • subM7 b α β c s k 4)).updateCol 1
          (fun k => ((subM7 b α β c s).updateCol 0
            (fun k => subM7 b α β c s k 0 + (1 : ℝ) • subM7 b α β c s k 4)) k 1 +
            (-1 : ℝ) • ((subM7 b α β c s).updateCol 0
            (fun k => subM7 b α β c s k 0 + (1 : ℝ) • subM7 b α β c s k 4)) k 3)).det := by
        symm; exact Matrix.det_updateCol_add_smul_self _ (by decide) (-1 : ℝ)
    _ = (subM7' b α β c s).det := congrArg Matrix.det (subM7_update_eq b α β c s)

private lemma det_osculatingMatExplicit (a b α β γ z : ℝ) :
    (osculatingMatExplicit a b α β γ z).det =
      -(50625 / 2 : ℝ) * a * b * α ^ 4 * β ^ 6 * γ ^ 2 * (Real.cos z ^ 2 + Real.sin z ^ 2) ^ 6 := by
  set c := Real.cos z; set s := Real.sin z
  let B1 : Matrix (Fin 2) (Fin 2) ℝ := !![-γ * s, -γ * c; γ * c, -γ * s]
  have h1 : ((osculatingMatExplicit a b α β γ z).reindex eRow1.symm eCol1.symm).det =
      B1.det * (subM12 a b α β c s).det := by
    have heq : (osculatingMatExplicit a b α β γ z).reindex eRow1.symm eCol1.symm =
        Matrix.fromBlocks B1 0
          (Matrix.of fun i j => osculatingMatExplicit a b α β γ z (eRow1 (.inr i)) (eCol1 (.inl j)))
          (subM12 a b α β c s) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [heq, Matrix.det_fromBlocks_zero₁₂]
  have hdet0 : (osculatingMatExplicit a b α β γ z).det = B1.det * (subM12 a b α β c s).det := by
    have hri := Matrix.det_reindex eRow1.symm eCol1.symm (osculatingMatExplicit a b α β γ z)
    have hsign : Equiv.Perm.sign (eCol1.symm.trans eRow1) = 1 := by decide
    simp only [hri, Equiv.symm_symm, hsign, Units.val_one, Int.cast_one, one_mul] at h1; exact h1
  let B2 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-3 * a - α * s / 2, α * c / 2, -3 * a + α * s / 2;
       -15 * β * c / 2, 15 * β * s / 2, 15 * β * c / 2;
       -15 * β * s / 2, -15 * β * c / 2, 15 * β * s / 2]
  have h2 : ((subM12 a b α β c s).reindex eRow2.symm eCol2.symm).det =
      B2.det * (subM9 a b α β c s).det := by
    have heq : (subM12 a b α β c s).reindex eRow2.symm eCol2.symm =
        Matrix.fromBlocks B2 0
          (Matrix.of fun i j => subM12 a b α β c s (eRow2 (.inr i)) (eCol2 (.inl j)))
          (subM9 a b α β c s) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [heq, Matrix.det_fromBlocks_zero₁₂]
  have hdet12 : (subM12 a b α β c s).det = -(B2.det * (subM9 a b α β c s).det) := by
    have hri := Matrix.det_reindex eRow2.symm eCol2.symm (subM12 a b α β c s)
    have hsign : Equiv.Perm.sign (eCol2.symm.trans eRow2) = -1 := by decide
    simp only [hri, Equiv.symm_symm, hsign, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul] at h2
    exact neg_eq_iff_eq_neg.mp h2
  have hdet9_ops := det_subM9_eq a b α β c s
  let B3 : Matrix (Fin 2) (Fin 2) ℝ := !![-α * c / 2, -α * s / 2; -α * s / 2, α * c / 2]
  have h3 : ((subM9' a b α β c s).reindex eRow3.symm eCol3.symm).det =
      B3.det * (subM7 b α β c s).det := by
    have heq : (subM9' a b α β c s).reindex eRow3.symm eCol3.symm =
        Matrix.fromBlocks B3
          (Matrix.of fun i j => subM9' a b α β c s (eRow3 (.inl i)) (eCol3 (.inr j)))
          0 (subM7 b α β c s) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [heq, Matrix.det_fromBlocks_zero₂₁]
  have hdet9' : (subM9' a b α β c s).det = B3.det * (subM7 b α β c s).det := by
    have hri := Matrix.det_reindex eRow3.symm eCol3.symm (subM9' a b α β c s)
    have hsign : Equiv.Perm.sign (eCol3.symm.trans eRow3) = 1 := by decide
    simp only [hri, Equiv.symm_symm, hsign, Units.val_one, Int.cast_one, one_mul] at h3; exact h3
  have hdet7_ops := det_subM7_eq b α β c s
  let B4 : Matrix (Fin 2) (Fin 2) ℝ :=
    !![-5 * β * c / 2, 5 * β * s / 2; -5 * β * s / 2, -5 * β * c / 2]
  have h4 : ((subM7' b α β c s).reindex eRow4.symm eCol4.symm).det =
      B4.det * (subM5 b α β c s).det := by
    have heq : (subM7' b α β c s).reindex eRow4.symm eCol4.symm =
        Matrix.fromBlocks B4 0
          (Matrix.of fun i j => subM7' b α β c s (eRow4 (.inr i)) (eCol4 (.inl j)))
          (subM5 b α β c s) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [heq, Matrix.det_fromBlocks_zero₁₂]
  have hdet7' : (subM7' b α β c s).det = B4.det * (subM5 b α β c s).det := by
    have hri := Matrix.det_reindex eRow4.symm eCol4.symm (subM7' b α β c s)
    have hsign : Equiv.Perm.sign (eCol4.symm.trans eRow4) = 1 := by decide
    simp only [hri, Equiv.symm_symm, hsign, Units.val_one, Int.cast_one, one_mul] at h4; exact h4
  have hB1 : B1.det = γ ^ 2 * (c ^ 2 + s ^ 2) := by rw [Matrix.det_fin_two]; simp [B1]; ring
  have hB2 : B2.det = -(675 / 2 : ℝ) * a * β ^ 2 * (c ^ 2 + s ^ 2) := by
    rw [Matrix.det_fin_three]; simp [B2]; ring
  have hB3 : B3.det = -(1 / 4 : ℝ) * α ^ 2 * (c ^ 2 + s ^ 2) := by
    rw [Matrix.det_fin_two]; simp [B3]; ring
  have hB4 : B4.det = (25 / 4 : ℝ) * β ^ 2 * (c ^ 2 + s ^ 2) := by
    rw [Matrix.det_fin_two]; simp [B4]; ring
  have hM5 : (subM5 b α β c s).det = 48 * b * α ^ 2 * β ^ 2 * (c ^ 2 + s ^ 2) ^ 2 :=
    det_subblock5 b α β c s
  rw [hdet0, hdet12, hdet9_ops, hdet9', hdet7_ops, hdet7', hB1, hB2, hB3, hB4, hM5]; ring

/-- Constant osculating determinant theorem:
for all `a, b, α, β, γ, z ∈ ℝ`, `det M(z) = -(50625 / 2) a b α⁴ β⁶ γ²`. -/
theorem det_osculatingMat (a b α β γ z : ℝ) :
    (osculatingMat a b α β γ z).det = -(50625 / 2 : ℝ) * a * b * α ^ 4 * β ^ 6 * γ ^ 2 := by
  rw [osculatingMat_eq_explicit, det_osculatingMatExplicit, Real.cos_sq_add_sin_sq]; ring

/-- Whenever `a, b, α, β, γ` are all nonzero, the `14 × 14` osculating matrix has nonzero
determinant at every `z ∈ ℝ`. -/
theorem det_osculatingMat_ne_zero {a b α β γ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (z : ℝ) :
    (osculatingMat a b α β γ z).det ≠ 0 := by
  rw [det_osculatingMat]
  have hconst : (-(50625 / 2 : ℝ)) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hconst ha) hb)
    (pow_ne_zero 4 hα)) (pow_ne_zero 6 hβ)) (pow_ne_zero 2 hγ)

/-- Whenever `a, b, α, β, γ` are all nonzero, the 14 osculating column vectors are linearly
independent at every `z ∈ ℝ`. -/
theorem linearIndependent_osculatingCols {a b α β γ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (z : ℝ) :
    LinearIndependent ℝ (osculatingCols a b α β γ z) :=
  Matrix.linearIndependent_cols_of_det_ne_zero (det_osculatingMat_ne_zero ha hb hα hβ hγ z)

/-! ### 5. General Weight-Pair Family and Linear Dependence for $j_2 = j_3$ -/

/-- General `V₂` circle Ansatz placing `(α cos z, α sin z)` in the `j₂`-th coordinate pair
(`j₂ ∈ {1, 2}`). -/
def ansatzV2General (j2 : ℕ) (a α z : ℝ) : Fin 5 → ℝ :=
  if j2 = 1 then ![a, α * Real.cos z, α * Real.sin z, 0, 0]
  else ![a, 0, 0, α * Real.cos z, α * Real.sin z]

/-- Derivative of `ansatzV2General j2 a α` with respect to `z`. -/
def ansatzV2General' (j2 : ℕ) (α z : ℝ) : Fin 5 → ℝ :=
  if j2 = 1 then ![0, -α * Real.sin z, α * Real.cos z, 0, 0]
  else ![0, 0, 0, -α * Real.sin z, α * Real.cos z]

/-- General `V₃` circle Ansatz placing `(β cos z, β sin z)` in the `j₃`-th coordinate pair
(`j₃ ∈ {1, 2, 3}`). -/
def ansatzV3General (j3 : ℕ) (b β z : ℝ) : Fin 7 → ℝ :=
  if j3 = 1 then ![b, β * Real.cos z, β * Real.sin z, 0, 0, 0, 0]
  else if j3 = 2 then ![b, 0, 0, β * Real.cos z, β * Real.sin z, 0, 0]
  else ![b, 0, 0, 0, 0, β * Real.cos z, β * Real.sin z]

/-- Derivative of `ansatzV3General j3 b β` with respect to `z`. -/
def ansatzV3General' (j3 : ℕ) (β z : ℝ) : Fin 7 → ℝ :=
  if j3 = 1 then ![0, -β * Real.sin z, β * Real.cos z, 0, 0, 0, 0]
  else if j3 = 2 then ![0, 0, 0, -β * Real.sin z, β * Real.cos z, 0, 0]
  else ![0, 0, 0, 0, 0, -β * Real.sin z, β * Real.cos z]

/-- General curve `v(z) ∈ ℝ¹⁴` for weight pair `(j₂, j₃)`. -/
def ansatzVGeneral (j2 j3 : ℕ) (a b α β γ z : ℝ) : Fin 14 → ℝ :=
  concat14 (ansatzV2General j2 a α z) (ansatzV3General j3 b β z) ![γ * Real.cos z, γ * Real.sin z]

/-- First derivative `v'(z)` of `ansatzVGeneral j2 j3 a b α β γ`. -/
def ansatzVGeneral' (j2 j3 : ℕ) (α β γ z : ℝ) : Fin 14 → ℝ :=
  concat14 (ansatzV2General' j2 α z) (ansatzV3General' j3 β z) ![-γ * Real.sin z, γ * Real.cos z]

/-- Second derivative `v''(z)` of `ansatzVGeneral j2 j3 a b α β γ`. -/
def ansatzVGeneral'' (j2 j3 : ℕ) (α β γ z : ℝ) : Fin 14 → ℝ :=
  concat14
    (if j2 = 1 then ![0, -α * Real.cos z, -α * Real.sin z, 0, 0]
     else ![0, 0, 0, -α * Real.cos z, -α * Real.sin z])
    (if j3 = 1 then ![0, -β * Real.cos z, -β * Real.sin z, 0, 0, 0, 0]
     else if j3 = 2 then ![0, 0, 0, -β * Real.cos z, -β * Real.sin z, 0, 0]
     else ![0, 0, 0, 0, 0, -β * Real.cos z, -β * Real.sin z])
    ![-γ * Real.cos z, -γ * Real.sin z]

/-- The 14 osculating column vectors for `ansatzVGeneral j2 j3 a b α β γ z`. -/
def osculatingColsGeneral (j2 j3 : ℕ) (a b α β γ z : ℝ) : Fin 14 → Fin 14 → ℝ :=
  let v := ansatzVGeneral j2 j3 a b α β γ z
  let v' := ansatzVGeneral' j2 j3 α β γ z
  let v'' := ansatzVGeneral'' j2 j3 α β γ z
  ![v', v'', genX 0 *ᵥ v, genX 1 *ᵥ v, genX 2 *ᵥ v, genX 0 *ᵥ v', genX 1 *ᵥ v', genX 2 *ᵥ v',
    (genX 0 * genX 0) *ᵥ v, (genX 0 * genX 1) *ᵥ v, (genX 0 * genX 2) *ᵥ v,
    (genX 1 * genX 1) *ᵥ v, (genX 1 * genX 2) *ᵥ v, (genX 2 * genX 2) *ᵥ v]

/-- The `14 × 14` osculating matrix for `ansatzVGeneral j2 j3 a b α β γ z`. -/
def osculatingMatGeneral (j2 j3 : ℕ) (a b α β γ z : ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of (fun i j => osculatingColsGeneral j2 j3 a b α β γ z j i)

theorem ansatzVGeneral_two_one (a b α β γ z : ℝ) :
    ansatzVGeneral 2 1 a b α β γ z = ansatzV a b α β γ z := by
  ext i; fin_cases i <;> rfl

/-- Action of `dρ₂(ξ₃)` on the general `V₂` Ansatz: `dρ₂(ξ₃) v₂ = j₂ v₂'` for `j₂ ∈ {1, 2}`. -/
theorem dRhoMat2_two_mulVec_ansatzV2General {j2 : ℕ} (hj2 : j2 = 1 ∨ j2 = 2) (a α z : ℝ) :
    dRhoMat2 2 *ᵥ ansatzV2General j2 a α z = (j2 : ℝ) • ansatzV2General' j2 α z := by
  rcases hj2 with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [dRhoMat2, ansatzV2General, ansatzV2General', Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Action of `dρ₃(ξ₃)` on the general `V₃` Ansatz: `dρ₃(ξ₃) v₃ = j₃ v₃'` for `j₃ ∈ {1, 2, 3}`. -/
theorem dRhoMat3_two_mulVec_ansatzV3General {j3 : ℕ} (hj3 : j3 = 1 ∨ j3 = 2 ∨ j3 = 3)
    (b β z : ℝ) :
    dRhoMat3 2 *ᵥ ansatzV3General j3 b β z = (j3 : ℝ) • ansatzV3General' j3 β z := by
  rcases hj3 with rfl | rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [dRhoMat3, ansatzV3General, ansatzV3General', Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma concat14_smul_zero (c : ℝ) (u2 : Fin 5 → ℝ) (u3 : Fin 7 → ℝ) :
    concat14 (c • u2) (c • u3) 0 = c • concat14 u2 u3 0 := by
  ext i; rcases h : blockEquiv14.symm i with (j | j) | j <;> simp [concat14, h]

/-- When `j₂ = j₃`, `X_μ X₃ v = j₂ X_μ v'` for every `μ ∈ {0, 1, 2}`. -/
theorem genX_mulVec_genX_two_ansatzVGeneral {j2 j3 : ℕ} (hj2 : j2 = 1 ∨ j2 = 2)
    (heq : j2 = j3) (a b α β γ z : ℝ) (μ : Fin 3) :
    genX μ *ᵥ (genX 2 *ᵥ ansatzVGeneral j2 j3 a b α β γ z) =
      (j2 : ℝ) • (genX μ *ᵥ ansatzVGeneral' j2 j3 α β γ z) := by
  subst heq
  have hj3 : j2 = 1 ∨ j2 = 2 ∨ j2 = 3 := hj2.imp_right Or.inl
  simp only [ansatzVGeneral, ansatzVGeneral', genX_mulVec_concat14,
    dRhoMat2_two_mulVec_ansatzV2General hj2, dRhoMat3_two_mulVec_ansatzV3General hj3,
    Matrix.mulVec_smul, concat14_smul_zero]

/-- When `j₂ = j₃`, column 10 (`X₁ X₃ v`) equals `j₂` times column 5 (`X₁ v'`), so the 14
osculating columns are linearly dependent. -/
theorem not_linearIndependent_osculatingColsGeneral {j2 j3 : ℕ} (hj2 : j2 = 1 ∨ j2 = 2)
    (heq : j2 = j3) (a b α β γ z : ℝ) :
    ¬ LinearIndependent ℝ (osculatingColsGeneral j2 j3 a b α β γ z) := by
  intro hli
  have hcol : osculatingColsGeneral j2 j3 a b α β γ z 10 =
      (j2 : ℝ) • osculatingColsGeneral j2 j3 a b α β γ z 5 := by
    simpa [osculatingColsGeneral, Matrix.mulVec_mulVec] using
      genX_mulVec_genX_two_ansatzVGeneral hj2 heq a b α β γ z 0
  let c : Fin 14 → ℝ := Pi.single 10 1 + Pi.single 5 (-(j2 : ℝ))
  have hsum : ∑ k : Fin 14, c k • osculatingColsGeneral j2 j3 a b α β γ z k = 0 := by
    simp only [c, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul, hcol, neg_smul,
      add_neg_cancel]
  have h10 := Fintype.linearIndependent_iff.mp hli c hsum 10
  simp [c] at h10

/-- Consequently, `det M(z) = 0` whenever `j₂ = j₃`. -/
theorem det_osculatingMatGeneral_eq_zero {j2 j3 : ℕ} (hj2 : j2 = 1 ∨ j2 = 2)
    (heq : j2 = j3) (a b α β γ z : ℝ) :
    (osculatingMatGeneral j2 j3 a b α β γ z).det = 0 :=
  Matrix.det_eq_zero_of_not_linearIndependent_cols
    (not_linearIndependent_osculatingColsGeneral hj2 heq a b α β γ z)

/-- Explicit counterexample with nonzero parameters `(a, b, α, β, γ) = (1, 1, 1, 1, 1)` showing
that for `j₂ = j₃ = 2`, the order of scalars is `X₁ X₃ v = 2 X₁ v'` rather than
`X₁ v' = 2 X₁ X₃ v`. -/
theorem remark14_order_counterexample :
    genX 0 *ᵥ ansatzVGeneral' 2 2 1 1 1 0 ≠
      (2 : ℝ) • (genX 0 *ᵥ (genX 2 *ᵥ ansatzVGeneral 2 2 1 1 1 1 1 0)) := by
  intro h
  rw [genX_mulVec_genX_two_ansatzVGeneral (Or.inr rfl) rfl] at h
  simp only [ansatzVGeneral', genX_mulVec_concat14] at h
  have h1 := congr_fun h (blockEquiv14 (Sum.inl (Sum.inl 1)))
  simp [concat14, ansatzV2General', dRhoMat2] at h1
  norm_num at h1

end Papers.arxiv_2609_24777
