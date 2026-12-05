module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Nielsen, "The n-queens solution count
   Q(n) is divisible by 4", arXiv:2601.05856, https://arxiv.org/abs/2601.05856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05856.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral Group $D_4$ Symmetries and Symmetry Classes of $n$-Queens Configurations

This module formalizes the $D_4$ symmetry group action on the $n \times n$ chessboard and on
$n$-queens configurations, preservation of queen adjacency and valid configurations, line
transformations under the vertical reflection $s$, and the $D_4$-invariant symmetry classes
$F_r$, $F_{r^2 \setminus r}$, and $F_e$ for Hugo Møller Nielsen, *"$Q(n)$ is divisible by $4$"*
(`arXiv:2601.05856`).

## Main declarations

- **Dihedral generators and cell action**:
  `Papers.arxiv_2601_05856.rotSymm`, `Papers.arxiv_2601_05856.reflSymm`,
  `Papers.arxiv_2601_05856.dihedralGroup_four_cases`,
  `Papers.arxiv_2601_05856.boardSymmCell`, `Papers.arxiv_2601_05856.boardSymmCell_mul`,
  `Papers.arxiv_2601_05856.queenAdj_boardSymmCell_iff`.
- **Setwise action and `MulAction` on $n$-queens configurations**:
  `Papers.arxiv_2601_05856.boardSymm`, `Papers.arxiv_2601_05856.boardSymm_one`,
  `Papers.arxiv_2601_05856.boardSymm_reflSymm`, `Papers.arxiv_2601_05856.boardSymm_rotSymm`,
  `Papers.arxiv_2601_05856.isNQueensConfig_boardSymm_iff`,
  `Papers.arxiv_2601_05856.instMulActionDihedralGroupNQueensConfig`.
- **Symmetry classes**:
  `Papers.arxiv_2601_05856.fixedR`, `Papers.arxiv_2601_05856.fixedR2Only`,
  `Papers.arxiv_2601_05856.fixedIdOnly`, together with $D_4$-invariance and pairwise
  disjointness.

## Source correspondence

Corresponds to `Qn_div_4.tex` (`arXiv:2601.05856`):
- Section 2.2 (, equations (7)–(9), Figure 1
  ): `rotSymm`, `reflSymm`, `boardSymmCell`, `boardSymm`,
  `isNQueensConfig_boardSymm_iff`, `instMulActionDihedralGroupNQueensConfig`.
- Section 2.2 (rotational symmetry classes preceding ):
  `boardSymm_rotSymm_cube_eq_self_iff`, `fixedR`, `fixedR2Only`, `fixedIdOnly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05856

open Combinatorics.Chessboard

/-! ### 1. Dihedral Group $D_4$ Generators and Pointwise Cell Action -/

section GeneratorsAndCellAction

/-- The $90^\circ$ counter-clockwise rotation generator $r \in D_4$. -/
def rotSymm : DihedralGroup 4 := DihedralGroup.r 1

lemma rotSymm_def : rotSymm = DihedralGroup.r 1 := by rfl

/-- The vertical reflection generator $s \in D_4$. -/
def reflSymm : DihedralGroup 4 := DihedralGroup.sr 0

lemma reflSymm_def : reflSymm = DihedralGroup.sr 0 := by rfl

lemma rotSymm_ne_one : rotSymm ≠ 1 := by rw [rotSymm_def]; decide
lemma rotSymm_sq_ne_one : rotSymm ^ 2 ≠ 1 := by rw [rotSymm_def]; decide
lemma rotSymm_cube_ne_one : rotSymm ^ 3 ≠ 1 := by rw [rotSymm_def]; decide
lemma rotSymm_pow_four : rotSymm ^ 4 = 1 := by rw [rotSymm_def]; decide
lemma reflSymm_ne_one : reflSymm ≠ 1 := by rw [reflSymm_def]; decide
lemma reflSymm_mul_self : reflSymm * reflSymm = 1 := by rw [reflSymm_def]; decide
lemma reflSymm_sq : reflSymm ^ 2 = 1 := by rw [reflSymm_def]; decide
lemma inv_reflSymm : reflSymm⁻¹ = reflSymm := by rw [reflSymm_def]; decide
lemma inv_rotSymm : rotSymm⁻¹ = rotSymm ^ 3 := by rw [rotSymm_def]; decide
lemma inv_rotSymm_sq : (rotSymm ^ 2)⁻¹ = rotSymm ^ 2 := by rw [rotSymm_def]; decide
lemma inv_rotSymm_cube : (rotSymm ^ 3)⁻¹ = rotSymm := by rw [rotSymm_def]; decide
lemma reflSymm_mul_rotSymm : reflSymm * rotSymm = rotSymm ^ 3 * reflSymm := by
  rw [reflSymm_def, rotSymm_def]; decide

/-- Every element of `DihedralGroup 4` is either a power of `rotSymm` ($1, r, r^2, r^3$) or a
reflection $r^k s$ ($s, rs, r^2s, r^3s$). -/
theorem dihedralGroup_four_cases (g : DihedralGroup 4) :
    (g = 1 ∨ g = rotSymm ∨ g = rotSymm ^ 2 ∨ g = rotSymm ^ 3) ∨
      (g = reflSymm ∨ g = rotSymm * reflSymm ∨
        g = rotSymm ^ 2 * reflSymm ∨ g = rotSymm ^ 3 * reflSymm) := by
  rw [rotSymm_def, reflSymm_def]
  revert g; decide

/-- Pointwise action of `DihedralGroup 4` on cells $(i, j) \in \mathbb{Z} \times \mathbb{Z}$ for
an $n \times n$ chessboard $[n] \times [n]$. -/
def boardSymmCell (n : ℕ) : DihedralGroup 4 → ℤ × ℤ → ℤ × ℤ
  | .r ⟨0, _⟩, p => p
  | .r ⟨1, _⟩, p => ((n : ℤ) + 1 - p.2, p.1)
  | .r ⟨2, _⟩, p => ((n : ℤ) + 1 - p.1, (n : ℤ) + 1 - p.2)
  | .r ⟨3, _⟩, p => (p.2, (n : ℤ) + 1 - p.1)
  | .sr ⟨0, _⟩, p => (p.1, (n : ℤ) + 1 - p.2)
  | .sr ⟨1, _⟩, p => ((n : ℤ) + 1 - p.2, (n : ℤ) + 1 - p.1)
  | .sr ⟨2, _⟩, p => ((n : ℤ) + 1 - p.1, p.2)
  | .sr ⟨3, _⟩, p => (p.2, p.1)

@[simp] lemma boardSymmCell_one (n : ℕ) (p : ℤ × ℤ) : boardSymmCell n 1 p = p := by rfl

@[simp] lemma boardSymmCell_reflSymm (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n reflSymm p = (p.1, (n : ℤ) + 1 - p.2) := by rfl

@[simp] lemma boardSymmCell_rotSymm (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n rotSymm p = ((n : ℤ) + 1 - p.2, p.1) := by rfl

@[simp] lemma boardSymmCell_rotSymm_sq (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm ^ 2) p = ((n : ℤ) + 1 - p.1, (n : ℤ) + 1 - p.2) := by rfl

@[simp] lemma boardSymmCell_rotSymm_cube (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm ^ 3) p = (p.2, (n : ℤ) + 1 - p.1) := by rfl

@[simp] lemma boardSymmCell_rotSymm_mul_reflSymm (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm * reflSymm) p = (p.2, p.1) := by rfl

@[simp] lemma boardSymmCell_rotSymm_sq_mul_reflSymm (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm ^ 2 * reflSymm) p = ((n : ℤ) + 1 - p.1, p.2) := by rfl

@[simp] lemma boardSymmCell_rotSymm_cube_mul_reflSymm (n : ℕ) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm ^ 3 * reflSymm) p = ((n : ℤ) + 1 - p.2, (n : ℤ) + 1 - p.1) := by rfl

private lemma boardSymmCell_rotSymm_comp (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm * g) p = boardSymmCell n rotSymm (boardSymmCell n g p) := by
  rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · rw [mul_one, boardSymmCell_one]
  · rw [show rotSymm * rotSymm = rotSymm ^ 2 by rw [rotSymm_def]; decide]
    simp only [boardSymmCell_rotSymm, boardSymmCell_rotSymm_sq]
  · rw [show rotSymm * rotSymm ^ 2 = rotSymm ^ 3 by rw [rotSymm_def]; decide]
    simp only [boardSymmCell_rotSymm, boardSymmCell_rotSymm_sq, boardSymmCell_rotSymm_cube]
    exact Prod.ext (by omega) rfl
  · rw [show rotSymm * rotSymm ^ 3 = 1 by rw [rotSymm_def]; decide]
    simp only [boardSymmCell_one, boardSymmCell_rotSymm, boardSymmCell_rotSymm_cube]
    exact Prod.ext (by omega) rfl
  · simp only [boardSymmCell_rotSymm_mul_reflSymm, boardSymmCell_rotSymm, boardSymmCell_reflSymm]
    exact Prod.ext (by omega) rfl
  · rw [show rotSymm * (rotSymm * reflSymm) = rotSymm ^ 2 * reflSymm by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_rotSymm_sq_mul_reflSymm, boardSymmCell_rotSymm,
      boardSymmCell_rotSymm_mul_reflSymm]
  · rw [show rotSymm * (rotSymm ^ 2 * reflSymm) = rotSymm ^ 3 * reflSymm by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_rotSymm_cube_mul_reflSymm, boardSymmCell_rotSymm,
      boardSymmCell_rotSymm_sq_mul_reflSymm]
  · rw [show rotSymm * (rotSymm ^ 3 * reflSymm) = reflSymm by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_reflSymm, boardSymmCell_rotSymm,
      boardSymmCell_rotSymm_cube_mul_reflSymm]
    exact Prod.ext (by omega) rfl

private lemma boardSymmCell_reflSymm_comp (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n (reflSymm * g) p = boardSymmCell n reflSymm (boardSymmCell n g p) := by
  rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · rw [mul_one, boardSymmCell_one]
  · rw [reflSymm_mul_rotSymm]
    simp only [boardSymmCell_rotSymm_cube_mul_reflSymm, boardSymmCell_reflSymm,
      boardSymmCell_rotSymm]
  · rw [show reflSymm * rotSymm ^ 2 = rotSymm ^ 2 * reflSymm by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_reflSymm, boardSymmCell_rotSymm_sq,
      boardSymmCell_rotSymm_sq_mul_reflSymm]
    exact Prod.ext rfl (by omega)
  · rw [show reflSymm * rotSymm ^ 3 = rotSymm * reflSymm by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_reflSymm, boardSymmCell_rotSymm_cube,
      boardSymmCell_rotSymm_mul_reflSymm]
    exact Prod.ext rfl (by omega)
  · rw [reflSymm_mul_self]
    simp only [boardSymmCell_one, boardSymmCell_reflSymm]
    exact Prod.ext rfl (by omega)
  · rw [show reflSymm * (rotSymm * reflSymm) = rotSymm ^ 3 by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_rotSymm_cube, boardSymmCell_reflSymm,
      boardSymmCell_rotSymm_mul_reflSymm]
  · rw [show reflSymm * (rotSymm ^ 2 * reflSymm) = rotSymm ^ 2 by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_rotSymm_sq, boardSymmCell_reflSymm,
      boardSymmCell_rotSymm_sq_mul_reflSymm]
  · rw [show reflSymm * (rotSymm ^ 3 * reflSymm) = rotSymm by
      rw [rotSymm_def, reflSymm_def]; decide]
    simp only [boardSymmCell_reflSymm, boardSymmCell_rotSymm,
      boardSymmCell_rotSymm_cube_mul_reflSymm]
    exact Prod.ext rfl (by omega)

private lemma boardSymmCell_rotSymm_sq_comp (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm ^ 2 * g) p = boardSymmCell n (rotSymm ^ 2) (boardSymmCell n g p) := by
  calc
    boardSymmCell n (rotSymm ^ 2 * g) p
      = boardSymmCell n (rotSymm * (rotSymm * g)) p := by rw [sq, mul_assoc]
    _ = boardSymmCell n rotSymm (boardSymmCell n rotSymm (boardSymmCell n g p)) := by
          rw [boardSymmCell_rotSymm_comp, boardSymmCell_rotSymm_comp]
    _ = boardSymmCell n (rotSymm ^ 2) (boardSymmCell n g p) := by
          rw [← boardSymmCell_rotSymm_comp, ← sq]

private lemma boardSymmCell_rotSymm_cube_comp (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n (rotSymm ^ 3 * g) p = boardSymmCell n (rotSymm ^ 3) (boardSymmCell n g p) := by
  have hcube : rotSymm ^ 3 = rotSymm * rotSymm ^ 2 := by rw [rotSymm_def]; decide
  calc
    boardSymmCell n (rotSymm ^ 3 * g) p
      = boardSymmCell n (rotSymm * (rotSymm ^ 2 * g)) p := by rw [hcube, mul_assoc]
    _ = boardSymmCell n rotSymm (boardSymmCell n (rotSymm ^ 2) (boardSymmCell n g p)) := by
          rw [boardSymmCell_rotSymm_comp, boardSymmCell_rotSymm_sq_comp]
    _ = boardSymmCell n (rotSymm ^ 3) (boardSymmCell n g p) := by
          rw [← boardSymmCell_rotSymm_comp, ← hcube]

/-- Associativity of the pointwise $D_4$ cell action: $(g_1 g_2) \cdot p = g_1 \cdot (g_2 \cdot p)$.
-/
theorem boardSymmCell_mul (n : ℕ) (g₁ g₂ : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n (g₁ * g₂) p = boardSymmCell n g₁ (boardSymmCell n g₂ p) := by
  rcases dihedralGroup_four_cases g₁ with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · rw [one_mul, boardSymmCell_one]
  · exact boardSymmCell_rotSymm_comp n g₂ p
  · exact boardSymmCell_rotSymm_sq_comp n g₂ p
  · exact boardSymmCell_rotSymm_cube_comp n g₂ p
  · exact boardSymmCell_reflSymm_comp n g₂ p
  · rw [mul_assoc, boardSymmCell_rotSymm_comp, boardSymmCell_reflSymm_comp,
      ← boardSymmCell_rotSymm_comp]
  · rw [mul_assoc, boardSymmCell_rotSymm_sq_comp, boardSymmCell_reflSymm_comp,
      ← boardSymmCell_rotSymm_sq_comp]
  · rw [mul_assoc, boardSymmCell_rotSymm_cube_comp, boardSymmCell_reflSymm_comp,
      ← boardSymmCell_rotSymm_cube_comp]

@[simp]
lemma boardSymmCell_inv_apply (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n g⁻¹ (boardSymmCell n g p) = p := by
  rw [← boardSymmCell_mul, inv_mul_cancel, boardSymmCell_one]

@[simp]
lemma boardSymmCell_apply_inv (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymmCell n g (boardSymmCell n g⁻¹ p) = p := by
  rw [← boardSymmCell_mul, mul_inv_cancel, boardSymmCell_one]

/-- Every $D_4$ cell symmetry is injective on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem boardSymmCell_injective (n : ℕ) (g : DihedralGroup 4) :
    Function.Injective (boardSymmCell n g) :=
  Function.LeftInverse.injective (boardSymmCell_inv_apply n g)

private lemma boardSymmCell_mem_boardGrid_of_mem {n : ℕ} (g : DihedralGroup 4) {p : ℤ × ℤ}
    (hp : p ∈ boardGrid n) : boardSymmCell n g p ∈ boardGrid n := by
  rw [mem_boardGrid_iff] at hp ⊢
  rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp only [boardSymmCell_one, boardSymmCell_rotSymm, boardSymmCell_rotSymm_sq,
      boardSymmCell_rotSymm_cube, boardSymmCell_reflSymm, boardSymmCell_rotSymm_mul_reflSymm,
      boardSymmCell_rotSymm_sq_mul_reflSymm, boardSymmCell_rotSymm_cube_mul_reflSymm] <;>
    omega

@[grind =]
lemma boardSymmCell_mem_boardGrid_iff {n : ℕ} {g : DihedralGroup 4} {p : ℤ × ℤ} :
    boardSymmCell n g p ∈ boardGrid n ↔ p ∈ boardGrid n :=
  ⟨fun h ↦ by simpa using boardSymmCell_mem_boardGrid_of_mem g⁻¹ h,
   boardSymmCell_mem_boardGrid_of_mem g⟩

@[grind =]
lemma boardSymmCell_mem_squareBoard_iff {n : ℕ} {g : DihedralGroup 4} {p : ℤ × ℤ} :
    boardSymmCell n g p ∈ squareBoard n ↔ p ∈ squareBoard n := by
  simp only [← coe_boardGrid, Finset.mem_coe, boardSymmCell_mem_boardGrid_iff]

private lemma queenAdj_boardSymmCell_of_adj (n : ℕ) (g : DihedralGroup 4) {u v : ℤ × ℤ}
    (h : queenAdj u v) : queenAdj (boardSymmCell n g u) (boardSymmCell n g v) := by
  rw [queenAdj_iff_sub_or_add] at h ⊢
  refine ⟨fun heq ↦ h.1 (boardSymmCell_injective n g heq), ?_⟩
  rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp only [boardSymmCell_one, boardSymmCell_rotSymm, boardSymmCell_rotSymm_sq,
      boardSymmCell_rotSymm_cube, boardSymmCell_reflSymm, boardSymmCell_rotSymm_mul_reflSymm,
      boardSymmCell_rotSymm_sq_mul_reflSymm, boardSymmCell_rotSymm_cube_mul_reflSymm] <;>
    omega

/-- Every $D_4$ cell symmetry preserves queen adjacency. -/
@[simp, grind =]
theorem queenAdj_boardSymmCell_iff {n : ℕ} {g : DihedralGroup 4} {u v : ℤ × ℤ} :
    queenAdj (boardSymmCell n g u) (boardSymmCell n g v) ↔ queenAdj u v :=
  ⟨fun h ↦ by simpa using queenAdj_boardSymmCell_of_adj n g⁻¹ h,
   queenAdj_boardSymmCell_of_adj n g⟩

end GeneratorsAndCellAction

/-! ### 2. Setwise $D_4$ Action on Configurations and Lines -/

section SetwiseAction

/-- Setwise action of `DihedralGroup 4` on finite cell configurations
$Q \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def boardSymm (n : ℕ) (g : DihedralGroup 4) (Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  Q.image (boardSymmCell n g)

lemma boardSymm_def (n : ℕ) (g : DihedralGroup 4) (Q : Finset (ℤ × ℤ)) :
    boardSymm n g Q = Q.image (boardSymmCell n g) := by rfl

@[simp, grind =]
lemma mem_boardSymm_iff {n : ℕ} {g : DihedralGroup 4} {Q : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ boardSymm n g Q ↔ boardSymmCell n g⁻¹ p ∈ Q := by
  rw [boardSymm_def, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨boardSymmCell n g⁻¹ p, hp, boardSymmCell_apply_inv n g p⟩

/-- Identity action $eQ = Q$ on configurations. -/
@[simp]
theorem boardSymm_one (n : ℕ) (Q : Finset (ℤ × ℤ)) : boardSymm n 1 Q = Q := by
  ext p
  simp [mem_boardSymm_iff]

/-- Vertical reflection formula $sQ = \{(i, n + 1 - j) \mid (i, j) \in Q\}$. -/
theorem boardSymm_reflSymm (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    boardSymm n reflSymm Q = Q.image (fun p ↦ (p.1, (n : ℤ) + 1 - p.2)) := by
  rw [boardSymm_def]
  congr 1

/-- Counter-clockwise $90^\circ$ rotation formula $rQ = \{(n + 1 - j, i) \mid (i, j) \in Q\}$. -/
theorem boardSymm_rotSymm (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    boardSymm n rotSymm Q = Q.image (fun p ↦ ((n : ℤ) + 1 - p.2, p.1)) := by
  rw [boardSymm_def]
  congr 1

/-- Associativity of the setwise $D_4$ action: $(g_1 g_2)Q = g_1(g_2 Q)$. -/
theorem boardSymm_mul (n : ℕ) (g₁ g₂ : DihedralGroup 4) (Q : Finset (ℤ × ℤ)) :
    boardSymm n (g₁ * g₂) Q = boardSymm n g₁ (boardSymm n g₂ Q) := by
  rw [boardSymm_def, boardSymm_def, boardSymm_def, Finset.image_image]
  congr 1
  funext p
  exact boardSymmCell_mul n g₁ g₂ p

@[simp]
lemma boardSymm_inv_apply (n : ℕ) (g : DihedralGroup 4) (Q : Finset (ℤ × ℤ)) :
    boardSymm n g⁻¹ (boardSymm n g Q) = Q := by
  rw [← boardSymm_mul, inv_mul_cancel, boardSymm_one]

@[simp]
lemma boardSymm_apply_inv (n : ℕ) (g : DihedralGroup 4) (Q : Finset (ℤ × ℤ)) :
    boardSymm n g (boardSymm n g⁻¹ Q) = Q := by
  rw [← boardSymm_mul, mul_inv_cancel, boardSymm_one]

/-- Every $D_4$ symmetry acts injectively on finite configurations. -/
theorem boardSymm_injective (n : ℕ) (g : DihedralGroup 4) :
    Function.Injective (boardSymm n g) :=
  Function.LeftInverse.injective (boardSymm_inv_apply n g)

@[simp]
lemma card_boardSymm (n : ℕ) (g : DihedralGroup 4) (Q : Finset (ℤ × ℤ)) :
    (boardSymm n g Q).card = Q.card := by
  rw [boardSymm_def, Finset.card_image_of_injective Q (boardSymmCell_injective n g)]

@[simp]
lemma boardSymm_empty (n : ℕ) (g : DihedralGroup 4) :
    boardSymm n g ∅ = ∅ := by
  rw [boardSymm_def, Finset.image_empty]

@[simp]
lemma boardSymm_empty_iff {n : ℕ} {g : DihedralGroup 4} {Q : Finset (ℤ × ℤ)} :
    boardSymm n g Q = ∅ ↔ Q = ∅ := by
  rw [boardSymm_def, Finset.image_eq_empty]

@[simp]
lemma boardSymm_singleton (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) :
    boardSymm n g {p} = {boardSymmCell n g p} := by
  rw [boardSymm_def, Finset.image_singleton]

@[simp]
lemma boardSymm_insert (n : ℕ) (g : DihedralGroup 4) (p : ℤ × ℤ) (Q : Finset (ℤ × ℤ)) :
    boardSymm n g (insert p Q) = insert (boardSymmCell n g p) (boardSymm n g Q) := by
  rw [boardSymm_def, boardSymm_def, Finset.image_insert]

@[simp]
lemma boardSymm_union (n : ℕ) (g : DihedralGroup 4) (S T : Finset (ℤ × ℤ)) :
    boardSymm n g (S ∪ T) = boardSymm n g S ∪ boardSymm n g T := by
  rw [boardSymm_def, boardSymm_def, boardSymm_def, Finset.image_union]

@[simp]
lemma boardSymm_inter (n : ℕ) (g : DihedralGroup 4) (S T : Finset (ℤ × ℤ)) :
    boardSymm n g (S ∩ T) = boardSymm n g S ∩ boardSymm n g T := by
  rw [boardSymm_def, boardSymm_def, boardSymm_def,
    Finset.image_inter _ _ (boardSymmCell_injective n g)]

@[simp]
lemma boardSymm_sdiff (n : ℕ) (g : DihedralGroup 4) (S T : Finset (ℤ × ℤ)) :
    boardSymm n g (S \ T) = boardSymm n g S \ boardSymm n g T := by
  rw [boardSymm_def, boardSymm_def, boardSymm_def,
    Finset.image_sdiff _ _ (boardSymmCell_injective n g)]

/-- Galois adjunction for `boardSymm`: $gS \subseteq T \iff S \subseteq g^{-1}T$. -/
theorem boardSymm_subset_iff {n : ℕ} {g : DihedralGroup 4} {S T : Finset (ℤ × ℤ)} :
    boardSymm n g S ⊆ T ↔ S ⊆ boardSymm n g⁻¹ T := by
  constructor <;> intro h p hp
  · rw [mem_boardSymm_iff, inv_inv]
    exact h (by simpa [mem_boardSymm_iff] using hp)
  · rw [mem_boardSymm_iff] at hp
    simpa [mem_boardSymm_iff] using h hp

@[simp]
lemma boardSymm_subset_boardSymm_iff {n : ℕ} {g : DihedralGroup 4} {S T : Finset (ℤ × ℤ)} :
    boardSymm n g S ⊆ boardSymm n g T ↔ S ⊆ T := by
  rw [boardSymm_subset_iff, boardSymm_inv_apply]

@[simp]
lemma disjoint_boardSymm_iff {n : ℕ} {g : DihedralGroup 4} {S T : Finset (ℤ × ℤ)} :
    Disjoint (boardSymm n g S) (boardSymm n g T) ↔ Disjoint S T := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← boardSymm_inter, boardSymm_empty_iff,
    Finset.disjoint_iff_inter_eq_empty]

@[simp]
lemma boardSymm_boardGrid (n : ℕ) (g : DihedralGroup 4) :
    boardSymm n g (boardGrid n) = boardGrid n := by
  ext p
  rw [mem_boardSymm_iff, boardSymmCell_mem_boardGrid_iff]

/-- Vertical reflection fixes every row $R_m$. -/
@[simp]
theorem boardSymm_reflSymm_rowLine (n : ℕ) (m : ℤ) :
    boardSymm n reflSymm (rowLine n m) = rowLine n m := by
  ext p
  rw [mem_boardSymm_iff, inv_reflSymm, boardSymmCell_reflSymm, mem_rowLine_iff, mem_rowLine_iff,
    mem_boardInterval_iff, mem_boardInterval_iff]
  omega

/-- Vertical reflection maps column $C_m$ to $C_{n + 1 - m}$. -/
@[simp]
theorem boardSymm_reflSymm_colLine (n : ℕ) (m : ℤ) :
    boardSymm n reflSymm (colLine n m) = colLine n ((n : ℤ) + 1 - m) := by
  ext p
  rw [mem_boardSymm_iff, inv_reflSymm, boardSymmCell_reflSymm, mem_colLine_iff, mem_colLine_iff]
  constructor <;> rintro ⟨hp1, hp2⟩ <;> exact ⟨hp1, by omega⟩

/-- Vertical reflection maps diagonal $D_m^-$ to anti-diagonal $D_{2n - m}^+$. -/
@[simp]
theorem boardSymm_reflSymm_diagMinus (n : ℕ) (m : ℤ) :
    boardSymm n reflSymm (diagMinus n m) = diagPlus n (2 * (n : ℤ) - m) := by
  ext p
  rw [mem_boardSymm_iff, inv_reflSymm, mem_diagMinus_iff, boardSymmCell_mem_boardGrid_iff,
    boardSymmCell_reflSymm, mem_diagPlus_iff]
  constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, by omega⟩

/-- Vertical reflection maps anti-diagonal $D_m^+$ to diagonal $D_{2n - m}^-$. -/
@[simp]
theorem boardSymm_reflSymm_diagPlus (n : ℕ) (m : ℤ) :
    boardSymm n reflSymm (diagPlus n m) = diagMinus n (2 * (n : ℤ) - m) := by
  ext p
  rw [mem_boardSymm_iff, inv_reflSymm, mem_diagPlus_iff, boardSymmCell_mem_boardGrid_iff,
    boardSymmCell_reflSymm, mem_diagMinus_iff]
  constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, by omega⟩

private lemma isNQueensConfig_boardSymm_of_config {n : ℕ} (g : DihedralGroup 4)
    {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q) :
    IsNQueensConfig n (boardSymm n g Q) := by
  rw [isNQueensConfig_iff_queenAdj] at hQ ⊢
  refine ⟨?_, by rw [card_boardSymm, hQ.2.1], fun u hu v hv huv hadj ↦ ?_⟩
  · rw [boardSymm_subset_iff, boardSymm_boardGrid]
    exact hQ.1
  · rw [Finset.mem_coe, mem_boardSymm_iff] at hu hv
    refine hQ.2.2 hu hv (fun heq ↦ huv ?_) ?_
    · have := congrArg (boardSymmCell n g) heq
      simpa using this
    · exact queenAdj_boardSymmCell_iff (n := n) (g := g⁻¹).mpr hadj

/-- Every $D_4$ symmetry preserves valid $n$-queens configurations. -/
@[simp, grind =]
theorem isNQueensConfig_boardSymm_iff {n : ℕ} {g : DihedralGroup 4} {Q : Finset (ℤ × ℤ)} :
    IsNQueensConfig n (boardSymm n g Q) ↔ IsNQueensConfig n Q :=
  ⟨fun h ↦ by simpa using isNQueensConfig_boardSymm_of_config g⁻¹ h,
   isNQueensConfig_boardSymm_of_config g⟩

@[grind =]
lemma isCompletion_boardSymm_iff {n : ℕ} {g : DihedralGroup 4} {S U : Finset (ℤ × ℤ)} :
    IsCompletion n (boardSymm n g S) (boardSymm n g U) ↔ IsCompletion n S U := by
  rw [isCompletion_iff, isCompletion_iff, ← boardSymm_union, isNQueensConfig_boardSymm_iff,
    disjoint_boardSymm_iff]

/-- Canonical `MulAction` of `DihedralGroup 4` on `NQueensConfig n`. -/
instance instMulActionDihedralGroupNQueensConfig (n : ℕ) :
    MulAction (DihedralGroup 4) (NQueensConfig n) where
  smul g Q := ⟨boardSymm n g Q.1, isNQueensConfig_boardSymm_iff.mpr Q.2⟩
  one_smul Q := Subtype.ext (boardSymm_one n Q.1)
  mul_smul g₁ g₂ Q := Subtype.ext (boardSymm_mul n g₁ g₂ Q.1)

@[simp]
lemma coe_smul_nQueensConfig {n : ℕ} (g : DihedralGroup 4) (Q : NQueensConfig n) :
    ((g • Q : NQueensConfig n) : Finset (ℤ × ℤ)) = boardSymm n g Q.1 := by rfl

end SetwiseAction

/-! ### 3. Rotational Symmetry Classes $F_r$, $F_{r^2 \setminus r}$, and $F_e$ -/

section SymmetryClasses

/-- A configuration is fixed by $r^3$ if and only if it is fixed by $r$. -/
theorem boardSymm_rotSymm_cube_eq_self_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    boardSymm n (rotSymm ^ 3) Q = Q ↔ boardSymm n rotSymm Q = Q := by
  constructor <;> intro h
  · calc
      boardSymm n rotSymm Q = boardSymm n rotSymm (boardSymm n (rotSymm ^ 3) Q) := by rw [h]
      _ = boardSymm n (rotSymm * rotSymm ^ 3) Q := (boardSymm_mul n _ _ _).symm
      _ = boardSymm n 1 Q := by rw [show rotSymm * rotSymm ^ 3 = 1 by rw [rotSymm_def]; decide]
      _ = Q := boardSymm_one n Q
  · calc
      boardSymm n (rotSymm ^ 3) Q =
          boardSymm n rotSymm (boardSymm n rotSymm (boardSymm n rotSymm Q)) := by
        rw [← boardSymm_mul, ← boardSymm_mul,
          show rotSymm * rotSymm * rotSymm = rotSymm ^ 3 by rw [rotSymm_def]; decide]
      _ = Q := by rw [h, h, h]

/-- Any configuration fixed by $r$ is also fixed by $r^2$. -/
theorem boardSymm_rotSymm_sq_of_rotSymm {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (h : boardSymm n rotSymm Q = Q) : boardSymm n (rotSymm ^ 2) Q = Q := by
  rw [sq, boardSymm_mul, h, h]

private lemma conj_rotSymm_cases (g : DihedralGroup 4) :
    g⁻¹ * rotSymm * g = rotSymm ∨ g⁻¹ * rotSymm * g = rotSymm ^ 3 := by
  rw [rotSymm_def]; revert g; decide

private lemma conj_rotSymm_sq (g : DihedralGroup 4) :
    g⁻¹ * rotSymm ^ 2 * g = rotSymm ^ 2 := by
  rw [rotSymm_def]; revert g; decide

/-- Being fixed by the $90^\circ$ rotation $r$ is invariant under any $D_4$ symmetry $g$. -/
theorem boardSymm_rotSymm_boardSymm_eq_iff {n : ℕ} (g : DihedralGroup 4)
    {Q : Finset (ℤ × ℤ)} :
    boardSymm n rotSymm (boardSymm n g Q) = boardSymm n g Q ↔ boardSymm n rotSymm Q = Q := by
  have hconj :
      boardSymm n rotSymm (boardSymm n g Q) = boardSymm n g Q ↔
        boardSymm n (g⁻¹ * rotSymm * g) Q = Q := by
    constructor <;> intro h
    · rw [mul_assoc, boardSymm_mul, boardSymm_mul, h, boardSymm_inv_apply]
    · calc
        boardSymm n rotSymm (boardSymm n g Q) = boardSymm n (rotSymm * g) Q :=
          (boardSymm_mul n _ _ _).symm
        _ = boardSymm n (g * (g⁻¹ * rotSymm * g)) Q := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = boardSymm n g (boardSymm n (g⁻¹ * rotSymm * g) Q) := boardSymm_mul n _ _ _
        _ = boardSymm n g Q := by rw [h]
  rw [hconj]
  rcases conj_rotSymm_cases g with h | h
  · rw [h]
  · rw [h, boardSymm_rotSymm_cube_eq_self_iff]

/-- Being fixed by the $180^\circ$ rotation $r^2$ is invariant under any $D_4$ symmetry $g$. -/
theorem boardSymm_rotSymm_sq_boardSymm_eq_iff {n : ℕ} (g : DihedralGroup 4)
    {Q : Finset (ℤ × ℤ)} :
    boardSymm n (rotSymm ^ 2) (boardSymm n g Q) = boardSymm n g Q ↔
      boardSymm n (rotSymm ^ 2) Q = Q := by
  constructor <;> intro h
  · have h' : boardSymm n (g⁻¹ * rotSymm ^ 2 * g) Q = Q := by
      rw [mul_assoc, boardSymm_mul, boardSymm_mul, h, boardSymm_inv_apply]
    rwa [conj_rotSymm_sq g] at h'
  · calc
      boardSymm n (rotSymm ^ 2) (boardSymm n g Q) = boardSymm n (rotSymm ^ 2 * g) Q :=
        (boardSymm_mul n _ _ _).symm
      _ = boardSymm n (g * (g⁻¹ * rotSymm ^ 2 * g)) Q := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = boardSymm n g (boardSymm n (rotSymm ^ 2) Q) := by
        rw [conj_rotSymm_sq g, boardSymm_mul]
      _ = boardSymm n g Q := by rw [h]

/-- The subset $F_r$ of $n$-queens configurations fixed under the $90^\circ$ rotation $r$. -/
def fixedR (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (nQueensConfigs n).filter (fun Q ↦ boardSymm n rotSymm Q = Q)

lemma fixedR_def (n : ℕ) :
    fixedR n = (nQueensConfigs n).filter (fun Q ↦ boardSymm n rotSymm Q = Q) := by rfl

@[simp, grind =]
lemma mem_fixedR_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    Q ∈ fixedR n ↔ IsNQueensConfig n Q ∧ boardSymm n rotSymm Q = Q := by
  rw [fixedR_def, Finset.mem_filter, mem_nQueensConfigs_iff]

/-- The subset $F_{r^2 \setminus r}$ of $n$-queens configurations fixed under $r^2$ ($180^\circ$
rotation) but not under $r$. -/
def fixedR2Only (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (nQueensConfigs n).filter (fun Q ↦ boardSymm n (rotSymm ^ 2) Q = Q ∧ boardSymm n rotSymm Q ≠ Q)

lemma fixedR2Only_def (n : ℕ) :
    fixedR2Only n =
      (nQueensConfigs n).filter
        (fun Q ↦ boardSymm n (rotSymm ^ 2) Q = Q ∧ boardSymm n rotSymm Q ≠ Q) := by rfl

@[simp, grind =]
lemma mem_fixedR2Only_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    Q ∈ fixedR2Only n ↔
      IsNQueensConfig n Q ∧ boardSymm n (rotSymm ^ 2) Q = Q ∧ boardSymm n rotSymm Q ≠ Q := by
  rw [fixedR2Only_def, Finset.mem_filter, mem_nQueensConfigs_iff]

/-- The subset $F_e$ of $n$-queens configurations fixed only by the identity element $1 \in D_4$. -/
def fixedIdOnly (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (nQueensConfigs n).filter (fun Q ↦ ∀ g : DihedralGroup 4, boardSymm n g Q = Q → g = 1)

lemma fixedIdOnly_def (n : ℕ) :
    fixedIdOnly n =
      (nQueensConfigs n).filter (fun Q ↦ ∀ g : DihedralGroup 4, boardSymm n g Q = Q → g = 1) := by
  rfl

@[simp, grind =]
lemma mem_fixedIdOnly_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    Q ∈ fixedIdOnly n ↔
      IsNQueensConfig n Q ∧ ∀ g : DihedralGroup 4, boardSymm n g Q = Q → g = 1 := by
  rw [fixedIdOnly_def, Finset.mem_filter, mem_nQueensConfigs_iff]

/-- The symmetry class $F_r$ is $D_4$-invariant. -/
theorem boardSymm_mem_fixedR_iff {n : ℕ} (g : DihedralGroup 4) {Q : Finset (ℤ × ℤ)} :
    boardSymm n g Q ∈ fixedR n ↔ Q ∈ fixedR n := by
  rw [mem_fixedR_iff, mem_fixedR_iff, isNQueensConfig_boardSymm_iff,
    boardSymm_rotSymm_boardSymm_eq_iff]

/-- The symmetry class $F_{r^2 \setminus r}$ is $D_4$-invariant. -/
theorem boardSymm_mem_fixedR2Only_iff {n : ℕ} (g : DihedralGroup 4) {Q : Finset (ℤ × ℤ)} :
    boardSymm n g Q ∈ fixedR2Only n ↔ Q ∈ fixedR2Only n := by
  rw [mem_fixedR2Only_iff, mem_fixedR2Only_iff, isNQueensConfig_boardSymm_iff,
    boardSymm_rotSymm_sq_boardSymm_eq_iff, ne_eq, ne_eq, boardSymm_rotSymm_boardSymm_eq_iff]

/-- The symmetry class $F_e$ is $D_4$-invariant. -/
theorem boardSymm_mem_fixedIdOnly_iff {n : ℕ} (g : DihedralGroup 4) {Q : Finset (ℤ × ℤ)} :
    boardSymm n g Q ∈ fixedIdOnly n ↔ Q ∈ fixedIdOnly n := by
  rw [mem_fixedIdOnly_iff, mem_fixedIdOnly_iff, isNQueensConfig_boardSymm_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk' : boardSymm n (g * k * g⁻¹) (boardSymm n g Q) = boardSymm n g Q := by
      calc
        boardSymm n (g * k * g⁻¹) (boardSymm n g Q) = boardSymm n (g * k * g⁻¹ * g) Q :=
          (boardSymm_mul n _ _ _).symm
        _ = boardSymm n (g * k) Q := by rw [mul_assoc (g * k), inv_mul_cancel, mul_one]
        _ = boardSymm n g (boardSymm n k Q) := boardSymm_mul n g k Q
        _ = boardSymm n g Q := by rw [hk]
    have h1 := h (g * k * g⁻¹) hk'
    calc
      k = g⁻¹ * (g * k * g⁻¹) * g := by simp [mul_assoc]
      _ = g⁻¹ * 1 * g := by rw [h1]
      _ = 1 := by simp
  · have hk' : boardSymm n (g⁻¹ * k * g) Q = Q := by
      rw [mul_assoc, boardSymm_mul, boardSymm_mul, hk, boardSymm_inv_apply]
    have h1 := h (g⁻¹ * k * g) hk'
    calc
      k = g * (g⁻¹ * k * g) * g⁻¹ := by simp [mul_assoc]
      _ = g * 1 * g⁻¹ := by rw [h1]
      _ = 1 := by simp

lemma disjoint_fixedR_fixedR2Only (n : ℕ) : Disjoint (fixedR n) (fixedR2Only n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_fixedR2Only_iff.mp h2).2.2 (mem_fixedR_iff.mp h1).2

lemma disjoint_fixedR_fixedIdOnly (n : ℕ) : Disjoint (fixedR n) (fixedIdOnly n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    rotSymm_ne_one ((mem_fixedIdOnly_iff.mp h2).2 rotSymm (mem_fixedR_iff.mp h1).2)

lemma disjoint_fixedR2Only_fixedIdOnly (n : ℕ) : Disjoint (fixedR2Only n) (fixedIdOnly n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    rotSymm_sq_ne_one ((mem_fixedIdOnly_iff.mp h2).2 (rotSymm ^ 2) (mem_fixedR2Only_iff.mp h1).2.1)

end SymmetryClasses

end Papers.arxiv_2601_05856
