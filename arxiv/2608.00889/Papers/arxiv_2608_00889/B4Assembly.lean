module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sakunkoo, Annabella Sakunkoo, Dana
   Paquin, "Collinear Interior Lattice Points in Triangles Satisfying $B(T)\in\{4,5\}$",
   arXiv:2608.00889, https://arxiv.org/abs/2608.00889. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00889.B4CaseFive
public import Papers.arxiv_2608_00889.B4Classification

/-!
# Complete Classification of $B4$-Collinear Integers ($B(T) = 4$ Assembly)

This module assembles the small-$k$ classification (`Papers.arxiv_2608_00889.B4CaseFive`) and the
$k \ge 4$, $k \neq 5$ exclusion (`Papers.arxiv_2608_00889.B4Classification`) to prove the main
theorem for $B(T) = 4$: an integer $k \in \mathbb{N}$ is $B4$-collinear if and only if
$k \in \{1, 2, 5\}$.

## Main declarations

* `Papers.arxiv_2608_00889.isBnCollinear_four_iff`:
  `IsBnCollinear 4 k ↔ k = 1 ∨ k = 2 ∨ k = 5`.
* `Papers.arxiv_2608_00889.setOf_isBnCollinear_four`:
  `{k : ℕ | IsBnCollinear 4 k} = {1, 2, 5}`.

## Source correspondence

* `main.tex` (Section 1, Theorem 1 and Section 4 "$B(T)=4$ Assembly"):
  `Papers.arxiv_2608_00889.isBnCollinear_four_iff`,
  `Papers.arxiv_2608_00889.setOf_isBnCollinear_four`.
-/

@[expose] public section

namespace Papers.arxiv_2608_00889

/-- **Main $B(T) = 4$ classification**: the only `B4`-collinear integers are `1`, `2`, and `5`. -/
theorem isBnCollinear_four_iff (k : ℕ) : IsBnCollinear 4 k ↔ k = 1 ∨ k = 2 ∨ k = 5 := by
  constructor
  · intro hk
    have hk_pos : 0 < k := (isBnCollinear_iff.mp hk).1
    by_cases hk5 : k ≤ 5
    · exact (isBnCollinear_four_iff_of_le_five hk_pos hk5).mp hk
    · exact False.elim (not_isBnCollinear_four_of_six_le (by omega) hk)
  · rintro (rfl | rfl | rfl)
    · exact isBnCollinear_four_one
    · exact isBnCollinear_four_two
    · exact isBnCollinear_four_five

/-- Set-equality form of `Papers.arxiv_2608_00889.isBnCollinear_four_iff`:
`{k | IsBnCollinear 4 k} = {1, 2, 5}`. -/
theorem setOf_isBnCollinear_four : {k : ℕ | IsBnCollinear 4 k} = ({1, 2, 5} : Set ℕ) := by
  ext k
  simpa only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff] using
    isBnCollinear_four_iff k

end Papers.arxiv_2608_00889
