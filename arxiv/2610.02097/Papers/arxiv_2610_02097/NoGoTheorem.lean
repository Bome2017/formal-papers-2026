module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02097.BasisChange
public import Papers.arxiv_2610_02097.NoGoDiagonal

/-!
# Main No-Go Theorems for Order-Two Clifford $e$-$m$ Exchange (Theorems 1 and 3)

Combines the local stabilizer basis-change reduction (`BasisChange.lean`) with the diagonal
L-shaped string obstruction (`NoGoDiagonal.lean`) to establish:
- **Theorem 1** (`thm:clifford-em-not-z2`): no locality-preserving Clifford realization of the
  $\mathbb{Z}_2$ $e$-$m$ exchange (Definition 1) satisfies `U^2 ∝ I` on sufficiently large tori.
- **Theorem 3** (`thm:even-N-em-order-restated`): for any even `N`, no locality-preserving Clifford
  realization of the $\mathbb{Z}_N$ $e$-$m$ exchange (Definition 2) satisfies `U^2 ∝ I` on
  sufficiently large tori.
-/

public section

namespace Papers.arxiv_2610_02097

/-- Theorem 1 (`thm:clifford-em-not-z2`): consider the `\mathbb{Z}_2` toric code on an
`Lx × Ly` periodic square lattice with `10 * R + 38 < Lx` and `10 * R + 38 < Ly`. Any
range-`R` locality-preserving Clifford realization `U` of the `e`-`m` exchange (Definition 1,
`IsZ2EMSymmetry`) satisfies `¬ IsProportionalToId (U.1 ^ 2)`. -/
theorem theorem_1_clifford_em_not_z2 {Lx Ly R : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 10 * R + 38 < Lx) (hLy : 10 * R + 38 < Ly)
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ}
    (hU : IsZ2EMSymmetry R U) :
    ¬ IsProportionalToId (U.1 ^ 2) := by
  intro hsq
  obtain ⟨Uhat, hUhat_diag, hUhat_sq⟩ :=
    reduce_Z2EMSymmetry_to_diagonal hU hsq (Or.inl (by omega))
  exact theorem_2_clifford_em_not_z2_diagonal (by omega) (by omega) hUhat_diag hUhat_sq

/-- Theorem 3 (`thm:even-N-em-order-restated`): consider the `\mathbb{Z}_N` toric code on an
`Lx × Ly` periodic square lattice with `Even N`, `10 * R + 18 < Lx`, and `10 * R + 18 < Ly`. Any
range-`R` locality-preserving Clifford realization `U` of the `e`-`m` exchange (Definition 2,
`IsZNEMSymmetry`) satisfies `¬ IsProportionalToId (U.1 ^ 2)`. -/
theorem theorem_3_even_N_clifford_em_not_z2 {Lx Ly N R : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]
    (hN : Even N) (hLx : 10 * R + 18 < Lx) (hLy : 10 * R + 18 < Ly)
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsZNEMSymmetry R U) :
    ¬ IsProportionalToId (U.1 ^ 2) := by
  intro hsq
  obtain ⟨Uhat, hUhat_diag, hUhat_sq⟩ := reduce_ZNEMSymmetry_to_diagonal hU hsq
  exact no_go_diagonal_even_N hN (by omega) (by omega) hUhat_diag hUhat_sq

end Papers.arxiv_2610_02097
