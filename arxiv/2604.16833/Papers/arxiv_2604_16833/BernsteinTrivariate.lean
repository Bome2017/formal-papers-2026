module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Vasudevarao Allu and Shobhit Kumar,
"Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions",
arXiv:2604.16833 (arXiv:2604.16833v1), https://arxiv.org/abs/2604.16833v1.
Original paper copyright (c) 2026 Vasudevarao Allu and Shobhit Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2604_16833/README.md.
-/

public import Papers.arxiv_2604_16833.BernsteinBivariate

/-!
# Trivariate Bernstein Enclosures for $G_2$ and Master Majorant Bound

This module formalizes the trivariate Bernstein polynomial enclosure principle on $I^3$, the
whole-cube bound $G_2(p, x, t) \le 1217 / 20$ (`GEN_CON_H.tex:1702-1819`), the four-region
subdivision bound $G_2(p, x, t) \le 39295 / 768 < 60$ (`GEN_CON_H.tex:1820-2196`), and the
resulting master inequality $H(p_1, x, y, t) \le 60$ across $[0, 1]^3 \times [0, 1 / 2]$ from
Section 3 of Vasudevarao Allu and Shobhit Kumar, *Sharp Estimates of Hankel Determinants for
certain classes of convex univalent functions* (`arXiv:2604.16833v1`).

## Main declarations

- `Papers.arxiv_2604_16833.trivariate_bernstein_le_of_forall_le`: general trivariate Bernstein
  polynomial enclosure inequality on $I \times I \times I$ using Mathlib's `bernstein`.
- `Papers.arxiv_2604_16833.hankelThreeCubePoly`: rescaled polynomial
  $H(p, x, u) = G_2(p, x, u / 2)$ of tri-degree $(6, 4, 3)$ on $[0, 1]^3$.
- `Papers.arxiv_2604_16833.hankelThreeEdgeZero_le_whole`,
  `Papers.arxiv_2604_16833.hankelThreeCubePoly_subregion_bounds`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeZero_le_refined`: whole-cube bound $1217 / 20$ and
  refined four-subregion bound $39295 / 768 < 60$ for $G_2$.
- `Papers.arxiv_2604_16833.hankelThreeMajorant_le_sixty`: master bound
  $H(p_1, x, y, t) \le 60$ on $[0, 1]^3 \times [0, 1 / 2]$.

## Source correspondence

In `GEN_CON_H.tex` (`arXiv:2604.16833v1`):

- Whole-cube trivariate Bernstein bound (`GEN_CON_H.tex:1692-1819`):
  `trivariate_bernstein_le_of_forall_le`, `hankelThreeCubePoly`,
  `hankelThreeCubePoly_le_whole`, `hankelThreeEdgeZero_le_whole`.
- Four-rectangle $(p, x)$ subdivision for $G_2$ and master $H \le 60$ bound
  (`GEN_CON_H.tex:1820-2200`): `hankelThreeCubePoly_subregion_bounds`,
  `hankelThreeEdgeZero_le_refined`, `hankelThreeMajorant_le_sixty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

open Set
open scoped unitInterval

/-! ### 1. General trivariate Bernstein enclosure inequality -/

section TrivariateBernsteinPrinciple

/-- **Trivariate Bernstein enclosure principle**: if every control coefficient `b i j k` is at
most `M`, then the trivariate Bernstein polynomial on `I × I × I` is bounded above by `M`. -/
theorem trivariate_bernstein_le_of_forall_le {m n l : ℕ}
    (b : Fin (m + 1) → Fin (n + 1) → Fin (l + 1) → ℝ) (M : ℝ) (u v w : I)
    (hM : ∀ i j k, b i j k ≤ M) :
    (∑ i : Fin (m + 1), ∑ j : Fin (n + 1), ∑ k : Fin (l + 1),
      b i j k * bernstein m i u * bernstein n j v * bernstein l k w) ≤ M := by
  have hstep :
      (∑ i : Fin (m + 1), ∑ j : Fin (n + 1), ∑ k : Fin (l + 1),
        b i j k * bernstein m i u * bernstein n j v * bernstein l k w) ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), ∑ k : Fin (l + 1),
        M * bernstein m i u * bernstein n j v * bernstein l k w := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : 0 ≤ bernstein m i u := bernstein_nonneg
    have h2 : 0 ≤ bernstein n j v := bernstein_nonneg
    have h3 : 0 ≤ bernstein l k w := bernstein_nonneg
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i j k) h1) h2) h3
  have hprob :
      (∑ i : Fin (m + 1), ∑ j : Fin (n + 1), ∑ k : Fin (l + 1),
        M * bernstein m i u * bernstein n j v * bernstein l k w) = M := by
    have hk_sum : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        (∑ k : Fin (l + 1), M * bernstein m i u * bernstein n j v * bernstein l k w) =
          M * bernstein m i u * bernstein n j v := fun i j ↦ by
      rw [← Finset.mul_sum, bernstein.probability, mul_one]
    simp only [hk_sum]
    have hj_sum : ∀ i : Fin (m + 1),
        (∑ j : Fin (n + 1), M * bernstein m i u * bernstein n j v) =
          M * bernstein m i u := fun i ↦ by
      rw [← Finset.mul_sum, bernstein.probability, mul_one]
    simp only [hj_sum]
    rw [← Finset.mul_sum, bernstein.probability, mul_one]
  exact hstep.trans_eq hprob

/-- `7 × 5 × 4` control array for tridegree-`(6, 4, 3)` Bernstein expansions. -/
private structure BernsteinCube where
  /-- Control slice $k = 0$. -/
  s0 : BernsteinGrid
  /-- Control slice $k = 1$. -/
  s1 : BernsteinGrid
  /-- Control slice $k = 2$. -/
  s2 : BernsteinGrid
  /-- Control slice $k = 3$. -/
  s3 : BernsteinGrid

/-- Indexing into a `BernsteinCube` by `Fin 7`, `Fin 5`, and `Fin 4`. -/
private def bernsteinCubeGet (c : BernsteinCube) (i : Fin 7) (j : Fin 5) (k : Fin 4) : ℝ :=
  if k.val = 0 then bernsteinGridGet c.s0 i j
  else if k.val = 1 then bernsteinGridGet c.s1 i j
  else if k.val = 2 then bernsteinGridGet c.s2 i j
  else bernsteinGridGet c.s3 i j

private lemma forall_of_bernsteinCubeSlices {c : BernsteinCube} {M : ℝ}
    (h0 : bernsteinGridAllLe c.s0 M) (h1 : bernsteinGridAllLe c.s1 M)
    (h2 : bernsteinGridAllLe c.s2 M) (h3 : bernsteinGridAllLe c.s3 M)
    (i : Fin 7) (j : Fin 5) (k : Fin 4) :
    bernsteinCubeGet c i j k ≤ M := by
  fin_cases k
  · simp only [bernsteinCubeGet, ↓reduceIte]
    exact forall_of_bernsteinGridAllLe h0 i j
  · simp only [bernsteinCubeGet, one_ne_zero, ↓reduceIte]
    exact forall_of_bernsteinGridAllLe h1 i j
  · simp only [bernsteinCubeGet, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact forall_of_bernsteinGridAllLe h2 i j
  · simp only [bernsteinCubeGet,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact forall_of_bernsteinGridAllLe h3 i j

/-- Rescaled unit-cube polynomial $H(p, x, u) := G_2(p, x, u / 2)$ for $(p, x, u) \in [0, 1]^3$.
-/
noncomputable def hankelThreeCubePoly (p x u : ℝ) : ℝ :=
  hankelThreeEdgeZero p x (u / 2)

private lemma sum_bernsteinCube (c : BernsteinCube) (u v w : I) :
    (∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 4,
        bernsteinCubeGet c i j k * bernstein 6 i u * bernstein 4 j v * bernstein 3 k w) =
      bernsteinGridPoly c.s0 (u : ℝ) (v : ℝ) * ((1 - (w : ℝ)) ^ 3) +
        bernsteinGridPoly c.s1 (u : ℝ) (v : ℝ) * (3 * (w : ℝ) * (1 - (w : ℝ)) ^ 2) +
        bernsteinGridPoly c.s2 (u : ℝ) (v : ℝ) * (3 * (w : ℝ) ^ 2 * (1 - (w : ℝ))) +
        bernsteinGridPoly c.s3 (u : ℝ) (v : ℝ) * ((w : ℝ) ^ 3) := by
  have hk_exp : ∀ (i : Fin 7) (j : Fin 5),
      (∑ k : Fin 4,
        bernsteinCubeGet c i j k * bernstein 6 i u * bernstein 4 j v * bernstein 3 k w) =
        (bernsteinGridGet c.s0 i j * bernstein 6 i u * bernstein 4 j v) *
            ((1 - (w : ℝ)) ^ 3) +
          (bernsteinGridGet c.s1 i j * bernstein 6 i u * bernstein 4 j v) *
            (3 * (w : ℝ) * (1 - (w : ℝ)) ^ 2) +
          (bernsteinGridGet c.s2 i j * bernstein 6 i u * bernstein 4 j v) *
            (3 * (w : ℝ) ^ 2 * (1 - (w : ℝ))) +
          (bernsteinGridGet c.s3 i j * bernstein 6 i u * bernstein 4 j v) *
            ((w : ℝ) ^ 3) := fun i j ↦ by
    rw [Fin.sum_univ_four]
    simp only [bernsteinCubeGet, bernstein_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 by rfl, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    norm_num [Nat.choose]
  simp only [hk_exp, Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernsteinGrid]

end TrivariateBernsteinPrinciple

/-! ### 2. Whole-cube and four-subregion trivariate Bernstein bounds -/

section CubeAndSubregionBounds

private noncomputable def coeffHWhole : BernsteinCube :=
  { s0 :=
    ⟨⟨0, 18, 36, 37, 4⟩,
     ⟨0, 39 / 2, 119 / 3, 42, 4⟩,
     ⟨12 / 5, 21, 1223 / 30, 89 / 2, 39 / 5⟩,
     ⟨39 / 5, 231 / 10, 197 / 5, 218 / 5, 77 / 5⟩,
     ⟨72 / 5, 253 / 10, 539 / 15, 77 / 2, 22⟩,
     ⟨16, 45 / 2, 27, 53 / 2, 18⟩,
     ⟨1, 1, 1, 1, 1⟩⟩,
    s1 :=
    ⟨⟨0, 18, 36, 40, 16⟩,
     ⟨0, 121 / 6, 41, 139 / 3, 16⟩,
     ⟨8 / 5, 323 / 15, 769 / 18, 493 / 10, 91 / 5⟩,
     ⟨51 / 10, 223 / 10, 2449 / 60, 953 / 20, 113 / 5⟩,
     ⟨46 / 5, 1339 / 60, 3221 / 90, 2449 / 60, 127 / 5⟩,
     ⟨10, 73 / 4, 151 / 6, 107 / 4, 19⟩,
     ⟨0, 0, 0, 0, 0⟩⟩,
    s2 :=
    ⟨⟨0, 18, 36, 43, 28⟩,
     ⟨0, 125 / 6, 127 / 3, 152 / 3, 28⟩,
     ⟨4 / 5, 331 / 15, 269 / 6, 1637 / 30, 443 / 15⟩,
     ⟨3, 221 / 10, 216 / 5, 267 / 5, 163 / 5⟩,
     ⟨32 / 5, 1309 / 60, 1157 / 30, 937 / 20, 101 / 3⟩,
     ⟨8, 221 / 12, 169 / 6, 129 / 4, 77 / 3⟩,
     ⟨3 / 4, 3 / 4, 3 / 4, 3 / 4, 3 / 4⟩⟩,
    s3 :=
    ⟨⟨0, 18, 36, 46, 40⟩,
     ⟨0, 43 / 2, 131 / 3, 55, 40⟩,
     ⟨0, 113 / 5, 471 / 10, 603 / 10, 209 / 5⟩,
     ⟨3 / 2, 45 / 2, 931 / 20, 1217 / 20, 227 / 5⟩,
     ⟨6, 119 / 5, 664 / 15, 283 / 5, 234 / 5⟩,
     ⟨10, 23, 36, 43, 38⟩,
     ⟨15 / 4, 15 / 4, 15 / 4, 15 / 4, 15 / 4⟩⟩ }
private lemma le_hWhole (u v w : I) :
    hankelThreeCubePoly (u : ℝ) (v : ℝ) (w : ℝ) ≤ (1217 / 20 : ℝ) := by
  have hmax0 : bernsteinGridAllLe coeffHWhole.s0 (1217 / 20 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHWhole]
  have hs0 : bernsteinGridPoly coeffHWhole.s0 (u : ℝ) (v : ℝ) =
      72 * (v : ℝ) - 68 * (v : ℝ) ^ 3 + 36 * (u : ℝ) * (v : ℝ)
        + 24 * (u : ℝ) * (v : ℝ) ^ 2 - 36 * (u : ℝ) * (v : ℝ) ^ 3
        - 24 * (u : ℝ) * (v : ℝ) ^ 4 + 36 * (u : ℝ) ^ 2 - 144 * (u : ℝ) ^ 2 * (v : ℝ)
        - 15 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + 168 * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + 12 * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + 12 * (u : ℝ) ^ 3
        - 60 * (u : ℝ) ^ 3 * (v : ℝ) ^ 2 + 48 * (u : ℝ) ^ 3 * (v : ℝ) ^ 4
        - 36 * (u : ℝ) ^ 4 + 78 * (u : ℝ) ^ 4 * (v : ℝ) + 6 * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - 96 * (u : ℝ) ^ 4 * (v : ℝ) ^ 3 - 24 * (u : ℝ) ^ 4 * (v : ℝ) ^ 4
        - 12 * (u : ℝ) ^ 5 - 36 * (u : ℝ) ^ 5 * (v : ℝ) + 36 * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + 36 * (u : ℝ) ^ 5 * (v : ℝ) ^ 3 - 24 * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (u : ℝ) ^ 6
        - 6 * (u : ℝ) ^ 6 * (v : ℝ) + 9 * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - 4 * (u : ℝ) ^ 6 * (v : ℝ) ^ 3 + 12 * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHWhole]
    ring1
  have hmax1 : bernsteinGridAllLe coeffHWhole.s1 (1217 / 20 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHWhole]
  have hs1 : bernsteinGridPoly coeffHWhole.s1 (u : ℝ) (v : ℝ) =
      72 * (v : ℝ) - 56 * (v : ℝ) ^ 3 + 52 * (u : ℝ) * (v : ℝ)
        + 24 * (u : ℝ) * (v : ℝ) ^ 2 - 52 * (u : ℝ) * (v : ℝ) ^ 3
        - 24 * (u : ℝ) * (v : ℝ) ^ 4 + 24 * (u : ℝ) ^ 2 - 144 * (u : ℝ) ^ 2 * (v : ℝ)
        - 7 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + 148 * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + 12 * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + 6 * (u : ℝ) ^ 3 - 8 * (u : ℝ) ^ 3 * (v : ℝ)
        - 54 * (u : ℝ) ^ 3 * (v : ℝ) ^ 2 + 8 * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + 48 * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - 24 * (u : ℝ) ^ 4 + 75 * (u : ℝ) ^ 4 * (v : ℝ)
        - 4 * (u : ℝ) ^ 4 * (v : ℝ) ^ 2 - 80 * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - 24 * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - 6 * (u : ℝ) ^ 5 - 44 * (u : ℝ) ^ 5 * (v : ℝ)
        + 30 * (u : ℝ) ^ 5 * (v : ℝ) ^ 2 + 44 * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - 24 * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 - 3 * (u : ℝ) ^ 6 * (v : ℝ)
        + 11 * (u : ℝ) ^ 6 * (v : ℝ) ^ 2 - 12 * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + 12 * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHWhole]
    ring1
  have hmax2 : bernsteinGridAllLe coeffHWhole.s2 (1217 / 20 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHWhole]
  have hs2 : bernsteinGridPoly coeffHWhole.s2 (u : ℝ) (v : ℝ) =
      72 * (v : ℝ) - 44 * (v : ℝ) ^ 3 + 68 * (u : ℝ) * (v : ℝ)
        + 24 * (u : ℝ) * (v : ℝ) ^ 2 - 68 * (u : ℝ) * (v : ℝ) ^ 3
        - 24 * (u : ℝ) * (v : ℝ) ^ 4 + 12 * (u : ℝ) ^ 2 - 144 * (u : ℝ) ^ 2 * (v : ℝ)
        + 15 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + 128 * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + 12 * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + 12 * (u : ℝ) ^ 3 - 16 * (u : ℝ) ^ 3 * (v : ℝ)
        - 60 * (u : ℝ) ^ 3 * (v : ℝ) ^ 2 + 16 * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + 48 * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - 12 * (u : ℝ) ^ 4 + 77 * (u : ℝ) ^ 4 * (v : ℝ)
        - 30 * (u : ℝ) ^ 4 * (v : ℝ) ^ 2 - 64 * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - 24 * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - 12 * (u : ℝ) ^ 5 - 52 * (u : ℝ) ^ 5 * (v : ℝ)
        + 36 * (u : ℝ) ^ 5 * (v : ℝ) ^ 2 + 52 * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - 24 * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (3 / 4 : ℝ) * (u : ℝ) ^ 6
        - 5 * (u : ℝ) ^ 6 * (v : ℝ) + 15 * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - 20 * (u : ℝ) ^ 6 * (v : ℝ) ^ 3 + 12 * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHWhole]
    ring1
  have hmax3 : bernsteinGridAllLe coeffHWhole.s3 (1217 / 20 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHWhole]
  have hs3 : bernsteinGridPoly coeffHWhole.s3 (u : ℝ) (v : ℝ) =
      72 * (v : ℝ) - 32 * (v : ℝ) ^ 3 + 84 * (u : ℝ) * (v : ℝ)
        + 24 * (u : ℝ) * (v : ℝ) ^ 2 - 84 * (u : ℝ) * (v : ℝ) ^ 3
        - 24 * (u : ℝ) * (v : ℝ) ^ 4 - 144 * (u : ℝ) ^ 2 * (v : ℝ)
        + 51 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + 108 * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + 12 * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + 30 * (u : ℝ) ^ 3 - 24 * (u : ℝ) ^ 3 * (v : ℝ)
        - 78 * (u : ℝ) ^ 3 * (v : ℝ) ^ 2 + 24 * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + 48 * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 + 84 * (u : ℝ) ^ 4 * (v : ℝ)
        - 72 * (u : ℝ) ^ 4 * (v : ℝ) ^ 2 - 48 * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - 24 * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - 30 * (u : ℝ) ^ 5 - 60 * (u : ℝ) ^ 5 * (v : ℝ)
        + 54 * (u : ℝ) ^ 5 * (v : ℝ) ^ 2 + 60 * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - 24 * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (15 / 4 : ℝ) * (u : ℝ) ^ 6
        - 12 * (u : ℝ) ^ 6 * (v : ℝ) + 21 * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - 28 * (u : ℝ) ^ 6 * (v : ℝ) ^ 3 + 12 * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHWhole]
    ring1
  have hle := trivariate_bernstein_le_of_forall_le (bernsteinCubeGet coeffHWhole)
    (1217 / 20 : ℝ) u v w (forall_of_bernsteinCubeSlices hmax0 hmax1 hmax2 hmax3)
  have hid : hankelThreeCubePoly (u : ℝ) (v : ℝ) (w : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 4,
        bernsteinCubeGet coeffHWhole i j k *
          bernstein 6 i u * bernstein 4 j v * bernstein 3 k w := by
    rw [sum_bernsteinCube, hs0, hs1, hs2, hs3]
    dsimp [hankelThreeCubePoly]
    rw [hankelThreeEdgeZero_apply, hankelThreeQuadMajorant_apply]
    ring1
  rwa [hid]

private noncomputable def coeffHQ1 : BernsteinCube :=
  { s0 :=
    ⟨⟨0, 9, 18, 199 / 8, 55 / 2⟩,
     ⟨0, 75 / 8, 113 / 6, 837 / 32, 29⟩,
     ⟨3 / 5, 201 / 20, 629 / 32, 4351 / 160, 151 / 5⟩,
     ⟨15 / 8, 111 / 10, 6569 / 320, 1793 / 64, 311 / 10⟩,
     ⟨15 / 4, 3997 / 320, 6861 / 320, 2289 / 80, 2533 / 80⟩,
     ⟨95 / 16, 1791 / 128, 8531 / 384, 14763 / 512, 1015 / 32⟩,
     ⟨505 / 64, 3865 / 256, 11471 / 512, 905 / 32, 3953 / 128⟩⟩,
    s1 :=
    ⟨⟨0, 9, 18, 101 / 4, 29⟩,
     ⟨0, 229 / 24, 115 / 6, 2591 / 96, 31⟩,
     ⟨2 / 5, 611 / 60, 5797 / 288, 679 / 24, 3899 / 120⟩,
     ⟨99 / 80, 1753 / 160, 40121 / 1920, 9323 / 320, 10697 / 320⟩,
     ⟨49 / 20, 4543 / 384, 61801 / 2880, 56641 / 1920, 1013 / 30⟩,
     ⟨123 / 32, 405 / 32, 5555 / 256, 14995 / 512, 4273 / 128⟩,
     ⟨81 / 16, 6705 / 512, 10911 / 512, 14445 / 512, 4095 / 128⟩⟩,
    s2 :=
    ⟨⟨0, 9, 18, 205 / 8, 61 / 2⟩,
     ⟨0, 233 / 24, 39 / 2, 2671 / 96, 33⟩,
     ⟨1 / 5, 619 / 60, 9893 / 480, 4707 / 160, 4181 / 120⟩,
     ⟨27 / 40, 871 / 80, 6837 / 320, 973 / 32, 2879 / 80⟩,
     ⟨29 / 20, 7343 / 640, 873 / 40, 11837 / 384, 17491 / 480⟩,
     ⟨39 / 16, 577 / 48, 8429 / 384, 15683 / 512, 3467 / 96⟩,
     ⟨867 / 256, 6285 / 512, 11001 / 512, 15135 / 512, 8889 / 256⟩⟩,
    s3 :=
    ⟨⟨0, 9, 18, 26, 32⟩,
     ⟨0, 79 / 8, 119 / 6, 917 / 32, 35⟩,
     ⟨0, 209 / 20, 10129 / 480, 1223 / 40, 149 / 4⟩,
     ⟨3 / 16, 1743 / 160, 14039 / 640, 5093 / 160, 12409 / 320⟩,
     ⟨3 / 4, 1827 / 160, 10819 / 480, 2607 / 80, 6349 / 160⟩,
     ⟨55 / 32, 1547 / 128, 17641 / 768, 16827 / 512, 5109 / 128⟩,
     ⟨735 / 256, 3237 / 256, 11745 / 512, 8277 / 256, 10005 / 256⟩⟩ }
private lemma le_hQ1 (u v w : I) :
    hankelThreeCubePoly ((u : ℝ) / 2) ((v : ℝ) / 2) (w : ℝ) ≤ (5109 / 128 : ℝ) := by
  have hmax0 : bernsteinGridAllLe coeffHQ1.s0 (5109 / 128 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ1]
  have hs0 : bernsteinGridPoly coeffHQ1.s0 (u : ℝ) (v : ℝ) =
      36 * (v : ℝ) - (17 / 2 : ℝ) * (v : ℝ) ^ 3 + 9 * (u : ℝ) * (v : ℝ)
        + 3 * (u : ℝ) * (v : ℝ) ^ 2 - (9 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 + 9 * (u : ℝ) ^ 2
        - 18 * (u : ℝ) ^ 2 * (v : ℝ) - (15 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (21 / 4 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + (3 / 2 : ℝ) * (u : ℝ) ^ 3
        - (15 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (9 / 4 : ℝ) * (u : ℝ) ^ 4
        + (39 / 16 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) + (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (3 / 4 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (3 / 8 : ℝ) * (u : ℝ) ^ 5
        - (9 / 16 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) + (9 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (9 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 64 : ℝ) * (u : ℝ) ^ 6
        - (3 / 64 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) + (9 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ1]
    ring1
  have hmax1 : bernsteinGridAllLe coeffHQ1.s1 (5109 / 128 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ1]
  have hs1 : bernsteinGridPoly coeffHQ1.s1 (u : ℝ) (v : ℝ) =
      36 * (v : ℝ) - 7 * (v : ℝ) ^ 3 + 13 * (u : ℝ) * (v : ℝ) + 3 * (u : ℝ) * (v : ℝ) ^ 2
        - (13 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3 - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4
        + 6 * (u : ℝ) ^ 2 - 18 * (u : ℝ) ^ 2 * (v : ℝ)
        - (7 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (37 / 8 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + (3 / 4 : ℝ) * (u : ℝ) ^ 3
        - (1 / 2 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) - (27 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (1 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (3 / 2 : ℝ) * (u : ℝ) ^ 4
        + (75 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) - (1 / 16 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (5 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (3 / 16 : ℝ) * (u : ℝ) ^ 5
        - (11 / 16 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (15 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (11 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 - (3 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (11 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (3 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ1]
    ring1
  have hmax2 : bernsteinGridAllLe coeffHQ1.s2 (5109 / 128 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ1]
  have hs2 : bernsteinGridPoly coeffHQ1.s2 (u : ℝ) (v : ℝ) =
      36 * (v : ℝ) - (11 / 2 : ℝ) * (v : ℝ) ^ 3 + 17 * (u : ℝ) * (v : ℝ)
        + 3 * (u : ℝ) * (v : ℝ) ^ 2 - (17 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 + 3 * (u : ℝ) ^ 2
        - 18 * (u : ℝ) ^ 2 * (v : ℝ) + (15 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + 4 * (u : ℝ) ^ 2 * (v : ℝ) ^ 3 + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4
        + (3 / 2 : ℝ) * (u : ℝ) ^ 3 - (u : ℝ) ^ 3 * (v : ℝ)
        - (15 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (1 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (3 / 4 : ℝ) * (u : ℝ) ^ 4
        + (77 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        - (15 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (1 / 2 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (3 / 8 : ℝ) * (u : ℝ) ^ 5
        - (13 / 16 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) + (9 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (13 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (3 / 256 : ℝ) * (u : ℝ) ^ 6
        - (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (15 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ1]
    ring1
  have hmax3 : bernsteinGridAllLe coeffHQ1.s3 (5109 / 128 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ1]
  have hs3 : bernsteinGridPoly coeffHQ1.s3 (u : ℝ) (v : ℝ) =
      36 * (v : ℝ) - 4 * (v : ℝ) ^ 3 + 21 * (u : ℝ) * (v : ℝ) + 3 * (u : ℝ) * (v : ℝ) ^ 2
        - (21 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3 - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4
        - 18 * (u : ℝ) ^ 2 * (v : ℝ) + (51 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (27 / 8 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + (15 / 4 : ℝ) * (u : ℝ) ^ 3
        - (3 / 2 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) - (39 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 + (21 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        - (9 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (3 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (15 / 16 : ℝ) * (u : ℝ) ^ 5
        - (15 / 16 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (27 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (15 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (15 / 256 : ℝ) * (u : ℝ) ^ 6
        - (3 / 32 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (21 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (7 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ1]
    ring1
  have hle := trivariate_bernstein_le_of_forall_le (bernsteinCubeGet coeffHQ1)
    (5109 / 128 : ℝ) u v w (forall_of_bernsteinCubeSlices hmax0 hmax1 hmax2 hmax3)
  have hid : hankelThreeCubePoly ((u : ℝ) / 2) ((v : ℝ) / 2) (w : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 4,
        bernsteinCubeGet coeffHQ1 i j k *
          bernstein 6 i u * bernstein 4 j v * bernstein 3 k w := by
    rw [sum_bernsteinCube, hs0, hs1, hs2, hs3]
    dsimp [hankelThreeCubePoly]
    rw [hankelThreeEdgeZero_apply, hankelThreeQuadMajorant_apply]
    ring1
  rwa [hid]

private noncomputable def coeffHQ2 : BernsteinCube :=
  { s0 :=
    ⟨⟨55 / 2, 241 / 8, 57 / 2, 41 / 2, 4⟩,
     ⟨29, 1019 / 32, 725 / 24, 87 / 4, 4⟩,
     ⟨151 / 5, 5313 / 160, 5069 / 160, 1853 / 80, 99 / 20⟩,
     ⟨311 / 10, 10939 / 320, 10517 / 320, 3949 / 160, 137 / 20⟩,
     ⟨2533 / 80, 2777 / 80, 2153 / 64, 8353 / 320, 47 / 5⟩,
     ⟨1015 / 32, 17717 / 512, 6481 / 192, 1731 / 64, 12⟩,
     ⟨3953 / 128, 2143 / 64, 16799 / 512, 1729 / 64, 223 / 16⟩⟩,
    s1 :=
    ⟨⟨29, 131 / 4, 33, 28, 16⟩,
     ⟨31, 3361 / 96, 845 / 24, 355 / 12, 16⟩,
     ⟨3899 / 120, 4403 / 120, 53177 / 1440, 1489 / 48, 331 / 20⟩,
     ⟨10697 / 320, 12071 / 320, 73097 / 1920, 2063 / 64, 353 / 20⟩,
     ⟨1013 / 30, 24341 / 640, 110947 / 2880, 21151 / 640, 305 / 16⟩,
     ⟨4273 / 128, 19189 / 512, 9749 / 256, 1061 / 32, 325 / 16⟩,
     ⟨4095 / 128, 18315 / 512, 18651 / 512, 16461 / 512, 333 / 16⟩⟩,
    s2 :=
    ⟨⟨61 / 2, 283 / 8, 75 / 2, 71 / 2, 28⟩,
     ⟨33, 3665 / 96, 965 / 24, 449 / 12, 28⟩,
     ⟨4181 / 120, 19327 / 480, 4061 / 96, 9373 / 240, 1703 / 60⟩,
     ⟨2879 / 80, 6651 / 160, 13981 / 320, 6453 / 160, 583 / 20⟩,
     ⟨17491 / 480, 80743 / 1920, 1417 / 32, 78887 / 1920, 7219 / 240⟩,
     ⟨3467 / 96, 63895 / 1536, 4213 / 96, 15755 / 384, 1475 / 48⟩,
     ⟨8889 / 256, 20421 / 512, 21573 / 512, 20325 / 512, 7803 / 256⟩⟩,
    s3 :=
    ⟨⟨32, 38, 42, 43, 40⟩,
     ⟨35, 1323 / 32, 1085 / 24, 181 / 4, 40⟩,
     ⟨149 / 4, 1757 / 40, 4589 / 96, 3781 / 80, 809 / 20⟩,
     ⟨12409 / 320, 1829 / 40, 31823 / 640, 15671 / 320, 827 / 20⟩,
     ⟨6349 / 160, 1871 / 40, 24439 / 480, 1607 / 32, 849 / 20⟩,
     ⟨5109 / 128, 24045 / 512, 39295 / 768, 6485 / 128, 173 / 4⟩,
     ⟨10005 / 256, 11733 / 256, 25569 / 512, 6357 / 128, 10995 / 256⟩⟩ }
private lemma le_hQ2 (u v w : I) :
    hankelThreeCubePoly ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) ≤ (39295 / 768 : ℝ) := by
  have hmax0 : bernsteinGridAllLe coeffHQ2.s0 (39295 / 768 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ2]
  have hs0 : bernsteinGridPoly coeffHQ2.s0 (u : ℝ) (v : ℝ) =
      (55 / 2 : ℝ) + (21 / 2 : ℝ) * (v : ℝ) - (51 / 2 : ℝ) * (v : ℝ) ^ 2
        - (17 / 2 : ℝ) * (v : ℝ) ^ 3 + 9 * (u : ℝ) + (21 / 4 : ℝ) * (u : ℝ) * (v : ℝ)
        - (33 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 - (21 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (9 / 2 : ℝ) * (u : ℝ) ^ 2
        - (27 / 8 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (255 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 + 6 * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (9 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ)
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (3 / 2 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (9 / 16 : ℝ) * (u : ℝ) ^ 4
        - (87 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (9 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (9 / 16 : ℝ) * (u : ℝ) ^ 5
        + (15 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (27 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 128 : ℝ) * (u : ℝ) ^ 6
        + (3 / 64 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (21 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        + (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ2]
    ring1
  have hmax1 : bernsteinGridAllLe coeffHQ2.s1 (39295 / 768 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ2]
  have hs1 : bernsteinGridPoly coeffHQ2.s1 (u : ℝ) (v : ℝ) =
      29 + 15 * (v : ℝ) - 21 * (v : ℝ) ^ 2 - 7 * (v : ℝ) ^ 3 + 12 * (u : ℝ)
        + (25 / 4 : ℝ) * (u : ℝ) * (v : ℝ) - (45 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2
        - (25 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3 - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4
        - (61 / 8 : ℝ) * (u : ℝ) ^ 2 - (17 / 4 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (233 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (43 / 8 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (15 / 16 : ℝ) * (u : ℝ) ^ 3
        - 2 * (u : ℝ) ^ 3 * (v : ℝ) + (15 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (13 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 + (1 / 16 : ℝ) * (u : ℝ) ^ 4
        - (1 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) - (5 / 2 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (u : ℝ) ^ 4 * (v : ℝ) ^ 3 - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4
        - (33 / 64 : ℝ) * (u : ℝ) ^ 5 + (7 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (15 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        - (1 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 128 : ℝ) * (u : ℝ) ^ 6
        + (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (11 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        + (3 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ2]
    ring1
  have hmax2 : bernsteinGridAllLe coeffHQ2.s2 (39295 / 768 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ2]
  have hs2 : bernsteinGridPoly coeffHQ2.s2 (u : ℝ) (v : ℝ) =
      (61 / 2 : ℝ) + (39 / 2 : ℝ) * (v : ℝ) - (33 / 2 : ℝ) * (v : ℝ) ^ 2
        - (11 / 2 : ℝ) * (v : ℝ) ^ 3 + 15 * (u : ℝ) + (29 / 4 : ℝ) * (u : ℝ) * (v : ℝ)
        - (57 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 - (29 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (79 / 8 : ℝ) * (u : ℝ) ^ 2
        - (27 / 8 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (225 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (19 / 4 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (3 / 4 : ℝ) * (u : ℝ) ^ 3
        - (5 / 2 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) + (9 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (7 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 + (19 / 32 : ℝ) * (u : ℝ) ^ 4
        - (13 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        - (81 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (7 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (3 / 4 : ℝ) * (u : ℝ) ^ 5
        + (11 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (39 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (1 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 256 : ℝ) * (u : ℝ) ^ 6
        + (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        + (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ2]
    ring1
  have hmax3 : bernsteinGridAllLe coeffHQ2.s3 (39295 / 768 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ2]
  have hs3 : bernsteinGridPoly coeffHQ2.s3 (u : ℝ) (v : ℝ) =
      32 + 24 * (v : ℝ) - 12 * (v : ℝ) ^ 2 - 4 * (v : ℝ) ^ 3 + 18 * (u : ℝ)
        + (33 / 4 : ℝ) * (u : ℝ) * (v : ℝ) - (69 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2
        - (33 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3 - (3 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4
        - (45 / 4 : ℝ) * (u : ℝ) ^ 2 - (3 / 4 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (231 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (33 / 8 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (3 / 16 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 + (9 / 16 : ℝ) * (u : ℝ) ^ 3
        - (15 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) + (15 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (15 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        + (3 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 + (33 / 32 : ℝ) * (u : ℝ) ^ 4
        - (9 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) - (45 / 16 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (3 / 4 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (3 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (81 / 64 : ℝ) * (u : ℝ) ^ 5
        + (27 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (27 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        - (3 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 256 : ℝ) * (u : ℝ) ^ 6
        - (3 / 64 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) - (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ2]
    ring1
  have hle := trivariate_bernstein_le_of_forall_le (bernsteinCubeGet coeffHQ2)
    (39295 / 768 : ℝ) u v w (forall_of_bernsteinCubeSlices hmax0 hmax1 hmax2 hmax3)
  have hid : hankelThreeCubePoly ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 4,
        bernsteinCubeGet coeffHQ2 i j k *
          bernstein 6 i u * bernstein 4 j v * bernstein 3 k w := by
    rw [sum_bernsteinCube, hs0, hs1, hs2, hs3]
    dsimp [hankelThreeCubePoly]
    rw [hankelThreeEdgeZero_apply, hankelThreeQuadMajorant_apply]
    ring1
  rwa [hid]

private noncomputable def coeffHQ3 : BernsteinCube :=
  { s0 :=
    ⟨⟨505 / 64, 3865 / 256, 11471 / 512, 905 / 32, 3953 / 128⟩,
     ⟨315 / 32, 1037 / 64, 17351 / 768, 14197 / 512, 1923 / 64⟩,
     ⟨185 / 16, 1353 / 80, 42611 / 1920, 16897 / 640, 4531 / 160⟩,
     ⟨25 / 2, 535 / 32, 3321 / 160, 15297 / 640, 405 / 16⟩,
     ⟨237 / 20, 1187 / 80, 2107 / 120, 3133 / 160, 817 / 40⟩,
     ⟨17 / 2, 81 / 8, 23 / 2, 199 / 16, 51 / 4⟩,
     ⟨1, 1, 1, 1, 1⟩⟩,
    s1 :=
    ⟨⟨81 / 16, 6705 / 512, 10911 / 512, 14445 / 512, 4095 / 128⟩,
     ⟨201 / 32, 3465 / 256, 1339 / 64, 13895 / 512, 3917 / 128⟩,
     ⟨293 / 40, 2609 / 192, 114647 / 5760, 48391 / 1920, 6769 / 240⟩,
     ⟨627 / 80, 2067 / 160, 34463 / 1920, 14161 / 640, 1569 / 64⟩,
     ⟨73 / 10, 5281 / 480, 10483 / 720, 1675 / 96, 2291 / 120⟩,
     ⟨5, 113 / 16, 215 / 24, 167 / 16, 45 / 4⟩,
     ⟨0, 0, 0, 0, 0⟩⟩,
    s2 :=
    ⟨⟨867 / 256, 6285 / 512, 11001 / 512, 15135 / 512, 8889 / 256⟩,
     ⟨555 / 128, 9623 / 768, 16145 / 768, 14587 / 512, 12799 / 384⟩,
     ⟨1679 / 320, 1499 / 120, 38339 / 1920, 10193 / 384, 9879 / 320⟩,
     ⟨939 / 160, 381 / 32, 2891 / 160, 3003 / 128, 4329 / 160⟩,
     ⟨463 / 80, 1651 / 160, 297 / 20, 1501 / 80, 1711 / 80⟩,
     ⟨35 / 8, 335 / 48, 19 / 2, 93 / 8, 313 / 24⟩,
     ⟨3 / 4, 3 / 4, 3 / 4, 3 / 4, 3 / 4⟩⟩,
    s3 :=
    ⟨⟨735 / 256, 3237 / 256, 11745 / 512, 8277 / 256, 10005 / 256⟩,
     ⟨515 / 128, 845 / 64, 8797 / 384, 16281 / 512, 153 / 4⟩,
     ⟨343 / 64, 4369 / 320, 14347 / 640, 19491 / 640, 11633 / 320⟩,
     ⟨213 / 32, 2199 / 160, 13553 / 640, 17899 / 640, 10559 / 320⟩,
     ⟨119 / 16, 1033 / 80, 4453 / 240, 473 / 20, 439 / 16⟩,
     ⟨55 / 8, 81 / 8, 107 / 8, 65 / 4, 147 / 8⟩,
     ⟨15 / 4, 15 / 4, 15 / 4, 15 / 4, 15 / 4⟩⟩ }
private lemma le_hQ3 (u v w : I) :
    hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) (w : ℝ) ≤ (10005 / 256 : ℝ) := by
  have hmax0 : bernsteinGridAllLe coeffHQ3.s0 (10005 / 256 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ3]
  have hs0 : bernsteinGridPoly coeffHQ3.s0 (u : ℝ) (v : ℝ) =
      (505 / 64 : ℝ) + (1845 / 64 : ℝ) * (v : ℝ) + (153 / 256 : ℝ) * (v : ℝ) ^ 2
        - (783 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        + (375 / 32 : ℝ) * (u : ℝ) - (651 / 32 : ℝ) * (u : ℝ) * (v : ℝ)
        - (321 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (189 / 32 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (225 / 64 : ℝ) * (u : ℝ) ^ 2
        - (621 / 64 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        - (681 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (261 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (175 / 16 : ℝ) * (u : ℝ) ^ 3
        + (51 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ)
        + (129 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (7 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (249 / 64 : ℝ) * (u : ℝ) ^ 4
        - (69 / 64 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (519 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (21 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (9 / 32 : ℝ) * (u : ℝ) ^ 5
        - (27 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (63 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (3 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 64 : ℝ) * (u : ℝ) ^ 6
        - (3 / 64 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) + (9 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ3]
    ring1
  have hmax1 : bernsteinGridAllLe coeffHQ3.s1 (10005 / 256 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ3]
  have hs1 : bernsteinGridPoly coeffHQ3.s1 (u : ℝ) (v : ℝ) =
      (81 / 16 : ℝ) + (4113 / 128 : ℝ) * (v : ℝ) + (279 / 256 : ℝ) * (v : ℝ) ^ 2
        - (765 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        + (117 / 16 : ℝ) * (u : ℝ) - (1197 / 64 : ℝ) * (u : ℝ) * (v : ℝ)
        - (225 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (147 / 32 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (21 / 8 : ℝ) * (u : ℝ) ^ 2
        - (1621 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        - (739 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (335 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (57 / 8 : ℝ) * (u : ℝ) ^ 3
        + (49 / 32 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ)
        + (81 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (9 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (39 / 16 : ℝ) * (u : ℝ) ^ 4
        - (185 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (449 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (15 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (3 / 16 : ℝ) * (u : ℝ) ^ 5
        - (53 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (63 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (1 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4
        - (3 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (11 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (3 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ3]
    ring1
  have hmax2 : bernsteinGridAllLe coeffHQ3.s2 (10005 / 256 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ3]
  have hs2 : bernsteinGridPoly coeffHQ3.s2 (u : ℝ) (v : ℝ) =
      (867 / 256 : ℝ) + (4551 / 128 : ℝ) * (v : ℝ) + (495 / 256 : ℝ) * (v : ℝ) ^ 2
        - (747 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        + (729 / 128 : ℝ) * (u : ℝ) - (1067 / 64 : ℝ) * (u : ℝ) * (v : ℝ)
        - (111 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (105 / 32 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (147 / 256 : ℝ) * (u : ℝ) ^ 2
        - (1955 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        - (975 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (409 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (321 / 64 : ℝ) * (u : ℝ) ^ 3
        - (9 / 32 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) + (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (1 / 2 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (627 / 256 : ℝ) * (u : ℝ) ^ 4
        - (287 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (465 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (9 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (39 / 128 : ℝ) * (u : ℝ) ^ 5
        - (67 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (81 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        - (1 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (3 / 256 : ℝ) * (u : ℝ) ^ 6
        - (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (15 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ3]
    ring1
  have hmax3 : bernsteinGridAllLe coeffHQ3.s3 (10005 / 256 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ3]
  have hs3 : bernsteinGridPoly coeffHQ3.s3 (u : ℝ) (v : ℝ) =
      (735 / 256 : ℝ) + (1251 / 32 : ℝ) * (v : ℝ) + (801 / 256 : ℝ) * (v : ℝ) ^ 2
        - (729 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        + (885 / 128 : ℝ) * (u : ℝ) - (57 / 4 : ℝ) * (u : ℝ) * (v : ℝ)
        + (21 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (63 / 32 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 + (705 / 256 : ℝ) * (u : ℝ) ^ 2
        - (561 / 32 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        - (1389 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (483 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (285 / 64 : ℝ) * (u : ℝ) ^ 3
        - (9 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) - (69 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        + (1 / 8 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (975 / 256 : ℝ) * (u : ℝ) ^ 4
        - (111 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (567 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (3 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (75 / 128 : ℝ) * (u : ℝ) ^ 5
        - (3 / 2 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (117 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        - (3 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (15 / 256 : ℝ) * (u : ℝ) ^ 6
        - (3 / 32 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (21 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (7 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ3]
    ring1
  have hle := trivariate_bernstein_le_of_forall_le (bernsteinCubeGet coeffHQ3)
    (10005 / 256 : ℝ) u v w (forall_of_bernsteinCubeSlices hmax0 hmax1 hmax2 hmax3)
  have hid : hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) (w : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 4,
        bernsteinCubeGet coeffHQ3 i j k *
          bernstein 6 i u * bernstein 4 j v * bernstein 3 k w := by
    rw [sum_bernsteinCube, hs0, hs1, hs2, hs3]
    dsimp [hankelThreeCubePoly]
    rw [hankelThreeEdgeZero_apply, hankelThreeQuadMajorant_apply]
    ring1
  rwa [hid]

private noncomputable def coeffHQ4 : BernsteinCube :=
  { s0 :=
    ⟨⟨3953 / 128, 2143 / 64, 16799 / 512, 1729 / 64, 223 / 16⟩,
     ⟨1923 / 64, 16571 / 512, 24473 / 768, 1727 / 64, 127 / 8⟩,
     ⟨4531 / 160, 19351 / 640, 11467 / 384, 8313 / 320, 343 / 20⟩,
     ⟨405 / 16, 17103 / 640, 132 / 5, 47 / 2, 341 / 20⟩,
     ⟨817 / 40, 3403 / 160, 314 / 15, 303 / 16, 59 / 4⟩,
     ⟨51 / 4, 209 / 16, 51 / 4, 93 / 8, 19 / 2⟩,
     ⟨1, 1, 1, 1, 1⟩⟩,
    s1 :=
    ⟨⟨4095 / 128, 18315 / 512, 18651 / 512, 16461 / 512, 333 / 16⟩,
     ⟨3917 / 128, 17441 / 512, 4451 / 128, 7973 / 256, 341 / 16⟩,
     ⟨6769 / 240, 19971 / 640, 183779 / 5760, 1161 / 40, 337 / 16⟩,
     ⟨1569 / 64, 17219 / 640, 52811 / 1920, 8123 / 320, 779 / 40⟩,
     ⟨2291 / 120, 9953 / 480, 15217 / 720, 9463 / 480, 317 / 20⟩,
     ⟨45 / 4, 193 / 16, 293 / 24, 183 / 16, 19 / 2⟩,
     ⟨0, 0, 0, 0, 0⟩⟩,
    s2 :=
    ⟨⟨8889 / 256, 20421 / 512, 21573 / 512, 20325 / 512, 7803 / 256⟩,
     ⟨12799 / 384, 58631 / 1536, 31015 / 768, 29465 / 768, 11609 / 384⟩,
     ⟨9879 / 320, 67583 / 1920, 14315 / 384, 34331 / 960, 9307 / 320⟩,
     ⟨4329 / 160, 19617 / 640, 649 / 20, 1257 / 40, 4227 / 160⟩,
     ⟨1711 / 80, 1921 / 80, 507 / 20, 3957 / 160, 343 / 16⟩,
     ⟨313 / 24, 347 / 24, 91 / 6, 713 / 48, 317 / 24⟩,
     ⟨3 / 4, 3 / 4, 3 / 4, 3 / 4, 3 / 4⟩⟩,
    s3 :=
    ⟨⟨10005 / 256, 11733 / 256, 25569 / 512, 6357 / 128, 10995 / 256⟩,
     ⟨153 / 4, 22887 / 512, 9353 / 192, 6229 / 128, 5459 / 128⟩,
     ⟨11633 / 320, 27041 / 640, 29447 / 640, 1479 / 32, 13199 / 320⟩,
     ⟨10559 / 320, 24337 / 640, 26429 / 640, 13339 / 320, 6071 / 160⟩,
     ⟨439 / 16, 1249 / 40, 8089 / 240, 2729 / 80, 2531 / 80⟩,
     ⟨147 / 8, 41 / 2, 175 / 8, 177 / 8, 167 / 8⟩,
     ⟨15 / 4, 15 / 4, 15 / 4, 15 / 4, 15 / 4⟩⟩ }
private lemma le_hQ4 (u v w : I) :
    hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) ≤ (25569 / 512 : ℝ) := by
  have hmax0 : bernsteinGridAllLe coeffHQ4.s0 (25569 / 512 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ4]
  have hs0 : bernsteinGridPoly coeffHQ4.s0 (u : ℝ) (v : ℝ) =
      (3953 / 128 : ℝ) + (333 / 32 : ℝ) * (v : ℝ) - (5031 / 256 : ℝ) * (v : ℝ) ^ 2
        - (945 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        - (321 / 64 : ℝ) * (u : ℝ) - (435 / 64 : ℝ) * (u : ℝ) * (v : ℝ)
        + (2109 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (27 / 4 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (1713 / 128 : ℝ) * (u : ℝ) ^ 2
        - (453 / 64 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (1587 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (495 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (247 / 32 : ℝ) * (u : ℝ) ^ 3
        + (33 / 32 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ)
        - (297 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (43 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (417 / 128 : ℝ) * (u : ℝ) ^ 4
        + (15 / 8 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (159 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (99 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (33 / 64 : ℝ) * (u : ℝ) ^ 5
        + (33 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (117 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (3 / 16 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 128 : ℝ) * (u : ℝ) ^ 6
        + (3 / 64 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (21 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        + (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ4]
    ring1
  have hmax1 : bernsteinGridAllLe coeffHQ4.s1 (25569 / 512 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ4]
  have hs1 : bernsteinGridPoly coeffHQ4.s1 (u : ℝ) (v : ℝ) =
      (4095 / 128 : ℝ) + (1935 / 128 : ℝ) * (v : ℝ) - (4797 / 256 : ℝ) * (v : ℝ) ^ 2
        - (927 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        - (267 / 32 : ℝ) * (u : ℝ) - (243 / 32 : ℝ) * (u : ℝ) * (v : ℝ)
        + (1701 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (87 / 16 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (1933 / 128 : ℝ) * (u : ℝ) ^ 2
        - (1121 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (1973 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (569 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (91 / 16 : ℝ) * (u : ℝ) ^ 3
        - (1 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) - (225 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (33 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (307 / 128 : ℝ) * (u : ℝ) ^ 4
        + (141 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (125 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (93 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (15 / 32 : ℝ) * (u : ℝ) ^ 5
        + (11 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (93 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (1 / 8 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 128 : ℝ) * (u : ℝ) ^ 6
        + (5 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (11 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        + (3 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ4]
    ring1
  have hmax2 : bernsteinGridAllLe coeffHQ4.s2 (25569 / 512 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ4]
  have hs2 : bernsteinGridPoly coeffHQ4.s2 (u : ℝ) (v : ℝ) =
      (8889 / 256 : ℝ) + (2643 / 128 : ℝ) * (v : ℝ) - (4473 / 256 : ℝ) * (v : ℝ) ^ 2
        - (909 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        - (1069 / 128 : ℝ) * (u : ℝ) - (247 / 32 : ℝ) * (u : ℝ) * (v : ℝ)
        + (1311 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (33 / 8 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (4097 / 256 : ℝ) * (u : ℝ) ^ 2
        - (1469 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (2181 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (643 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (371 / 64 : ℝ) * (u : ℝ) ^ 3
        - (9 / 4 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) - (171 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (23 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (793 / 256 : ℝ) * (u : ℝ) ^ 4
        + (73 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (177 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (87 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (93 / 128 : ℝ) * (u : ℝ) ^ 5
        + (7 / 32 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (87 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (1 / 16 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 3
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 256 : ℝ) * (u : ℝ) ^ 6
        + (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ)
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        + (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ4]
    ring1
  have hmax3 : bernsteinGridAllLe coeffHQ4.s3 (25569 / 512 : ℝ) := by
    norm_num [bernsteinGridAllLe_iff, bernsteinRowFiveAllLe_iff, coeffHQ4]
  have hs3 : bernsteinGridPoly coeffHQ4.s3 (u : ℝ) (v : ℝ) =
      (10005 / 256 : ℝ) + 27 * (v : ℝ) - (4059 / 256 : ℝ) * (v : ℝ) ^ 2
        - (891 / 128 : ℝ) * (v : ℝ) ^ 3 - (81 / 256 : ℝ) * (v : ℝ) ^ 4
        - (639 / 128 : ℝ) * (u : ℝ) - (459 / 64 : ℝ) * (u : ℝ) * (v : ℝ)
        + (939 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 2 + (45 / 16 : ℝ) * (u : ℝ) * (v : ℝ) ^ 3
        + (27 / 128 : ℝ) * (u : ℝ) * (v : ℝ) ^ 4 - (4089 / 256 : ℝ) * (u : ℝ) ^ 2
        - (975 / 64 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ)
        + (2211 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 2
        + (717 / 128 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 3
        + (117 / 256 : ℝ) * (u : ℝ) ^ 2 * (v : ℝ) ^ 4 - (505 / 64 : ℝ) * (u : ℝ) ^ 3
        - (159 / 32 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ)
        - (135 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 2
        - (13 / 16 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 3
        - (15 / 64 : ℝ) * (u : ℝ) ^ 3 * (v : ℝ) ^ 4 - (1341 / 256 : ℝ) * (u : ℝ) ^ 4
        + (9 / 32 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ)
        + (315 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 2
        - (81 / 128 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 3
        - (39 / 256 : ℝ) * (u : ℝ) ^ 4 * (v : ℝ) ^ 4 - (159 / 128 : ℝ) * (u : ℝ) ^ 5
        + (9 / 64 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ)
        + (99 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 2
        + (3 / 128 : ℝ) * (u : ℝ) ^ 5 * (v : ℝ) ^ 4 + (1 / 256 : ℝ) * (u : ℝ) ^ 6
        - (3 / 64 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) - (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 2
        - (1 / 128 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 3
        + (3 / 256 : ℝ) * (u : ℝ) ^ 6 * (v : ℝ) ^ 4 := by
    rw [bernsteinGridPoly_apply]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffHQ4]
    ring1
  have hle := trivariate_bernstein_le_of_forall_le (bernsteinCubeGet coeffHQ4)
    (25569 / 512 : ℝ) u v w (forall_of_bernsteinCubeSlices hmax0 hmax1 hmax2 hmax3)
  have hid : hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 4,
        bernsteinCubeGet coeffHQ4 i j k *
          bernstein 6 i u * bernstein 4 j v * bernstein 3 k w := by
    rw [sum_bernsteinCube, hs0, hs1, hs2, hs3]
    dsimp [hankelThreeCubePoly]
    rw [hankelThreeEdgeZero_apply, hankelThreeQuadMajorant_apply]
    ring1
  rwa [hid]

/-- One-shot trivariate Bernstein upper bound $H(p, x, u) \le 1217 / 20$ on $[0, 1]^3$. -/
theorem hankelThreeCubePoly_le_whole (u v w : I) :
    hankelThreeCubePoly (u : ℝ) (v : ℝ) (w : ℝ) ≤ 1217 / 20 :=
  le_hWhole u v w

/-- Whole-domain upper bound $G_2(p, x, t) \le 1217 / 20$ on
$[0, 1] \times [0, 1] \times [0, 1 / 2]$. -/
theorem hankelThreeEdgeZero_le_whole {p x t : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    hankelThreeEdgeZero p x t ≤ 1217 / 20 := by
  let u : I := ⟨p, hp.1, hp.2⟩
  let v : I := ⟨x, hx.1, hx.2⟩
  let w : I := ⟨2 * t, by linarith [ht.1], by linarith [ht.2]⟩
  have h := le_hWhole u v w
  have heq : hankelThreeCubePoly (u : ℝ) (v : ℝ) (w : ℝ) = hankelThreeEdgeZero p x t := by
    dsimp [hankelThreeCubePoly, u, v, w]
    congr 1
    ring
  rwa [heq] at h

/-- Summary of the four trivariate Bernstein bounds on $Q_1, Q_2, Q_3, Q_4 \times [0, 1]$:
`5109 / 128`, `39295 / 768`, `10005 / 256`, and `25569 / 512`. -/
theorem hankelThreeCubePoly_subregion_bounds (u v w : I) :
    hankelThreeCubePoly ((u : ℝ) / 2) ((v : ℝ) / 2) (w : ℝ) ≤ 5109 / 128 ∧
      hankelThreeCubePoly ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) ≤ 39295 / 768 ∧
      hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) (w : ℝ) ≤ 10005 / 256 ∧
      hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) ≤ 25569 / 512 :=
  ⟨le_hQ1 u v w, le_hQ2 u v w, le_hQ3 u v w, le_hQ4 u v w⟩

/-- Refined trivariate Bernstein upper bound $G_2(p, x, t) \le 39295 / 768 < 60$ across
$[0, 1] \times [0, 1] \times [0, 1 / 2]$. -/
theorem hankelThreeEdgeZero_le_refined {p x t : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    hankelThreeEdgeZero p x t ≤ 39295 / 768 := by
  let w : I := ⟨2 * t, by linarith [ht.1], by linarith [ht.2]⟩
  have hw_eq : (w : ℝ) / 2 = t := by
    dsimp [w]
    ring
  by_cases hp2 : p ≤ 1 / 2
  · by_cases hx2 : x ≤ 1 / 2
    · let u : I := ⟨2 * p, by linarith [hp.1], by linarith⟩
      let v : I := ⟨2 * x, by linarith [hx.1], by linarith⟩
      have h := le_hQ1 u v w
      have heq : hankelThreeCubePoly ((u : ℝ) / 2) ((v : ℝ) / 2) (w : ℝ) =
          hankelThreeEdgeZero p x t := by
        dsimp [hankelThreeCubePoly]
        rw [hw_eq]
        have hu_eq : ((u : ℝ) / 2) = p := by
          dsimp [u]
          ring
        have hv_eq : ((v : ℝ) / 2) = x := by
          dsimp [v]
          ring
        rw [hu_eq, hv_eq]
      rw [heq] at h
      linarith
    · push Not at hx2
      let u : I := ⟨2 * p, by linarith [hp.1], by linarith⟩
      let v : I := ⟨2 * x - 1, by linarith, by linarith [hx.2]⟩
      have h := le_hQ2 u v w
      have heq : hankelThreeCubePoly ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) =
          hankelThreeEdgeZero p x t := by
        dsimp [hankelThreeCubePoly]
        rw [hw_eq]
        have hu_eq : ((u : ℝ) / 2) = p := by
          dsimp [u]
          ring
        have hv_eq : ((1 + (v : ℝ)) / 2) = x := by
          dsimp [v]
          ring
        rw [hu_eq, hv_eq]
      rwa [heq] at h
  · push Not at hp2
    by_cases hx2 : x ≤ 1 / 2
    · let u : I := ⟨2 * p - 1, by linarith, by linarith [hp.2]⟩
      let v : I := ⟨2 * x, by linarith [hx.1], by linarith⟩
      have h := le_hQ3 u v w
      have heq : hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) (w : ℝ) =
          hankelThreeEdgeZero p x t := by
        dsimp [hankelThreeCubePoly]
        rw [hw_eq]
        have hu_eq : ((1 + (u : ℝ)) / 2) = p := by
          dsimp [u]
          ring
        have hv_eq : ((v : ℝ) / 2) = x := by
          dsimp [v]
          ring
        rw [hu_eq, hv_eq]
      rw [heq] at h
      linarith
    · push Not at hx2
      let u : I := ⟨2 * p - 1, by linarith, by linarith [hp.2]⟩
      let v : I := ⟨2 * x - 1, by linarith, by linarith [hx.2]⟩
      have h := le_hQ4 u v w
      have heq : hankelThreeCubePoly ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) (w : ℝ) =
          hankelThreeEdgeZero p x t := by
        dsimp [hankelThreeCubePoly]
        rw [hw_eq]
        have hu_eq : ((1 + (u : ℝ)) / 2) = p := by
          dsimp [u]
          ring
        have hv_eq : ((1 + (v : ℝ)) / 2) = x := by
          dsimp [v]
          ring
        rw [hu_eq, hv_eq]
      rw [heq] at h
      linarith

/-- **Master four-variable majorant bound**: $H(p_1, x, y, t) \le 60$ for all
$(p_1, x, y, t) \in [0, 1] \times [0, 1] \times [0, 1] \times [0, 1 / 2]$. -/
theorem hankelThreeMajorant_le_sixty {p₁ x y t : ℝ}
    (hp : p₁ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    hankelThreeMajorant p₁ x y t ≤ 60 := by
  have h1 := hankelThreeMajorant_le_quadMajorant hp.1 hp.2 hx.1 hx.2 hy.2 ht.1
  have habs_y : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have h2 := hankelThreeQuadMajorant_le_max (p := p₁) (x := x) (t := t) habs_y
  have hg1 := hankelThreeEdgeOne_le_sixty hp hx ht
  have hg2 : hankelThreeEdgeZero p₁ x t ≤ 60 := by
    have hr := hankelThreeEdgeZero_le_refined hp hx ht
    linarith
  exact h1.trans (h2.trans (max_le hg1 hg2))

end CubeAndSubregionBounds

end Papers.arxiv_2604_16833
