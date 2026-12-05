module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2606_24693.QuadrilateralCriterion
public import Papers.arxiv_2606_24693.StripeDensity

import Mathlib.Tactic.LinearCombination

/-!
# Applications: Penrose 24, Metallic Mean Wang Tiles, and Exact Stripe Densities

This module applies the quadrilateral non-periodicity criterion and stripe-density uniqueness
results to three main examples:

1. **Penrose encoded into 24 Wang tiles**: we formalize the 10-color alphabet
   `PenroseColor` (with the kernel-method color order `E, F, I, J | A, B, C, D, G, H`),
   the 24 Wang tiles `penroseTile`, their stripe partition `penroseStripedSet`,
   the 3-dimensional and 2-dimensional label encodings `penroseVV` / `penroseHH`
   and `penroseVV2` / `penroseHH2`, their $3 \times 4$ `tileMatrix` projection
   relations, quadrilateral determination for $A = (2, 0), B = (4, 3), C = (-2, -3), D = (-2, 0)$,
   and non-periodicity `hasNoPeriodicTiling_penroseStripedSet`.
2. **Metallic mean Wang tiles**: for every $n \in \mathbb{N}$, we formalize the finite label set
   `metallicLabelSet n`, the computer-chip map `metallicTheta n`, the tile set
   `metallicChipTiles n` and its striped structure `metallicStripedSet n`,
   quadrilateral determination for $A = (1, 1), B = (1 - n, 1), C = (1, 1 - n), D = (-n, -n)$,
   non-squareness of the discriminant $n^2 + 4$ for $n \ge 1$, and non-periodicity
   `hasNoPeriodicTiling_metallicStripedSet`.
3. **Exact stripe densities**: using `hasStripeDensities_of_det_conditions_unique`, we
   prove that every valid tiling of `ammannStripedSet` and `penroseStripedSet`
   has vertical and horizontal stripe density `(Real.goldenRatio)⁻¹`, and every valid tiling of
   `metallicStripedSet n` ($n \ge 1$) has vertical and horizontal stripe density
   `(metallicMean n)⁻¹`.

## Main declarations

* `PenroseColor`, `PenroseColor.kernelOrderEquiv`,
  `penroseVV`, `penroseVV2`, `penroseHH`, `penroseHH2`,
  `penroseTile`, `penroseTile_injective`, `penroseStripedSet`,
  `card_penroseStripedSet_tiles`, `nonempty_part_penroseStripedSet`,
  `determinesQuadWith_penroseStripedSet`, `determinesQuad_penroseStripedSet`,
  `hasNoPeriodicTiling_penroseStripedSet`:
  non-periodicity of the 24 Wang tiles encoding Penrose tilings.
* `metallicLabelSet`, `finite_metallicLabelSet`,
  `metallicTheta`, `metallicChipTiles`, `finite_metallicChipTiles`,
  `metallicStripedSet`, `finite_metallicStripedSet_tiles`,
  `metallicVV3`, `metallicHH3`, `metallicVV2`, `metallicHH2`,
  `nonempty_part_metallicStripedSet`, `determinesQuadWith_metallicStripedSet`,
  `determinesQuad_metallicStripedSet`, `not_isSquare_metallic_discr`,
  `hasNoPeriodicTiling_metallicStripedSet`:
  non-periodicity of the metallic mean Wang tile family $\mathcal{C}_n$ for every $n \ge 1$.
* `metallicMean`, `metallicMean_one_eq_goldenRatio`,
  `metallicMean_sq`, `stripeDensities_ammannStripedSet`,
  `stripeDensities_penroseStripedSet`, `stripeDensities_metallicStripedSet`:
  exact asymptotic stripe densities for Ammann 16, Penrose 24, and metallic mean Wang tiles.

## Source correspondence

* `main.tex`:
  - , :
    `PenroseColor`, `penroseVV`, `penroseVV2`, `penroseHH`,
    `penroseHH2`, `penroseTile`, `penroseTile_injective`,
    `penroseStripedSet`, `stripeTypeOf_penroseTile`,
    `card_penroseStripedSet_tiles`, `nonempty_part_penroseStripedSet`,
    `penroseStripedSet_tileMatrix_eq`, `dropFirstRow_mul_penrose_tileMatrix`,
    `determinesQuadWith_penroseStripedSet`, `determinesQuad_penroseStripedSet`,
    `hasNoPeriodicTiling_penroseStripedSet`.
  - , , ,
    :
    `metallicLabelSet`, `finite_metallicLabelSet`,
    `metallicTheta`, `metallicChipTiles`, `finite_metallicChipTiles`,
    `metallicStripedSet`, `finite_metallicStripedSet_tiles`,
    `metallicVV3`, `metallicHH3`, `metallicVV2`, `metallicHH2`,
    `nonempty_part_metallicStripedSet`, `metallicStripedSet_tileMatrix_eq`,
    `dropFirstRow_mul_metallic_tileMatrix`,
    `determinesQuadWith_metallicStripedSet`,
    `determinesQuad_metallicStripedSet`, `not_isSquare_metallic_discr`,
    `hasNoPeriodicTiling_metallicStripedSet`.
  -  (Ammann 16, Penrose 24, and Metallic Mean rows):
    `metallicMean`, `metallicMean_one_eq_goldenRatio`,
    `metallicMean_sq`, `determinesQuad_ammannStripedSet_table3`,
    `determinesQuad_penroseStripedSet_table3`,
    `determinesQuad_metallicStripedSet_swapped`,
    `stripeDensities_ammannStripedSet`, `stripeDensities_penroseStripedSet`,
    `stripeDensities_metallicStripedSet`.
* `SAGEOUTPUTS/kernel_method_penrose_24.tex`:
  - Color ordering `E, F, I, J | A, B, C, D, G, H`, tile ordering `\tau_0..\tau_{23}`, and
    encodings `(V', H')`: `PenroseColor.kernelOrderEquiv`, `penroseTile`,
    `penroseVV2`, `penroseHH2`.

## Formalization Notes

* In the proof of  (`main.tex` line 2120) and in
   (`main.tex` line 3723), the quadrilateral vertices for
  the metallic mean tile set $\mathcal{C}_n$ are written with $B = (1, 1 - n)$ and
  $C = (1 - n, 1)$, swapping the two values computed immediately prior on lines 2073
  ($\mathcal{T}_\boxbar \mapsto (1, 1 - n)$) and 2093 ($\mathcal{T}_\boxminus \mapsto (1 - n, 1)$)
  under Definition  (`\eqref{eq:fourbulletpoints}`, which
  associates $\mathcal{T}_\boxminus \mapsto B$ and $\mathcal{T}_\boxbar \mapsto C$). With the
  stated encoding maps `metallicVV2` and `metallicHH2`, `metallicStripedSet n` determines
  $A = (1, 1), B = (1 - n, 1), C = (1, 1 - n), D = (-n, -n)$
  (`determinesQuadWith_metallicStripedSet`), while swapping the two coordinates of
  `metallicVV2` and `metallicHH2` yields the swapped quadrilateral
  (`determinesQuad_metallicStripedSet_swapped`). All determinant conditions,
  discriminants $\Delta = n^2 + 4$, and resulting stripe densities are symmetric in $B$ and $C$.
* In  (`main.tex` lines 3667 and 3678), the listed
  quadrilaterals $((0, 1), (-2, 1), (2, 0), (0, -1))$ for Penrose and
  $((0, 1), (1, 1), (-1, 0), (0, -1))$ for Ammann are linearly equivalent transformations of the
  quadrilaterals $((2, 0), (4, 3), (-2, -3), (-2, 0))$ and $((1, 0), (0, 1), (1, -1), (-1, 0))$
  from Section 4.2 and Section 3 (`determinesQuad_penroseStripedSet_table3` and
  `determinesQuad_ammannStripedSet_table3`), yielding the same stripe density
  $\varphi^{-1}$.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Section 4.2: Penrose encoded into 24 Wang tiles -/

/-- The 10 edge colors `A, B, C, D, E, F, G, H, I, J` of the 24-tile Wang encoding of Penrose
tilings. -/
inductive PenroseColor
  | A
  | B
  | C
  | D
  | E
  | F
  | G
  | H
  | I
  | J
  deriving DecidableEq, Repr, Inhabited

namespace PenroseColor

/-- Equivalence ordering `PenroseColor` as `E, F, I, J, A, B, C, D, G, H` in `Fin 10`, placing
the unstriped colors `{E, F, I, J}` at indices `0..3` and the striped colors `{A, B, C, D, G, H}`
at indices `4..9`. -/
def kernelOrderEquiv : PenroseColor ≃ Fin 10 where
  toFun
    | .E => 0
    | .F => 1
    | .I => 2
    | .J => 3
    | .A => 4
    | .B => 5
    | .C => 6
    | .D => 7
    | .G => 8
    | .H => 9
  invFun
    | ⟨0, _⟩ => .E
    | ⟨1, _⟩ => .F
    | ⟨2, _⟩ => .I
    | ⟨3, _⟩ => .J
    | ⟨4, _⟩ => .A
    | ⟨5, _⟩ => .B
    | ⟨6, _⟩ => .C
    | ⟨7, _⟩ => .D
    | ⟨8, _⟩ => .G
    | ⟨9, _⟩ => .H
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical `Fintype` instance on `PenroseColor` induced by `PenroseColor.kernelOrderEquiv`. -/
instance instFintype : Fintype PenroseColor :=
  Fintype.ofEquiv (Fin 10) kernelOrderEquiv.symm

theorem kernelOrderEquiv_def (c : PenroseColor) :
    kernelOrderEquiv c = match c with
      | .E => 0 | .F => 1 | .I => 2 | .J => 3 | .A => 4
      | .B => 5 | .C => 6 | .D => 7 | .G => 8 | .H => 9 := rfl

@[simp, grind =] theorem kernelOrderEquiv_E : kernelOrderEquiv .E = 0 := rfl
@[simp, grind =] theorem kernelOrderEquiv_F : kernelOrderEquiv .F = 1 := rfl
@[simp, grind =] theorem kernelOrderEquiv_I : kernelOrderEquiv .I = 2 := rfl
@[simp, grind =] theorem kernelOrderEquiv_J : kernelOrderEquiv .J = 3 := rfl
@[simp, grind =] theorem kernelOrderEquiv_A : kernelOrderEquiv .A = 4 := rfl
@[simp, grind =] theorem kernelOrderEquiv_B : kernelOrderEquiv .B = 5 := rfl
@[simp, grind =] theorem kernelOrderEquiv_C : kernelOrderEquiv .C = 6 := rfl
@[simp, grind =] theorem kernelOrderEquiv_D : kernelOrderEquiv .D = 7 := rfl
@[simp, grind =] theorem kernelOrderEquiv_G : kernelOrderEquiv .G = 8 := rfl
@[simp, grind =] theorem kernelOrderEquiv_H : kernelOrderEquiv .H = 9 := rfl

@[simp, grind =] theorem kernelOrderEquiv_symm_zero : kernelOrderEquiv.symm 0 = .E := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_one : kernelOrderEquiv.symm 1 = .F := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_two : kernelOrderEquiv.symm 2 = .I := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_three : kernelOrderEquiv.symm 3 = .J := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_four : kernelOrderEquiv.symm 4 = .A := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_five : kernelOrderEquiv.symm 5 = .B := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_six : kernelOrderEquiv.symm 6 = .C := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_seven : kernelOrderEquiv.symm 7 = .D := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_eight : kernelOrderEquiv.symm 8 = .G := rfl
@[simp, grind =] theorem kernelOrderEquiv_symm_nine : kernelOrderEquiv.symm 9 = .H := rfl

@[simp] theorem card : Fintype.card PenroseColor = 10 :=
  (Fintype.card_congr kernelOrderEquiv).trans (Fintype.card_fin 10)

end PenroseColor

/-- Three-dimensional East/West edge vector encoding `PenroseColor → Fin 3 → ℝ` for the 24
Penrose Wang tiles. -/
def penroseVV : PenroseColor → Fin 3 → ℝ
  | .A => ![1, 3, 1]
  | .B => ![1, 3, 2]
  | .C => ![1, 0, 0]
  | .D => ![1, 6, 3]
  | .E => ![0, 3, 2]
  | .F => ![0, 1, 1]
  | .G => ![1, 4, 2]
  | .H => ![1, 2, 1]
  | .I => ![0, 0, 0]
  | .J => ![0, 4, 3]

theorem penroseVV_def (c : PenroseColor) :
    penroseVV c = match c with
      | .A => ![1, 3, 1] | .B => ![1, 3, 2] | .C => ![1, 0, 0] | .D => ![1, 6, 3]
      | .E => ![0, 3, 2] | .F => ![0, 1, 1] | .G => ![1, 4, 2] | .H => ![1, 2, 1]
      | .I => ![0, 0, 0] | .J => ![0, 4, 3] := rfl

@[simp, grind =] theorem penroseVV_A : penroseVV .A = ![1, 3, 1] := rfl
@[simp, grind =] theorem penroseVV_B : penroseVV .B = ![1, 3, 2] := rfl
@[simp, grind =] theorem penroseVV_C : penroseVV .C = ![1, 0, 0] := rfl
@[simp, grind =] theorem penroseVV_D : penroseVV .D = ![1, 6, 3] := rfl
@[simp, grind =] theorem penroseVV_E : penroseVV .E = ![0, 3, 2] := rfl
@[simp, grind =] theorem penroseVV_F : penroseVV .F = ![0, 1, 1] := rfl
@[simp, grind =] theorem penroseVV_G : penroseVV .G = ![1, 4, 2] := rfl
@[simp, grind =] theorem penroseVV_H : penroseVV .H = ![1, 2, 1] := rfl
@[simp, grind =] theorem penroseVV_I : penroseVV .I = ![0, 0, 0] := rfl
@[simp, grind =] theorem penroseVV_J : penroseVV .J = ![0, 4, 3] := rfl

/-- Planar East/West edge vector encoding `PenroseColor → ℝ × ℝ` given by the last two
coordinates of `penroseVV`. -/
def penroseVV2 (c : PenroseColor) : ℝ × ℝ :=
  (penroseVV c 1, penroseVV c 2)

theorem penroseVV2_def (c : PenroseColor) :
    penroseVV2 c = (penroseVV c 1, penroseVV c 2) := rfl

@[simp, grind =] theorem penroseVV2_A : penroseVV2 .A = (3, 1) := rfl
@[simp, grind =] theorem penroseVV2_B : penroseVV2 .B = (3, 2) := rfl
@[simp, grind =] theorem penroseVV2_C : penroseVV2 .C = (0, 0) := rfl
@[simp, grind =] theorem penroseVV2_D : penroseVV2 .D = (6, 3) := rfl
@[simp, grind =] theorem penroseVV2_E : penroseVV2 .E = (3, 2) := rfl
@[simp, grind =] theorem penroseVV2_F : penroseVV2 .F = (1, 1) := rfl
@[simp, grind =] theorem penroseVV2_G : penroseVV2 .G = (4, 2) := rfl
@[simp, grind =] theorem penroseVV2_H : penroseVV2 .H = (2, 1) := rfl
@[simp, grind =] theorem penroseVV2_I : penroseVV2 .I = (0, 0) := rfl
@[simp, grind =] theorem penroseVV2_J : penroseVV2 .J = (4, 3) := rfl

/-- Three-dimensional North/South edge vector encoding `PenroseColor → Fin 3 → ℝ` for the 24
Penrose Wang tiles. -/
def penroseHH : PenroseColor → Fin 3 → ℝ
  | .A => ![1, 2, 2]
  | .B => ![1, 0, 1]
  | .C => ![1, 1, 3]
  | .D => ![1, 1, 0]
  | .E => ![0, 1, 1]
  | .F => ![0, 1, 2]
  | .G => ![1, 1, 1]
  | .H => ![1, 1, 2]
  | .I => ![0, 2, 3]
  | .J => ![0, 0, 0]

theorem penroseHH_def (c : PenroseColor) :
    penroseHH c = match c with
      | .A => ![1, 2, 2] | .B => ![1, 0, 1] | .C => ![1, 1, 3] | .D => ![1, 1, 0]
      | .E => ![0, 1, 1] | .F => ![0, 1, 2] | .G => ![1, 1, 1] | .H => ![1, 1, 2]
      | .I => ![0, 2, 3] | .J => ![0, 0, 0] := rfl

@[simp, grind =] theorem penroseHH_A : penroseHH .A = ![1, 2, 2] := rfl
@[simp, grind =] theorem penroseHH_B : penroseHH .B = ![1, 0, 1] := rfl
@[simp, grind =] theorem penroseHH_C : penroseHH .C = ![1, 1, 3] := rfl
@[simp, grind =] theorem penroseHH_D : penroseHH .D = ![1, 1, 0] := rfl
@[simp, grind =] theorem penroseHH_E : penroseHH .E = ![0, 1, 1] := rfl
@[simp, grind =] theorem penroseHH_F : penroseHH .F = ![0, 1, 2] := rfl
@[simp, grind =] theorem penroseHH_G : penroseHH .G = ![1, 1, 1] := rfl
@[simp, grind =] theorem penroseHH_H : penroseHH .H = ![1, 1, 2] := rfl
@[simp, grind =] theorem penroseHH_I : penroseHH .I = ![0, 2, 3] := rfl
@[simp, grind =] theorem penroseHH_J : penroseHH .J = ![0, 0, 0] := rfl

/-- Planar North/South edge vector encoding `PenroseColor → ℝ × ℝ` given by the last two
coordinates of `penroseHH`. -/
def penroseHH2 (c : PenroseColor) : ℝ × ℝ :=
  (penroseHH c 1, penroseHH c 2)

theorem penroseHH2_def (c : PenroseColor) :
    penroseHH2 c = (penroseHH c 1, penroseHH c 2) := rfl

@[simp, grind =] theorem penroseHH2_A : penroseHH2 .A = (2, 2) := rfl
@[simp, grind =] theorem penroseHH2_B : penroseHH2 .B = (0, 1) := rfl
@[simp, grind =] theorem penroseHH2_C : penroseHH2 .C = (1, 3) := rfl
@[simp, grind =] theorem penroseHH2_D : penroseHH2 .D = (1, 0) := rfl
@[simp, grind =] theorem penroseHH2_E : penroseHH2 .E = (1, 1) := rfl
@[simp, grind =] theorem penroseHH2_F : penroseHH2 .F = (1, 2) := rfl
@[simp, grind =] theorem penroseHH2_G : penroseHH2 .G = (1, 1) := rfl
@[simp, grind =] theorem penroseHH2_H : penroseHH2 .H = (1, 2) := rfl
@[simp, grind =] theorem penroseHH2_I : penroseHH2 .I = (2, 3) := rfl
@[simp, grind =] theorem penroseHH2_J : penroseHH2 .J = (0, 0) := rfl

/-- The 24 Wang tiles encoding Penrose tilings, indexed in canonical order `0..23`. -/
def penroseTile : Fin 24 → WangTile PenroseColor PenroseColor
  | ⟨0, _⟩ => ⟨.A, .A, .D, .D⟩
  | ⟨1, _⟩ => ⟨.C, .C, .B, .B⟩
  | ⟨2, _⟩ => ⟨.E, .E, .I, .I⟩
  | ⟨3, _⟩ => ⟨.J, .J, .F, .F⟩
  | ⟨4, _⟩ => ⟨.C, .C, .H, .H⟩
  | ⟨5, _⟩ => ⟨.G, .G, .D, .D⟩
  | ⟨6, _⟩ => ⟨.H, .H, .A, .A⟩
  | ⟨7, _⟩ => ⟨.B, .B, .G, .G⟩
  | ⟨8, _⟩ => ⟨.F, .G, .E, .C⟩
  | ⟨9, _⟩ => ⟨.F, .D, .E, .H⟩
  | ⟨10, _⟩ => ⟨.G, .F, .C, .E⟩
  | ⟨11, _⟩ => ⟨.D, .F, .H, .E⟩
  | ⟨12, _⟩ => ⟨.B, .I, .C, .F⟩
  | ⟨13, _⟩ => ⟨.D, .E, .A, .J⟩
  | ⟨14, _⟩ => ⟨.I, .B, .F, .C⟩
  | ⟨15, _⟩ => ⟨.E, .D, .J, .A⟩
  | ⟨16, _⟩ => ⟨.H, .C, .B, .A⟩
  | ⟨17, _⟩ => ⟨.C, .H, .A, .B⟩
  | ⟨18, _⟩ => ⟨.B, .A, .D, .G⟩
  | ⟨19, _⟩ => ⟨.A, .B, .G, .D⟩
  | ⟨20, _⟩ => ⟨.D, .F, .B, .J⟩
  | ⟨21, _⟩ => ⟨.A, .I, .C, .E⟩
  | ⟨22, _⟩ => ⟨.F, .D, .J, .B⟩
  | ⟨23, _⟩ => ⟨.I, .A, .E, .C⟩
  | ⟨_ + 24, h⟩ => absurd h (by omega)

theorem penroseTile_def :
    penroseTile =
      ![⟨.A, .A, .D, .D⟩, ⟨.C, .C, .B, .B⟩, ⟨.E, .E, .I, .I⟩, ⟨.J, .J, .F, .F⟩,
        ⟨.C, .C, .H, .H⟩, ⟨.G, .G, .D, .D⟩, ⟨.H, .H, .A, .A⟩, ⟨.B, .B, .G, .G⟩,
        ⟨.F, .G, .E, .C⟩, ⟨.F, .D, .E, .H⟩, ⟨.G, .F, .C, .E⟩, ⟨.D, .F, .H, .E⟩,
        ⟨.B, .I, .C, .F⟩, ⟨.D, .E, .A, .J⟩, ⟨.I, .B, .F, .C⟩, ⟨.E, .D, .J, .A⟩,
        ⟨.H, .C, .B, .A⟩, ⟨.C, .H, .A, .B⟩, ⟨.B, .A, .D, .G⟩, ⟨.A, .B, .G, .D⟩,
        ⟨.D, .F, .B, .J⟩, ⟨.A, .I, .C, .E⟩, ⟨.F, .D, .J, .B⟩, ⟨.I, .A, .E, .C⟩] := by
  funext i
  fin_cases i <;> rfl

@[simp, grind =] theorem penroseTile_0 : penroseTile 0 = ⟨.A, .A, .D, .D⟩ := rfl
@[simp, grind =] theorem penroseTile_1 : penroseTile 1 = ⟨.C, .C, .B, .B⟩ := rfl
@[simp, grind =] theorem penroseTile_2 : penroseTile 2 = ⟨.E, .E, .I, .I⟩ := rfl
@[simp, grind =] theorem penroseTile_3 : penroseTile 3 = ⟨.J, .J, .F, .F⟩ := rfl
@[simp, grind =] theorem penroseTile_4 : penroseTile 4 = ⟨.C, .C, .H, .H⟩ := rfl
@[simp, grind =] theorem penroseTile_5 : penroseTile 5 = ⟨.G, .G, .D, .D⟩ := rfl
@[simp, grind =] theorem penroseTile_6 : penroseTile 6 = ⟨.H, .H, .A, .A⟩ := rfl
@[simp, grind =] theorem penroseTile_7 : penroseTile 7 = ⟨.B, .B, .G, .G⟩ := rfl
@[simp, grind =] theorem penroseTile_8 : penroseTile 8 = ⟨.F, .G, .E, .C⟩ := rfl
@[simp, grind =] theorem penroseTile_9 : penroseTile 9 = ⟨.F, .D, .E, .H⟩ := rfl
@[simp, grind =] theorem penroseTile_10 : penroseTile 10 = ⟨.G, .F, .C, .E⟩ := rfl
@[simp, grind =] theorem penroseTile_11 : penroseTile 11 = ⟨.D, .F, .H, .E⟩ := rfl
@[simp, grind =] theorem penroseTile_12 : penroseTile 12 = ⟨.B, .I, .C, .F⟩ := rfl
@[simp, grind =] theorem penroseTile_13 : penroseTile 13 = ⟨.D, .E, .A, .J⟩ := rfl
@[simp, grind =] theorem penroseTile_14 : penroseTile 14 = ⟨.I, .B, .F, .C⟩ := rfl
@[simp, grind =] theorem penroseTile_15 : penroseTile 15 = ⟨.E, .D, .J, .A⟩ := rfl
@[simp, grind =] theorem penroseTile_16 : penroseTile 16 = ⟨.H, .C, .B, .A⟩ := rfl
@[simp, grind =] theorem penroseTile_17 : penroseTile 17 = ⟨.C, .H, .A, .B⟩ := rfl
@[simp, grind =] theorem penroseTile_18 : penroseTile 18 = ⟨.B, .A, .D, .G⟩ := rfl
@[simp, grind =] theorem penroseTile_19 : penroseTile 19 = ⟨.A, .B, .G, .D⟩ := rfl
@[simp, grind =] theorem penroseTile_20 : penroseTile 20 = ⟨.D, .F, .B, .J⟩ := rfl
@[simp, grind =] theorem penroseTile_21 : penroseTile 21 = ⟨.A, .I, .C, .E⟩ := rfl
@[simp, grind =] theorem penroseTile_22 : penroseTile 22 = ⟨.F, .D, .J, .B⟩ := rfl
@[simp, grind =] theorem penroseTile_23 : penroseTile 23 = ⟨.I, .A, .E, .C⟩ := rfl

private def penroseTileInv : WangTile PenroseColor PenroseColor → Fin 24
  | ⟨.A, .A, .D, .D⟩ => 0
  | ⟨.C, .C, .B, .B⟩ => 1
  | ⟨.E, .E, .I, .I⟩ => 2
  | ⟨.J, .J, .F, .F⟩ => 3
  | ⟨.C, .C, .H, .H⟩ => 4
  | ⟨.G, .G, .D, .D⟩ => 5
  | ⟨.H, .H, .A, .A⟩ => 6
  | ⟨.B, .B, .G, .G⟩ => 7
  | ⟨.F, .G, .E, .C⟩ => 8
  | ⟨.F, .D, .E, .H⟩ => 9
  | ⟨.G, .F, .C, .E⟩ => 10
  | ⟨.D, .F, .H, .E⟩ => 11
  | ⟨.B, .I, .C, .F⟩ => 12
  | ⟨.D, .E, .A, .J⟩ => 13
  | ⟨.I, .B, .F, .C⟩ => 14
  | ⟨.E, .D, .J, .A⟩ => 15
  | ⟨.H, .C, .B, .A⟩ => 16
  | ⟨.C, .H, .A, .B⟩ => 17
  | ⟨.B, .A, .D, .G⟩ => 18
  | ⟨.A, .B, .G, .D⟩ => 19
  | ⟨.D, .F, .B, .J⟩ => 20
  | ⟨.A, .I, .C, .E⟩ => 21
  | ⟨.F, .D, .J, .B⟩ => 22
  | ⟨.I, .A, .E, .C⟩ => 23
  | _ => 0

/-- The 24 Penrose Wang tiles `penroseTile 0, ..., penroseTile 23` are pairwise distinct. -/
theorem penroseTile_injective : Function.Injective penroseTile := fun i j hij ↦ by
  have hi : penroseTileInv (penroseTile i) = i := by fin_cases i <;> rfl
  have hj : penroseTileInv (penroseTile j) = j := by fin_cases j <;> rfl
  rw [← hi, ← hj, hij]

/-- The 24-tile Penrose Wang set equipped with horizontal and vertical stripe color set
`{.A, .B, .C, .D, .G, .H}` (and unstriped color set `{.E, .F, .I, .J}`). -/
def penroseStripedSet : StripedWangSet PenroseColor PenroseColor :=
  StripedWangSet.ofSets (Set.range penroseTile)
    {.A, .B, .C, .D, .G, .H} {.A, .B, .C, .D, .G, .H}
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)
    (by rintro _ ⟨i, rfl⟩; fin_cases i <;> decide)

theorem penroseStripedSet_def :
    penroseStripedSet.tiles = Set.range penroseTile ∧
      penroseStripedSet.hZeros = ({.A, .B, .C, .D, .G, .H} : Set PenroseColor)ᶜ ∧
      penroseStripedSet.hOnes = {.A, .B, .C, .D, .G, .H} ∧
      penroseStripedSet.vZeros = ({.A, .B, .C, .D, .G, .H} : Set PenroseColor)ᶜ ∧
      penroseStripedSet.vOnes = {.A, .B, .C, .D, .G, .H} :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem penroseStripedSet_tiles :
    penroseStripedSet.tiles = Set.range penroseTile := rfl

@[simp, grind =] theorem penroseStripedSet_hZeros :
    penroseStripedSet.hZeros = ({.A, .B, .C, .D, .G, .H} : Set PenroseColor)ᶜ := rfl

@[simp, grind =] theorem penroseStripedSet_hOnes :
    penroseStripedSet.hOnes = {.A, .B, .C, .D, .G, .H} := rfl

@[simp, grind =] theorem penroseStripedSet_vZeros :
    penroseStripedSet.vZeros = ({.A, .B, .C, .D, .G, .H} : Set PenroseColor)ᶜ := rfl

@[simp, grind =] theorem penroseStripedSet_vOnes :
    penroseStripedSet.vOnes = {.A, .B, .C, .D, .G, .H} := rfl

/-- Stripe-type classification of each of the 24 Penrose Wang tiles `penroseTile i`. -/
@[simp, grind =] theorem stripeTypeOf_penroseTile (i : Fin 24) :
    penroseStripedSet.stripeTypeOf (penroseTile i) =
      if i.1 = 2 ∨ i.1 = 3 then .square
      else if i.1 ∈ ({10, 11, 12, 13, 20, 21} : Finset ℕ) then .boxminus
      else if i.1 ∈ ({8, 9, 14, 15, 22, 23} : Finset ℕ) then .boxbar
      else .boxplus := by
  classical
  fin_cases i <;> simp [penroseStripedSet.stripeTypeOf_def]

/-- `penroseStripedSet.tiles` has cardinality `24`. -/
theorem card_penroseStripedSet_tiles : Nat.card ↥penroseStripedSet.tiles = 24 := by
  rw [penroseStripedSet_tiles]
  exact (Nat.card_congr (Equiv.ofInjective penroseTile penroseTile_injective).symm).trans
    (Nat.card_fin 24)

/-- Every stripe part `penroseStripedSet.part s` (`square`, `boxminus`, `boxbar`, `boxplus`) of the
24-tile Penrose set is nonempty. -/
theorem nonempty_part_penroseStripedSet (s : StripeType) :
    (penroseStripedSet.part s).Nonempty := by
  cases s
  · refine ⟨penroseTile 2, ?_⟩
    rw [penroseStripedSet.mem_part_iff_stripeTypeOf ⟨2, rfl⟩, stripeTypeOf_penroseTile]
    rfl
  · refine ⟨penroseTile 10, ?_⟩
    rw [penroseStripedSet.mem_part_iff_stripeTypeOf ⟨10, rfl⟩, stripeTypeOf_penroseTile]
    rfl
  · refine ⟨penroseTile 8, ?_⟩
    rw [penroseStripedSet.mem_part_iff_stripeTypeOf ⟨8, rfl⟩, stripeTypeOf_penroseTile]
    rfl
  · refine ⟨penroseTile 0, ?_⟩
    rw [penroseStripedSet.mem_part_iff_stripeTypeOf ⟨0, rfl⟩, stripeTypeOf_penroseTile]
    rfl

private lemma penroseVV_zero_eq_indicator (c : PenroseColor) :
    penroseVV c 0 = penroseStripedSet.hOnes.indicator 1 c := by
  classical
  cases c <;> simp

private lemma penroseHH_zero_eq_indicator (c : PenroseColor) :
    penroseHH c 0 = penroseStripedSet.vOnes.indicator 1 c := by
  classical
  cases c <;> simp

/-- The $3 \times 4$ tile matrix `penroseStripedSet.tileMatrix` with the last two coordinates of
`penroseVV` and `penroseHH` equals the matrix whose columns are `penroseVV t.east`,
`penroseHH t.north`, `penroseVV t.west`, and `penroseHH t.south`. -/
theorem penroseStripedSet_tileMatrix_eq (t : WangTile PenroseColor PenroseColor) :
    penroseStripedSet.tileMatrix (fun c j ↦ penroseVV c j.succ)
        (fun c j ↦ penroseHH c j.succ) t =
      Matrix.of fun r ↦
        ![penroseVV t.east r, penroseHH t.north r, penroseVV t.west r, penroseHH t.south r] := by
  ext r c
  rw [penroseStripedSet.tileMatrix_def]
  refine Fin.cases ?_ (fun j ↦ ?_) r <;> fin_cases c <;>
    simp [penroseVV_zero_eq_indicator, penroseHH_zero_eq_indicator]

/-- The 24-tile Penrose Wang set determines the quadrilateral
`A = (2, 0), B = (4, 3), C = (-2, -3), D = (-2, 0)` via `penroseVV2` and `penroseHH2`. -/
theorem determinesQuadWith_penroseStripedSet :
    penroseStripedSet.DeterminesQuadWith penroseVV2 penroseHH2
      (2, 0) (4, 3) (-2, -3) (-2, 0) := by
  intro s t ht
  have hmem : t ∈ penroseStripedSet.tiles := penroseStripedSet.part_subset_tiles s ht
  have hs : penroseStripedSet.stripeTypeOf t = s :=
    (penroseStripedSet.mem_part_iff_stripeTypeOf hmem s).mp ht
  rw [← hs]
  rcases hmem with ⟨i, rfl⟩
  fin_cases i <;>
    (simp only [stripeTypeOf_penroseTile]; ext <;> norm_num)

/-- Matrix-product verification: for every Penrose tile `penroseTile i`, multiplying
`dropFirstRow 2 * M_i` by `(1, 1, -1, -1)^T` yields the corresponding vertex of
`A = (2, 0), B = (4, 3), C = (-2, -3), D = (-2, 0)`. -/
theorem dropFirstRow_mul_penrose_tileMatrix (i : Fin 24) :
    (dropFirstRow 2 *
        penroseStripedSet.tileMatrix (fun c j ↦ penroseVV c j.succ)
          (fun c j ↦ penroseHH c j.succ) (penroseTile i)).mulVec edgeSignVec =
      ![(quadVertex ((2 : ℝ), (0 : ℝ)) (4, 3) (-2, -3) (-2, 0)
            (penroseStripedSet.stripeTypeOf (penroseTile i))).1,
        (quadVertex ((2 : ℝ), (0 : ℝ)) (4, 3) (-2, -3) (-2, 0)
            (penroseStripedSet.stripeTypeOf (penroseTile i))).2] := by
  have hvv : (fun c : PenroseColor ↦ ![(penroseVV2 c).1, (penroseVV2 c).2]) =
      fun c j ↦ penroseVV c j.succ := by
    ext c j
    fin_cases j <;> simp [penroseVV2_def]
  have hhh : (fun c : PenroseColor ↦ ![(penroseHH2 c).1, (penroseHH2 c).2]) =
      fun c j ↦ penroseHH c j.succ := by
    ext c j
    fin_cases j <;> simp [penroseHH2_def]
  rw [← hvv, ← hhh, penroseStripedSet.dropFirstRow_two_mul_tileMatrix_mulVec_edgeSignVec,
    determinesQuadWith_penroseStripedSet.eq_quadVertex_stripeTypeOf ⟨i, rfl⟩]

/-- The 24-tile Penrose Wang set determines the quadrilateral
`A = (2, 0), B = (4, 3), C = (-2, -3), D = (-2, 0)`. -/
theorem determinesQuad_penroseStripedSet :
    penroseStripedSet.DeterminesQuad (2, 0) (4, 3) (-2, -3) (-2, 0) :=
  ⟨penroseVV2, penroseHH2, determinesQuadWith_penroseStripedSet⟩

private lemma not_isSquare_twenty_int : ¬ IsSquare (20 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r (-5) with hle | hgt
  · nlinarith
  · rcases le_or_gt r 4 with hle2 | hgt2
    · interval_cases r <;> norm_num at hr
    · nlinarith

/-- The 24-tile Wang encoding of Penrose tilings admits no periodic valid tiling of `ℤ × ℤ`. -/
theorem hasNoPeriodicTiling_penroseStripedSet :
    WangSet.HasNoPeriodicTiling penroseStripedSet.tiles := by
  refine hasNoPeriodicTiling_of_determinesQuad_finite penroseStripedSet
    (A := (2, 0)) (B := (4, 3)) (C := (-2, -3)) (D := (-2, 0))
    ?_ (by decide) (by decide) (by decide) (Or.inl ⟨by decide, ?_⟩)
  · simpa [intPoint_def] using determinesQuad_penroseStripedSet
  · simpa using not_isSquare_twenty_int

/-! ### Section 4.3: Metallic mean Wang tiles -/

/-- The finite label set
$V_n = \{(v_0, v_1, v_2) \in \mathbb{Z}^3 \mid 0 \le v_0 \le v_1 \le 1,\ v_1 \le v_2 \le n + 1\}$
for the $n$-th metallic mean Wang tile set. Every coordinate is nonnegative. -/
def metallicLabelSet (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | 0 ≤ v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ 1 ∧ v.2.1 ≤ v.2.2 ∧ v.2.2 ≤ (n : ℤ) + 1}

theorem metallicLabelSet_def (n : ℕ) :
    metallicLabelSet n =
      {v | 0 ≤ v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ 1 ∧ v.2.1 ≤ v.2.2 ∧ v.2.2 ≤ (n : ℤ) + 1} := rfl

@[simp, grind =] theorem mem_metallicLabelSet_iff {n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ metallicLabelSet n ↔
      0 ≤ v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ 1 ∧ v.2.1 ≤ v.2.2 ∧ v.2.2 ≤ (n : ℤ) + 1 := Iff.rfl

/-- `metallicLabelSet n` is finite for every `n : ℕ`. -/
theorem finite_metallicLabelSet (n : ℕ) : (metallicLabelSet n).Finite := by
  have hsub : metallicLabelSet n ⊆
      Set.Icc (0 : ℤ) 1 ×ˢ (Set.Icc (0 : ℤ) 1 ×ˢ Set.Icc (0 : ℤ) ((n : ℤ) + 1)) := by
    intro v hv
    rw [mem_metallicLabelSet_iff] at hv
    refine ⟨⟨hv.1, by omega⟩, ⟨⟨by omega, hv.2.2.1⟩, ⟨by omega, hv.2.2.2.2⟩⟩⟩
  exact ((Set.finite_Icc (0 : ℤ) 1).prod
    ((Set.finite_Icc (0 : ℤ) 1).prod (Set.finite_Icc (0 : ℤ) ((n : ℤ) + 1)))).subset hsub

/-- `↥(metallicLabelSet n)` is finite for every `n : ℕ`. -/
instance instFiniteMetallicLabelSet (n : ℕ) : Finite ↥(metallicLabelSet n) :=
  (finite_metallicLabelSet n).to_subtype

/-- `metallicLabelSet n` is nonempty, containing `(0, 0, 0)`. -/
theorem nonempty_metallicLabelSet (n : ℕ) : (metallicLabelSet n).Nonempty :=
  ⟨(0, 0, 0), by simp; omega⟩

/-- Default label `(0, 0, 0)` in `↥(metallicLabelSet n)`. -/
instance instInhabitedMetallicLabelSet (n : ℕ) : Inhabited ↥(metallicLabelSet n) :=
  ⟨⟨(0, 0, 0), by simp; omega⟩⟩

/-- Computer-chip transition map $\theta_n : \mathbb{Z}^3 \times \mathbb{Z}^3 \to \mathbb{Z}^3$
defining the East/North edge colors of the metallic mean Wang tiles. -/
def metallicTheta (n : ℕ) (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.1, if u.1 = 0 then v.2.2 - (n : ℤ) else 1, if v.1 = 0 then v.2.1 + u.1 else u.2.2 + 1)

theorem metallicTheta_def (n : ℕ) (u v : ℤ × ℤ × ℤ) :
    metallicTheta n u v =
      (u.1, if u.1 = 0 then v.2.2 - (n : ℤ) else 1,
        if v.1 = 0 then v.2.1 + u.1 else u.2.2 + 1) := rfl

@[simp, grind =] theorem metallicTheta_fst (n : ℕ) (u v : ℤ × ℤ × ℤ) :
    (metallicTheta n u v).1 = u.1 := rfl

@[simp, grind =] theorem metallicTheta_snd_fst (n : ℕ) (u v : ℤ × ℤ × ℤ) :
    (metallicTheta n u v).2.1 = if u.1 = 0 then v.2.2 - (n : ℤ) else 1 := rfl

@[simp, grind =] theorem metallicTheta_snd_snd (n : ℕ) (u v : ℤ × ℤ × ℤ) :
    (metallicTheta n u v).2.2 = if v.1 = 0 then v.2.1 + u.1 else u.2.2 + 1 := rfl

/-- The metallic mean Wang tile set $\mathcal{C}_n$ of all computer-chip tiles
$\langle \theta_n(u, v), \theta_n(v, u), u, v \rangle$ with $u, v, \theta_n(u, v),
\theta_n(v, u) \in V_n$. -/
def metallicChipTiles (n : ℕ) :
    Set (WangTile ↥(metallicLabelSet n) ↥(metallicLabelSet n)) :=
  {t | ∃ u v : ↥(metallicLabelSet n),
    ∃ (hu : metallicTheta n u.1 v.1 ∈ metallicLabelSet n)
      (hv : metallicTheta n v.1 u.1 ∈ metallicLabelSet n),
    t = ⟨⟨metallicTheta n u.1 v.1, hu⟩, ⟨metallicTheta n v.1 u.1, hv⟩, u, v⟩}

theorem metallicChipTiles_def (n : ℕ) :
    metallicChipTiles n =
      {t | ∃ u v : ↥(metallicLabelSet n),
        ∃ (hu : metallicTheta n u.1 v.1 ∈ metallicLabelSet n)
          (hv : metallicTheta n v.1 u.1 ∈ metallicLabelSet n),
        t = ⟨⟨metallicTheta n u.1 v.1, hu⟩, ⟨metallicTheta n v.1 u.1, hv⟩, u, v⟩} := rfl

@[simp, grind =] theorem mem_metallicChipTiles_iff {n : ℕ}
    {t : WangTile ↥(metallicLabelSet n) ↥(metallicLabelSet n)} :
    t ∈ metallicChipTiles n ↔
      ∃ u v : ↥(metallicLabelSet n),
        ∃ (hu : metallicTheta n u.1 v.1 ∈ metallicLabelSet n)
          (hv : metallicTheta n v.1 u.1 ∈ metallicLabelSet n),
        t = ⟨⟨metallicTheta n u.1 v.1, hu⟩, ⟨metallicTheta n v.1 u.1, hv⟩, u, v⟩ := Iff.rfl

/-- `metallicChipTiles n` is finite for every `n : ℕ`. -/
theorem finite_metallicChipTiles (n : ℕ) : (metallicChipTiles n).Finite :=
  (metallicChipTiles n).toFinite

/-- The metallic mean Wang tile set $\mathcal{C}_n$ equipped with horizontal and vertical stripe
sets $\{u \in V_n \mid 1 - u_0 = 1\}$ (i.e. $u_0 = 0$). -/
def metallicStripedSet (n : ℕ) :
    StripedWangSet ↥(metallicLabelSet n) ↥(metallicLabelSet n) :=
  StripedWangSet.ofSets (metallicChipTiles n)
    {u : ↥(metallicLabelSet n) | 1 - u.1.1 = 1}
    {v : ↥(metallicLabelSet n) | 1 - v.1.1 = 1}
    (by
      rintro t ⟨u, v, hu, hv, rfl⟩
      simp only [Set.mem_ofPred_eq, metallicTheta_fst])
    (by
      rintro t ⟨u, v, hu, hv, rfl⟩
      simp only [Set.mem_ofPred_eq, metallicTheta_fst])

theorem metallicStripedSet_def (n : ℕ) :
    (metallicStripedSet n).tiles = metallicChipTiles n ∧
      (metallicStripedSet n).hZeros = {u : ↥(metallicLabelSet n) | 1 - u.1.1 = 1}ᶜ ∧
      (metallicStripedSet n).hOnes = {u : ↥(metallicLabelSet n) | 1 - u.1.1 = 1} ∧
      (metallicStripedSet n).vZeros = {v : ↥(metallicLabelSet n) | 1 - v.1.1 = 1}ᶜ ∧
      (metallicStripedSet n).vOnes = {v : ↥(metallicLabelSet n) | 1 - v.1.1 = 1} :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem metallicStripedSet_tiles (n : ℕ) :
    (metallicStripedSet n).tiles = metallicChipTiles n := rfl

@[simp, grind =] theorem metallicStripedSet_hZeros (n : ℕ) :
    (metallicStripedSet n).hZeros = {u : ↥(metallicLabelSet n) | 1 - u.1.1 = 1}ᶜ := rfl

@[simp, grind =] theorem metallicStripedSet_hOnes (n : ℕ) :
    (metallicStripedSet n).hOnes = {u : ↥(metallicLabelSet n) | 1 - u.1.1 = 1} := rfl

@[simp, grind =] theorem metallicStripedSet_vZeros (n : ℕ) :
    (metallicStripedSet n).vZeros = {v : ↥(metallicLabelSet n) | 1 - v.1.1 = 1}ᶜ := rfl

@[simp, grind =] theorem metallicStripedSet_vOnes (n : ℕ) :
    (metallicStripedSet n).vOnes = {v : ↥(metallicLabelSet n) | 1 - v.1.1 = 1} := rfl

/-- `(metallicStripedSet n).tiles` is finite for every `n : ℕ`. -/
theorem finite_metallicStripedSet_tiles (n : ℕ) : (metallicStripedSet n).tiles.Finite :=
  (metallicStripedSet n).tiles.toFinite

/-- Three-dimensional East/West encoding `(u₀, u₁, u₂) ↦ (1 - u₀, u₁, u₂)` for
`metallicStripedSet n`. -/
def metallicVV3 (n : ℕ) (u : ↥(metallicLabelSet n)) : Fin 3 → ℝ :=
  ![1 - (u.1.1 : ℝ), (u.1.2.1 : ℝ), (u.1.2.2 : ℝ)]

theorem metallicVV3_def (n : ℕ) (u : ↥(metallicLabelSet n)) :
    metallicVV3 n u = ![1 - (u.1.1 : ℝ), (u.1.2.1 : ℝ), (u.1.2.2 : ℝ)] := rfl

@[simp, grind =] theorem metallicVV3_zero (n : ℕ) (u : ↥(metallicLabelSet n)) :
    metallicVV3 n u 0 = 1 - (u.1.1 : ℝ) := rfl

@[simp, grind =] theorem metallicVV3_one (n : ℕ) (u : ↥(metallicLabelSet n)) :
    metallicVV3 n u 1 = (u.1.2.1 : ℝ) := rfl

@[simp, grind =] theorem metallicVV3_two (n : ℕ) (u : ↥(metallicLabelSet n)) :
    metallicVV3 n u 2 = (u.1.2.2 : ℝ) := rfl

/-- Three-dimensional North/South encoding `(v₀, v₁, v₂) ↦ (1 - v₀, v₂, v₁)` for
`metallicStripedSet n`. -/
def metallicHH3 (n : ℕ) (v : ↥(metallicLabelSet n)) : Fin 3 → ℝ :=
  ![1 - (v.1.1 : ℝ), (v.1.2.2 : ℝ), (v.1.2.1 : ℝ)]

theorem metallicHH3_def (n : ℕ) (v : ↥(metallicLabelSet n)) :
    metallicHH3 n v = ![1 - (v.1.1 : ℝ), (v.1.2.2 : ℝ), (v.1.2.1 : ℝ)] := rfl

@[simp, grind =] theorem metallicHH3_zero (n : ℕ) (v : ↥(metallicLabelSet n)) :
    metallicHH3 n v 0 = 1 - (v.1.1 : ℝ) := rfl

@[simp, grind =] theorem metallicHH3_one (n : ℕ) (v : ↥(metallicLabelSet n)) :
    metallicHH3 n v 1 = (v.1.2.2 : ℝ) := rfl

@[simp, grind =] theorem metallicHH3_two (n : ℕ) (v : ↥(metallicLabelSet n)) :
    metallicHH3 n v 2 = (v.1.2.1 : ℝ) := rfl

/-- Planar East/West encoding `(u₀, u₁, u₂) ↦ (u₁, u₂)` for `metallicStripedSet n`. -/
def metallicVV2 (n : ℕ) (u : ↥(metallicLabelSet n)) : ℝ × ℝ :=
  ((u.1.2.1 : ℝ), (u.1.2.2 : ℝ))

theorem metallicVV2_def (n : ℕ) (u : ↥(metallicLabelSet n)) :
    metallicVV2 n u = ((u.1.2.1 : ℝ), (u.1.2.2 : ℝ)) := rfl

@[simp, grind =] theorem metallicVV2_fst (n : ℕ) (u : ↥(metallicLabelSet n)) :
    (metallicVV2 n u).1 = (u.1.2.1 : ℝ) := rfl

@[simp, grind =] theorem metallicVV2_snd (n : ℕ) (u : ↥(metallicLabelSet n)) :
    (metallicVV2 n u).2 = (u.1.2.2 : ℝ) := rfl

/-- Planar North/South encoding `(v₀, v₁, v₂) ↦ (v₂, v₁)` for `metallicStripedSet n`. -/
def metallicHH2 (n : ℕ) (v : ↥(metallicLabelSet n)) : ℝ × ℝ :=
  ((v.1.2.2 : ℝ), (v.1.2.1 : ℝ))

theorem metallicHH2_def (n : ℕ) (v : ↥(metallicLabelSet n)) :
    metallicHH2 n v = ((v.1.2.2 : ℝ), (v.1.2.1 : ℝ)) := rfl

@[simp, grind =] theorem metallicHH2_fst (n : ℕ) (v : ↥(metallicLabelSet n)) :
    (metallicHH2 n v).1 = (v.1.2.2 : ℝ) := rfl

@[simp, grind =] theorem metallicHH2_snd (n : ℕ) (v : ↥(metallicLabelSet n)) :
    (metallicHH2 n v).2 = (v.1.2.1 : ℝ) := rfl

/-- For every `n ≥ 1`, all four stripe parts `(metallicStripedSet n).part s` are nonempty. -/
theorem nonempty_part_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) (s : StripeType) :
    ((metallicStripedSet n).part s).Nonempty := by
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
  cases s
  · let u : ↥(metallicLabelSet n) := ⟨(1, 1, 1), by simp⟩
    have hu : metallicTheta n u.1 u.1 ∈ metallicLabelSet n := by
      simp [u]
      omega
    refine ⟨⟨⟨metallicTheta n u.1 u.1, hu⟩, ⟨metallicTheta n u.1 u.1, hu⟩, u, u⟩, ?_⟩
    rw [StripedWangSet.part_square, (metallicStripedSet n).mem_square_iff_east_north]
    refine ⟨⟨u, u, hu, hu, rfl⟩, ?_, ?_⟩ <;> simp [u]
  · let u : ↥(metallicLabelSet n) := ⟨(0, 0, 0), by simp; omega⟩
    let v : ↥(metallicLabelSet n) := ⟨(1, 1, (n : ℤ)), by simp; omega⟩
    have huv : metallicTheta n u.1 v.1 ∈ metallicLabelSet n := by simp [u, v]
    have hvu : metallicTheta n v.1 u.1 ∈ metallicLabelSet n := by simp [u, v]
    refine ⟨⟨⟨metallicTheta n u.1 v.1, huv⟩, ⟨metallicTheta n v.1 u.1, hvu⟩, u, v⟩, ?_⟩
    rw [StripedWangSet.part_boxminus, (metallicStripedSet n).mem_boxminus_iff_east_north]
    refine ⟨⟨u, v, huv, hvu, rfl⟩, ?_, ?_⟩ <;> simp [u, v]
  · let u : ↥(metallicLabelSet n) := ⟨(1, 1, (n : ℤ)), by simp; omega⟩
    let v : ↥(metallicLabelSet n) := ⟨(0, 0, 0), by simp; omega⟩
    have huv : metallicTheta n u.1 v.1 ∈ metallicLabelSet n := by simp [u, v]
    have hvu : metallicTheta n v.1 u.1 ∈ metallicLabelSet n := by simp [u, v]
    refine ⟨⟨⟨metallicTheta n u.1 v.1, huv⟩, ⟨metallicTheta n v.1 u.1, hvu⟩, u, v⟩, ?_⟩
    rw [StripedWangSet.part_boxbar, (metallicStripedSet n).mem_boxbar_iff_east_north]
    refine ⟨⟨u, v, huv, hvu, rfl⟩, ?_, ?_⟩ <;> simp [u, v]
  · let u : ↥(metallicLabelSet n) := ⟨(0, 0, (n : ℤ)), by simp⟩
    have hu : metallicTheta n u.1 u.1 ∈ metallicLabelSet n := by
      simp [u]
      omega
    refine ⟨⟨⟨metallicTheta n u.1 u.1, hu⟩, ⟨metallicTheta n u.1 u.1, hu⟩, u, u⟩, ?_⟩
    rw [StripedWangSet.part_boxplus, (metallicStripedSet n).mem_boxplus_iff_east_north]
    refine ⟨⟨u, u, hu, hu, rfl⟩, ?_, ?_⟩ <;> simp [u]

private lemma metallic_indicator_eq_one_sub {n : ℕ} (u : ↥(metallicLabelSet n)) :
    (metallicStripedSet n).hOnes.indicator (1 : ↥(metallicLabelSet n) → ℝ) u =
      1 - (u.1.1 : ℝ) := by
  classical
  have hu := mem_metallicLabelSet_iff.mp u.2
  have hbit : u.1.1 = 0 ∨ u.1.1 = 1 := by omega
  rcases hbit with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The $3 \times 4$ tile matrix `(metallicStripedSet n).tileMatrix` with the last two coordinates
of `metallicVV3 n` and `metallicHH3 n` equals the matrix whose columns are
`metallicVV3 n t.east`, `metallicHH3 n t.north`, `metallicVV3 n t.west`, and
`metallicHH3 n t.south`. -/
theorem metallicStripedSet_tileMatrix_eq (n : ℕ)
    (t : WangTile ↥(metallicLabelSet n) ↥(metallicLabelSet n)) :
    (metallicStripedSet n).tileMatrix (fun u j ↦ metallicVV3 n u j.succ)
        (fun v j ↦ metallicHH3 n v j.succ) t =
      Matrix.of fun r ↦
        ![metallicVV3 n t.east r, metallicHH3 n t.north r,
          metallicVV3 n t.west r, metallicHH3 n t.south r] := by
  ext r c
  rw [(metallicStripedSet n).tileMatrix_def]
  have hv_eq : (metallicStripedSet n).vOnes = (metallicStripedSet n).hOnes := rfl
  refine Fin.cases ?_ (fun j ↦ ?_) r <;> fin_cases c
  · simp only [Matrix.of_apply, Fin.cases_zero, metallicVV3_zero]
    exact metallic_indicator_eq_one_sub t.east
  · simp only [Matrix.of_apply, Fin.cases_zero, hv_eq, metallicHH3_zero]
    exact metallic_indicator_eq_one_sub t.north
  · simp only [Matrix.of_apply, Fin.cases_zero, metallicVV3_zero]
    exact metallic_indicator_eq_one_sub t.west
  · simp only [Matrix.of_apply, Fin.cases_zero, hv_eq, metallicHH3_zero]
    exact metallic_indicator_eq_one_sub t.south
  · simp
  · simp
  · simp
  · simp

/-- For every `n : ℕ`, `metallicStripedSet n` determines the quadrilateral
$A = (1, 1), B = (1 - n, 1), C = (1, 1 - n), D = (-n, -n)$ via `metallicVV2 n` and
`metallicHH2 n`. -/
theorem determinesQuadWith_metallicStripedSet (n : ℕ) :
    (metallicStripedSet n).DeterminesQuadWith (metallicVV2 n) (metallicHH2 n)
      (1, 1) (1 - (n : ℝ), 1) (1, 1 - (n : ℝ)) (-(n : ℝ), -(n : ℝ)) := by
  rw [(metallicStripedSet n).determinesQuadWith_iff_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro t ht
    rw [(metallicStripedSet n).mem_square_iff_east_north] at ht
    rcases ht with ⟨⟨u, v, hu, hv, rfl⟩, he, hn⟩
    have hu_mem := mem_metallicLabelSet_iff.mp u.2
    have hv_mem := mem_metallicLabelSet_iff.mp v.2
    simp only [metallicStripedSet_hOnes, metallicStripedSet_vOnes, Set.mem_ofPred_eq,
      metallicTheta_fst] at he hn
    have hu0 : u.1.1 = 1 := by omega
    have hu1 : u.1.2.1 = 1 := by omega
    have hv0 : v.1.1 = 1 := by omega
    have hv1 : v.1.2.1 = 1 := by omega
    ext <;> simp [hu0, hu1, hv0, hv1]; ring
  · rintro t ht
    rw [(metallicStripedSet n).mem_boxminus_iff_east_north] at ht
    rcases ht with ⟨⟨u, v, hu, hv, rfl⟩, he, hn⟩
    have hu_mem := mem_metallicLabelSet_iff.mp u.2
    have hv_mem := mem_metallicLabelSet_iff.mp v.2
    simp only [metallicStripedSet_hOnes, metallicStripedSet_vOnes, Set.mem_ofPred_eq,
      metallicTheta_fst] at he hn
    have hu0 : u.1.1 = 0 := by omega
    have hv0 : v.1.1 = 1 := by omega
    have hv1 : v.1.2.1 = 1 := by omega
    ext <;> simp [hu0, hv0, hv1] <;> ring
  · rintro t ht
    rw [(metallicStripedSet n).mem_boxbar_iff_east_north] at ht
    rcases ht with ⟨⟨u, v, hu, hv, rfl⟩, he, hn⟩
    have hu_mem := mem_metallicLabelSet_iff.mp u.2
    have hv_mem := mem_metallicLabelSet_iff.mp v.2
    simp only [metallicStripedSet_hOnes, metallicStripedSet_vOnes, Set.mem_ofPred_eq,
      metallicTheta_fst] at he hn
    have hu0 : u.1.1 = 1 := by omega
    have hu1 : u.1.2.1 = 1 := by omega
    have hv0 : v.1.1 = 0 := by omega
    ext <;> simp [hu0, hu1, hv0]; ring
  · rintro t ht
    rw [(metallicStripedSet n).mem_boxplus_iff_east_north] at ht
    rcases ht with ⟨⟨u, v, hu, hv, rfl⟩, he, hn⟩
    simp only [metallicStripedSet_hOnes, metallicStripedSet_vOnes, Set.mem_ofPred_eq,
      metallicTheta_fst] at he hn
    have hu0 : u.1.1 = 0 := by omega
    have hv0 : v.1.1 = 0 := by omega
    ext <;> simp [hu0, hv0]; ring

/-- Matrix-product verification for `metallicStripedSet n`: for every tile
`t ∈ metallicChipTiles n`, multiplying `dropFirstRow 2 * M_t` by `(1, 1, -1, -1)^T` yields the
corresponding vertex of $A = (1, 1), B = (1 - n, 1), C = (1, 1 - n), D = (-n, -n)$. -/
theorem dropFirstRow_mul_metallic_tileMatrix (n : ℕ)
    {t : WangTile ↥(metallicLabelSet n) ↥(metallicLabelSet n)}
    (ht : t ∈ (metallicStripedSet n).tiles) :
    (dropFirstRow 2 *
        (metallicStripedSet n).tileMatrix (fun u j ↦ metallicVV3 n u j.succ)
          (fun v j ↦ metallicHH3 n v j.succ) t).mulVec edgeSignVec =
      ![(quadVertex ((1 : ℝ), 1) (1 - (n : ℝ), 1) (1, 1 - (n : ℝ)) (-(n : ℝ), -(n : ℝ))
            ((metallicStripedSet n).stripeTypeOf t)).1,
        (quadVertex ((1 : ℝ), 1) (1 - (n : ℝ), 1) (1, 1 - (n : ℝ)) (-(n : ℝ), -(n : ℝ))
            ((metallicStripedSet n).stripeTypeOf t)).2] := by
  have hvv : (fun u : ↥(metallicLabelSet n) ↦ ![(metallicVV2 n u).1, (metallicVV2 n u).2]) =
      fun u j ↦ metallicVV3 n u j.succ := by
    ext u j
    fin_cases j <;> simp
  have hhh : (fun v : ↥(metallicLabelSet n) ↦ ![(metallicHH2 n v).1, (metallicHH2 n v).2]) =
      fun v j ↦ metallicHH3 n v j.succ := by
    ext v j
    fin_cases j <;> simp
  rw [← hvv, ← hhh, (metallicStripedSet n).dropFirstRow_two_mul_tileMatrix_mulVec_edgeSignVec,
    (determinesQuadWith_metallicStripedSet n).eq_quadVertex_stripeTypeOf ht]

/-- For every `n : ℕ`, `metallicStripedSet n` determines the quadrilateral
$A = (1, 1), B = (1 - n, 1), C = (1, 1 - n), D = (-n, -n)$. -/
theorem determinesQuad_metallicStripedSet (n : ℕ) :
    (metallicStripedSet n).DeterminesQuad
      (1, 1) (1 - (n : ℝ), 1) (1, 1 - (n : ℝ)) (-(n : ℝ), -(n : ℝ)) :=
  ⟨metallicVV2 n, metallicHH2 n, determinesQuadWith_metallicStripedSet n⟩

/-- For every integer `n ≥ 1`, `n ^ 2 + 4` is not a square in `ℤ`. -/
theorem not_isSquare_metallic_discr {n : ℕ} (hn : 1 ≤ n) : ¬ IsSquare (((n : ℤ) ^ 2 + 4 : ℤ)) := by
  rintro ⟨r, hr⟩
  have hpos_r : (n : ℤ) ^ 2 < |r| ^ 2 := by
    rw [sq_abs]
    linarith
  have hlt : (n : ℤ) < |r| := by nlinarith [abs_nonneg r]
  have hle : (n : ℤ) + 1 ≤ |r| := by omega
  have hsq : ((n : ℤ) + 1) ^ 2 ≤ |r| ^ 2 := by nlinarith [abs_nonneg r]
  rw [sq_abs] at hsq
  have hn_eq : n = 1 := by
    have h4 : 2 * (n : ℤ) + 1 ≤ 4 := by linarith
    omega
  subst hn_eq
  norm_num at hr
  have h5 : |r| ^ 2 = 5 := by
    rw [sq_abs, sq]
    exact hr.symm
  have hgt2 : 2 < |r| := by nlinarith [abs_nonneg r]
  have hlt3 : |r| < 3 := by nlinarith [abs_nonneg r]
  omega

/-- For every integer `n ≥ 1`, the metallic mean Wang tile set `metallicStripedSet n` admits no
periodic valid tiling of `ℤ × ℤ`. -/
theorem hasNoPeriodicTiling_metallicStripedSet {n : ℕ} (hn : 1 ≤ n) :
    WangSet.HasNoPeriodicTiling (metallicStripedSet n).tiles := by
  refine hasNoPeriodicTiling_of_determinesQuad_finite (metallicStripedSet n)
    (A := (1, 1)) (B := (1 - (n : ℤ), 1)) (C := (1, 1 - (n : ℤ))) (D := (-(n : ℤ), -(n : ℤ)))
    ?_ ?_ ?_ ?_ (Or.inl ⟨?_, ?_⟩)
  · simpa [intPoint_def] using determinesQuad_metallicStripedSet n
  · simp [det2_def]
  · simp only [det2_def]
    ring
  · simp only [det2_def]
    have hnz : (n : ℤ) ≠ 0 := by omega
    have hne : (n : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hnz
    convert hne using 1
    ring
  · have hpos : (0 : ℤ) < (n : ℤ) ^ 2 + 4 := by positivity
    convert hpos using 1
    ring
  · have hnsq := not_isSquare_metallic_discr hn
    convert hnsq using 2
    ring

/-! ### Table 3: Exact stripe densities and metallic means -/

/-- The $n$-th **metallic mean**, $\tau_n = \frac{n + \sqrt{n^2 + 4}}{2}$, the positive root of
$x^2 - n x - 1 = 0$. -/
noncomputable def metallicMean (n : ℕ) : ℝ :=
  ((n : ℝ) + √((n : ℝ) ^ 2 + 4)) / 2

theorem metallicMean_def (n : ℕ) :
    metallicMean n = ((n : ℝ) + √((n : ℝ) ^ 2 + 4)) / 2 := rfl

/-- The $n$-th metallic mean is strictly positive. -/
theorem metallicMean_pos (n : ℕ) : 0 < metallicMean n := by
  rw [metallicMean_def]
  have hsq : 0 < √((n : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The $n$-th metallic mean is nonzero. -/
theorem metallicMean_ne_zero (n : ℕ) : metallicMean n ≠ 0 :=
  (metallicMean_pos n).ne'

/-- Every metallic mean satisfies `1 ≤ metallicMean n`. -/
theorem one_le_metallicMean (n : ℕ) : 1 ≤ metallicMean n := by
  rw [metallicMean_def]
  have h2 : (2 : ℝ) ≤ √((n : ℝ) ^ 2 + 4) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For `n ≥ 1`, `1 < metallicMean n`. -/
theorem one_lt_metallicMean {n : ℕ} (hn : 1 ≤ n) : 1 < metallicMean n := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (2 : ℝ) < √((n : ℝ) ^ 2 + 4) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  rw [metallicMean_def]
  linarith

/-- `(metallicMean n)⁻¹` always lies in `[0, 1]`. -/
theorem inv_metallicMean_mem_Icc (n : ℕ) : (metallicMean n)⁻¹ ∈ Set.Icc 0 1 :=
  ⟨inv_nonneg.mpr (metallicMean_pos n).le, inv_le_one_of_one_le₀ (one_le_metallicMean n)⟩

/-- The first metallic mean equals the golden ratio `Real.goldenRatio`. -/
theorem metallicMean_one_eq_goldenRatio : metallicMean 1 = Real.goldenRatio := by
  rw [metallicMean_def, Real.goldenRatio]
  norm_num

/-- `metallicMean n` satisfies `(metallicMean n) ^ 2 - n * metallicMean n - 1 = 0`. -/
theorem metallicMean_sq (n : ℕ) :
    (metallicMean n) ^ 2 - (n : ℝ) * metallicMean n - 1 = 0 := by
  rw [metallicMean_def]
  have hsq : (√((n : ℝ) ^ 2 + 4)) ^ 2 = (n : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- `(metallicMean n)⁻¹` satisfies
`(metallicMean n)⁻¹ ^ 2 + n * (metallicMean n)⁻¹ - 1 = 0`. -/
theorem inv_metallicMean_sq (n : ℕ) :
    (metallicMean n)⁻¹ ^ 2 + (n : ℝ) * (metallicMean n)⁻¹ - 1 = 0 := by
  have hne : metallicMean n ≠ 0 := metallicMean_ne_zero n
  have hsq := metallicMean_sq n
  field_simp
  linear_combination -hsq

private lemma determinesQuadWith_map_addHom {I J : Type*} {S : StripedWangSet I J}
    {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ}
    (hQ : S.DeterminesQuadWith vv hh A B C D) (L : ℝ × ℝ →+ ℝ × ℝ) :
    S.DeterminesQuadWith (fun i ↦ L (vv i)) (fun j ↦ L (hh j)) (L A) (L B) (L C) (L D) := by
  intro s t ht
  have h := hQ s t ht
  have hL : L (vv t.east + hh t.north - vv t.west - hh t.south) =
      L (vv t.east) + L (hh t.north) - L (vv t.west) - L (hh t.south) := by
    simp only [map_sub, map_add]
  rw [← hL, h]
  cases s <;> rfl

/-- Ammann's 16-tile set also determines the linearly transformed quadrilateral
`((0, 1), (1, 1), (-1, 0), (0, -1))` listed in the density table. -/
theorem determinesQuad_ammannStripedSet_table3 :
    ammannStripedSet.DeterminesQuad (0, 1) (1, 1) (-1, 0) (0, -1) := by
  let L : ℝ × ℝ →+ ℝ × ℝ :=
    { toFun := fun p ↦ (p.2, p.1 + p.2)
      map_zero' := by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp; ring }
  refine ⟨fun i ↦ L (ammannVV i), fun j ↦ L (ammannHH j), ?_⟩
  have h := determinesQuadWith_map_addHom determinesQuadWith_ammannStripedSet L
  simpa [L] using h

/-- Penrose's 24-tile set also determines the linearly transformed quadrilateral
`((0, 1), (-2, 1), (2, 0), (0, -1))` listed in the density table. -/
theorem determinesQuad_penroseStripedSet_table3 :
    penroseStripedSet.DeterminesQuad (0, 1) (-2, 1) (2, 0) (0, -1) := by
  let L : ℝ × ℝ →+ ℝ × ℝ :=
    { toFun := fun p ↦ (-2 * p.2 / 3, p.1 / 2 - p.2 / 3)
      map_zero' := by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp <;> ring }
  refine ⟨fun i ↦ L (penroseVV2 i), fun j ↦ L (penroseHH2 j), ?_⟩
  have h := determinesQuadWith_map_addHom determinesQuadWith_penroseStripedSet L
  convert h using 1 <;> (ext <;> norm_num [L])

/-- Swapping the two coordinates of `metallicVV2 n` and `metallicHH2 n` exhibits determination of
the $B \leftrightarrow C$-swapped quadrilateral
$((1, 1), (1, 1 - n), (1 - n, 1), (-n, -n))$ for `metallicStripedSet n`. -/
theorem determinesQuad_metallicStripedSet_swapped (n : ℕ) :
    (metallicStripedSet n).DeterminesQuad
      (1, 1) (1, 1 - (n : ℝ)) (1 - (n : ℝ), 1) (-(n : ℝ), -(n : ℝ)) := by
  let L : ℝ × ℝ →+ ℝ × ℝ :=
    { toFun := Prod.swap
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨fun u ↦ L (metallicVV2 n u), fun v ↦ L (metallicHH2 n v), ?_⟩
  simpa [L] using determinesQuadWith_map_addHom (determinesQuadWith_metallicStripedSet n) L

/-- Under the constructed edge encodings `metallicVV2 n` and `metallicHH2 n`, for every `n ≥ 1`,
`metallicStripedSet n` does *not* satisfy `DeterminesQuadWith` with `B = (1, 1 - n)` and
`C = (1 - n, 1)` swapped, because tiles in `part .boxminus` map to `(1 - n, 1) ≠ (1, 1 - n)`. -/
theorem not_determinesQuadWith_metallicVV2_swapped {n : ℕ} (hn : 1 ≤ n) :
    ¬ (metallicStripedSet n).DeterminesQuadWith (metallicVV2 n) (metallicHH2 n)
      (1, 1) (1, 1 - (n : ℝ)) (1 - (n : ℝ), 1) (-(n : ℝ), -(n : ℝ)) := by
  intro hswap
  obtain ⟨t, ht⟩ := nonempty_part_metallicStripedSet hn .boxminus
  have h1 := determinesQuadWith_metallicStripedSet n .boxminus t ht
  have h2 := hswap .boxminus t ht
  rw [h1, quadVertex_boxminus, quadVertex_boxminus] at h2
  have hn0 : (n : ℝ) = 0 := by linarith [congrArg Prod.fst h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith

private lemma eq_inv_metallicMean_of_quad_eq_zero {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hq : α ^ 2 + (n : ℝ) * α - 1 = 0) :
    α = (metallicMean n)⁻¹ := by
  let x₀ : ℝ := (metallicMean n)⁻¹
  have hx₀_pos : 0 < x₀ := inv_pos.mpr (metallicMean_pos n)
  have hx₀_sq : x₀ ^ 2 + (n : ℝ) * x₀ - 1 = 0 := inv_metallicMean_sq n
  have hfac : (α - x₀) * (α + x₀ + (n : ℝ)) = 0 := by
    linear_combination hq - hx₀_sq
  have hsum_pos : 0 < α + x₀ + (n : ℝ) := by
    linarith [hα.1, Nat.cast_nonneg (α := ℝ) n]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_pos.ne')

/-- Every valid tiling `w` of Ammann's 16 Wang tiles has vertical and horizontal stripe densities
both equal to `(Real.goldenRatio)⁻¹`. -/
theorem stripeDensities_ammannStripedSet {w : ℤ × ℤ → WangTile (Fin 6) (Fin 6)}
    (hw : IsWangTiling ammannStripedSet.tiles w) :
    ammannStripedSet.HasVertStripeDensity w (Real.goldenRatio)⁻¹ ∧
      ammannStripedSet.HasHorizStripeDensity w (Real.goldenRatio)⁻¹ := by
  refine hasStripeDensities_of_det_conditions_unique ammannStripedSet
    ammannStripedSet.tiles.toFinite determinesQuad_ammannStripedSet
    (by simp [det2_def]) (by simp [det2_def]) (by simp [det2_def]) ?_ hw
  intro α hα hq1 _
  have hquad : α ^ 2 + (1 : ℕ) * α - 1 = 0 := by linear_combination -hq1
  simpa [metallicMean_one_eq_goldenRatio] using eq_inv_metallicMean_of_quad_eq_zero hα hquad

/-- Every valid tiling `w` of the 24 Penrose Wang tiles has vertical and horizontal stripe
densities both equal to `(Real.goldenRatio)⁻¹`. -/
theorem stripeDensities_penroseStripedSet {w : ℤ × ℤ → WangTile PenroseColor PenroseColor}
    (hw : IsWangTiling penroseStripedSet.tiles w) :
    penroseStripedSet.HasVertStripeDensity w (Real.goldenRatio)⁻¹ ∧
      penroseStripedSet.HasHorizStripeDensity w (Real.goldenRatio)⁻¹ := by
  refine hasStripeDensities_of_det_conditions_unique penroseStripedSet
    penroseStripedSet.tiles.toFinite determinesQuad_penroseStripedSet
    (by simp [det2_def]) (by simp [det2_def]) (by simp [det2_def]) ?_ hw
  intro α hα hq1 _
  have hquad : α ^ 2 + (1 : ℕ) * α - 1 = 0 := by linear_combination -hq1 / 2
  simpa [metallicMean_one_eq_goldenRatio] using eq_inv_metallicMean_of_quad_eq_zero hα hquad

/-- For every `n ≥ 1`, every valid tiling `w` of the metallic mean Wang tile set
`metallicStripedSet n` has vertical and horizontal stripe densities both equal to
`(metallicMean n)⁻¹`. -/
theorem stripeDensities_metallicStripedSet {n : ℕ} (hn : 1 ≤ n)
    {w : ℤ × ℤ → WangTile ↥(metallicLabelSet n) ↥(metallicLabelSet n)}
    (hw : IsWangTiling (metallicStripedSet n).tiles w) :
    (metallicStripedSet n).HasVertStripeDensity w (metallicMean n)⁻¹ ∧
      (metallicStripedSet n).HasHorizStripeDensity w (metallicMean n)⁻¹ := by
  refine hasStripeDensities_of_det_conditions_unique (metallicStripedSet n)
    (metallicStripedSet n).tiles.toFinite (determinesQuad_metallicStripedSet n) ?_ ?_ ?_ ?_ hw
  · simp [det2_def]
  · simp only [det2_def]
    ring
  · simp only [det2_def]
    have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hnz
    convert hne using 1
    ring
  · intro α hα hq1 _
    have hquad : α ^ 2 + (n : ℝ) * α - 1 = 0 := by linear_combination -hq1
    exact eq_inv_metallicMean_of_quad_eq_zero hα hquad

end Papers.arxiv_2606_24693
