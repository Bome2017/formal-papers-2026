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

public import Papers.arxiv_2606_24693.BalancedDigit
public import Papers.arxiv_2606_24693.StripedTiles

/-!
# Balanced Representation Construction of Striped Wang Tile Sets

This module constructs finite sets of striped Wang tiles from solutions
$(\alpha, \beta) \in [0, 1]^2$ of the bilinear quadrilateral equation
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)` for integer lattice
vertices $A, B, C, D \in \mathbb{Z}^2$.

Edge colors are integer triples `(s, t, u) : ℤ × ℤ × ℤ`, where `s ∈ {0, 1}` records the presence
of a stripe across the edge and `balColorProj (s, t, u) = (t, u) ∈ ℝ × ℝ` projects onto the last
two coordinates. Using balanced representations of row sequences `y_j` and column sequences `z_i`
together with horizontal carries `c_{i, j}` and vertical carries `d_{i, j}` from
`Papers.arxiv_2606_24693.BalancedDigit`, we construct the bi-infinite default tiling
`balDefaultTiling` and its tile-range striped Wang set `balStripedSet`, prove finiteness, stripe
densities $(\alpha, \beta)$, and quadrilateral determination, and formalize the effective
saturated finite-enclosure tile sets `saturatedStripedSet` and `effectiveBalStripedSet`.

## Main declarations

* `balColorProj`, `balSigma1`, `balTau1`, `balSigma2`, `balTau2`, `balSigma1_mul_add_balTau1_mul`,
  `balSigma2_mul_add_balTau2_mul`:
  edge-color coordinate projection `(s, t, u) ↦ (t, u)` and horizontal/vertical step parameters
  $(\sigma_1, \tau_1, \sigma_2, \tau_2)$ with their zero-average identities.
* `balDefaultTiling`, `balStripedSet`, `isWangTiling_balDefaultTiling`,
  `hasVertStripeDensity_balDefaultTiling`, `hasHorizStripeDensity_balDefaultTiling`,
  `determinesQuadWith_balStripedSet`, `determinesQuad_balStripedSet`,
  `finite_tiles_balStripedSet`, `exists_finite_stripedWangSet_of_quadEval_eq_zero`:
  the balanced default tiling, its striped Wang tile set, finiteness under a quadrilateral
  solution in $[0, 1]^2$, asymptotic stripe densities $(\alpha, \beta)$, and quadrilateral
  determination.
* `saturatedPartFinset`, `saturatedTileFinset`, `saturatedStripedSet`, `card_saturatedTileFinset`,
  `card_saturatedPartFinset_of_fst_eq`, `balStripedSet_tiles_subset_saturatedStripedSet`,
  `effectiveBalStripedSet`:
  computable saturated finite striped Wang tile sets over prescribed edge-color `Finset`s,
  disjoint stripe-part cardinality decompositions, and inclusion of `balStripedSet`.

## Source correspondence

* `main.tex`:
  - , , ,
    :
    `balSigma1`, `balTau1`, `balSigma2`, `balTau2`, `balSigma1_mul_add_balTau1_mul`,
    `balSigma2_mul_add_balTau2_mul`.
  - , :
    `balColorProj`, `balDefaultTiling`, `balStripedSet`, `isWangTiling_balDefaultTiling`,
    `hasVertStripeDensity_balDefaultTiling`, `hasHorizStripeDensity_balDefaultTiling`,
    `determinesQuadWith_balStripedSet`, `determinesQuad_balStripedSet`,
    `finite_tiles_balStripedSet`, `balStripedSet_spec`,
    `exists_finite_stripedWangSet_of_quadEval_eq_zero`.
  - :
    `hasVertStripeDensity_of_tiles_subset`, `hasHorizStripeDensity_of_tiles_subset`,
    `saturatedPartFinset`, `saturatedTileFinset`, `saturatedStripedSet`,
    `determinesQuadWith_saturatedStripedSet`, `balStripedSet_tiles_subset_saturatedStripedSet`,
    `effectiveBalStripedSet`, `balStripedSet_tiles_subset_effectiveBalStripedSet`.

## Formalization Notes

None beyond the prose sign typo in the vertical carry fractional-part display on lines 3974–3975 of
`main.tex`, documented in `Papers.arxiv_2606_24693.BalancedDigit`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Color projection and step-increment parameters -/

/-- Projects an integer color triple `(s, t, u) : ℤ × ℤ × ℤ` onto its last two coordinates
`(t, u) : ℝ × ℝ`. -/
def balColorProj (c : ℤ × ℤ × ℤ) : ℝ × ℝ :=
  ((c.2.1 : ℝ), (c.2.2 : ℝ))

theorem balColorProj_def (c : ℤ × ℤ × ℤ) :
    balColorProj c = ((c.2.1 : ℝ), (c.2.2 : ℝ)) := rfl

@[simp, grind =] theorem balColorProj_fst (c : ℤ × ℤ × ℤ) :
    (balColorProj c).1 = (c.2.1 : ℝ) := rfl

@[simp, grind =] theorem balColorProj_snd (c : ℤ × ℤ × ℤ) :
    (balColorProj c).2 = (c.2.2 : ℝ) := rfl

/-- `balColorProj` agrees with `intPoint` applied to the last two coordinates `c.2 : ℤ × ℤ`. -/
theorem balColorProj_eq_intPoint_snd (c : ℤ × ℤ × ℤ) :
    balColorProj c = intPoint c.2 := rfl

/-- Horizontal striped-row increment parameter $\sigma_1 = (1 - \alpha) B_1 + \alpha D_1$. -/
def balSigma1 (B D : ℤ × ℤ) (α : ℝ) : ℝ :=
  (1 - α) * (B.1 : ℝ) + α * (D.1 : ℝ)

theorem balSigma1_def (B D : ℤ × ℤ) (α : ℝ) :
    balSigma1 B D α = (1 - α) * (B.1 : ℝ) + α * (D.1 : ℝ) := rfl

@[grind =] theorem balSigma1_apply (B D : ℤ × ℤ) (α : ℝ) :
    balSigma1 B D α = (1 - α) * (B.1 : ℝ) + α * (D.1 : ℝ) := rfl

/-- Horizontal unstriped-row increment parameter $\tau_1 = (1 - \alpha) A_1 + \alpha C_1$. -/
def balTau1 (A C : ℤ × ℤ) (α : ℝ) : ℝ :=
  (1 - α) * (A.1 : ℝ) + α * (C.1 : ℝ)

theorem balTau1_def (A C : ℤ × ℤ) (α : ℝ) :
    balTau1 A C α = (1 - α) * (A.1 : ℝ) + α * (C.1 : ℝ) := rfl

@[grind =] theorem balTau1_apply (A C : ℤ × ℤ) (α : ℝ) :
    balTau1 A C α = (1 - α) * (A.1 : ℝ) + α * (C.1 : ℝ) := rfl

/-- Vertical striped-column increment parameter $\sigma_2 = (1 - \beta) C_2 + \beta D_2$. -/
def balSigma2 (C D : ℤ × ℤ) (β : ℝ) : ℝ :=
  (1 - β) * (C.2 : ℝ) + β * (D.2 : ℝ)

theorem balSigma2_def (C D : ℤ × ℤ) (β : ℝ) :
    balSigma2 C D β = (1 - β) * (C.2 : ℝ) + β * (D.2 : ℝ) := rfl

@[grind =] theorem balSigma2_apply (C D : ℤ × ℤ) (β : ℝ) :
    balSigma2 C D β = (1 - β) * (C.2 : ℝ) + β * (D.2 : ℝ) := rfl

/-- Vertical unstriped-column increment parameter $\tau_2 = (1 - \beta) A_2 + \beta B_2$. -/
def balTau2 (A B : ℤ × ℤ) (β : ℝ) : ℝ :=
  (1 - β) * (A.2 : ℝ) + β * (B.2 : ℝ)

theorem balTau2_def (A B : ℤ × ℤ) (β : ℝ) :
    balTau2 A B β = (1 - β) * (A.2 : ℝ) + β * (B.2 : ℝ) := rfl

@[grind =] theorem balTau2_apply (A B : ℤ × ℤ) (β : ℝ) :
    balTau2 A B β = (1 - β) * (A.2 : ℝ) + β * (B.2 : ℝ) := rfl

/-- The weighted combination $\sigma_1 \beta + \tau_1 (1 - \beta)$ equals the first coordinate of
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β`. -/
theorem balSigma1_mul_add_balTau1_mul_eq_quadEval_fst (A B C D : ℤ × ℤ) (α β : ℝ) :
    balSigma1 B D α * β + balTau1 A C α * (1 - β) =
      (quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β).1 := by
  rw [balSigma1_def, balTau1_def, quadEval_fst, intPoint_fst, intPoint_fst, intPoint_fst,
    intPoint_fst]
  ring

/-- The weighted combination $\sigma_2 \alpha + \tau_2 (1 - \alpha)$ equals the second coordinate of
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β`. -/
theorem balSigma2_mul_add_balTau2_mul_eq_quadEval_snd (A B C D : ℤ × ℤ) (α β : ℝ) :
    balSigma2 C D β * α + balTau2 A B β * (1 - α) =
      (quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β).2 := by
  rw [balSigma2_def, balTau2_def, quadEval_snd, intPoint_snd, intPoint_snd, intPoint_snd,
    intPoint_snd]
  ring

/-- Zero-average relation $\sigma_1 \beta + \tau_1 (1 - \beta) = 0$ when $(\alpha, \beta)$ solves
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem balSigma1_mul_add_balTau1_mul {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    balSigma1 B D α * β + balTau1 A C α * (1 - β) = 0 := by
  rw [balSigma1_mul_add_balTau1_mul_eq_quadEval_fst, hsol]

/-- Zero-average relation $\sigma_2 \alpha + \tau_2 (1 - \alpha) = 0$ when $(\alpha, \beta)$ solves
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem balSigma2_mul_add_balTau2_mul {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    balSigma2 C D β * α + balTau2 A B β * (1 - α) = 0 := by
  rw [balSigma2_mul_add_balTau2_mul_eq_quadEval_snd, hsol]

/-- Expresses $\tau_1 - \sigma_1$ as $P_1 - Q_1$, where $P = (1 - \alpha)A + \alpha C$ and
$Q = (1 - \alpha)B + \alpha D$. -/
theorem balTau1_sub_balSigma1_eq (A B C D : ℤ × ℤ) (α : ℝ) :
    balTau1 A C α - balSigma1 B D α =
      ((1 - α) • intPoint A + α • intPoint C).1 -
        ((1 - α) • intPoint B + α • intPoint D).1 := by
  simp only [balTau1_def, balSigma1_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul, intPoint_fst]

/-- Expresses $\tau_2 - \sigma_2$ as $R_2 - S_2$, where $R = (1 - \beta)A + \beta B$ and
$S = (1 - \beta)C + \beta D$. -/
theorem balTau2_sub_balSigma2_eq (A B C D : ℤ × ℤ) (β : ℝ) :
    balTau2 A B β - balSigma2 C D β =
      ((1 - β) • intPoint A + β • intPoint B).2 -
        ((1 - β) • intPoint C + β • intPoint D).2 := by
  simp only [balTau2_def, balSigma2_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul, intPoint_snd]

/-! ### Balanced default tiling and striped Wang tile set -/

/-- Default bi-infinite Wang configuration on `ℤ × ℤ` built from balanced representations of
row sequences `balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β` and column sequences
`balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α` together with carries `balCarry`. -/
noncomputable def balDefaultTiling (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) where
  east := (balDigit β n.2, balCarry y₀ α β A.1 B.1 C.1 D.1 (n.1 + 1) n.2,
    balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α (n.1 + 1)) n.2)
  north := (balDigit α n.1, balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β (n.2 + 1)) n.1,
    balCarry z₀ β α A.2 C.2 B.2 D.2 (n.2 + 1) n.1)
  west := (balDigit β n.2, balCarry y₀ α β A.1 B.1 C.1 D.1 n.1 n.2,
    balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α n.1) n.2)
  south := (balDigit α n.1, balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β n.2) n.1,
    balCarry z₀ β α A.2 C.2 B.2 D.2 n.2 n.1)

theorem balDefaultTiling_def (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    balDefaultTiling A B C D α β y₀ z₀ n =
      ⟨(balDigit β n.2, balCarry y₀ α β A.1 B.1 C.1 D.1 (n.1 + 1) n.2,
          balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α (n.1 + 1)) n.2),
        (balDigit α n.1, balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β (n.2 + 1)) n.1,
          balCarry z₀ β α A.2 C.2 B.2 D.2 (n.2 + 1) n.1),
        (balDigit β n.2, balCarry y₀ α β A.1 B.1 C.1 D.1 n.1 n.2,
          balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α n.1) n.2),
        (balDigit α n.1, balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β n.2) n.1,
          balCarry z₀ β α A.2 C.2 B.2 D.2 n.2 n.1)⟩ := rfl

@[simp, grind =] theorem balDefaultTiling_east (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    (balDefaultTiling A B C D α β y₀ z₀ n).east =
      (balDigit β n.2, balCarry y₀ α β A.1 B.1 C.1 D.1 (n.1 + 1) n.2,
        balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α (n.1 + 1)) n.2) := rfl

@[simp, grind =] theorem balDefaultTiling_north (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    (balDefaultTiling A B C D α β y₀ z₀ n).north =
      (balDigit α n.1, balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β (n.2 + 1)) n.1,
        balCarry z₀ β α A.2 C.2 B.2 D.2 (n.2 + 1) n.1) := rfl

@[simp, grind =] theorem balDefaultTiling_west (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    (balDefaultTiling A B C D α β y₀ z₀ n).west =
      (balDigit β n.2, balCarry y₀ α β A.1 B.1 C.1 D.1 n.1 n.2,
        balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α n.1) n.2) := rfl

@[simp, grind =] theorem balDefaultTiling_south (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    (balDefaultTiling A B C D α β y₀ z₀ n).south =
      (balDigit α n.1, balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β n.2) n.1,
        balCarry z₀ β α A.2 C.2 B.2 D.2 n.2 n.1) := rfl

/-- `balDefaultTiling A B C D α β y₀ z₀` satisfies adjacent East/West and North/South edge matching
at every site of `ℤ × ℤ`. -/
theorem isWangConfig_balDefaultTiling (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    IsWangConfig (balDefaultTiling A B C D α β y₀ z₀) :=
  isWangConfig_iff_int.mpr fun _ _ ↦ ⟨rfl, rfl⟩

/-- Striped Wang tile set whose tiles are `Set.range (balDefaultTiling A B C D α β y₀ z₀)` and
whose horizontal and vertical stripe-one color predicates are `{c | c.1 = 1}`. -/
noncomputable def balStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) :=
  StripedWangSet.ofSets
    (Set.range (balDefaultTiling A B C D α β y₀ z₀))
    {c : ℤ × ℤ × ℤ | c.1 = 1}
    {c : ℤ × ℤ × ℤ | c.1 = 1}
    (by rintro _ ⟨n, rfl⟩; rfl)
    (by rintro _ ⟨n, rfl⟩; rfl)

theorem balStripedSet_def (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).tiles =
      Set.range (balDefaultTiling A B C D α β y₀ z₀) ∧
    (balStripedSet A B C D α β y₀ z₀).hOnes = {c : ℤ × ℤ × ℤ | c.1 = 1} ∧
    (balStripedSet A B C D α β y₀ z₀).vOnes = {c : ℤ × ℤ × ℤ | c.1 = 1} :=
  ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem tiles_balStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).tiles =
      Set.range (balDefaultTiling A B C D α β y₀ z₀) := by
  rw [balStripedSet, StripedWangSet.ofSets_tiles]

@[simp, grind =] theorem hOnes_balStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).hOnes = {c : ℤ × ℤ × ℤ | c.1 = 1} := by
  rw [balStripedSet, StripedWangSet.ofSets_hOnes]

@[simp, grind =] theorem vOnes_balStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).vOnes = {c : ℤ × ℤ × ℤ | c.1 = 1} := by
  rw [balStripedSet, StripedWangSet.ofSets_vOnes]

@[simp, grind =] theorem hZeros_balStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).hZeros = {c : ℤ × ℤ × ℤ | c.1 = 1}ᶜ := by
  rw [balStripedSet, StripedWangSet.ofSets_hZeros]

@[simp, grind =] theorem vZeros_balStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).vZeros = {c : ℤ × ℤ × ℤ | c.1 = 1}ᶜ := by
  rw [balStripedSet, StripedWangSet.ofSets_vZeros]

@[simp, grind =] theorem mem_vertStriped_balStripedSet_balDefaultTiling
    (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    balDefaultTiling A B C D α β y₀ z₀ n ∈ (balStripedSet A B C D α β y₀ z₀).vertStriped ↔
      balDigit α n.1 = 1 := by
  rw [StripedWangSet.mem_vertStriped_iff, tiles_balStripedSet, vOnes_balStripedSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨n, rfl⟩, h⟩⟩

@[simp, grind =] theorem mem_horizStriped_balStripedSet_balDefaultTiling
    (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    balDefaultTiling A B C D α β y₀ z₀ n ∈ (balStripedSet A B C D α β y₀ z₀).horizStriped ↔
      balDigit β n.2 = 1 := by
  rw [StripedWangSet.mem_horizStriped_iff, tiles_balStripedSet, hOnes_balStripedSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨n, rfl⟩, h⟩⟩

/-! ### Valid tiling, stripe densities, and quadrilateral determination -/

/-- `balDefaultTiling A B C D α β y₀ z₀` is a valid Wang tiling by
`(balStripedSet A B C D α β y₀ z₀).tiles`. -/
theorem isWangTiling_balDefaultTiling (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    IsWangTiling (balStripedSet A B C D α β y₀ z₀).tiles
      (balDefaultTiling A B C D α β y₀ z₀) := by
  rw [isWangTiling_iff, tiles_balStripedSet]
  exact ⟨fun n ↦ ⟨n, rfl⟩, isWangConfig_balDefaultTiling A B C D α β y₀ z₀⟩

/-- For `α ∈ [0, 1]`, the default tiling `balDefaultTiling A B C D α β y₀ z₀` has vertical stripe
density `α` with respect to `balStripedSet A B C D α β y₀ z₀`. -/
theorem hasVertStripeDensity_balDefaultTiling (A B C D : ℤ × ℤ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).HasVertStripeDensity
      (balDefaultTiling A B C D α β y₀ z₀) α := by
  classical
  rw [StripedWangSet.hasVertStripeDensity_iff, hasTileDensity_iff]
  refine (tendsto_card_symmSquare_balDigit_fst hα).congr fun K ↦ ?_
  rw [tileBoxDensity_def, symmBox_def]
  congr 3
  ext n
  simp only [Finset.mem_filter, mem_vertStriped_balStripedSet_balDefaultTiling]

/-- For `β ∈ [0, 1]`, the default tiling `balDefaultTiling A B C D α β y₀ z₀` has horizontal stripe
density `β` with respect to `balStripedSet A B C D α β y₀ z₀`. -/
theorem hasHorizStripeDensity_balDefaultTiling (A B C D : ℤ × ℤ) (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).HasHorizStripeDensity
      (balDefaultTiling A B C D α β y₀ z₀) β := by
  classical
  rw [StripedWangSet.hasHorizStripeDensity_iff, hasTileDensity_iff]
  refine (tendsto_card_symmSquare_balDigit_snd hβ).congr fun K ↦ ?_
  rw [tileBoxDensity_def, symmBox_def]
  congr 3
  ext n
  simp only [Finset.mem_filter, mem_horizStriped_balStripedSet_balDefaultTiling]

/-- Signed edge-projection sum around `t = balDefaultTiling A B C D α β y₀ z₀ n` for
`α, β ∈ [0, 1]`: evaluates to `intPoint A`, `intPoint B`, `intPoint C`, or `intPoint D` according
to `(balDigit α n.1, balDigit β n.2)`. -/
theorem balColorProj_sum_balDefaultTiling (A B C D : ℤ × ℤ) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ z₀ : ℝ) (n : ℤ × ℤ) :
    let t := balDefaultTiling A B C D α β y₀ z₀ n
    balColorProj t.east + balColorProj t.north - balColorProj t.west - balColorProj t.south =
      if balDigit α n.1 = 0 then
        if balDigit β n.2 = 0 then intPoint A else intPoint B
      else
        if balDigit β n.2 = 0 then intPoint C else intPoint D := by
  dsimp only
  have h1 := balCarry_step y₀ hα hβ A.1 B.1 C.1 D.1 n.1 n.2
  have h2 := balCarry_step_symm z₀ hα hβ A.2 B.2 C.2 D.2 n.1 n.2
  rw [← balSigma1_def B D α, ← balTau1_def A C α] at h1
  rw [← balSigma2_def C D β, ← balTau2_def A B β] at h2
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, balColorProj_fst, balDefaultTiling_east,
      balDefaultTiling_north, balDefaultTiling_west, balDefaultTiling_south]
    have h1R : ((balCarry y₀ α β A.1 B.1 C.1 D.1 (n.1 + 1) n.2 +
        balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β (n.2 + 1)) n.1 -
        balCarry y₀ α β A.1 B.1 C.1 D.1 n.1 n.2 -
        balDigit (balSeq y₀ (balSigma1 B D α) (balTau1 A C α) β n.2) n.1 : ℤ) : ℝ) =
        ((if balDigit α n.1 = 0 then if balDigit β n.2 = 0 then A.1 else B.1
          else if balDigit β n.2 = 0 then C.1 else D.1 : ℤ) : ℝ) :=
      congrArg Int.cast h1
    push_cast at h1R
    rw [sub_sub] at h1R ⊢
    rw [sub_eq_iff_eq_add.mp h1R]
    split_ifs <;> simp [intPoint_fst]
  · simp only [Prod.snd_sub, Prod.snd_add, balColorProj_snd, balDefaultTiling_east,
      balDefaultTiling_north, balDefaultTiling_west, balDefaultTiling_south]
    have h2R : ((balCarry z₀ β α A.2 C.2 B.2 D.2 (n.2 + 1) n.1 +
        balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α (n.1 + 1)) n.2 -
        balCarry z₀ β α A.2 C.2 B.2 D.2 n.2 n.1 -
        balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α n.1) n.2 : ℤ) : ℝ) =
        ((if balDigit α n.1 = 0 then if balDigit β n.2 = 0 then A.2 else B.2
          else if balDigit β n.2 = 0 then C.2 else D.2 : ℤ) : ℝ) :=
      congrArg Int.cast h2
    push_cast at h2R
    have hcomm : (balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α (n.1 + 1)) n.2 : ℝ) +
        (balCarry z₀ β α A.2 C.2 B.2 D.2 (n.2 + 1) n.1 : ℝ) -
        (balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α n.1) n.2 : ℝ) -
        (balCarry z₀ β α A.2 C.2 B.2 D.2 n.2 n.1 : ℝ) =
        (balCarry z₀ β α A.2 C.2 B.2 D.2 (n.2 + 1) n.1 : ℝ) +
        (balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α (n.1 + 1)) n.2 : ℝ) -
        (balCarry z₀ β α A.2 C.2 B.2 D.2 n.2 n.1 : ℝ) -
        (balDigit (balSeq z₀ (balSigma2 C D β) (balTau2 A B β) α n.1) n.2 : ℝ) := by ring
    rw [hcomm, h2R]
    split_ifs <;> simp [intPoint_snd]

/-- For `α, β ∈ [0, 1]`, `balStripedSet A B C D α β y₀ z₀` determines the integer-vertex
quadrilateral `ABDC` via `(balColorProj, balColorProj)`. -/
theorem determinesQuadWith_balStripedSet (A B C D : ℤ × ℤ) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).DeterminesQuadWith balColorProj balColorProj
      (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  rw [StripedWangSet.determinesQuadWith_iff_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [StripedWangSet.mem_square_iff_east_north, tiles_balStripedSet, hOnes_balStripedSet,
      vOnes_balStripedSet] at ht
    rcases ht with ⟨⟨n, rfl⟩, he, hn⟩
    have hj : balDigit β n.2 = 0 := (balDigit_ne_one_iff_eq_zero hβ n.2).mp he
    have hi : balDigit α n.1 = 0 := (balDigit_ne_one_iff_eq_zero hα n.1).mp hn
    simpa [hi, hj] using balColorProj_sum_balDefaultTiling A B C D hα hβ y₀ z₀ n
  · intro t ht
    rw [StripedWangSet.mem_boxminus_iff_east_north, tiles_balStripedSet, hOnes_balStripedSet,
      vOnes_balStripedSet] at ht
    rcases ht with ⟨⟨n, rfl⟩, he, hn⟩
    have hj : balDigit β n.2 = 1 := he
    have hi : balDigit α n.1 = 0 := (balDigit_ne_one_iff_eq_zero hα n.1).mp hn
    simpa [hi, hj] using balColorProj_sum_balDefaultTiling A B C D hα hβ y₀ z₀ n
  · intro t ht
    rw [StripedWangSet.mem_boxbar_iff_east_north, tiles_balStripedSet, hOnes_balStripedSet,
      vOnes_balStripedSet] at ht
    rcases ht with ⟨⟨n, rfl⟩, he, hn⟩
    have hj : balDigit β n.2 = 0 := (balDigit_ne_one_iff_eq_zero hβ n.2).mp he
    have hi : balDigit α n.1 = 1 := hn
    simpa [hi, hj] using balColorProj_sum_balDefaultTiling A B C D hα hβ y₀ z₀ n
  · intro t ht
    rw [StripedWangSet.mem_boxplus_iff_east_north, tiles_balStripedSet, hOnes_balStripedSet,
      vOnes_balStripedSet] at ht
    rcases ht with ⟨⟨n, rfl⟩, he, hn⟩
    have hj : balDigit β n.2 = 1 := he
    have hi : balDigit α n.1 = 1 := hn
    simpa [hi, hj] using balColorProj_sum_balDefaultTiling A B C D hα hβ y₀ z₀ n

/-- For `α, β ∈ [0, 1]`, `balStripedSet A B C D α β y₀ z₀` determines the quadrilateral `ABDC`. -/
theorem determinesQuad_balStripedSet (A B C D : ℤ × ℤ) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).DeterminesQuad
      (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  ⟨balColorProj, balColorProj, determinesQuadWith_balStripedSet A B C D hα hβ y₀ z₀⟩

/-! ### Tile-set extension, computable saturated tile sets, and finiteness -/

/-- Extending a striped Wang tile set `S₁` to `S₂` with the same vertical stripe-one color set
`vOnes` preserves vertical stripe densities of valid `S₁.tiles`-tilings. -/
theorem hasVertStripeDensity_of_tiles_subset {I J : Type*} {S₁ S₂ : StripedWangSet I J}
    (hsub : S₁.tiles ⊆ S₂.tiles) (hv : S₁.vOnes = S₂.vOnes)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S₁.tiles w) {α : ℝ}
    (hd : S₁.HasVertStripeDensity w α) :
    S₂.HasVertStripeDensity w α := by
  classical
  rw [StripedWangSet.hasVertStripeDensity_iff, hasTileDensity_iff] at hd ⊢
  refine hd.congr fun K ↦ ?_
  rw [tileBoxDensity_def, tileBoxDensity_def]
  congr 3
  ext n
  simp only [Finset.mem_filter, StripedWangSet.mem_vertStriped_iff]
  exact ⟨fun ⟨hn, hm, hno⟩ ↦ ⟨hn, hsub hm, hv ▸ hno⟩,
    fun ⟨hn, _, hno⟩ ↦ ⟨hn, hw.mem n, hv.symm ▸ hno⟩⟩

/-- Extending a striped Wang tile set `S₁` to `S₂` with the same horizontal stripe-one color set
`hOnes` preserves horizontal stripe densities of valid `S₁.tiles`-tilings. -/
theorem hasHorizStripeDensity_of_tiles_subset {I J : Type*} {S₁ S₂ : StripedWangSet I J}
    (hsub : S₁.tiles ⊆ S₂.tiles) (hh : S₁.hOnes = S₂.hOnes)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S₁.tiles w) {β : ℝ}
    (hd : S₁.HasHorizStripeDensity w β) :
    S₂.HasHorizStripeDensity w β := by
  classical
  rw [StripedWangSet.hasHorizStripeDensity_iff, hasTileDensity_iff] at hd ⊢
  refine hd.congr fun K ↦ ?_
  rw [tileBoxDensity_def, tileBoxDensity_def]
  congr 3
  ext n
  simp only [Finset.mem_filter, StripedWangSet.mem_horizStriped_iff]
  exact ⟨fun ⟨hn, hm, hea⟩ ↦ ⟨hn, hsub hm, hh ▸ hea⟩,
    fun ⟨hn, _, hea⟩ ↦ ⟨hn, hw.mem n, hh.symm ▸ hea⟩⟩

/-- Computable finite set of all Wang tiles with East/West colors in `I_s` and North/South colors
in `J_s` whose last-two-coordinate signed sum equals the integer vector `V`. -/
def saturatedPartFinset (I_s J_s : Finset (ℤ × ℤ × ℤ)) (V : ℤ × ℤ) :
    Finset (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)) :=
  ((I_s ×ˢ J_s ×ˢ I_s ×ˢ J_s).map (WangTile.prodEquiv _ _).symm.toEmbedding).filter
    fun t ↦ t.east.2 + t.north.2 - t.west.2 - t.south.2 = V

theorem saturatedPartFinset_def (I_s J_s : Finset (ℤ × ℤ × ℤ)) (V : ℤ × ℤ) :
    saturatedPartFinset I_s J_s V =
      ((I_s ×ˢ J_s ×ˢ I_s ×ˢ J_s).map (WangTile.prodEquiv _ _).symm.toEmbedding).filter
        fun t ↦ t.east.2 + t.north.2 - t.west.2 - t.south.2 = V := rfl

@[simp, grind =] theorem mem_saturatedPartFinset {I_s J_s : Finset (ℤ × ℤ × ℤ)} {V : ℤ × ℤ}
    {t : WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)} :
    t ∈ saturatedPartFinset I_s J_s V ↔
      t.east ∈ I_s ∧ t.north ∈ J_s ∧ t.west ∈ I_s ∧ t.south ∈ J_s ∧
        t.east.2 + t.north.2 - t.west.2 - t.south.2 = V := by
  rw [saturatedPartFinset_def, Finset.mem_filter, Finset.mem_map_equiv]
  simp only [Equiv.symm_symm, WangTile.prodEquiv_apply, Finset.mem_product, and_assoc]

/-- Real-projection equivalence for membership in `saturatedPartFinset I_s J_s V`. -/
theorem mem_saturatedPartFinset_iff_balColorProj {I_s J_s : Finset (ℤ × ℤ × ℤ)} {V : ℤ × ℤ}
    {t : WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)} :
    t ∈ saturatedPartFinset I_s J_s V ↔
      t.east ∈ I_s ∧ t.north ∈ J_s ∧ t.west ∈ I_s ∧ t.south ∈ J_s ∧
        balColorProj t.east + balColorProj t.north - balColorProj t.west - balColorProj t.south =
          intPoint V := by
  rw [mem_saturatedPartFinset]
  simp only [balColorProj_eq_intPoint_snd, ← map_add, ← map_sub, intPoint_inj]

/-- When every vertical color in `J_s` has first coordinate `b`, the South edge of any tile in
`saturatedPartFinset I_s J_s V` is uniquely `(b, east.2 + north.2 - west.2 - V)`, reducing the
cardinality to a 3-fold product filter over `I_s ×ˢ J_s ×ˢ I_s`. -/
theorem card_saturatedPartFinset_of_fst_eq {I_s J_s : Finset (ℤ × ℤ × ℤ)} {b : ℤ}
    (hJ : ∀ y ∈ J_s, y.1 = b) (V : ℤ × ℤ) :
    (saturatedPartFinset I_s J_s V).card =
      ((I_s ×ˢ J_s ×ˢ I_s).filter
        fun p ↦ (b, p.1.2 + p.2.1.2 - p.2.2.2 - V) ∈ J_s).card := by
  refine Finset.card_bij
    (fun t _ ↦ (t.east, t.north, t.west))
    (fun t ht ↦ ?_)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
    (fun ⟨e, n, w⟩ hp ↦ ?_)
  · rw [mem_saturatedPartFinset] at ht
    rcases ht with ⟨he, hn, hw, hs, hsum⟩
    have hs_eq : t.south = (b, t.east.2 + t.north.2 - t.west.2 - V) :=
      Prod.ext (hJ t.south hs) (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsum).symm)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨he, hn, hw⟩, hs_eq ▸ hs⟩
  · rw [mem_saturatedPartFinset] at ht₁ ht₂
    have he : t₁.east = t₂.east := congrArg Prod.fst heq
    have hn : t₁.north = t₂.north := congrArg (Prod.fst ∘ Prod.snd) heq
    have hw : t₁.west = t₂.west := congrArg (Prod.snd ∘ Prod.snd) heq
    have hs1 : t₁.south.1 = t₂.south.1 :=
      (hJ t₁.south ht₁.2.2.2.1).trans (hJ t₂.south ht₂.2.2.2.1).symm
    have hs2 : t₁.south.2 = t₂.south.2 := by
      have hsum1 := ht₁.2.2.2.2
      have hsum2 := ht₂.2.2.2.2
      rw [he, hn, hw] at hsum1
      exact sub_right_injective (hsum1.trans hsum2.symm)
    exact WangTile.ext he hn hw (Prod.ext hs1 hs2)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨he, hn, hw⟩, hs⟩
    refine ⟨⟨e, n, w, (b, e.2 + n.2 - w.2 - V)⟩, ?_, rfl⟩
    rw [mem_saturatedPartFinset]
    exact ⟨he, hn, hw, hs, sub_sub_self (e.2 + n.2 - w.2) V⟩

/-- Computable union of the four stripe-part saturated `Finset`s over color sets `I₀, I₁, J₀, J₁`
and integer quadrilateral vertices `A, B, C, D`. -/
def saturatedTileFinset (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ) :
    Finset (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)) :=
  saturatedPartFinset I₀ J₀ A ∪ saturatedPartFinset I₁ J₀ B ∪
    saturatedPartFinset I₀ J₁ C ∪ saturatedPartFinset I₁ J₁ D

theorem saturatedTileFinset_def (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ) :
    saturatedTileFinset I₀ I₁ J₀ J₁ A B C D =
      saturatedPartFinset I₀ J₀ A ∪ saturatedPartFinset I₁ J₀ B ∪
        saturatedPartFinset I₀ J₁ C ∪ saturatedPartFinset I₁ J₁ D := rfl

@[simp, grind =] theorem mem_saturatedTileFinset {I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)}
    {A B C D : ℤ × ℤ} {t : WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)} :
    t ∈ saturatedTileFinset I₀ I₁ J₀ J₁ A B C D ↔
      t ∈ saturatedPartFinset I₀ J₀ A ∨ t ∈ saturatedPartFinset I₁ J₀ B ∨
        t ∈ saturatedPartFinset I₀ J₁ C ∨ t ∈ saturatedPartFinset I₁ J₁ D := by
  simp only [saturatedTileFinset_def, Finset.mem_union, or_assoc]

/-- Under the stripe-bit conditions `x.1 = 0` on `I₀, J₀` and `x.1 = 1` on `I₁, J₁`, the four
stripe parts of `saturatedTileFinset` are pairwise disjoint, so its cardinality is the sum of the
four part cardinalities. -/
theorem card_saturatedTileFinset {I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)}
    (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) (A B C D : ℤ × ℤ) :
    (saturatedTileFinset I₀ I₁ J₀ J₁ A B C D).card =
      (saturatedPartFinset I₀ J₀ A).card + (saturatedPartFinset I₁ J₀ B).card +
        (saturatedPartFinset I₀ J₁ C).card + (saturatedPartFinset I₁ J₁ D).card := by
  have hd12 : Disjoint (saturatedPartFinset I₀ J₀ A) (saturatedPartFinset I₁ J₀ B) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    have e0 := hI₀ t.east (mem_saturatedPartFinset.mp h1).1
    have e1 := hI₁ t.east (mem_saturatedPartFinset.mp h2).1
    omega
  have hd12_3 : Disjoint (saturatedPartFinset I₀ J₀ A ∪ saturatedPartFinset I₁ J₀ B)
      (saturatedPartFinset I₀ J₁ C) := by
    rw [Finset.disjoint_left]
    intro t h12 h3
    have n1 := hJ₁ t.north (mem_saturatedPartFinset.mp h3).2.1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have n0 := hJ₀ t.north (mem_saturatedPartFinset.mp h1).2.1
      omega
    · have n0 := hJ₀ t.north (mem_saturatedPartFinset.mp h2).2.1
      omega
  have hd123_4 : Disjoint
      (saturatedPartFinset I₀ J₀ A ∪ saturatedPartFinset I₁ J₀ B ∪ saturatedPartFinset I₀ J₁ C)
      (saturatedPartFinset I₁ J₁ D) := by
    rw [Finset.disjoint_left]
    intro t h123 h4
    have e1 := hI₁ t.east (mem_saturatedPartFinset.mp h4).1
    have n1 := hJ₁ t.north (mem_saturatedPartFinset.mp h4).2.1
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have n0 := hJ₀ t.north (mem_saturatedPartFinset.mp h1).2.1
        omega
      · have n0 := hJ₀ t.north (mem_saturatedPartFinset.mp h2).2.1
        omega
    · have e0 := hI₀ t.east (mem_saturatedPartFinset.mp h3).1
      omega
  rw [saturatedTileFinset_def, Finset.card_union_of_disjoint hd123_4,
    Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]

/-- Computable **saturated striped Wang tile set** over finite horizontal color sets `I₀, I₁` and
vertical color sets `J₀, J₁` with stripe bits `0` and `1`, containing all stripe-compatible Wang
tiles over those color sets that satisfy the quadrilateral equation for `ABDC`. -/
def saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ)
    (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) :=
  StripedWangSet.ofSets
    (saturatedTileFinset I₀ I₁ J₀ J₁ A B C D : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)))
    {c : ℤ × ℤ × ℤ | c.1 = 1}
    {c : ℤ × ℤ × ℤ | c.1 = 1}
    (by
      intro t ht
      rw [Finset.mem_coe, mem_saturatedTileFinset] at ht
      rcases ht with h | h | h | h <;> rw [mem_saturatedPartFinset] at h
      · simp [hI₀ _ h.1, hI₀ _ h.2.2.1]
      · simp [hI₁ _ h.1, hI₁ _ h.2.2.1]
      · simp [hI₀ _ h.1, hI₀ _ h.2.2.1]
      · simp [hI₁ _ h.1, hI₁ _ h.2.2.1])
    (by
      intro t ht
      rw [Finset.mem_coe, mem_saturatedTileFinset] at ht
      rcases ht with h | h | h | h <;> rw [mem_saturatedPartFinset] at h
      · simp [hJ₀ _ h.2.1, hJ₀ _ h.2.2.2.1]
      · simp [hJ₀ _ h.2.1, hJ₀ _ h.2.2.2.1]
      · simp [hJ₁ _ h.2.1, hJ₁ _ h.2.2.2.1]
      · simp [hJ₁ _ h.2.1, hJ₁ _ h.2.2.2.1])

theorem saturatedStripedSet_def (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ)
    (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).tiles =
      (saturatedTileFinset I₀ I₁ J₀ J₁ A B C D : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) ∧
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).hOnes = {c | c.1 = 1} ∧
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).vOnes = {c | c.1 = 1} :=
  ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem tiles_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).tiles =
      (saturatedTileFinset I₀ I₁ J₀ J₁ A B C D : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) := by
  rw [saturatedStripedSet, StripedWangSet.ofSets_tiles]

@[simp, grind =] theorem hOnes_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).hOnes =
      {c : ℤ × ℤ × ℤ | c.1 = 1} := by
  rw [saturatedStripedSet, StripedWangSet.ofSets_hOnes]

@[simp, grind =] theorem vOnes_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).vOnes =
      {c : ℤ × ℤ × ℤ | c.1 = 1} := by
  rw [saturatedStripedSet, StripedWangSet.ofSets_vOnes]

/-- `saturatedStripedSet` always has finitely many tiles. -/
theorem finite_tiles_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).tiles.Finite := by
  rw [tiles_saturatedStripedSet]
  exact (saturatedTileFinset I₀ I₁ J₀ J₁ A B C D).finite_toSet

/-- Unstriped part `(saturatedStripedSet ...).square` equals `saturatedPartFinset I₀ J₀ A`. -/
@[simp, grind =] theorem square_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).square =
      (saturatedPartFinset I₀ J₀ A : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) := by
  ext t
  rw [StripedWangSet.mem_square_iff_east_north, tiles_saturatedStripedSet,
    hOnes_saturatedStripedSet, vOnes_saturatedStripedSet, Finset.mem_coe, Finset.mem_coe,
    mem_saturatedTileFinset]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h | h | h | h, he, hn⟩
    · exact h
    · exact absurd (hI₁ _ (mem_saturatedPartFinset.mp h).1) he
    · exact absurd (hJ₁ _ (mem_saturatedPartFinset.mp h).2.1) hn
    · exact absurd (hI₁ _ (mem_saturatedPartFinset.mp h).1) he
  · intro h
    have hp := mem_saturatedPartFinset.mp h
    exact ⟨Or.inl h, by have := hI₀ _ hp.1; omega, by have := hJ₀ _ hp.2.1; omega⟩

/-- Horizontally striped part `(saturatedStripedSet ...).boxminus` equals
`saturatedPartFinset I₁ J₀ B`. -/
@[simp, grind =] theorem boxminus_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).boxminus =
      (saturatedPartFinset I₁ J₀ B : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) := by
  ext t
  rw [StripedWangSet.mem_boxminus_iff_east_north, tiles_saturatedStripedSet,
    hOnes_saturatedStripedSet, vOnes_saturatedStripedSet, Finset.mem_coe, Finset.mem_coe,
    mem_saturatedTileFinset]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h | h | h | h, he, hn⟩
    · have := hI₀ _ (mem_saturatedPartFinset.mp h).1; omega
    · exact h
    · have := hI₀ _ (mem_saturatedPartFinset.mp h).1; omega
    · exact absurd (hJ₁ _ (mem_saturatedPartFinset.mp h).2.1) hn
  · intro h
    have hp := mem_saturatedPartFinset.mp h
    exact ⟨Or.inr (Or.inl h), hI₁ _ hp.1, by have := hJ₀ _ hp.2.1; omega⟩

/-- Vertically striped part `(saturatedStripedSet ...).boxbar` equals
`saturatedPartFinset I₀ J₁ C`. -/
@[simp, grind =] theorem boxbar_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).boxbar =
      (saturatedPartFinset I₀ J₁ C : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) := by
  ext t
  rw [StripedWangSet.mem_boxbar_iff_east_north, tiles_saturatedStripedSet,
    hOnes_saturatedStripedSet, vOnes_saturatedStripedSet, Finset.mem_coe, Finset.mem_coe,
    mem_saturatedTileFinset]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h | h | h | h, he, hn⟩
    · have := hJ₀ _ (mem_saturatedPartFinset.mp h).2.1; omega
    · exact absurd (hI₁ _ (mem_saturatedPartFinset.mp h).1) he
    · exact h
    · exact absurd (hI₁ _ (mem_saturatedPartFinset.mp h).1) he
  · intro h
    have hp := mem_saturatedPartFinset.mp h
    exact ⟨Or.inr (Or.inr (Or.inl h)), by have := hI₀ _ hp.1; omega, hJ₁ _ hp.2.1⟩

/-- Doubly striped part `(saturatedStripedSet ...).boxplus` equals
`saturatedPartFinset I₁ J₁ D`. -/
@[simp, grind =] theorem boxplus_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).boxplus =
      (saturatedPartFinset I₁ J₁ D : Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) := by
  ext t
  rw [StripedWangSet.mem_boxplus_iff_east_north, tiles_saturatedStripedSet,
    hOnes_saturatedStripedSet, vOnes_saturatedStripedSet, Finset.mem_coe, Finset.mem_coe,
    mem_saturatedTileFinset]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h | h | h | h, he, hn⟩
    · have := hI₀ _ (mem_saturatedPartFinset.mp h).1; omega
    · have := hJ₀ _ (mem_saturatedPartFinset.mp h).2.1; omega
    · have := hI₀ _ (mem_saturatedPartFinset.mp h).1; omega
    · exact h
  · intro h
    have hp := mem_saturatedPartFinset.mp h
    exact ⟨Or.inr (Or.inr (Or.inr h)), hI₁ _ hp.1, hJ₁ _ hp.2.1⟩

/-- Every `saturatedStripedSet` determines the quadrilateral `ABDC` via
`(balColorProj, balColorProj)`. -/
theorem determinesQuadWith_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).DeterminesQuadWith
      balColorProj balColorProj (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  rw [StripedWangSet.determinesQuadWith_iff_four, square_saturatedStripedSet,
    boxminus_saturatedStripedSet, boxbar_saturatedStripedSet, boxplus_saturatedStripedSet]
  refine ⟨fun _ ht ↦ (mem_saturatedPartFinset_iff_balColorProj.mp ht).2.2.2.2,
    fun _ ht ↦ (mem_saturatedPartFinset_iff_balColorProj.mp ht).2.2.2.2,
    fun _ ht ↦ (mem_saturatedPartFinset_iff_balColorProj.mp ht).2.2.2.2,
    fun _ ht ↦ (mem_saturatedPartFinset_iff_balColorProj.mp ht).2.2.2.2⟩

/-- Every `saturatedStripedSet` determines the quadrilateral `ABDC`. -/
theorem determinesQuad_saturatedStripedSet (I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ))
    (A B C D : ℤ × ℤ) (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1) :
    (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).DeterminesQuad
      (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  ⟨balColorProj, balColorProj,
    determinesQuadWith_saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁⟩

private lemma mem_left_of_mem_union_fst_zero {I₀ I₁ : Finset (ℤ × ℤ × ℤ)}
    (hI₁ : ∀ x ∈ I₁, x.1 = 1) {c : ℤ × ℤ × ℤ} (hc : c ∈ I₀ ∪ I₁) (hc0 : c.1 = 0) :
    c ∈ I₀ := by
  rcases Finset.mem_union.mp hc with h0 | h1
  · exact h0
  · have := hI₁ c h1; omega

private lemma mem_right_of_mem_union_fst_one {I₀ I₁ : Finset (ℤ × ℤ × ℤ)}
    (hI₀ : ∀ x ∈ I₀, x.1 = 0) {c : ℤ × ℤ × ℤ} (hc : c ∈ I₀ ∪ I₁) (hc1 : c.1 = 1) :
    c ∈ I₁ := by
  rcases Finset.mem_union.mp hc with h0 | h1
  · have := hI₀ c h0; omega
  · exact h1

/-- Whenever the West and South edge colors of `balDefaultTiling A B C D α β y₀ z₀ n` belong to
`I₀ ∪ I₁` and `J₀ ∪ J₁` for every `n : ℤ × ℤ` (which by edge matching also covers East and North
edges), `(balStripedSet A B C D α β y₀ z₀).tiles` is contained in
`(saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).tiles`. -/
theorem balStripedSet_tiles_subset_saturatedStripedSet
    {I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)} {A B C D : ℤ × ℤ}
    (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1)
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ z₀ : ℝ)
    (hwest : ∀ n : ℤ × ℤ, (balDefaultTiling A B C D α β y₀ z₀ n).west ∈ I₀ ∪ I₁)
    (hsouth : ∀ n : ℤ × ℤ, (balDefaultTiling A B C D α β y₀ z₀ n).south ∈ J₀ ∪ J₁) :
    (balStripedSet A B C D α β y₀ z₀).tiles ⊆
      (saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁).tiles := by
  rw [tiles_balStripedSet, tiles_saturatedStripedSet]
  rintro _ ⟨n, rfl⟩
  let w := balDefaultTiling A B C D α β y₀ z₀
  have heast_mem : (w n).east ∈ I₀ ∪ I₁ := by
    have heq : (w n).east = (w (n.1 + 1, n.2)).west := rfl
    exact heq ▸ hwest (n.1 + 1, n.2)
  have hnorth_mem : (w n).north ∈ J₀ ∪ J₁ := by
    have heq : (w n).north = (w (n.1, n.2 + 1)).south := rfl
    exact heq ▸ hsouth (n.1, n.2 + 1)
  have hsum := balColorProj_sum_balDefaultTiling A B C D hα hβ y₀ z₀ n
  rw [Finset.mem_coe, mem_saturatedTileFinset]
  rcases balDigit_eq_zero_or_one hα n.1 with hi | hi <;>
    rcases balDigit_eq_zero_or_one hβ n.2 with hj | hj
  · refine Or.inl (mem_saturatedPartFinset_iff_balColorProj.mpr ⟨?_, ?_, ?_, ?_, ?_⟩)
    · exact mem_left_of_mem_union_fst_zero hI₁ heast_mem hj
    · exact mem_left_of_mem_union_fst_zero hJ₁ hnorth_mem hi
    · exact mem_left_of_mem_union_fst_zero hI₁ (hwest n) hj
    · exact mem_left_of_mem_union_fst_zero hJ₁ (hsouth n) hi
    · simpa [hi, hj] using hsum
  · refine Or.inr (Or.inl (mem_saturatedPartFinset_iff_balColorProj.mpr ⟨?_, ?_, ?_, ?_, ?_⟩))
    · exact mem_right_of_mem_union_fst_one hI₀ heast_mem hj
    · exact mem_left_of_mem_union_fst_zero hJ₁ hnorth_mem hi
    · exact mem_right_of_mem_union_fst_one hI₀ (hwest n) hj
    · exact mem_left_of_mem_union_fst_zero hJ₁ (hsouth n) hi
    · simpa [hi, hj] using hsum
  · refine Or.inr (Or.inr (Or.inl
      (mem_saturatedPartFinset_iff_balColorProj.mpr ⟨?_, ?_, ?_, ?_, ?_⟩)))
    · exact mem_left_of_mem_union_fst_zero hI₁ heast_mem hj
    · exact mem_right_of_mem_union_fst_one hJ₀ hnorth_mem hi
    · exact mem_left_of_mem_union_fst_zero hI₁ (hwest n) hj
    · exact mem_right_of_mem_union_fst_one hJ₀ (hsouth n) hi
    · simpa [hi, hj] using hsum
  · refine Or.inr (Or.inr (Or.inr
      (mem_saturatedPartFinset_iff_balColorProj.mpr ⟨?_, ?_, ?_, ?_, ?_⟩)))
    · exact mem_right_of_mem_union_fst_one hI₀ heast_mem hj
    · exact mem_right_of_mem_union_fst_one hJ₀ hnorth_mem hi
    · exact mem_right_of_mem_union_fst_one hI₀ (hwest n) hj
    · exact mem_right_of_mem_union_fst_one hJ₀ (hsouth n) hi
    · simpa [hi, hj] using hsum

/-- When `balDefaultTiling A B C D α β y₀ z₀`'s West and South edges lie in `I₀ ∪ I₁` and
`J₀ ∪ J₁`, `balDefaultTiling` is a valid tiling of `saturatedStripedSet` with vertical stripe
density `α` and horizontal stripe density `β`. -/
theorem saturatedStripedSet_admits_balDefaultTiling
    {I₀ I₁ J₀ J₁ : Finset (ℤ × ℤ × ℤ)} {A B C D : ℤ × ℤ}
    (hI₀ : ∀ x ∈ I₀, x.1 = 0) (hI₁ : ∀ x ∈ I₁, x.1 = 1)
    (hJ₀ : ∀ y ∈ J₀, y.1 = 0) (hJ₁ : ∀ y ∈ J₁, y.1 = 1)
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (y₀ z₀ : ℝ)
    (hwest : ∀ n : ℤ × ℤ, (balDefaultTiling A B C D α β y₀ z₀ n).west ∈ I₀ ∪ I₁)
    (hsouth : ∀ n : ℤ × ℤ, (balDefaultTiling A B C D α β y₀ z₀ n).south ∈ J₀ ∪ J₁) :
    let S := saturatedStripedSet I₀ I₁ J₀ J₁ A B C D hI₀ hI₁ hJ₀ hJ₁
    let w := balDefaultTiling A B C D α β y₀ z₀
    IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β := by
  dsimp only
  have hsub := balStripedSet_tiles_subset_saturatedStripedSet
    hI₀ hI₁ hJ₀ hJ₁ hα hβ y₀ z₀ hwest hsouth
  have hw := isWangTiling_balDefaultTiling A B C D α β y₀ z₀
  exact ⟨hw.mono hsub,
    hasVertStripeDensity_of_tiles_subset hsub rfl hw
      (hasVertStripeDensity_balDefaultTiling A B C D hα β y₀ z₀),
    hasHorizStripeDensity_of_tiles_subset hsub rfl hw
      (hasHorizStripeDensity_balDefaultTiling A B C D α hβ y₀ z₀)⟩

/-- Explicit finite `Finset` enclosing horizontal unstriped edge colors of `balDefaultTiling` for
arbitrary initial offset `z₀`. -/
noncomputable def balEnclosingHZeros (A B C D : ℤ × ℤ) (β z₀ : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({0} : Finset ℤ) ×ˢ carryFinset (A.1 - C.1) ×ˢ
    balDigitFinset z₀ (balSigma2 C D β) (balTau2 A B β)

theorem balEnclosingHZeros_def (A B C D : ℤ × ℤ) (β z₀ : ℝ) :
    balEnclosingHZeros A B C D β z₀ =
      ({0} : Finset ℤ) ×ˢ carryFinset (A.1 - C.1) ×ˢ
        balDigitFinset z₀ (balSigma2 C D β) (balTau2 A B β) := rfl

/-- Explicit finite `Finset` enclosing horizontal striped edge colors of `balDefaultTiling` for
arbitrary initial offset `z₀`. -/
noncomputable def balEnclosingHOnes (A B C D : ℤ × ℤ) (β z₀ : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({1} : Finset ℤ) ×ˢ carryFinset (B.1 - D.1) ×ˢ
    balDigitFinset z₀ (balSigma2 C D β) (balTau2 A B β)

theorem balEnclosingHOnes_def (A B C D : ℤ × ℤ) (β z₀ : ℝ) :
    balEnclosingHOnes A B C D β z₀ =
      ({1} : Finset ℤ) ×ˢ carryFinset (B.1 - D.1) ×ˢ
        balDigitFinset z₀ (balSigma2 C D β) (balTau2 A B β) := rfl

/-- Explicit finite `Finset` enclosing vertical unstriped edge colors of `balDefaultTiling` for
arbitrary initial offset `y₀`. -/
noncomputable def balEnclosingVZeros (A B C D : ℤ × ℤ) (α y₀ : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({0} : Finset ℤ) ×ˢ balDigitFinset y₀ (balSigma1 B D α) (balTau1 A C α) ×ˢ
    carryFinset (A.2 - B.2)

theorem balEnclosingVZeros_def (A B C D : ℤ × ℤ) (α y₀ : ℝ) :
    balEnclosingVZeros A B C D α y₀ =
      ({0} : Finset ℤ) ×ˢ balDigitFinset y₀ (balSigma1 B D α) (balTau1 A C α) ×ˢ
        carryFinset (A.2 - B.2) := rfl

/-- Explicit finite `Finset` enclosing vertical striped edge colors of `balDefaultTiling` for
arbitrary initial offset `y₀`. -/
noncomputable def balEnclosingVOnes (A B C D : ℤ × ℤ) (α y₀ : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({1} : Finset ℤ) ×ˢ balDigitFinset y₀ (balSigma1 B D α) (balTau1 A C α) ×ˢ
    carryFinset (C.2 - D.2)

theorem balEnclosingVOnes_def (A B C D : ℤ × ℤ) (α y₀ : ℝ) :
    balEnclosingVOnes A B C D α y₀ =
      ({1} : Finset ℤ) ×ˢ balDigitFinset y₀ (balSigma1 B D α) (balTau1 A C α) ×ˢ
        carryFinset (C.2 - D.2) := rfl

/-- Every color in `balEnclosingHZeros` has stripe bit `0`. -/
theorem fst_of_mem_balEnclosingHZeros {A B C D : ℤ × ℤ} {β z₀ : ℝ}
    {x : ℤ × ℤ × ℤ} (hx : x ∈ balEnclosingHZeros A B C D β z₀) : x.1 = 0 :=
  Finset.mem_singleton.mp (Finset.mem_product.mp hx).1

/-- Every color in `balEnclosingHOnes` has stripe bit `1`. -/
theorem fst_of_mem_balEnclosingHOnes {A B C D : ℤ × ℤ} {β z₀ : ℝ}
    {x : ℤ × ℤ × ℤ} (hx : x ∈ balEnclosingHOnes A B C D β z₀) : x.1 = 1 :=
  Finset.mem_singleton.mp (Finset.mem_product.mp hx).1

/-- Every color in `balEnclosingVZeros` has stripe bit `0`. -/
theorem fst_of_mem_balEnclosingVZeros {A B C D : ℤ × ℤ} {α y₀ : ℝ}
    {y : ℤ × ℤ × ℤ} (hy : y ∈ balEnclosingVZeros A B C D α y₀) : y.1 = 0 :=
  Finset.mem_singleton.mp (Finset.mem_product.mp hy).1

/-- Every color in `balEnclosingVOnes` has stripe bit `1`. -/
theorem fst_of_mem_balEnclosingVOnes {A B C D : ℤ × ℤ} {α y₀ : ℝ}
    {y : ℤ × ℤ × ℤ} (hy : y ∈ balEnclosingVOnes A B C D α y₀) : y.1 = 1 :=
  Finset.mem_singleton.mp (Finset.mem_product.mp hy).1

/-- Effective saturated striped Wang tile set associated with `(A, B, C, D, α, β, y₀, z₀)` built
from `balEnclosingHZeros`, `balEnclosingHOnes`, `balEnclosingVZeros`, and `balEnclosingVOnes`. -/
noncomputable def effectiveBalStripedSet (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) :=
  saturatedStripedSet
    (balEnclosingHZeros A B C D β z₀)
    (balEnclosingHOnes A B C D β z₀)
    (balEnclosingVZeros A B C D α y₀)
    (balEnclosingVOnes A B C D α y₀)
    A B C D
    (fun _ hx ↦ fst_of_mem_balEnclosingHZeros hx)
    (fun _ hx ↦ fst_of_mem_balEnclosingHOnes hx)
    (fun _ hy ↦ fst_of_mem_balEnclosingVZeros hy)
    (fun _ hy ↦ fst_of_mem_balEnclosingVOnes hy)

theorem effectiveBalStripedSet_def (A B C D : ℤ × ℤ) (α β y₀ z₀ : ℝ) :
    effectiveBalStripedSet A B C D α β y₀ z₀ =
      saturatedStripedSet
        (balEnclosingHZeros A B C D β z₀)
        (balEnclosingHOnes A B C D β z₀)
        (balEnclosingVZeros A B C D α y₀)
        (balEnclosingVOnes A B C D α y₀)
        A B C D
        (fun _ hx ↦ fst_of_mem_balEnclosingHZeros hx)
        (fun _ hx ↦ fst_of_mem_balEnclosingHOnes hx)
        (fun _ hy ↦ fst_of_mem_balEnclosingVZeros hy)
        (fun _ hy ↦ fst_of_mem_balEnclosingVOnes hy) := rfl

/-- Under `α, β ∈ [0, 1]` solving `quadEval ... α β = (0, 0)`, every tile of
`balStripedSet A B C D α β y₀ z₀` belongs to `effectiveBalStripedSet A B C D α β y₀ z₀`. -/
theorem balStripedSet_tiles_subset_effectiveBalStripedSet {A B C D : ℤ × ℤ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0))
    (y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).tiles ⊆
      (effectiveBalStripedSet A B C D α β y₀ z₀).tiles := by
  have havg1 := balSigma1_mul_add_balTau1_mul hsol
  have havg2 := balSigma2_mul_add_balTau2_mul hsol
  rw [effectiveBalStripedSet_def]
  refine balStripedSet_tiles_subset_saturatedStripedSet
    (fun _ hx ↦ fst_of_mem_balEnclosingHZeros hx)
    (fun _ hx ↦ fst_of_mem_balEnclosingHOnes hx)
    (fun _ hy ↦ fst_of_mem_balEnclosingVZeros hy)
    (fun _ hy ↦ fst_of_mem_balEnclosingVOnes hy) hα hβ y₀ z₀
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [Finset.mem_union, balEnclosingHZeros_def, balEnclosingHOnes_def]
    rcases balDigit_eq_zero_or_one hβ n.2 with hj | hj
    · refine Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hj, Finset.mem_product.mpr
        ⟨balCarry_mem_carryFinset_of_balDigit_eq_zero y₀ α A.1 B.1 C.1 D.1 n.1 hj,
          balDigit_balSeq_mem_balDigitFinset havg2 z₀ n.2 n.1⟩⟩)
    · refine Or.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hj, Finset.mem_product.mpr
        ⟨balCarry_mem_carryFinset_of_balDigit_eq_one y₀ α A.1 B.1 C.1 D.1 n.1 hj,
          balDigit_balSeq_mem_balDigitFinset havg2 z₀ n.2 n.1⟩⟩)
  · rw [Finset.mem_union, balEnclosingVZeros_def, balEnclosingVOnes_def]
    rcases balDigit_eq_zero_or_one hα n.1 with hi | hi
    · refine Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi, Finset.mem_product.mpr
        ⟨balDigit_balSeq_mem_balDigitFinset havg1 y₀ n.1 n.2,
          balCarry_mem_carryFinset_of_balDigit_eq_zero z₀ β A.2 C.2 B.2 D.2 n.2 hi⟩⟩)
    · refine Or.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi, Finset.mem_product.mpr
        ⟨balDigit_balSeq_mem_balDigitFinset havg1 y₀ n.1 n.2,
          balCarry_mem_carryFinset_of_balDigit_eq_one z₀ β A.2 C.2 B.2 D.2 n.2 hi⟩⟩)

/-- For `α, β ∈ [0, 1]` solving `quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β =
(0, 0)`, the tile set `(balStripedSet A B C D α β y₀ z₀).tiles` is finite for every `y₀, z₀ : ℝ`. -/
theorem finite_tiles_balStripedSet {A B C D : ℤ × ℤ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0))
    (y₀ z₀ : ℝ) :
    (balStripedSet A B C D α β y₀ z₀).tiles.Finite :=
  (finite_tiles_saturatedStripedSet _ _ _ _ A B C D _ _ _ _).subset
    (balStripedSet_tiles_subset_effectiveBalStripedSet hα hβ hsol y₀ z₀)

/-- Complete property bundle for `balStripedSet A B C D α β y₀ z₀` and `balDefaultTiling` under a
solution `(α, β) ∈ [0, 1]^2` to the quadrilateral equation. -/
theorem balStripedSet_spec {A B C D : ℤ × ℤ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0))
    (y₀ z₀ : ℝ) :
    let S := balStripedSet A B C D α β y₀ z₀
    let w := balDefaultTiling A B C D α β y₀ z₀
    S.tiles.Finite ∧ IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧
      S.HasHorizStripeDensity w β ∧
      S.DeterminesQuadWith balColorProj balColorProj
        (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  ⟨finite_tiles_balStripedSet hα hβ hsol y₀ z₀,
    isWangTiling_balDefaultTiling A B C D α β y₀ z₀,
    hasVertStripeDensity_balDefaultTiling A B C D hα β y₀ z₀,
    hasHorizStripeDensity_balDefaultTiling A B C D α hβ y₀ z₀,
    determinesQuadWith_balStripedSet A B C D hα hβ y₀ z₀⟩

/-- Complete property bundle for the effective saturated enclosure `effectiveBalStripedSet` under
a solution `(α, β) ∈ [0, 1]^2` to the quadrilateral equation. -/
theorem effectiveBalStripedSet_spec {A B C D : ℤ × ℤ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0))
    (y₀ z₀ : ℝ) :
    let S := effectiveBalStripedSet A B C D α β y₀ z₀
    let w := balDefaultTiling A B C D α β y₀ z₀
    S.tiles.Finite ∧ IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧
      S.HasHorizStripeDensity w β ∧
      S.DeterminesQuadWith balColorProj balColorProj
        (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  dsimp only
  have hsub := balStripedSet_tiles_subset_effectiveBalStripedSet hα hβ hsol y₀ z₀
  have hw := isWangTiling_balDefaultTiling A B C D α β y₀ z₀
  exact ⟨finite_tiles_saturatedStripedSet _ _ _ _ A B C D _ _ _ _,
    hw.mono hsub,
    hasVertStripeDensity_of_tiles_subset hsub rfl hw
      (hasVertStripeDensity_balDefaultTiling A B C D hα β y₀ z₀),
    hasHorizStripeDensity_of_tiles_subset hsub rfl hw
      (hasHorizStripeDensity_balDefaultTiling A B C D α hβ y₀ z₀),
    determinesQuadWith_saturatedStripedSet _ _ _ _ A B C D _ _ _ _⟩

/-- For every integer quadrilateral `A, B, C, D : ℤ × ℤ` and every solution `α, β ∈ [0, 1]` to
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`, there exists a finite
striped Wang tile set admitting a valid tiling with vertical stripe density `α` and horizontal
stripe density `β` that determines the quadrilateral `ABDC`. -/
theorem exists_finite_stripedWangSet_of_quadEval_eq_zero (A B C D : ℤ × ℤ) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    ∃ S : StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
      S.tiles.Finite ∧
      (∃ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
        IsWangTiling S.tiles w ∧
        S.HasVertStripeDensity w α ∧
        S.HasHorizStripeDensity w β) ∧
      S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  ⟨balStripedSet A B C D α β 0 0,
    finite_tiles_balStripedSet hα hβ hsol 0 0,
    ⟨balDefaultTiling A B C D α β 0 0,
      isWangTiling_balDefaultTiling A B C D α β 0 0,
      hasVertStripeDensity_balDefaultTiling A B C D hα β 0 0,
      hasHorizStripeDensity_balDefaultTiling A B C D α hβ 0 0⟩,
    determinesQuad_balStripedSet A B C D hα hβ 0 0⟩


end Papers.arxiv_2606_24693
