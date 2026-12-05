module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.TriangularDomino
public import PaperLib.Combinatorics.SimpleGraph.Districting.Locking
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Recombination Invariants of Domino Tilings on the Triangular Lattice

This module formalizes Appendix A (`\label{sec:invariants}`,
`Connectivity_full_revision.tex:1058-1169`) of `arXiv:2606.10152v2`:

1. **General tile modules, ReCom vectors, and recombination invariants
   (`Connectivity_full_revision.tex:1064-1121`)**:
   - `TileModule R T` (`T → R`), `reComVec R t₁ t₂ t₃ t₄` (`e_{t₁} + e_{t₂} - e_{t₃} - e_{t₄}`),
     `IsReComVector R tileOf`, `reComInvariantSubmodule R tileOf` (`I_R(T)`), and
     `tilingCountVec R tileOf P` (the `T`-indexed count vector of a domino tiling `P`).
   - **Metagraph component invariance (`Connectivity_full_revision.tex:1116-1121`)**:
     `dotProduct_tilingCountVec_eq_of_reachable` proves that if two `2`-districtings `P` and `P'`
     lie in the same connected component of `triangularLatticeGraph.reComMetagraph Reg 2`, then
     `u ⬝ᵥ tilingCountVec R tileOf P.1 = u ⬝ᵥ tilingCountVec R tileOf P'.1` for every
     `u ∈ reComInvariantSubmodule R tileOf`, and `not_reachable_of_dotProduct_ne` states the
     contrapositive obstruction criterion.
2. **Three domino orientation types `T = TriangularDominoDir`
   (`Connectivity_full_revision.tex:1132-1135`)**:
   - Over `ℤ`: `reComInvariantSubmodule_int_dir` proves
     `reComInvariantSubmodule ℤ triangularDominoDir = Submodule.span ℤ {fun _ ↦ (1 : ℤ)}`
     (multiples of `(1, 1, 1)`).
   - Over `ZMod 2`: `reComInvariantSubmodule_zmod2_dir` and
     `finrank_reComInvariantSubmodule_zmod2_dir` prove
     `reComInvariantSubmodule (ZMod 2) triangularDominoDir = ⊤` with `Module.finrank = 3` and
     basis `(1, 0, 0), (0, 1, 0), (0, 0, 1)`; `tilingCountVec_zmod2_dir_eq` proves that every finite
     region `Reg : Finset (ℤ × ℤ)` has a single parity class across all domino tilings (independent
     of ReCom reachability).
3. **Twelve base-parity domino types `ParityDominoTile`
   (`Connectivity_full_revision.tex:1136-1166`)**:
   - `dominoWhiteDotCell`, `dominoObliqueCoords`, and `parityTileType` encode the `12` parity-typed
     dominoes `T_{ℤ₂}` distinguishing `(u mod 2, v mod 2)` of the white-dot base hexagon in Figure
     `fig:domino_centers` (`a = .nwSe` at its NW cell, `b = .ns` at its S cell, `c = .neSw` at its
     SW cell, in oblique coordinates `(u, v) = (q.2, q.2 - q.1)`).
   - Over `ℝ`: `reComInvariantSubmodule_real_parity`, `linearIndependent_parityRealBasisVec`, and
     `finrank_reComInvariantSubmodule_real_parity` prove `Module.finrank ℝ (I_ℝ(T_{ℤ₂})) = 4` with
     the exact `4`-element basis of `Connectivity_full_revision.tex:1153-1157`.
   - Over `ZMod 2`: `reComInvariantSubmodule_zmod2_parity`, `linearIndependent_parityZMod2BasisVec`,
     and `finrank_reComInvariantSubmodule_zmod2_parity` prove `Module.finrank (ZMod 2)
     (I_{ℤ₂}(T_{ℤ₂})) = 6` with an explicit `6`-element basis containing items 1–4 of
     `Connectivity_full_revision.tex:1161-1164` together with the two missing parity invariants
     (`#b_{v odd} + #c_{v odd}` and `#a_{u+v odd} + #c_{u+v odd}`, whose sum yields repaired
     item 5 `repairedParityZMod2Item5`).

## Main declarations

- `Papers.arxiv_2606_10152.TileModule`, `Papers.arxiv_2606_10152.reComVec`,
  `Papers.arxiv_2606_10152.IsReComVector`, `Papers.arxiv_2606_10152.reComInvariantSubmodule`,
  `Papers.arxiv_2606_10152.tilingCountVec`
- `Papers.arxiv_2606_10152.dotProduct_tilingCountVec_eq_of_reachable`,
  `Papers.arxiv_2606_10152.not_reachable_of_dotProduct_ne`
- `Papers.arxiv_2606_10152.reComInvariantSubmodule_int_dir`,
  `Papers.arxiv_2606_10152.reComInvariantSubmodule_zmod2_dir`,
  `Papers.arxiv_2606_10152.finrank_reComInvariantSubmodule_zmod2_dir`,
  `Papers.arxiv_2606_10152.tilingCountVec_zmod2_dir_eq`
- `Papers.arxiv_2606_10152.ParityDominoTile`, `Papers.arxiv_2606_10152.parityTileType`,
  `Papers.arxiv_2606_10152.parityRealBasisVec`,
  `Papers.arxiv_2606_10152.linearIndependent_parityRealBasisVec`,
  `Papers.arxiv_2606_10152.reComInvariantSubmodule_real_parity`,
  `Papers.arxiv_2606_10152.finrank_reComInvariantSubmodule_real_parity`
- `Papers.arxiv_2606_10152.parityZMod2BasisVec`,
  `Papers.arxiv_2606_10152.linearIndependent_parityZMod2BasisVec`,
  `Papers.arxiv_2606_10152.reComInvariantSubmodule_zmod2_parity`,
  `Papers.arxiv_2606_10152.finrank_reComInvariantSubmodule_zmod2_parity`,
  `Papers.arxiv_2606_10152.repairedParityZMod2Item5`,
  `Papers.arxiv_2606_10152.repairedParityZMod2Item5_mem`,
  `Papers.arxiv_2606_10152.literalParityZMod2Item5`,
  `Papers.arxiv_2606_10152.not_mem_reComInvariantSubmodule_literalParityZMod2Item5`,
  `Papers.arxiv_2606_10152.exists_adj_tilings_literalParityZMod2Item5_ne`

## Source correspondence

- `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`):
  - Appendix A.1 (`Connectivity_full_revision.tex:1064-1121`): `TileModule`, `reComVec`,
    `IsReComVector`, `reComInvariantSubmodule`, `tilingCountVec`,
    `dotProduct_tilingCountVec_eq_of_reachable`, `not_reachable_of_dotProduct_ne`.
  - Appendix A.3, 3-tile invariants (`Connectivity_full_revision.tex:1132-1135`):
    `reComInvariantSubmodule_int_dir`, `reComInvariantSubmodule_zmod2_dir`,
    `finrank_reComInvariantSubmodule_zmod2_dir`, `tilingCountVec_zmod2_dir_eq`.
  - Appendix A.3, 12-tile invariants over `ℝ` (`Connectivity_full_revision.tex:1136-1157`):
    `ParityDominoTile`, `dominoWhiteDotCell`,
    `dominoObliqueCoords`, `parityTileType`, `parityRealBasisVec`,
    `linearIndependent_parityRealBasisVec`, `reComInvariantSubmodule_real_parity`,
    `finrank_reComInvariantSubmodule_real_parity`.
  - Appendix A.3, 12-tile invariants over `ℤ₂` (`Connectivity_full_revision.tex:1159-1166`):
    `parityZMod2BasisVec`, `linearIndependent_parityZMod2BasisVec`,
    `reComInvariantSubmodule_zmod2_parity`, `finrank_reComInvariantSubmodule_zmod2_parity`,
    `repairedParityZMod2Item5`, `repairedParityZMod2Item5_mem`, `literalParityZMod2Item5`,
    `not_mem_reComInvariantSubmodule_literalParityZMod2Item5`,
    `exists_adj_tilings_literalParityZMod2Item5_ne`.

## Formalization notes

- In `arXiv:2606.10152v2`, Appendix A.3 (`Connectivity_full_revision.tex:1159-1166`), the text
  states that `I_{ℤ₂}(T_{ℤ₂})` has dimension `5` and lists five basis vectors, with item 5
  (`Connectivity_full_revision.tex:1165`) written as the parity of
  `#a_{u+v odd} + #b_{u+v even} + #c_{u odd}`. Over `𝔽₂`, the `12 × 12` ReCom matrix on
  `T_{ℤ₂}` actually has rank `6` (`2`-torsion in the integer cokernel drops the rank from `8`
  over `ℝ` to `6` over `𝔽₂`), so `dim_{𝔽₂} I_{ℤ₂}(T_{ℤ₂}) = 6`
  (`finrank_reComInvariantSubmodule_zmod2_parity`), spanned by items 1–4 together with
  `#b_{v odd} + #c_{v odd}` and `#a_{u+v odd} + #c_{u+v odd}` (whose sum is the repaired item 5
  `#a_{u+v odd} + #b_{v odd} + #c_{u odd}`, `repairedParityZMod2Item5_mem`). Moreover, the literal
  item-5 functional of `Connectivity_full_revision.tex:1165` is not ReCom-invariant: on the
  `4`-cell unit diamond `triangularDiamondNsNwSe (0, 0) = {(0, 0), (0, 1), (1, 1), (1, 2)}`, the
  ReCom flip between its two `.ns` (`b`) dominoes and its two `.nwSe` (`a`) dominoes changes
  `literalParityZMod2Item5` from `1` to `0`
  (`not_mem_reComInvariantSubmodule_literalParityZMod2Item5`,
  `exists_adj_tilings_literalParityZMod2Item5_ne`).
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-! ### 1. Tile Modules, ReCom Vectors, and Metagraph Component Invariants -/

section GeneralInvariants

/-- The `R`-module `R(T)` of formal `R`-linear combinations of tiles in `T`, represented on a
finite tile index type `T` as functions `T → R` (`Connectivity_full_revision.tex:1069-1071`). -/
abbrev TileModule (R : Type*) (T : Type*) : Type _ := T → R

/-- The signed combination `e_{t₁} + e_{t₂} - e_{t₃} - e_{t₄} ∈ R(T)` associated with replacing
two tiles of types `t₁, t₂` by two tiles of types `t₃, t₄`
(`Connectivity_full_revision.tex:1099-1105`). -/
def reComVec (R : Type*) [Ring R] {T : Type*} [DecidableEq T] (t₁ t₂ t₃ t₄ : T) : T → R :=
  Pi.single t₁ 1 + Pi.single t₂ 1 - Pi.single t₃ 1 - Pi.single t₄ 1

/-- Definitional unfolding of `reComVec`. -/
theorem reComVec_def (R : Type*) [Ring R] {T : Type*} [DecidableEq T] (t₁ t₂ t₃ t₄ : T) :
    reComVec R t₁ t₂ t₃ t₄ =
      Pi.single t₁ 1 + Pi.single t₂ 1 - Pi.single t₃ 1 - Pi.single t₄ 1 := by
  rfl

@[simp]
theorem dotProduct_reComVec (R : Type*) [CommRing R] {T : Type*} [Fintype T] [DecidableEq T]
    (f : T → R) (t₁ t₂ t₃ t₄ : T) :
    f ⬝ᵥ reComVec R t₁ t₂ t₃ t₄ = f t₁ + f t₂ - f t₃ - f t₄ := by
  simp [reComVec_def, dotProduct_sub, dotProduct_add]

private def mkPairFinpartition {Reg : Finset (ℤ × ℤ)} (A B : Finset (ℤ × ℤ))
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = Reg) :
    Finpartition Reg where
  parts := {A, B}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hXY rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hXY rfl).elim
  sup_parts := by rw [Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq, hu]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hA.ne_empty rfl
    · exact hB.ne_empty rfl

@[simp]
private lemma mkPairFinpartition_parts {Reg : Finset (ℤ × ℤ)} (A B : Finset (ℤ × ℤ))
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = Reg) :
    (mkPairFinpartition A B hA hB hd hu).parts = {A, B} :=
  rfl

private lemma isTiling_mkPairFinpartition {Reg A B : Finset (ℤ × ℤ)}
    (hA : IsTriangularDomino A) (hB : IsTriangularDomino B)
    (hd : Disjoint A B) (hu : A ∪ B = Reg) :
    IsTriangularDominoTiling Reg (mkPairFinpartition A B hA.nonempty hB.nonempty hd hu) := by
  intro D hD
  rw [mkPairFinpartition_parts] at hD
  rcases Finset.mem_insert.mp hD with rfl | hD'
  · exact hA
  · exact Finset.mem_singleton.mp hD' ▸ hB

/-- A vector `α : T → R` is a *ReCom vector* with respect to a domino tile-typing map
`tileOf : Finset (ℤ × ℤ) → T` if there exist two disjoint dominoes `D₁, D₂` in
`triangularLatticeGraph` whose union `D₁ ∪ D₂` re-splits into two distinct disjoint dominoes
`{D₁, D₂} ≠ {D₃, D₄}`) such that
`α = reComVec R (tileOf D₁) (tileOf D₂) (tileOf D₃) (tileOf D₄)`
(`Connectivity_full_revision.tex:1099-1105`). -/
def IsReComVector (R : Type*) [Ring R] {T : Type*} [DecidableEq T]
    (tileOf : Finset (ℤ × ℤ) → T) (α : T → R) : Prop :=
  ∃ D₁ D₂ D₃ D₄ : Finset (ℤ × ℤ),
    IsTriangularDomino D₁ ∧ IsTriangularDomino D₂ ∧ Disjoint D₁ D₂ ∧
    IsTriangularDomino D₃ ∧ IsTriangularDomino D₄ ∧ Disjoint D₃ D₄ ∧
    D₁ ∪ D₂ = D₃ ∪ D₄ ∧ ({D₁, D₂} : Finset (Finset (ℤ × ℤ))) ≠ {D₃, D₄} ∧
    α = reComVec R (tileOf D₁) (tileOf D₂) (tileOf D₃) (tileOf D₄)

/-- Definitional unfolding of `IsReComVector`. -/
theorem isReComVector_def (R : Type*) [Ring R] {T : Type*} [DecidableEq T]
    (tileOf : Finset (ℤ × ℤ) → T) (α : T → R) :
    IsReComVector R tileOf α =
      ∃ D₁ D₂ D₃ D₄ : Finset (ℤ × ℤ),
        IsTriangularDomino D₁ ∧ IsTriangularDomino D₂ ∧ Disjoint D₁ D₂ ∧
        IsTriangularDomino D₃ ∧ IsTriangularDomino D₄ ∧ Disjoint D₃ D₄ ∧
        D₁ ∪ D₂ = D₃ ∪ D₄ ∧ ({D₁, D₂} : Finset (Finset (ℤ × ℤ))) ≠ {D₃, D₄} ∧
        α = reComVec R (tileOf D₁) (tileOf D₂) (tileOf D₃) (tileOf D₄) := by
  rfl

/-- Equivalent `4`-cycle vertex characterization of `IsReComVector`: `α` is a ReCom vector iff it
comes from swapping opposite edges `{a, b}, {c, d}` and `{a, c}, {b, d}` of an induced `4`-cycle
in `SimpleGraph.triangularLatticeGraph`. -/
theorem isReComVector_iff_four_cycle (R : Type*) [Ring R] {T : Type*} [DecidableEq T]
    (tileOf : Finset (ℤ × ℤ) → T) {α : T → R} :
    IsReComVector R tileOf α ↔
      ∃ a b c d : ℤ × ℤ,
        triangularLatticeGraph.Adj a b ∧ triangularLatticeGraph.Adj c d ∧
        Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d} ∧
        triangularLatticeGraph.Adj a c ∧ triangularLatticeGraph.Adj b d ∧
        α = reComVec R (tileOf {a, b}) (tileOf {c, d}) (tileOf {a, c}) (tileOf {b, d}) := by
  constructor
  · rintro ⟨D₁, D₂, D₃, D₄, h₁, h₂, hdisj₁₂, h₃, h₄, hdisj₃₄, hunion, hne, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := h₁
    obtain ⟨c, d, hcd, rfl⟩ := h₂
    let P := mkPairFinpartition D₃ D₄ h₃.nonempty h₄.nonempty hdisj₃₄ hunion.symm
    have hPtiling : IsTriangularDominoTiling (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) P :=
      isTiling_mkPairFinpartition h₃ h₄ hdisj₃₄ hunion.symm
    have hPne : P.parts ≠ {{a, b}, {c, d}} := fun h ↦ hne h.symm
    have extract_pair : ∀ {X Y U V : Finset (ℤ × ℤ)}, X ≠ Y →
        ({X, Y} : Finset (Finset (ℤ × ℤ))) = {U, V} →
        (X = U ∧ Y = V) ∨ (X = V ∧ Y = U) := fun {X Y U V} hXY hEq ↦ by
      have hX : X = U ∨ X = V := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (hEq ▸ Finset.mem_insert_self X {Y} : X ∈ ({U, V} : Finset (Finset (ℤ × ℤ))))
      have hY : Y = U ∨ Y = V := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Y) :
            Y ∈ ({U, V} : Finset (Finset (ℤ × ℤ))))
      rcases hX with rfl | rfl <;> rcases hY with hY | hY
      · exact (hXY hY.symm).elim
      · exact .inl ⟨rfl, hY⟩
      · exact .inr ⟨rfl, hY⟩
      · exact (hXY hY.symm).elim
    have hD₃₄ne : D₃ ≠ D₄ := fun h ↦ by
      obtain ⟨x, hx⟩ := h₃.nonempty
      exact Finset.disjoint_left.mp hdisj₃₄ hx (h ▸ hx)
    rcases (triangularDomino_diamond_flip_classification hab hcd hdisj₁₂ hPtiling hPne).1 with
      ⟨hparts, hac, hbd, -⟩ | ⟨hparts, had, hbc, -⟩
    · rcases extract_pair hD₃₄ne hparts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, b, c, d, hab, hcd, hdisj₁₂, hac, hbd, rfl⟩
      · refine ⟨b, a, d, c, hab.symm, hcd.symm, ?_, hbd, hac, ?_⟩
        · simpa [Finset.pair_comm] using hdisj₁₂
        · simp only [Finset.pair_comm b a, Finset.pair_comm d c, reComVec_def]
    · rcases extract_pair hD₃₄ne hparts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨a, b, d, c, hab, hcd.symm, ?_, had, hbc, ?_⟩
        · simpa [Finset.pair_comm c d] using hdisj₁₂
        · rw [Finset.pair_comm d c]
      · refine ⟨b, a, c, d, hab.symm, hcd, ?_, hbc, had, ?_⟩
        · simpa [Finset.pair_comm b a] using hdisj₁₂
        · simp only [Finset.pair_comm b a, reComVec_def]
  · rintro ⟨a, b, c, d, hab, hcd, hdisj, hac, hbd, rfl⟩
    have ha_ne_d : a ≠ d := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
    have hb_ne_c : b ≠ c := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        (Finset.mem_insert_self b {d})
    have hdisj' : Disjoint ({a, c} : Finset (ℤ × ℤ)) {b, d} := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx
      · exact hab.ne hx
      · exact ha_ne_d hx
      · exact hb_ne_c hx.symm
      · exact hcd.ne hx
    have hne : ({{a, b}, {c, d}} : Finset (Finset (ℤ × ℤ))) ≠ {{a, c}, {b, d}} := fun hEq ↦ by
      have hmem : ({a, b} : Finset (ℤ × ℤ)) ∈ ({{a, c}, {b, d}} : Finset (Finset (ℤ × ℤ))) :=
        hEq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have hb_ac : b ∈ ({a, c} : Finset (ℤ × ℤ)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_ac
        exact hb_ac.elim hab.ne.symm hb_ne_c
      · have ha_bd : a ∈ ({b, d} : Finset (ℤ × ℤ)) := h ▸ Finset.mem_insert_self a {b}
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_bd
        exact ha_bd.elim hab.ne ha_ne_d
    exact ⟨{a, b}, {c, d}, {a, c}, {b, d}, isTriangularDomino_pair_iff.mpr hab,
      isTriangularDomino_pair_iff.mpr hcd, hdisj, isTriangularDomino_pair_iff.mpr hac,
      isTriangularDomino_pair_iff.mpr hbd, hdisj', by ext x; simp; tauto, hne, rfl⟩

/-- The `R`-submodule `I_R(T) ≤ (T → R)` of *recombination invariants*
(`Connectivity_full_revision.tex:1109-1114`): vectors `f : T → R` whose dot product
`f ⬝ᵥ α = ∑ t : T, f t * α t` vanishes on every ReCom vector `α`. -/
def reComInvariantSubmodule (R : Type*) [CommRing R] {T : Type*} [Fintype T] [DecidableEq T]
    (tileOf : Finset (ℤ × ℤ) → T) : Submodule R (T → R) where
  carrier := {f : T → R | ∀ α : T → R, IsReComVector R tileOf α → f ⬝ᵥ α = 0}
  zero_mem' _ _ := zero_dotProduct _
  add_mem' {f g} hf hg α hα := by rw [add_dotProduct, hf α hα, hg α hα, add_zero]
  smul_mem' c {f} hf α hα := by rw [smul_dotProduct, hf α hα, smul_zero]

theorem mem_reComInvariantSubmodule {R : Type*} [CommRing R] {T : Type*} [Fintype T]
    [DecidableEq T] {tileOf : Finset (ℤ × ℤ) → T} {f : T → R} :
    f ∈ reComInvariantSubmodule R tileOf ↔
      ∀ α : T → R, IsReComVector R tileOf α → f ⬝ᵥ α = 0 := by
  exact Iff.rfl

/-- Tile-count indicator vector `v : T → R` of a finite partition `P : Finpartition Reg`, whose
entry at `t : T` is the number of parts `D ∈ P.parts` with `tileOf D = t`, cast into `R`
(`Connectivity_full_revision.tex:1116`). -/
def tilingCountVec (R : Type*) [Semiring R] {T : Type*} [DecidableEq T]
    (tileOf : Finset (ℤ × ℤ) → T) {Reg : Finset (ℤ × ℤ)} (P : Finpartition Reg) : T → R :=
  fun t ↦ ((P.parts.filter fun D ↦ tileOf D = t).card : R)

/-- Definitional unfolding of `tilingCountVec`. -/
theorem tilingCountVec_def (R : Type*) [Semiring R] {T : Type*} [DecidableEq T]
    (tileOf : Finset (ℤ × ℤ) → T) {Reg : Finset (ℤ × ℤ)} (P : Finpartition Reg) (t : T) :
    tilingCountVec R tileOf P t = ((P.parts.filter fun D ↦ tileOf D = t).card : R) := by
  rfl

/-- Evaluating `u ⬝ᵥ tilingCountVec R tileOf P` sums `u (tileOf D)` over all parts `D ∈ P.parts`. -/
theorem dotProduct_tilingCountVec {R : Type*} [CommSemiring R] {T : Type*} [Fintype T]
    [DecidableEq T] (tileOf : Finset (ℤ × ℤ) → T) {Reg : Finset (ℤ × ℤ)}
    (P : Finpartition Reg) (u : T → R) :
    u ⬝ᵥ tilingCountVec R tileOf P = ∑ D ∈ P.parts, u (tileOf D) := by
  simp only [dotProduct, tilingCountVec_def]
  have h1 : ∀ t : T,
      u t * ((P.parts.filter fun D ↦ tileOf D = t).card : R) =
        ∑ D ∈ P.parts, if tileOf D = t then u (tileOf D) else 0 := fun t ↦ by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    split_ifs with h <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ ↦ by simp

/-- Single-step invariance: a ReCom step in `triangularLatticeGraph.reComMetagraph Reg 2` changes
`tilingCountVec` by a ReCom vector, hence preserves `u ⬝ᵥ tilingCountVec R tileOf` for every
`u ∈ reComInvariantSubmodule R tileOf`. -/
theorem dotProduct_tilingCountVec_eq_of_adj {R : Type*} [CommRing R] {T : Type*} [Fintype T]
    [DecidableEq T] {tileOf : Finset (ℤ × ℤ) → T} {Reg : Finset (ℤ × ℤ)}
    {P₁ P₂ : {P : Finpartition Reg // triangularLatticeGraph.IsDistricting Reg 2 P}}
    (hadj : (triangularLatticeGraph.reComMetagraph Reg 2).Adj P₁ P₂)
    {u : T → R} (hu : u ∈ reComInvariantSubmodule R tileOf) :
    u ⬝ᵥ tilingCountVec R tileOf P₁.1 = u ⬝ᵥ tilingCountVec R tileOf P₂.1 := by
  obtain ⟨_, a, b, c, d, hab_mem, hcd_mem, hne_parts, hac, hbd, hparts⟩ :=
    reComMetagraph_two_adj_iff.mp hadj
  have hab : triangularLatticeGraph.Adj a b :=
    isTriangularDomino_pair_iff.mp ((isDistricting_two_iff.mp P₁.2) _ hab_mem)
  have hcd : triangularLatticeGraph.Adj c d :=
    isTriangularDomino_pair_iff.mp ((isDistricting_two_iff.mp P₁.2) _ hcd_mem)
  have hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d} :=
    P₁.1.disjoint hab_mem hcd_mem hne_parts
  have hrv : IsReComVector R tileOf
      (reComVec R (tileOf {a, b}) (tileOf {c, d}) (tileOf {a, c}) (tileOf {b, d})) :=
    (isReComVector_iff_four_cycle R tileOf).mpr ⟨a, b, c, d, hab, hcd, hdisj, hac, hbd, rfl⟩
  have hzero := hu _ hrv
  rw [dotProduct_reComVec] at hzero
  have ha_ne_d : a ≠ d := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have hac_bd_ne : ({a, c} : Finset (ℤ × ℤ)) ≠ {b, d} := fun h ↦ by
    have ha_bd : a ∈ ({b, d} : Finset (ℤ × ℤ)) := h ▸ Finset.mem_insert_self a {c}
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_bd
    exact ha_bd.elim hab.ne ha_ne_d
  let rest := (P₁.1.parts.erase {a, b}).erase {c, d}
  have notMem_rest : ∀ {X : Finset (ℤ × ℤ)}, X.Nonempty →
      X ⊆ ({a, b} : Finset (ℤ × ℤ)) ∪ {c, d} → X ∉ rest := fun {X} ⟨x, hx⟩ hsub hmem ↦ by
    have hmem' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    rcases Finset.mem_union.mp (hsub hx) with hx₁ | hx₂
    · exact Finset.disjoint_left.mp
        (P₁.1.disjoint hmem' hab_mem (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)))
        hx hx₁
    · exact Finset.disjoint_left.mp
        (P₁.1.disjoint hmem' hcd_mem (Finset.ne_of_mem_erase hmem)) hx hx₂
  have hac_not_rest : ({a, c} : Finset (ℤ × ℤ)) ∉ rest :=
    notMem_rest ⟨a, by simp⟩ (by intro x hx; simp at hx ⊢; tauto)
  have hbd_not_rest : ({b, d} : Finset (ℤ × ℤ)) ∉ rest :=
    notMem_rest ⟨b, by simp⟩ (by intro x hx; simp at hx ⊢; tauto)
  have hP₁_parts : P₁.1.parts = insert ({a, b} : Finset (ℤ × ℤ)) (insert {c, d} rest) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne_parts.symm, hcd_mem⟩),
      Finset.insert_erase hab_mem]
  have hab_not_ins : ({a, b} : Finset (ℤ × ℤ)) ∉ insert ({c, d} : Finset (ℤ × ℤ)) rest := by
    simp [hne_parts, rest]
  have hcd_not_rest : ({c, d} : Finset (ℤ × ℤ)) ∉ rest := Finset.notMem_erase _ _
  have hac_not_ins : ({a, c} : Finset (ℤ × ℤ)) ∉ insert ({b, d} : Finset (ℤ × ℤ)) rest := by
    simp [hac_bd_ne, hac_not_rest]
  rw [dotProduct_tilingCountVec, dotProduct_tilingCountVec, hP₁_parts, hparts,
    Finset.sum_insert hab_not_ins, Finset.sum_insert hcd_not_rest,
    Finset.sum_insert hac_not_ins, Finset.sum_insert hbd_not_rest]
  calc u (tileOf {a, b}) + (u (tileOf {c, d}) + ∑ x ∈ rest, u (tileOf x))
      = (u (tileOf {a, b}) + u (tileOf {c, d}) - u (tileOf {a, c}) - u (tileOf {b, d})) +
          (u (tileOf {a, c}) + (u (tileOf {b, d}) + ∑ x ∈ rest, u (tileOf x))) := by abel
    _ = u (tileOf {a, c}) + (u (tileOf {b, d}) + ∑ x ∈ rest, u (tileOf x)) := by
          rw [hzero, zero_add]

/-- **Metagraph Component Invariance** (`Connectivity_full_revision.tex:1116-1120`): if `P` and
`P'` lie in the same connected component of `triangularLatticeGraph.reComMetagraph Reg 2`, then
every recombination invariant `u ∈ reComInvariantSubmodule R tileOf` takes the same dot-product
value on `P` and `P'`. -/
theorem dotProduct_tilingCountVec_eq_of_reachable {R : Type*} [CommRing R] {T : Type*} [Fintype T]
    [DecidableEq T] {tileOf : Finset (ℤ × ℤ) → T} {Reg : Finset (ℤ × ℤ)}
    {P P' : {P : Finpartition Reg // triangularLatticeGraph.IsDistricting Reg 2 P}}
    (hreach : (triangularLatticeGraph.reComMetagraph Reg 2).Reachable P P')
    {u : T → R} (hu : u ∈ reComInvariantSubmodule R tileOf) :
    u ⬝ᵥ tilingCountVec R tileOf P.1 = u ⬝ᵥ tilingCountVec R tileOf P'.1 := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (dotProduct_tilingCountVec_eq_of_adj hadj hu).trans ih

/-- **Invariant Obstruction to Metagraph Reachability** (`Connectivity_full_revision.tex:1121`):
if some `u ∈ reComInvariantSubmodule R tileOf` distinguishes `P` and `P'`, then `P` and `P'` lie
in different connected components of `triangularLatticeGraph.reComMetagraph Reg 2`. -/
theorem not_reachable_of_dotProduct_ne {R : Type*} [CommRing R] {T : Type*} [Fintype T]
    [DecidableEq T] {tileOf : Finset (ℤ × ℤ) → T} {Reg : Finset (ℤ × ℤ)}
    {P P' : {P : Finpartition Reg // triangularLatticeGraph.IsDistricting Reg 2 P}}
    {u : T → R} (hu : u ∈ reComInvariantSubmodule R tileOf)
    (hne : u ⬝ᵥ tilingCountVec R tileOf P.1 ≠ u ⬝ᵥ tilingCountVec R tileOf P'.1) :
    ¬ (triangularLatticeGraph.reComMetagraph Reg 2).Reachable P P' :=
  fun hreach ↦ hne (dotProduct_tilingCountVec_eq_of_reachable hreach hu)

end GeneralInvariants

/-! ### 2. Three Domino Types `T = TriangularDominoDir`
(`Connectivity_full_revision.tex:1132-1135`) -/

section ThreeDominoTypes

private lemma isReComVector_dir_ns_neSw (R : Type*) [Ring R] :
    IsReComVector R triangularDominoDir (reComVec R .ns .ns .neSw .neSw) := by
  rw [isReComVector_iff_four_cycle]
  refine ⟨(0, 0), (0, 1), (1, 0), (1, 1), by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  have h1 : triangularDominoDir ({(0, 0), (0, 1)} : Finset (ℤ × ℤ)) = .ns :=
    triangularDominoDir_ns (0, 0)
  have h2 : triangularDominoDir ({(1, 0), (1, 1)} : Finset (ℤ × ℤ)) = .ns :=
    triangularDominoDir_ns (1, 0)
  have h3 : triangularDominoDir ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) = .neSw :=
    triangularDominoDir_neSw (0, 0)
  have h4 : triangularDominoDir ({(0, 1), (1, 1)} : Finset (ℤ × ℤ)) = .neSw :=
    triangularDominoDir_neSw (0, 1)
  rw [h1, h2, h3, h4]

private lemma isReComVector_dir_ns_nwSe (R : Type*) [Ring R] :
    IsReComVector R triangularDominoDir (reComVec R .ns .ns .nwSe .nwSe) := by
  rw [isReComVector_iff_four_cycle]
  refine ⟨(0, 0), (0, 1), (1, 1), (1, 2), by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  have h1 : triangularDominoDir ({(0, 0), (0, 1)} : Finset (ℤ × ℤ)) = .ns :=
    triangularDominoDir_ns (0, 0)
  have h2 : triangularDominoDir ({(1, 1), (1, 2)} : Finset (ℤ × ℤ)) = .ns :=
    triangularDominoDir_ns (1, 1)
  have h3 : triangularDominoDir ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) = .nwSe :=
    triangularDominoDir_nwSe (0, 0)
  have h4 : triangularDominoDir ({(0, 1), (1, 2)} : Finset (ℤ × ℤ)) = .nwSe :=
    triangularDominoDir_nwSe (0, 1)
  rw [h1, h2, h3, h4]

private lemma isReComVector_dir_same_pairs {R : Type*} [Ring R] {α : TriangularDominoDir → R}
    (hα : IsReComVector R triangularDominoDir α) :
    ∃ d₁ d₂ : TriangularDominoDir, α = reComVec R d₁ d₁ d₂ d₂ := by
  obtain ⟨a, b, c, d, hab, hcd, hdisj, hac, hbd, rfl⟩ :=
    (isReComVector_iff_four_cycle R triangularDominoDir).mp hα
  let P : Finpartition (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) :=
    ((exists_triangularDominoTiling_resplit_left_iff hab hcd hdisj).mpr ⟨hac, hbd⟩).choose
  have hPspec :=
    ((exists_triangularDominoTiling_resplit_left_iff hab hcd hdisj).mpr ⟨hac, hbd⟩).choose_spec
  have hne : P.parts ≠ {{a, b}, {c, d}} := by
    rw [hPspec.2]
    intro hEq
    have hmem : ({a, c} : Finset (ℤ × ℤ)) ∈ ({{a, b}, {c, d}} : Finset (Finset (ℤ × ℤ))) :=
      hEq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · have hc_ab : c ∈ ({a, b} : Finset (ℤ × ℤ)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
      rcases Finset.mem_insert.mp hc_ab with rfl | hc_b
      · exact hac.ne rfl
      · have hcb : c = b := Finset.mem_singleton.mp hc_b
        subst hcb
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
          (Finset.mem_insert_self c {d})
    · have hac_cd : ({a, c} : Finset (ℤ × ℤ)) = {c, d} := Finset.mem_singleton.mp h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
        (hac_cd ▸ Finset.mem_insert_self a {c})
  rcases (triangularDomino_diamond_flip_classification hab hcd hdisj hPspec.1 hne).1 with
    ⟨_, _, _, _, hd₁, hd₂, _⟩ | ⟨_, _, _, hnot, _, _, _⟩
  · exact ⟨triangularDominoDir {a, b}, triangularDominoDir {a, c}, by rw [← hd₁, ← hd₂]⟩
  · exact (hnot ⟨hac, hbd⟩).elim

/-- Over `ℤ`, the recombination invariant submodule `I_ℤ(T)` on the three domino directions
`T = TriangularDominoDir` consists solely of integer multiples of `(1, 1, 1)`
(`Connectivity_full_revision.tex:1132`). -/
theorem reComInvariantSubmodule_int_dir :
    reComInvariantSubmodule ℤ triangularDominoDir =
      Submodule.span ℤ {fun _ : TriangularDominoDir ↦ (1 : ℤ)} := by
  apply le_antisymm
  · intro f hf
    have h1 := hf _ (isReComVector_dir_ns_neSw ℤ)
    have h2 := hf _ (isReComVector_dir_ns_nwSe ℤ)
    rw [dotProduct_reComVec] at h1 h2
    rw [Submodule.mem_span_singleton]
    refine ⟨f .ns, ?_⟩
    ext d
    cases d <;> simp only [Pi.smul_apply, smul_eq_mul, mul_one] <;> omega
  · rw [Submodule.span_singleton_le_iff_mem, mem_reComInvariantSubmodule]
    intro α hα
    obtain ⟨d₁, d₂, rfl⟩ := isReComVector_dir_same_pairs hα
    rw [dotProduct_reComVec]
    ring

/-- Over `ZMod 2`, every functional on `TriangularDominoDir` is a recombination invariant:
`I_{ℤ₂}(T) = ⊤` (`Connectivity_full_revision.tex:1134`). -/
theorem reComInvariantSubmodule_zmod2_dir :
    reComInvariantSubmodule (ZMod 2) triangularDominoDir = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_reComInvariantSubmodule]
  intro α hα
  obtain ⟨d₁, d₂, rfl⟩ := isReComVector_dir_same_pairs hα
  rw [dotProduct_reComVec]
  exact (by decide : ∀ x y : ZMod 2, x + x - y - y = 0) (f d₁) (f d₂)

/-- Over `ZMod 2`, the standard coordinate vectors `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` span
`I_{ℤ₂}(T)` (`Connectivity_full_revision.tex:1134`). -/
theorem reComInvariantSubmodule_zmod2_dir_eq_span_single :
    reComInvariantSubmodule (ZMod 2) triangularDominoDir =
      Submodule.span (ZMod 2)
        (Set.range fun d : TriangularDominoDir ↦ Pi.single d (1 : ZMod 2)) := by
  rw [reComInvariantSubmodule_zmod2_dir]
  apply le_antisymm _ le_top
  intro f _
  have hf : f = ∑ d : TriangularDominoDir, f d • Pi.single d (1 : ZMod 2) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun d _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

/-- The `ZMod 2`-dimension of `I_{ℤ₂}(T)` on `T = TriangularDominoDir` is `3`
(`Connectivity_full_revision.tex:1134`). -/
theorem finrank_reComInvariantSubmodule_zmod2_dir :
    Module.finrank (ZMod 2) (reComInvariantSubmodule (ZMod 2) triangularDominoDir) = 3 := by
  rw [reComInvariantSubmodule_zmod2_dir, finrank_top, Module.finrank_pi]
  decide

/-- **Single Parity Class Across All Tilings** (`Connectivity_full_revision.tex:1134-1135`): on
any finite region `Reg : Finset (ℤ × ℤ)`, any two `2`-districtings `P` and `Q` of `Reg` in
`SimpleGraph.triangularLatticeGraph` have identical `ZMod 2` direction-count vectors
`tilingCountVec (ZMod 2) triangularDominoDir`, even if `P` and `Q` lie in different connected
components of the ReCom metagraph. -/
theorem tilingCountVec_zmod2_dir_eq {Reg : Finset (ℤ × ℤ)} {P Q : Finpartition Reg}
    (hP : triangularLatticeGraph.IsDistricting Reg 2 P)
    (hQ : triangularLatticeGraph.IsDistricting Reg 2 Q) :
    tilingCountVec (ZMod 2) triangularDominoDir P =
      tilingCountVec (ZMod 2) triangularDominoDir Q := by
  have hPt : IsTriangularDominoTiling Reg P :=
    isTriangularDominoTiling_iff.mpr (isDistricting_two_iff.mp hP)
  have hQt : IsTriangularDominoTiling Reg Q :=
    isTriangularDominoTiling_iff.mpr (isDistricting_two_iff.mp hQ)
  ext d
  exact triangularDomino_parity_invariant hPt hQt d

end ThreeDominoTypes

/-! ### 3. Twelve Base-Parity Domino Types `T_{ℤ₂}`
(`Connectivity_full_revision.tex:1136-1166`) -/

section TwelveParityTiles

/-- The `12`-element type `T_{ℤ₂}` of parity-distinguished domino tiles
(`Connectivity_full_revision.tex:1136-1151`): a direction `d : TriangularDominoDir`
(`a = .nwSe`, `b = .ns`, `c = .neSw`) paired with the oblique coordinate parities
`(u mod 2, v mod 2) : ZMod 2 × ZMod 2` of the white-dot base hexagon shown in Figure
`fig:domino_centers`. -/
abbrev ParityDominoTile : Type := TriangularDominoDir × ZMod 2 × ZMod 2

/-- The white-dot base hexagon of a domino `D : Finset (ℤ × ℤ)` as depicted in Figure
`fig:domino_centers` (`Connectivity_full_revision.tex:1144-1149`): relative to the lex-minimum
endpoint `p = triangularDominoBase D`, the NW cell `p + (1, 1)` for `a = .nwSe`, the S cell `p`
for `b = .ns`, and the SW cell `p + (1, 0)` for `c = .neSw`. -/
def dominoWhiteDotCell (D : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  let p := triangularDominoBase D
  match triangularDominoDir D with
  | .nwSe => p + (1, 1)
  | .ns => p
  | .neSw => p + (1, 0)

/-- Oblique hexagonal coordinates `(u, v) = (q.2, q.2 - q.1)` in which moving from the white-dot
base cell of Figure `fig:domino_centers` to the partner cell displaces `(u, v)` by `(-1, 0)` for
`a = .nwSe`, `(1, 1)` for `b = .ns`, and `(0, 1)` for `c = .neSw`. -/
def dominoObliqueCoords (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.2, q.2 - q.1)

/-- Parity-typed domino classification `D ↦ (d, u mod 2, v mod 2) ∈ ParityDominoTile`
(`Connectivity_full_revision.tex:1136-1151`). -/
def parityTileType (D : Finset (ℤ × ℤ)) : ParityDominoTile :=
  let c := dominoObliqueCoords (dominoWhiteDotCell D)
  (triangularDominoDir D, (c.1 : ZMod 2), (c.2 : ZMod 2))

/-- Definitional unfolding of `parityTileType`. -/
theorem parityTileType_def (D : Finset (ℤ × ℤ)) :
    parityTileType D =
      let c := dominoObliqueCoords (dominoWhiteDotCell D)
      (triangularDominoDir D, (c.1 : ZMod 2), (c.2 : ZMod 2)) := by
  rfl

@[simp]
theorem parityTileType_nwSe (p : ℤ × ℤ) :
    parityTileType ({p, p + (1, 1)} : Finset (ℤ × ℤ)) =
      (.nwSe, ((p.2 + 1 : ℤ) : ZMod 2), ((p.2 - p.1 : ℤ) : ZMod 2)) := by
  simp only [parityTileType_def, dominoWhiteDotCell, dominoObliqueCoords,
    triangularDominoBase_nwSe, triangularDominoDir_nwSe, Prod.fst_add, Prod.snd_add]
  congr 2
  exact congrArg Int.cast (by omega)

@[simp]
theorem parityTileType_ns (p : ℤ × ℤ) :
    parityTileType ({p, p + (0, 1)} : Finset (ℤ × ℤ)) =
      (.ns, (p.2 : ZMod 2), ((p.2 - p.1 : ℤ) : ZMod 2)) := by
  simp [parityTileType_def, dominoWhiteDotCell, dominoObliqueCoords]

@[simp]
theorem parityTileType_neSw (p : ℤ × ℤ) :
    parityTileType ({p, p + (1, 0)} : Finset (ℤ × ℤ)) =
      (.neSw, (p.2 : ZMod 2), ((p.2 - p.1 - 1 : ℤ) : ZMod 2)) := by
  simp only [parityTileType_def, dominoWhiteDotCell, dominoObliqueCoords,
    triangularDominoBase_neSw, triangularDominoDir_neSw, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2
  exact congrArg Int.cast (by omega)

/-- The `12` canonical signed ReCom vectors `(t₁, t₂, t₃, t₄)` on `ParityDominoTile` generated by
the three unit diamond families `NsNeSw`, `NsNwSe`, and `NeSwNwSe` at the four base-parity shifts
`(u, v) ∈ (ZMod 2)²` (`Connectivity_full_revision.tex:1151`). -/
def canonicalParityFlip (k : Fin 3) (u v : ZMod 2) :
    ParityDominoTile × ParityDominoTile × ParityDominoTile × ParityDominoTile :=
  match k with
  | 0 => ((.ns, u, v), (.ns, u, v + 1), (.neSw, u, v + 1), (.neSw, u + 1, v))
  | 1 => ((.ns, u, v), (.ns, u + 1, v), (.nwSe, u + 1, v), (.nwSe, u, v + 1))
  | 2 => ((.neSw, u, v + 1), (.neSw, u + 1, v + 1), (.nwSe, u + 1, v), (.nwSe, u + 1, v + 1))

/-- The two opposite step vectors `(s₁, s₂)` generating the `k`-th unit diamond at `q : ℤ × ℤ`:
`q, q + s₁, q + s₂, q + s₁ + s₂`. -/
private def diamondSteps : Fin 3 → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 1), (1, 0))
  | 1 => ((0, 1), (1, 1))
  | 2 => ((1, 0), (1, 1))

private lemma diamond_four_cycle_props (k : Fin 3) (q : ℤ × ℤ) :
    let s₁ := (diamondSteps k).1
    let s₂ := (diamondSteps k).2
    let fl := canonicalParityFlip k (q.2 : ZMod 2) (((q.2 - q.1 : ℤ) : ZMod 2))
    triangularLatticeGraph.Adj q (q + s₁) ∧
    triangularLatticeGraph.Adj (q + s₂) ((q + s₂) + s₁) ∧
    Disjoint ({q, q + s₁} : Finset (ℤ × ℤ)) {q + s₂, (q + s₂) + s₁} ∧
    triangularLatticeGraph.Adj q (q + s₂) ∧
    triangularLatticeGraph.Adj (q + s₁) ((q + s₂) + s₁) ∧
    parityTileType {q, q + s₁} = fl.1 ∧
    parityTileType {q + s₂, (q + s₂) + s₁} = fl.2.1 ∧
    parityTileType {q, q + s₂} = fl.2.2.1 ∧
    parityTileType {q + s₁, (q + s₂) + s₁} = fl.2.2.2 := by
  have adj_step : ∀ {p s : ℤ × ℤ}, triangularNorm s = 1 →
      triangularLatticeGraph.Adj p (p + s) := fun {p s} hs ↦ by
    rw [triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def, add_sub_cancel_left]
    exact hs
  have sub1 : ∀ z : ZMod 2, z - 1 = z + 1 := by decide
  have add2 : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
  have comm_step : ∀ s₁ s₂ : ℤ × ℤ, (q + s₂) + s₁ = (q + s₁) + s₂ := fun s₁ s₂ ↦ by abel
  fin_cases k
  · dsimp only [diamondSteps, canonicalParityFlip]
    refine ⟨adj_step (by decide), adj_step (by decide), ?_, adj_step (by decide),
      comm_step _ _ ▸ adj_step (by decide), ?_⟩
    · rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add] at hx₁ hx₂; omega
    · rw [parityTileType_ns, parityTileType_ns, parityTileType_neSw,
        comm_step (0, 1) (1, 0), parityTileType_neSw]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.snd_add, add_zero]
        congr 2; rw [show (q.2 - (q.1 + 1) : ℤ) = (q.2 - q.1) - 1 by omega, Int.cast_sub,
          Int.cast_one, sub1]
      · congr 2; rw [Int.cast_sub, Int.cast_one, sub1]
      · simp only [Prod.fst_add, Prod.snd_add, add_zero]
        congr 1; ext
        · rw [Int.cast_add, Int.cast_one]
        · rw [show (q.2 + 1 - q.1 - 1 : ℤ) = q.2 - q.1 by omega]
  · dsimp only [diamondSteps, canonicalParityFlip]
    refine ⟨adj_step (by decide), adj_step (by decide), ?_, adj_step (by decide),
      comm_step _ _ ▸ adj_step (by decide), ?_⟩
    · rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add] at hx₁ hx₂; omega
    · rw [parityTileType_ns, parityTileType_ns, parityTileType_nwSe,
        comm_step (0, 1) (1, 1), parityTileType_nwSe]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.snd_add]
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
        · rw [Int.cast_add, Int.cast_one]
        · exact congrArg Int.cast (by omega)
      · refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only; rw [Int.cast_add, Int.cast_one]
      · simp only [Prod.fst_add, Prod.snd_add]
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
        · rw [Int.cast_add, Int.cast_add, Int.cast_one, add2]
        · rw [show (q.2 + 1 - (q.1 + 0) : ℤ) = (q.2 - q.1) + 1 by omega, Int.cast_add,
            Int.cast_one]
  · dsimp only [diamondSteps, canonicalParityFlip]
    refine ⟨adj_step (by decide), adj_step (by decide), ?_, adj_step (by decide),
      comm_step _ _ ▸ adj_step (by decide), ?_⟩
    · rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add] at hx₁ hx₂; omega
    · rw [parityTileType_neSw, parityTileType_neSw, parityTileType_nwSe,
        comm_step (1, 0) (1, 1), parityTileType_nwSe]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only; rw [Int.cast_sub, Int.cast_one, sub1]
      · simp only [Prod.fst_add, Prod.snd_add]
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
        · rw [Int.cast_add, Int.cast_one]
        · rw [show (q.2 + 1 - (q.1 + 1) - 1 : ℤ) = (q.2 - q.1) - 1 by omega, Int.cast_sub,
            Int.cast_one, sub1]
      · refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only; rw [Int.cast_add, Int.cast_one]
      · simp only [Prod.fst_add, Prod.snd_add, add_zero]
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
        · rw [Int.cast_add, Int.cast_one]
        · rw [show (q.2 - (q.1 + 1) : ℤ) = (q.2 - q.1) - 1 by omega, Int.cast_sub,
            Int.cast_one, sub1]

/-- Every `canonicalParityFlip k u v` arises as an actual `IsReComVector` in
`SimpleGraph.triangularLatticeGraph`. -/
theorem isReComVector_canonicalParityFlip (R : Type*) [Ring R] (k : Fin 3) (u v : ZMod 2) :
    let fl := canonicalParityFlip k u v
    IsReComVector R parityTileType (reComVec R fl.1 fl.2.1 fl.2.2.1 fl.2.2.2) := by
  let q : ℤ × ℤ := ((u.val : ℤ) - (v.val : ℤ), (u.val : ℤ))
  have hcast : ((q.2 : ℤ) : ZMod 2) = u ∧ (((q.2 - q.1 : ℤ) : ZMod 2)) = v := by
    revert u v; decide
  obtain ⟨h1, h2, hd, h3, h4, t1, t2, t3, t4⟩ := diamond_four_cycle_props k q
  rw [hcast.1, hcast.2] at t1 t2 t3 t4
  exact (isReComVector_iff_four_cycle R parityTileType).mpr
    ⟨q, q + (diamondSteps k).1, q + (diamondSteps k).2,
      (q + (diamondSteps k).2) + (diamondSteps k).1,
      h1, h2, hd, h3, h4, by rw [t1, t2, t3, t4]⟩

/-- Direct pair-decomposition of a `2`-domino partition of a `4`-cycle `{v₀, v₁} ∪ {v₂, v₃}` whose
diagonal `v₀, v₃` is non-adjacent in `triangularLatticeGraph`. -/
private lemma domino_pair_of_four_cycle {v₀ v₁ v₂ v₃ : ℤ × ℤ}
    (h01 : triangularLatticeGraph.Adj v₀ v₁) (h23 : triangularLatticeGraph.Adj v₂ v₃)
    (hd : Disjoint ({v₀, v₁} : Finset (ℤ × ℤ)) {v₂, v₃})
    (hnot_diag : ¬ triangularLatticeGraph.Adj v₀ v₃ ∨ ¬ triangularLatticeGraph.Adj v₁ v₂)
    {X Y : Finset (ℤ × ℤ)} (hX : IsTriangularDomino X) (hY : IsTriangularDomino Y)
    (hdXY : Disjoint X Y) (huXY : X ∪ Y = {v₀, v₁} ∪ {v₂, v₃}) :
    ({X, Y} : Finset (Finset (ℤ × ℤ))) = {{v₀, v₁}, {v₂, v₃}} ∨
      ({X, Y} : Finset (Finset (ℤ × ℤ))) = {{v₀, v₂}, {v₁, v₃}} := by
  have v03 : v₀ ≠ v₃ := by
    rintro rfl
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self v₀ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
  have v12 : v₁ ≠ v₂ := by
    rintro rfl
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁))
      (Finset.mem_insert_self v₁ _)
  have hv₀ : v₀ ∈ X ∪ Y := huXY ▸ Finset.mem_union_left _ (Finset.mem_insert_self v₀ _)
  suffices one_side : ∀ {A B : Finset (ℤ × ℤ)}, IsTriangularDomino A → IsTriangularDomino B →
      Disjoint A B → A ∪ B = {v₀, v₁} ∪ {v₂, v₃} → v₀ ∈ A →
      (A = {v₀, v₁} ∧ B = {v₂, v₃}) ∨ (A = {v₀, v₂} ∧ B = {v₁, v₃}) by
    rcases Finset.mem_union.mp hv₀ with hx | hy
    · rcases one_side hX hY hdXY huXY hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases one_side hY hX hdXY.symm (Finset.union_comm X Y ▸ huXY) hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (Finset.pair_comm _ _)
      · exact .inr (Finset.pair_comm _ _)
  intro A B ⟨p, r, hpr, hApr⟩ hB hdAB huAB hv₀A
  have hsub : A ⊆ {v₀, v₁} ∪ {v₂, v₃} := huAB ▸ Finset.subset_union_left
  obtain ⟨w, hAw, hvw⟩ : ∃ w, A = {v₀, w} ∧ triangularLatticeGraph.Adj v₀ w := by
    rw [hApr] at hv₀A
    rcases Finset.mem_insert.mp hv₀A with rfl | h_eq
    · exact ⟨r, hApr, hpr⟩
    · have hv₀r : v₀ = r := Finset.mem_singleton.mp h_eq
      subst hv₀r
      exact ⟨p, hApr.trans (Finset.pair_comm p v₀), hpr.symm⟩
  have hw_mem := hsub (hAw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_mem
  rcases hw_mem with (hw | hw) | (hw | hw)
  · exact (hvw.ne hw.symm).elim
  · subst hw
    left; refine ⟨hAw, ?_⟩
    rw [← Finset.union_sdiff_cancel_left hdAB, huAB, hAw]
    exact Finset.union_sdiff_cancel_left hd
  · subst hw
    right; refine ⟨hAw, ?_⟩
    rw [← Finset.union_sdiff_cancel_left hdAB, huAB, hAw]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne z v₀ with rfl | hz0
    · simp [h01.ne, v03]
    · rcases eq_or_ne z w with rfl | hzw
      · simp [v12.symm, h23.ne]
      · simp [hz0, hzw]
  · subst hw
    exfalso
    have v02 : v₀ ≠ v₂ := by
      rintro rfl
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self v₀ _)
        (Finset.mem_insert_self v₀ _)
    have v31 : w ≠ v₁ := by
      rintro rfl
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hB_eq : B = {v₁, v₂} := by
      rw [← Finset.union_sdiff_cancel_left hdAB, huAB, hAw]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne z v₀ with rfl | hz0
      · simp [h01.ne, v02]
      · rcases eq_or_ne z w with rfl | hzw
        · simp [v31, h23.ne.symm]
        · simp [hz0, hzw]
    have h12_adj : triangularLatticeGraph.Adj v₁ v₂ :=
      isTriangularDomino_pair_iff.mp (hB_eq ▸ hB)
    exact hnot_diag.elim (fun h ↦ h hvw) (fun h ↦ h h12_adj)

private lemma pi_single_pair_sum_eq {R : Type*} [AddCommMonoid R] [One R]
    {X Y U V : Finset (ℤ × ℤ)} (hdXY : Disjoint X Y) (hXne : X.Nonempty)
    (hEq : ({X, Y} : Finset (Finset (ℤ × ℤ))) = {U, V}) :
    (Pi.single (parityTileType X) 1 : ParityDominoTile → R) + Pi.single (parityTileType Y) 1 =
      Pi.single (parityTileType U) 1 + Pi.single (parityTileType V) 1 := by
  obtain ⟨x, hx⟩ := hXne
  have hXY : X ≠ Y := fun h ↦ Finset.disjoint_left.mp hdXY hx (h ▸ hx)
  have hXmem : X ∈ ({U, V} : Finset (Finset (ℤ × ℤ))) := by
    rw [← hEq]; exact Finset.mem_insert_self X {Y}
  have hYmem : Y ∈ ({U, V} : Finset (Finset (ℤ × ℤ))) := by
    rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
  rcases Finset.mem_insert.mp hXmem with rfl | hXV <;>
    rcases Finset.mem_insert.mp hYmem with hYU | hYV
  · exact (hXY hYU.symm).elim
  · rw [Finset.mem_singleton.mp hYV]
  · rw [Finset.mem_singleton.mp hXV, hYU, add_comm]
  · exact (hXY ((Finset.mem_singleton.mp hXV).trans (Finset.mem_singleton.mp hYV).symm)).elim

private lemma reComVec_of_diamond_k {R : Type*} [Ring R] (k : Fin 3) (q : ℤ × ℤ)
    {D₁ D₂ D₃ D₄ : Finset (ℤ × ℤ)}
    (h₁ : IsTriangularDomino D₁) (h₂ : IsTriangularDomino D₂) (hdisj₁₂ : Disjoint D₁ D₂)
    (h₃ : IsTriangularDomino D₃) (h₄ : IsTriangularDomino D₄) (hdisj₃₄ : Disjoint D₃ D₄)
    (hne : ({D₁, D₂} : Finset (Finset (ℤ × ℤ))) ≠ {D₃, D₄})
    (hu₁₂ : D₁ ∪ D₂ = {q, q + (diamondSteps k).1} ∪
      {q + (diamondSteps k).2, (q + (diamondSteps k).2) + (diamondSteps k).1})
    (hu₃₄ : D₃ ∪ D₄ = {q, q + (diamondSteps k).1} ∪
      {q + (diamondSteps k).2, (q + (diamondSteps k).2) + (diamondSteps k).1}) :
    let fl := canonicalParityFlip k (q.2 : ZMod 2) (((q.2 - q.1 : ℤ) : ZMod 2))
    reComVec R (parityTileType D₁) (parityTileType D₂) (parityTileType D₃) (parityTileType D₄) =
        reComVec R fl.1 fl.2.1 fl.2.2.1 fl.2.2.2 ∨
      reComVec R (parityTileType D₁) (parityTileType D₂) (parityTileType D₃) (parityTileType D₄) =
        -reComVec R fl.1 fl.2.1 fl.2.2.1 fl.2.2.2 := by
  obtain ⟨h1, h2, hdA, _, _, ht₁, ht₂, ht₃, ht₄⟩ := diamond_four_cycle_props k q
  have sub_add_eq : ∀ p s₁ s₂ : ℤ × ℤ, p + s₂ - (p + s₁) = s₂ - s₁ := fun p s₁ s₂ ↦ by abel
  have add_sub_eq : ∀ p s₁ s₂ : ℤ × ℤ, (p + s₂) + s₁ - p = s₂ + s₁ := fun p s₁ s₂ ↦ by abel
  have hnot_diag : ¬ triangularLatticeGraph.Adj q ((q + (diamondSteps k).2) + (diamondSteps k).1) ∨
      ¬ triangularLatticeGraph.Adj (q + (diamondSteps k).1) (q + (diamondSteps k).2) := by
    fin_cases k
    · right
      rw [triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def, sub_add_eq]
      decide
    · left
      rw [triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def, add_sub_eq]
      decide
    · left
      rw [triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def, add_sub_eq]
      decide
  have h0_cases := domino_pair_of_four_cycle h1 h2 hdA hnot_diag h₁ h₂ hdisj₁₂ hu₁₂
  have hP_cases := domino_pair_of_four_cycle h1 h2 hdA hnot_diag h₃ h₄ hdisj₃₄ hu₃₄
  rcases h0_cases with h0A | h0B <;> rcases hP_cases with hPA | hPB
  · exact (hne (h0A.trans hPA.symm)).elim
  · left
    have s1 := pi_single_pair_sum_eq (R := R) hdisj₁₂ h₁.nonempty h0A
    have s2 := pi_single_pair_sum_eq (R := R) hdisj₃₄ h₃.nonempty hPB
    rw [reComVec_def, sub_sub, s1, s2, ht₁, ht₂, ht₃, ht₄, ← sub_sub, ← reComVec_def]
  · right
    have s1 := pi_single_pair_sum_eq (R := R) hdisj₁₂ h₁.nonempty h0B
    have s2 := pi_single_pair_sum_eq (R := R) hdisj₃₄ h₃.nonempty hPA
    rw [reComVec_def, sub_sub, s1, s2, ht₁, ht₂, ht₃, ht₄, reComVec_def]
    abel
  · exact (hne (h0B.trans hPB.symm)).elim

private def unitHexStep : Fin 6 → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (0, -1)
  | 2 => (1, 0)
  | 3 => (-1, 0)
  | 4 => (1, 1)
  | 5 => (-1, -1)

/-- Direct classification of any `4`-cycle `{a, b, c, d}` (`a ~ b`, `c ~ d`, `a ~ c`, `b ~ d`,
disjoint `{a, b}` and `{c, d}`) in `triangularLatticeGraph` into one of the `3` unit diamond
shifts `diamondSteps k` (`k : Fin 3`). -/
private lemma four_cycle_eq_diamondSteps {a b c d : ℤ × ℤ}
    (hab : triangularLatticeGraph.Adj a b) (hcd : triangularLatticeGraph.Adj c d)
    (hdisj : Disjoint ({a, b} : Finset (ℤ × ℤ)) {c, d})
    (hac : triangularLatticeGraph.Adj a c) (hbd : triangularLatticeGraph.Adj b d) :
    ∃ (k : Fin 3) (q : ℤ × ℤ),
      (({a, b} : Finset (ℤ × ℤ)) ∪ {c, d}) =
        {q, q + (diamondSteps k).1} ∪
          {q + (diamondSteps k).2, (q + (diamondSteps k).2) + (diamondSteps k).1} := by
  have norm_idx : ∀ {u v : ℤ × ℤ}, triangularLatticeGraph.Adj u v →
      ∃ i : Fin 6, v - u = unitHexStep i := by
    intro u v huv
    have hn : triangularNorm (v - u) = 1 := by
      rw [triangularLatticeGraph_adj, triangularDist_comm, triangularDist_def] at huv
      exact huv
    generalize v - u = w at hn
    rcases w with ⟨x, y⟩
    rw [triangularNorm_def] at hn
    by_cases hx0 : x = 0
    · by_cases hy1 : y = 1
      · exact ⟨0, Prod.ext hx0 hy1⟩
      · exact ⟨1, Prod.ext hx0 (by dsimp [unitHexStep]; omega)⟩
    · by_cases hx1 : x = 1
      · by_cases hy0 : y = 0
        · exact ⟨2, Prod.ext hx1 hy0⟩
        · exact ⟨4, Prod.ext hx1 (by dsimp [unitHexStep]; omega)⟩
      · have hxm1 : x = -1 := by omega
        by_cases hy0 : y = 0
        · exact ⟨3, Prod.ext hxm1 hy0⟩
        · exact ⟨5, Prod.ext hxm1 (by dsimp [unitHexStep]; omega)⟩
  obtain ⟨i₁, hi₁⟩ := norm_idx hab
  obtain ⟨i₂, hi₂⟩ := norm_idx hac
  obtain ⟨i₃, hi₃⟩ := norm_idx hbd
  obtain ⟨i₄, hi₄⟩ := norm_idx hcd
  have hsum : unitHexStep i₁ + unitHexStep i₃ = unitHexStep i₂ + unitHexStep i₄ := by
    rw [← hi₁, ← hi₂, ← hi₃, ← hi₄]; abel
  have hne_s : unitHexStep i₁ ≠ unitHexStep i₂ := fun h ↦ by
    have hbc : b = c := by
      have hsub : b - a = c - a := hi₁.trans (h.trans hi₂.symm)
      calc b = a + (b - a) := by abel
        _ = a + (c - a) := by rw [hsub]
        _ = c := by abel
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (hbc ▸ Finset.mem_insert_self b _)
  have had : a ≠ d := fun heq ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have hd_ne : unitHexStep i₁ + unitHexStep i₃ ≠ 0 := fun h0 ↦ had (by
    have hda : d - a = 0 := by
      calc d - a = (b - a) + (d - b) := by abel
        _ = unitHexStep i₁ + unitHexStep i₃ := by rw [hi₁, hi₃]
        _ = 0 := h0
    calc a = d - (d - a) := by abel
      _ = d - 0 := by rw [hda]
      _ = d := sub_zero d)
  have hpar' : unitHexStep i₄ = unitHexStep i₁ ∧ unitHexStep i₃ = unitHexStep i₂ ∧
      unitHexStep i₁ + unitHexStep i₂ ≠ 0 :=
    (by decide : ∀ i₁ i₂ i₃ i₄ : Fin 6,
      unitHexStep i₁ + unitHexStep i₃ = unitHexStep i₂ + unitHexStep i₄ →
      unitHexStep i₁ ≠ unitHexStep i₂ →
      unitHexStep i₁ + unitHexStep i₃ ≠ 0 →
      unitHexStep i₄ = unitHexStep i₁ ∧ unitHexStep i₃ = unitHexStep i₂ ∧
        unitHexStep i₁ + unitHexStep i₂ ≠ 0)
      i₁ i₂ i₃ i₄ hsum hne_s hd_ne
  have hb_eq : b = a + unitHexStep i₁ := by rw [← hi₁]; abel
  have hc_eq : c = a + unitHexStep i₂ := by rw [← hi₂]; abel
  have hd_eq : d = a + unitHexStep i₁ + unitHexStep i₂ := by
    calc d = b + (d - b) := by abel
      _ = b + unitHexStep i₂ := by rw [hi₃, hpar'.2.1]
      _ = a + unitHexStep i₁ + unitHexStep i₂ := by rw [hb_eq]
  let shiftChoice : Fin 6 → ℤ × ℤ
    | 0 => (0, 0)
    | 1 => (0, -1)
    | 2 => (-1, 0)
    | 3 => (-1, -1)
    | 4 => (-2, -1)
    | 5 => (-1, -2)
  have classify_steps : ∃ (k : Fin 3) (j : Fin 6),
      ({(0 : ℤ × ℤ), unitHexStep i₁} : Finset (ℤ × ℤ)) ∪
          {unitHexStep i₂, unitHexStep i₁ + unitHexStep i₂} =
        {shiftChoice j, shiftChoice j + (diamondSteps k).1} ∪
          {shiftChoice j + (diamondSteps k).2,
            (shiftChoice j + (diamondSteps k).2) + (diamondSteps k).1} :=
    (by decide : ∀ i₁ i₂ : Fin 6,
      unitHexStep i₁ ≠ unitHexStep i₂ →
      unitHexStep i₁ + unitHexStep i₂ ≠ 0 →
      ∃ (k : Fin 3) (j : Fin 6),
        ({(0 : ℤ × ℤ), unitHexStep i₁} : Finset (ℤ × ℤ)) ∪
            {unitHexStep i₂, unitHexStep i₁ + unitHexStep i₂} =
          {shiftChoice j, shiftChoice j + (diamondSteps k).1} ∪
            {shiftChoice j + (diamondSteps k).2,
              (shiftChoice j + (diamondSteps k).2) + (diamondSteps k).1})
      i₁ i₂ hne_s hpar'.2.2
  obtain ⟨k, j, hδ⟩ := classify_steps
  refine ⟨k, a + shiftChoice j, ?_⟩
  rw [hb_eq, hc_eq, hd_eq]
  ext p
  have hmem := Finset.ext_iff.mp hδ (p - a)
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  have tr : ∀ v : ℤ × ℤ, p - a = v ↔ p = a + v := fun v ↦
    ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
  rw [tr, tr, tr, tr, tr, tr, tr, tr] at hmem
  simpa only [add_zero, add_assoc] using hmem

/-- Conversely, every ReCom vector on `ParityDominoTile` equals plus or minus one of the `12`
`canonicalParityFlip` vectors. -/
private lemma isReComVector_parity_eq_canonical {R : Type*} [Ring R] {α : ParityDominoTile → R}
    (hα : IsReComVector R parityTileType α) :
    ∃ (k : Fin 3) (u v : ZMod 2),
      let fl := canonicalParityFlip k u v
      α = reComVec R fl.1 fl.2.1 fl.2.2.1 fl.2.2.2 ∨
        α = -reComVec R fl.1 fl.2.1 fl.2.2.1 fl.2.2.2 := by
  obtain ⟨a, b, c, d, hab, hcd, hdisj, hac, hbd, rfl⟩ :=
    (isReComVector_iff_four_cycle R parityTileType).mp hα
  obtain ⟨k, q, hU⟩ := four_cycle_eq_diamondSteps hab hcd hdisj hac hbd
  have ha_ne_d : a ≠ d := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have hb_ne_c : b ≠ c := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (Finset.mem_insert_self b {d})
  have hdisj' : Disjoint ({a, c} : Finset (ℤ × ℤ)) {b, d} := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx
    · exact hab.ne hx
    · exact ha_ne_d hx
    · exact hb_ne_c hx.symm
    · exact hcd.ne hx
  have hne : ({{a, b}, {c, d}} : Finset (Finset (ℤ × ℤ))) ≠ {{a, c}, {b, d}} := fun hEq ↦ by
    have hmem : ({a, b} : Finset (ℤ × ℤ)) ∈ ({{a, c}, {b, d}} : Finset (Finset (ℤ × ℤ))) :=
      hEq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · have hb_ac : b ∈ ({a, c} : Finset (ℤ × ℤ)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_ac
      exact hb_ac.elim hab.ne.symm hb_ne_c
    · have ha_bd : a ∈ ({b, d} : Finset (ℤ × ℤ)) :=
        Finset.mem_singleton.mp h ▸ Finset.mem_insert_self a {b}
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_bd
      exact ha_bd.elim hab.ne ha_ne_d
  have hU' : (({a, c} : Finset (ℤ × ℤ)) ∪ {b, d}) =
      {q, q + (diamondSteps k).1} ∪
        {q + (diamondSteps k).2, (q + (diamondSteps k).2) + (diamondSteps k).1} := by
    have hswap : (({a, c} : Finset (ℤ × ℤ)) ∪ {b, d}) = {a, b} ∪ {c, d} := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact hswap.trans hU
  exact ⟨k, _, _, reComVec_of_diamond_k k q
    (isTriangularDomino_pair_iff.mpr hab) (isTriangularDomino_pair_iff.mpr hcd) hdisj
    (isTriangularDomino_pair_iff.mpr hac) (isTriangularDomino_pair_iff.mpr hbd) hdisj'
    hne hU hU'⟩

/-- Exact characterization of `reComInvariantSubmodule R parityTileType` via the `12`
`canonicalParityFlip` equations. -/
theorem mem_reComInvariantSubmodule_parity_iff {R : Type*} [CommRing R] {f : ParityDominoTile → R} :
    f ∈ reComInvariantSubmodule R parityTileType ↔
      ∀ (k : Fin 3) (u v : ZMod 2),
        let fl := canonicalParityFlip k u v
        f fl.1 + f fl.2.1 - f fl.2.2.1 - f fl.2.2.2 = 0 := by
  rw [mem_reComInvariantSubmodule]
  constructor
  · intro hf k u v
    have h := hf _ (isReComVector_canonicalParityFlip R k u v)
    rw [dotProduct_reComVec] at h
    exact h
  · intro h α hα
    obtain ⟨k, u, v, hEq | hEq⟩ := isReComVector_parity_eq_canonical hα
    · rw [hEq, dotProduct_reComVec]; exact h k u v
    · rw [hEq, dotProduct_neg, dotProduct_reComVec, h k u v, neg_zero]

/-! #### 3.1 Real Basis (`dim_ℝ I_ℝ(T_{ℤ₂}) = 4`,
`Connectivity_full_revision.tex:1151-1157`) -/

/-- The `4` real recombination invariant basis vectors on `ParityDominoTile` listed in
`Connectivity_full_revision.tex:1153-1157`:
- `0`: total number of tiles (`1` on every tile),
- `1`: `#a` with even second coordinate minus `#a` with odd second coordinate,
- `2`: `#b` with even coordinate sum minus `#b` with odd coordinate sum,
- `3`: `#c` with even first coordinate minus `#c` with odd first coordinate. -/
def parityRealBasisVec : Fin 4 → ParityDominoTile → ℝ
  | 0, _ => 1
  | 1, (.nwSe, _, v) => if v = 0 then 1 else -1
  | 1, _ => 0
  | 2, (.ns, u, v) => if u + v = 0 then 1 else -1
  | 2, _ => 0
  | 3, (.neSw, u, _) => if u = 0 then 1 else -1
  | 3, _ => 0

/-- Linear independence over `ℝ` of the `4` basis vectors `parityRealBasisVec`
(`Connectivity_full_revision.tex:1151-1157`). -/
theorem linearIndependent_parityRealBasisVec :
    LinearIndependent ℝ parityRealBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have eval_at : ∀ t : ParityDominoTile, ∑ i : Fin 4, g i * parityRealBasisVec i t = 0 :=
    fun t ↦ by simpa [Finset.sum_apply] using congrFun hg t
  have h1 := eval_at (.nwSe, 0, 0); have h2 := eval_at (.nwSe, 0, 1)
  have h3 := eval_at (.ns, 0, 0); have h4 := eval_at (.ns, 0, 1)
  have h5 := eval_at (.neSw, 0, 0); have h6 := eval_at (.neSw, 1, 0)
  simp only [Fin.sum_univ_four, parityRealBasisVec] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  have hg3 : g 3 = 0 := by linarith
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2
  · exact hg3

/-- The `ℝ`-submodule `reComInvariantSubmodule ℝ parityTileType` is spanned by the `4` vectors
`parityRealBasisVec` (`Connectivity_full_revision.tex:1151-1157`). -/
theorem reComInvariantSubmodule_real_parity :
    reComInvariantSubmodule ℝ parityTileType =
      Submodule.span ℝ (Set.range parityRealBasisVec) := by
  have zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have z00 : (0 : ZMod 2) + 0 = 0 := rfl
  have z01 : (0 : ZMod 2) + 1 = 1 := rfl
  have z10 : (1 : ZMod 2) + 0 = 1 := rfl
  have z11 : (1 : ZMod 2) + 1 = 0 := rfl
  have zne10 : (1 : ZMod 2) ≠ 0 := by decide
  have ite1 : (if (1 : ZMod 2) = 0 then (1 : ℝ) else -1) = -1 := by simp [zne10]
  apply le_antisymm
  · intro f hf
    rw [mem_reComInvariantSubmodule_parity_iff] at hf
    have e00 := hf 0 0 0; have e01 := hf 0 0 1; have e02 := hf 0 1 0; have e03 := hf 0 1 1
    have e10 := hf 1 0 0; have e11 := hf 1 0 1; have e12 := hf 1 1 0; have e13 := hf 1 1 1
    have e20 := hf 2 0 0; have e21 := hf 2 0 1; have e22 := hf 2 1 0; have e23 := hf 2 1 1
    dsimp only [canonicalParityFlip] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23
    simp only [z01, z11] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23
    let c₀ : ℝ := (f (.neSw, 0, 1) + f (.neSw, 1, 1)) / 2
    let c₁ : ℝ := c₀ - f (.nwSe, 1, 1)
    let c₂ : ℝ := f (.ns, 1, 1) - c₀
    let c₃ : ℝ := (f (.neSw, 0, 1) - f (.neSw, 1, 1)) / 2
    have hcomb : f = c₀ • parityRealBasisVec 0 + c₁ • parityRealBasisVec 1 +
        c₂ • parityRealBasisVec 2 + c₃ • parityRealBasisVec 3 := by
      ext ⟨d, u, v⟩
      cases d <;>
        rcases zmod2_cases u with rfl | rfl <;>
        rcases zmod2_cases v with rfl | rfl <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parityRealBasisVec,
          z00, z01, z10, z11, ite_true, ite1] <;>
        dsimp only [c₀, c₁, c₂, c₃] <;> linarith
    rw [hcomb]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_reComInvariantSubmodule_parity_iff]
    intro k u v
    fin_cases i <;> fin_cases k <;>
      rcases zmod2_cases u with rfl | rfl <;>
      rcases zmod2_cases v with rfl | rfl <;>
      simp only [Fin.mk_one, Fin.reduceFinMk, canonicalParityFlip,
        parityRealBasisVec, z00, z01, z10, z11, ite_true, ite1] <;>
      norm_num

/-- The real vector space `I_ℝ(T_{ℤ₂})` has dimension `4`
(`Connectivity_full_revision.tex:1151`). -/
theorem finrank_reComInvariantSubmodule_real_parity :
    Module.finrank ℝ (reComInvariantSubmodule ℝ parityTileType) = 4 := by
  rw [reComInvariantSubmodule_real_parity,
    finrank_span_eq_card linearIndependent_parityRealBasisVec, Fintype.card_fin]

/-! #### 3.2 `ZMod 2` Basis (`dim_{𝔽₂} I_{ℤ₂}(T_{ℤ₂}) = 6`) & Item-5 Discrepancy -/

/-- Explicit `6`-element `ZMod 2`-basis of `reComInvariantSubmodule (ZMod 2) parityTileType`:
- `0..2`: parities of all `a`, `b`, `c` tiles (`Connectivity_full_revision.tex:1161-1163`),
- `3`: `#a_{u odd} + #b_{u odd}` (`Connectivity_full_revision.tex:1164`),
- `4`: `#b_{v odd} + #c_{v odd}`,
- `5`: `#a_{u+v odd} + #c_{u+v odd}`. -/
def parityZMod2BasisVec : Fin 6 → ParityDominoTile → ZMod 2
  | 0, (.nwSe, _, _) => 1
  | 0, _ => 0
  | 1, (.ns, _, _) => 1
  | 1, _ => 0
  | 2, (.neSw, _, _) => 1
  | 2, _ => 0
  | 3, (.nwSe, u, _) => u
  | 3, (.ns, u, _) => u
  | 3, _ => 0
  | 4, (.ns, _, v) => v
  | 4, (.neSw, _, v) => v
  | 4, _ => 0
  | 5, (.nwSe, u, v) => u + v
  | 5, (.neSw, u, v) => u + v
  | 5, _ => 0

/-- Linear independence over `ZMod 2` of the `6` vectors `parityZMod2BasisVec`. -/
theorem linearIndependent_parityZMod2BasisVec :
    LinearIndependent (ZMod 2) parityZMod2BasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have eval_at : ∀ t : ParityDominoTile, ∑ i : Fin 6, g i * parityZMod2BasisVec i t = 0 :=
    fun t ↦ by simpa [Finset.sum_apply] using congrFun hg t
  have h0 := eval_at (.nwSe, 0, 0); have h1 := eval_at (.nwSe, 0, 1)
  have h2 := eval_at (.nwSe, 1, 0); have h3 := eval_at (.ns, 0, 0)
  have h4 := eval_at (.ns, 0, 1); have h5 := eval_at (.neSw, 0, 0)
  simp only [Fin.sum_univ_six, parityZMod2BasisVec] at h0 h1 h2 h3 h4 h5
  have solve6 : ∀ g0 g1 g2 g3 g4 g5 : ZMod 2,
      g0 * 1 + g1 * 0 + g2 * 0 + g3 * 0 + g4 * 0 + g5 * (0 + 0) = 0 →
      g0 * 1 + g1 * 0 + g2 * 0 + g3 * 0 + g4 * 0 + g5 * (0 + 1) = 0 →
      g0 * 1 + g1 * 0 + g2 * 0 + g3 * 1 + g4 * 0 + g5 * (1 + 0) = 0 →
      g0 * 0 + g1 * 1 + g2 * 0 + g3 * 0 + g4 * 0 + g5 * 0 = 0 →
      g0 * 0 + g1 * 1 + g2 * 0 + g3 * 0 + g4 * 1 + g5 * 0 = 0 →
      g0 * 0 + g1 * 0 + g2 * 1 + g3 * 0 + g4 * 0 + g5 * (0 + 0) = 0 →
      g0 = 0 ∧ g1 = 0 ∧ g2 = 0 ∧ g3 = 0 ∧ g4 = 0 ∧ g5 = 0 := by decide
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ :=
    solve6 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) h0 h1 h2 h3 h4 h5
  intro i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5

/-- Over `ZMod 2`, `reComInvariantSubmodule (ZMod 2) parityTileType` is spanned by the `6`
basis vectors `parityZMod2BasisVec`. -/
theorem reComInvariantSubmodule_zmod2_parity :
    reComInvariantSubmodule (ZMod 2) parityTileType =
      Submodule.span (ZMod 2) (Set.range parityZMod2BasisVec) := by
  have zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have z01 : (0 : ZMod 2) + 1 = 1 := rfl
  have z11 : (1 : ZMod 2) + 1 = 0 := rfl
  apply le_antisymm
  · intro f hf
    rw [mem_reComInvariantSubmodule_parity_iff] at hf
    have e00 := hf 0 0 0; have e01 := hf 0 0 1
    have e10 := hf 1 0 0; have e11 := hf 1 0 1; have e12 := hf 1 1 0
    have e22 := hf 2 1 0
    dsimp only [canonicalParityFlip] at e00 e01 e10 e11 e12 e22
    simp only [z01, z11] at e00 e01 e10 e11 e12 e22
    have h_a11 : f (.nwSe, 1, 1) =
        f (.nwSe, 0, 0) + f (.nwSe, 0, 1) + f (.nwSe, 1, 0) :=
      (by decide : ∀ x0 x1 x2 x3 x4 x6 : ZMod 2,
        x4 + x6 - x2 - x1 = 0 → x6 + x4 - x0 - x3 = 0 → x3 = x0 + x1 + x2) _ _ _ _ _ _ e10 e12
    have h_b10 : f (.ns, 1, 0) =
        f (.ns, 0, 0) + f (.nwSe, 0, 1) + f (.nwSe, 1, 0) :=
      (by decide : ∀ x1 x2 x4 x6 : ZMod 2,
        x4 + x6 - x2 - x1 = 0 → x6 = x4 + x1 + x2) _ _ _ _ e10
    have h_b11 : f (.ns, 1, 1) =
        f (.ns, 0, 1) + f (.nwSe, 0, 1) + f (.nwSe, 1, 0) :=
      (by decide : ∀ x0 x1 x2 x3 x5 x7 : ZMod 2,
        x3 = x0 + x1 + x2 → x5 + x7 - x3 - x0 = 0 → x7 = x5 + x1 + x2) _ _ _ _ _ _ h_a11 e11
    have h_c11 : f (.neSw, 1, 1) =
        f (.neSw, 0, 0) + f (.ns, 0, 0) + f (.ns, 0, 1) :=
      (by decide : ∀ x4 x5 x8 x11 : ZMod 2,
        x5 + x4 - x8 - x11 = 0 → x11 = x8 + x4 + x5) _ _ _ _ e01
    have h_c01 : f (.neSw, 0, 1) =
        f (.neSw, 0, 0) + f (.ns, 0, 0) + f (.ns, 0, 1) +
          f (.nwSe, 0, 0) + f (.nwSe, 0, 1) :=
      (by decide : ∀ x0 x1 x4 x5 x8 x9 x11 : ZMod 2,
        x11 = x8 + x4 + x5 → x11 + x9 - x0 - x1 = 0 → x9 = x8 + x4 + x5 + x0 + x1)
        _ _ _ _ _ _ _ h_c11 e22
    have h_c10 : f (.neSw, 1, 0) =
        f (.neSw, 0, 0) + f (.nwSe, 0, 0) + f (.nwSe, 0, 1) :=
      (by decide : ∀ x0 x1 x4 x5 x8 x9 x10 : ZMod 2,
        x9 = x8 + x4 + x5 + x0 + x1 → x4 + x5 - x9 - x10 = 0 → x10 = x8 + x0 + x1)
        _ _ _ _ _ _ _ h_c01 e00
    let w0 := f (.nwSe, 0, 0)
    let w1 := f (.ns, 0, 0)
    let w2 := f (.neSw, 0, 0)
    let w3 := f (.nwSe, 1, 0) + f (.nwSe, 0, 1)
    let w4 := f (.ns, 0, 1) + f (.ns, 0, 0)
    let w5 := f (.nwSe, 0, 1) + f (.nwSe, 0, 0)
    have cancel2 : ∀ p q : ZMod 2, q = p + (q + p) := by decide
    have cancel3 : ∀ p q r : ZMod 2, r = p + (r + q) + (q + p) := by decide
    have id_a11 : ∀ p q r : ZMod 2, p + q + r = p + (r + q) + (q + p) * (1 + 1) := by decide
    have id3 : ∀ p q r : ZMod 2, p + q + r = p + (r + q) := by decide
    have id4 : ∀ p q r s : ZMod 2, p + r + s = q + (s + r) + (p + q) := by decide
    have id5 : ∀ p q r s t : ZMod 2, p + q + r + s + t = p + (r + q) + (t + s) := by decide
    have id_c11 : ∀ p q r s t : ZMod 2,
        p + q + r = p + (r + q) + (t + s) * (1 + 1) := by decide
    have hcomb : f =
        w0 • parityZMod2BasisVec 0 + w1 • parityZMod2BasisVec 1 +
          w2 • parityZMod2BasisVec 2 + w3 • parityZMod2BasisVec 3 +
          w4 • parityZMod2BasisVec 4 + w5 • parityZMod2BasisVec 5 := by
      ext ⟨d, u, v⟩
      cases d
      · -- d = .nwSe (note simp closes (0, 0), leaving 3 subgoals!)
        rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parityZMod2BasisVec,
            zero_add, add_zero, mul_zero, mul_one] <;>
          dsimp only [w0, w1, w2, w3, w4, w5]
        · exact cancel2 _ _
        · exact cancel3 _ _ _
        · rw [h_a11]; exact id_a11 _ _ _
      · -- d = .ns (simp closes (0, 0), leaving 3 subgoals!)
        rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parityZMod2BasisVec,
            zero_add, add_zero, mul_zero, mul_one] <;>
          dsimp only [w0, w1, w2, w3, w4, w5]
        · exact cancel2 _ _
        · rw [h_b10]; exact id3 _ _ _
        · rw [h_b11]; exact id4 _ _ _ _
      · -- d = .neSw (simp closes (0, 0), leaving 3 subgoals!)
        rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parityZMod2BasisVec,
            zero_add, add_zero, mul_zero, mul_one] <;>
          dsimp only [w0, w1, w2, w3, w4, w5]
        · rw [h_c01]; exact id5 _ _ _ _ _
        · rw [h_c10]; exact id3 _ _ _
        · rw [h_c11]; exact id_c11 _ _ _ _ _
    rw [hcomb]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_reComInvariantSubmodule_parity_iff]
    intro k u v
    fin_cases i <;> fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

/-- Over `ZMod 2`, the recombination invariant space `I_{ℤ₂}(T_{ℤ₂})` has dimension `6`
(correcting the dimension `5` stated in `Connectivity_full_revision.tex:1159`). -/
theorem finrank_reComInvariantSubmodule_zmod2_parity :
    Module.finrank (ZMod 2) (reComInvariantSubmodule (ZMod 2) parityTileType) = 6 := by
  rw [reComInvariantSubmodule_zmod2_parity,
    finrank_span_eq_card linearIndependent_parityZMod2BasisVec, Fintype.card_fin]

/-- Repaired item-5 `ZMod 2` invariant (`#a_{u+v odd} + #b_{v odd} + #c_{u odd}`), equal to
`parityZMod2BasisVec 4 + parityZMod2BasisVec 5`. -/
def repairedParityZMod2Item5 : ParityDominoTile → ZMod 2
  | (.nwSe, u, v) => u + v
  | (.ns, _, v) => v
  | (.neSw, u, _) => u

/-- `repairedParityZMod2Item5` equals `parityZMod2BasisVec 4 + parityZMod2BasisVec 5` and belongs
to `reComInvariantSubmodule (ZMod 2) parityTileType`. -/
theorem repairedParityZMod2Item5_mem :
    repairedParityZMod2Item5 = parityZMod2BasisVec 4 + parityZMod2BasisVec 5 ∧
      repairedParityZMod2Item5 ∈ reComInvariantSubmodule (ZMod 2) parityTileType := by
  have hEq : repairedParityZMod2Item5 = parityZMod2BasisVec 4 + parityZMod2BasisVec 5 := by
    ext ⟨d, u, v⟩; rcases d with _ | _ | _ <;> fin_cases u <;> fin_cases v <;> decide
  refine ⟨hEq, ?_⟩
  rw [hEq, reComInvariantSubmodule_zmod2_parity]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨4, rfl⟩) (Submodule.subset_span ⟨5, rfl⟩)

/-- Literal item-5 `ZMod 2` functional written in `Connectivity_full_revision.tex:1165`:
`#a_{u+v odd} + #b_{u+v even} + #c_{u odd}`. -/
def literalParityZMod2Item5 : ParityDominoTile → ZMod 2
  | (.nwSe, u, v) => u + v
  | (.ns, u, v) => u + v + 1
  | (.neSw, u, _) => u

/-- **Counterexample to Literal Item 5 (Algebraic Form)**: `literalParityZMod2Item5` is not in
`reComInvariantSubmodule (ZMod 2) parityTileType`. -/
theorem not_mem_reComInvariantSubmodule_literalParityZMod2Item5 :
    literalParityZMod2Item5 ∉ reComInvariantSubmodule (ZMod 2) parityTileType := by
  rw [mem_reComInvariantSubmodule_parity_iff]
  intro h
  have h100 := h 1 0 0
  revert h100
  decide

/-- **Counterexample to Literal Item 5 (Metagraph Tiling Form)**: on the `4`-cell unit diamond
`Reg = triangularDiamondNsNwSe (0, 0) = {(0, 0), (0, 1), (1, 1), (1, 2)}`, there exist two
ReCom-adjacent `2`-districtings `P₁` and `P₂` on which `literalParityZMod2Item5` evaluates to `1`
and `0` respectively. -/
theorem exists_adj_tilings_literalParityZMod2Item5_ne :
    let Reg := triangularDiamondNsNwSe (0, 0)
    ∃ P₁ P₂ : {P : Finpartition Reg // triangularLatticeGraph.IsDistricting Reg 2 P},
      (triangularLatticeGraph.reComMetagraph Reg 2).Adj P₁ P₂ ∧
      literalParityZMod2Item5 ⬝ᵥ tilingCountVec (ZMod 2) parityTileType P₁.1 = 1 ∧
      literalParityZMod2Item5 ⬝ᵥ tilingCountVec (ZMod 2) parityTileType P₂.1 = 0 := by
  let Reg : Finset (ℤ × ℤ) := triangularDiamondNsNwSe (0, 0)
  let D₁ : Finset (ℤ × ℤ) := {(0, 0), (0, 1)}
  let D₂ : Finset (ℤ × ℤ) := {(1, 1), (1, 2)}
  let E₁ : Finset (ℤ × ℤ) := {(0, 0), (1, 1)}
  let E₂ : Finset (ℤ × ℤ) := {(0, 1), (1, 2)}
  let P₁₀ : Finpartition Reg :=
    mkPairFinpartition D₁ D₂ (by decide) (by decide) (by decide) (by decide)
  let P₂₀ : Finpartition Reg :=
    mkPairFinpartition E₁ E₂ (by decide) (by decide) (by decide) (by decide)
  have hP₁_parts : P₁₀.parts = {D₁, D₂} := rfl
  have hP₂_parts : P₂₀.parts = {E₁, E₂} := rfl
  have hP₁ : triangularLatticeGraph.IsDistricting Reg 2 P₁₀ := by
    rw [isDistricting_two_iff, hP₁_parts]
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD'
    · exact ⟨(0, 0), (0, 1), by decide, rfl⟩
    · rw [Finset.mem_singleton.mp hD']; exact ⟨(1, 1), (1, 2), by decide, rfl⟩
  have hP₂ : triangularLatticeGraph.IsDistricting Reg 2 P₂₀ := by
    rw [isDistricting_two_iff, hP₂_parts]
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD'
    · exact ⟨(0, 0), (1, 1), by decide, rfl⟩
    · rw [Finset.mem_singleton.mp hD']; exact ⟨(0, 1), (1, 2), by decide, rfl⟩
  refine ⟨⟨P₁₀, hP₁⟩, ⟨P₂₀, hP₂⟩, ?_, ?_, ?_⟩
  · rw [reComMetagraph_two_adj_iff]
    refine ⟨fun hEq ↦ ?_, (0, 0), (0, 1), (1, 1), (1, 2),
      by rw [show (⟨P₁₀, hP₁⟩ : {P // _}).1.parts = {D₁, D₂} from rfl]; simp [D₁],
      by rw [show (⟨P₁₀, hP₁⟩ : {P // _}).1.parts = {D₁, D₂} from rfl]; simp [D₂],
      by decide, by decide, by decide, ?_⟩
    · have hm : D₁ ∈ P₂₀.parts := by
        have hparts_eq : P₁₀.parts = P₂₀.parts := congrArg (fun X ↦ X.1.parts) hEq
        rw [← hparts_eq, hP₁_parts]; simp
      rw [hP₂_parts] at hm; revert hm; decide
    · change P₂₀.parts = insert E₁ (insert E₂ ((P₁₀.parts.erase D₁).erase D₂))
      rw [hP₁_parts, hP₂_parts]; decide
  · rw [dotProduct_tilingCountVec]
    change ∑ D ∈ P₁₀.parts, literalParityZMod2Item5 (parityTileType D) = 1
    rw [hP₁_parts, Finset.sum_pair (by decide : D₁ ≠ D₂)]
    have t1 : parityTileType D₁ = (.ns, 0, 0) := by simpa [D₁] using parityTileType_ns (0, 0)
    have t2 : parityTileType D₂ = (.ns, 1, 0) := by simpa [D₂] using parityTileType_ns (1, 1)
    rw [t1, t2]; decide
  · rw [dotProduct_tilingCountVec]
    change ∑ D ∈ P₂₀.parts, literalParityZMod2Item5 (parityTileType D) = 0
    rw [hP₂_parts, Finset.sum_pair (by decide : E₁ ≠ E₂)]
    have t1 : parityTileType E₁ = (.nwSe, 1, 0) := by simpa [E₁] using parityTileType_nwSe (0, 0)
    have t2 : parityTileType E₂ = (.nwSe, 0, 1) := by
      simpa [E₂] using (parityTileType_nwSe (0, 1)).trans (by decide)
    rw [t1, t2]; decide

end TwelveParityTiles

end Papers.arxiv_2606_10152
