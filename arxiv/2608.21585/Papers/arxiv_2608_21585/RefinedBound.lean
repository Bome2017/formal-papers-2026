module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Tommaso Cremaschi, "The
   Asayama-Matsumoto conjecture and a refined discrepancy bound", arXiv:2608.21585,
   https://arxiv.org/abs/2608.21585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.BalancedFourColor
public import Papers.arxiv_2608_21585.Bounds

import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Refined Discrepancy Bound for Plane Triangulations

Formalizes the refined polychromatic discrepancy bound
$U(n) = n - 2 \lceil (n + 2) / 3 \rceil$ for $n$-vertex plane triangulations with $n \ge 6$ and
$n \not\equiv 5 \pmod 6$:

1. **Balanced four-coloring to refined discrepancy**:
   `exists_polychromatic_ceil_add_two_div_three_of_balanced_four` and
   `exists_isTrianglePolychromatic_refinedBound_of_balanced_four`, implementing the
   three-residue-class case analysis ($n = 3q$, $n = 3q + 1$, and $n = 3q + 2$ with $q$ even)
   via `twoPlusTwoMerge` and `threeColorSplit`.
2. **Refined discrepancy bound across plane triangulation carriers**:
   Wagner-planar, topologically planar, `PlanarRotation`, and genus-`0` `SurfaceEmbedding`
   results in `ℕ`, `ℤ`-ceiling, and `ℕ∞` (including `¬ Nat.ModEq 6 ... 5` variants).
3. **Joint non-vacuity on genuine plane triangulations**:
   `exists_triangulation_attaining_refined_hypotheses`, constructing a connected $3$-connected
   genus-$0$ orientable strong triangulation for every $n \ge 6$ with $n \not\equiv 5 \pmod 6$.

## Main declarations

* `Papers.arxiv_2608_21585.exists_polychromatic_ceil_add_two_div_three_of_balanced_four`,
  `Papers.arxiv_2608_21585.exists_isTrianglePolychromatic_refinedBound_of_balanced_four`.
* `Papers.arxiv_2608_21585.wagnerPlanar_exists_polychromatic_le_refinedBound`,
  `Papers.arxiv_2608_21585.topologicallyPlanar_exists_polychromatic_le_refinedBound`.
* `Papers.arxiv_2608_21585.rotation_exists_polychromatic_le_refinedBound`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_le_refinedBound`,
  `Papers.arxiv_2608_21585.rotationDiscrepancy_cast_int_le_refined`,
  `Papers.arxiv_2608_21585.enatRotationDiscrepancy_le_refinedBound`.
* `Papers.arxiv_2608_21585.surface_exists_polychromatic_le_refinedBound`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_le_refinedBound`,
  `Papers.arxiv_2608_21585.surfaceDiscrepancy_cast_int_le_refined`,
  `Papers.arxiv_2608_21585.enatSurfaceDiscrepancy_le_refinedBound`.
* `Papers.arxiv_2608_21585.exists_triangulation_attaining_refined_hypotheses`.

## Source correspondence

Corresponds to `asayama_matsumoto_conj.tex` (`arXiv:2608.21585`),
Section 2.

## Formalization Notes

None.
-/

public section

universe u w

open scoped Finset

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Combinatorial Engine from Balanced Four-Colorings -/

section RefinedEngine

private lemma card_filter_true_add_card_filter_false {V : Type*} [Fintype V] (c : V → Bool) :
    #{v : V | c v = true} + #{v : V | c v = false} = Fintype.card V := by
  have hpart : #{v : V | c v = true} + #{v : V | ¬ c v = true} = Fintype.card V :=
    Finset.card_filter_add_card_filter_not (fun v ↦ c v = true)
  have hneg : #{v : V | ¬ c v = true} = #{v : V | c v = false} :=
    congrArg Finset.card (by ext v; simp)
  rwa [hneg] at hpart

private lemma exists_threeColorSplit_singleton {V : Type*} [Fintype V] {G : SimpleGraph V}
    (χ : G.Coloring (Fin 4)) (h3 : #{v : V | χ v = 3} = 0)
    (h0_pos : 0 < #{v : V | χ v = 0}) :
    ∃ c : V → Bool, IsTrianglePolychromatic G c ∧
      #{v : V | c v = true} = #{v : V | χ v = 1} + 1 ∧
      #{v : V | c v = false} = #{v : V | χ v = 2} + (#{v : V | χ v = 0} - 1) := by
  classical
  have hχ3 : ∀ v : V, χ v ≠ 3 := fun v hv ↦ by
    have hmem : v ∈ Finset.univ.filter (fun u : V ↦ χ u = 3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hpos : 0 < #{u : V | χ u = 3} := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp h0_pos
  have hv₀_col : χ v₀ = 0 := (Finset.mem_filter.mp hv₀).2
  let S : Finset V := {v₀}
  have hS : ∀ v ∈ S, χ v = 0 := fun v hv ↦ by
    rw [Finset.mem_singleton.mp hv, hv₀_col]
  obtain ⟨hpoly, ht, hf⟩ := isTrianglePolychromatic_threeColorSplit χ hχ3 S hS
  refine ⟨threeColorSplit χ S, hpoly, ?_, ?_⟩
  · simpa [S] using ht
  · simpa [S] using hf

/-- Given a finite simple graph `G` on `n ≥ 6` vertices with `n % 6 ≠ 5` and a proper `4`-coloring
`χ` whose color-class cardinalities are antitone and satisfy `2 * #{v | χ v = 0} < Fintype.card V`,
there exists a triangle-polychromatic Boolean coloring `c` whose two color classes both have
cardinality at least `⌈((Fintype.card V : ℝ) + 2) / 3⌉₊`. -/
theorem exists_polychromatic_ceil_add_two_div_three_of_balanced_four
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5)
    (χ : G.Coloring (Fin 4))
    (hanti : Antitone (fun i : Fin 4 ↦ #{v : V | χ v = i}))
    (hlt : 2 * #{v : V | χ v = 0} < Fintype.card V) :
    ∃ c : V → Bool, IsTrianglePolychromatic G c ∧
      ⌈((Fintype.card V : ℝ) + 2) / 3⌉₊ ≤ #{v : V | c v = true} ∧
      ⌈((Fintype.card V : ℝ) + 2) / 3⌉₊ ≤ #{v : V | c v = false} := by
  set n := Fintype.card V
  set a := #{v : V | χ v = 0}
  set b := #{v : V | χ v = 1}
  set c_sz := #{v : V | χ v = 2}
  set d := #{v : V | χ v = 3}
  set r := #{v : V | twoPlusTwoMerge χ v = true}
  set s := #{v : V | twoPlusTwoMerge χ v = false}
  obtain ⟨hr_eq, hs_eq, ⟨_, hr_real_lt⟩, ⟨hr_ceil, hs_ceil⟩, _⟩ :=
    twoPlusTwoMerge_bounds χ hanti hlt
  have hsum : r + s = n := card_filter_true_add_card_filter_false (twoPlusTwoMerge χ)
  have hr_lt : 3 * r < 2 * n := by
    have h : (3 : ℝ) * (r : ℝ) < 2 * (n : ℝ) := by linarith
    exact_mod_cast h
  rw [natCeil_div_three_eq] at hr_ceil hs_ceil
  have h01 : b ≤ a := hanti (by decide : (0 : Fin 4) ≤ 1)
  have h12 : c_sz ≤ b := hanti (by decide : (1 : Fin 4) ≤ 2)
  have h23 : d ≤ c_sz := hanti (by decide : (2 : Fin 4) ≤ 3)
  rw [natCeil_add_two_div_three_eq]
  have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod3 with hm0 | hm1 | hm2
  · by_cases hr_hi : n / 3 + 1 ≤ r
    · refine ⟨twoPlusTwoMerge χ, isTrianglePolychromatic_twoPlusTwoMerge χ, ?_, ?_⟩ <;> omega
    · obtain ⟨c, hpoly, ht, hf⟩ :=
        exists_threeColorSplit_singleton χ (by omega) (by omega)
      refine ⟨c, hpoly, ?_, ?_⟩ <;> omega
  · refine ⟨twoPlusTwoMerge χ, isTrianglePolychromatic_twoPlusTwoMerge χ, ?_, ?_⟩ <;> omega
  · by_cases hboth : n / 3 + 2 ≤ r ∧ n / 3 + 2 ≤ s
    · refine ⟨twoPlusTwoMerge χ, isTrianglePolychromatic_twoPlusTwoMerge χ, ?_, ?_⟩ <;> omega
    · have hr_or_s : r = n / 3 + 1 ∨ s = n / 3 + 1 := by omega
      rcases hr_or_s with hr1 | hs1
      · obtain ⟨c, hpoly, ht, hf⟩ :=
          exists_threeColorSplit_singleton χ (by omega) (by omega)
        refine ⟨c, hpoly, ?_, ?_⟩ <;> omega
      · exfalso
        omega

/-- Given a finite simple graph `G` on `n ≥ 6` vertices with `n % 6 ≠ 5` and a proper `4`-coloring
`χ` whose color-class cardinalities are antitone and satisfy `2 * #{v | χ v = 0} < Fintype.card V`,
there exists a triangle-polychromatic Boolean coloring `c` with
`coloringDiscrepancy c ≤ refinedBound (Fintype.card V)`. -/
theorem exists_isTrianglePolychromatic_refinedBound_of_balanced_four
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5)
    (χ : G.Coloring (Fin 4))
    (hanti : Antitone (fun i : Fin 4 ↦ #{v : V | χ v = i}))
    (hlt : 2 * #{v : V | χ v = 0} < Fintype.card V) :
    ∃ c : V → Bool, IsTrianglePolychromatic G c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) := by
  obtain ⟨c, hc, ht, hf⟩ :=
    exists_polychromatic_ceil_add_two_div_three_of_balanced_four hn hmod χ hanti hlt
  refine ⟨c, hc, ?_⟩
  rw [refinedBound_def]
  exact coloringDiscrepancy_le_of_min_le ht hf

end RefinedEngine

/-! ### 2. Refined Discrepancy Bound Across Plane Triangulation Carriers -/

section RefinedBoundTheorems

/-- Every finite Wagner-planar simple graph on `n ≥ 6` vertices with `n % 6 ≠ 5` admits a
triangle-polychromatic Boolean coloring of discrepancy at most `refinedBound (Fintype.card V)`. -/
theorem wagnerPlanar_exists_polychromatic_le_refinedBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    ∃ c : V → Bool, IsTrianglePolychromatic G c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) := by
  obtain ⟨χ, hanti, hlt, _⟩ := hG.exists_balanced_coloring_four (by omega)
  exact exists_isTrianglePolychromatic_refinedBound_of_balanced_four hn hmod χ hanti hlt

/-- Every finite topologically planar simple graph on `n ≥ 6` vertices with `n % 6 ≠ 5` admits a
triangle-polychromatic Boolean coloring of discrepancy at most `refinedBound (Fintype.card V)`. -/
theorem topologicallyPlanar_exists_polychromatic_le_refinedBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    ∃ c : V → Bool, IsTrianglePolychromatic G c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) :=
  wagnerPlanar_exists_polychromatic_le_refinedBound
    ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG) hn hmod

private lemma planarRotation_isWagnerPlanar_of_six_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : G.PlanarRotation) (hconn : G.Connected) (hn : 6 ≤ Fintype.card V) :
    G.IsWagnerPlanar := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  exact P.isWagnerPlanar hconn ⟨⟨(u, v), hadj⟩⟩

/-- Every connected triangular planar rotation system `P : G.PlanarRotation` on `n ≥ 6` vertices
with `n % 6 ≠ 5` admits a `P`-polychromatic Boolean coloring of discrepancy at most
`refinedBound (Fintype.card V)`. -/
theorem rotation_exists_polychromatic_le_refinedBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    ∃ c : V → Bool, IsRotationPolychromatic P c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) := by
  have hG : G.IsWagnerPlanar := planarRotation_isWagnerPlanar_of_six_le P hconn hn
  obtain ⟨c, hc, hdisc⟩ := wagnerPlanar_exists_polychromatic_le_refinedBound hG hn hmod
  exact ⟨c, hc.rotation hP, hdisc⟩

/-- `Nat.ModEq` variant of `rotation_exists_polychromatic_le_refinedBound`. -/
theorem rotation_exists_polychromatic_le_refinedBound_of_not_modEq
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : ¬ Nat.ModEq 6 (Fintype.card V) 5) :
    ∃ c : V → Bool, IsRotationPolychromatic P c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) :=
  rotation_exists_polychromatic_le_refinedBound P hconn hP hn (by simpa [Nat.ModEq] using hmod)

/-- Every connected triangular planar rotation system `P : G.PlanarRotation` on `n ≥ 6` vertices
with `n % 6 ≠ 5` satisfies `rotationDiscrepancy P ≤ refinedBound (Fintype.card V)`. -/
theorem rotationDiscrepancy_le_refinedBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    rotationDiscrepancy P ≤ refinedBound (Fintype.card V) := by
  obtain ⟨c, hc, hdisc⟩ := rotation_exists_polychromatic_le_refinedBound P hconn hP hn hmod
  exact (rotationDiscrepancy_le_of_isPolychromatic hc).trans hdisc

/-- `Nat.ModEq` variant of `rotationDiscrepancy_le_refinedBound`. -/
theorem rotationDiscrepancy_le_refinedBound_of_not_modEq
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : ¬ Nat.ModEq 6 (Fintype.card V) 5) :
    rotationDiscrepancy P ≤ refinedBound (Fintype.card V) :=
  rotationDiscrepancy_le_refinedBound P hconn hP hn (by simpa [Nat.ModEq] using hmod)

/-- Exact integer-ceiling form of the refined discrepancy bound for triangular planar rotations:
for `n = Fintype.card V ≥ 6` with `n % 6 ≠ 5`,
`(rotationDiscrepancy P : ℤ) ≤ (n : ℤ) - 2 * ⌈((n : ℝ) + 2) / 3⌉`. -/
theorem rotationDiscrepancy_cast_int_le_refined
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    (rotationDiscrepancy P : ℤ) ≤
      (Fintype.card V : ℤ) - 2 * ⌈((Fintype.card V : ℝ) + 2) / 3⌉ := by
  rw [← refinedBound_cast_int_eq hn]
  exact Nat.cast_le.mpr (rotationDiscrepancy_le_refinedBound P hconn hP hn hmod)

/-- `ℕ∞`-valued variant of `rotationDiscrepancy_le_refinedBound`. -/
theorem enatRotationDiscrepancy_le_refinedBound
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    enatRotationDiscrepancy P ≤ refinedBound (Fintype.card V) := by
  obtain ⟨c, hc, hdisc⟩ := rotation_exists_polychromatic_le_refinedBound P hconn hP hn hmod
  have hne : (rotationDiscrepancySet P).Nonempty :=
    rotationDiscrepancySet_nonempty_iff.mpr ⟨c, hc⟩
  rw [enatRotationDiscrepancy_eq_coe_of_nonempty hne, Nat.cast_le]
  exact (rotationDiscrepancy_le_of_isPolychromatic hc).trans hdisc

/-- `Nat.ModEq` variant of `enatRotationDiscrepancy_le_refinedBound`. -/
theorem enatRotationDiscrepancy_le_refinedBound_of_not_modEq
    {V : Type*} [Fintype V] {G : SimpleGraph V} (P : G.PlanarRotation)
    (hconn : G.Connected) (hP : P.IsTriangularRotation)
    (hn : 6 ≤ Fintype.card V) (hmod : ¬ Nat.ModEq 6 (Fintype.card V) 5) :
    enatRotationDiscrepancy P ≤ refinedBound (Fintype.card V) :=
  enatRotationDiscrepancy_le_refinedBound P hconn hP hn (by simpa [Nat.ModEq] using hmod)

/-- Every genus-`0` closed 2-cell surface triangulation `Φ : G.SurfaceEmbedding.{u, w}` on
`n ≥ 6` vertices with `n % 6 ≠ 5` admits a `Φ`-polychromatic Boolean coloring of discrepancy at
most `refinedBound (Fintype.card V)`. -/
theorem surface_exists_polychromatic_le_refinedBound
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) := by
  have hG : G.IsWagnerPlanar := Φ.isWagnerPlanar_of_genus_zero hg
  obtain ⟨c, hc, hdisc⟩ := wagnerPlanar_exists_polychromatic_le_refinedBound hG hn hmod
  exact ⟨c, hc.surface htri, hdisc⟩

/-- `Nat.ModEq` variant of `surface_exists_polychromatic_le_refinedBound`. -/
theorem surface_exists_polychromatic_le_refinedBound_of_not_modEq
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : ¬ Nat.ModEq 6 (Fintype.card V) 5) :
    ∃ c : V → Bool, IsSurfacePolychromatic Φ c ∧
      coloringDiscrepancy c ≤ refinedBound (Fintype.card V) :=
  surface_exists_polychromatic_le_refinedBound Φ hg htri hn (by simpa [Nat.ModEq] using hmod)

/-- Every genus-`0` closed 2-cell surface triangulation `Φ : G.SurfaceEmbedding.{u, w}` on
`n ≥ 6` vertices with `n % 6 ≠ 5` satisfies
`surfaceDiscrepancy Φ ≤ refinedBound (Fintype.card V)`. -/
theorem surfaceDiscrepancy_le_refinedBound
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    surfaceDiscrepancy Φ ≤ refinedBound (Fintype.card V) := by
  obtain ⟨c, hc, hdisc⟩ := surface_exists_polychromatic_le_refinedBound Φ hg htri hn hmod
  exact (surfaceDiscrepancy_le_of_isPolychromatic hc).trans hdisc

/-- `Nat.ModEq` variant of `surfaceDiscrepancy_le_refinedBound`. -/
theorem surfaceDiscrepancy_le_refinedBound_of_not_modEq
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : ¬ Nat.ModEq 6 (Fintype.card V) 5) :
    surfaceDiscrepancy Φ ≤ refinedBound (Fintype.card V) :=
  surfaceDiscrepancy_le_refinedBound Φ hg htri hn (by simpa [Nat.ModEq] using hmod)

/-- Exact integer-ceiling form of the refined discrepancy bound for genus-`0` triangulated closed
2-cell surface embeddings: for `n = Fintype.card V ≥ 6` with `n % 6 ≠ 5`,
`(surfaceDiscrepancy Φ : ℤ) ≤ (n : ℤ) - 2 * ⌈((n : ℝ) + 2) / 3⌉`. -/
theorem surfaceDiscrepancy_cast_int_le_refined
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    (surfaceDiscrepancy Φ : ℤ) ≤
      (Fintype.card V : ℤ) - 2 * ⌈((Fintype.card V : ℝ) + 2) / 3⌉ := by
  rw [← refinedBound_cast_int_eq hn]
  exact Nat.cast_le.mpr (surfaceDiscrepancy_le_refinedBound Φ hg htri hn hmod)

/-- `ℕ∞`-valued variant of `surfaceDiscrepancy_le_refinedBound`. -/
theorem enatSurfaceDiscrepancy_le_refinedBound
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : Fintype.card V % 6 ≠ 5) :
    enatSurfaceDiscrepancy Φ ≤ refinedBound (Fintype.card V) := by
  obtain ⟨c, hc, hdisc⟩ := surface_exists_polychromatic_le_refinedBound Φ hg htri hn hmod
  have hne : (surfaceDiscrepancySet Φ).Nonempty :=
    surfaceDiscrepancySet_nonempty_iff.mpr ⟨c, hc⟩
  rw [enatSurfaceDiscrepancy_eq_coe_of_nonempty hne, Nat.cast_le]
  exact (surfaceDiscrepancy_le_of_isPolychromatic hc).trans hdisc

/-- `Nat.ModEq` variant of `enatSurfaceDiscrepancy_le_refinedBound`. -/
theorem enatSurfaceDiscrepancy_le_refinedBound_of_not_modEq
    {V : Type u} [Fintype V] {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) (htri : ∀ f : Φ.Face, Φ.sides f = 3)
    (hn : 6 ≤ Fintype.card V) (hmod : ¬ Nat.ModEq 6 (Fintype.card V) 5) :
    enatSurfaceDiscrepancy Φ ≤ refinedBound (Fintype.card V) :=
  enatSurfaceDiscrepancy_le_refinedBound Φ hg htri hn (by simpa [Nat.ModEq] using hmod)

end RefinedBoundTheorems

/-! ### 3. Joint Non-Vacuity on Concrete Plane Triangulations -/

section NonVacuity

/-- Joint intended-domain non-vacuity for the refined discrepancy bound: for every `n ≥ 6` with
`n % 6 ≠ 5`, there exists a connected, `3`-vertex-connected, topologically planar graph `G` on
`Fin n` with an orientable, strong, genus-`0` closed 2-cell triangulation `Φ : G.SurfaceEmbedding`
whose polychromatic discrepancy set is nonempty and satisfies
`surfaceDiscrepancy Φ ≤ refinedBound n`. -/
theorem exists_triangulation_attaining_refined_hypotheses {n : ℕ}
    (hn : 6 ≤ n) (hmod : n % 6 ≠ 5) :
    ∃ (G : SimpleGraph (Fin n)) (Φ : G.SurfaceEmbedding.{0, 0}),
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        (surfaceDiscrepancySet Φ).Nonempty ∧
        surfaceDiscrepancy Φ ≤ refinedBound n := by
  obtain ⟨G, P, hconn, hP, htop, _, h3⟩ := exists_triangulation_planarRotation (by omega : 3 ≤ n)
  have h1 : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  let hne : Nonempty G.Dart := ⟨⟨(u, v), hadj⟩⟩
  let Φ : G.SurfaceEmbedding.{0, 0} := P.toSurfaceEmbedding hconn hne
  have ho : Φ.IsOrientable := P.isOrientable_toSurfaceEmbedding hconn hne
  have hg : Φ.genus = 0 := P.genus_toSurfaceEmbedding hconn hne
  have hs : Φ.IsStrong := P.isStrong_toSurfaceEmbedding hP hconn hne
  have htri : ∀ f : Φ.Face, Φ.sides f = 3 := P.sides_toSurfaceEmbedding_eq_three hP hconn hne
  have hn' : 6 ≤ Fintype.card (Fin n) := by simpa using hn
  have hmod' : Fintype.card (Fin n) % 6 ≠ 5 := by simpa using hmod
  obtain ⟨c, hc, _⟩ := surface_exists_polychromatic_le_refinedBound Φ hg htri hn' hmod'
  have hne_set : (surfaceDiscrepancySet Φ).Nonempty :=
    surfaceDiscrepancySet_nonempty_iff.mpr ⟨c, hc⟩
  have hle : surfaceDiscrepancy Φ ≤ refinedBound n := by
    simpa using surfaceDiscrepancy_le_refinedBound Φ hg htri hn' hmod'
  exact ⟨G, Φ, hconn, h3 (by omega), htop, ho, hg, hs, htri, hne_set, hle⟩

end NonVacuity

end Papers.arxiv_2608_21585
