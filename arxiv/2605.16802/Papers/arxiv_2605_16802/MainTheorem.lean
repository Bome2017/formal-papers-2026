module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ge, "Unbounded mean convex domains in
   Euclidean space", arXiv:2605.16802, https://arxiv.org/abs/2605.16802. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16802.SecondVariation
public import Papers.arxiv_2605_16802.Examples

/-!
# Main Theorem and Non-Vacuity Instantiations (`arXiv:2605.16802`)

This module exports the headline theorem (`\label{thm:Main}`, resolving Gromov's conjecture) of
Jian Ge's *Unbounded mean convex domains in Euclidean space* (`arXiv:2605.16802`), together with
intended-domain instantiations on both Euclidean slabs (`slabDomain`) and a genuinely curved
non-flat unbounded mean-convex domain in `ℝ⁴` (`curvedSlabDomain4`) whose upper boundary component
has strictly positive mean curvature everywhere yet infimal mean curvature zero.

## Main declarations

* `Papers.arxiv_2605_16802.unbounded_meanConvex_inf_meanCurvature_eq_zero`:
  for a connected unbounded `C^2` mean-convex domain `X ⊆ ℝⁿ` with disconnected boundary
  `frontier X` and any connected component `S ⊆ frontier X`, `sInf (meanCurvature X '' S) = 0`.
* `Papers.arxiv_2605_16802.unbounded_meanConvex_not_meanCurvature_separated_from_zero`:
  no boundary component `S ⊆ frontier X` can satisfy `∀ p ∈ S, c ≤ meanCurvature X p` for `c > 0`.
* `Papers.arxiv_2605_16802.slabDomain_instantiates_mainTheorem`:
  joint intended-domain instantiation on Euclidean slabs `slabDomain n a b` (`2 ≤ n`, `a < b`).
* `Papers.arxiv_2605_16802.curvedSlabDomain4_instantiates_mainTheorem`:
  joint intended-domain instantiation on the curved non-flat domain `curvedSlabDomain4 ⊆ ℝ⁴`,
  exhibiting strictly positive pointwise mean curvature `0 < meanCurvature` everywhere on
  `curvedUpperBoundary4` alongside
  `sInf (meanCurvature curvedSlabDomain4 '' curvedUpperBoundary4) = 0`.

## Source correspondence

* `MC.tex` (`arXiv:2605.16802`):
  Section 0 (`\label{thm:Main}`, resolving Gromov's conjecture for unbounded mean-convex domains)
  and Section 1 (penalized-distance first and second variation proof).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16802

open Set

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Let `X ⊆ ℝⁿ` be a connected unbounded open domain with `C^2` smooth boundary
(`HasC2Boundary X`). Assume `X` is mean convex (`IsMeanConvex X`) with respect to its outward unit
normal `outwardUnitNormal X`. If `frontier X` is disconnected (`¬ IsPreconnected (frontier X)`),
then for every connected component `S ⊆ frontier X` (`IsBoundaryComponent X S`),
`sInf (meanCurvature X '' S) = 0`. -/
theorem unbounded_meanConvex_inf_meanCurvature_eq_zero {n : ℕ} {X S : Set Euc[n]}
    (hX : HasC2Boundary X) (hmc : IsMeanConvex X) (hconn : IsConnected X)
    (hunb : ¬ Bornology.IsBounded X) (hdisc : ¬ IsPreconnected (frontier X))
    (hS : IsBoundaryComponent X S) :
    sInf (meanCurvature X '' S) = 0 :=
  inf_meanCurvature_eq_zero hX hmc hconn hunb hdisc hS

/-- For any connected unbounded open domain `X ⊆ ℝⁿ` with `C^2` smooth boundary (`HasC2Boundary X`)
that is mean convex (`IsMeanConvex X`) and has disconnected boundary
(`¬ IsPreconnected (frontier X)`), no connected component `S ⊆ frontier X` has mean curvature
uniformly bounded below by a positive constant `c > 0`. -/
theorem unbounded_meanConvex_not_meanCurvature_separated_from_zero {n : ℕ} {X S : Set Euc[n]}
    (hX : HasC2Boundary X) (hmc : IsMeanConvex X) (hconn : IsConnected X)
    (hunb : ¬ Bornology.IsBounded X) (hdisc : ¬ IsPreconnected (frontier X))
    (hS : IsBoundaryComponent X S) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ meanCurvature X p :=
  not_exists_pos_le_meanCurvature hX hmc hconn hunb hdisc hS

/-- For any `n ≥ 2` and `a < b`, the open Euclidean slab
`slabDomain n a b = {x : EuclideanSpace ℝ (Fin n) | a < x 0 ∧ x 0 < b}` simultaneously satisfies
every hypothesis of `unbounded_meanConvex_inf_meanCurvature_eq_zero` on its boundary component
`S_a = {x | x 0 = a}`, and its infimal mean curvature equals `0`. -/
theorem slabDomain_instantiates_mainTheorem {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {a b : ℝ} (hab : a < b) :
    let X := slabDomain n a b
    let S := {x : Euc[n] | x 0 = a}
    HasC2Boundary X ∧
    IsMeanConvex X ∧
    IsConnected X ∧
    ¬ Bornology.IsBounded X ∧
    ¬ IsPreconnected (frontier X) ∧
    IsBoundaryComponent X S ∧
    sInf (meanCurvature X '' S) = 0 := by
  have hX := slabDomain_hasC2Boundary (n := n) hab
  have hmc := slabDomain_isMeanConvex (n := n) hab
  have hconn := slabDomain_isConnected (n := n) hab
  have hunb := slabDomain_unbounded (n := n) hn hab
  have hdisc := slabDomain_frontier_not_isPreconnected (n := n) hab
  have hS := slabDomain_left_component (n := n) hab
  exact ⟨hX, hmc, hconn, hunb, hdisc, hS,
    unbounded_meanConvex_inf_meanCurvature_eq_zero hX hmc hconn hunb hdisc hS⟩

/-- Non-flat curved intended-domain instantiation in `ℝ⁴`: the domain
`curvedSlabDomain4 = {x : Euc[4] | 0 < x 0 ∧ x 0 < 1 + (√(1 + x 1² + x 2² + x 3²))⁻¹}`
simultaneously satisfies every hypothesis of `unbounded_meanConvex_inf_meanCurvature_eq_zero` on
its curved upper boundary component `curvedUpperBoundary4`, has strictly positive mean curvature at
every point of `curvedUpperBoundary4`, and satisfies
`sInf (meanCurvature curvedSlabDomain4 '' curvedUpperBoundary4) = 0`. -/
theorem curvedSlabDomain4_instantiates_mainTheorem :
    HasC2Boundary curvedSlabDomain4 ∧
    IsMeanConvex curvedSlabDomain4 ∧
    IsConnected curvedSlabDomain4 ∧
    ¬ Bornology.IsBounded curvedSlabDomain4 ∧
    ¬ IsPreconnected (frontier curvedSlabDomain4) ∧
    IsBoundaryComponent curvedSlabDomain4 curvedUpperBoundary4 ∧
    (∀ x ∈ curvedUpperBoundary4, 0 < meanCurvature curvedSlabDomain4 x) ∧
    sInf (meanCurvature curvedSlabDomain4 '' curvedUpperBoundary4) = 0 :=
  ⟨curvedSlabDomain4_hasC2Boundary,
    curvedSlabDomain4_isMeanConvex,
    curvedSlabDomain4_isConnected,
    curvedSlabDomain4_unbounded,
    curvedSlabDomain4_frontier_not_isPreconnected,
    curvedUpperBoundary4_isBoundaryComponent,
    curvedSlabDomain4_meanCurvature_pos,
    unbounded_meanConvex_inf_meanCurvature_eq_zero
      curvedSlabDomain4_hasC2Boundary
      curvedSlabDomain4_isMeanConvex
      curvedSlabDomain4_isConnected
      curvedSlabDomain4_unbounded
      curvedSlabDomain4_frontier_not_isPreconnected
      curvedUpperBoundary4_isBoundaryComponent⟩

end Papers.arxiv_2605_16802
