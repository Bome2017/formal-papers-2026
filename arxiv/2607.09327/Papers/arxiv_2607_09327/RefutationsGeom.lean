module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2607_09327.Defs
public import Papers.arxiv_2607_09327.PolytopeEdges
public import Papers.arxiv_2607_09327.SeparatorCurve
public import Papers.arxiv_2607_09327.SphericalImage

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Case-2 Refutations: Lemma 5 (`thm:enumerate`) and Section 5 Balancedness

This module commits unconditional, `sorry`-free disproofs under standard Lean axioms of:

1. **Lemma 5 (`thm:enumerate`, `main.tex:824-839`)**: refuted both at `n = 1` (the length bound
   `|C| ≤ √(8|A|)` fails since `√8 < 3`, `not_thm_enumerate_length_bound`) and for every `n ≥ 4`
   on the 3-simplex `efPolyhedron`, where every facet contains a vertex of every separator cycle,
   refuting the final `CheckAllocation` condition (`main.tex:798-800`,
   `not_thm_enumerate_checkAllocation_large_n`).
2. **Section 5 Balancedness (`main.tex:1022-1045`)**: refuted for every `C₂ < 1` and every `n`
   with `3 < (1 - C₂) * n` (and specifically `C₂ = 11 / 12` for every `n ≥ 37`, including
   `n > 1200`) on strictly positive, integer-valued, pairwise non-collinear valuations
   (`not_divide_balanced`, `not_divide_balanced_paper_const`).

## Main results

- `Papers.arxiv_2607_09327.not_thm_enumerate_length_bound`
- `Papers.arxiv_2607_09327.not_thm_enumerate_checkAllocation_large_n`
- `Papers.arxiv_2607_09327.not_divide_balanced`
- `Papers.arxiv_2607_09327.not_divide_balanced_paper_const`
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

/-! ### Part 3: Refutations of Lemma 5 (`thm:enumerate`, `main.tex:824-839`) -/

/-- **Refutation 3a of Lemma 5 (`thm:enumerate`, `main.tex:834`)**: At `n = 1`, the feasible EF
instance `v 0 = (1, 1, 1)`, `k = (2, 2, 2)`, `X 0 = (2, 2, 2)` induces the full-dimensional 3D cube
`P = [0, 2]³`, yet no simple cycle (`len ≥ 3`) satisfies `|C| ≤ √(8 * 1)`. -/
public theorem not_thm_enumerate_length_bound :
    ∃ (v : Fin 1 → Vec3) (k : Bundle) (X : Fin 1 → Bundle),
      IsPosValuation v Finset.univ ∧
      IsFeasible Finset.univ k X ∧
      IsEnvyFree v Finset.univ X ∧
      (interior (efPolyhedron v Finset.univ k X)).Nonempty ∧
      ∀ C : SeparatorCycle (efPolyhedron v Finset.univ k X),
        ¬ ((C.len : ℝ) ≤ Real.sqrt (8 * (1 : ℝ))) := by
  let v : Fin 1 → Vec3 := fun _ ↦ !₂[1, 1, 1]
  let k : Bundle := ![2, 2, 2]
  let X : Fin 1 → Bundle := fun _ ↦ ![2, 2, 2]
  have hP_eq : efPolyhedron v Finset.univ k X = boundingBox k := by
    ext x; simp only [mem_efPolyhedron_iff, mem_boundingBox_iff]
    refine ⟨And.left, fun hx ↦ ⟨hx, fun i _ ↦ ?_⟩⟩
    rw [utility_eq_sum, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 := (hx 0).2; have h1 := (hx 1).2; have h2 := (hx 2).2
    simp [v, X, k] at h0 h1 h2 ⊢; linarith
  refine ⟨v, k, X, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPosValuation_iff]; intro i _ t; fin_cases t <;> norm_num [v]
  · rw [isFeasible_iff]; intro t; fin_cases t <;> decide
  · rw [isEnvyFree_iff]; intro i _ j _; fin_cases i; fin_cases j; exact le_rfl
  · rw [hP_eq]
    refine ⟨!₂[(1 : ℝ), 1, 1], mem_interior.mpr ⟨Metric.ball !₂[1, 1, 1] (1 / 2),
      ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx; rw [mem_boundingBox_iff]
    intro t
    have hle : |x t - (!₂[(1 : ℝ), 1, 1] : Vec3) t| ≤ ‖x - !₂[(1 : ℝ), 1, 1]‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - !₂[(1 : ℝ), 1, 1]) t
    have hlt := hle.trans_lt hx
    fin_cases t <;>
      (dsimp [k] at hlt ⊢; constructor <;> linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])
  · intro C hle
    have h3 : (3 : ℝ) ≤ (C.len : ℝ) := by exact_mod_cast C.three_le_len
    have hsq : (3 : ℝ) ^ 2 ≤ (Real.sqrt (8 * (1 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (h3.trans hle) 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- **Refutation 3b of Lemma 5 (`thm:enumerate`, `main.tex:798-800, 824-839`)**: For EVERY `n ≥ 4`
(including `n > 1200`), the feasible EF instance `v i = (1, 1, 1)`, `k = (n, n, n)`,
`X i = (1, 1, 1)` induces the full-dimensional 3-simplex
`P = {x ≥ 0 | x₀ + x₁ + x₂ ≤ 3}` with only 4 vertices, so EVERY facet `F` of `P` contains at
least one vertex of EVERY separator cycle `C` on `P`, directly refuting the final `CheckAllocation`
condition (`main.tex:798-800`: "`H_{4ℓ+1}` contains no vertex of `C`"). -/
public theorem not_thm_enumerate_checkAllocation_large_n {n : ℕ} (hn : 4 ≤ n) :
    ∃ (v : Fin n → Vec3) (k : Bundle) (X : Fin n → Bundle),
      IsPosValuation v Finset.univ ∧
      IsFeasible Finset.univ k X ∧
      IsEnvyFree v Finset.univ X ∧
      (interior (efPolyhedron v Finset.univ k X)).Nonempty ∧
      ∀ C : SeparatorCycle (efPolyhedron v Finset.univ k X),
        ∀ F : Set Vec3, IsFacet (efPolyhedron v Finset.univ k X) F →
          ∃ i : Fin C.len, C.verts i ∈ F := by
  let v : Fin n → Vec3 := fun _ ↦ !₂[1, 1, 1]
  let k : Bundle := ![n, n, n]
  let X : Fin n → Bundle := fun _ ↦ ![1, 1, 1]
  set P := efPolyhedron v Finset.univ k X
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hP_char : ∀ x : Vec3, x ∈ P ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 3 := by
    intro x
    simp only [P, mem_efPolyhedron_iff]
    constructor
    · rintro ⟨hbox, hagent⟩
      have hi0 := hagent ⟨0, by omega⟩ (Finset.mem_univ _)
      rw [utility_eq_sum, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hi0
      simp [v, X] at hi0
      exact ⟨(hbox 0).1, (hbox 1).1, (hbox 2).1, by linarith⟩
    · rintro ⟨h0, h1, h2, hsum⟩
      refine ⟨fun t ↦ ?_, fun i _ ↦ ?_⟩
      · fin_cases t <;> (dsimp [k]; constructor <;> linarith)
      · rw [utility_eq_sum, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [v, X]; linarith
  -- Every extreme point of `P` lies in the 4-element simplex vertex set `V₄`.
  let V₄ : Finset Vec3 := {!₂[0, 0, 0], !₂[3, 0, 0], !₂[0, 3, 0], !₂[0, 0, 3]}
  have hV₄_sub : ∀ x ∈ P, x ∈ convexHull ℝ (V₄ : Set Vec3) := by
    intro x hx
    obtain ⟨h0, h1, h2, hsum⟩ := (hP_char x).mp hx
    have hV_sub : ({!₂[(0 : ℝ), 0, 0], !₂[3, 0, 0], !₂[0, 3, 0], !₂[0, 0, 3]} : Set Vec3) ⊆
        (V₄ : Set Vec3) := by
      intro y hy; simpa [V₄] using hy
    have hc := convex_convexHull ℝ (V₄ : Set Vec3)
    have hm0 : !₂[(0 : ℝ), 0, 0] ∈ convexHull ℝ (V₄ : Set Vec3) :=
      subset_convexHull ℝ _ (by simp [V₄])
    have hm1 : !₂[(3 : ℝ), 0, 0] ∈ convexHull ℝ (V₄ : Set Vec3) :=
      subset_convexHull ℝ _ (by simp [V₄])
    have hm2 : !₂[(0 : ℝ), 3, 0] ∈ convexHull ℝ (V₄ : Set Vec3) :=
      subset_convexHull ℝ _ (by simp [V₄])
    have hm3 : !₂[(0 : ℝ), 0, 3] ∈ convexHull ℝ (V₄ : Set Vec3) :=
      subset_convexHull ℝ _ (by simp [V₄])
    have hcomb : x = (1 - (x 0 + x 1 + x 2) / 3) • !₂[(0 : ℝ), 0, 0] +
        (x 0 / 3) • !₂[3, 0, 0] + (x 1 / 3) • !₂[0, 3, 0] + (x 2 / 3) • !₂[0, 0, 3] := by
      ext j; fin_cases j <;> simp
    rw [hcomb]
    let pts : Fin 4 → Vec3 := ![!₂[0, 0, 0], !₂[3, 0, 0], !₂[0, 3, 0], !₂[0, 0, 3]]
    let w : Fin 4 → ℝ := ![1 - (x 0 + x 1 + x 2) / 3, x 0 / 3, x 1 / 3, x 2 / 3]
    have hsum_eq : ∑ i : Fin 4, w i • pts i =
        (1 - (x 0 + x 1 + x 2) / 3) • !₂[(0 : ℝ), 0, 0] +
          (x 0 / 3) • !₂[3, 0, 0] + (x 1 / 3) • !₂[0, 3, 0] + (x 2 / 3) • !₂[0, 0, 3] := by
      rw [Fin.sum_univ_four]; simp [pts, w]
    rw [← hsum_eq]
    refine hc.sum_mem (fun i _ ↦ ?_) ?_ (fun i _ ↦ ?_)
    · fin_cases i <;> simp [w] <;> linarith
    · rw [Fin.sum_univ_four]; simp [w]; ring
    · fin_cases i <;> simp [pts, hm0, hm1, hm2, hm3]
  have hext_sub : P.extremePoints ℝ ⊆ (V₄ : Set Vec3) := by
    intro x hx
    have hx_ch : x ∈ convexHull ℝ (V₄ : Set Vec3) := hV₄_sub x hx.1
    have hV₄_P : (V₄ : Set Vec3) ⊆ P := by
      intro y hy
      simp only [V₄, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> rw [hP_char] <;> norm_num
    have hP_eq_ch : P = convexHull ℝ (V₄ : Set Vec3) :=
      Set.Subset.antisymm hV₄_sub
        (convexHull_min hV₄_P (efPolyhedron_isPolytope v Finset.univ k X).convex)
    rw [hP_eq_ch] at hx
    exact extremePoints_convexHull_subset hx
  refine ⟨v, k, X, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPosValuation_iff]; intro i _ t; fin_cases t <;> norm_num [v]
  · rw [isFeasible_iff]; intro t; fin_cases t <;> simp [k, X]
  · rw [isEnvyFree_iff]; intro i _ j _; exact le_rfl
  · refine ⟨!₂[(1 / 2 : ℝ), 1 / 2, 1 / 2], mem_interior.mpr ⟨Metric.ball !₂[1 / 2, 1 / 2, 1 / 2]
      (1 / 4), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx; rw [hP_char]
    have hc : ∀ t : Fin 3, |x t - 1 / 2| < 1 / 4 := fun t ↦ by
      have h1 := PiLp.norm_apply_le (x - !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2]) t
      have h2 := h1.trans_lt hx
      fin_cases t <;> simpa [Real.norm_eq_abs] using h2
    have h0 := abs_lt.mp (hc 0); have h1 := abs_lt.mp (hc 1); have h2 := abs_lt.mp (hc 2)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro C F hF
    classical
    let A : Finset Vec3 := Finset.univ.image C.verts
    let B : Finset Vec3 := V₄.filter (fun y ↦ y ∈ F)
    have hA_sub : A ⊆ V₄ := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hext_sub (isVertex_iff.mp (C.isVertex i))
    have hA_card : 3 ≤ A.card := by
      rw [Finset.card_image_of_injective _ C.verts_injective, Finset.card_univ, Fintype.card_fin]
      exact C.three_le_len
    have hB_card : 3 ≤ B.card := by
      by_contra hlt
      have hle2 : B.card ≤ 2 := by omega
      have hsub_ch : F ⊆ (affineSpan ℝ (B : Set Vec3) : Set Vec3) := by
        rw [hF.isPolytopeFace.eq_convexHull_extremePoints_inter C.isPolytope]
        refine convexHull_min ?_ (affineSpan ℝ (B : Set Vec3)).convex
        intro y ⟨hyE, hyF⟩
        exact subset_affineSpan ℝ (B : Set Vec3) (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨hext_sub hyE, hyF⟩))
      have hvs_le : vectorSpan ℝ F ≤ vectorSpan ℝ (B : Set Vec3) := by
        rw [← direction_affineSpan, ← direction_affineSpan]
        exact AffineSubspace.direction_le (affineSpan_le.mpr hsub_ch)
      have hB_dim : Module.finrank ℝ (vectorSpan ℝ (B : Set Vec3)) ≤ 1 := by
        rcases B.eq_empty_or_nonempty with hBe | ⟨p, hpB⟩
        · rw [hBe, Finset.coe_empty, vectorSpan_empty, finrank_bot]
          exact Nat.zero_le 1
        · have hsub_sp : vectorSpan ℝ (B : Set Vec3) ≤
              Submodule.span ℝ ((fun q ↦ q - p) '' ((B.erase p : Finset Vec3) : Set Vec3)) := by
            rw [vectorSpan_def]
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨x, hx, y, hy, rfl⟩
            have hmem : ∀ z ∈ (B : Set Vec3), z - p ∈
                Submodule.span ℝ ((fun q ↦ q - p) '' ((B.erase p : Finset Vec3) : Set Vec3)) := by
              intro z hz
              by_cases hzp : z = p
              · rw [hzp, sub_self]; exact Submodule.zero_mem _
              · exact Submodule.subset_span ⟨z, Finset.mem_coe.mpr
                  (Finset.mem_erase.mpr ⟨hzp, Finset.mem_coe.mp hz⟩), rfl⟩
            have hdiff : x - y = (x - p) - (y - p) := by abel
            dsimp only
            rw [vsub_eq_sub, hdiff]
            exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
          have hcoe : ((fun q ↦ q - p) '' ((B.erase p : Finset Vec3) : Set Vec3)) =
              (((B.erase p).image (fun q ↦ q - p) : Finset Vec3) : Set Vec3) := by
            rw [Finset.coe_image]
          rw [hcoe] at hsub_sp
          have hcard_eq : ((((B.erase p).image (fun q ↦ q - p) : Finset Vec3) :
              Set Vec3).toFinset).card = ((B.erase p).image (fun q ↦ q - p)).card := by
            congr 1; ext z; simp [and_comm]
          calc Module.finrank ℝ (vectorSpan ℝ (B : Set Vec3))
              ≤ Module.finrank ℝ (Submodule.span ℝ
                  (((B.erase p).image (fun q ↦ q - p) : Finset Vec3) : Set Vec3)) :=
                Submodule.finrank_mono hsub_sp
            _ ≤ ((B.erase p).image (fun q ↦ q - p)).card :=
                hcard_eq ▸ finrank_span_le_card (R := ℝ) _
            _ ≤ (B.erase p).card := Finset.card_image_le
            _ = B.card - 1 := Finset.card_erase_of_mem hpB
            _ ≤ 1 := by omega
      have h2 := hF.finrank_eq_two
      have hle := Submodule.finrank_mono hvs_le
      omega
    have hV₄_card : V₄.card ≤ 4 := by
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (by simp)))))
    have hinter_ne : (A ∩ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hunion_le : (A ∪ B).card ≤ V₄.card :=
        Finset.card_le_card (Finset.union_subset hA_sub (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint hdisj] at hunion_le
      omega
    obtain ⟨y, hy⟩ := hinter_ne
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyA
    exact ⟨i, (Finset.mem_filter.mp hyB).2⟩

/-! ### Part 4: Refutation of Section 5 Balancedness (`main.tex:1022-1045`) -/

private noncomputable def balE0 : Vec3 := !₂[10, 1, 1]
private noncomputable def balE1 : Vec3 := !₂[1, 10, 1]
private noncomputable def balE2 : Vec3 := !₂[1, 1, 10]

/-- Strictly positive, integer-valued, pairwise non-collinear valuations refuting §5 Balancedness.
Agents `0, 1, 2` define the three slanted facets `⟪e_r, x⟫ ≤ 12` meeting at `(1, 1, 1)`, while all
`n - 3` remaining agents `i ≥ 3` have valuations `(10n) e₀ + (n + i) e₁ + e₂` strictly inside the
same open subcone `0 < γ < β`, `β + γ < α`. -/
public noncomputable def balVal (n : ℕ) (i : Fin n) : Vec3 :=
  if i.1 = 0 then balE0
  else if i.1 = 1 then balE1
  else if i.1 = 2 then balE2
  else ((10 * n : ℕ) : ℝ) • balE0 + ((n + i.1 : ℕ) : ℝ) • balE1 + balE2

private lemma balE_norm_eq : ‖balE0‖ = √102 ∧ ‖balE1‖ = √102 ∧ ‖balE2‖ = √102 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [balE0, balE1, balE2, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num)

private lemma balE_linIndep : LinearIndependent ℝ ![balE0, balE1, balE2] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have h0 := congrArg (fun u : Vec3 ↦ u 0) hf
  have h1 := congrArg (fun u : Vec3 ↦ u 1) hf
  have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
  simp [Fin.sum_univ_three, balE0, balE1, balE2] at h0 h1 h2
  fin_cases i <;> (dsimp; linarith)

private lemma bal_dual_decomp (w : Vec3) :
    w = ((11 * w 0 - w 1 - w 2) / 108) • balE0 +
        ((-w 0 + 11 * w 1 - w 2) / 108) • balE1 +
        ((-w 0 - w 1 + 11 * w 2) / 108) • balE2 := by
  ext j; fin_cases j <;> simp [balE0, balE1, balE2] <;> ring

private noncomputable def balPoly (n : ℕ) : Set Vec3 :=
  efPolyhedron (balVal n) Finset.univ ![n, n, n] (fun _ ↦ ![1, 1, 1])

private noncomputable def balCone : Set Vec3 :=
  {z | ∃ α β γ : ℝ, 0 < γ ∧ γ < β ∧ β + γ < α ∧ z = α • balE0 + β • balE1 + γ • balE2}

private noncomputable def balConeS : Set Vec3 :=
  normalizeVec '' balCone

private lemma bal_mem_poly_iff {n : ℕ} (hn : 3 ≤ n) (x : Vec3) :
    x ∈ balPoly n ↔
      x ∈ boundingBox ![n, n, n] ∧ ⟪balE0, x⟫ ≤ 12 ∧ ⟪balE1, x⟫ ≤ 12 ∧ ⟪balE2, x⟫ ≤ 12 := by
  let v := balVal n
  let X : Fin n → Bundle := fun _ ↦ ![1, 1, 1]
  simp only [balPoly, mem_efPolyhedron_iff, mem_boundingBox_iff]
  constructor
  · rintro ⟨hbox, hagent⟩
    have h0 := hagent ⟨0, by omega⟩ (Finset.mem_univ _)
    have h1 := hagent ⟨1, by omega⟩ (Finset.mem_univ _)
    have h2 := hagent ⟨2, by omega⟩ (Finset.mem_univ _)
    simp only [balVal, ↓reduceIte, Nat.reduceEqDiff] at h0 h1 h2
    have hu0 : utility (balVal n) ⟨0, by omega⟩ (![1, 1, 1]) = 12 := by
      rw [utility_eq_sum, Fin.sum_univ_three]; simp [balVal, balE0]; norm_num
    have hu1 : utility (balVal n) ⟨1, by omega⟩ (![1, 1, 1]) = 12 := by
      rw [utility_eq_sum, Fin.sum_univ_three]; simp [balVal, balE1]; norm_num
    have hu2 : utility (balVal n) ⟨2, by omega⟩ (![1, 1, 1]) = 12 := by
      rw [utility_eq_sum, Fin.sum_univ_three]; simp [balVal, balE2]; norm_num
    exact ⟨hbox, hu0 ▸ h0, hu1 ▸ h1, hu2 ▸ h2⟩
  · rintro ⟨hbox, he0, he1, he2⟩
    refine ⟨hbox, fun i _ ↦ ?_⟩
    by_cases hi0 : i.1 = 0
    · have hv0 : v i = balE0 := by simp [v, balVal, hi0]
      rw [utility_eq_inner, show balVal n i = balE0 from hv0]; convert he0 using 1
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; norm_num
    · by_cases hi1 : i.1 = 1
      · have hv1 : v i = balE1 := by simp [v, balVal, hi1]
        rw [utility_eq_inner, show balVal n i = balE1 from hv1]; convert he1 using 1
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; norm_num
      · by_cases hi2 : i.1 = 2
        · have hv2 : v i = balE2 := by simp [v, balVal, hi2]
          rw [utility_eq_inner, show balVal n i = balE2 from hv2]; convert he2 using 1
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; norm_num
        · have hvi : balVal n i = ((10 * n : ℕ) : ℝ) • balE0 +
              ((n + i.1 : ℕ) : ℝ) • balE1 + balE2 := by
            simp [balVal, hi0, hi1, hi2]
          rw [utility_eq_inner, hvi]
          simp only [inner_add_left, real_inner_smul_left]
          have h10 : ⟪balE0, bundleToVec (![1, 1, 1])⟫ = 12 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; norm_num
          have h11 : ⟪balE1, bundleToVec (![1, 1, 1])⟫ = 12 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; norm_num
          have h12 : ⟪balE2, bundleToVec (![1, 1, 1])⟫ = 12 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; norm_num
          rw [h10, h11, h12]
          have hnn1 : (0 : ℝ) ≤ ((10 * n : ℕ) : ℝ) := Nat.cast_nonneg _
          have hnn2 : (0 : ℝ) ≤ ((n + i.1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith

private lemma bal_cone_ne_zero : ∀ z ∈ balCone, z ≠ 0 := by
  rintro z ⟨α, β, γ, hγ, hβ, hα, rfl⟩ h0
  have hsum : ⟪!₂[(1 : ℝ), 1, 1], α • balE0 + β • balE1 + γ • balE2⟫ = 0 := by
    rw [h0, inner_zero_right]
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hsum
  simp [balE0, balE1, balE2] at hsum
  linarith

private lemma bal_cone_convex : Convex ℝ balCone := by
  rintro z₁ ⟨α₁, β₁, γ₁, hγ₁, hβ₁, hα₁, rfl⟩ z₂ ⟨α₂, β₂, γ₂, hγ₂, hβ₂, hα₂, rfl⟩ a b ha hb hab
  have hab_pos : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with rfl | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂, ?_, ?_, ?_, ?_⟩
  · rcases hab_pos with h | h <;> nlinarith
  · rcases hab_pos with h | h <;> nlinarith
  · rcases hab_pos with h | h <;> nlinarith
  · simp only [smul_add, smul_smul, add_smul]; abel

private lemma bal_coneS_isPreconnected : IsPreconnected balConeS := by
  have hcont : ContinuousOn normalizeVec balCone := fun z hz ↦
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (bal_cone_ne_zero z hz))).smul
      continuous_id.continuousAt).continuousWithinAt
  exact bal_cone_convex.isPreconnected.image normalizeVec hcont

private lemma bal_vstar_mem {n : ℕ} (hn : 3 ≤ n) : (!₂[(1 : ℝ), 1, 1] : Vec3) ∈ balPoly n := by
  rw [bal_mem_poly_iff hn]
  refine ⟨mem_boundingBox_iff.mpr fun t ↦ ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    fin_cases t <;> simp <;> linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; norm_num
  · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; norm_num
  · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; norm_num

private lemma bal_coneS_supportFace {n : ℕ} (hn : 3 ≤ n) :
    ∀ w ∈ balConeS, supportFace (balPoly n) w = {!₂[(1 : ℝ), 1, 1]} := by
  let vstar : Vec3 := !₂[1, 1, 1]
  have hvstar_P : vstar ∈ balPoly n := bal_vstar_mem hn
  rintro _ ⟨z, ⟨α, β, γ, hγ, hβ, hα, rfl⟩, rfl⟩
  have hz_ne := bal_cone_ne_zero _ ⟨α, β, γ, hγ, hβ, hα, rfl⟩
  rw [supportFace_normalizeVec (balPoly n) hz_ne]
  ext x
  simp only [mem_supportFace_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxP, hmax⟩
    obtain ⟨_, he0, he1, he2⟩ := (bal_mem_poly_iff hn x).mp hxP
    have hge := hmax vstar hvstar_P
    simp only [inner_add_left, real_inner_smul_left] at hge
    have hv0 : ⟪balE0, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0, vstar]; norm_num
    have hv1 : ⟪balE1, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1, vstar]; norm_num
    have hv2 : ⟪balE2, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2, vstar]; norm_num
    rw [hv0, hv1, hv2] at hge
    have hα_pos : 0 < α := by linarith
    have hβ_pos : 0 < β := by linarith
    have h0eq : ⟪balE0, x⟫ = 12 := by nlinarith
    have h1eq : ⟪balE1, x⟫ = 12 := by nlinarith
    have h2eq : ⟪balE2, x⟫ = 12 := by nlinarith
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h0eq h1eq h2eq
    simp [balE0, balE1, balE2] at h0eq h1eq h2eq
    ext j; fin_cases j <;> simp <;> linarith
  · rintro rfl
    refine ⟨hvstar_P, fun y hy ↦ ?_⟩
    obtain ⟨_, he0, he1, he2⟩ := (bal_mem_poly_iff hn y).mp hy
    simp only [inner_add_left, real_inner_smul_left]
    have hv0 : ⟪balE0, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0, vstar]; norm_num
    have hv1 : ⟪balE1, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1, vstar]; norm_num
    have hv2 : ⟪balE2, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2, vstar]; norm_num
    rw [hv0, hv1, hv2]; nlinarith

private lemma bal_facet_vstar {n : ℕ} (hn : 3 ≤ n)
    (hP' : Cslib.Polyhedra.IsPolytope (balPoly n)) (hInt' : (interior (balPoly n)).Nonempty)
    (F : Set Vec3) (hF : IsFacet (balPoly n) F) (hvF : (!₂[(1 : ℝ), 1, 1] : Vec3) ∈ F) :
    facetNormal hP' hInt' hF = normalizeVec balE0 ∨
      facetNormal hP' hInt' hF = normalizeVec balE1 ∨
      facetNormal hP' hInt' hF = normalizeVec balE2 := by
  let vstar : Vec3 := !₂[1, 1, 1]
  have hvstar_P : vstar ∈ balPoly n := bal_vstar_mem hn
  set m := facetNormal hP' hInt' hF
  have hm_unit : m ∈ unitSphere 3 := facetNormal_mem_unitSphere hP' hInt' hF
  have hm_ne : m ≠ 0 := fun h ↦ by
    rw [mem_unitSphere_iff, h, norm_zero] at hm_unit; norm_num at hm_unit
  have hv_sf : vstar ∈ supportFace (balPoly n) m := by rw [supportFace_facetNormal]; exact hvF
  set c0 : ℝ := (11 * m 0 - m 1 - m 2) / 108
  set c1 : ℝ := (-m 0 + 11 * m 1 - m 2) / 108
  set c2 : ℝ := (-m 0 - m 1 + 11 * m 2) / 108
  have hm_dec : m = c0 • balE0 + c1 • balE1 + c2 • balE2 := bal_dual_decomp m
  have hc_nn : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 := by
    have hstep : ∀ d : Vec3, (∀ t : Fin 3, |d t| ≤ 11) → 0 ≤ ⟪balE0, d⟫ → 0 ≤ ⟪balE1, d⟫ →
        0 ≤ ⟪balE2, d⟫ → 0 ≤ ⟪m, d⟫ := by
      intro d hd h0 h1 h2
      have hmem : vstar - (1 / 100 : ℝ) • d ∈ balPoly n := by
        rw [bal_mem_poly_iff hn]
        refine ⟨mem_boundingBox_iff.mpr fun t ↦ ?_, ?_, ?_, ?_⟩
        · have hdt := abs_le.mp (hd t)
          have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          fin_cases t <;> (dsimp at hdt; simp [vstar]; constructor <;> linarith)
        · rw [inner_sub_right, real_inner_smul_right]
          have : ⟪balE0, vstar⟫ = 12 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0, vstar]; norm_num
          linarith
        · rw [inner_sub_right, real_inner_smul_right]
          have : ⟪balE1, vstar⟫ = 12 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1, vstar]; norm_num
          linarith
        · rw [inner_sub_right, real_inner_smul_right]
          have : ⟪balE2, vstar⟫ = 12 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2, vstar]; norm_num
          linarith
      have hle := (mem_supportFace_iff.mp hv_sf).2 _ hmem
      rw [inner_sub_right, real_inner_smul_right] at hle
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have h := hstep !₂[11, -1, -1] (fun t ↦ by fin_cases t <;> norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; norm_num)
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h; simp at h
      dsimp only [c0]; linarith
    · have h := hstep !₂[-1, 11, -1] (fun t ↦ by fin_cases t <;> norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; norm_num)
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h; simp at h
      dsimp only [c1]; linarith
    · have h := hstep !₂[-1, -1, 11] (fun t ↦ by fin_cases t <;> norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; norm_num)
        (by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; norm_num)
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h; simp at h
      dsimp only [c2]; linarith
  have hnot_two : ∀ (e_a e_b : Vec3), LinearIndependent ℝ ![e_a, e_b] →
      (∀ x ∈ F, ⟪e_a, x - vstar⟫ = 0) → (∀ x ∈ F, ⟪e_b, x - vstar⟫ = 0) → False := by
    intro ea eb hli ha hb
    have hsub : vectorSpan ℝ F ≤ (Submodule.span ℝ (Set.range ![ea, eb]))ᗮ := by
      rw [vectorSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨g, rfl⟩ := hz
      rw [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hxy_a : ⟪ea, x - y⟫ = 0 := by
        have : x - y = (x - vstar) - (y - vstar) := by abel
        rw [this, inner_sub_right, ha x hx, ha y hy, sub_self]
      have hxy_b : ⟪eb, x - y⟫ = 0 := by
        have : x - y = (x - vstar) - (y - vstar) := by abel
        rw [this, inner_sub_right, hb x hx, hb y hy, sub_self]
      simp only [vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, hxy_a, hxy_b, mul_zero,
        add_zero]
    have hle := Submodule.finrank_mono hsub
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range ![ea, eb]))
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![ea, eb])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have h3 : Module.finrank ℝ Vec3 = 3 := finrank_vec3
    have hF2 := hF.finrank_eq_two
    omega
  have horth_pos : ∀ x ∈ F,
      (0 < c0 → ⟪balE0, x - vstar⟫ = 0) ∧
      (0 < c1 → ⟪balE1, x - vstar⟫ = 0) ∧
      (0 < c2 → ⟪balE2, x - vstar⟫ = 0) := by
    intro x hxF
    have hx_sf : x ∈ supportFace (balPoly n) m := by rw [supportFace_facetNormal]; exact hxF
    have hmx : ⟪m, x - vstar⟫ = 0 := by
      rw [inner_sub_right]
      have h1 := (mem_supportFace_iff.mp hv_sf).2 x (mem_supportFace_iff.mp hx_sf).1
      have h2 := (mem_supportFace_iff.mp hx_sf).2 vstar hvstar_P
      linarith
    rw [hm_dec, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left] at hmx
    obtain ⟨_, he0, he1, he2⟩ := (bal_mem_poly_iff hn x).mp (mem_supportFace_iff.mp hx_sf).1
    have hv0 : ⟪balE0, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0, vstar]; norm_num
    have hv1 : ⟪balE1, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1, vstar]; norm_num
    have hv2 : ⟪balE2, vstar⟫ = 12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2, vstar]; norm_num
    have hd0 : ⟪balE0, x - vstar⟫ ≤ 0 := by rw [inner_sub_right, hv0]; linarith
    have hd1 : ⟪balE1, x - vstar⟫ ≤ 0 := by rw [inner_sub_right, hv1]; linarith
    have hd2 : ⟪balE2, x - vstar⟫ ≤ 0 := by rw [inner_sub_right, hv2]; linarith
    refine ⟨fun h0 ↦ by nlinarith, fun h1 ↦ by nlinarith, fun h2 ↦ by nlinarith⟩
  have hli01 : LinearIndependent ℝ ![balE0, balE1] := by
    rw [Fintype.linearIndependent_iff]; intro f hf j
    have h0 := congrArg (fun u : Vec3 ↦ u 0) hf; have h1 := congrArg (fun u : Vec3 ↦ u 1) hf
    simp [Fin.sum_univ_two, balE0, balE1] at h0 h1; fin_cases j <;> (dsimp; linarith)
  have hli02 : LinearIndependent ℝ ![balE0, balE2] := by
    rw [Fintype.linearIndependent_iff]; intro f hf j
    have h0 := congrArg (fun u : Vec3 ↦ u 0) hf; have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
    simp [Fin.sum_univ_two, balE0, balE2] at h0 h2; fin_cases j <;> (dsimp; linarith)
  have hli12 : LinearIndependent ℝ ![balE1, balE2] := by
    rw [Fintype.linearIndependent_iff]; intro f hf j
    have h1 := congrArg (fun u : Vec3 ↦ u 1) hf; have h2 := congrArg (fun u : Vec3 ↦ u 2) hf
    simp [Fin.sum_univ_two, balE1, balE2] at h1 h2; fin_cases j <;> (dsimp; linarith)
  rcases eq_or_lt_of_le hc_nn.1 with hc0 | hc0 <;>
    rcases eq_or_lt_of_le hc_nn.2.1 with hc1 | hc1 <;>
    rcases eq_or_lt_of_le hc_nn.2.2 with hc2 | hc2
  · exfalso; apply hm_ne; rw [hm_dec, ← hc0, ← hc1, ← hc2]; simp
  · right; right
    have hm_eq : m = c2 • balE2 := by rw [hm_dec, ← hc0, ← hc1]; simp
    rw [← normalizeVec_of_mem_unitSphere hm_unit, hm_eq, normalizeVec_smul_pos hc2]
  · right; left
    have hm_eq : m = c1 • balE1 := by rw [hm_dec, ← hc0, ← hc2]; simp
    rw [← normalizeVec_of_mem_unitSphere hm_unit, hm_eq, normalizeVec_smul_pos hc1]
  · exact False.elim (hnot_two balE1 balE2 hli12 (fun x hx ↦ (horth_pos x hx).2.1 hc1)
      (fun x hx ↦ (horth_pos x hx).2.2 hc2))
  · left
    have hm_eq : m = c0 • balE0 := by rw [hm_dec, ← hc1, ← hc2]; simp
    rw [← normalizeVec_of_mem_unitSphere hm_unit, hm_eq, normalizeVec_smul_pos hc0]
  · exact False.elim (hnot_two balE0 balE2 hli02 (fun x hx ↦ (horth_pos x hx).1 hc0)
      (fun x hx ↦ (horth_pos x hx).2.2 hc2))
  · exact False.elim (hnot_two balE0 balE1 hli01 (fun x hx ↦ (horth_pos x hx).1 hc0)
      (fun x hx ↦ (horth_pos x hx).2.1 hc1))
  · exact False.elim (hnot_two balE0 balE1 hli01 (fun x hx ↦ (horth_pos x hx).1 hc0)
      (fun x hx ↦ (horth_pos x hx).2.1 hc1))

private lemma bal_coneS_disjoint_gammaCurve {n : ℕ} (hn : 3 ≤ n)
    (C : SeparatorCycle (balPoly n)) : Disjoint balConeS (gammaCurve C) := by
  let vstar : Vec3 := !₂[1, 1, 1]
  have hvstar_P : vstar ∈ balPoly n := bal_vstar_mem hn
  rw [Set.disjoint_left]
  intro w hwK hwΓ
  obtain ⟨idx, hidx⟩ := mem_gammaCurve_iff.mp hwΓ
  have hv_sf : C.verts idx ∈ supportFace (balPoly n) w := by
    have h' := isSupportNormal_iff.mp
      (mem_sphericalImage_singleton_iff.mp (gammaArc_subset_vertex C idx hidx))
    exact mem_supportFace_iff.mpr ⟨(C.isVertex idx).mem, h'.2⟩
  rw [bal_coneS_supportFace hn w hwK, Set.mem_singleton_iff] at hv_sf
  have hgv_six : ∀ r : Fin C.len, vstar ∈ supportFace (balPoly n) (gammaVertex C r) →
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        ((a = 1 ∧ b = 0 ∧ c = 0) ∨ (a ≤ b + c ∧ (c = 0 ∨ b ≤ c))) ∧
        ∃ lam : ℝ, 0 < lam ∧ gammaVertex C r = lam • (a • balE0 + b • balE1 + c • balE2) := by
    intro r hvr
    have h102 : 0 < (√102 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rcases C.step_edge_or_diag r with her | ⟨Fr, hdr⟩
    · obtain ⟨F₁, F₂, hF₁, hF₂, hn_ne, _, hsub1, hsub2, _, _, _, _⟩ :=
        isEdge_exists_two_facets C.isPolytope C.interior_nonempty her
      have hFne : F₁ ≠ F₂ := fun h ↦ by subst h; exact hn_ne rfl
      have hvr_seg : vstar ∈ segment ℝ (C.verts r) (C.verts (nextIdx C.len r)) := by
        rwa [supportFace_gammaVertex_of_isEdge C r her] at hvr
      have hn1 := bal_facet_vstar hn C.isPolytope C.interior_nonempty F₁ hF₁ (hsub1 hvr_seg)
      have hn2 := bal_facet_vstar hn C.isPolytope C.interior_nonempty F₂ hF₂ (hsub2 hvr_seg)
      rw [gammaVertex_eq_slerpMidpoint_of_isEdge C r her hF₁ hF₂ hFne hsub1 hsub2,
        slerpMidpoint_eq_normalize_add]
      have hpair : ∀ x y : Vec3, ‖x‖ = √102 → ‖y‖ = √102 → x + y ≠ 0 →
          ∃ lam : ℝ, 0 < lam ∧ normalizeVec (normalizeVec x + normalizeVec y) =
            lam • (x + y) := by
        intro x y hx hy hxy
        have heq : normalizeVec x + normalizeVec y = (√102)⁻¹ • (x + y) := by
          rw [normalizeVec_eq_inv_norm_smul, normalizeVec_eq_inv_norm_smul, hx, hy, smul_add]
        rw [heq, normalizeVec_smul_pos (inv_pos.mpr h102), normalizeVec_eq_inv_norm_smul]
        exact ⟨‖x + y‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hxy), rfl⟩
      have hne01 : balE0 + balE1 ≠ 0 := by
        intro h0; have := congrArg (fun u : Vec3 ↦ u 0) h0; norm_num [balE0, balE1] at this
      have hne02 : balE0 + balE2 ≠ 0 := by
        intro h0; have := congrArg (fun u : Vec3 ↦ u 0) h0; norm_num [balE0, balE2] at this
      have hne12 : balE1 + balE2 ≠ 0 := by
        intro h0; have := congrArg (fun u : Vec3 ↦ u 0) h0; norm_num [balE1, balE2] at this
      rcases hn1 with h1 | h1 | h1 <;> rcases hn2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hn_ne
      · rw [h1, h2]
        obtain ⟨lam, hlam, hEq⟩ := hpair _ _ balE_norm_eq.1 balE_norm_eq.2.1 hne01
        exact ⟨1, 1, 0, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inl rfl⟩, lam, hlam, by simpa using hEq⟩
      · rw [h1, h2]
        obtain ⟨lam, hlam, hEq⟩ := hpair _ _ balE_norm_eq.1 balE_norm_eq.2.2 hne02
        exact ⟨1, 0, 1, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inr (by norm_num)⟩, lam, hlam, by simpa using hEq⟩
      · rw [h1, h2, add_comm]
        obtain ⟨lam, hlam, hEq⟩ := hpair _ _ balE_norm_eq.1 balE_norm_eq.2.1 hne01
        exact ⟨1, 1, 0, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inl rfl⟩, lam, hlam, by simpa using hEq⟩
      · exact absurd (h1.trans h2.symm) hn_ne
      · rw [h1, h2]
        obtain ⟨lam, hlam, hEq⟩ := hpair _ _ balE_norm_eq.2.1 balE_norm_eq.2.2 hne12
        exact ⟨0, 1, 1, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inr le_rfl⟩, lam, hlam, by simpa using hEq⟩
      · rw [h1, h2, add_comm]
        obtain ⟨lam, hlam, hEq⟩ := hpair _ _ balE_norm_eq.1 balE_norm_eq.2.2 hne02
        exact ⟨1, 0, 1, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inr (by norm_num)⟩, lam, hlam, by simpa using hEq⟩
      · rw [h1, h2, add_comm]
        obtain ⟨lam, hlam, hEq⟩ := hpair _ _ balE_norm_eq.2.1 balE_norm_eq.2.2 hne12
        exact ⟨0, 1, 1, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inr le_rfl⟩, lam, hlam, by simpa using hEq⟩
      · exact absurd (h1.trans h2.symm) hn_ne
    · have hvF : vstar ∈ Fr := by
        rwa [supportFace_gammaVertex_of_isFaceDiagonal C r hdr] at hvr
      rw [gammaVertex_eq_facetNormal_of_isFaceDiagonal C r hdr]
      rcases bal_facet_vstar hn C.isPolytope C.interior_nonempty Fr hdr.isFacet hvF with h | h | h
      · rw [h, normalizeVec_eq_inv_norm_smul, balE_norm_eq.1]
        exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num,
          Or.inl ⟨rfl, rfl, rfl⟩, (√102)⁻¹, inv_pos.mpr h102, by simp⟩
      · rw [h, normalizeVec_eq_inv_norm_smul, balE_norm_eq.2.1]
        exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inl rfl⟩, (√102)⁻¹, inv_pos.mpr h102, by simp⟩
      · rw [h, normalizeVec_eq_inv_norm_smul, balE_norm_eq.2.2]
        exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num,
          Or.inr ⟨by norm_num, Or.inr (by norm_num)⟩, (√102)⁻¹, inv_pos.mpr h102, by simp⟩
  have hp_sf : vstar ∈ supportFace (balPoly n) (gammaVertex C (prevIdx C.len idx)) := by
    have h' := gammaVertex_mem_sphericalImage_right C (prevIdx C.len idx)
    rw [nextIdx_prevIdx, hv_sf] at h'
    exact mem_supportFace_iff.mpr
      ⟨hvstar_P, (isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp h')).2⟩
  have hq_sf : vstar ∈ supportFace (balPoly n) (gammaVertex C idx) := by
    have h' := gammaVertex_mem_sphericalImage_left C idx
    rw [hv_sf] at h'
    exact mem_supportFace_iff.mpr
      ⟨hvstar_P, (isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp h')).2⟩
  obtain ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hcase₁, l₁, hl₁, hp_eq⟩ := hgv_six _ hp_sf
  obtain ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hcase₂, l₂, hl₂, hq_eq⟩ := hgv_six _ hq_sf
  obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := mem_slerpArc_iff.mp (gammaArc_eq C idx ▸ hidx)
  obtain ⟨z, ⟨α, β, γ, hγ, hβ, hα, rfl⟩, hzw⟩ := hwK
  have hch_ne : (1 - t) • gammaVertex C (prevIdx C.len idx) + t • gammaVertex C idx ≠ 0 :=
    chord_ne_zero_of_nonantipodal (gammaVertex_mem_unitSphere C _)
      (gammaVertex_mem_unitSphere C _) (gammaVertex_add_ne_zero C idx) ht0 ht1
  set μ : ℝ := ‖α • balE0 + β • balE1 + γ • balE2‖ *
    ‖(1 - t) • gammaVertex C (prevIdx C.len idx) + t • gammaVertex C idx‖⁻¹
  have hμ_pos : 0 < μ := mul_pos
    (norm_pos_iff.mpr (bal_cone_ne_zero _ ⟨α, β, γ, hγ, hβ, hα, rfl⟩))
    (inv_pos.mpr (norm_pos_iff.mpr hch_ne))
  have hvec : α • balE0 + β • balE1 + γ • balE2 =
      (μ * (1 - t) * l₁) • (a₁ • balE0 + b₁ • balE1 + c₁ • balE2) +
        (μ * t * l₂) • (a₂ • balE0 + b₂ • balE1 + c₂ • balE2) := by
    have hw1 : ‖α • balE0 + β • balE1 + γ • balE2‖ • w = α • balE0 + β • balE1 + γ • balE2 := by
      rw [← hzw, normalizeVec_eq_inv_norm_smul, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (bal_cone_ne_zero _ ⟨α, β, γ, hγ, hβ, hα, rfl⟩)),
        one_smul]
    have hw2 : α • balE0 + β • balE1 + γ • balE2 =
        μ • ((1 - t) • gammaVertex C (prevIdx C.len idx) + t • gammaVertex C idx) := by
      rw [← hw1, ← htw, slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul, smul_smul]
    rw [hw2, hp_eq, hq_eq, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  set s₁ : ℝ := μ * (1 - t) * l₁
  set s₂ : ℝ := μ * t * l₂
  have hs₁ : 0 ≤ s₁ := by positivity
  have hs₂ : 0 ≤ s₂ := by positivity
  have hlin0 : ∑ r : Fin 3, ![α - (s₁ * a₁ + s₂ * a₂), β - (s₁ * b₁ + s₂ * b₂),
      γ - (s₁ * c₁ + s₂ * c₂)] r • ![balE0, balE1, balE2] r = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_smul, add_smul]
    have hsub : (α • balE0 + β • balE1 + γ • balE2) -
        (s₁ • (a₁ • balE0 + b₁ • balE1 + c₁ • balE2) +
          s₂ • (a₂ • balE0 + b₂ • balE1 + c₂ • balE2)) = 0 := sub_eq_zero.mpr hvec
    rw [smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul] at hsub
    convert hsub using 1; abel
  have hα_eq : α = s₁ * a₁ + s₂ * a₂ := sub_eq_zero.mp
    (by simpa using (Fintype.linearIndependent_iff.mp balE_linIndep) _ hlin0 0)
  have hβ_eq : β = s₁ * b₁ + s₂ * b₂ := sub_eq_zero.mp
    (by simpa using (Fintype.linearIndependent_iff.mp balE_linIndep) _ hlin0 1)
  have hγ_eq : γ = s₁ * c₁ + s₂ * c₂ := sub_eq_zero.mp
    (by simpa using (Fintype.linearIndependent_iff.mp balE_linIndep) _ hlin0 2)
  rcases hcase₁ with ⟨rfl, rfl, rfl⟩ | ⟨h1a, h1b⟩ <;>
    rcases hcase₂ with ⟨rfl, rfl, rfl⟩ | ⟨h2a, h2b⟩
  · linarith
  · rcases h2b with rfl | h2bc <;> nlinarith
  · rcases h1b with rfl | h1bc <;> nlinarith
  · nlinarith

/-- **Refutation of Section 5 Balancedness (`main.tex:1022-1045`)**: For every `C₂ < 1` and every
`n ≥ 3` with `3 < (1 - C₂) * n`, there exists an `n`-agent feasible EF instance with strictly
positive, integer-valued, pairwise non-collinear valuations and full-dimensional `efPolyhedron P`
such that for EVERY separator cycle `C : SeparatorCycle P` and EVERY open separation `U₁, U₂` of
`𝕊² \ gammaCurve C`, all `n - 3` agents `i ≥ 3` lie outside `gammaCurve C` and fall into the SAME
open region (`U₁` or `U₂`), forcing `max |L₀| |R₀| ≥ n - 3 > C₂ * n`. -/
public theorem not_divide_balanced {C₂ : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hlarge : (3 : ℝ) < (1 - C₂) * (n : ℝ)) :
    ∃ (v : Fin n → Vec3) (k : Bundle) (X : Fin n → Bundle),
      IsPosValuation v Finset.univ ∧
      (∀ i t, ∃ z : ℤ, (v i).ofLp t = (z : ℝ)) ∧
      (∀ i j : Fin n, i ≠ j → ∀ c : ℝ, v i ≠ c • v j) ∧
      IsFeasible Finset.univ k X ∧
      IsEnvyFree v Finset.univ X ∧
      (interior (efPolyhedron v Finset.univ k X)).Nonempty ∧
      ∀ (C : SeparatorCycle (efPolyhedron v Finset.univ k X)) (U₁ U₂ : Set Vec3),
        (∃ V₁ : Set Vec3, IsOpen V₁ ∧ U₁ = V₁ ∩ unitSphere 3) →
        (∃ V₂ : Set Vec3, IsOpen V₂ ∧ U₂ = V₂ ∩ unitSphere 3) →
        Disjoint U₁ U₂ →
        U₁ ∪ U₂ = unitSphere 3 \ gammaCurve C →
        (∀ i : Fin n, 3 ≤ i.1 → normalizeVec (v i) ∉ gammaCurve C) ∧
        ((∀ i : Fin n, 3 ≤ i.1 → normalizeVec (v i) ∈ U₁) ∨
          (∀ i : Fin n, 3 ≤ i.1 → normalizeVec (v i) ∈ U₂)) ∧
        (C₂ * (n : ℝ) < ({i : Fin n | normalizeVec (v i) ∈ U₁}.ncard : ℝ) ∨
          C₂ * (n : ℝ) < ({i : Fin n | normalizeVec (v i) ∈ U₂}.ncard : ℝ)) := by
  let v := balVal n
  let k : Bundle := ![n, n, n]
  let X : Fin n → Bundle := fun _ ↦ ![1, 1, 1]
  have hvi_KS : ∀ i : Fin n, 3 ≤ i.1 → normalizeVec (v i) ∈ balConeS := by
    intro i hi
    refine ⟨v i, ?_, rfl⟩
    have hv_eq : v i = ((10 * n : ℕ) : ℝ) • balE0 +
        ((n + i.1 : ℕ) : ℝ) • balE1 + (1 : ℝ) • balE2 := by
      have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      have h2 : i.1 ≠ 2 := by omega
      simp [v, balVal, h0, h1, h2]
    refine ⟨((10 * n : ℕ) : ℝ), ((n + i.1 : ℕ) : ℝ), 1, by norm_num, ?_, ?_, hv_eq⟩
    · exact_mod_cast (by omega : 1 < n + i.1)
    · have : n + i.1 + 1 < 10 * n := by have := i.2; omega
      exact_mod_cast this
  refine ⟨v, k, X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsPosValuation v Finset.univ`
    rw [isPosValuation_iff]
    intro i _ t
    by_cases hi0 : i.1 = 0
    · simp only [v, balVal, hi0, ↓reduceIte]; fin_cases t <;> norm_num [balE0]
    · by_cases hi1 : i.1 = 1
      · simp only [v, balVal, hi1, ↓reduceIte]; fin_cases t <;> norm_num [balE1]
      · by_cases hi2 : i.1 = 2
        · simp only [v, balVal, hi2, ↓reduceIte]; fin_cases t <;> norm_num [balE2]
        · simp only [v, balVal, hi0, hi1, hi2, ↓reduceIte]
          fin_cases t <;> (dsimp [balE0, balE1, balE2]; positivity)
  · -- Integer coordinates
    intro i t
    by_cases hi0 : i.1 = 0
    · simp only [v, balVal, hi0, ↓reduceIte]
      fin_cases t
      · exact ⟨10, by simp [balE0]⟩
      · exact ⟨1, by simp [balE0]⟩
      · exact ⟨1, by simp [balE0]⟩
    · by_cases hi1 : i.1 = 1
      · simp only [v, balVal, hi1, ↓reduceIte]
        fin_cases t
        · exact ⟨1, by simp [balE1]⟩
        · exact ⟨10, by simp [balE1]⟩
        · exact ⟨1, by simp [balE1]⟩
      · by_cases hi2 : i.1 = 2
        · simp only [v, balVal, hi2, ↓reduceIte]
          fin_cases t
          · exact ⟨1, by simp [balE2]⟩
          · exact ⟨1, by simp [balE2]⟩
          · exact ⟨10, by simp [balE2]⟩
        · simp only [v, balVal, hi0, hi1, hi2, ↓reduceIte]
          fin_cases t
          · exact ⟨((10 * n) * 10 + (n + i.1) + 1 : ℕ),
              by dsimp [balE0, balE1, balE2]; push_cast; ring⟩
          · exact ⟨((10 * n) + (n + i.1) * 10 + 1 : ℕ),
              by dsimp [balE0, balE1, balE2]; push_cast; ring⟩
          · exact ⟨((10 * n) + (n + i.1) + 10 : ℕ),
              by dsimp [balE0, balE1, balE2]; push_cast; ring⟩
  · -- Pairwise non-collinear
    intro i j hij c h
    let coeffs : Fin n → Fin 3 → ℝ := fun r ↦
      if r.1 = 0 then ![1, 0, 0]
      else if r.1 = 1 then ![0, 1, 0]
      else if r.1 = 2 then ![0, 0, 1]
      else ![((10 * n : ℕ) : ℝ), ((n + r.1 : ℕ) : ℝ), 1]
    have hv_rep : ∀ r : Fin n, v r = ∑ t : Fin 3, coeffs r t • ![balE0, balE1, balE2] t := by
      intro r; rw [Fin.sum_univ_three]
      by_cases r0 : r.1 = 0
      · simp [v, balVal, coeffs, r0]
      · by_cases r1 : r.1 = 1
        · simp [v, balVal, coeffs, r1]
        · by_cases r2 : r.1 = 2
          · simp [v, balVal, coeffs, r2]
          · simp [v, balVal, coeffs, r0, r1, r2]
    have hzero : ∑ t : Fin 3, (coeffs i t - c * coeffs j t) • ![balE0, balE1, balE2] t = 0 := by
      have h1 : v i - c • v j = 0 := sub_eq_zero.mpr h
      rw [hv_rep i, hv_rep j, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [sub_smul, smul_smul]
    have hceq : ∀ t : Fin 3, coeffs i t = c * coeffs j t := fun t ↦
      sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp balE_linIndep) _ hzero t)
    have hc0 := hceq 0; have hc1 := hceq 1; have hc2 := hceq 2
    have hvals : ∀ r : Fin n,
        (r.1 = 0 ∧ coeffs r 0 = 1 ∧ coeffs r 1 = 0 ∧ coeffs r 2 = 0) ∨
        (r.1 = 1 ∧ coeffs r 0 = 0 ∧ coeffs r 1 = 1 ∧ coeffs r 2 = 0) ∨
        (r.1 = 2 ∧ coeffs r 0 = 0 ∧ coeffs r 1 = 0 ∧ coeffs r 2 = 1) ∨
        (3 ≤ r.1 ∧ coeffs r 0 = ((10 * n : ℕ) : ℝ) ∧ coeffs r 1 = ((n + r.1 : ℕ) : ℝ) ∧
          coeffs r 2 = 1) := by
      intro r
      by_cases r0 : r.1 = 0
      · exact Or.inl ⟨r0, by simp [coeffs, r0], by simp [coeffs, r0], by simp [coeffs, r0]⟩
      · by_cases r1 : r.1 = 1
        · exact Or.inr (Or.inl ⟨r1, by simp [coeffs, r1], by simp [coeffs, r1],
            by simp [coeffs, r1]⟩)
        · by_cases r2 : r.1 = 2
          · exact Or.inr (Or.inr (Or.inl ⟨r2, by simp [coeffs, r2],
              by simp [coeffs, r2], by simp [coeffs, r2]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by simp [coeffs, r0, r1, r2],
              by simp [coeffs, r0, r1, r2], by simp [coeffs, r0, r1, r2]⟩))
    rcases hvals i with ⟨hi0, ha0, ha1, ha2⟩ | ⟨hi1, ha0, ha1, ha2⟩ | ⟨hi2, ha0, ha1, ha2⟩ |
      ⟨hi3, ha0, ha1, ha2⟩ <;>
    rcases hvals j with ⟨hj0, hb0, hb1, hb2⟩ | ⟨hj1, hb0, hb1, hb2⟩ | ⟨hj2, hb0, hb1, hb2⟩ |
      ⟨hj3, hb0, hb1, hb2⟩ <;>
    rw [ha0, hb0] at hc0 <;> rw [ha1, hb1] at hc1 <;> rw [ha2, hb2] at hc2
    · exact hij (Fin.ext (by omega))
    · linarith
    · linarith
    · nlinarith
    · linarith
    · exact hij (Fin.ext (by omega))
    · linarith
    · nlinarith
    · linarith
    · linarith
    · exact hij (Fin.ext (by omega))
    · have : (0 : ℝ) < ((10 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 * n)
      nlinarith
    · linarith
    · linarith
    · have : (0 : ℝ) < ((10 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 * n)
      nlinarith
    · have hc_one : c = 1 := by linarith
      rw [hc_one, one_mul] at hc1
      have : n + i.1 = n + j.1 := by exact_mod_cast hc1
      exact hij (Fin.ext (by omega))
  · rw [isFeasible_iff]
    intro t
    fin_cases t <;> simp [k, X]
  · rw [isEnvyFree_iff]; intro i _ j _; exact le_rfl
  · -- Nonempty interior around `(1/2, 1/2, 1/2)`
    refine ⟨!₂[(1 / 2 : ℝ), 1 / 2, 1 / 2], mem_interior.mpr ⟨Metric.ball !₂[1 / 2, 1 / 2, 1 / 2]
      (1 / 4), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx
    change x ∈ balPoly n; rw [bal_mem_poly_iff hn]
    have hc : ∀ t : Fin 3, |x t - 1 / 2| < 1 / 4 := fun t ↦ by
      have h1 := PiLp.norm_apply_le (x - !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2]) t
      have h2 := h1.trans_lt hx
      fin_cases t <;> simpa [Real.norm_eq_abs] using h2
    have h0 := abs_lt.mp (hc 0); have h1 := abs_lt.mp (hc 1); have h2 := abs_lt.mp (hc 2)
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨mem_boundingBox_iff.mpr fun t ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases t <;> simp <;> constructor <;> linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE0]; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE1]; linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [balE2]; linarith
  · intro C U₁ U₂ hU₁ hU₂ hdisjU hunionU
    have hKS_disj : Disjoint balConeS (gammaCurve C) := bal_coneS_disjoint_gammaCurve hn C
    have hnot : ∀ i : Fin n, 3 ≤ i.1 → normalizeVec (v i) ∉ gammaCurve C := fun i hi ↦
      Set.disjoint_left.mp hKS_disj (hvi_KS i hi)
    obtain ⟨V₁, hV₁, hU₁_eq⟩ := hU₁
    obtain ⟨V₂, hV₂, hU₂_eq⟩ := hU₂
    have hKS_subS : balConeS ⊆ unitSphere 3 := by
      rintro _ ⟨z, hz, rfl⟩; exact normalizeVec_mem_unitSphere (bal_cone_ne_zero z hz)
    have hKS_sub : balConeS ⊆ V₁ ∪ V₂ := by
      intro w hw
      have hmem : w ∈ U₁ ∪ U₂ :=
        hunionU.symm ▸ ⟨hKS_subS hw, Set.disjoint_left.mp hKS_disj hw⟩
      rw [hU₁_eq, hU₂_eq] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hKS_side : balConeS ⊆ U₁ ∨ balConeS ⊆ U₂ := by
      by_cases h1 : (balConeS ∩ V₁).Nonempty
      · left
        intro w hw
        rw [hU₁_eq]
        refine ⟨?_, hKS_subS hw⟩
        rcases hKS_sub hw with hw1 | hw2
        · exact hw1
        · exfalso
          obtain ⟨z, hzK, hz1, hz2⟩ :=
            bal_coneS_isPreconnected V₁ V₂ hV₁ hV₂ hKS_sub h1 ⟨w, hw, hw2⟩
          have hzU1 : z ∈ U₁ := hU₁_eq.symm ▸ (⟨hz1, hKS_subS hzK⟩ : z ∈ V₁ ∩ unitSphere 3)
          have hzU2 : z ∈ U₂ := hU₂_eq.symm ▸ (⟨hz2, hKS_subS hzK⟩ : z ∈ V₂ ∩ unitSphere 3)
          exact Set.disjoint_left.mp hdisjU hzU1 hzU2
      · right
        rw [Set.not_nonempty_iff_eq_empty] at h1
        intro w hw
        rw [hU₂_eq]
        refine ⟨?_, hKS_subS hw⟩
        rcases hKS_sub hw with hw1 | hw2
        · exfalso; exact Set.eq_empty_iff_forall_notMem.mp h1 w ⟨hw, hw1⟩
        · exact hw2
    have hcard_tail : n - 3 ≤ (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1).card := by
      have hcompl : (Finset.univ.filter fun i : Fin n ↦ ¬ (3 ≤ i.1)).card ≤ 3 := by
        have hsub : (Finset.univ.filter fun i : Fin n ↦ ¬ (3 ≤ i.1)) ⊆
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          intro i hi
          have hlt : i.1 < 3 := by
            have := (Finset.mem_filter.mp hi).2; omega
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub).trans
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (by simp))))
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ 3 ≤ i.1)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hC2_lt : C₂ * (n : ℝ) < ((n - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; linarith
    refine ⟨hnot, ?_, ?_⟩
    · rcases hKS_side with hS1 | hS2
      · exact Or.inl fun i hi ↦ hS1 (hvi_KS i hi)
      · exact Or.inr fun i hi ↦ hS2 (hvi_KS i hi)
    · rcases hKS_side with hS1 | hS2
      · left
        have hsub : ((Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1 : Finset (Fin n)) : Set (Fin n)) ⊆
            {i : Fin n | normalizeVec (v i) ∈ U₁} := by
          intro i hi
          exact hS1 (hvi_KS i (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2)
        have hcard_le : (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1).card ≤
            {i : Fin n | normalizeVec (v i) ∈ U₁}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hle : ((n - 3 : ℕ) : ℝ) ≤ ({i : Fin n | normalizeVec (v i) ∈ U₁}.ncard : ℝ) := by
          exact_mod_cast hcard_tail.trans hcard_le
        exact hC2_lt.trans_le hle
      · right
        have hsub : ((Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1 : Finset (Fin n)) : Set (Fin n)) ⊆
            {i : Fin n | normalizeVec (v i) ∈ U₂} := by
          intro i hi
          exact hS2 (hvi_KS i (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2)
        have hcard_le : (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1).card ≤
            {i : Fin n | normalizeVec (v i) ∈ U₂}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hle : ((n - 3 : ℕ) : ℝ) ≤ ({i : Fin n | normalizeVec (v i) ∈ U₂}.ncard : ℝ) := by
          exact_mod_cast hcard_tail.trans hcard_le
        exact hC2_lt.trans_le hle

/-- Specialization of `not_divide_balanced` to the paper's exact balancedness constant
`C₂ = 11 / 12` (`main.tex:1041-1044`) for every `n ≥ 37` (including every `n > 1200`). -/
public theorem not_divide_balanced_paper_const {n : ℕ} (hn : 37 ≤ n) :
    ∃ (v : Fin n → Vec3) (k : Bundle) (X : Fin n → Bundle),
      IsPosValuation v Finset.univ ∧
      (∀ i t, ∃ z : ℤ, (v i).ofLp t = (z : ℝ)) ∧
      (∀ i j : Fin n, i ≠ j → ∀ c : ℝ, v i ≠ c • v j) ∧
      IsFeasible Finset.univ k X ∧
      IsEnvyFree v Finset.univ X ∧
      (interior (efPolyhedron v Finset.univ k X)).Nonempty ∧
      ∀ (C : SeparatorCycle (efPolyhedron v Finset.univ k X)) (U₁ U₂ : Set Vec3),
        (∃ V₁ : Set Vec3, IsOpen V₁ ∧ U₁ = V₁ ∩ unitSphere 3) →
        (∃ V₂ : Set Vec3, IsOpen V₂ ∧ U₂ = V₂ ∩ unitSphere 3) →
        Disjoint U₁ U₂ →
        U₁ ∪ U₂ = unitSphere 3 \ gammaCurve C →
        ((11 / 12 : ℝ) * (n : ℝ) < ({i : Fin n | normalizeVec (v i) ∈ U₁}.ncard : ℝ) ∨
          (11 / 12 : ℝ) * (n : ℝ) < ({i : Fin n | normalizeVec (v i) ∈ U₂}.ncard : ℝ)) := by
  have hn_r : (37 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨v, k, X, h1, h2, h3, h4, h5, h6, h7⟩ :=
    not_divide_balanced (C₂ := 11 / 12) (by omega : 3 ≤ n) (by linarith)
  exact ⟨v, k, X, h1, h2, h3, h4, h5, h6,
    fun C U₁ U₂ hU₁ hU₂ hd hu ↦ (h7 C U₁ U₂ hU₁ hU₂ hd hu).2.2⟩

end Papers.arxiv_2607_09327
