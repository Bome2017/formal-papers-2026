module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Taheri-Dehkordi, Amir Hossein
   Nokhodkar, Gholam Hossein Fath-Tabar, "Sharp Bounds on Diminished Sombor Index",
   arXiv:2607.20562 (v1), https://arxiv.org/abs/2607.20562. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20562.Indices
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

/-!
# Structural and Spectral Upper Bounds on the Diminished Sombor Index

This module formalizes Section 2 of Taheri-Dehkordi, Nokhodkar, and Fath-Tabar, *Sharp Bounds on
Diminished Sombor Index* (`arXiv:2607.20562v1`):

1. **Extremal degree bound (`\ref{Delta-delta}`)**: For a connected finite simple graph $G$ with
   $m > 0$ edges, maximum degree $\Delta$, and minimum degree $\delta \ge 1$,
   $$DSO(G) \le m\,\frac{\sqrt{\Delta^2 + \delta^2}}{\Delta + \delta},$$
   with equality iff $G$ is regular or bipartite semiregular with part degrees $(\Delta, \delta)$,
   together with the comparison against $\frac{\sqrt{2}}{2}m(\Delta - \delta + 1)$.
2. **Spectral upper bound**: Using the Rayleigh–eigenvalue inequality $2m \le n\lambda_1$ (with
   equality iff $G$ is regular),
   $$DSO(G) \le \frac{n\lambda_1}{2}\cdot\frac{\sqrt{\Delta^2 + \delta^2}}{\Delta + \delta},$$
   with equality if and only if $G$ is regular.
3. **Pendant-vertex refinement (`\ref{new:pendant}`)**: Separating edges incident to pendant
   vertices from edges between non-pendant vertices yields
   $$DSO(G) \le p\,\frac{\sqrt{\Delta^2 + 1}}{\Delta + 1} +
     (m - p)\,\frac{\sqrt{\Delta^2 + \delta_1^2}}{\Delta + \delta_1},$$
   with complete equality characterization and strict improvement over the $(\Delta, \delta)$
   bound whenever $G$ has both pendant and non-pendant vertices and is not a star.

## Main declarations

- **Extremal degree bound and spread comparison**:
  `Papers.arxiv_2607_20562.diminishedSomborIndex_le_card_edges_mul_max_min`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_eq_card_edges_mul_max_min_iff`,
  `Papers.arxiv_2607_20562.sqrt_sq_add_sq_div_le_sqrt_two_div_two_mul`,
  `Papers.arxiv_2607_20562.sqrt_sq_add_sq_div_eq_sqrt_two_div_two_mul_iff`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_le_sqrt_two_div_two_mul_spread`.
- **Spectral bound**:
  `Papers.arxiv_2607_20562.largestAdjEigenvalue`,
  `Papers.arxiv_2607_20562.two_mul_card_edgeFinset_le_card_mul_largestAdjEigenvalue`,
  `Papers.arxiv_2607_20562.two_mul_card_edgeFinset_eq_card_mul_largestAdjEigenvalue_iff`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_le_spectral_bound`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_eq_spectral_bound_iff`.
- **Pendant-vertex refinement**:
  `Papers.arxiv_2607_20562.pendantVertices`,
  `Papers.arxiv_2607_20562.pendantCount`,
  `Papers.arxiv_2607_20562.minNonPendantDegree`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_le_pendant_bound`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_eq_pendant_bound_iff`,
  `Papers.arxiv_2607_20562.three_le_card_of_pendant_and_nonPendant`,
  `Papers.arxiv_2607_20562.two_le_minNonPendantDegree`,
  `Papers.arxiv_2607_20562.pendantCount_le_card_edgeFinset`,
  `Papers.arxiv_2607_20562.minDegree_eq_one_of_pendantVertices_nonempty`,
  `Papers.arxiv_2607_20562.pendant_bound_le_card_edges_mul_max_one`,
  `Papers.arxiv_2607_20562.pendant_bound_eq_card_edges_mul_max_one_iff`,
  `Papers.arxiv_2607_20562.pendant_bound_le_card_edges_mul_max_min`,
  `Papers.arxiv_2607_20562.pendant_bound_eq_card_edges_mul_max_min_iff`.

## Source correspondence

Corresponds to `22_1_.tex` (`arXiv:2607.20562v1`, Section 2):
- : `diminishedSomborIndex_le_card_edges_mul_max_min`,
  `diminishedSomborIndex_eq_card_edges_mul_max_min_iff`.
- Remark after : `sqrt_sq_add_sq_div_le_sqrt_two_div_two_mul`,
  `sqrt_sq_add_sq_div_eq_sqrt_two_div_two_mul_iff`,
  `diminishedSomborIndex_le_sqrt_two_div_two_mul_spread`.
- Spectral corollary: `largestAdjEigenvalue`,
  `two_mul_card_edgeFinset_le_card_mul_largestAdjEigenvalue`,
  `two_mul_card_edgeFinset_eq_card_mul_largestAdjEigenvalue_iff`,
  `diminishedSomborIndex_le_spectral_bound`, `diminishedSomborIndex_eq_spectral_bound_iff`.
-  and subsequent remarks: `pendantVertices`, `pendantCount`,
  `minNonPendantDegree`, `diminishedSomborIndex_le_pendant_bound`,
  `diminishedSomborIndex_eq_pendant_bound_iff`, `three_le_card_of_pendant_and_nonPendant`,
  `two_le_minNonPendantDegree`, `pendantCount_le_card_edgeFinset`,
  `minDegree_eq_one_of_pendantVertices_nonempty`,
  `pendant_bound_le_card_edges_mul_max_one`, `pendant_bound_eq_card_edges_mul_max_one_iff`,
  `pendant_bound_le_card_edges_mul_max_min`, `pendant_bound_eq_card_edges_mul_max_min_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20562

open Finset SimpleGraph
open scoped Matrix

/-! ### 0. Private Helpers -/

section Helpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) (v : V) :
    1 ≤ G.degree v := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
    obtain ⟨w⟩ := hconn v u₀
    cases w with
    | nil => exact one_le_degree_of_adj hadj₀
    | @cons _ b _ hvb _ => exact one_le_degree_of_adj hvb

private lemma one_le_minDegree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    1 ≤ G.minDegree := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
  rw [hw]
  exact one_le_degree_of_connected hconn hne w

private lemma sqrt_one_add_sq_div_one_add_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.sqrt (1 + x ^ 2) / (1 + x) ≤ Real.sqrt (1 + y ^ 2) / (1 + y) := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [← sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) hx1.le) (div_nonneg (Real.sqrt_nonneg _) hy1.le),
    div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (sq_pos_of_pos hx1) (sq_pos_of_pos hy1)]
  have hdiff :
      (1 + y ^ 2) * (1 + x) ^ 2 - (1 + x ^ 2) * (1 + y) ^ 2 = 2 * (y - x) * (x * y - 1) := by ring
  have hprod : 0 ≤ 2 * (y - x) * (x * y - 1) := by
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hxy1 : 0 ≤ x * y - 1 := by nlinarith
    positivity
  linarith

private lemma sqrt_one_add_sq_div_one_add_lt {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    Real.sqrt (1 + x ^ 2) / (1 + x) < Real.sqrt (1 + y ^ 2) / (1 + y) := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  rw [← sq_lt_sq₀ (div_nonneg (Real.sqrt_nonneg _) hx1.le) (div_nonneg (Real.sqrt_nonneg _) hy1.le),
    div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_lt_div_iff₀ (sq_pos_of_pos hx1) (sq_pos_of_pos hy1)]
  have hdiff :
      (1 + y ^ 2) * (1 + x) ^ 2 - (1 + x ^ 2) * (1 + y) ^ 2 = 2 * (y - x) * (x * y - 1) := by ring
  have hprod : 0 < 2 * (y - x) * (x * y - 1) := by
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hxy1 : 0 < x * y - 1 := by nlinarith
    positivity
  linarith

private lemma diminishedSomborWeight_eq_div_ratio {a b : ℝ} (hb : 0 < b) :
    diminishedSomborWeight a b = Real.sqrt (1 + (a / b) ^ 2) / (1 + a / b) := by
  rw [diminishedSomborWeight_def]
  have hbne : b ≠ 0 := hb.ne'
  have hnum : Real.sqrt (a ^ 2 + b ^ 2) = b * Real.sqrt (1 + (a / b) ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = b ^ 2 * (1 + (a / b) ^ 2) by field_simp [hbne]; ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hden : a + b = b * (1 + a / b) := by field_simp [hbne]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hbne]

private lemma diminishedSomborWeight_le_of_ordered_Icc {a b δ Δ : ℝ} (hδ : 0 < δ)
    (hba : b ≤ a) (haΔ : a ≤ Δ) (hδb : δ ≤ b) :
    diminishedSomborWeight a b ≤ diminishedSomborWeight Δ δ := by
  have hb : 0 < b := lt_of_lt_of_le hδ hδb
  rw [diminishedSomborWeight_eq_div_ratio hb, diminishedSomborWeight_eq_div_ratio hδ]
  refine sqrt_one_add_sq_div_one_add_le ((one_le_div hb).mpr hba) ?_
  calc a / b ≤ Δ / b := div_le_div_of_nonneg_right haΔ hb.le
    _ ≤ Δ / δ := div_le_div_of_nonneg_left (by linarith) hδ hδb

private lemma diminishedSomborWeight_le_of_mem_Icc {a b δ Δ : ℝ} (hδ : 0 < δ)
    (ha₁ : δ ≤ a) (ha₂ : a ≤ Δ) (hb₁ : δ ≤ b) (hb₂ : b ≤ Δ) :
    diminishedSomborWeight a b ≤ diminishedSomborWeight Δ δ := by
  rcases le_total b a with hba | hab
  · exact diminishedSomborWeight_le_of_ordered_Icc hδ hba ha₂ hb₁
  · rw [diminishedSomborWeight_comm]
    exact diminishedSomborWeight_le_of_ordered_Icc hδ hab hb₂ ha₁

private lemma diminishedSomborWeight_eq_iff_of_ordered_Icc {a b δ Δ : ℝ} (hδ : 0 < δ)
    (hba : b ≤ a) (haΔ : a ≤ Δ) (hδb : δ ≤ b) :
    diminishedSomborWeight a b = diminishedSomborWeight Δ δ ↔ a = Δ ∧ b = δ := by
  constructor
  · intro heq
    have hb : 0 < b := lt_of_lt_of_le hδ hδb
    have hΔ : 0 < Δ := lt_of_lt_of_le hb (le_trans hba haΔ)
    have hratio : a / b = Δ / δ := by
      by_contra hne
      have hlt : a / b < Δ / δ := lt_of_le_of_ne
        ((div_le_div_of_nonneg_right haΔ hb.le).trans
          (div_le_div_of_nonneg_left hΔ.le hδ hδb)) hne
      have hstrict := sqrt_one_add_sq_div_one_add_lt ((one_le_div hb).mpr hba) hlt
      rw [← diminishedSomborWeight_eq_div_ratio hb, ← diminishedSomborWeight_eq_div_ratio hδ]
        at hstrict
      linarith
    have hcross : a * δ = Δ * b := (div_eq_div_iff hb.ne' hδ.ne').mp hratio
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma diminishedSomborWeight_eq_iff_of_mem_Icc {a b δ Δ : ℝ} (hδ : 0 < δ)
    (ha₁ : δ ≤ a) (ha₂ : a ≤ Δ) (hb₁ : δ ≤ b) (hb₂ : b ≤ Δ) :
    diminishedSomborWeight a b = diminishedSomborWeight Δ δ ↔
      (a = Δ ∧ b = δ) ∨ (a = δ ∧ b = Δ) := by
  rcases le_total b a with hba | hab
  · rw [diminishedSomborWeight_eq_iff_of_ordered_Icc hδ hba ha₂ hb₁]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [diminishedSomborWeight_comm,
      diminishedSomborWeight_eq_iff_of_ordered_Icc hδ hab hb₂ ha₁]
    refine ⟨fun ⟨hb, ha⟩ ↦ Or.inr ⟨ha, hb⟩, fun h ↦ ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hb, ha⟩

end Helpers

/-! ### 1. Extremal Degree Bound and Spread Comparison -/

section DegreeBounds

variable {V : Type*}

/-- Upper bound on the diminished Sombor index in terms of the edge count, maximum degree
$\Delta$, and minimum degree $\delta$ on a connected finite simple graph with at least one edge:
$DSO(G) \le |E(G)| \frac{\sqrt{\Delta^2 + \delta^2}}{\Delta + \delta}$. -/
theorem diminishedSomborIndex_le_card_edges_mul_max_min [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      (#G.edgeFinset : ℝ) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) := by
  have hδ : (0 : ℝ) < (G.minDegree : ℝ) :=
    Nat.cast_pos.mpr (one_le_minDegree_of_connected hconn hne)
  rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, ← diminishedSomborWeight_def]
  calc ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ diminishedSomborWeight (G.degree u) (G.degree v),
          fun _ _ ↦ diminishedSomborWeight_comm _ _⟩ e
      ≤ ∑ _e ∈ G.edgeFinset, diminishedSomborWeight G.maxDegree G.minDegree := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          exact diminishedSomborWeight_le_of_mem_Icc hδ
            (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
            (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))
    _ = (#G.edgeFinset : ℝ) * diminishedSomborWeight G.maxDegree G.minDegree := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Equality characterization for `diminishedSomborIndex_le_card_edges_mul_max_min`: equality
holds if and only if `G` is regular or bipartite `(G.maxDegree, G.minDegree)`-biregular. -/
theorem diminishedSomborIndex_eq_card_edges_mul_max_min_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      (#G.edgeFinset : ℝ) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) ↔
      G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  have hδ : (0 : ℝ) < (G.minDegree : ℝ) :=
    Nat.cast_pos.mpr (one_le_minDegree_of_connected hconn hne)
  have hterm :
      ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ diminishedSomborWeight (G.degree u) (G.degree v),
          fun _ _ ↦ diminishedSomborWeight_comm _ _⟩ e ≤
        diminishedSomborWeight G.maxDegree G.minDegree := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      exact diminishedSomborWeight_le_of_mem_Icc hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))
  rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← diminishedSomborWeight_def,
    show (#G.edgeFinset : ℝ) * diminishedSomborWeight G.maxDegree G.minDegree =
      ∑ _e ∈ G.edgeFinset, diminishedSomborWeight G.maxDegree G.minDegree by
      rw [Finset.sum_const, nsmul_eq_mul],
    Finset.sum_eq_sum_iff_of_le hterm]
  have hpair :
      (∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ diminishedSomborWeight (G.degree u) (G.degree v),
          fun _ _ ↦ diminishedSomborWeight_comm _ _⟩ e =
        diminishedSomborWeight G.maxDegree G.minDegree) ↔
      (∀ u v, G.Adj u v →
        (G.degree u = G.maxDegree ∧ G.degree v = G.minDegree) ∨
          (G.degree u = G.minDegree ∧ G.degree v = G.maxDegree)) := by
    refine ⟨fun h u v hadj ↦ ?_, fun h e he ↦ ?_⟩
    · have heq := h s(u, v) (G.mem_edgeFinset.mpr hadj)
      simp only [Sym2.lift_mk] at heq
      rw [diminishedSomborWeight_eq_iff_of_mem_Icc hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (Nat.cast_le.mpr (G.minDegree_le_degree v))
        (Nat.cast_le.mpr (G.degree_le_maxDegree v))] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Nat.cast_injective hu, Nat.cast_injective hv⟩
      · exact Or.inr ⟨Nat.cast_injective hu, Nat.cast_injective hv⟩
    · induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        rw [diminishedSomborWeight_eq_iff_of_mem_Icc hδ
          (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
          (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))]
        rcases h u v (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨congrArg Nat.cast hu, congrArg Nat.cast hv⟩
        · exact Or.inr ⟨congrArg Nat.cast hu, congrArg Nat.cast hv⟩
  rw [hpair, edge_deg_pair_max_min_iff hconn hne]
  refine ⟨?_, Or.imp_right And.right⟩
  rintro (hreg | hb)
  · exact Or.inl hreg
  · by_cases hdeg : G.maxDegree = G.minDegree
    · exact Or.inl ((G.isRegular_iff_minDegree_eq_maxDegree).mpr hdeg.symm)
    · exact Or.inr ⟨hb.isBipartite hdeg, hb⟩

private lemma sqrt_sq_add_sq_div_lt_sqrt_two_div_two_mul_of_lt {δ Δ : ℕ} (hδ : 1 ≤ δ)
    (hlt : δ < Δ) :
    Real.sqrt ((Δ : ℝ) ^ 2 + (δ : ℝ) ^ 2) / ((Δ : ℝ) + (δ : ℝ)) <
      Real.sqrt 2 / 2 * ((Δ : ℝ) - (δ : ℝ) + 1) := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le δ) hlt)
  have hleft_lt : Real.sqrt ((Δ : ℝ) ^ 2 + (δ : ℝ) ^ 2) / ((Δ : ℝ) + (δ : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    calc Real.sqrt ((Δ : ℝ) ^ 2 + (δ : ℝ) ^ 2)
        < Real.sqrt (((Δ : ℝ) + (δ : ℝ)) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = (Δ : ℝ) + (δ : ℝ) := Real.sqrt_sq (by linarith)
  have hspread : (2 : ℝ) ≤ (Δ : ℝ) - (δ : ℝ) + 1 := by
    have : (δ : ℝ) + 1 ≤ (Δ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hright_ge : Real.sqrt 2 ≤ Real.sqrt 2 / 2 * ((Δ : ℝ) - (δ : ℝ) + 1) := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma sqrt_sq_add_sq_div_eq_of_eq {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) / ((d : ℝ) + (d : ℝ)) =
      Real.sqrt 2 / 2 * ((d : ℝ) - (d : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← diminishedSomborWeight_def, diminishedSomborWeight_self hpos]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc 1 / Real.sqrt 2 = Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) := by field_simp [h2]
    _ = Real.sqrt 2 / 2 * ((d : ℝ) - (d : ℝ) + 1) := by rw [hsq]; ring

/-- Elementary scalar inequality comparing the $(\Delta, \delta)$ weight factor with the degree
spread factor $\frac{\sqrt{2}}{2}(\Delta - \delta + 1)$ for integers $1 \le \delta \le \Delta$. -/
theorem sqrt_sq_add_sq_div_le_sqrt_two_div_two_mul {δ Δ : ℕ} (hδ : 1 ≤ δ) (hδΔ : δ ≤ Δ) :
    Real.sqrt ((Δ : ℝ) ^ 2 + (δ : ℝ) ^ 2) / ((Δ : ℝ) + (δ : ℝ)) ≤
      Real.sqrt 2 / 2 * ((Δ : ℝ) - (δ : ℝ) + 1) := by
  rcases eq_or_lt_of_le hδΔ with rfl | hlt
  · exact (sqrt_sq_add_sq_div_eq_of_eq hδ).le
  · exact (sqrt_sq_add_sq_div_lt_sqrt_two_div_two_mul_of_lt hδ hlt).le

/-- Equality holds in `sqrt_sq_add_sq_div_le_sqrt_two_div_two_mul` if and only if $\Delta = \delta$.
-/
theorem sqrt_sq_add_sq_div_eq_sqrt_two_div_two_mul_iff {δ Δ : ℕ} (hδ : 1 ≤ δ) (hδΔ : δ ≤ Δ) :
    Real.sqrt ((Δ : ℝ) ^ 2 + (δ : ℝ) ^ 2) / ((Δ : ℝ) + (δ : ℝ)) =
      Real.sqrt 2 / 2 * ((Δ : ℝ) - (δ : ℝ) + 1) ↔ Δ = δ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.symm ▸ sqrt_sq_add_sq_div_eq_of_eq hδ⟩
  by_contra hne
  linarith [sqrt_sq_add_sq_div_lt_sqrt_two_div_two_mul_of_lt hδ
    (lt_of_le_of_ne hδΔ (Ne.symm hne))]

/-- Refinement comparison showing that `diminishedSomborIndex_le_card_edges_mul_max_min` sharpens
the degree-spread bound $DSO(G) \le \frac{\sqrt{2}}{2} |E(G)| (\Delta - \delta + 1)$. -/
theorem diminishedSomborIndex_le_sqrt_two_div_two_mul_spread [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      Real.sqrt 2 / 2 * (#G.edgeFinset : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ) + 1) := by
  calc diminishedSomborIndex G
      ≤ (#G.edgeFinset : ℝ) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) :=
        diminishedSomborIndex_le_card_edges_mul_max_min G hconn hne
    _ ≤ (#G.edgeFinset : ℝ) * (Real.sqrt 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (sqrt_sq_add_sq_div_le_sqrt_two_div_two_mul
            (one_le_minDegree_of_connected hconn hne) G.minDegree_le_maxDegree)
          (Nat.cast_nonneg _)
    _ = Real.sqrt 2 / 2 * (#G.edgeFinset : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ) + 1) := by
        ring

end DegreeBounds

/-! ### 2. Spectral Upper Bound via Adjacency Spectral Radius -/

section SpectralBounds

variable {V : Type*}

private lemma eigenvalues_le_spectralRadius [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    G.isHermitian_adjMatrix_real.eigenvalues j ≤ G.spectralRadius := by
  rw [G.spectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjEigenvalues_def,
    Matrix.IsHermitian.eigenvalues]
  exact G.isHermitian_adjMatrix_real.eigenvalues₀_antitone (Fin.zero_le _)

private lemma adjMatrix_mulVec_one_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    ((G.adjMatrix ℝ) *ᵥ (fun _ : V ↦ (1 : ℝ))) v = (G.degree v : ℝ) := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, mul_one, Nat.cast_one]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w; simp [mem_neighborFinset]

private lemma toEuclideanLin_eigenvectorBasis [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    Matrix.toEuclideanLin (G.adjMatrix ℝ) (G.isHermitian_adjMatrix_real.eigenvectorBasis j) =
      G.isHermitian_adjMatrix_real.eigenvalues j •
        G.isHermitian_adjMatrix_real.eigenvectorBasis j := by
  ext v
  exact congrFun (G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis j) v

private lemma inner_allOnes_adjMatrix_eq_two_mul_card_edges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @inner ℝ (EuclideanSpace ℝ V) _ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))
        (Matrix.toEuclideanLin (G.adjMatrix ℝ) (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))) =
      2 * (#G.edgeFinset : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hrow : ∀ v : V,
      WithLp.ofLp (Matrix.toEuclideanLin (G.adjMatrix ℝ)
        (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))) v = (G.degree v : ℝ) :=
    adjMatrix_mulVec_one_apply G
  simp_rw [hrow, mul_one]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma inner_allOnes_adjMatrix_eq_sum_eigenvalues [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @inner ℝ (EuclideanSpace ℝ V) _ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))
        (Matrix.toEuclideanLin (G.adjMatrix ℝ) (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))) =
      ∑ j : V, G.isHermitian_adjMatrix_real.eigenvalues j *
        (G.isHermitian_adjMatrix_real.eigenvectorBasis.repr
          (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))) j) ^ 2 := by
  set b := G.isHermitian_adjMatrix_real.eigenvectorBasis
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hAu :
      Matrix.toEuclideanLin (G.adjMatrix ℝ) u =
        ∑ j : V, (b.repr u j * G.isHermitian_adjMatrix_real.eigenvalues j) • b j := by
    calc Matrix.toEuclideanLin (G.adjMatrix ℝ) u
        = Matrix.toEuclideanLin (G.adjMatrix ℝ) (∑ j : V, b.repr u j • b j) := by rw [b.sum_repr u]
      _ = ∑ j : V, b.repr u j • Matrix.toEuclideanLin (G.adjMatrix ℝ) (b j) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      _ = ∑ j : V, (b.repr u j * G.isHermitian_adjMatrix_real.eigenvalues j) • b j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [toEuclideanLin_eigenvectorBasis G j, smul_smul]
  have hrepr :
      @inner ℝ (EuclideanSpace ℝ V) _ u (Matrix.toEuclideanLin (G.adjMatrix ℝ) u) =
        @inner ℝ (EuclideanSpace ℝ V) _ (∑ i : V, b.repr u i • b i)
          (∑ j : V, (b.repr u j * G.isHermitian_adjMatrix_real.eigenvalues j) • b j) := by
    rw [b.sum_repr u, hAu]
  rw [hrepr, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · have hself : @inner ℝ (EuclideanSpace ℝ V) _ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simp only [real_inner_smul_left, real_inner_smul_right, hself, mul_one]; ring
  · intro j _ hji
    simp only [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_repr_allOnes_sq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ j : V,
        (G.isHermitian_adjMatrix_real.eigenvectorBasis.repr
          (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))) j) ^ 2 =
      (Fintype.card V : ℝ) := by
  set b := G.isHermitian_adjMatrix_real.eigenvectorBasis
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hinner : @inner ℝ (EuclideanSpace ℝ V) _ u u = (Fintype.card V : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [u, dotProduct]
  have hrepr :
      @inner ℝ (EuclideanSpace ℝ V) _ u u =
        @inner ℝ (EuclideanSpace ℝ V) _ (∑ i : V, b.repr u i • b i)
          (∑ j : V, b.repr u j • b j) := by
    rw [b.sum_repr u]
  rw [← hinner, hrepr, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · have hself : @inner ℝ (EuclideanSpace ℝ V) _ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    simp only [real_inner_smul_left, real_inner_smul_right, hself, mul_one]; ring
  · intro j _ hji
    simp only [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Spectral edge bound $2|E(G)| \le |V|\,\lambda_1(G)$ on any nonempty finite simple graph. -/
theorem two_mul_card_edgeFinset_le_card_mul_spectralRadius [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * G.spectralRadius := by
  let b := G.isHermitian_adjMatrix_real.eigenvectorBasis
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  calc 2 * (#G.edgeFinset : ℝ)
      = @inner ℝ (EuclideanSpace ℝ V) _ u (Matrix.toEuclideanLin (G.adjMatrix ℝ) u) :=
          (inner_allOnes_adjMatrix_eq_two_mul_card_edges G).symm
    _ = ∑ j : V, G.isHermitian_adjMatrix_real.eigenvalues j * (b.repr u j) ^ 2 :=
          inner_allOnes_adjMatrix_eq_sum_eigenvalues G
    _ ≤ ∑ j : V, G.spectralRadius * (b.repr u j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (eigenvalues_le_spectralRadius G j) (sq_nonneg _)
    _ = (Fintype.card V : ℝ) * G.spectralRadius := by
          rw [← Finset.mul_sum, sum_repr_allOnes_sq G, mul_comm]

private lemma spectralRadius_eq_of_isRegularOfDegree [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.spectralRadius = (d : ℝ) := by
  have hlower : (d : ℝ) ≤ G.spectralRadius := by
    have hle := two_mul_card_edgeFinset_le_card_mul_spectralRadius G
    have hsum : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
      have hdeg := G.sum_degrees_eq_twice_card_edges
      have hconst : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg.degree_eq]
      rw [hconst] at hdeg
      exact_mod_cast hdeg.symm
    rw [hsum] at hle
    exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr Fintype.card_pos)
  have hupper : G.spectralRadius ≤ (d : ℝ) := by
    let j₀ : V := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
      ⟨0, Fintype.card_pos⟩
    have hj₀ : G.isHermitian_adjMatrix_real.eigenvalues j₀ = G.spectralRadius := by
      rw [G.spectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjEigenvalues_def,
        Matrix.IsHermitian.eigenvalues]
      exact congrArg G.isHermitian_adjMatrix_real.eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm_apply_apply _)
    let w : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis j₀)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hnorm := G.isHermitian_adjMatrix_real.eigenvectorBasis.orthonormal.1 j₀
      have hw_zero : G.isHermitian_adjMatrix_real.eigenvectorBasis j₀ = 0 := by
        ext v; exact congrFun hw0 v
      rw [hw_zero, norm_zero] at hnorm
      norm_num at hnorm
    obtain ⟨v₀, _, hv₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun v ↦ |w v|) Finset.univ_nonempty
    have hv₀_pos : 0 < |w v₀| := by
      by_contra hle
      exact hw_ne (funext fun v ↦
        abs_nonpos_iff.mp ((hv₀_max v (Finset.mem_univ v)).trans (not_lt.mp hle)))
    have hmul :
        G.spectralRadius * w v₀ = ∑ v ∈ G.neighborFinset v₀, w v := by
      have hmv := congrFun (G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis j₀) v₀
      rw [hj₀] at hmv
      change ((G.adjMatrix ℝ) *ᵥ w) v₀ = G.spectralRadius * w v₀ at hmv
      have hrow : ((G.adjMatrix ℝ) *ᵥ w) v₀ = ∑ v ∈ G.neighborFinset v₀, w v := by
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, boole_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [mem_neighborFinset]
      rw [hrow] at hmv
      exact hmv.symm
    have habs_le : G.spectralRadius * |w v₀| ≤ (d : ℝ) * |w v₀| := by
      calc G.spectralRadius * |w v₀|
          ≤ |G.spectralRadius| * |w v₀| :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ = |G.spectralRadius * w v₀| := (abs_mul _ _).symm
        _ = |∑ v ∈ G.neighborFinset v₀, w v| := by rw [hmul]
        _ ≤ ∑ v ∈ G.neighborFinset v₀, |w v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ G.neighborFinset v₀, |w v₀| :=
              Finset.sum_le_sum fun v _ ↦ hv₀_max v (Finset.mem_univ v)
        _ = (d : ℝ) * |w v₀| := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg v₀, nsmul_eq_mul]
    exact le_of_mul_le_mul_right habs_le hv₀_pos
  linarith

/-- Equality holds in `two_mul_card_edgeFinset_le_card_mul_spectralRadius` if and only if
`G` is regular. -/
theorem two_mul_card_edgeFinset_eq_card_mul_spectralRadius_iff [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * G.spectralRadius ↔ G.IsRegular := by
  constructor
  · intro heq
    set b := G.isHermitian_adjMatrix_real.eigenvectorBasis
    set u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    have hsum_zero :
        ∑ j : V,
          (G.spectralRadius - G.isHermitian_adjMatrix_real.eigenvalues j) *
            (b.repr u j) ^ 2 = 0 := by
      have h1 := inner_allOnes_adjMatrix_eq_two_mul_card_edges G
      have h2 := inner_allOnes_adjMatrix_eq_sum_eigenvalues G
      have h3 := sum_repr_allOnes_sq G
      have hsub :
          ∑ j : V,
            (G.spectralRadius - G.isHermitian_adjMatrix_real.eigenvalues j) *
              (b.repr u j) ^ 2 =
          G.spectralRadius * ∑ j : V, (b.repr u j) ^ 2 -
            ∑ j : V, G.isHermitian_adjMatrix_real.eigenvalues j * (b.repr u j) ^ 2 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub, show ∑ j : V, (b.repr u j) ^ 2 = (Fintype.card V : ℝ) from h3,
        show ∑ j : V, G.isHermitian_adjMatrix_real.eigenvalues j * (b.repr u j) ^ 2 =
          2 * (#G.edgeFinset : ℝ) from h2.symm.trans h1, mul_comm, heq, sub_self]
    have hterm_zero :
        ∀ j : V,
          b.repr u j * G.isHermitian_adjMatrix_real.eigenvalues j =
            b.repr u j * G.spectralRadius := fun j ↦ by
      have hnn :
          ∀ i ∈ (Finset.univ : Finset V),
            0 ≤ (G.spectralRadius - G.isHermitian_adjMatrix_real.eigenvalues i) *
              (b.repr u i) ^ 2 := fun i _ ↦
        mul_nonneg (sub_nonneg.mpr (eigenvalues_le_spectralRadius G i)) (sq_nonneg _)
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero j
        (Finset.mem_univ j)) with hdiff | hsq
      · rw [sub_eq_zero.mp hdiff]
      · rw [sq_eq_zero_iff.mp hsq]; ring
    have hAu :
        Matrix.toEuclideanLin (G.adjMatrix ℝ) u = G.spectralRadius • u := by
      calc Matrix.toEuclideanLin (G.adjMatrix ℝ) u
          = Matrix.toEuclideanLin (G.adjMatrix ℝ) (∑ j : V, b.repr u j • b j) := by
            rw [b.sum_repr u]
        _ = ∑ j : V, b.repr u j • Matrix.toEuclideanLin (G.adjMatrix ℝ) (b j) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
        _ = ∑ j : V, (b.repr u j * G.spectralRadius) • b j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [toEuclideanLin_eigenvectorBasis G j, smul_smul, hterm_zero j]
        _ = G.spectralRadius • ∑ j : V, b.repr u j • b j := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
        _ = G.spectralRadius • u := by rw [b.sum_repr u]
    have hdeg_eq : ∀ v : V, (G.degree v : ℝ) = G.spectralRadius := fun v ↦ by
      have hv := congrFun (congrArg WithLp.ofLp hAu) v
      have hrow :
          WithLp.ofLp (Matrix.toEuclideanLin (G.adjMatrix ℝ) u) v = (G.degree v : ℝ) :=
        adjMatrix_mulVec_one_apply G v
      simpa [u, hrow] using hv
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (G.isRegular_iff).mpr ⟨G.degree v₀, fun v ↦
      Nat.cast_injective (R := ℝ) ((hdeg_eq v).trans (hdeg_eq v₀).symm)⟩
  · rintro ⟨d, hd⟩
    rw [spectralRadius_eq_of_isRegularOfDegree hd]
    have hdeg := G.sum_degrees_eq_twice_card_edges
    have hconst : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hd.degree_eq]
    rw [hconst] at hdeg
    exact_mod_cast hdeg.symm

/-- Spectral upper bound on the diminished Sombor index:
$DSO(G) \le \frac{|V|\,\lambda_1(G)}{2}\cdot\frac{\sqrt{\Delta^2 + \delta^2}}{\Delta + \delta}$. -/
theorem diminishedSomborIndex_le_spectral_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      ((Fintype.card V : ℝ) * G.spectralRadius / 2) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) := by
  have : Nonempty V := hconn.nonempty
  have h1 := diminishedSomborIndex_le_card_edges_mul_max_min G hconn hne
  have h2 := two_mul_card_edgeFinset_le_card_mul_spectralRadius G
  have hc :
      0 ≤ Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by positivity
  calc diminishedSomborIndex G
      ≤ (#G.edgeFinset : ℝ) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) := h1
    _ ≤ ((Fintype.card V : ℝ) * G.spectralRadius / 2) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hc

/-- Equality holds in `diminishedSomborIndex_le_spectral_bound` if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_spectral_bound_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      ((Fintype.card V : ℝ) * G.spectralRadius / 2) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) ↔
      G.IsRegular := by
  have : Nonempty V := hconn.nonempty
  have h1 := diminishedSomborIndex_le_card_edges_mul_max_min G hconn hne
  have h2 := two_mul_card_edgeFinset_le_card_mul_spectralRadius G
  have hδ : (0 : ℝ) < (G.minDegree : ℝ) :=
    Nat.cast_pos.mpr (one_le_minDegree_of_connected hconn hne)
  have hc_pos :
      0 < Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by positivity
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · have hmul :
        (#G.edgeFinset : ℝ) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) ≤
        ((Fintype.card V : ℝ) * G.spectralRadius / 2) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
    have hedge : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * G.spectralRadius / 2 :=
      mul_right_cancel₀ hc_pos.ne' (by linarith)
    exact (two_mul_card_edgeFinset_eq_card_mul_spectralRadius_iff G).mp (by linarith)
  · have hedge := (two_mul_card_edgeFinset_eq_card_mul_spectralRadius_iff G).mpr hreg
    rw [(diminishedSomborIndex_eq_card_edges_mul_max_min_iff G hconn hne).mpr (Or.inl hreg)]
    congr 1; linarith

end SpectralBounds

/-! ### 3. Pendant-Vertex Refinement and Structural Comparison -/

section PendantBounds

variable {V : Type*}

/-- The finset of pendant (degree-`1`) vertices of a finite simple graph `G`. -/
def pendantVertices [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v ↦ G.degree v = 1)

/-- Definitional unfolding of `pendantVertices`. -/
theorem pendantVertices_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantVertices G = Finset.univ.filter (fun v ↦ G.degree v = 1) :=
  rfl

/-- The number `p(G)` of pendant vertices of a finite simple graph `G`. -/
def pendantCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (pendantVertices G).card

/-- Definitional unfolding of `pendantCount`. -/
theorem pendantCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantCount G = (pendantVertices G).card :=
  rfl

/-- The minimum degree $\delta_1(G)$ among non-pendant vertices of a finite simple graph `G`
(defaulting to `0` via `Nat.sInf` when every vertex has degree `1`). -/
noncomputable def minNonPendantDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf (((Finset.univ.filter (fun v ↦ G.degree v ≠ 1)).image (fun v ↦ G.degree v) : Finset ℕ) :
    Set ℕ)

/-- Definitional unfolding of `minNonPendantDegree`. -/
theorem minNonPendantDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    minNonPendantDegree G =
      sInf (((Finset.univ.filter (fun v ↦ G.degree v ≠ 1)).image (fun v ↦ G.degree v) : Finset ℕ) :
        Set ℕ) :=
  rfl

private lemma pendantCount_eq_zero_of_edgeFinset_eq_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hemp : G.edgeFinset = ∅) :
    pendantCount G = 0 := by
  rw [pendantCount_def, pendantVertices_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hd1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp ((G.card_neighborFinset_eq_degree v).trans hd1 ▸
    Nat.zero_lt_one)
  have hadj : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)
  simp [hemp] at hadj

private lemma not_both_degree_one_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnp : ∃ v : V, G.degree v ≠ 1) {u v : V} (hadj : G.Adj u v)
    (hu : G.degree u = 1) (hv : G.degree v = 1) : False := by
  obtain ⟨w, hw⟩ := hnp
  have hreg : G.IsRegularOfDegree 1 := by
    have hne : G.edgeFinset.Nonempty := ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
    refine (forall_adj_degree_eq_iff_isRegularOfDegree hconn hne 1).mp fun a b hab ↦ ?_
    obtain ⟨walk⟩ := hconn a u
    have huniq : ∀ x y z : V, G.degree x = 1 → G.Adj x y → G.Adj x z → y = z := by
      intro x y z hx hxy hxz
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree x).trans hx)
      have hy : y = t := Finset.mem_singleton.mp (ht ▸ (G.mem_neighborFinset x y).mpr hxy)
      have hz : z = t := Finset.mem_singleton.mp (ht ▸ (G.mem_neighborFinset x z).mpr hxz)
      exact hy.trans hz.symm
    have hpair : ∀ {x y : V} (p : G.Walk x y), y = u → x = u ∨ x = v := by
      intro x y p
      induction p with
      | nil => exact fun h ↦ Or.inl h
      | @cons x y _ hxy _ ih =>
        intro h
        rcases ih h with hy | hy
        · rw [hy] at hxy; exact Or.inr (huniq u v x hu hadj hxy.symm).symm
        · rw [hy] at hxy; exact Or.inl (huniq v u x hv hadj.symm hxy.symm).symm
    rcases hpair walk rfl with ha_eq | ha_eq
    · rw [ha_eq] at hab ⊢; exact ⟨hu, (huniq u v b hu hadj hab) ▸ hv⟩
    · rw [ha_eq] at hab ⊢; exact ⟨hv, (huniq v u b hv hadj.symm hab) ▸ hu⟩
  exact hw (hreg w)

private lemma minNonPendantDegree_le_of_ne_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : G.degree v ≠ 1) :
    minNonPendantDegree G ≤ G.degree v := by
  rw [minNonPendantDegree_def]
  exact Nat.sInf_le (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))

private lemma two_le_minNonPendantDegree_of_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hnp : ∃ v : V, G.degree v ≠ 1) :
    2 ≤ minNonPendantDegree G := by
  obtain ⟨v₀, hv₀⟩ := hnp
  let S : Finset ℕ := (Finset.univ.filter (fun v ↦ G.degree v ≠ 1)).image (fun v ↦ G.degree v)
  have hS_ne : S.Nonempty :=
    ⟨G.degree v₀, Finset.mem_image.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩, rfl⟩⟩
  have hmem := Nat.sInf_mem (Finset.coe_nonempty.mpr hS_ne)
  rw [Finset.mem_coe, Finset.mem_image] at hmem
  obtain ⟨v, hv_filt, hv_eq⟩ := hmem
  have hv_ne1 : G.degree v ≠ 1 := (Finset.mem_filter.mp hv_filt).2
  have hv_ge1 : 1 ≤ G.degree v := one_le_degree_of_connected hconn hne v
  rw [minNonPendantDegree_def]
  change 2 ≤ sInf (S : Set ℕ)
  omega

private lemma minNonPendantDegree_le_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnp : ∃ v : V, G.degree v ≠ 1) :
    minNonPendantDegree G ≤ G.maxDegree := by
  obtain ⟨v, hv⟩ := hnp
  exact (minNonPendantDegree_le_of_ne_one hv).trans (G.degree_le_maxDegree v)

private lemma card_pendantEdges_eq_pendantCount [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnp : ∃ v : V, G.degree v ≠ 1) :
    let P : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
    (let _ := Classical.decPred P; (G.edgeFinset.filter P).card) = pendantCount G := by
  classical
  dsimp only
  let P : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
  have hdec : Classical.decPred P = (inferInstance : DecidablePred P) := Subsingleton.elim _ _
  rw [hdec, pendantCount_def, pendantVertices_def]
  symm
  refine Finset.card_bij
    (fun u hu ↦
      let h1 : (G.neighborFinset u).card = 1 :=
        (G.card_neighborFinset_eq_degree u).trans (Finset.mem_filter.mp hu).2
      s(u, (Finset.card_eq_one.mp h1).choose))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun e he ↦ ?_)
  · dsimp only
    set h1 : (G.neighborFinset u).card = 1 :=
      (G.card_neighborFinset_eq_degree u).trans (Finset.mem_filter.mp hu).2
    set c := (Finset.card_eq_one.mp h1).choose
    have hspec : G.neighborFinset u = {c} := (Finset.card_eq_one.mp h1).choose_spec
    have hmem : c ∈ G.neighborFinset u := by rw [hspec]; exact Finset.mem_singleton_self c
    exact Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset u c).mp hmem),
        Or.inl (Finset.mem_filter.mp hu).2⟩
  · dsimp only at heq
    set h1₁ : (G.neighborFinset u₁).card = 1 :=
      (G.card_neighborFinset_eq_degree u₁).trans (Finset.mem_filter.mp hu₁).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, hu₂_eq⟩
    · rfl
    · set c₁ := (Finset.card_eq_one.mp h1₁).choose
      have hspec : G.neighborFinset u₁ = {c₁} := (Finset.card_eq_one.mp h1₁).choose_spec
      have hmem : c₁ ∈ G.neighborFinset u₁ := by rw [hspec]; exact Finset.mem_singleton_self c₁
      have hadj : G.Adj u₁ u₂ := by rw [← hu₂_eq]; exact (G.mem_neighborFinset u₁ c₁).mp hmem
      exact False.elim (not_both_degree_one_of_adj hconn hnp hadj
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2)
  · obtain ⟨heG, hor⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk] at hor
      have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
      rcases hor with ha | hb
      · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, ?_⟩
        dsimp only
        set h1 : (G.neighborFinset a).card = 1 := (G.card_neighborFinset_eq_degree a).trans ha
        have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hadj
        rw [(Finset.card_eq_one.mp h1).choose_spec, Finset.mem_singleton] at hb_mem
        rw [hb_mem]
      · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, ?_⟩
        dsimp only
        set h1 : (G.neighborFinset b).card = 1 := (G.card_neighborFinset_eq_degree b).trans hb
        have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hadj.symm
        rw [(Finset.card_eq_one.mp h1).choose_spec, Finset.mem_singleton] at ha_mem
        rw [ha_mem, Sym2.eq_swap]

private lemma card_nonPendantEdges_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnp : ∃ v : V, G.degree v ≠ 1) :
    let P : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
    (let _ := Classical.decPred P; ((G.edgeFinset.filter (fun e ↦ ¬ P e)).card : ℝ)) =
      (#G.edgeFinset : ℝ) - (pendantCount G : ℝ) := by
  classical
  dsimp only
  let P : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
  have hdec2 : Classical.decPred P = (inferInstance : DecidablePred P) := Subsingleton.elim _ _
  have hsum := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := P)
  have hcard1 := card_pendantEdges_eq_pendantCount G hconn hnp
  dsimp only at hcard1
  rw [hdec2] at hcard1
  have hreal :
      ((G.edgeFinset.filter P).card : ℝ) + ((G.edgeFinset.filter fun e ↦ ¬ P e).card : ℝ) =
        (#G.edgeFinset : ℝ) := by exact_mod_cast hsum
  have hp : ((G.edgeFinset.filter P).card : ℝ) = (pendantCount G : ℝ) := by exact_mod_cast hcard1
  convert (show ((G.edgeFinset.filter fun e ↦ ¬ P e).card : ℝ) =
    (#G.edgeFinset : ℝ) - (pendantCount G : ℝ) by linarith)

private lemma pendantEdge_weight_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) (hor : G.degree u = 1 ∨ G.degree v = 1) :
    diminishedSomborWeight (G.degree u) (G.degree v) ≤
      diminishedSomborWeight G.maxDegree 1 := by
  have hΔ : (1 : ℝ) ≤ (G.maxDegree : ℝ) :=
    Nat.one_le_cast.mpr ((one_le_degree_of_adj hadj).trans (G.degree_le_maxDegree u))
  have hu₁ : (1 : ℝ) ≤ (G.degree u : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj hadj)
  have hu₂ : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree u)
  have hv₁ : (1 : ℝ) ≤ (G.degree v : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj hadj.symm)
  have hv₂ : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
  rcases hor with hu | hv
  · rw [hu, Nat.cast_one]; exact diminishedSomborWeight_le_of_mem_Icc zero_lt_one le_rfl hΔ hv₁ hv₂
  · rw [hv, Nat.cast_one]; exact diminishedSomborWeight_le_of_mem_Icc zero_lt_one hu₁ hu₂ le_rfl hΔ

private lemma pendantEdge_weight_eq_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnp : ∃ w : V, G.degree w ≠ 1) {u v : V} (hadj : G.Adj u v)
    (hor : G.degree u = 1 ∨ G.degree v = 1) :
    diminishedSomborWeight (G.degree u) (G.degree v) =
      diminishedSomborWeight G.maxDegree 1 ↔
      (G.degree u = 1 → G.degree v = G.maxDegree) ∧
        (G.degree v = 1 → G.degree u = G.maxDegree) := by
  have hne : G.edgeFinset.Nonempty := ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
  have hΔ_ne_one : G.maxDegree ≠ 1 := by
    intro h1
    obtain ⟨w, hw⟩ := hnp
    have hle := G.degree_le_maxDegree w
    have hge := one_le_degree_of_connected hconn hne w
    omega
  have hΔ : (1 : ℝ) ≤ (G.maxDegree : ℝ) :=
    Nat.one_le_cast.mpr ((one_le_degree_of_adj hadj).trans (G.degree_le_maxDegree u))
  have hu₁ : (1 : ℝ) ≤ (G.degree u : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj hadj)
  have hu₂ : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree u)
  have hv₁ : (1 : ℝ) ≤ (G.degree v : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj hadj.symm)
  have hv₂ : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
  rcases hor with hu | hv
  · have hv_ne1 : G.degree v ≠ 1 := fun hv1 ↦ not_both_degree_one_of_adj hconn hnp hadj hu hv1
    rw [hu, Nat.cast_one, diminishedSomborWeight_eq_iff_of_mem_Icc zero_lt_one le_rfl hΔ hv₁ hv₂]
    refine ⟨?_, fun h ↦ Or.inr ⟨rfl, congrArg Nat.cast (h.1 rfl)⟩⟩
    rintro (⟨h1Δ, _⟩ | ⟨_, hvΔ⟩)
    · have hΔ1 : (G.maxDegree : ℝ) = (1 : ℕ) := by simpa using h1Δ.symm
      exact False.elim (hΔ_ne_one (Nat.cast_injective (R := ℝ) hΔ1))
    · exact ⟨fun _ ↦ Nat.cast_injective hvΔ, fun hv1 ↦ False.elim (hv_ne1 hv1)⟩
  · have hu_ne1 : G.degree u ≠ 1 := fun hu1 ↦ not_both_degree_one_of_adj hconn hnp hadj hu1 hv
    rw [hv, Nat.cast_one, diminishedSomborWeight_eq_iff_of_mem_Icc zero_lt_one hu₁ hu₂ le_rfl hΔ]
    refine ⟨?_, fun h ↦ Or.inl ⟨congrArg Nat.cast (h.2 rfl), rfl⟩⟩
    rintro (⟨huΔ, _⟩ | ⟨_, h1Δ⟩)
    · exact ⟨fun hu1 ↦ False.elim (hu_ne1 hu1), fun _ ↦ Nat.cast_injective huΔ⟩
    · have hΔ1 : (G.maxDegree : ℝ) = (1 : ℕ) := by simpa using h1Δ.symm
      exact False.elim (hΔ_ne_one (Nat.cast_injective (R := ℝ) hΔ1))

private lemma nonPendantEdge_weight_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) (hnp : ∃ w : V, G.degree w ≠ 1)
    {u v : V} (hu : G.degree u ≠ 1) (hv : G.degree v ≠ 1) :
    diminishedSomborWeight (G.degree u) (G.degree v) ≤
      diminishedSomborWeight G.maxDegree (minNonPendantDegree G) := by
  have hδ₁_pos : (0 : ℝ) < (minNonPendantDegree G : ℝ) :=
    Nat.cast_pos.mpr (by have := two_le_minNonPendantDegree_of_connected hconn hne hnp; omega)
  exact diminishedSomborWeight_le_of_mem_Icc hδ₁_pos
    (Nat.cast_le.mpr (minNonPendantDegree_le_of_ne_one hu))
    (Nat.cast_le.mpr (G.degree_le_maxDegree u))
    (Nat.cast_le.mpr (minNonPendantDegree_le_of_ne_one hv))
    (Nat.cast_le.mpr (G.degree_le_maxDegree v))

private lemma nonPendantEdge_weight_eq_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) (hnp : ∃ w : V, G.degree w ≠ 1)
    {u v : V} (hu : G.degree u ≠ 1) (hv : G.degree v ≠ 1) :
    diminishedSomborWeight (G.degree u) (G.degree v) =
      diminishedSomborWeight G.maxDegree (minNonPendantDegree G) ↔
      (G.degree u = G.maxDegree ∧ G.degree v = minNonPendantDegree G) ∨
        (G.degree u = minNonPendantDegree G ∧ G.degree v = G.maxDegree) := by
  have hδ₁_pos : (0 : ℝ) < (minNonPendantDegree G : ℝ) :=
    Nat.cast_pos.mpr (by have := two_le_minNonPendantDegree_of_connected hconn hne hnp; omega)
  rw [diminishedSomborWeight_eq_iff_of_mem_Icc hδ₁_pos
    (Nat.cast_le.mpr (minNonPendantDegree_le_of_ne_one hu))
    (Nat.cast_le.mpr (G.degree_le_maxDegree u))
    (Nat.cast_le.mpr (minNonPendantDegree_le_of_ne_one hv))
    (Nat.cast_le.mpr (G.degree_le_maxDegree v))]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
    · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨congrArg Nat.cast h1, congrArg Nat.cast h2⟩
    · exact Or.inr ⟨congrArg Nat.cast h1, congrArg Nat.cast h2⟩

/-- Pendant-vertex upper bound on the diminished Sombor index for a connected finite simple graph
with at least one non-pendant vertex:
$DSO(G) \le p\,\frac{\sqrt{\Delta^2 + 1}}{\Delta + 1} +
(m - p)\,\frac{\sqrt{\Delta^2 + \delta_1^2}}{\Delta + \delta_1}$. -/
theorem diminishedSomborIndex_le_pendant_bound [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnp : ∃ v : V, G.degree v ≠ 1) :
    diminishedSomborIndex G ≤
      (pendantCount G : ℝ) * (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
        (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) := by
  classical
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | hne
  · rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hemp,
      pendantCount_eq_zero_of_edgeFinset_eq_empty hemp]; simp
  · let w : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ diminishedSomborWeight (G.degree u) (G.degree v),
        fun _ _ ↦ diminishedSomborWeight_comm _ _⟩
    let P : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
    let E₁ := G.edgeFinset.filter P
    let E₂ := G.edgeFinset.filter (fun e ↦ ¬ P e)
    have hsplit : diminishedSomborIndex G = (∑ e ∈ E₁, w e) + (∑ e ∈ E₂, w e) := by
      rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
      exact (Finset.sum_filter_add_sum_filter_not G.edgeFinset P w).symm
    have hsum₁ :
        ∑ e ∈ E₁, w e ≤
          (pendantCount G : ℝ) *
            (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) := by
      calc ∑ e ∈ E₁, w e
          ≤ ∑ _e ∈ E₁, diminishedSomborWeight G.maxDegree 1 :=
              Finset.sum_le_sum fun e he ↦ by
                obtain ⟨heG, hPe⟩ := Finset.mem_filter.mp he
                induction e using Sym2.ind with
                | _ u v => exact pendantEdge_weight_le (G.mem_edgeFinset.mp heG) hPe
        _ = (E₁.card : ℝ) * diminishedSomborWeight G.maxDegree 1 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (pendantCount G : ℝ) *
              (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) := by
              have hcard := card_pendantEdges_eq_pendantCount G hconn hnp
              dsimp only at hcard
              have hdec : Classical.decPred P = (inferInstance : DecidablePred P) :=
                Subsingleton.elim _ _
              rw [hdec] at hcard
              have hcard₁ : (E₁.card : ℝ) = (pendantCount G : ℝ) := by exact_mod_cast hcard
              rw [hcard₁, diminishedSomborWeight_def]; norm_num
    have hsum₂ :
        ∑ e ∈ E₂, w e ≤
          ((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
            (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
              ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ))) := by
      calc ∑ e ∈ E₂, w e
          ≤ ∑ _e ∈ E₂, diminishedSomborWeight G.maxDegree (minNonPendantDegree G) :=
              Finset.sum_le_sum fun e he ↦ by
                obtain ⟨_, hnPe⟩ := Finset.mem_filter.mp he
                induction e using Sym2.ind with
                | _ u v =>
                  simp only [P, Sym2.lift_mk, not_or] at hnPe
                  exact nonPendantEdge_weight_le hconn hne hnp hnPe.1 hnPe.2
        _ = (E₂.card : ℝ) * diminishedSomborWeight G.maxDegree (minNonPendantDegree G) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
              (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
                ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ))) := by
              have hcard := card_nonPendantEdges_eq G hconn hnp
              dsimp only at hcard
              have hdec : Classical.decPred P = (inferInstance : DecidablePred P) :=
                Subsingleton.elim _ _
              rw [hdec] at hcard
              rw [hcard, diminishedSomborWeight_def]
    linarith

/-- Equality characterization for `diminishedSomborIndex_le_pendant_bound`: equality holds if and
only if every edge incident to a pendant vertex has its other endpoint of degree `G.maxDegree`,
and every edge between two non-pendant vertices joins a vertex of degree `G.maxDegree` to a
vertex of degree `minNonPendantDegree G`. -/
theorem diminishedSomborIndex_eq_pendant_bound_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hnp : ∃ v : V, G.degree v ≠ 1) :
    diminishedSomborIndex G =
      (pendantCount G : ℝ) * (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
        (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) ↔
      (∀ u v, G.Adj u v → G.degree u = 1 → G.degree v = G.maxDegree) ∧
        (∀ u v, G.Adj u v → G.degree u ≠ 1 → G.degree v ≠ 1 →
          (G.degree u = G.maxDegree ∧ G.degree v = minNonPendantDegree G) ∨
            (G.degree u = minNonPendantDegree G ∧ G.degree v = G.maxDegree)) := by
  classical
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | hne
  · have hnadj : ∀ u v, ¬ G.Adj u v := fun u v hadj ↦ by
      have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      simp [hemp] at hmem
    rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hemp,
      pendantCount_eq_zero_of_edgeFinset_eq_empty hemp]
    simp only [Finset.sum_empty, Finset.card_empty, CharP.cast_eq_zero, zero_mul, sub_self,
      add_zero, true_iff]
    exact ⟨fun u v h ↦ False.elim (hnadj u v h), fun u v h ↦ False.elim (hnadj u v h)⟩
  · let w : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ diminishedSomborWeight (G.degree u) (G.degree v),
        fun _ _ ↦ diminishedSomborWeight_comm _ _⟩
    let P : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
    let E₁ := G.edgeFinset.filter P
    let E₂ := G.edgeFinset.filter (fun e ↦ ¬ P e)
    let c₁ : ℝ := diminishedSomborWeight G.maxDegree 1
    let c₂ : ℝ := diminishedSomborWeight G.maxDegree (minNonPendantDegree G)
    have hsplit : diminishedSomborIndex G = (∑ e ∈ E₁, w e) + (∑ e ∈ E₂, w e) := by
      rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
      exact (Finset.sum_filter_add_sum_filter_not G.edgeFinset P w).symm
    have hterm₁ : ∀ e ∈ E₁, w e ≤ c₁ := fun e he ↦ by
      obtain ⟨heG, hPe⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v => exact pendantEdge_weight_le (G.mem_edgeFinset.mp heG) hPe
    have hterm₂ : ∀ e ∈ E₂, w e ≤ c₂ := fun e he ↦ by
      obtain ⟨_, hnPe⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [P, Sym2.lift_mk, not_or] at hnPe
        exact nonPendantEdge_weight_le hconn hne hnp hnPe.1 hnPe.2
    have hB₁ :
        ∑ _e ∈ E₁, c₁ =
          (pendantCount G : ℝ) *
            (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) := by
      have hcard := card_pendantEdges_eq_pendantCount G hconn hnp
      dsimp only at hcard
      have hdec : Classical.decPred P = (inferInstance : DecidablePred P) := Subsingleton.elim _ _
      rw [hdec] at hcard
      have hcard₁ : (E₁.card : ℝ) = (pendantCount G : ℝ) := by exact_mod_cast hcard
      rw [Finset.sum_const, nsmul_eq_mul, hcard₁]; simp [c₁, diminishedSomborWeight_def]
    have hB₂ :
        ∑ _e ∈ E₂, c₂ =
          ((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
            (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
              ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ))) := by
      have hcard := card_nonPendantEdges_eq G hconn hnp
      dsimp only at hcard
      have hdec : Classical.decPred P = (inferInstance : DecidablePred P) := Subsingleton.elim _ _
      rw [hdec] at hcard
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; simp [c₂, diminishedSomborWeight_def]
    have hle₁ : ∑ e ∈ E₁, w e ≤ ∑ _e ∈ E₁, c₁ := Finset.sum_le_sum hterm₁
    have hle₂ : ∑ e ∈ E₂, w e ≤ ∑ _e ∈ E₂, c₂ := Finset.sum_le_sum hterm₂
    have hsum_iff :
        diminishedSomborIndex G =
          (pendantCount G : ℝ) *
            (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
            (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
              (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
                ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) ↔
        (∀ e ∈ E₁, w e = c₁) ∧ (∀ e ∈ E₂, w e = c₂) := by
      rw [hsplit, ← hB₁, ← hB₂, ← Finset.sum_eq_sum_iff_of_le hterm₁,
        ← Finset.sum_eq_sum_iff_of_le hterm₂]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
    rw [hsum_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun u v hadj hu1 ↦ ?_, fun u v hadj hu_ne1 hv_ne1 ↦ ?_⟩
      · have heq := h₁ s(u, v) (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, Or.inl hu1⟩)
        simp only [w, Sym2.lift_mk, c₁] at heq
        exact ((pendantEdge_weight_eq_iff hconn hnp hadj (Or.inl hu1)).mp heq).1 hu1
      · have he : s(u, v) ∈ E₂ :=
          Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, by simp [P, hu_ne1, hv_ne1]⟩
        have heq := h₂ s(u, v) he
        simp only [w, Sym2.lift_mk, c₂] at heq
        exact (nonPendantEdge_weight_eq_iff hconn hne hnp hu_ne1 hv_ne1).mp heq
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · obtain ⟨heG, hPe⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [w, Sym2.lift_mk, c₁]
          have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
          rw [pendantEdge_weight_eq_iff hconn hnp hadj hPe]
          exact ⟨fun hu1 ↦ h₁ u v hadj hu1, fun hv1 ↦ h₁ v u hadj.symm hv1⟩
      · obtain ⟨heG, hnPe⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [P, Sym2.lift_mk, not_or] at hnPe
          simp only [w, Sym2.lift_mk, c₂]
          rw [nonPendantEdge_weight_eq_iff hconn hne hnp hnPe.1 hnPe.2]
          exact h₂ u v (G.mem_edgeFinset.mp heG) hnPe.1 hnPe.2

/-- Any connected finite simple graph possessing a non-pendant vertex and at least one edge has
order at least `3`. -/
theorem three_le_card_of_pendant_and_nonPendant [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hnp : ∃ v : V, G.degree v ≠ 1) :
    3 ≤ Fintype.card V := by
  obtain ⟨w, hw⟩ := hnp
  have hw_ge1 : 1 ≤ G.degree w := one_le_degree_of_connected hconn hne w
  have hw_ge2 : 2 ≤ G.degree w := by omega
  have hle_pred : G.degree w ≤ Fintype.card V - 1 := Nat.le_pred_of_lt (G.degree_lt_card_verts w)
  omega

/-- On a connected finite simple graph with at least one edge and at least one non-pendant vertex,
the minimum non-pendant degree satisfies `2 ≤ minNonPendantDegree G`. -/
theorem two_le_minNonPendantDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) (hnp : ∃ v : V, G.degree v ≠ 1) :
    2 ≤ minNonPendantDegree G :=
  two_le_minNonPendantDegree_of_connected hconn hne hnp

/-- On a connected finite simple graph with at least one non-pendant vertex, the number of pendant
vertices does not exceed the number of edges (`pendantCount G ≤ #G.edgeFinset`). -/
theorem pendantCount_le_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnp : ∃ v : V, G.degree v ≠ 1) :
    pendantCount G ≤ #G.edgeFinset := by
  classical
  have hcard := card_pendantEdges_eq_pendantCount G hconn hnp
  dsimp only at hcard
  let P : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v ↦ G.degree u = 1 ∨ G.degree v = 1, fun _ _ ↦ propext or_comm⟩
  have hdec : Classical.decPred P = (inferInstance : DecidablePred P) := Subsingleton.elim _ _
  rw [hdec] at hcard
  rw [← hcard]
  exact Finset.card_filter_le _ _

/-- On a connected finite simple graph with at least one edge and at least one pendant vertex,
the minimum degree equals `1`. -/
theorem minDegree_eq_one_of_pendantVertices_nonempty [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hp : (pendantVertices G).Nonempty) :
    G.minDegree = 1 := by
  obtain ⟨u, hu⟩ := hp
  have hu1 : G.degree u = 1 := (Finset.mem_filter.mp hu).2
  have hge1 : 1 ≤ G.minDegree := one_le_minDegree_of_connected hconn hne
  have hle1 : G.minDegree ≤ 1 := (G.minDegree_le_degree u).trans_eq hu1
  omega

private lemma weight_max_minNonPendant_lt_weight_max_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hnp : ∃ v : V, G.degree v ≠ 1) :
    Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
        ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)) <
      Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1) := by
  have hδ₁_ge2 : 2 ≤ minNonPendantDegree G := two_le_minNonPendantDegree G hconn hne hnp
  have hδ₁_le_Δ : minNonPendantDegree G ≤ G.maxDegree := minNonPendantDegree_le_maxDegree hnp
  have hδ₁_pos : (0 : ℝ) < (minNonPendantDegree G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ₁_gt1 : (1 : ℝ) < (minNonPendantDegree G : ℝ) := by
    exact_mod_cast (by omega : 1 < minNonPendantDegree G)
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict := sqrt_one_add_sq_div_one_add_lt
    ((one_le_div hδ₁_pos).mpr (Nat.cast_le.mpr hδ₁_le_Δ))
    (div_lt_div_of_pos_left hΔ_pos zero_lt_one hδ₁_gt1)
  have hleft :
      Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)) =
        Real.sqrt (1 + ((G.maxDegree : ℝ) / (minNonPendantDegree G : ℝ)) ^ 2) /
          (1 + (G.maxDegree : ℝ) / (minNonPendantDegree G : ℝ)) := by
    rw [← diminishedSomborWeight_def, diminishedSomborWeight_eq_div_ratio hδ₁_pos]
  have hright :
      Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1) =
        Real.sqrt (1 + ((G.maxDegree : ℝ) / 1) ^ 2) / (1 + (G.maxDegree : ℝ) / 1) := by
    have h1 : Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1) =
        diminishedSomborWeight (G.maxDegree : ℝ) 1 := by rw [diminishedSomborWeight_def]; ring_nf
    rw [h1, diminishedSomborWeight_eq_div_ratio zero_lt_one]
  linarith

/-- Sharpness comparison showing that the pendant-vertex upper bound of
`diminishedSomborIndex_le_pendant_bound` is always at most
$|E(G)|\,\frac{\sqrt{\Delta^2 + 1}}{\Delta + 1}$. -/
theorem pendant_bound_le_card_edges_mul_max_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hnp : ∃ v : V, G.degree v ≠ 1) :
    (pendantCount G : ℝ) * (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
        (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) ≤
      (#G.edgeFinset : ℝ) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) := by
  have hp_le : (pendantCount G : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (pendantCount_le_card_edgeFinset G hconn hnp)
  have hlt := weight_max_minNonPendant_lt_weight_max_one G hconn hne hnp
  nlinarith

/-- Equality holds in `pendant_bound_le_card_edges_mul_max_one` if and only if
`pendantCount G = #G.edgeFinset` (every edge is incident to a pendant vertex). -/
theorem pendant_bound_eq_card_edges_mul_max_one_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hnp : ∃ v : V, G.degree v ≠ 1) :
    (pendantCount G : ℝ) * (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
        (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) =
      (#G.edgeFinset : ℝ) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) ↔
      pendantCount G = #G.edgeFinset := by
  have hp_le : (pendantCount G : ℝ) ≤ (#G.edgeFinset : ℝ) :=
    Nat.cast_le.mpr (pendantCount_le_card_edgeFinset G hconn hnp)
  have hlt := weight_max_minNonPendant_lt_weight_max_one G hconn hne hnp
  have hdiff_pos :
      0 < Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1) -
        Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)) := by linarith
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hprod :
        ((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1) -
            Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
              ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ))) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hzero | hpos
    · exact Nat.cast_injective (by linarith : (pendantCount G : ℝ) = (#G.edgeFinset : ℝ))
    · exact False.elim (hdiff_pos.ne' hpos)
  · rw [show (pendantCount G : ℝ) = (#G.edgeFinset : ℝ) from congrArg Nat.cast heq]; ring

/-- On a connected finite simple graph possessing both a pendant vertex and a non-pendant vertex,
the pendant-vertex bound improves upon the $(\Delta, \delta)$ bound of
`diminishedSomborIndex_le_card_edges_mul_max_min`. -/
theorem pendant_bound_le_card_edges_mul_max_min [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hp : (pendantVertices G).Nonempty) (hnp : ∃ v : V, G.degree v ≠ 1) :
    (pendantCount G : ℝ) * (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
        (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) ≤
      (#G.edgeFinset : ℝ) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) := by
  rw [minDegree_eq_one_of_pendantVertices_nonempty G hconn hne hp, Nat.cast_one, one_pow]
  exact pendant_bound_le_card_edges_mul_max_one G hconn hne hnp

/-- Equality holds in `pendant_bound_le_card_edges_mul_max_min` if and only if
`pendantCount G = #G.edgeFinset`. -/
theorem pendant_bound_eq_card_edges_mul_max_min_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    (hp : (pendantVertices G).Nonempty) (hnp : ∃ v : V, G.degree v ≠ 1) :
    (pendantCount G : ℝ) * (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + 1) / ((G.maxDegree : ℝ) + 1)) +
        (((#G.edgeFinset : ℝ) - (pendantCount G : ℝ)) *
          (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (minNonPendantDegree G : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) + (minNonPendantDegree G : ℝ)))) =
      (#G.edgeFinset : ℝ) *
        (Real.sqrt ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) ↔
      pendantCount G = #G.edgeFinset := by
  rw [minDegree_eq_one_of_pendantVertices_nonempty G hconn hne hp, Nat.cast_one, one_pow]
  exact pendant_bound_eq_card_edges_mul_max_one_iff G hconn hne hnp

end PendantBounds

end Papers.arxiv_2607_20562
