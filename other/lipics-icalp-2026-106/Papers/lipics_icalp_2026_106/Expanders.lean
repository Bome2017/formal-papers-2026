module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_icalp_2026_106.Basic
public import Papers.lipics_icalp_2026_106.Framework
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Lower Bounds for Expander Graphs (Section 6.3)

This module instantiates the general lower-bound framework (`Framework.lean`) together with
`CslibFrontier`'s expander mixing lemma (`Cslib.RotationMap.abs_card_interedges_sub_le_mul_sqrt`)
to prove the expander spiky-rank lower bounds of Section 6.3:

- **Maximal induced matching (`exists_perm_submatrix_of_regular`)**: Deleting at most half the
  edges of a `d`-regular graph leaves a `D × D` permutation submatrix with `D ≥ N / (4 d)`.
- **Theorem 10 (`spikyRank_adjMatrix_ge_of_rotationMap`,
  `spikyRank_adjMatrix_ge_of_spectralExpander`)**: For any `(N, d, μ)`-spectral expander `G`,
  `spr(M_G) ≥ min(d / (4 μ), (1/3) log₂(N μ / (8 d²)))`.
- **Corollary 40**:
  - Ramanujan specialization (`spikyRank_adjMatrix_ge_of_ramanujan`,
    `spikyRank_adjMatrix_ge_log_of_ramanujan`): `spr(M_G) ≥ (1 / 12) log₂ N` for `d`-regular
    spectral Ramanujan graphs with `(log₂ N)² ≤ d ≤ N^(1/4)`.
  - Unconditional explicit expander family (`vandermondeCayleyGraph`,
    `exists_explicit_expander_spikyRank_ge_log`): an explicit family of simple Cayley graphs on
    `𝔽_p^m` (`N = p^m → ∞`) with `spr(M_G) ≥ (1 / 24) log₂ N`.
- **Theorem 41 (`spikyRank_adjMatrix_ge_of_vertexExpander`,
  `spikyRank_adjMatrix_ge_min_deg_log_of_vertexExpander`)**: Vertex expanders with
  `|N_G(S)| ≥ (d - c)|S|` for all `|S| ≤ N^δ` satisfy
  `spr(M_G) ≥ min(d / (4(c + 1)), (1/3) log₂(N^δ / (16 d)))`.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix SimpleGraph
open scoped BigOperators Matrix

section RegularMatching

/-- **Greedy / Maximal Induced Matching Lemma**: For any `d`-regular simple graph `G` (`d ≥ 1`)
on `N` vertices, if `M'` is obtained from `G.adjMatrix ℝ` by zeroing at most half of its nonzero
entries, then `M'` contains a `D × D` generalized permutation submatrix with `D ≥ N / (4 d)`. -/
theorem exists_perm_submatrix_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (M' : Matrix V V ℝ)
    (hM'_sub : ∀ u v, M' u v = G.adjMatrix ℝ u v ∨ M' u v = 0)
    (hM'_diff : (sparsity (G.adjMatrix ℝ - M') : ℝ) ≤
      (1 / 2 : ℝ) * (sparsity (G.adjMatrix ℝ) : ℝ)) :
    ∃ (S T : Finset V) (π : S ≃ T),
      (Fintype.card V : ℝ) / (4 * (d : ℝ)) ≤ (S.card : ℝ) ∧
      ∀ x y : S, M' x.1 (π y).1 ≠ 0 ↔ x = y := by
  classical
  set M := G.adjMatrix ℝ
  have hM_spar : sparsity M = d * Fintype.card V := by
    rw [sparsity_eq_sum]
    have hrow : ∀ u : V, (Finset.univ.filter fun v : V => M u v ≠ 0).card = d := by
      intro u
      have heq : (Finset.univ.filter fun v : V => M u v ≠ 0) = G.neighborFinset u := by
        ext v; simp [M, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    simp [hrow, mul_comm]
  let E' : Finset (V × V) := Finset.univ.filter fun p => M' p.1 p.2 ≠ 0
  have hE'_card : d * Fintype.card V ≤ 2 * E'.card := by
    have hsub : (Finset.univ.filter fun p : V × V => M p.1 p.2 ≠ 0) ⊆
        (Finset.univ.filter fun p => (M - M') p.1 p.2 ≠ 0) ∪ E' := by
      intro p hp
      have hne := (Finset.mem_filter.mp hp).2
      by_cases h0 : M' p.1 p.2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h0, hne]⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have hsum : d * Fintype.card V ≤ sparsity (M - M') + E'.card := by
      rw [← hM_spar, sparsity_eq_card_filter, sparsity_eq_card_filter]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdiff : 2 * sparsity (M - M') ≤ d * Fintype.card V := by
      have hr : ((2 * sparsity (M - M') : ℕ) : ℝ) ≤ ((d * Fintype.card V : ℕ) : ℝ) := by
        rw [hM_spar] at hM'_diff
        push_cast at hM'_diff ⊢
        linarith
      exact_mod_cast hr
    omega
  let valid : Finset (V × V) → Prop := fun L =>
    L ⊆ E' ∧ ∀ p ∈ L, ∀ q ∈ L, M' p.1 q.2 ≠ 0 ↔ p = q
  let F : Finset (Finset (V × V)) := E'.powerset.filter valid
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E',
    Finset.empty_subset E', fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨L, hLF, hLmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hLval : valid L := (Finset.mem_filter.mp hLF).2
  have hcover : E' ⊆ L.biUnion fun ab =>
      (E'.filter fun p => M' p.1 ab.2 ≠ 0) ∪ (E'.filter fun p => M' ab.1 p.2 ≠ 0) := by
    intro p hp
    by_cases hcon : ∃ ab ∈ L, M' p.1 ab.2 ≠ 0 ∨ M' ab.1 p.2 ≠ 0
    · rcases hcon with ⟨ab, hab, h1 | h2⟩
      · exact Finset.mem_biUnion.mpr
          ⟨ab, hab, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)⟩
      · exact Finset.mem_biUnion.mpr
          ⟨ab, hab, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)⟩
    · exfalso
      push Not at hcon
      have hp_not_L : p ∉ L := fun hpL =>
        (Finset.mem_filter.mp hp).2 (hcon p hpL).1
      have hL'val : valid (insert p L) := by
        refine ⟨Finset.insert_subset hp hLval.1, fun q hq r hr => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqL <;>
        rcases Finset.mem_insert.mp hr with rfl | hrL
        · simp [(Finset.mem_filter.mp hp).2]
        · constructor
          · intro hne; exact absurd (hcon r hrL).1 hne
          · intro heq; exact absurd (heq ▸ hrL) hp_not_L
        · constructor
          · intro hne; exact absurd (hcon q hqL).2 hne
          · intro heq; exact absurd (heq.symm ▸ hqL) hp_not_L
        · exact hLval.2 q hqL r hrL
      have hmemF : insert p L ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hL'val.1, hL'val⟩
      have hle := hLmax (insert p L) hmemF
      rw [Finset.card_insert_of_notMem hp_not_L] at hle
      omega
  have hM'_adj : ∀ u v, M' u v ≠ 0 → G.Adj u v := by
    intro u v hne
    rcases hM'_sub u v with h | h
    · by_contra hna
      rw [h] at hne
      simp only [M, SimpleGraph.adjMatrix_apply, hna, ↓reduceIte] at hne
      exact hne rfl
    · exact absurd h hne
  have hblock_le : ∀ ab : V × V,
      ((E'.filter fun p => M' p.1 ab.2 ≠ 0) ∪ (E'.filter fun p => M' ab.1 p.2 ≠ 0)).card ≤
        2 * (d * d) := by
    intro ab
    have h1 : (E'.filter fun p => M' p.1 ab.2 ≠ 0).card ≤ d * d := by
      have hsub : (E'.filter fun p => M' p.1 ab.2 ≠ 0) ⊆
          (G.neighborFinset ab.2).biUnion fun u => (G.neighborFinset u).image fun v => (u, v) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have h1 : G.Adj ab.2 p.1 := (hM'_adj p.1 ab.2 hp'.2).symm
        have h2 : G.Adj p.1 p.2 := hM'_adj p.1 p.2 (Finset.mem_filter.mp hp'.1).2
        exact Finset.mem_biUnion.mpr ⟨p.1, (G.mem_neighborFinset ab.2 p.1).mpr h1,
          Finset.mem_image.mpr ⟨p.2, (G.mem_neighborFinset p.1 p.2).mpr h2, rfl⟩⟩
      calc (E'.filter fun p => M' p.1 ab.2 ≠ 0).card
          ≤ ((G.neighborFinset ab.2).biUnion fun u =>
              (G.neighborFinset u).image fun v => (u, v)).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ G.neighborFinset ab.2, ((G.neighborFinset u).image fun v => (u, v)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u ∈ G.neighborFinset ab.2, (G.neighborFinset u).card :=
            Finset.sum_le_sum fun u _ => Finset.card_image_le
        _ = ∑ _u ∈ G.neighborFinset ab.2, d := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
        _ = d * d := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
              hreg ab.2]
    have h2 : (E'.filter fun p => M' ab.1 p.2 ≠ 0).card ≤ d * d := by
      have hsub : (E'.filter fun p => M' ab.1 p.2 ≠ 0) ⊆
          (G.neighborFinset ab.1).biUnion fun v => (G.neighborFinset v).image fun u => (u, v) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have h1 : G.Adj ab.1 p.2 := hM'_adj ab.1 p.2 hp'.2
        have h2 : G.Adj p.2 p.1 := (hM'_adj p.1 p.2 (Finset.mem_filter.mp hp'.1).2).symm
        exact Finset.mem_biUnion.mpr ⟨p.2, (G.mem_neighborFinset ab.1 p.2).mpr h1,
          Finset.mem_image.mpr ⟨p.1, (G.mem_neighborFinset p.2 p.1).mpr h2, rfl⟩⟩
      calc (E'.filter fun p => M' ab.1 p.2 ≠ 0).card
          ≤ ((G.neighborFinset ab.1).biUnion fun v =>
              (G.neighborFinset v).image fun u => (u, v)).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ G.neighborFinset ab.1, ((G.neighborFinset v).image fun u => (u, v)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ v ∈ G.neighborFinset ab.1, (G.neighborFinset v).card :=
            Finset.sum_le_sum fun v _ => Finset.card_image_le
        _ = ∑ _v ∈ G.neighborFinset ab.1, d := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
        _ = d * d := by
            rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
              hreg ab.1]
    calc ((E'.filter fun p => M' p.1 ab.2 ≠ 0) ∪ (E'.filter fun p => M' ab.1 p.2 ≠ 0)).card
        ≤ (E'.filter fun p => M' p.1 ab.2 ≠ 0).card + (E'.filter fun p => M' ab.1 p.2 ≠ 0).card :=
          Finset.card_union_le _ _
      _ ≤ d * d + d * d := Nat.add_le_add h1 h2
      _ = 2 * (d * d) := by ring
  have hE'_le : E'.card ≤ L.card * (2 * (d * d)) := by
    calc E'.card
        ≤ (L.biUnion fun ab => (E'.filter fun p => M' p.1 ab.2 ≠ 0) ∪
            (E'.filter fun p => M' ab.1 p.2 ≠ 0)).card := Finset.card_le_card hcover
      _ ≤ ∑ ab ∈ L, ((E'.filter fun p => M' p.1 ab.2 ≠ 0) ∪
            (E'.filter fun p => M' ab.1 p.2 ≠ 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ L, (2 * (d * d)) := Finset.sum_le_sum fun ab _ => hblock_le ab
      _ = L.card * (2 * (d * d)) := by simp
  have hL_ge : Fintype.card V ≤ 4 * d * L.card := by
    have hmul : d * Fintype.card V ≤ d * (4 * d * L.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  let S : Finset V := L.image Prod.fst
  let T : Finset V := L.image Prod.snd
  have hfst_inj : Set.InjOn Prod.fst (L : Set (V × V)) := by
    intro p hp q hq hEq
    have hne : M' p.1 q.2 ≠ 0 := by
      rw [hEq]; exact (hLval.2 q hq q hq).mpr rfl
    exact (hLval.2 p hp q hq).mp hne
  have hsnd_inj : Set.InjOn Prod.snd (L : Set (V × V)) := by
    intro p hp q hq hEq
    have hne : M' p.1 q.2 ≠ 0 := by
      rw [← hEq]; exact (hLval.2 p hp p hp).mpr rfl
    exact (hLval.2 p hp q hq).mp hne
  have hScard : S.card = L.card := Finset.card_image_of_injOn hfst_inj
  have hpair_S : ∀ x : S, ∃ p ∈ L, p.1 = x.1 := fun x => Finset.mem_image.mp x.2
  have hpair_T : ∀ y : T, ∃ p ∈ L, p.2 = y.1 := fun y => Finset.mem_image.mp y.2
  choose pS hpSL hpS1 using hpair_S
  choose pT hpTL hpT2 using hpair_T
  let π : S ≃ T :=
    { toFun := fun x => ⟨(pS x).2, Finset.mem_image_of_mem Prod.snd (hpSL x)⟩
      invFun := fun y => ⟨(pT y).1, Finset.mem_image_of_mem Prod.fst (hpTL y)⟩
      left_inv := fun x => by
        refine Subtype.ext ?_
        dsimp only
        have hEq : pT ⟨(pS x).2, Finset.mem_image_of_mem Prod.snd (hpSL x)⟩ = pS x :=
          hsnd_inj (hpTL _) (hpSL x) (hpT2 _)
        rw [hEq, hpS1 x]
      right_inv := fun y => by
        refine Subtype.ext ?_
        dsimp only
        have hEq : pS ⟨(pT y).1, Finset.mem_image_of_mem Prod.fst (hpTL y)⟩ = pT y :=
          hfst_inj (hpSL _) (hpTL y) (hpS1 _)
        rw [hEq, hpT2 y] }
  refine ⟨S, T, π, ?_, fun x y => ?_⟩
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (Fintype.card V : ℝ) ≤ 4 * (d : ℝ) * (S.card : ℝ) := by
      rw [hScard]; exact_mod_cast hL_ge
    linarith
  · change M' x.1 (pS y).2 ≠ 0 ↔ x = y
    rw [← hpS1 x, hLval.2 (pS x) (hpSL x) (pS y) (hpSL y)]
    constructor
    · intro hEq
      exact Subtype.ext (by rw [← hpS1 x, ← hpS1 y, hEq])
    · rintro rfl; rfl

end RegularMatching

section SpectralExpanders

/-- Mean-zero `L²` contraction implies the `Cslib.RotationMap` spectral expansion bound `≤ μ / d`.
-/
private theorem rotationMap_spectralExpansion_le_of_mulVec_norm_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (R : Cslib.RotationMap V (Fin d)) (hR : R.IsSimple) (hRG : R.toSimpleGraph = G)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hcontr : ∀ g : V → ℝ, (∑ v : V, g v = 0) →
      ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 ≤ μ ^ 2 * ∑ v : V, g v ^ 2) :
    R.spectralExpansion ≤ μ / (d : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine R.spectralExpansion_le (by positivity) fun f hf => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    simp
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hVpos
  have hf_sum : ∑ v : V, f v = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hf
    exact (div_eq_zero_iff.mp hf).resolve_right hN_pos.ne'
  have hwalk : ∀ v : V, R.walk f v = (G.adjMatrix ℝ *ᵥ f) v / (d : ℝ) := by
    intro v
    have h1 := hR.walk_apply_eq_adjMatrix_mulVec_div f v
    rw [h1, Fintype.card_fin]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [SimpleGraph.adjMatrix_apply, hRG]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [hwalk, div_pow, ← Finset.sum_div]
  have hc := hcontr f hf_sum
  have hmul : (∑ v : V, ((G.adjMatrix ℝ *ᵥ f) v) ^ 2) / (d : ℝ) ^ 2 ≤
      (μ ^ 2 / (d : ℝ) ^ 2) * ∑ v : V, f v ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc (sq_nonneg _)
  rw [div_le_iff₀ hN_pos]
  calc (∑ v : V, ((G.adjMatrix ℝ *ᵥ f) v) ^ 2) / (d : ℝ) ^ 2
      ≤ (μ ^ 2 / (d : ℝ) ^ 2) * ∑ v : V, f v ^ 2 := hmul
    _ = (μ ^ 2 / (d : ℝ) ^ 2) * ((∑ v : V, f v ^ 2) / (Fintype.card V : ℝ)) *
          (Fintype.card V : ℝ) := by field_simp

/-- The real adjacency matrix of any simple graph is Hermitian. -/
theorem isHermitian_adjMatrix_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    SimpleGraph.transpose_adjMatrix]

/-- The real adjacency eigenvalues of a finite simple graph `G`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (isHermitian_adjMatrix_real G).eigenvalues₀

/-- The real adjacency eigenvalue tuple `adjEigenvalues G` is antitone (nonincreasing). -/
theorem adjEigenvalues_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Antitone (adjEigenvalues G) :=
  (isHermitian_adjMatrix_real G).eigenvalues₀_antitone

/-- Every adjacency eigenvalue of a `d`-regular simple graph has absolute value at most `d`. -/
private theorem abs_adjEigenvalues_le_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (j : Fin (Fintype.card V)) :
    |adjEigenvalues G j| ≤ (d : ℝ) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v : V → ℝ := ((isHermitian_adjMatrix_real G).eigenvectorBasis (e j)).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hn : ‖(isHermitian_adjMatrix_real G).eigenvectorBasis (e j)‖ ^ 2 = 1 := by
      simp [(isHermitian_adjMatrix_real G).eigenvectorBasis.orthonormal.norm_eq_one (e j)]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [dotProduct, sq, v] using hn
  have hv_eig : G.adjMatrix ℝ *ᵥ v = adjEigenvalues G j • v := by
    have heig : (isHermitian_adjMatrix_real G).eigenvalues (e j) = adjEigenvalues G j := by
      simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues]
    simpa [v, heig] using (isHermitian_adjMatrix_real G).mulVec_eigenvectorBasis (e j)
  have hquad : adjEigenvalues G j = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  rw [hquad]
  have hquad_abs : |v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)| ≤ (d : ℝ) * (v ⬝ᵥ v) := by
    calc |v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)|
        = |∑ u : V, ∑ w : V, G.adjMatrix ℝ u w * (v u * v w)| := by
            congr 1
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ u : V, ∑ w : V, |G.adjMatrix ℝ u w * (v u * v w)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ u : V, ∑ w : V, G.adjMatrix ℝ u w * ((v u ^ 2 + v w ^ 2) / 2) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
            have hA_nn : 0 ≤ G.adjMatrix ℝ u w := by
              simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg hA_nn]
            refine mul_le_mul_of_nonneg_left ?_ hA_nn
            have h1 : 0 ≤ (|v u| - |v w|) ^ 2 := sq_nonneg _
            rw [abs_mul]
            nlinarith [sq_abs (v u), sq_abs (v w)]
      _ = (d : ℝ) * (v ⬝ᵥ v) := by
            have hsplit :
                ∑ u : V, ∑ w : V, G.adjMatrix ℝ u w * ((v u ^ 2 + v w ^ 2) / 2) =
                (∑ u : V, (v u ^ 2 / 2) * ∑ w : V, G.adjMatrix ℝ u w) +
                (∑ w : V, (v w ^ 2 / 2) * ∑ u : V, G.adjMatrix ℝ u w) := by
              have h1 : ∀ u w : V, G.adjMatrix ℝ u w * ((v u ^ 2 + v w ^ 2) / 2) =
                  (v u ^ 2 / 2) * G.adjMatrix ℝ u w + (v w ^ 2 / 2) * G.adjMatrix ℝ u w := by
                intro u w; ring
              simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
            have hrow : ∀ u : V, ∑ w : V, G.adjMatrix ℝ u w = (d : ℝ) := by
              intro u
              have h1 : ∑ w : V, G.adjMatrix ℝ u w = ((G.neighborFinset u).card : ℝ) := by
                calc ∑ w : V, G.adjMatrix ℝ u w
                    = ∑ w : V, if G.Adj u w then (1 : ℝ) else 0 := by
                        refine Finset.sum_congr rfl fun w _ => ?_
                        simp [SimpleGraph.adjMatrix_apply]
                  _ = ((Finset.univ.filter fun w => G.Adj u w).card : ℝ) := by
                        rw [Finset.sum_boole]
                  _ = ((G.neighborFinset u).card : ℝ) := by
                        congr 2; ext w; simp [SimpleGraph.mem_neighborFinset]
              rw [h1, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
            have hcol : ∀ w : V, ∑ u : V, G.adjMatrix ℝ u w = (d : ℝ) := by
              intro w
              have hsym : ∀ u : V, G.adjMatrix ℝ u w = G.adjMatrix ℝ w u := fun u => by
                simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
              simp_rw [hsym]
              exact hrow w
            rw [hsplit]
            simp_rw [hrow, hcol]
            simp only [dotProduct, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
  simpa [hv_norm] using hquad_abs

/-- On a `d`-regular graph whose nontrivial adjacency eigenvalues satisfy `|λᵢ| ≤ μ` (`i > 0`),
the adjacency matrix contracts every mean-zero vector by `μ` in `L²`. -/
private theorem mulVec_norm_le_of_adjEigenvalues_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {μ : ℝ} (_hμ : 0 ≤ μ)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |adjEigenvalues G i| ≤ μ)
    (g : V → ℝ) (hg : ∑ v : V, g v = 0) :
    ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 ≤ μ ^ 2 * ∑ v : V, g v ^ 2 := by
  by_cases hV2 : 2 ≤ Fintype.card V
  · have hVpos : 0 < Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hVpos
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      (isHermitian_adjMatrix_real G).eigenvectorBasis.reindex e.symm
    let T := (G.adjMatrix ℝ).toEuclideanLin
    have hT_symm : T.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_adjMatrix_real G)
    have hb_eig : ∀ j : Fin (Fintype.card V), T (b j) = adjEigenvalues G j • b j := by
      intro j
      have hv : (isHermitian_adjMatrix_real G).eigenvalues (e j) = adjEigenvalues G j := by
        simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues]
      apply WithLp.ofLp_injective 2
      simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, hv] using
        (isHermitian_adjMatrix_real G).mulVec_eigenvectorBasis (e j)
    let gE : EuclideanSpace ℝ V := WithLp.toLp 2 g
    have hnorm_g : ∑ v : V, g v ^ 2 = ∑ j : Fin (Fintype.card V), (inner ℝ (b j) gE) ^ 2 := by
      have h1 : ∑ v : V, g v ^ 2 = ‖gE‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [gE, sq]
      rw [h1, ← b.sum_sq_norm_inner_right gE]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have hnorm_Ag : ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 =
        ∑ j : Fin (Fintype.card V), (adjEigenvalues G j) ^ 2 * (inner ℝ (b j) gE) ^ 2 := by
      have h1 : ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 = ‖T gE‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [T, gE, sq]
      rw [h1, ← b.sum_sq_norm_inner_right (T gE)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hin : inner ℝ (b j) (T gE) = adjEigenvalues G j * inner ℝ (b j) gE := by
        rw [← hT_symm (b j) gE, hb_eig j, inner_smul_left]; simp
      rw [hin, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hnorm_Ag, hnorm_g, Finset.mul_sum]
    by_cases hlam1 : adjEigenvalues G ⟨1, hV2⟩ = (d : ℝ)
    · have hd_le_μ : (d : ℝ) ≤ μ := by
        have h1 := heig ⟨1, hV2⟩ Nat.one_pos
        rwa [hlam1, abs_of_nonneg (Nat.cast_nonneg d)] at h1
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : |adjEigenvalues G j| ≤ μ := (abs_adjEigenvalues_le_deg hreg j).trans hd_le_μ
      have hsq : adjEigenvalues G j ^ 2 ≤ μ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hj 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · have hlam1_lt : adjEigenvalues G ⟨1, hV2⟩ < (d : ℝ) := by
        have hle := (le_abs_self _).trans (abs_adjEigenvalues_le_deg hreg ⟨1, hV2⟩)
        exact lt_of_le_of_ne hle hlam1
      let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 (Function.const V (1 : ℝ))
      have hT_ones : T onesE = (d : ℝ) • onesE := by
        apply WithLp.ofLp_injective 2
        ext v
        simp [T, onesE, hreg v]
      have horth : ∀ j : Fin (Fintype.card V), j ≠ ⟨0, hVpos⟩ → inner ℝ (b j) onesE = 0 := by
        intro j hj
        have hj1 : (⟨1, hV2⟩ : Fin (Fintype.card V)) ≤ j := by
          rw [Fin.le_def]; dsimp
          exact Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
        have hlt : adjEigenvalues G j < (d : ℝ) :=
          (adjEigenvalues_antitone G hj1).trans_lt hlam1_lt
        have h1 : adjEigenvalues G j * inner ℝ (b j) onesE = (d : ℝ) * inner ℝ (b j) onesE := by
          have hL : inner ℝ (T (b j)) onesE = adjEigenvalues G j * inner ℝ (b j) onesE := by
            rw [hb_eig j, inner_smul_left]; simp
          rw [← hL, hT_symm (b j) onesE, hT_ones, inner_smul_right]
        have hmul : (adjEigenvalues G j - (d : ℝ)) * inner ℝ (b j) onesE = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne)
      have hones_repr : onesE = inner ℝ (b ⟨0, hVpos⟩) onesE • b ⟨0, hVpos⟩ := by
        have hrep := (b.sum_repr' onesE).symm
        rw [Finset.sum_eq_single ⟨0, hVpos⟩ (fun j _ hj => by rw [horth j hj, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h)] at hrep
        exact hrep
      have hones_ne : inner ℝ (b ⟨0, hVpos⟩) onesE ≠ 0 := by
        intro h0
        have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp v₀) hzero
        simp [onesE] at this
      have hinner0 : inner ℝ (b ⟨0, hVpos⟩) gE = 0 := by
        have h1 : inner ℝ onesE gE = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simpa [dotProduct, onesE, gE] using hg
        rw [hones_repr, inner_smul_left, starRingEnd_apply, star_trivial] at h1
        exact (mul_eq_zero.mp h1).resolve_left hones_ne
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = ⟨0, hVpos⟩
      · rw [hj, hinner0]; simp
      · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
        have hsq : adjEigenvalues G j ^ 2 ≤ μ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (heig j hj_pos) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · have hg0 : g = 0 := by
      funext u
      have hc1 : Fintype.card V = 1 := by
        have := Fintype.card_pos_iff.mpr ⟨u⟩; omega
      have hu : (Finset.univ : Finset V) = {u} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc1])).symm
      rwa [hu, Finset.sum_singleton] at hg
    simp [hg0]

/-- **Theorem 10 (`Cslib.RotationMap` form)**: For any simple `d`-regular rotation map `R`
on `N > 0` vertices (`d ≥ 1`) with spectral expansion satisfying `R.spectralExpansion * d ≤ μ`
(`μ > 0`), the adjacency matrix `M_G` of `G = R.toSimpleGraph` satisfies
`spr(M_G) ≥ min (d / (4 μ), (1/3) log₂(N μ / (8 d²)))`. -/
theorem spikyRank_adjMatrix_ge_of_rotationMap {V : Type*} [Fintype V] {d : ℕ}
    (R : Cslib.RotationMap V (Fin d)) [DecidableRel R.toSimpleGraph.Adj] (hR : R.IsSimple)
    (hN : 0 < Fintype.card V) (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (hspec : R.spectralExpansion * (d : ℝ) ≤ μ) :
    min ((d : ℝ) / (4 * μ))
        (Real.logb 2 ((Fintype.card V : ℝ) * μ / (8 * (d : ℝ) ^ 2)) / 3) ≤
      (spikyRank (R.toSimpleGraph.adjMatrix ℝ) : ℝ) := by
  classical
  set G := R.toSimpleGraph
  have hreg : G.IsRegularOfDegree d := by
    simpa [Fintype.card_fin] using hR.isRegularOfDegree
  set N : ℕ := Fintype.card V
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspar : sparsity (G.adjMatrix ℝ) = d * N := by
    rw [sparsity_eq_sum]
    have hrow : ∀ u : V, (Finset.univ.filter fun v : V => G.adjMatrix ℝ u v ≠ 0).card = d := by
      intro u
      have heq : (Finset.univ.filter fun v : V => G.adjMatrix ℝ u v ≠ 0) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    rw [Finset.sum_congr rfl fun u _ => hrow u, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  set s : ℝ := (N : ℝ) * μ / (d : ℝ)
  set D : ℝ := (N : ℝ) / (4 * (d : ℝ))
  have hs_pos : 0 < s := by positivity
  have hD_pos : 0 < D := by positivity
  have hthin : ∀ (S T : Finset V), (S.card : ℝ) ≤ s → (T.card : ℝ) ≤ s →
      (sparsity ((G.adjMatrix ℝ).submatrix (Subtype.val : S → V) (Subtype.val : T → V)) : ℝ) ≤
        μ * ((S.card : ℝ) + (T.card : ℝ)) := by
    intro S T hS hT
    have hsp_eq :
        sparsity ((G.adjMatrix ℝ).submatrix (Subtype.val : S → V) (Subtype.val : T → V)) =
        (R.interedges S T).card := by
      rw [← hR.card_interedges S T, sparsity_eq_card_filter]
      refine Finset.card_bij (fun (q : S × T) _ => (q.1.1, q.2.1))
        (fun q hq => ?_) (fun q₁ _ q₂ _ h => ?_) (fun p hp => ?_)
      · have hq' := (Finset.mem_filter.mp hq).2
        simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply] at hq'
        have hadj : G.Adj q.1.1 q.2.1 := by by_contra hna; simp [hna] at hq'
        exact G.mem_interedges_iff.mpr ⟨q.1.2, q.2.2, hadj⟩
      · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
      · rcases G.mem_interedges_iff.mp hp with ⟨hp1, hp2, hadj⟩
        exact ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [SimpleGraph.adjMatrix_apply, hadj]⟩,
          rfl⟩
    rw [hsp_eq]
    have hmix := R.abs_card_interedges_sub_le_mul_sqrt S T
    simp only [Fintype.card_fin] at hmix
    have hupper : ((R.interedges S T).card : ℝ) ≤
        (d : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (N : ℝ) +
          R.spectralExpansion * (d : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
      have := (abs_le.mp hmix).2
      linarith
    have hST_prod : (S.card : ℝ) * (T.card : ℝ) ≤ s * ((S.card : ℝ) + (T.card : ℝ)) / 2 := by
      have h1 : (S.card : ℝ) * (T.card : ℝ) ≤ s * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
      have h2 : (S.card : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) * s :=
        mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
      linarith
    have hterm1 : (d : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (N : ℝ) ≤
        μ * ((S.card : ℝ) + (T.card : ℝ)) / 2 := by
      have h1 : (d : ℝ) / (N : ℝ) * ((S.card : ℝ) * (T.card : ℝ)) ≤
          (d : ℝ) / (N : ℝ) * (s * ((S.card : ℝ) + (T.card : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_left hST_prod (by positivity)
      have h2 : (d : ℝ) / (N : ℝ) * (s * ((S.card : ℝ) + (T.card : ℝ)) / 2) =
          μ * ((S.card : ℝ) + (T.card : ℝ)) / 2 := by
        simp only [s]; field_simp
      have h3 : (d : ℝ) * (S.card : ℝ) * (T.card : ℝ) / (N : ℝ) =
          (d : ℝ) / (N : ℝ) * ((S.card : ℝ) * (T.card : ℝ)) := by ring
      linarith
    have hAMGM : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ ((S.card : ℝ) + (T.card : ℝ)) / 2 := by
      have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
          (((S.card : ℝ) + (T.card : ℝ)) / 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))]
      nlinarith [Real.sqrt_nonneg ((S.card : ℝ) * (T.card : ℝ)),
        Nat.cast_nonneg (α := ℝ) S.card, Nat.cast_nonneg (α := ℝ) T.card]
    have hterm2 : R.spectralExpansion * (d : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤
        μ * ((S.card : ℝ) + (T.card : ℝ)) / 2 := by
      calc R.spectralExpansion * (d : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
          ≤ μ * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hspec (Real.sqrt_nonneg _)
        _ ≤ μ * (((S.card : ℝ) + (T.card : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left hAMGM hμ.le
        _ = μ * ((S.card : ℝ) + (T.card : ℝ)) / 2 := by ring
    linarith
  have hmain := spikyRank_ge_of_thin_and_matching (G.adjMatrix ℝ) hN hs_pos hμ hD_pos
    (by norm_num : (0 : ℝ) < 1 / 2) hthin (exists_perm_submatrix_of_regular G hd hreg)
  have h1 : (1 / 2 : ℝ) * (sparsity (G.adjMatrix ℝ) : ℝ) / (2 * μ * (N : ℝ)) =
      (d : ℝ) / (4 * μ) := by
    rw [hspar, Nat.cast_mul]; field_simp; ring
  have h2 : D * s / (2 * (N : ℝ)) = (N : ℝ) * μ / (8 * (d : ℝ) ^ 2) := by
    simp only [D, s]; field_simp; ring
  rw [h1, h2] at hmain
  convert hmain using 2
  congr 1
  ext u v
  simp [G, SimpleGraph.adjMatrix_apply]

/-- **Theorem 10 (Adjacency-eigenvalue form)**: Let `G` be an `(N, d, μ)`-spectral expander
(`d`-regular simple graph on `N > 0` vertices with `d ≥ 1`, `μ > 0`, and all nontrivial real
adjacency eigenvalues bounded by `|λᵢ| ≤ μ` for `i > 0`). Then
`spr(M_G) ≥ min (d / (4 μ), (1/3) log₂(N μ / (8 d²)))`. -/
theorem spikyRank_adjMatrix_ge_of_spectralExpander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hN : 0 < Fintype.card V) (hd : 1 ≤ d) (hμ : 0 < μ)
    (hreg : G.IsRegularOfDegree d)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |adjEigenvalues G i| ≤ μ) :
    min ((d : ℝ) / (4 * μ))
        (Real.logb 2 ((Fintype.card V : ℝ) * μ / (8 * (d : ℝ) ^ 2)) / 3) ≤
      (spikyRank (G.adjMatrix ℝ) : ℝ) := by
  classical
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  have hcontr := mulVec_norm_le_of_adjEigenvalues_le hreg hμ.le heig
  have hexp := rotationMap_spectralExpansion_le_of_mulVec_norm_le hd R hR hRG hμ.le hcontr
  have hspec : R.spectralExpansion * (d : ℝ) ≤ μ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hd_pos).mp hexp
  have h := spikyRank_adjMatrix_ge_of_rotationMap R hR hN hd hμ hspec
  have hM : R.toSimpleGraph.adjMatrix ℝ = G.adjMatrix ℝ := by
    ext u v; simp [SimpleGraph.adjMatrix_apply, hRG]
  rwa [hM] at h

/-- **Corollary 40 (Ramanujan graph form)**: For any `d`-regular graph `G` (`d ≥ 2`, `N > 0`)
whose nontrivial real adjacency eigenvalues satisfy the Ramanujan bound `|λᵢ| ≤ 2 √(d - 1)`,
`spr(M_G) ≥ min (d / (8 √(d - 1)), (1/3) log₂(N · 2 √(d - 1) / (8 d²)))`. -/
theorem spikyRank_adjMatrix_ge_of_ramanujan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hN : 0 < Fintype.card V) (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d)
    (hRam : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) →
      |adjEigenvalues G i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)) :
    min ((d : ℝ) / (8 * Real.sqrt ((d : ℝ) - 1)))
        (Real.logb 2 ((Fintype.card V : ℝ) * (2 * Real.sqrt ((d : ℝ) - 1)) / (8 * (d : ℝ) ^ 2)) /
          3) ≤
      (spikyRank (G.adjMatrix ℝ) : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hμ_pos : 0 < 2 * Real.sqrt ((d : ℝ) - 1) := by positivity
  have h := spikyRank_adjMatrix_ge_of_spectralExpander G hN (by omega) hμ_pos hreg hRam
  have hsimp : (d : ℝ) / (4 * (2 * Real.sqrt ((d : ℝ) - 1))) =
      (d : ℝ) / (8 * Real.sqrt ((d : ℝ) - 1)) := by ring
  rwa [hsimp] at h

/-- **Corollary 40 (asymptotic Ramanujan form)**: Any `d`-regular spectral Ramanujan graph
on `N ≥ 2¹⁶` vertices with `(log₂ N)² ≤ d ≤ N^(1/4)` satisfies `spr(M_G) ≥ (1 / 12) log₂ N`. -/
theorem spikyRank_adjMatrix_ge_log_of_ramanujan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    (hRam : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) →
      |adjEigenvalues G i| ≤ 2 * Real.sqrt ((d : ℝ) - 1))
    (hN16 : 2 ^ 16 ≤ Fintype.card V)
    (hd_lo : (Real.logb 2 (Fintype.card V : ℝ)) ^ 2 ≤ (d : ℝ))
    (hd_hi : (d : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ)) :
    (1 / 12 : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤ (spikyRank (G.adjMatrix ℝ) : ℝ) := by
  set N : ℕ := Fintype.card V
  have hN : 0 < N := by omega
  have hlog16 : (16 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hcast : ((2 : ℝ) ^ (16 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN16
    calc (16 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hbase := spikyRank_adjMatrix_ge_of_ramanujan G hN hd2 hreg hRam
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (1 / 12 : ℝ) * Real.logb 2 (N : ℝ) ≤ (d : ℝ) / (8 * Real.sqrt ((d : ℝ) - 1)) := by
    have hsq_le : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hlog_le_sq : Real.logb 2 (N : ℝ) ≤ Real.sqrt (d : ℝ) := by
      have hsq : Real.logb 2 (N : ℝ) ^ 2 ≤ Real.sqrt (d : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hd_pos.le]; exact hd_lo
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      positivity
    rw [le_div_iff₀ (by positivity)]
    have hdd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    nlinarith
  have h2 : (1 / 12 : ℝ) * Real.logb 2 (N : ℝ) ≤
      Real.logb 2 ((N : ℝ) * (2 * Real.sqrt ((d : ℝ) - 1)) / (8 * (d : ℝ) ^ 2)) / 3 := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((d : ℝ) - 1) := Real.sqrt_le_sqrt this
    have hd2_le : (d : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc (d : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hd_pos.le hd_hi 2
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
            norm_num
    have harg_ge : (N : ℝ) ^ (1 / 4 : ℝ) ≤
        (N : ℝ) * (2 * Real.sqrt ((d : ℝ) - 1)) / (8 * (d : ℝ) ^ 2) := by
      have hN14 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h44 : ((4 : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by
          have : (2 ^ 16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
          linarith
        have hpow : (4 : ℝ) ^ (4 : ℝ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul hN_pos.le]
          norm_num
          exact_mod_cast (by linarith : (256 : ℝ) ≤ (N : ℝ))
        by_contra hlt
        push Not at hlt
        have hlt2 := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 4)
        linarith
      rw [le_div_iff₀ (by positivity)]
      have hNsplit : (N : ℝ) ^ (1 / 4 : ℝ) * (4 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ (N : ℝ) := by
        have h1 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) =
            (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          norm_num
        nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ),
          Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)]
      have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (8 * (d : ℝ) ^ 2) ≤
          (N : ℝ) ^ (1 / 4 : ℝ) * (8 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
      nlinarith
    have hlog_ge : (1 / 4 : ℝ) * Real.logb 2 (N : ℝ) ≤
        Real.logb 2 ((N : ℝ) * (2 * Real.sqrt ((d : ℝ) - 1)) / (8 * (d : ℝ) ^ 2)) := by
      calc (1 / 4 : ℝ) * Real.logb 2 (N : ℝ)
          = Real.logb 2 ((N : ℝ) ^ (1 / 4 : ℝ)) :=
            (Real.logb_rpow_eq_mul_logb_of_pos hN_pos).symm
        _ ≤ Real.logb 2 ((N : ℝ) * (2 * Real.sqrt ((d : ℝ) - 1)) / (8 * (d : ℝ) ^ 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hN_pos _) harg_ge
    linarith
  exact (le_min h1 h2).trans hbase

end SpectralExpanders

section ExplicitCayleyFamily

/-- The Vandermonde-curve generating set in `𝔽_p^m`:
`S = { (b, b a, b a^2, ..., b a^{m-1}) : a ∈ 𝔽_p, b ∈ 𝔽_p^× }`. -/
@[expose] def vandermondeGenSet (p m : ℕ) : Set (Fin m → ZMod p) :=
  {v | ∃ (a b : ZMod p), b ≠ 0 ∧ ∀ j : Fin m, v j = b * a ^ (j : ℕ)}

/-- Explicit Cayley graph on `𝔽_p^m` generated by `vandermondeGenSet p m`. -/
@[expose] def vandermondeCayleyGraph (p m : ℕ) (hm : 1 ≤ m) :
    SimpleGraph (Fin m → ZMod p) where
  Adj x y := y - x ∈ vandermondeGenSet p m
  symm := ⟨fun x y h => by
    rcases h with ⟨a, b, hb, hv⟩
    refine ⟨a, -b, neg_ne_zero.mpr hb, fun j => ?_⟩
    have hj := hv j
    simp only [Pi.sub_apply] at hj ⊢
    linear_combination -hj⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨a, b, hb, hv⟩
    have h0 := hv ⟨0, hm⟩
    simp only [Pi.sub_apply, sub_self, pow_zero, mul_one] at h0
    exact hb h0.symm⟩

noncomputable instance instDecidableRelVandermondeCayleyGraph (p m : ℕ) (hm : 1 ≤ m) :
    DecidableRel (vandermondeCayleyGraph p m hm).Adj :=
  Classical.decRel _

/-- For prime `p` and `2 ≤ m`, `vandermondeCayleyGraph p m` is `p(p - 1)`-regular and its
adjacency matrix contracts every mean-zero vector by `(m - 1) * p` in `L²`. -/
theorem vandermondeCayleyGraph_regular_and_contraction {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) :
    let G := vandermondeCayleyGraph p m (by omega)
    (∀ x, (Finset.univ.filter fun y => G.Adj x y).card = p * (p - 1)) ∧
    (∀ g : (Fin m → ZMod p) → ℝ, (∑ v, g v = 0) →
      ∑ v, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 ≤
        (((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 * ∑ v, g v ^ 2) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  let G := vandermondeCayleyGraph p m (by omega)
  let S : Finset (Fin m → ZMod p) :=
    (Finset.univ : Finset (ZMod p × {b : ZMod p // b ≠ 0})).image
      fun ab j => ab.2.1 * ab.1 ^ (j : ℕ)
  have hS_inj : Function.Injective
      (fun (ab : ZMod p × {b : ZMod p // b ≠ 0}) (j : Fin m) => ab.2.1 * ab.1 ^ (j : ℕ)) := by
    intro ⟨a₁, ⟨b₁, hb₁⟩⟩ ⟨a₂, ⟨b₂, hb₂⟩⟩ hEq
    have h0 : b₁ = b₂ := by
      have := congrFun hEq ⟨0, by omega⟩
      simpa using this
    subst h0
    have h1 : b₁ * a₁ = b₁ * a₂ := by
      have := congrFun hEq ⟨1, by omega⟩
      simpa using this
    have ha : a₁ = a₂ := mul_left_cancel₀ hb₁ h1
    subst ha
    rfl
  have hS_card : S.card = p * (p - 1) := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_prod, ZMod.card]
    congr 1
    have h1 : Fintype.card {b : ZMod p // b ≠ 0} = (Finset.univ.erase (0 : ZMod p)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext b; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hS_mem : ∀ v : Fin m → ZMod p, v ∈ S ↔ v ∈ vandermondeGenSet p m := by
    intro v
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, vandermondeGenSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩; exact ⟨a, b, hb, fun _ => rfl⟩
    · rintro ⟨a, b, hb, hv⟩; exact ⟨⟨a, ⟨b, hb⟩⟩, funext fun j => (hv j).symm⟩
  have hreg_card : ∀ x, (Finset.univ.filter fun y => G.Adj x y).card = p * (p - 1) := by
    intro x
    rw [← hS_card]
    refine Finset.card_bij (fun y _ => y - x) (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => sub_left_inj.mp h) (fun v hv => ?_)
    · have hAdj : G.Adj x y := (Finset.mem_filter.mp hy).2
      dsimp only [G, vandermondeCayleyGraph] at hAdj
      exact (hS_mem _).mpr hAdj
    · refine ⟨x + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left x v⟩
      dsimp only [G, vandermondeCayleyGraph]
      rw [add_sub_cancel_left]
      exact (hS_mem v).mp hv
  refine ⟨hreg_card, ?_⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ_pow_p : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hre : (2 * Real.pi / (p : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp [Complex.mul_im] at him
      have hp_r : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      field_simp at him ⊢
      linarith
    have hkpi : (1 : ℝ) = (k : ℝ) * (p : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hp_r : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      have hprod : (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) * (p : ℝ) := by
        have := (div_eq_iff hp_r).mp hre; linarith
      have hzero : (2 * Real.pi) * (1 - (k : ℝ) * (p : ℝ)) = 0 := by linarith
      have hsub := (mul_eq_zero.mp hzero).resolve_left h2pi
      linarith
    have hk_int : k * (p : ℤ) = 1 := by
      have : ((k * (p : ℤ) : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    have hp_dvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have hp1 : p = 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hp_dvd
      simpa using this
    exact (Fact.out : p.Prime).ne_one hp1
  let eChar : ZMod p → ℂ := fun t => ζ ^ t.val
  have heChar_add : ∀ t₁ t₂ : ZMod p, eChar (t₁ + t₂) = eChar t₁ * eChar t₂ := by
    intro t₁ t₂
    simp only [eChar]
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (t₁.val + t₂.val) p
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ_pow_p, one_pow, one_mul]
  have heChar_zero : eChar 0 = 1 := by simp [eChar]
  have heChar_neg : ∀ t : ZMod p, eChar (-t) = star (eChar t) := by
    intro t
    have hnorm : ‖eChar t‖ = 1 := by
      simp only [eChar, norm_pow, ζ]
      have harg : 2 * Real.pi * Complex.I / (p : ℂ) = ↑(2 * Real.pi / (p : ℝ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hmul : eChar t * star (eChar t) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hmul2 : eChar t * eChar (-t) = 1 := by
      rw [← heChar_add, add_neg_cancel, heChar_zero]
    have hne : eChar t ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul2.trans hmul.symm)
  have heChar_sum : ∀ c : ZMod p, c ≠ 0 → ∑ b : ZMod p, eChar (b * c) = 0 := by
    intro c hc
    have hmul_sum : eChar c * ∑ b : ZMod p, eChar (b * c) = ∑ b : ZMod p, eChar (b * c) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun b => ?_
      rw [← heChar_add]
      congr 1; simp; ring
    have hec_ne1 : eChar c ≠ 1 := by
      intro h1
      have he1 : eChar 1 = 1 := by
        have hcmul : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
        have hpow : ∀ n : ℕ, eChar (n • c) = (eChar c) ^ n := by
          intro n
          induction n with
          | zero => simp [heChar_zero]
          | succ k ih => rw [succ_nsmul, heChar_add, ih, pow_succ]
        have hcinv : (c⁻¹.val : ℕ) • c = 1 := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, hcmul]
        rw [← hcinv, hpow, h1, one_pow]
      have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
      simp only [eChar, hval1, pow_one] at he1
      exact hζ_ne1 he1
    have hdiff : (eChar c - 1) * ∑ b : ZMod p, eChar (b * c) = 0 := by linear_combination hmul_sum
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hec_ne1)
  let χ : (Fin m → ZMod p) → (Fin m → ZMod p) → ℂ := fun u x =>
    eChar (∑ j : Fin m, u j * x j)
  have hχ_add : ∀ u x y : Fin m → ZMod p, χ u (x + y) = χ u x * χ u y := by
    intro u x y
    simp only [χ, Pi.add_apply, mul_add, Finset.sum_add_distrib, heChar_add]
  have hχ_orth : ∀ u v : Fin m → ZMod p, ∑ x : Fin m → ZMod p, χ u x * star (χ v x) =
      if u = v then (Fintype.card (Fin m → ZMod p) : ℂ) else 0 := by
    intro u v
    have hterm : ∀ x : Fin m → ZMod p, χ u x * star (χ v x) = χ (u - v) x := by
      intro x
      simp only [χ, ← heChar_neg, ← heChar_add, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1; ring
    simp_rw [hterm]
    by_cases huv : u = v
    · subst huv
      simp [χ, heChar_zero]
    · simp only [huv, ↓reduceIte]
      have hne : ∃ j₀ : Fin m, u j₀ - v j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact huv (funext fun j => sub_eq_zero.mp (hall j))
      rcases hne with ⟨j₀, hj₀⟩
      have hfactor : ∑ x : Fin m → ZMod p, χ (u - v) x =
          ∏ j : Fin m, ∑ t : ZMod p, eChar ((u j - v j) * t) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [χ, Pi.sub_apply]
        have hprod : ∀ (s : Finset (Fin m)),
            eChar (∑ j ∈ s, (u j - v j) * x j) = ∏ j ∈ s, eChar ((u j - v j) * x j) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [heChar_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha, heChar_add, ih]
        exact hprod Finset.univ
      rw [hfactor]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simpa [mul_comm] using heChar_sum (u j₀ - v j₀) hj₀
  let lam : (Fin m → ZMod p) → ℂ := fun u => ∑ s ∈ S, χ u s
  have hlam_bound : ∀ u : Fin m → ZMod p, u ≠ 0 → ‖lam u‖ ≤ ((m - 1 : ℕ) : ℝ) * (p : ℝ) := by
    intro u hu
    let Pu : Polynomial (ZMod p) := ∑ j : Fin m, Polynomial.monomial (j : ℕ) (u j)
    have hPu_eval : ∀ a : ZMod p, Pu.eval a = ∑ j : Fin m, u j * a ^ (j : ℕ) := by
      intro a
      simp only [Pu]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Polynomial.eval_monomial]
    have hPu_ne0 : Pu ≠ 0 := by
      intro h0
      apply hu
      funext j
      have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff (j : ℕ)) h0
      simp only [Pu, Polynomial.coeff_zero] at hc
      rw [← Polynomial.lcoeff_apply, map_sum] at hc
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa using hc
      · intro k _ hkj; simp [Fin.val_ne_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hPu_deg : Pu.natDegree ≤ m - 1 := by
      have hdeg_s : ∀ s : Finset (Fin m),
          (∑ j ∈ s, Polynomial.monomial (j : ℕ) (u j)).natDegree ≤ m - 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ih)
          exact (Polynomial.natDegree_monomial_le _).trans (by omega)
      exact hdeg_s Finset.univ
    let rootsSet : Finset (ZMod p) := Finset.univ.filter fun a => Pu.eval a = 0
    have hroots_le : rootsSet.card ≤ m - 1 := by
      have hsub : rootsSet ⊆ Pu.roots.toFinset := by
        intro a ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPu_ne0]
        exact (Finset.mem_filter.mp ha).2
      calc rootsSet.card ≤ Pu.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Pu.roots.card := Multiset.toFinset_card_le _
        _ ≤ Pu.natDegree := Polynomial.card_roots' Pu
        _ ≤ m - 1 := hPu_deg
    have hlam_eq : lam u = (((rootsSet.card : ℤ) - 1) * (p : ℤ) : ℂ) := by
      have hsum1 : lam u =
          ∑ a : ZMod p, ∑ b : {b : ZMod p // b ≠ 0}, eChar (b.1 * Pu.eval a) := by
        simp only [lam, S]
        rw [Finset.sum_image (fun x _ y _ h => hS_inj h), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [χ, hPu_eval a, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hinner : ∀ a : ZMod p,
          ∑ b : {b : ZMod p // b ≠ 0}, eChar (b.1 * Pu.eval a) =
            if Pu.eval a = 0 then ((p : ℂ) - 1) else -1 := by
        intro a
        have htot : ∑ b : ZMod p, eChar (b * Pu.eval a) =
            eChar (0 * Pu.eval a) + ∑ b : {b : ZMod p // b ≠ 0}, eChar (b.1 * Pu.eval a) := by
          have h1 : ∑ b : ZMod p, eChar (b * Pu.eval a) =
              eChar (0 * Pu.eval a) +
                ∑ b ∈ Finset.univ.erase (0 : ZMod p), eChar (b * Pu.eval a) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))).symm
          rw [h1]
          congr 1
          refine (Finset.sum_bij (fun b _ => b.1)
            (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [zero_mul, heChar_zero] at htot
        by_cases ha : Pu.eval a = 0
        · simp only [ha, ↓reduceIte, mul_zero, heChar_zero, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul, mul_one] at htot ⊢
          linear_combination -htot
        · simp only [ha, ↓reduceIte]
          have h0 := heChar_sum (Pu.eval a) ha
          linear_combination h0 - htot
      rw [hsum1]
      simp_rw [hinner]
      have hpart :
          ∑ a : ZMod p, (if Pu.eval a = 0 then ((p : ℂ) - 1) else -1) =
            (rootsSet.card : ℂ) * ((p : ℂ) - 1) + ((p - rootsSet.card : ℕ) : ℂ) * (-1) := by
        rw [Finset.sum_ite]
        have hcompl_card : (Finset.univ.filter fun a : ZMod p => ¬ Pu.eval a = 0).card =
            p - rootsSet.card := by
          have hadd : rootsSet.card + (Finset.univ.filter fun a : ZMod p => ¬ Pu.eval a = 0).card =
              Fintype.card (ZMod p) := Finset.card_filter_add_card_filter_not _
          rw [ZMod.card] at hadd; omega
        simp only [Finset.sum_const, nsmul_eq_mul, hcompl_card, rootsSet]
      rw [hpart]
      have hrc_le : rootsSet.card ≤ p := by
        calc rootsSet.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_filter_le _ _
          _ = p := ZMod.card p
      rw [Nat.cast_sub hrc_le]
      push_cast
      ring
    rw [hlam_eq]
    have hnorm_eq : ‖(((rootsSet.card : ℤ) - 1) * (p : ℤ) : ℂ)‖ =
        |(rootsSet.card : ℝ) - 1| * (p : ℝ) := by
      have hcast : (((rootsSet.card : ℤ) - 1) * (p : ℤ) : ℂ) =
          ((((rootsSet.card : ℝ) - 1) * (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    rw [hnorm_eq]
    have habs : |(rootsSet.card : ℝ) - 1| ≤ ((m - 1 : ℕ) : ℝ) := by
      have h1 : (rootsSet.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hroots_le
      have h2 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg p)
  intro g hg0
  let ghat : (Fin m → ZMod p) → ℂ := fun u => ∑ x : Fin m → ZMod p, (g x : ℂ) * star (χ u x)
  have hghat0 : ghat 0 = 0 := by
    simp only [ghat, χ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, heChar_zero, star_one,
      mul_one]
    exact_mod_cast hg0
  have hParseval : ∀ f : (Fin m → ZMod p) → ℝ,
      ∑ u : Fin m → ZMod p, ‖∑ x : Fin m → ZMod p, (f x : ℂ) * star (χ u x)‖ ^ 2 =
        (Fintype.card (Fin m → ZMod p) : ℝ) * ∑ x : Fin m → ZMod p, (f x) ^ 2 := by
    intro f
    have hC : (∑ u : Fin m → ZMod p, (∑ x : Fin m → ZMod p, (f x : ℂ) * star (χ u x)) *
          star (∑ y : Fin m → ZMod p, (f y : ℂ) * star (χ u y))) =
        ((((Fintype.card (Fin m → ZMod p) : ℝ) * ∑ x : Fin m → ZMod p, (f x) ^ 2 : ℝ)) : ℂ) := by
      have hstar_ofReal : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp_rw [star_sum, star_mul', star_star, hstar_ofReal, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ x : Fin m → ZMod p, ∑ y : Fin m → ZMod p,
          (f x : ℂ) * (f y : ℂ) * (∑ u : Fin m → ZMod p, χ u y * star (χ u x))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      · have hswap : ∀ y x : Fin m → ZMod p, ∑ u : Fin m → ZMod p, χ u y * star (χ u x) =
            if y = x then (Fintype.card (Fin m → ZMod p) : ℂ) else 0 := by
          intro y x
          have hsym : ∀ a b : Fin m → ZMod p, χ a b = χ b a := fun a b => by
            simp only [χ]; congr 1
            exact Finset.sum_congr rfl fun j _ => mul_comm (a j) (b j)
          have heq : ∀ u : Fin m → ZMod p, χ u y * star (χ u x) = χ y u * star (χ x u) :=
            fun u => by rw [hsym u y, hsym u x]
          simp_rw [heq]
          exact hχ_orth y x
        simp_rw [hswap, mul_ite, mul_zero, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_mul, mul_comm]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    have hRe := congrArg Complex.re hC
    have hL : (∑ u : Fin m → ZMod p, (∑ x : Fin m → ZMod p, (f x : ℂ) * star (χ u x)) *
          star (∑ y : Fin m → ZMod p, (f y : ℂ) * star (χ u y))).re =
        ∑ u : Fin m → ZMod p, ‖∑ x : Fin m → ZMod p, (f x : ℂ) * star (χ u x)‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hL, Complex.ofReal_re] at hRe
    exact hRe
  have hAg_hat : ∀ u : Fin m → ZMod p,
      ∑ x : Fin m → ZMod p, ((G.adjMatrix ℝ *ᵥ g) x : ℂ) * star (χ u x) = lam u * ghat u := by
    intro u
    have hAg_eq : ∀ x : Fin m → ZMod p, (G.adjMatrix ℝ *ᵥ g) x = ∑ s ∈ S, g (x + s) := by
      intro x
      rw [Matrix.mulVec, dotProduct]
      have hsupp : ∑ y : Fin m → ZMod p, G.adjMatrix ℝ x y * g y =
          ∑ y ∈ G.neighborFinset x, g y := by
        have hfilt : (Finset.univ.filter fun y => G.Adj x y) = G.neighborFinset x := by
          ext y; simp [SimpleGraph.mem_neighborFinset]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by simp [SimpleGraph.adjMatrix_apply]
      rw [hsupp]
      refine Finset.sum_bij (fun y _ => y - x)
        (fun y hy => by
          have hAdj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          dsimp only [G, vandermondeCayleyGraph] at hAdj
          exact (hS_mem _).mpr hAdj)
        (fun y₁ _ y₂ _ h => sub_left_inj.mp h)
        (fun s hs => ⟨x + s, (G.mem_neighborFinset x (x + s)).mpr (by
          dsimp only [G, vandermondeCayleyGraph]
          rw [add_sub_cancel_left]
          exact (hS_mem s).mp hs),
          add_sub_cancel_left x s⟩)
        (fun y _ => by simp)
    simp_rw [hAg_eq, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [lam, ghat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
    have hχs : χ u (x + s) = χ u x * χ u s := hχ_add u x s
    have hst : star (χ u (x + s)) = star (χ u x) * star (χ u s) := by rw [hχs, star_mul']
    have hunit : χ u s * star (χ u s) = 1 := by
      rw [← heChar_neg, ← heChar_add, add_neg_cancel, heChar_zero]
    simp only [Equiv.coe_addRight]
    rw [hst]
    have : χ u s * ((g (x + s) : ℂ) * (star (χ u x) * star (χ u s))) =
        (g (x + s) : ℂ) * star (χ u x) * (χ u s * star (χ u s)) := by ring
    rw [this, hunit, mul_one]
  have hV_pos : (0 : ℝ) < (Fintype.card (Fin m → ZMod p) : ℝ) := by positivity
  have hmain_mul :
      (Fintype.card (Fin m → ZMod p) : ℝ) * ∑ v : Fin m → ZMod p, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 ≤
        (Fintype.card (Fin m → ZMod p) : ℝ) *
          ((((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 * ∑ v : Fin m → ZMod p, g v ^ 2) := by
    rw [← hParseval (G.adjMatrix ℝ *ᵥ g)]
    have hAg_norm : ∀ u : Fin m → ZMod p,
        ‖∑ x : Fin m → ZMod p, ((G.adjMatrix ℝ *ᵥ g) x : ℂ) * star (χ u x)‖ ^ 2 =
          ‖lam u‖ ^ 2 * ‖ghat u‖ ^ 2 := fun u => by rw [hAg_hat u, norm_mul, mul_pow]
    simp_rw [hAg_norm]
    have hstep : ∑ u : Fin m → ZMod p, ‖lam u‖ ^ 2 * ‖ghat u‖ ^ 2 ≤
        ∑ u : Fin m → ZMod p, ((((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) * ‖ghat u‖ ^ 2 := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : u = 0
      · subst hu; simp [hghat0]
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hlam_bound u hu) 2) (sq_nonneg _)
    calc ∑ u : Fin m → ZMod p, ‖lam u‖ ^ 2 * ‖ghat u‖ ^ 2
        ≤ ∑ u : Fin m → ZMod p, ((((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) * ‖ghat u‖ ^ 2 := hstep
      _ = ((((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) * ∑ u : Fin m → ZMod p, ‖ghat u‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = ((((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) *
            ((Fintype.card (Fin m → ZMod p) : ℝ) * ∑ v : Fin m → ZMod p, g v ^ 2) := by
          rw [hParseval g]
      _ = (Fintype.card (Fin m → ZMod p) : ℝ) *
            ((((m - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 * ∑ v : Fin m → ZMod p, g v ^ 2) := by
          ring
  exact le_of_mul_le_mul_left hmain_mul hV_pos

/-- **Corollary 40 (unconditional explicit family)**: For every `m ≥ 6`, there exists a prime
`p ∈ (4 m³, 8 m³]` such that the explicit simple graph `vandermondeCayleyGraph p m` on
`N = p^m` vertices has `spr(M_G) ≥ (1 / 24) log₂ N`. -/
theorem exists_explicit_expander_spikyRank_ge_log {m : ℕ} (hm : 6 ≤ m) :
    ∃ (p : ℕ) (_ : p.Prime) (_ : 4 * m ^ 3 < p ∧ p ≤ 8 * m ^ 3),
      (1 / 24 : ℝ) * Real.logb 2 ((p : ℝ) ^ m) ≤
        (spikyRank ((vandermondeCayleyGraph p m (by omega)).adjMatrix ℝ) : ℝ) := by
  classical
  obtain ⟨p, hp, hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4 * m ^ 3) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let G := vandermondeCayleyGraph p m (by omega)
  obtain ⟨hdeg_card, hcontr⟩ := vandermondeCayleyGraph_regular_and_contraction (p := p) (m := m)
    (by omega)
  have hreg : G.IsRegularOfDegree (p * (p - 1)) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset x = Finset.univ.filter fun y => G.Adj x y := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt]
    exact hdeg_card x
  have hN_card : Fintype.card (Fin m → ZMod p) = p ^ m := by
    simp [Fintype.card_pi, ZMod.card]
  have hN_pos : 0 < Fintype.card (Fin m → ZMod p) := by
    have := hp.pos; rw [hN_card]; positivity
  have hd_ge1 : 1 ≤ p * (p - 1) := by
    have hp2 := hp.two_le
    have : 1 ≤ p - 1 := by omega
    nlinarith
  have hμ_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * (p : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    have := hp.pos
    positivity
  obtain ⟨R, hR, hRG⟩ := Cslib.RotationMap.exists_isSimple_toSimpleGraph_eq hreg
  have hexp := rotationMap_spectralExpansion_le_of_mulVec_norm_le hd_ge1 R hR hRG hμ_pos.le hcontr
  have hspec : R.spectralExpansion * ((p * (p - 1) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (p : ℝ) := by
    have hd_pos : (0 : ℝ) < ((p * (p - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀ hd_pos).mp hexp
  have hthm10 := spikyRank_adjMatrix_ge_of_rotationMap R hR hN_pos hd_ge1 hμ_pos hspec
  have hM : R.toSimpleGraph.adjMatrix ℝ = G.adjMatrix ℝ := by
    ext x y; simp [SimpleGraph.adjMatrix_apply, hRG]
  rw [hM] at hthm10
  refine ⟨p, hp, ⟨hp_gt, by omega⟩, ?_⟩
  have hm_r : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp_gt_r : 4 * (m : ℝ) ^ 3 < (p : ℝ) := by exact_mod_cast hp_gt
  have hp_le_r : (p : ℝ) ≤ 8 * (m : ℝ) ^ 3 := by exact_mod_cast (by omega : p ≤ 8 * m ^ 3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [hp_gt_r]
  have hlogN : Real.logb 2 ((p : ℝ) ^ m) = (m : ℝ) * Real.logb 2 (p : ℝ) :=
    Real.logb_pow 2 (p : ℝ) m
  have hlogp_le : Real.logb 2 (p : ℝ) ≤ 4 * (m : ℝ) := by
    have hp_le_pow : (p : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by
      have h2m : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      have hpow : 8 * m ^ 3 ≤ 2 ^ (4 * m) := by
        have h1 : 8 * m ^ 3 ≤ 8 * (2 ^ m) ^ 3 := by gcongr
        have h2 : 8 * (2 ^ m) ^ 3 = 2 ^ (3 * m + 3) := by
          rw [← pow_mul]; ring_nf
        have h3 : 2 ^ (3 * m + 3) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast (by omega : p ≤ 8 * m ^ 3).trans hpow
    calc Real.logb 2 (p : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (4 * m)) :=
          Real.logb_le_logb_of_le (by norm_num) hp_pos hp_le_pow
      _ = ((4 * m : ℕ) : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ = 4 * (m : ℝ) := by push_cast; ring
  have h1 : (1 / 24 : ℝ) * Real.logb 2 ((p : ℝ) ^ m) ≤
      ((p * (p - 1) : ℕ) : ℝ) / (4 * (((m - 1 : ℕ) : ℝ) * (p : ℝ))) := by
    rw [hlogN]
    have hcast_d : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast_d, hcast_m1, le_div_iff₀ (by nlinarith)]
    have hstep1 : (1 / 24 : ℝ) * ((m : ℝ) * Real.logb 2 (p : ℝ)) * (4 * ((m : ℝ) - 1)) ≤
        (p : ℝ) - 1 := by
      have hmlog : (m : ℝ) * Real.logb 2 (p : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
      have hprod : (m : ℝ) ^ 2 * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 3 := by nlinarith
      have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hstep1 hp_pos.le
    linarith
  have h2 : (1 / 24 : ℝ) * Real.logb 2 ((p : ℝ) ^ m) ≤
      Real.logb 2 ((Fintype.card (Fin m → ZMod p) : ℝ) * (((m - 1 : ℕ) : ℝ) * (p : ℝ)) /
        (8 * ((p * (p - 1) : ℕ) : ℝ) ^ 2)) / 3 := by
    rw [hlogN, hN_card, Nat.cast_pow]
    have harg_ge : (p : ℝ) ^ (m - 4) ≤
        (p : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) * (p : ℝ)) /
          (8 * ((p * (p - 1) : ℕ) : ℝ) ^ 2) := by
      have hd_le_p2 : ((p * (p - 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : p * (p - 1) ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
        exact_mod_cast this
      have h8_le : (8 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (p : ℝ) := by
        have hm5 : (5 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m - 1)
        have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        nlinarith
      have hsplit : (p : ℝ) ^ m = (p : ℝ) ^ (m - 4) * (p : ℝ) ^ 4 := by
        rw [← pow_add]; congr 1; omega
      have hden_pos : (0 : ℝ) < 8 * ((p * (p - 1) : ℕ) : ℝ) ^ 2 := by
        have : (0 : ℝ) < ((p * (p - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      rw [le_div_iff₀ hden_pos, hsplit]
      have hd2_le : ((p * (p - 1) : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
        calc ((p * (p - 1) : ℕ) : ℝ) ^ 2 ≤ ((p : ℝ) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_p2 2
          _ = (p : ℝ) ^ 4 := by ring
      have hnn : (0 : ℝ) ≤ (p : ℝ) ^ (m - 4) := by positivity
      have hstep1 : (p : ℝ) ^ (m - 4) * (8 * ((p * (p - 1) : ℕ) : ℝ) ^ 2) ≤
          (p : ℝ) ^ (m - 4) * (8 * (p : ℝ) ^ 4) := by gcongr
      have hstep2 : (p : ℝ) ^ (m - 4) * (8 * (p : ℝ) ^ 4) ≤
          (p : ℝ) ^ (m - 4) * ((p : ℝ) ^ 4 * (((m - 1 : ℕ) : ℝ) * (p : ℝ))) := by
        have : 8 * (p : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 * (((m - 1 : ℕ) : ℝ) * (p : ℝ)) := by nlinarith
        exact mul_le_mul_of_nonneg_left this hnn
      linarith
    have hlog_ge : ((m - 4 : ℕ) : ℝ) * Real.logb 2 (p : ℝ) ≤
        Real.logb 2 ((p : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) * (p : ℝ)) /
          (8 * ((p * (p - 1) : ℕ) : ℝ) ^ 2)) := by
      calc ((m - 4 : ℕ) : ℝ) * Real.logb 2 (p : ℝ)
          = Real.logb 2 ((p : ℝ) ^ (m - 4)) := (Real.logb_pow (b := 2) (x := p) (k := m - 4)).symm
        _ ≤ Real.logb 2 ((p : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) * (p : ℝ)) /
              (8 * ((p * (p - 1) : ℕ) : ℝ) ^ 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) harg_ge
    have hm4 : (m : ℝ) / 3 ≤ ((m - 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith
    have hlogp_nn : 0 ≤ Real.logb 2 (p : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hp.one_le)
    nlinarith
  exact (le_min h1 h2).trans hthm10

end ExplicitCayleyFamily

section VertexExpanders

/-- **Theorem 41 (exact form)**: Let `G` be a `d`-regular simple graph (`d ≥ 1`) on `N > 0`
vertices with `c ≥ 0` and `δ > 0` such that every subset `S` with `|S| ≤ N^δ` satisfies
`|N_G(S)| ≥ (d - c) |S|`. Then
`spr(M_G) ≥ min (d / (4 (c + 1)), (1 / 3) log₂(N^δ / (16 d)))`. -/
theorem spikyRank_adjMatrix_ge_of_vertexExpander {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {c δ : ℝ}
    (hN : 0 < Fintype.card V) (hd : 1 ≤ d) (hc : 0 ≤ c) (_hδ : 0 < δ)
    (hreg : G.IsRegularOfDegree d)
    (hexp : ∀ S : Finset V, (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ δ →
      ((d : ℝ) - c) * (S.card : ℝ) ≤
        ((Finset.univ.filter fun v : V => ∃ u ∈ S, G.Adj u v).card : ℝ)) :
    min ((d : ℝ) / (4 * (c + 1)))
        (Real.logb 2 ((Fintype.card V : ℝ) ^ δ / (16 * (d : ℝ))) / 3) ≤
      (spikyRank (G.adjMatrix ℝ) : ℝ) := by
  classical
  set N : ℕ := Fintype.card V
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspar : sparsity (G.adjMatrix ℝ) = d * N := by
    rw [sparsity_eq_sum]
    have hrow : ∀ u : V, (Finset.univ.filter fun v : V => G.adjMatrix ℝ u v ≠ 0).card = d := by
      intro u
      have heq : (Finset.univ.filter fun v : V => G.adjMatrix ℝ u v ≠ 0) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    rw [Finset.sum_congr rfl fun u _ => hrow u, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  set s : ℝ := (N : ℝ) ^ δ / 2
  set k : ℝ := c + 1
  set D : ℝ := (N : ℝ) / (4 * (d : ℝ))
  have hs_pos : 0 < s := by positivity
  have hk_pos : 0 < k := by linarith
  have hD_pos : 0 < D := by positivity
  have hthin : ∀ (S T : Finset V), (S.card : ℝ) ≤ s → (T.card : ℝ) ≤ s →
      (sparsity ((G.adjMatrix ℝ).submatrix (Subtype.val : S → V) (Subtype.val : T → V)) : ℝ) ≤
        k * ((S.card : ℝ) + (T.card : ℝ)) := by
    intro S T hS hT
    let U : Finset V := S ∪ T
    have hU_le_sum : (U.card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S T
    have hU_le_Nδ : (U.card : ℝ) ≤ (N : ℝ) ^ δ := by
      have hST : (S.card : ℝ) + (T.card : ℝ) ≤ 2 * s := by linarith
      simp only [s] at hST
      linarith
    let NU : Finset V := Finset.univ.filter fun v : V => ∃ u ∈ U, G.Adj u v
    have hNU := hexp U hU_le_Nδ
    let Ein := (U ×ˢ U).filter fun p => G.Adj p.1 p.2
    let Eout := (U ×ˢ Uᶜ).filter fun p => G.Adj p.1 p.2
    have hE_sum : Ein.card + Eout.card = d * U.card := by
      have hdisj : Disjoint Ein Eout := by
        refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        have a := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        exact (Finset.mem_compl.mp b) a
      have hunion : Ein ∪ Eout = (U ×ˢ Finset.univ).filter fun p => G.Adj p.1 p.2 := by
        ext p
        simp only [Finset.mem_union, Ein, Eout, Finset.mem_filter, Finset.mem_product,
          Finset.mem_compl, Finset.mem_univ, and_true]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hbij : ((U ×ˢ Finset.univ).filter fun p => G.Adj p.1 p.2).card =
          ∑ u ∈ U, (G.neighborFinset u).card := by
        have hbi : (U ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2) =
            U.biUnion fun u => (G.neighborFinset u).image fun v => (u, v) := by
          ext ⟨u, v⟩
          simp [SimpleGraph.mem_neighborFinset]
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ =>
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro u₁ _ u₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
      rw [hbij]
      have hdeg : ∀ u ∈ U, (G.neighborFinset u).card = d := fun u _ => by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
    have hEout_ge : (NU \ U).card ≤ Eout.card := by
      let Dset : Finset V := NU \ U
      have hex_u : ∀ v : Dset, ∃ u ∈ U, G.Adj u v.1 := fun v =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp v.2).1).2
      choose uOf huOf hadjOf using hex_u
      have hinj : Function.Injective (fun v : Dset => (uOf v, v.1)) :=
        fun _ _ h => Subtype.ext (Prod.mk.inj h).2
      have hsub : (Finset.univ.image fun v : Dset => (uOf v, v.1)) ⊆ Eout := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huOf v, Finset.mem_compl.mpr (Finset.mem_sdiff.mp v.2).2⟩,
            hadjOf v⟩
      calc Dset.card = (Finset.univ : Finset Dset).card := (Fintype.card_coe _).symm
        _ = (Finset.univ.image fun v : Dset => (uOf v, v.1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Eout.card := Finset.card_le_card hsub
    have hsdiff_ge : (NU.card : ℝ) - (U.card : ℝ) ≤ ((NU \ U).card : ℝ) := by
      have hnat : NU.card ≤ (NU \ U).card + U.card := by
        have hsub : NU ⊆ (NU \ U) ∪ U := fun x hx => by
          by_cases hU : x ∈ U
          · exact Finset.mem_union_right _ hU
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hU⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hreal : (NU.card : ℝ) ≤ ((NU \ U).card : ℝ) + (U.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hEin_le : (Ein.card : ℝ) ≤ k * (U.card : ℝ) := by
      have hsum_r : (Ein.card : ℝ) + (Eout.card : ℝ) = (d : ℝ) * (U.card : ℝ) := by
        exact_mod_cast hE_sum
      have hEout_r : ((NU \ U).card : ℝ) ≤ (Eout.card : ℝ) := by exact_mod_cast hEout_ge
      simp only [k]
      linarith
    have hsp_le : sparsity ((G.adjMatrix ℝ).submatrix (Subtype.val : S → V) (Subtype.val : T → V)) ≤
        Ein.card := by
      rw [sparsity_eq_card_filter]
      refine Finset.card_le_card_of_injOn (fun q : S × T => (q.1.1, q.2.1)) ?_ ?_
      · intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply] at hq'
        have hadj : G.Adj q.1.1 q.2.1 := by by_contra hna; simp [hna] at hq'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left T q.1.2, Finset.mem_union_right S q.2.2⟩,
            hadj⟩
      · intro q₁ _ q₂ _ h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have hsp_r :
        (sparsity ((G.adjMatrix ℝ).submatrix (Subtype.val : S → V) (Subtype.val : T → V)) : ℝ) ≤
        (Ein.card : ℝ) := by exact_mod_cast hsp_le
    nlinarith
  have hmain := spikyRank_ge_of_thin_and_matching (G.adjMatrix ℝ) hN hs_pos hk_pos hD_pos
    (by norm_num : (0 : ℝ) < 1 / 2) hthin (exists_perm_submatrix_of_regular G hd hreg)
  have h1 : (1 / 2 : ℝ) * (sparsity (G.adjMatrix ℝ) : ℝ) / (2 * k * (N : ℝ)) =
      (d : ℝ) / (4 * (c + 1)) := by
    rw [hspar, Nat.cast_mul]; simp only [k]; field_simp; ring
  have h2 : D * s / (2 * (N : ℝ)) = (N : ℝ) ^ δ / (16 * (d : ℝ)) := by
    simp only [D, s]; field_simp; ring
  rw [h1, h2] at hmain
  exact hmain

/-- **Theorem 41 (`min(d, log N)` regime)**: Under the hypotheses of Theorem 41 together with
`16 d ≤ N^(δ / 2)`, we obtain `spr(M_G) ≥ min (d / (4(c + 1)), (δ / 6) log₂ N)`. -/
theorem spikyRank_adjMatrix_ge_min_deg_log_of_vertexExpander {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {c δ : ℝ}
    (hN : 0 < Fintype.card V) (hd : 1 ≤ d) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hreg : G.IsRegularOfDegree d)
    (hexp : ∀ S : Finset V, (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ δ →
      ((d : ℝ) - c) * (S.card : ℝ) ≤
        ((Finset.univ.filter fun v : V => ∃ u ∈ S, G.Adj u v).card : ℝ))
    (hd_le : 16 * (d : ℝ) ≤ (Fintype.card V : ℝ) ^ (δ / 2)) :
    min ((d : ℝ) / (4 * (c + 1))) ((δ / 6) * Real.logb 2 (Fintype.card V : ℝ)) ≤
      (spikyRank (G.adjMatrix ℝ) : ℝ) := by
  have hbase := spikyRank_adjMatrix_ge_of_vertexExpander G hN hd hc hδ hreg hexp
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : (Fintype.card V : ℝ) ^ (δ / 2) ≤ (Fintype.card V : ℝ) ^ δ / (16 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsplit : (Fintype.card V : ℝ) ^ δ =
        (Fintype.card V : ℝ) ^ (δ / 2) * (Fintype.card V : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hd_le (Real.rpow_pos_of_pos hN_pos _).le
  have hlog : (δ / 6) * Real.logb 2 (Fintype.card V : ℝ) ≤
      Real.logb 2 ((Fintype.card V : ℝ) ^ δ / (16 * (d : ℝ))) / 3 := by
    have h1 : (δ / 2) * Real.logb 2 (Fintype.card V : ℝ) ≤
        Real.logb 2 ((Fintype.card V : ℝ) ^ δ / (16 * (d : ℝ))) := by
      calc (δ / 2) * Real.logb 2 (Fintype.card V : ℝ)
          = Real.logb 2 ((Fintype.card V : ℝ) ^ (δ / 2)) :=
            (Real.logb_rpow_eq_mul_logb_of_pos hN_pos).symm
        _ ≤ Real.logb 2 ((Fintype.card V : ℝ) ^ δ / (16 * (d : ℝ))) :=
            Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hN_pos _) harg
    linarith
  exact (min_le_min le_rfl hlog).trans hbase

end VertexExpanders

end Papers.lipics_icalp_2026_106
