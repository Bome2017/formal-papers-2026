module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22488.Defs
public import Papers.arxiv_2608_22488.DenseBallSeparator
public import Papers.arxiv_2608_22488.SparseCover
public import Papers.arxiv_2608_22488.PaddedDecomp
public import Papers.arxiv_2608_22488.Spanner
public import Papers.arxiv_2608_22488.ExpSepDecomp
public import Papers.arxiv_2608_22488.FastSepDecomp
public import Papers.arxiv_2608_22488.HammingNNS
public import Papers.arxiv_2608_22488.DetNNS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for `arXiv:2608.22488`

Unconditional instantiations of every headline theorem and definition in `Papers.arxiv_2608_22488`
on concrete 16-point datasets in $\ell_\infty^3$, $\ell_2^3$, $\ell_1^3$, and $\{0, 1\}^4$,
confirming joint satisfiability of all hypotheses on non-degenerate intended-domain objects.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory

/-! ### Concrete 16-point datasets -/

/-- Concrete 16-point dataset in $\ell_\infty^3$ with pairwise distances in $[1, 16]$. -/
noncomputable def witnessLInfty16 : Finset (LInfty 3) := by
  classical
  exact Finset.univ.image (fun i : Fin 16 =>
    WithLp.toLp ⊤ (fun j : Fin 3 => (i.val : ℝ) + (j.val : ℝ) / 10))

/-- Concrete 16-point dataset in $\ell_2^3$. -/
noncomputable def witnessL2_16 : Finset (L2 3) := by
  classical
  exact Finset.univ.image (fun i : Fin 16 =>
    WithLp.toLp 2 (fun j : Fin 3 => (i.val : ℝ) + (j.val : ℝ) / 10))

/-- Concrete 16-point dataset in $\ell_1^3$. -/
noncomputable def witnessL1_16 : Finset (L1 3) := by
  classical
  exact Finset.univ.image (fun i : Fin 16 =>
    WithLp.toLp 1 (fun j : Fin 3 => (i.val : ℝ) + (j.val : ℝ) / 10))

/-- Complete 4-dimensional Hamming cube $\{0, 1\}^4$ (16 distinct points). -/
def witnessHamming16 : Finset (HammingCube 4) :=
  Finset.univ

private theorem witnessLp_card {p : ENNReal} :
    ((by
      classical
      exact Finset.univ.image (fun i : Fin 16 =>
        WithLp.toLp p (fun j : Fin 3 => (i.val : ℝ) + (j.val : ℝ) / 10)) :
        Finset (PiLp p (fun _ : Fin 3 => ℝ)))).card = 16 := by
  classical
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h0 : (a.val : ℝ) + ((0 : Fin 3).val : ℝ) / 10 =
        (b.val : ℝ) + ((0 : Fin 3).val : ℝ) / 10 := by
      simpa using congrFun (congrArg WithLp.ofLp hab) 0
    have hval : a.val = b.val := by exact_mod_cast (by linarith : (a.val : ℝ) = (b.val : ℝ))
    exact Fin.ext hval

/-- Cardinality of `witnessLInfty16`. -/
theorem witnessLInfty16_card : witnessLInfty16.card = 16 := by
  unfold witnessLInfty16; exact witnessLp_card

/-- Cardinality of `witnessL2_16`. -/
theorem witnessL2_16_card : witnessL2_16.card = 16 := by
  unfold witnessL2_16; exact witnessLp_card

/-- Cardinality of `witnessL1_16`. -/
theorem witnessL1_16_card : witnessL1_16.card = 16 := by
  unfold witnessL1_16; exact witnessLp_card

/-- Cardinality of `witnessHamming16`. -/
theorem witnessHamming16_card : witnessHamming16.card = 16 := by
  unfold witnessHamming16
  rw [Finset.card_univ]
  change Fintype.card (Hamming fun _ : Fin 4 => Bool) = 16
  rw [Fintype.card_congr (Hamming.ofHamming : Hamming (fun _ : Fin 4 => Bool) ≃ (Fin 4 → Bool))]
  simp

private theorem witnessLInfty16_dist_ge_one {x y : LInfty 3}
    (hx : x ∈ witnessLInfty16) (hy : y ∈ witnessLInfty16) (hxy : x ≠ y) :
    (1 : ℝ) ≤ dist x y := by
  classical
  unfold witnessLInfty16 at hx hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hy
  have hab : a ≠ b := fun h => hxy (by rw [h])
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have h1 : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
        exact_mod_cast (show a.val + 1 ≤ b.val by omega)
      rw [abs_of_neg (by linarith)]
      linarith
    · have hle : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by
        exact_mod_cast (show b.val + 1 ≤ a.val by omega)
      rw [abs_of_pos (by linarith)]
      linarith
  have hcoord := abs_sub_le_dist_linfty
    (WithLp.toLp ⊤ (fun j : Fin 3 => (a.val : ℝ) + (j.val : ℝ) / 10))
    (WithLp.toLp ⊤ (fun j : Fin 3 => (b.val : ℝ) + (j.val : ℝ) / 10)) 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, add_zero] at hcoord
  exact h1.trans hcoord

private theorem witnessLInfty16_dist_le_16 {x y : LInfty 3}
    (hx : x ∈ witnessLInfty16) (hy : y ∈ witnessLInfty16) :
    dist x y ≤ 16 * 1 := by
  classical
  unfold witnessLInfty16 at hx hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hy
  rw [dist_linfty_le_iff (by norm_num)]
  intro j
  have ha : (a.val : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : (b.val : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.1 b.isLt
  have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-! ### Unconditional non-degenerate instantiations of all headline theorems -/

/-- Joint non-vacuity witness for Lemma 2.5 (`lem_dense_ball_sep`) on `witnessLInfty16`. -/
theorem witness_lem_dense_ball_sep :
    let hne : witnessLInfty16.Nonempty := Finset.card_pos.1 (by rw [witnessLInfty16_card]; omega)
    let res := denseBallOrSeparator (by omega : 0 < 3) witnessLInfty16 hne (1 / 2)
      (by norm_num) (by norm_num)
    res.steps ≤ 25 * 3 * witnessLInfty16.card :=
  (lem_dense_ball_sep (by omega : 0 < 3) witnessLInfty16
    (Finset.card_pos.1 (by rw [witnessLInfty16_card]; omega)) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)).1

/-- Joint non-vacuity witness for Lemma 2.3 (`lem_terminal_reduction`) on `witnessLInfty16`. -/
theorem witness_lem_terminal_reduction :
    let D := enclosingCube witnessLInfty16 (10 / coverBeta 3 (1 / 2))
    let res := scaledCoverAlg (by omega : 0 < 3) D witnessLInfty16 witnessLInfty16 10 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    res.val.newTerminals ⊆ witnessLInfty16 ∧
    (res.val.newTerminals.card : ℝ) ≤
      (witnessLInfty16.card : ℝ) - (witnessLInfty16.card : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
  have h := lem_terminal_reduction (by omega : 0 < 3)
    (enclosingCube witnessLInfty16 (10 / coverBeta 3 (1 / 2)))
    witnessLInfty16 witnessLInfty16 Finset.Subset.rfl
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ hx => enclosingCube_hasBoundaryMargin hx)
  exact ⟨h.1, h.2.1⟩

/-- Joint non-vacuity witness for Theorem 2.2 (`thm_sparse_cover_ell_infty`) and Definition 2.1
(`IsNeighborhoodCover`) on `witnessLInfty16`. -/
theorem witness_thm_sparse_cover_ell_infty :
    ∃ (C : List (Set ↥(witnessLInfty16 : Set (LInfty 3)))) (β : ℝ) (s : ℕ),
      IsNeighborhoodCover C β s 10 := by
  have h := thm_sparse_cover_ell_infty (by omega : 0 < 3) witnessLInfty16
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨_, _, _, h.2.2.2.1⟩

/-- Joint non-vacuity witness for Theorem 1.3 (`thm_fast_padded_decom`) and Definition 1.2
(`IsPaddedDecomp`) on `witnessLInfty16`. -/
theorem witness_thm_fast_padded_decom :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Ω → MetricPartition ↥(witnessLInfty16 : Set (LInfty 3))) (β' δ : ℝ),
      IsPaddedDecomp μ P β' δ 10 ∧
      max β' δ⁻¹ ≤ 45000 * (Real.log (witnessLInfty16.card : ℝ) * Real.log (Real.log 3)) := by
  have h := thm_fast_padded_decom (by omega : 3 ≤ 3) witnessLInfty16
    (by rw [witnessLInfty16_card]) (by norm_num : (0 : ℝ) < 10)
  exact ⟨_, _, _, _, _, _, h.1, h.2.1⟩

/-- Joint non-vacuity witness for Theorem 2.6 (`thm_spanner`) on `witnessLInfty16`. -/
theorem witness_thm_spanner :
    ∃ (G : SimpleGraph ↥(witnessLInfty16 : Set (LInfty 3))) (t : ℝ),
      IsMetricSpanner G t := by
  have h := thm_spanner (by omega : 0 < 3) witnessLInfty16
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ hx _ hy hne => witnessLInfty16_dist_ge_one hx hy hne)
    (fun _ hx _ hy => witnessLInfty16_dist_le_16 hx hy)
  exact ⟨_, _, h.1⟩

/-- Joint non-vacuity witness for Theorem 3.1 (`thm_exp_sep_decom`) on `witnessL2_16`. -/
theorem witness_thm_exp_sep_decom :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Ω → Option (MetricPartition ↥(witnessL2_16 : Set (L2 3)))),
      IsLasVegasSepDecomp μ P ((witnessL2_16.card : ℝ) ^ (-(2 : ℝ))) (11 * Real.sqrt 3) 10 := by
  have h := thm_exp_sep_decom (by omega : 1 ≤ 3) witnessL2_16
    (by rw [witnessL2_16_card]; omega) (by norm_num : (0 : ℝ) < 10) (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨_, _, _, _, h.1⟩

/-- Joint non-vacuity witness for Theorem 1.4 (`thm_fast_sep_decom`) on `witnessL2_16`. -/
theorem witness_thm_fast_sep_decom :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Ω → Option (MetricPartition ↥(witnessL2_16 : Set (L2 3)))),
      IsLasVegasSepDecomp μ P (1 / (witnessL2_16.card : ℝ))
        (260000 * Real.sqrt
          ((1 / 2 : ℝ)⁻¹ * Real.log witnessL2_16.card * Real.log (Real.log witnessL2_16.card)))
        10 := by
  have h := thm_fast_sep_decom (by omega : 1 ≤ 3) witnessL2_16
    (by rw [witnessL2_16_card]) (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨_, _, _, _, h.1⟩

/-- Joint non-vacuity witness for Lemma 3.3 (`lem_det_NNS`) on `witnessHamming16`. -/
theorem witness_lem_det_NNS :
    ∃ (ds : DetANN witnessHamming16),
      ds.IsApprox (1000 * 1 * (1 / 2 : ℝ)⁻¹ ^ 2 *
        Real.logb 2 (Real.logb 2 (witnessHamming16.card : ℝ))) := by
  have hD : ((4 : ℕ) : ℝ) ≤ 1 * Real.logb 2 (witnessHamming16.card : ℝ) := by
    rw [witnessHamming16_card, one_mul,
      show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h := lem_det_NNS (by norm_num : (1 : ℝ) ≤ 1) witnessHamming16
    (by rw [witnessHamming16_card]) hD (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨_, h.1⟩

/-- Joint non-vacuity witness for Theorem 3.2 (`thm_deterministic_nns_l1`) on `witnessL1_16`. -/
theorem witness_thm_deterministic_nns_l1 :
    ∃ (ds : DetANN witnessL1_16),
      ds.IsApprox (13 * 10 ^ 6 * (1 / 2 : ℝ)⁻¹ ^ 2 *
        Real.logb 2 (Real.logb 2 (witnessL1_16.card : ℝ))) := by
  have h := thm_deterministic_nns_l1 (by omega : 1 ≤ 3) witnessL1_16
    (by rw [witnessL1_16_card]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨_, h.1⟩

/-- Joint non-vacuity witness for Theorem 3.2 (`thm_deterministic_nns_l2`) on `witnessL2_16`. -/
theorem witness_thm_deterministic_nns_l2 :
    ∃ (ds : DetANN witnessL2_16),
      ds.IsApprox (26 * 10 ^ 6 * (1 / 2 : ℝ)⁻¹ ^ 2 *
        Real.logb 2 (Real.logb 2 (witnessL2_16.card : ℝ))) := by
  have h := thm_deterministic_nns_l2 (by omega : 1 ≤ 3) witnessL2_16
    (by rw [witnessL2_16_card]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨_, h.1⟩

end Papers.arxiv_2608_22488
