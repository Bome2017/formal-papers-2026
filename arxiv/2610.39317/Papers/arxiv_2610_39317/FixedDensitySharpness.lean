module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.BipartitePerturbation
public import Papers.arxiv_2610_39317.PatternConditioning
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Papers.arxiv_2610_39317.Polarization
import Papers.arxiv_2610_39317.RademacherDiscrepancy
import Papers.arxiv_2610_39317.WeightedConversion

/-!
# Prescribed-Density Sharpness and Joint Non-Vacuity

Sharpness at prescribed overall density (`prop:fixeddensity` in Section 6) and joint
intended-domain non-vacuity checks on `SimpleGraph.cycleGraph 4` (`C_4`), `P_4`, and `2K_2`
from Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».proposition_fixeddensity`: Sharpness at prescribed overall density
  (`prop:fixeddensity`), proving `disc_p(G_j) = Θ_{H,p}(δ_j)`, `n_j⁻¹ = o(δ_j)`, and
  `|2 e(G_j) / n_j^2 - p| ≤ n_j⁻²`, with exact equality `2 e(G_j) / n_j^2 = p` when `p` is
  rational.
* `Papers.«arxiv-2610.39317».exampleP4Graph`, `Papers.«arxiv-2610.39317».exampleTwoK2Graph`,
  `Papers.«arxiv-2610.39317».joint_nonvacuity_cycleFour`: Concrete intended-domain non-vacuity
  checks on `C_4`, `P_4`, and `2K_2` (`n = 4, m = 4, r = 4, p = 1 / 2`).

## Source correspondence

Proposition `prop:fixeddensity` in Section 6 of
`linear_quasirandomness_clean.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section FixedDensityProposition

private noncomputable def finBipartiteGraphon (k : ℕ) (hk : 0 < k)
    (p ε : ℝ) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) :
    let _instNE : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let μ : Measure (Fin k) := uniformOn Set.univ
    let _prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    Graphon (Fin k) μ :=
  let _instNE : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μ : Measure (Fin k) := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  bipartiteBlockGraphon μ (fun i : Fin k ↦ decide (i.val < k / 2)) p ε hε0 hε

private lemma fin_even_balanced (k : ℕ) (heven : 2 ∣ k) :
    ∑ i : Fin k, bipartiteBlockSign (decide (i.val < k / 2)) = 0 := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 * m / 2 = m := Nat.mul_div_cancel_left m two_pos
  rw [hm2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) ↦ i.val < m)]
  have hcard1 : (Finset.univ.filter fun i : Fin (2 * m) ↦ i.val < m).card = m := by
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) |>.trans
      (Finset.card_range m)
  have hcard2 : (Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.val < m).card = m := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m))))
      (p := fun i : Fin (2 * m) ↦ i.val < m)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at htot
    omega
  have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m),
      bipartiteBlockSign (decide (i.val < m)) = (m : ℝ) := by
    have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m),
        bipartiteBlockSign (decide (i.val < m)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m), (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [heq, Finset.sum_const, hcard1, nsmul_eq_mul, mul_one]
  have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬ i.val < m),
      bipartiteBlockSign (decide (i.val < m)) = -(m : ℝ) := by
    have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬ i.val < m),
        bipartiteBlockSign (decide (i.val < m)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬ i.val < m), (-1 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [heq, Finset.sum_const, hcard2, nsmul_eq_mul, mul_neg_one]
  linarith

private noncomputable def adjBipartiteCutNorm (k : ℕ) (hk : 0 < k)
    (G : SimpleGraph (Fin k)) (dec : DecidableRel G.Adj)
    (p ε : ℝ) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) : ℝ :=
  let _inst : DecidableRel G.Adj := dec
  let _instNE : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μ : Measure (Fin k) := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  cutNorm μ ((adjGraphon G).toSymmKernel -
    (finBipartiteGraphon k hk p ε hε0 hε).toSymmKernel)

private lemma adjBipartiteCutNorm_nonneg (k : ℕ) (hk : 0 < k)
    (G : SimpleGraph (Fin k)) (dec : DecidableRel G.Adj)
    (p ε : ℝ) (hε0 : 0 < ε) (hε : ε < min p (1 - p)) :
    0 ≤ adjBipartiteCutNorm k hk G dec p ε hε0 hε := by
  let _inst : DecidableRel G.Adj := dec
  let _instNE : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μ : Measure (Fin k) := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact cutNorm_nonneg μ _

private lemma step_fixeddensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {M : ℕ} (hM_pos : 0 < M) (hM_even : ∀ k, M ∣ k → 2 ∣ k)
    (hM_rat : ∀ h : ∃ q : ℚ, (q : ℝ) = p, M = 2 * h.choose.den)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < min p (1 - p)) (hε16 : ε ≤ 1 / 16) (N₀ : ℕ) :
    ∃ k : ℕ, N₀ < k ∧ ∃ (hk_pos : 0 < k) (G : SimpleGraph (Fin k)) (dec : DecidableRel G.Adj),
      M ∣ k ∧ (k : ℝ)⁻¹ ≤ ε ^ 2 / 2 ∧
        |2 * (Nat.card G.edgeSet : ℝ) / (k : ℝ) ^ 2 - p| ≤ ((k : ℝ) ^ 2)⁻¹ ∧
        ((∃ q : ℚ, (q : ℝ) = p) → 2 * (Nat.card G.edgeSet : ℝ) / (k : ℝ) ^ 2 = p) ∧
        adjBipartiteCutNorm k hk_pos G dec p ε hε0 hε ≤ 2 * ε ^ 2 := by
  classical
  have hε2_pos : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨k, hk_N0, hk_pos, hk_dvd, hk_bound, hk_diag, hk_prob⟩ :=
    hoeffding_threshold_nat hε2_pos M N₀ hM_pos (max (2 / ε ^ 2) (2 / (1 - p)))
  have hk_Rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_inv : (k : ℝ)⁻¹ ≤ ε ^ 2 / 2 := by
    have h2 : 2 ≤ (k : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε0)).mp ((le_max_left _ _).trans hk_bound)
    rw [inv_le_iff_one_le_mul₀ hk_Rpos]; linarith
  have hk_1p : 2 / (1 - p) ≤ (k : ℝ) := (le_max_right _ _).trans hk_bound
  let _instNE : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let μk : Measure (Fin k) := uniformOn Set.univ
  let _probK : IsProbabilityMeasure μk :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Kj := finBipartiteGraphon k hk_pos p ε hε0 hε
  have hk_diag' : 2 / (ε ^ 2 / 2) ≤ (Fintype.card (Fin k) : ℝ) := by
    simpa [Fintype.card_fin] using hk_diag
  have hk_prob' : 2 * (4 : ℝ) ^ Fintype.card (Fin k) *
      Real.exp (-(ε ^ 2 / 2) ^ 2 * (Fintype.card (Fin k) : ℝ) ^ 2 / 4) < 1 := by
    simpa [Fintype.card_fin] using hk_prob
  obtain ⟨G₀, dec₀, hG₀_cut⟩ := exists_simpleGraph_cutNorm_sub_le (V := Fin k)
    Kj hε2_pos hk_diag' hk_prob'
  let _instDec₀ : DecidableRel G₀.Adj := dec₀
  let rZ : ℤ := round (p * (k : ℝ) ^ 2 / 2)
  have hrZ_nonneg : 0 ≤ rZ := by
    have hgt : (-1 : ℝ) < (rZ : ℝ) := by
      have hsub := sub_half_lt_round (p * (k : ℝ) ^ 2 / 2)
      have hnn := div_nonneg (mul_nonneg hp.1.le (sq_nonneg (k : ℝ))) zero_le_two
      linarith
    have hgtZ : (-1 : ℤ) < rZ := by exact_mod_cast hgt
    omega
  let E : ℕ := rZ.toNat
  have hE_cast : (E : ℝ) = (rZ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hrZ_nonneg : (E : ℤ) = rZ)
  have h_choose_eq : ((Fintype.card (Fin k)).choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Fintype.card_fin, Nat.choose_two_right,
      Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num)]
    push_cast [Nat.cast_sub (hk_pos : 1 ≤ k)]; ring
  have hE_le : E ≤ (Fintype.card (Fin k)).choose 2 := by
    have hle_half : (rZ : ℝ) ≤ p * (k : ℝ) ^ 2 / 2 + 1 / 2 := round_le_add_half _
    have hk_mul : 2 ≤ (k : ℝ) * (1 - p) := (div_le_iff₀ (sub_pos.mpr hp.2)).mp hk_1p
    have hge2 : (2 : ℝ) ≤ k := by
      obtain ⟨s, rfl⟩ := hM_even k hk_dvd; exact_mod_cast (by omega : 2 ≤ 2 * s)
    have hlt : (E : ℝ) < ((Fintype.card (Fin k)).choose 2 : ℝ) + 1 := by
      rw [hE_cast, h_choose_eq]; nlinarith
    have hlt_N : E < (Fintype.card (Fin k)).choose 2 + 1 := by exact_mod_cast hlt
    omega
  obtain ⟨G, decG, hG_card, hG_mod⟩ := exists_simpleGraph_card_edgeSet_eq (V := Fin k) G₀ hE_le
  let _instDecG : DecidableRel G.Adj := decG
  have hbal_k : ∑ i : Fin k, bipartiteBlockSign (decide (i.val < k / 2)) = 0 :=
    fin_even_balanced k (hM_even k hk_dvd)
  have hrect_K : Kj.toSymmKernel.rectIntegral μk Set.univ Set.univ = p :=
    rectIntegral_univ_bipartiteBlockGraphon _ hbal_k p ε hε0 hε
  have hrect_G₀ : (adjGraphon G₀).toSymmKernel.rectIntegral μk Set.univ Set.univ =
      2 * (Nat.card G₀.edgeSet : ℝ) / (k : ℝ) ^ 2 := by
    have hr := SymmKernel.rectIntegral_uniformOn_univ (α := Fin k)
      (adjGraphon G₀).toSymmKernel Finset.univ Finset.univ
    simp only [Finset.coe_univ, Fintype.card_fin] at hr
    change (adjGraphon G₀).toSymmKernel.rectIntegral μk Set.univ Set.univ = _ at hr
    rw [hr]; congr 1
    have h2e := two_mul_natCard_edgeSet_eq_edgePairCount G₀
    have hsum_adj : (∑ x : Fin k, ∑ y : Fin k, (adjGraphon G₀).toSymmKernel x y) =
        (edgePairCount G₀ Finset.univ Finset.univ : ℝ) := by
      rw [edgePairCount_def, Nat.card_eq_fintype_card]
      have hc : Fintype.card {p : Fin k × Fin k // p.1 ∈ (Finset.univ : Finset (Fin k)) ∧
          p.2 ∈ (Finset.univ : Finset (Fin k)) ∧ G₀.Adj p.1 p.2} =
          ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ G₀.Adj p.1 p.2).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.2⟩⟩
            invFun := fun p ↦ ⟨p.1, Finset.mem_univ _, Finset.mem_univ _,
              (Finset.mem_filter.mp p.2).2⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [hc, Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ by simp [adjGraphon_apply]
    rw [hsum_adj, ← h2e]; push_cast; rfl
  have he0_diff : |(Nat.card G₀.edgeSet : ℝ) - p * (k : ℝ) ^ 2 / 2| ≤
      ε ^ 2 * (k : ℝ) ^ 2 / 4 := by
    have hrect_sub := abs_rectIntegral_le_cutNorm μk
      ((adjGraphon G₀).toSymmKernel - Kj.toSymmKernel) Set.univ Set.univ
    have hsub_int : ((adjGraphon G₀).toSymmKernel - Kj.toSymmKernel).rectIntegral μk
        Set.univ Set.univ = 2 * (Nat.card G₀.edgeSet : ℝ) / (k : ℝ) ^ 2 - p := by
      have h1 := SymmKernel.rectIntegral_uniformOn_univ (α := Fin k)
        ((adjGraphon G₀).toSymmKernel - Kj.toSymmKernel) Finset.univ Finset.univ
      have h2 := SymmKernel.rectIntegral_uniformOn_univ (α := Fin k)
        (adjGraphon G₀).toSymmKernel Finset.univ Finset.univ
      have h3 := SymmKernel.rectIntegral_uniformOn_univ (α := Fin k)
        Kj.toSymmKernel Finset.univ Finset.univ
      simp only [Finset.coe_univ, Fintype.card_fin] at h1 h2 h3
      change ((adjGraphon G₀).toSymmKernel - Kj.toSymmKernel).rectIntegral μk
        Set.univ Set.univ = _ at h1
      change (adjGraphon G₀).toSymmKernel.rectIntegral μk Set.univ Set.univ = _ at h2
      change Kj.toSymmKernel.rectIntegral μk Set.univ Set.univ = _ at h3
      rw [hrect_G₀] at h2; rw [hrect_K] at h3
      have hsum_sub : (∑ x : Fin k, ∑ y : Fin k,
            ((adjGraphon G₀).toSymmKernel - Kj.toSymmKernel) x y) =
          (∑ x : Fin k, ∑ y : Fin k, (adjGraphon G₀).toSymmKernel x y) -
            ∑ x : Fin k, ∑ y : Fin k, Kj.toSymmKernel x y := by
        simp [SymmKernel.coe_sub, Pi.sub_apply, Finset.sum_sub_distrib]
      rw [h1, hsum_sub, sub_div, ← h2, ← h3]
    rw [hsub_int] at hrect_sub
    have hbd := hrect_sub.trans hG₀_cut
    have hmul := mul_le_mul_of_nonneg_right hbd (show (0 : ℝ) ≤ (k : ℝ) ^ 2 / 2 by positivity)
    have heq1 : |(2 * (Nat.card G₀.edgeSet : ℝ) / (k : ℝ) ^ 2 - p)| * ((k : ℝ) ^ 2 / 2) =
        |(Nat.card G₀.edgeSet : ℝ) - p * (k : ℝ) ^ 2 / 2| := by
      rw [← abs_of_pos (show (0 : ℝ) < (k : ℝ) ^ 2 / 2 by positivity), ← abs_mul]
      congr 1; field_simp [hk_Rpos.ne']
    rw [heq1] at hmul; linarith
  have he0_E : |(Nat.card G₀.edgeSet : ℝ) - (E : ℝ)| ≤ ε ^ 2 * (k : ℝ) ^ 2 / 4 + 1 / 2 := by
    have hr_bd : |p * (k : ℝ) ^ 2 / 2 - (E : ℝ)| ≤ 1 / 2 := by rw [hE_cast]; exact abs_sub_round _
    linarith [abs_sub_le (Nat.card G₀.edgeSet : ℝ) (p * (k : ℝ) ^ 2 / 2) (E : ℝ)]
  have hcut_total : adjBipartiteCutNorm k hk_pos G decG p ε hε0 hε ≤ 2 * ε ^ 2 := by
    have htri := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub μk
      (adjGraphon G).toSymmKernel (adjGraphon G₀).toSymmKernel Kj.toSymmKernel
    have hmod' : cutNorm μk ((adjGraphon G).toSymmKernel - (adjGraphon G₀).toSymmKernel) ≤
        ε ^ 2 / 2 + ((k : ℝ) ^ 2)⁻¹ := by
      have h1 : 2 * |(Nat.card G₀.edgeSet : ℝ) - (E : ℝ)| / (k : ℝ) ^ 2 ≤
          2 * (ε ^ 2 * (k : ℝ) ^ 2 / 4 + 1 / 2) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he0_E zero_le_two) (sq_nonneg _)
      have h2 : 2 * (ε ^ 2 * (k : ℝ) ^ 2 / 4 + 1 / 2) / (k : ℝ) ^ 2 =
          ε ^ 2 / 2 + ((k : ℝ) ^ 2)⁻¹ := by field_simp [hk_Rpos.ne']; ring
      have hG_mod' : cutNorm μk ((adjGraphon G).toSymmKernel - (adjGraphon G₀).toSymmKernel) ≤
          2 * |(Nat.card G₀.edgeSet : ℝ) - (E : ℝ)| / (k : ℝ) ^ 2 := by
        simpa [Fintype.card_fin] using hG_mod
      exact (hG_mod'.trans h1).trans_eq h2
    have hinv2 : ((k : ℝ) ^ 2)⁻¹ ≤ ε ^ 2 / 4 := by
      have hsq : ((k : ℝ)⁻¹) ^ 2 ≤ (ε ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hk_inv 2
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
      rw [inv_pow] at hsq; nlinarith
    change cutNorm μk ((adjGraphon G).toSymmKernel - Kj.toSymmKernel) ≤ 2 * ε ^ 2
    linarith
  have hdens_err : |2 * (Nat.card G.edgeSet : ℝ) / (k : ℝ) ^ 2 - p| ≤ ((k : ℝ) ^ 2)⁻¹ := by
    rw [hG_card, hE_cast]
    have hr_bd := abs_sub_round (p * (k : ℝ) ^ 2 / 2)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_bd zero_le_two)
      (sq_nonneg (k : ℝ))
    have heq1 : 2 * |p * (k : ℝ) ^ 2 / 2 - (rZ : ℝ)| / (k : ℝ) ^ 2 =
        |2 * (rZ : ℝ) / (k : ℝ) ^ 2 - p| := by
      have h2 : 2 * |p * (k : ℝ) ^ 2 / 2 - (rZ : ℝ)| = |2 * (rZ : ℝ) - p * (k : ℝ) ^ 2| := by
        rw [abs_sub_comm, ← abs_of_pos (zero_lt_two : (0 : ℝ) < 2), ← abs_mul]
        congr 1; ring
      have h3 : |2 * (rZ : ℝ) / (k : ℝ) ^ 2 - p| =
          |2 * (rZ : ℝ) - p * (k : ℝ) ^ 2| / (k : ℝ) ^ 2 := by
        have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_Rpos
        have hsub : 2 * (rZ : ℝ) / (k : ℝ) ^ 2 - p =
            (2 * (rZ : ℝ) - p * (k : ℝ) ^ 2) / (k : ℝ) ^ 2 := by field_simp [hk_Rpos.ne']
        rw [hsub, abs_div, abs_of_pos hk2]
      rw [h2, h3]
    have heq2 : 2 * (1 / 2 : ℝ) / (k : ℝ) ^ 2 = ((k : ℝ) ^ 2)⁻¹ := by field_simp [hk_Rpos.ne']
    rwa [heq1, heq2] at hdiv
  have hdens_rat : (∃ q : ℚ, (q : ℝ) = p) → 2 * (Nat.card G.edgeSet : ℝ) / (k : ℝ) ^ 2 = p := by
    intro hrat
    obtain ⟨s, hs⟩ := hk_dvd
    rw [hM_rat hrat] at hs
    let q0 : ℚ := hrat.choose
    have hq0 : (q0 : ℝ) = p := hrat.choose_spec
    let z_exact : ℤ := q0.num * (q0.den : ℤ) * 2 * (s : ℤ) ^ 2
    have hp_half : p * (k : ℝ) ^ 2 / 2 = (z_exact : ℝ) := by
      rw [← hq0, Rat.cast_def, hs]
      have hden_ne : (q0.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q0.pos.ne'
      push_cast [z_exact]; field_simp [hden_ne]; ring
    have hrZ_eq : rZ = z_exact := by dsimp only [rZ]; rw [hp_half, round_intCast]
    rw [hG_card, hE_cast, hrZ_eq, ← hp_half]; field_simp [hk_Rpos.ne']
  exact ⟨k, hk_N0, hk_pos, G, decG, hk_dvd, hk_inv, hdens_err, hdens_rat, hcut_total⟩

/-- Sharpness at prescribed overall density: for any graph `H` with `m ≥ 1` edges and
`p ∈ (0, 1)`, there exist graphs `G_j` of strictly increasing orders `n_j`, positive tolerances
`δ_j → 0`, and constants `c₁, c₂ > 0` such that `G_j` satisfies `HereditaryCountPropWith`
(for both injective and homomorphism counts), `c₁ δ_j ≤ disc_p(G_j) ≤ c₂ δ_j`, `n_j⁻¹ = o(δ_j)`,
and `|2 e(G_j) / n_j^2 - p| ≤ n_j⁻²`, with exact overall density `2 e(G_j) / n_j^2 = p`
whenever `p` is rational. -/
theorem proposition_fixeddensity {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (n : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (n j))) (δ : ℕ → ℝ) (c₁ c₂ : ℝ),
      StrictMono n ∧ (∀ j, 0 < n j) ∧ (∀ j, 0 < δ j) ∧ 0 < c₁ ∧ 0 < c₂ ∧
        Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        (∀ mode : CountingMode, ∀ j, HereditaryCountPropWith mode H p (δ j) (G j)) ∧
        (∀ j, c₁ * δ j ≤ edgeDiscrepancy (G j) p ∧ edgeDiscrepancy (G j) p ≤ c₂ * δ j) ∧
        Filter.Tendsto (fun j ↦ (((n j : ℕ) : ℝ)⁻¹) / δ j) Filter.atTop (nhds 0) ∧
        (∀ j, |2 * (Nat.card (G j).edgeSet : ℝ) / ((n j : ℕ) : ℝ) ^ 2 - p| ≤
          (((n j : ℕ) : ℝ) ^ 2)⁻¹) ∧
        ((∃ q : ℚ, (q : ℝ) = p) →
          ∀ j, 2 * (Nat.card (G j).edgeSet : ℝ) / ((n j : ℕ) : ℝ) ^ 2 = p) := by
  classical
  let r : ℕ := Fintype.card U
  let m : ℕ := H.edgeFinset.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hH
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  let α : ℝ := min p (1 - p)
  have hα_pos : 0 < α := lt_min hp.1 (sub_pos.mpr hp.2)
  have hα_le_half : α ≤ 1 / 2 := by
    linarith [min_le_left p (1 - p), min_le_right p (1 - p)]
  let M : ℕ := if h : ∃ q : ℚ, (q : ℝ) = p then 2 * h.choose.den else 2
  have hM_pos : 0 < M := by
    dsimp only [M]; split_ifs with h
    · exact Nat.mul_pos two_pos h.choose.pos
    · exact two_pos
  have hM_even : ∀ k, M ∣ k → 2 ∣ k := fun k hk ↦ by
    dsimp only [M] at hk; split_ifs at hk with h
    · exact dvd_trans (dvd_mul_right 2 _) hk
    · exact hk
  have hM_rat : ∀ h : ∃ q : ℚ, (q : ℝ) = p, M = 2 * h.choose.den := fun h ↦ by
    dsimp only [M]; split_ifs; rfl
  let C_scale : ℝ := 12 + 2 * (8 * (m : ℝ) + (Nat.choose r 2 : ℝ))
  have hC12 : 12 ≤ C_scale := by
    have hnn : 0 ≤ 2 * (8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) := by positivity
    dsimp only [C_scale]; linarith
  have hC_pos : 0 < C_scale := by linarith
  let ε : ℕ → ℝ := fun j ↦ α / (C_scale * (j + 2 : ℝ))
  have hε_pos : ∀ j, 0 < ε j := fun j ↦ div_pos hα_pos (mul_pos hC_pos (by positivity))
  have hε_lt_α : ∀ j, ε j < α := fun j ↦ by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hgt1 : 1 < C_scale * ((j : ℝ) + 2) := by nlinarith [hC12, hj2]
    dsimp only [ε]; rw [div_lt_iff₀ (mul_pos hC_pos (by positivity))]
    exact lt_mul_of_one_lt_right hα_pos hgt1
  have hε_le_16 : ∀ j, ε j ≤ 1 / 16 := fun j ↦ by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    dsimp only [ε]; rw [div_le_iff₀ (mul_pos hC_pos (by positivity))]
    nlinarith [hα_le_half, hC12, hj2]
  let stepCond : ℕ → ℕ → Prop := fun j k ↦
    ∃ (hk_pos : 0 < k) (G : SimpleGraph (Fin k)) (dec : DecidableRel G.Adj),
      M ∣ k ∧ (k : ℝ)⁻¹ ≤ ε j ^ 2 / 2 ∧
        |2 * (Nat.card G.edgeSet : ℝ) / (k : ℝ) ^ 2 - p| ≤ ((k : ℝ) ^ 2)⁻¹ ∧
        ((∃ q : ℚ, (q : ℝ) = p) → 2 * (Nat.card G.edgeSet : ℝ) / (k : ℝ) ^ 2 = p) ∧
        adjBipartiteCutNorm k hk_pos G dec p (ε j) (hε_pos j) (hε_lt_α j) ≤ 2 * ε j ^ 2
  have hex_step : ∀ j N₀, ∃ k, N₀ < k ∧ stepCond j k :=
    fun j N₀ ↦ step_fixeddensity hp hM_pos hM_even hM_rat (hε_pos j) (hε_lt_α j) (hε_le_16 j) N₀
  have hex_seq : ∃ (n : ℕ → ℕ) (hn_pos : ∀ j, 0 < n j)
      (G : ∀ j, SimpleGraph (Fin (n j))) (decG : ∀ j, DecidableRel (G j).Adj) (ρ : ℕ → ℝ),
      StrictMono n ∧ (∀ j, M ∣ n j) ∧ (∀ j, (Nat.cast (n j) : ℝ)⁻¹ ≤ ε j ^ 2 / 2) ∧
        (∀ j, |2 * (Nat.card (G j).edgeSet : ℝ) / ((n j : ℕ) : ℝ) ^ 2 - p| ≤
          (((n j : ℕ) : ℝ) ^ 2)⁻¹) ∧
        ((∃ q : ℚ, (q : ℝ) = p) →
          ∀ j, 2 * (Nat.card (G j).edgeSet : ℝ) / ((n j : ℕ) : ℝ) ^ 2 = p) ∧
        (∀ j, ρ j = adjBipartiteCutNorm (n j) (hn_pos j) (G j) (decG j)
          p (ε j) (hε_pos j) (hε_lt_α j)) ∧
        (∀ j, 0 ≤ ρ j) ∧ (∀ j, ρ j ≤ 2 * ε j ^ 2) := by
    let n : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0 0))
      fun j prev ↦ Classical.choose (hex_step (j + 1) prev)
    have hn_step : ∀ j, stepCond j (n j) := fun j ↦ by
      cases j with
      | zero => exact (Classical.choose_spec (hex_step 0 0)).2
      | succ j => exact (Classical.choose_spec (hex_step (j + 1) (n j))).2
    have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun j ↦
      (Classical.choose_spec (hex_step (j + 1) (n j))).1
    have hn_pos : ∀ j, 0 < n j := fun j ↦ (hn_step j).choose
    let G : ∀ j, SimpleGraph (Fin (n j)) := fun j ↦ (hn_step j).choose_spec.choose
    let decG : ∀ j, DecidableRel (G j).Adj := fun j ↦ (hn_step j).choose_spec.choose_spec.choose
    have hsp := fun j ↦ (hn_step j).choose_spec.choose_spec.choose_spec
    refine ⟨n, hn_pos, G, decG,
      fun j ↦ adjBipartiteCutNorm (n j) (hn_pos j) (G j) (decG j)
        p (ε j) (hε_pos j) (hε_lt_α j),
      hn_strict, fun j ↦ (hsp j).1, fun j ↦ (hsp j).2.1, fun j ↦ (hsp j).2.2.1,
      fun hrat j ↦ (hsp j).2.2.2.1 hrat, fun _ ↦ rfl,
      fun j ↦ adjBipartiteCutNorm_nonneg (n j) (hn_pos j) (G j) (decG j)
        p (ε j) (hε_pos j) (hε_lt_α j),
      fun j ↦ (hsp j).2.2.2.2⟩
  obtain ⟨n, hn_pos, G, decG, ρ, hn_strict, hn_dvd, hn_inv,
    hdens_err, hdens_rat, hρ_def, hρ_nonneg, hρ_le⟩ := hex_seq
  let η : ℕ → ℝ := fun j ↦ 4 * (m : ℝ) * ρ j + (Nat.choose r 2 : ℝ) / Nat.cast (n j)
  have hη_nonneg : ∀ j, 0 ≤ η j := fun j ↦ by
    have h1 := hρ_nonneg j
    positivity
  have hη_le : ∀ j, η j ≤ (8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * ε j ^ 2 := fun j ↦ by
    have h1 : 4 * (m : ℝ) * ρ j ≤ 8 * (m : ℝ) * ε j ^ 2 := by
      have hm0 : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left (hρ_le j) hm0]
    have h2 : (Nat.choose r 2 : ℝ) / Nat.cast (n j) ≤
        (Nat.choose r 2 : ℝ) * ε j ^ 2 := by
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_left (hn_inv j) (Nat.cast_nonneg (Nat.choose r 2))
      have hc0 : (0 : ℝ) ≤ Nat.choose r 2 := Nat.cast_nonneg _
      have he2 : 0 ≤ ε j ^ 2 := sq_nonneg _
      linarith [mul_nonneg hc0 he2]
    dsimp only [η]
    linarith
  have hη_le_mε : ∀ j, η j ≤ (m : ℝ) * ε j := fun j ↦ by
    have hcoef_ε : (8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * ε j ≤ 1 / 4 := by
      have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hden_pos : 0 < C_scale * ((j : ℝ) + 2) := mul_pos hC_pos (by linarith)
      dsimp only [ε]
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      have hC_ge : 2 * (8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) ≤ C_scale := by
        dsimp only [C_scale]; linarith
      have hc0 : 0 ≤ 8 * (m : ℝ) + (Nat.choose r 2 : ℝ) := by positivity
      nlinarith [hα_le_half, hα_pos, hC_ge, hj2, hc0]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    calc η j ≤ ((8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * ε j) * ε j := by
            linarith [hη_le j, show (8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * ε j ^ 2 =
              ((8 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * ε j) * ε j by ring]
      _ ≤ (1 / 4) * ε j := mul_le_mul_of_nonneg_right hcoef_ε (hε_pos j).le
      _ ≤ (m : ℝ) * ε j := by nlinarith [hε_pos j]
  let δ : ℕ → ℝ := fun j ↦ (m : ℝ) * ε j + η j
  have hδ_lb : ∀ j, (m : ℝ) * ε j ≤ δ j := fun j ↦ by dsimp only [δ]; linarith [hη_nonneg j]
  have hδ_ub : ∀ j, δ j ≤ 2 * (m : ℝ) * ε j := fun j ↦ by
    dsimp only [δ]
    linarith [hη_le_mε j]
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ lt_of_lt_of_le (mul_pos hmR_pos (hε_pos j)) (hδ_lb j)
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun j : ℕ ↦ C_scale * ((j : ℝ) + 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hC_pos
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa [ε] using tendsto_const_nhds.div_atTop hnat
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun j ↦ 2 * (m : ℝ) * ε j) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_const_nhds (x := 2 * (m : ℝ))).mul hε_tendsto
      rwa [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j ↦ (hδ_pos j).le) hδ_ub
  have hP : ∀ mode : CountingMode, ∀ j, HereditaryCountPropWith mode H p (δ j) (G j) := by
    intro mode j
    rw [hereditaryCountPropWith_def]
    intro S
    let _inst : DecidableRel (G j).Adj := decG j
    let _instNE : Nonempty (Fin (n j)) := ⟨⟨0, hn_pos j⟩⟩
    let μj : Measure (Fin (n j)) := uniformOn Set.univ
    let _probJ : IsProbabilityMeasure μj :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let Kj := finBipartiteGraphon (n j) (hn_pos j) p (ε j) (hε_pos j) (hε_lt_α j)
    have hnR_pos : (0 : ℝ) < Nat.cast (n j) := Nat.cast_pos.mpr (hn_pos j)
    have hnr_pos : (0 : ℝ) < (Nat.cast (n j) : ℝ) ^ r := pow_pos hnR_pos r
    have hbridge := abs_hereditaryCountWith_div_sub_weightedHomDensity_le (V := Fin (n j))
      mode H (G j) Kj S
    have hcn_eq : cutNorm μj ((adjGraphon (G j)).toSymmKernel - Kj.toSymmKernel) = ρ j :=
      (hρ_def j).symm
    have hbridge' :
        |(hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
            weightedHomDensityConst μj H Kj ((S : Set (Fin (n j))).indicator 1)| ≤ η j := by
      change |(hereditaryCountWith mode (G j) H S : ℝ) / (Fintype.card (Fin (n j)) : ℝ) ^ r -
          weightedHomDensityConst μj H Kj ((S : Set (Fin (n j))).indicator 1)| ≤
        4 * (m : ℝ) * cutNorm μj ((adjGraphon (G j)).toSymmKernel - Kj.toSymmKernel) +
          (Nat.choose r 2 : ℝ) / (Fintype.card (Fin (n j)) : ℝ) at hbridge
      rw [hcn_eq] at hbridge
      simpa [Fintype.card_fin, η] using hbridge
    have hbal_j : ∑ i : Fin (n j), bipartiteBlockSign (decide (i.val < n j / 2)) = 0 :=
      fin_even_balanced (n j) (hM_even (n j) (hn_dvd j))
    have hK_diff :
        |weightedHomDensityConst μj H Kj ((S : Set (Fin (n j))).indicator 1) -
            p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r| ≤ (m : ℝ) * ε j := by
      have hcount := lemma_counting H Kj (Graphon.const μj ⟨p, hp.1.le, hp.2.le⟩)
        (fun _ ↦ (S : Set (Fin (n j))).indicator 1) (fun _ ↦ measurable_of_finite _)
        (fun _ x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      have hcn := cutNorm_bipartiteBlockGraphon_sub_const
        (fun i : Fin (n j) ↦ decide (i.val < n j / 2)) hbal_j p (ε j) hp (hε_pos j) (hε_lt_α j)
      change cutNorm μj (Kj.toSymmKernel -
        (Graphon.const μj ⟨p, hp.1.le, hp.2.le⟩).toSymmKernel) = ε j / 4 at hcn
      have hconst := weightedHomDensityConst_const_indicator (V := Fin (n j))
        H ⟨p, hp.1.le, hp.2.le⟩ S
      rw [hcn, ← weightedHomDensityConst_def, ← weightedHomDensityConst_def] at hcount
      change |weightedHomDensityConst μj H Kj ((S : Set (Fin (n j))).indicator 1) -
          weightedHomDensityConst (uniformOn Set.univ) H
            (Graphon.const (uniformOn Set.univ) ⟨p, hp.1.le, hp.2.le⟩)
            ((S : Set (Fin (n j))).indicator 1)| ≤ 4 * (H.edgeFinset.card : ℝ) * (ε j / 4) at hcount
      rw [hconst] at hcount
      simp only [Fintype.card_fin] at hcount
      have h4 : 4 * (H.edgeFinset.card : ℝ) * (ε j / 4) = (m : ℝ) * ε j := by
        dsimp only [m]; ring
      simpa [h4, m, r] using hcount
    have htri := abs_sub_le
      ((hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r)
      (weightedHomDensityConst μj H Kj ((S : Set (Fin (n j))).indicator 1))
      (p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r)
    have hdiv_le : |(hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
        p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r| ≤ δ j := by
      dsimp only [δ]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hnr_pos.le
    have hmul' :
        |((hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
            p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r) * (Nat.cast (n j) : ℝ) ^ r| ≤
          δ j * (Nat.cast (n j) : ℝ) ^ r := by
      rwa [abs_mul, abs_of_pos hnr_pos]
    have heq : ((hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
          p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r) * (Nat.cast (n j) : ℝ) ^ r =
        (hereditaryCountWith mode (G j) H S : ℝ) - p ^ m * (S.card : ℝ) ^ r := by
      rw [sub_mul, div_mul_cancel₀ _ hnr_pos.ne', div_pow, mul_assoc,
        div_mul_cancel₀ _ hnr_pos.ne']
    rw [heq] at hmul'
    simpa [Fintype.card_fin, m, r] using hmul'
  have hdisc_theta : ∀ j,
      ((16 * (m : ℝ))⁻¹) * δ j ≤ edgeDiscrepancy (G j) p ∧
        edgeDiscrepancy (G j) p ≤ (3 / 8 : ℝ) * δ j := fun j ↦ by
    let _inst : DecidableRel (G j).Adj := decG j
    let _instNE : Nonempty (Fin (n j)) := ⟨⟨0, hn_pos j⟩⟩
    let μj : Measure (Fin (n j)) := uniformOn Set.univ
    let _probJ : IsProbabilityMeasure μj :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let Kp : Graphon (Fin (n j)) μj := Graphon.const μj ⟨p, hp.1.le, hp.2.le⟩
    let Kj := finBipartiteGraphon (n j) (hn_pos j) p (ε j) (hε_pos j) (hε_lt_α j)
    have hbal_j : ∑ i : Fin (n j), bipartiteBlockSign (decide (i.val < n j / 2)) = 0 :=
      fin_even_balanced (n j) (hM_even (n j) (hn_dvd j))
    have hdisc_eq : edgeDiscrepancy (G j) p =
        cutNorm μj ((adjGraphon (G j)).toSymmKernel - Kp.toSymmKernel) := by
      rw [edgeDiscrepancy_eq_kernelCutNorm]
      have hker : (fun x y : Fin (n j) ↦ adjGraphon (G j) x y - p) =
          ⇑((adjGraphon (G j)).toSymmKernel - Kp.toSymmKernel) := by
        ext x y; simp [Kp]
      rw [hker, kernelCutNorm_toSymmKernel]
    have hKj_cut : cutNorm μj (Kj.toSymmKernel - Kp.toSymmKernel) = ε j / 4 :=
      cutNorm_bipartiteBlockGraphon_sub_const _ hbal_j p (ε j) hp (hε_pos j) (hε_lt_α j)
    have h1 := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub μj
      (adjGraphon (G j)).toSymmKernel Kj.toSymmKernel Kp.toSymmKernel
    have h2 := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub μj
      Kj.toSymmKernel (adjGraphon (G j)).toSymmKernel Kp.toSymmKernel
    rw [cutNorm_sub_rev μj Kj.toSymmKernel (adjGraphon (G j)).toSymmKernel] at h2
    have hρ_eq : cutNorm μj ((adjGraphon (G j)).toSymmKernel - Kj.toSymmKernel) = ρ j :=
      (hρ_def j).symm
    rw [hKj_cut, hρ_eq, ← hdisc_eq] at h1 h2
    have hρ_eight : ρ j ≤ ε j / 8 := by
      calc ρ j ≤ (2 * ε j) * ε j := by
              linarith [hρ_le j, show 2 * ε j ^ 2 = (2 * ε j) * ε j by ring]
        _ ≤ (2 * (1 / 16)) * ε j := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hε_le_16 j) zero_le_two) (hε_pos j).le
        _ = ε j / 8 := by ring
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    constructor
    · calc ((16 * (m : ℝ))⁻¹) * δ j
          ≤ ((16 * (m : ℝ))⁻¹) * (2 * (m : ℝ) * ε j) :=
            mul_le_mul_of_nonneg_left (hδ_ub j) (by positivity)
        _ = ε j / 8 := by field_simp [hmR_pos.ne']; ring
        _ ≤ edgeDiscrepancy (G j) p := by linarith
    · calc edgeDiscrepancy (G j) p ≤ 3 * ε j / 8 := by linarith
        _ ≤ (3 / 8 : ℝ) * ((m : ℝ) * ε j) := by nlinarith [hε_pos j]
        _ ≤ (3 / 8 : ℝ) * δ j := mul_le_mul_of_nonneg_left (hδ_lb j) (by norm_num)
  have hn_o : Filter.Tendsto (fun j ↦ (Nat.cast (n j) : ℝ)⁻¹ / δ j) Filter.atTop (nhds 0) := by
    have hup : Filter.Tendsto (fun j ↦ (2 * (m : ℝ))⁻¹ * ε j) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 * (m : ℝ))⁻¹)).mul hε_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j ↦ div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hδ_pos j).le) (fun j ↦ ?_)
    calc (Nat.cast (n j) : ℝ)⁻¹ / δ j
        ≤ (ε j ^ 2 / 2) / δ j := div_le_div_of_nonneg_right (hn_inv j) (hδ_pos j).le
      _ ≤ (ε j ^ 2 / 2) / ((m : ℝ) * ε j) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hmR_pos (hε_pos j)) (hδ_lb j)
      _ = (2 * (m : ℝ))⁻¹ * ε j := by field_simp [(hε_pos j).ne', hmR_pos.ne']
  exact ⟨n, G, δ, (16 * (m : ℝ))⁻¹, 3 / 8, hn_strict, hn_pos, hδ_pos,
    by positivity, by norm_num, hδ_tendsto, hP, hdisc_theta, hn_o, hdens_err, hdens_rat⟩

end FixedDensityProposition

section JointNonVacuity

/-- Explicit induced `P_4` graph on `Fin 4` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`. -/
def exampleP4Graph : SimpleGraph (Fin 4) where
  Adj i j := (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨
    (i.val = 2 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance instDecidableRelExampleP4Graph : DecidableRel exampleP4Graph.Adj :=
  fun _ _ ↦ by unfold exampleP4Graph; infer_instance

/-- Explicit induced `2K_2` graph on `Fin 4` with edges `{0, 1}` and `{2, 3}`. -/
def exampleTwoK2Graph : SimpleGraph (Fin 4) where
  Adj i j := (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 3) ∨
    (i.val = 3 ∧ j.val = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance instDecidableRelExampleTwoK2Graph : DecidableRel exampleTwoK2Graph.Adj :=
  fun _ _ ↦ by unfold exampleTwoK2Graph; infer_instance

private lemma card_edgeFinset_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by
  have h2 := two_mul_natCard_edgeSet_eq_edgePairCount (SimpleGraph.cycleGraph 4)
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, edgePairCount_def,
    Nat.card_eq_fintype_card] at h2
  have hcard : Fintype.card {p : Fin 4 × Fin 4 // p.1 ∈ (Finset.univ : Finset (Fin 4)) ∧
      p.2 ∈ (Finset.univ : Finset (Fin 4)) ∧ (SimpleGraph.cycleGraph 4).Adj p.1 p.2} =
      ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        fun p : Fin 4 × Fin 4 ↦ (SimpleGraph.cycleGraph 4).Adj p.1 p.2).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2.2⟩⟩
        invFun := fun p ↦ ⟨p.1, Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp p.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h8 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      fun p : Fin 4 × Fin 4 ↦ (SimpleGraph.cycleGraph 4).Adj p.1 p.2).card = 8 := by decide
  omega

/-- Joint intended-domain non-vacuity check on `H = G = SimpleGraph.cycleGraph 4` (`n = 4 ≥ 4`,
`m = 4 ≥ 1`, `p = 1 / 2`), `exampleP4Graph`, and `exampleTwoK2Graph`: simultaneously inhabits
`HereditaryCountPropWith` (positive and negative regimes), `HasInducedC4`, `HasInducedP4`,
`HasInducedTwoK2`, and invokes `lemma_counting`, `lemma_polarization`, `lemma_finitecut`,
`lemma_weighted`, `lemma_operators`, `lemma_fourthtrace`, `lemma_patterns`,
`proposition_sharpness`, and `proposition_fixeddensity`. -/
theorem joint_nonvacuity_cycleFour :
    let H : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let p : ℝ := 1 / 2
    let μ : Measure (Fin 4) := uniformOn Set.univ
    let _prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let U : Fin 4 → Fin 4 → ℝ := fun x y ↦ adjGraphon G x y - p
    H.edgeFinset.card = 4 ∧
      Fintype.card (Fin 4) = 4 ∧
      HasInducedC4 H ∧
      HasInducedP4 exampleP4Graph ∧
      HasInducedTwoK2 exampleTwoK2Graph ∧
      (∀ mode : CountingMode, HereditaryCountPropWith mode H p 1 G) ∧
      ¬ HereditaryCountProp H p (1 / 8192 : ℝ) G ∧
      min p (1 - p) / (4 * Real.sqrt (3 * (Fintype.card (Fin 4) : ℝ))) ≤ edgeDiscrepancy G p ∧
      hereditaryDefect μ H (adjGraphon G) p ≤ 1 + 12 / 4 ∧
      0 ≤ tracePowFour μ U ∧
      tracePowFour μ U ≤ 8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) ∧
      |weightedHomDensity μ H U (fun _ _ ↦ 1)| ≤
        8 * grothendieckConst * (kernelCutNorm μ U) ^ (3 / 2 : ℝ) ∧
      (∃ (n : ℕ → ℕ) (Gs : ∀ j, SimpleGraph (Fin (n j))) (δ : ℕ → ℝ),
        StrictMono n ∧ (∀ j, 0 < δ j) ∧
          (∀ j, HereditaryCountProp H p (δ j) (Gs j)) ∧
          Filter.Tendsto (fun j ↦ edgeDiscrepancy (Gs j) p / δ j) Filter.atTop
            (nhds (((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))⁻¹))) ∧
      (∃ (n : ℕ → ℕ) (Gf : ∀ j, SimpleGraph (Fin (n j))) (δ : ℕ → ℝ) (c₁ c₂ : ℝ),
        StrictMono n ∧ 0 < c₁ ∧ 0 < c₂ ∧
          (∀ j, HereditaryCountProp H p (δ j) (Gf j)) ∧
          (∀ j, c₁ * δ j ≤ edgeDiscrepancy (Gf j) p ∧ edgeDiscrepancy (Gf j) p ≤ c₂ * δ j) ∧
          (∀ j, 2 * (Nat.card (Gf j).edgeSet : ℝ) / ((n j : ℕ) : ℝ) ^ 2 = p)) := by
  let H : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  let p : ℝ := 1 / 2
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [p]
  let μ : Measure (Fin 4) := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let U : Fin 4 → Fin 4 → ℝ := fun x y ↦ adjGraphon G x y - p
  have hH_card : H.edgeFinset.card = 4 := card_edgeFinset_cycleGraph_four
  have hH_ne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hc4 : HasInducedC4 H := ⟨0, 1, 2, 3, by decide⟩
  have hp4 : HasInducedP4 exampleP4Graph := ⟨0, 1, 2, 3, by decide⟩
  have h2k2 : HasInducedTwoK2 exampleTwoK2Graph := ⟨0, 1, 2, 3, by decide⟩
  have hCount_le : ∀ mode : CountingMode, ∀ S : Finset (Fin 4),
      (hereditaryCountWith mode G H S : ℝ) ≤ (4 : ℝ) ^ 4 := by
    intro mode S
    rw [hereditaryCountWith_def]
    have hle : Nat.card {φ : H →g G // (mode = .injective → Function.Injective φ) ∧
        ∀ u, φ u ∈ S} ≤ Fintype.card (Fin 4 → Fin 4) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun φ ↦ (φ.1 : Fin 4 → Fin 4))
        fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hP_one : ∀ mode : CountingMode, HereditaryCountPropWith mode H p 1 G := by
    intro mode; rw [hereditaryCountPropWith_def]; intro S
    have h1 := hCount_le mode S
    have h0 : (0 : ℝ) ≤ hereditaryCountWith mode G H S := Nat.cast_nonneg _
    have hS : (S.card : ℝ) ≤ 4 :=
      by exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ S)
    have hSpow : (S.card : ℝ) ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 4
    rw [hH_card, Fintype.card_fin, one_mul, abs_le]
    have hpm_nn : (0 : ℝ) ≤ p ^ 4 * (S.card : ℝ) ^ 4 := by positivity
    dsimp only [p] at hpm_nn ⊢
    constructor <;> nlinarith
  have hnot_P : ¬ HereditaryCountProp H p (1 / 8192 : ℝ) G := by
    rw [hereditaryCountProp_def, hereditaryCountPropWith_def]
    intro hP
    have hS := hP {0}
    have hzero : hereditaryCountWith .injective G H ({0} : Finset (Fin 4)) = 0 := by
      rw [hereditaryCountWith_def]
      refine Nat.card_eq_zero.mpr (Or.inl ⟨fun φ ↦ ?_⟩)
      have h01 : φ.1 0 = φ.1 1 := (Finset.mem_singleton.mp (φ.2.2 0)).trans
        (Finset.mem_singleton.mp (φ.2.2 1)).symm
      exact absurd (φ.2.1 rfl h01) (by decide)
    rw [hzero, hH_card, Finset.card_singleton, Fintype.card_fin] at hS
    dsimp only [p] at hS
    norm_num at hS
  have hfc := lemma_finitecut G hp
  have hw' : hereditaryDefect μ H (adjGraphon G) p ≤ 1 + 12 / 4 := by
    simpa [Fintype.card_fin] using lemma_weighted .injective H G p 1 hp (hP_one .injective)
  have hpol := (abs_nonneg _).trans (abs_multilinearDefectForm_le_of_hereditaryDefect μ H
    (adjGraphon G) p (1 + 12 / 4) hw' (fun _ _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩))
  have hcnt := (abs_nonneg _).trans (lemma_counting H (adjGraphon G)
    (Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩) (fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun _ _ ↦ by norm_num))
  have hUsymm : ∀ x y, U x y = U y x := fun x y ↦ by dsimp only [U]; rw [(adjGraphon G).symm x y]
  have hUbdd : ∀ x y, |U x y| ≤ 1 := fun x y ↦ by
    dsimp only [U, p]; by_cases hxy : G.Adj x y <;> simp [adjGraphon_apply, hxy] <;> norm_num
  have hop := (integral_nonneg fun x : Fin 4 ↦ abs_nonneg (kernelOp μ U (fun _ ↦ 1) x)).trans
    ((lemma_operators μ U hUsymm hUbdd).1 (fun _ ↦ 1))
  have hft := lemma_fourthtrace μ U hUsymm hUbdd
  have hpat := (lemma_patterns μ H U hUsymm hUbdd (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num)).2 hc4
  have hpat_p4 := (abs_nonneg _).trans ((lemma_patterns μ exampleP4Graph U hUsymm hUbdd
    (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num)).1 (Or.inl hp4))
  have hpat_2k2 := (abs_nonneg _).trans ((lemma_patterns μ exampleTwoK2Graph U hUsymm hUbdd
    (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num)).1 (Or.inr h2k2))
  have hft1 : 0 ≤ tracePowFour μ U := by linarith [hft.1, hpol, hcnt, hop, hpat_p4, hpat_2k2]
  obtain ⟨ns, Gs, δs, hns, _, hδs_pos, _, hPs, _, hlim_s⟩ := proposition_sharpness H hH_ne hp
  obtain ⟨nf, Gf, δf, c₁, c₂, hnf, _, _, hc1, hc2, _, hPf, hθf, _, _, hrat_f⟩ :=
    proposition_fixeddensity H hH_ne hp
  exact ⟨hH_card, Fintype.card_fin 4, hc4, hp4, h2k2, hP_one, hnot_P, hfc, hw', hft1, hft.2, hpat,
    ⟨ns, Gs, δs, hns, hδs_pos, fun j ↦ hPs .injective j, hlim_s⟩,
    ⟨nf, Gf, δf, c₁, c₂, hnf, hc1, hc2, fun j ↦ hPf .injective j, hθf,
      hrat_f ⟨1 / 2, by norm_num [p]⟩⟩⟩

end JointNonVacuity

end Papers.arxiv_2610_39317

end
