module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.Preliminaries

import Papers.arxiv_2606_22828.C10Stability
import Papers.arxiv_2606_22828.ExtraEdges
import Papers.arxiv_2606_22828.PairBadAndPotential
import Papers.arxiv_2606_22828.SixVertexC6Minus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Turán Numbers and Extremal Characterization for $C_{4k+2}^{4-}$

This module completes the formalization of Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`) under
standard Lean axioms by proving Theorem 1.2:

1. **Reduced minimum-degree extremal statement**: `reduced_min_degree_extremal`, combining the
   blowup-removal bridge, $C_6^{4-}$ stability (`stability_tightCycleMinus_six`), maximum
   odd-bipartite partition bounds (`OddPartitionBounds`), and the potential-function contradiction
   (`sum_badPotential_le`, `sum_badPotential_gt_of_triple`) to force `badEdges H V₁ V₂ = ∅` and
   `IsCompleteOddBipartite H`.
2. **Exact Turán number and extremal characterization**:
   `tightCycleMinus_four_k_add_two_extremal_and_turanNumber` and
   `turanNumber_tightCycleMinus_four_k_add_two_and_extremal`, proving via `min_degree_reduction`
   that `singleTuranNumber (tightCycleMinus 4 (4 * k + 2) _) n = b4 n` and every
   $C_{4k+2}^{4-}$-free $4$-graph on `n` vertices with `b4 n` edges is complete odd-bipartite for
   every `k ≥ 1` and all sufficiently large `n`.
3. **Intended-domain non-vacuity checks**: explicit inhabitation and joint-satisfiability
   witnesses on non-degenerate complete odd-bipartite and petal-augmented $4$-graphs.

## Main declarations

- `Papers.arxiv_2606_22828.reduced_min_degree_extremal`
- `Papers.arxiv_2606_22828.tightCycleMinus_four_k_add_two_extremal_and_turanNumber`
- `Papers.arxiv_2606_22828.turanNumber_tightCycleMinus_four_k_add_two_and_extremal`
- `Papers.arxiv_2606_22828.exists_concrete_tightCycleMinus_extremal_witness`
- `Papers.arxiv_2606_22828.exists_concrete_stability_joint_witnesses`
- `Papers.arxiv_2606_22828.exists_concrete_tightCycle_nonextremal_witness`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{SUBSEC:exact-main-proof}` (L1190–1528): `reduced_min_degree_extremal`.
- `\label{THM:main_C_4k+2minus}` (L450–452, L1190–1528):
  `tightCycleMinus_four_k_add_two_extremal_and_turanNumber`,
  `turanNumber_tightCycleMinus_four_k_add_two_and_extremal`.

## Formalization Notes

None.
-/

public section

open Finset Filter

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Potential-function contradiction under minimum-degree hypothesis -/

private lemma sum_triple_badPotential_eq_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    ∑ T ∈ (univ : Finset V).powersetCard 3,
        ∑ E ∈ (badEdges H V₁ V₂).filter (T ⊆ ·), badPotential H V₁ V₂ E =
      4 * ∑ E ∈ badEdges H V₁ V₂, badPotential H V₁ V₂ E := by
  let ℬ := badEdges H V₁ V₂
  have hrew : ∀ T ∈ (univ : Finset V).powersetCard 3,
      (∑ E ∈ ℬ.filter (T ⊆ ·), badPotential H V₁ V₂ E) =
        ∑ E ∈ ℬ, if T ⊆ E then badPotential H V₁ V₂ E else 0 := fun T _ ↦ by
    rw [← sum_filter]
  rw [sum_congr rfl hrew, sum_comm, mul_sum]
  refine sum_congr rfl fun E hE ↦ ?_
  have hE4 := card_eq_four_of_mem_badEdges hE
  rw [← sum_filter]
  have hfilt : ((univ : Finset V).powersetCard 3).filter (· ⊆ E) = E.powersetCard 3 := by
    ext T
    simp [mem_powersetCard, and_comm]
  rw [hfilt, sum_const, card_powersetCard, hE4, show Nat.choose 4 3 = 4 by decide,
    nsmul_eq_mul, Nat.cast_ofNat]

private lemma sum_triple_ten_mul_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    ∑ T ∈ (univ : Finset V).powersetCard 3,
        10 * (#((badEdges H V₁ V₂).filter (T ⊆ ·)) : ℝ) =
      40 * (#(badEdges H V₁ V₂) : ℝ) := by
  let ℬ := badEdges H V₁ V₂
  have hnat : ∑ T ∈ (univ : Finset V).powersetCard 3, #(ℬ.filter (T ⊆ ·)) = 4 * #ℬ := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc ∑ E ∈ ℬ, ∑ T ∈ (univ : Finset V).powersetCard 3, (if T ⊆ E then 1 else 0)
        = ∑ E ∈ ℬ, #(E.powersetCard 3) := sum_congr rfl fun E _ ↦ by
            rw [← card_filter]
            congr 1; ext T; simp [mem_powersetCard, mem_filter, and_comm]
      _ = ∑ E ∈ ℬ, 4 := sum_congr rfl fun E hE ↦ by
            rw [card_powersetCard, card_eq_four_of_mem_badEdges hE]; decide
      _ = 4 * #ℬ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hR : ∑ T ∈ (univ : Finset V).powersetCard 3, (#(ℬ.filter (T ⊆ ·)) : ℝ) = 4 * (#ℬ : ℝ) := by
    exact_mod_cast hnat
  calc ∑ T ∈ (univ : Finset V).powersetCard 3, 10 * (#(ℬ.filter (T ⊆ ·)) : ℝ)
      = 10 * ∑ T ∈ (univ : Finset V).powersetCard 3, (#(ℬ.filter (T ⊆ ·)) : ℝ) := by
          rw [mul_sum]
    _ = 40 * (#ℬ : ℝ) := by rw [hR]; ring

/-- **Reduced minimum-degree extremal theorem**: for every
`k ≥ 1`, there exists `N : ℕ` such that every $C_{4k+2}^{4-}$-free $4$-graph `H` on `n ≥ N`
vertices satisfying `H.minDegree ≥ b4 n - b4 (n - 1)` and `#H.edges ≥ b4 n` is complete
odd-bipartite. -/
theorem reduced_min_degree_extremal.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (H : UniformHypergraph 4 V),
        N ≤ Fintype.card V →
        ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
        b4 (Fintype.card V) - b4 (Fintype.card V - 1) ≤ H.minDegree →
        b4 (Fintype.card V) ≤ #H.edges →
        IsCompleteOddBipartite H := by
  let m : ℕ := 4 * k + 2
  let c₀ : ℝ := (1 / 4 : ℝ) ^ (4 * k - 2) / 20
  have hc₀ : 0 < c₀ := by positivity
  let ε₁ : ℝ := min (1 / 2) (c₀ / 22)
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_lt : ε₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let ε₂ : ℝ := ε₁ ^ 3 / 2
  have hε₂ : 0 < ε₂ := by positivity
  let ε₃ : ℝ := min ((1 / 4 : ℝ) ^ (4 * k - 2) / (4 * (12 + 24 * (m : ℝ)))) (c₀ * ε₂ / 96)
  have hε₃ : 0 < ε₃ := lt_min (by positivity) (by positivity)
  have hconst_lf :
      10 * c₀ + (12 + 24 * (m : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2) := by
    have h1 : 10 * c₀ = (1 / 4 : ℝ) ^ (4 * k - 2) / 2 := by dsimp only [c₀]; ring
    have h2 : (12 + 24 * (m : ℝ)) * ε₃ ≤ (1 / 4 : ℝ) ^ (4 * k - 2) / 4 := by
      have hm_den : 0 < 12 + 24 * (m : ℝ) := by positivity
      have hε₃_le : ε₃ ≤ (1 / 4 : ℝ) ^ (4 * k - 2) / (4 * (12 + 24 * (m : ℝ))) :=
        min_le_left _ _
      calc (12 + 24 * (m : ℝ)) * ε₃
          ≤ (12 + 24 * (m : ℝ)) * ((1 / 4 : ℝ) ^ (4 * k - 2) / (4 * (12 + 24 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left hε₃_le hm_den.le
        _ = (1 / 4 : ℝ) ^ (4 * k - 2) / 4 := by
            field_simp [hm_den.ne']
    have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (4 * k - 2) := by positivity
    linarith
  have hconst_pair : 48 * ε₃ < c₀ * ε₂ := by
    have h1 : ε₃ ≤ c₀ * ε₂ / 96 := min_le_right _ _
    have hp : 0 < c₀ * ε₂ := by positivity
    linarith
  have hconst_pot1 : 10 < (c₀ / ε₁) * (1 - ε₁) := by
    have hε₁_le_half : ε₁ ≤ 1 / 2 := min_le_left _ _
    have hε₁_le_c : ε₁ ≤ c₀ / 22 := min_le_right _ _
    have hdiv : 22 ≤ c₀ / ε₁ := (le_div_iff₀ hε₁).mpr (by linarith)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - ε₁ := by linarith
    nlinarith
  have hconst_pot2 : 2 * ε₂ ≤ ε₁ ^ 3 := by dsimp only [ε₂]; linarith
  obtain ⟨ε₄_v, hε₄_v, α_L, hα_pos, hα_le, N_vm, hvm⟩ :=
    vertex_missing_and_bad_le.{u} hk hε₃
  obtain ⟨ε₄_ps, hε₄_ps, N_ps, hps⟩ := part_size_balance_of_badEdges_le hα_pos hα_le
  let ε₄ : ℝ := min ε₄_v ε₄_ps
  have hε₄ : 0 < ε₄ := lt_min hε₄_v hε₄_ps
  obtain ⟨ρ, hρ, N_stab, hstab⟩ := stability_tightCycleMinus_six.{u} (δ := ε₄ / 2) (by positivity)
  obtain ⟨N_br, hbr⟩ := exists_tightCycleMinus_six_free_subhypergraph.{u} hk hε₄ hρ
  refine ⟨max (max N_vm N_ps) (max (max N_stab N_br) (12 * m + 12)), ?_⟩
  intro V _ _ _ H hn hfree hmindeg hb4
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n :=
      lt_of_lt_of_le (by omega) ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    exact_mod_cast this
  have hn_vm : N_vm ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_ps : N_ps ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_stab : N_stab ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_br : N_br ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_12 : 12 * (4 * k + 2) + 12 ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨H₀, _, hH₀_free, hedit_HH₀, hH₀_dense⟩ := hbr H hn_br hfree hb4
  obtain ⟨TU, hTU_odd, hedit_H₀T⟩ := hstab H₀ hn_stab hH₀_free hH₀_dense
  rcases isCompleteOddBipartite_iff.mp hTU_odd with ⟨U₁, U₂, hU_disj, hU_union, rfl⟩
  have hedit_HT : (H.editDist (oddBipartite 2 U₁ U₂) : ℝ) ≤ ε₄ * (n : ℝ) ^ 4 := by
    have htri : (H.editDist (oddBipartite 2 U₁ U₂) : ℝ) ≤
        (H.editDist H₀ : ℝ) + (H₀.editDist (oddBipartite 2 U₁ U₂) : ℝ) := by
      exact_mod_cast H.editDist_triangle H₀ (oddBipartite 2 U₁ U₂)
    linarith
  obtain ⟨V₁, V₂, hmax⟩ := exists_isMaxOddPartition H
  have hdisj := hmax.disjoint
  have hunion := hmax.union_eq_univ
  obtain ⟨hbad_le, hmiss_le⟩ :=
    max_card_badEdges_missingEdges_le hmax hb4 hU_disj hU_union hedit_HT
  have hbad_ps : (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄_ps * (n : ℝ) ^ 4 :=
    hbad_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hbad_vm : (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄_v * (n : ℝ) ^ 4 :=
    hbad_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hmiss_vm : (#(missingEdges H V₁ V₂) : ℝ) ≤ ε₄_v * (n : ℝ) ^ 4 :=
    hmiss_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  obtain ⟨_, hmin_V⟩ := hps H V₁ V₂ hn_ps hdisj hunion hb4 hbad_ps
  have hV₁ : (n : ℝ) / 3 ≤ (#V₁ : ℝ) := by
    have := hmin_V.trans (min_le_left _ _); linarith
  have hV₂ : (n : ℝ) / 3 ≤ (#V₂ : ℝ) := by
    have := hmin_V.trans (min_le_right _ _); linarith
  have hmiss_v : ∀ v : V,
      (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤ ε₃ * (n : ℝ) ^ 3 := fun v ↦ by
    have hvm_v := hvm H V₁ V₂ hn_vm hfree hb4 hmindeg hmax hbad_vm hmiss_vm v
    rw [setCodegree_singleton]
    have hle_nat : #(missingEdges H V₁ V₂ |>.filter (v ∈ ·)) ≤
        #(missingEdges H V₁ V₂ |>.filter (v ∈ ·)) +
          #(badEdges H V₁ V₂ |>.filter (v ∈ ·)) := Nat.le_add_right _ _
    exact (Nat.cast_le.mpr hle_nat).trans hvm_v
  have hℬ_empty : badEdges H V₁ V₂ = ∅ := by
    by_contra hne
    have hℬ_ne : (badEdges H V₁ V₂).Nonempty := nonempty_iff_ne_empty.mpr hne
    rcases hℬ_ne with ⟨E₀, hE₀⟩
    have hE₀4 := card_eq_four_of_mem_badEdges hE₀
    have hpow_pos : 0 < #(E₀.powersetCard 3) := by
      rw [card_powersetCard, hE₀4]; decide
    rcases card_pos.mp hpow_pos with ⟨T₀, hT₀⟩
    have hT₀_sub : T₀ ⊆ E₀ := (mem_powersetCard.mp hT₀).1
    have hT₀3 : #T₀ = 3 := (mem_powersetCard.mp hT₀).2
    have hT₀_univ : T₀ ∈ (univ : Finset V).powersetCard 3 :=
      mem_powersetCard.mpr ⟨subset_univ T₀, hT₀3⟩
    have hT₀_ne : ((badEdges H V₁ V₂).filter (T₀ ⊆ ·)).Nonempty :=
      ⟨E₀, mem_filter.mpr ⟨hE₀, hT₀_sub⟩⟩
    have hle_all : ∀ T ∈ (univ : Finset V).powersetCard 3,
        10 * (#((badEdges H V₁ V₂).filter (T ⊆ ·)) : ℝ) ≤
          ∑ E ∈ (badEdges H V₁ V₂).filter (T ⊆ ·), badPotential H V₁ V₂ E := by
      intro T hT
      by_cases hTn : ((badEdges H V₁ V₂).filter (T ⊆ ·)).Nonempty
      · exact (sum_badPotential_gt_of_triple hk hc₀ hε₁ hε₁_lt hε₂ hε₃ hconst_lf hconst_pair
          hconst_pot1 hconst_pot2 hn_12 hfree hdisj hunion hV₁ hV₂ hmiss_v
          (mem_powersetCard.mp hT).2 hTn).le
      · rw [not_nonempty_iff_eq_empty.mp hTn, card_empty, sum_empty]; norm_num
    have hlt_T₀ :
        10 * (#((badEdges H V₁ V₂).filter (T₀ ⊆ ·)) : ℝ) <
          ∑ E ∈ (badEdges H V₁ V₂).filter (T₀ ⊆ ·), badPotential H V₁ V₂ E :=
      sum_badPotential_gt_of_triple hk hc₀ hε₁ hε₁_lt hε₂ hε₃ hconst_lf hconst_pair
        hconst_pot1 hconst_pot2 hn_12 hfree hdisj hunion hV₁ hV₂ hmiss_v hT₀3 hT₀_ne
    have hsum_lt := sum_lt_sum hle_all ⟨T₀, hT₀_univ, hlt_T₀⟩
    rw [sum_triple_ten_mul_card_eq, sum_triple_badPotential_eq_four_mul] at hsum_lt
    have hpot_hi := sum_badPotential_le H V₁ V₂
    have hlt_BM : (#(badEdges H V₁ V₂) : ℝ) < (#(missingEdges H V₁ V₂) : ℝ) := by linarith
    have hlt_BM_nat : #(badEdges H V₁ V₂) < #(missingEdges H V₁ V₂) := by exact_mod_cast hlt_BM
    have hT_le_b4 : #(oddBipartite 2 V₁ V₂).edges ≤ b4 n :=
      card_edges_le_b4_of_isCompleteOddBipartite
        (isCompleteOddBipartite_iff.mpr ⟨V₁, V₂, hdisj, hunion, rfl⟩)
    have hdecomp := card_edges_add_card_missingEdges_eq H V₁ V₂
    omega
  have hT_le_b4 : #(oddBipartite 2 V₁ V₂).edges ≤ b4 n :=
    card_edges_le_b4_of_isCompleteOddBipartite
      (isCompleteOddBipartite_iff.mpr ⟨V₁, V₂, hdisj, hunion, rfl⟩)
  have hdecomp := card_edges_add_card_missingEdges_eq H V₁ V₂
  have hℬ0 : #(badEdges H V₁ V₂) = 0 := by rw [hℬ_empty, card_empty]
  have hℳ0 : #(missingEdges H V₁ V₂) = 0 := by omega
  have hℳ_empty : missingEdges H V₁ V₂ = ∅ := card_eq_zero.mp hℳ0
  have hsub₁ : H.edges ⊆ (oddBipartite 2 V₁ V₂).edges := sdiff_eq_empty_iff_subset.mp <| by
    rw [← badEdges_def, hℬ_empty]
  have hsub₂ : (oddBipartite 2 V₁ V₂).edges ⊆ H.edges := sdiff_eq_empty_iff_subset.mp <| by
    rw [← missingEdges_def, hℳ_empty]
  exact isCompleteOddBipartite_iff.mpr
    ⟨V₁, V₂, hdisj, hunion, by ext e; exact ⟨fun h ↦ hsub₁ h, fun h ↦ hsub₂ h⟩⟩

/-! ### 2. Main exact Turán theorem for $C_{4k+2}^{4-}$ -/

/-- Strengthened **Theorem 1.2**: for every `k ≥ 1`, there exists
`N₀ : ℕ` such that for all `n ≥ N₀`, `ex(n, C_{4k+2}^{4-}) = b4 n`, and every
$C_{4k+2}^{4-}$-free $4$-graph `H` on `n` vertices with `#H.edges ≥ b4 n` is complete odd-bipartite
with `#H.edges = b4 n`. -/
theorem tightCycleMinus_four_k_add_two_extremal_and_turanNumber.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ,
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
        b4 (Fintype.card V) ≤ #H.edges →
        IsCompleteOddBipartite H ∧ #H.edges = b4 (Fintype.card V)) ∧
      (∀ n ≥ N₀,
        singleTuranNumber (tightCycleMinus 4 (4 * k + 2) (by omega)) n = b4 n) :=
  min_degree_reduction.{u} hk (reduced_min_degree_extremal.{u} hk)

/-- **Theorem 1.2**: for every `k ≥ 1`, for all sufficiently large
`n`, `ex(n, C_{4k+2}^{4-}) = b4 n`, and every $C_{4k+2}^{4-}$-free $4$-graph on `n` vertices with
`b4 n` edges is complete odd-bipartite. -/
theorem turanNumber_tightCycleMinus_four_k_add_two_and_extremal.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ,
      (∀ n ≥ N₀,
        singleTuranNumber (tightCycleMinus 4 (4 * k + 2) (by omega)) n = b4 n) ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
        #H.edges = b4 (Fintype.card V) →
        IsCompleteOddBipartite H) := by
  obtain ⟨N₀, hchar, hnum⟩ := tightCycleMinus_four_k_add_two_extremal_and_turanNumber.{u} hk
  exact ⟨N₀, hnum, fun H hn hfree hcard ↦ (hchar H hn hfree hcard.ge).1⟩

/-! ### 3. Concrete intended-domain non-vacuity checks -/

private lemma pos_b4_of_four_le {n : ℕ} (hn : 4 ≤ n) : 0 < b4 n := by
  have h1 : 0 < b4PartCount n 1 := by
    rw [b4PartCount_def]
    have hch : 0 < (n - 1).choose 3 := Nat.choose_pos (by omega)
    omega
  exact h1.trans_le (b4PartCount_le_b4 (by omega))

/-- Intended-domain non-vacuity for `turanNumber_tightCycleMinus_four_k_add_two_and_extremal`:
for every `k ≥ 1` and every `n ≥ max N₀ 4`, there exists a genuine non-empty complete
odd-bipartite $4$-graph `G` on `Fin n` satisfying every hypothesis and conclusion simultaneously
(`#G.edges = b4 n`, `0 < #G.edges`, $C_{4k+2}^{4-}$-freeness, and `IsCompleteOddBipartite G`). -/
theorem exists_concrete_tightCycleMinus_extremal_witness {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ,
      (∀ n ≥ N₀,
        singleTuranNumber (tightCycleMinus 4 (4 * k + 2) (by omega)) n = b4 n) ∧
      ∀ n ≥ max N₀ 4, ∃ G : UniformHypergraph 4 (Fin n),
        ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G ∧
        0 < #G.edges ∧ #G.edges = b4 n ∧ IsCompleteOddBipartite G := by
  obtain ⟨N₀, hnum, hchar⟩ := turanNumber_tightCycleMinus_four_k_add_two_and_extremal.{0} hk
  refine ⟨N₀, hnum, fun n hn ↦ ?_⟩
  obtain ⟨G, hG_odd, hG_card⟩ := exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n)
  rw [Fintype.card_fin] at hG_card
  have hn4 : 4 ≤ n := (le_max_right N₀ 4).trans hn
  have hpos : 0 < #G.edges := hG_card.symm ▸ pos_b4_of_four_le hn4
  have hfree := not_embeds_tightCycleMinus_of_isCompleteOddBipartite hk hG_odd
  exact ⟨G, hfree, hpos, hG_card, hchar G (by simpa using (le_max_left N₀ 4).trans hn) hfree
    (by simpa using hG_card)⟩

/-- Intended-domain joint-satisfiability check for both stability theorems
(`stability_tightCycleMinus_six` and `tightCycle_four_k_add_two_turanDensity_and_stability`):
at `δ = 1 / 100`, an explicit extremal odd-bipartite $4$-graph on `Fin n` jointly realizes all
freeness, density, and size hypotheses with `0 < #G.edges`. -/
theorem exists_concrete_stability_joint_witnesses {k : ℕ} (hk : 2 ≤ k) :
    singleTuranDensity (tightCycle 4 (4 * k + 2) (by omega)) = 1 / 2 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∃ n ≥ N₀, ∃ G : UniformHypergraph 4 (Fin n),
        0 < #G.edges ∧
        ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds G ∧
        ¬ (tightCycleMinus 4 6 (by decide)).Embeds G ∧
        (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (#G.edges : ℝ) ∧
        IsCompleteOddBipartite G := by
  obtain ⟨hpi, hstab⟩ := tightCycle_four_k_add_two_turanDensity_and_stability.{0} hk
  obtain ⟨ε₁, hε₁, N₁, hC⟩ := hstab (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨ε₂, hε₂, N₂, hC6⟩ := stability_tightCycleMinus_six.{0} (by norm_num : (0 : ℝ) < 1 / 100)
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  rcases eventually_atTop.mp (tendsto_b4_div_choose.eventually
    (lt_mem_nhds (by linarith : (1 / 2 - ε / 2 : ℝ) < 1 / 2))) with ⟨N_b4, hb4⟩
  let n : ℕ := max 6 (max N₁ (max N₂ N_b4))
  obtain ⟨G, hG_odd, hG_card⟩ := exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n)
  rw [Fintype.card_fin] at hG_card
  have hn6 : 6 ≤ n := le_max_left _ _
  have hpos : 0 < #G.edges := hG_card.symm ▸ pos_b4_of_four_le (by omega)
  have hndvd : ¬ 4 ∣ (4 * k + 2) := by omega
  rcases isCompleteOddBipartite_iff.mp hG_odd with ⟨X, Y, hdisj, hunion, rfl⟩
  have hG_odd' : IsCompleteOddBipartite (oddBipartite 2 X Y) :=
    isCompleteOddBipartite_iff.mpr ⟨X, Y, hdisj, hunion, rfl⟩
  have hfree_C := not_embeds_tightCycle_oddBipartite_of_not_dvd (by omega) hndvd X Y
  have hfree_C6 := not_embeds_tightCycleMinus_oddBipartite (k := 1) (by decide) X Y
  have hch4_pos : (0 : ℝ) < (n.choose 4 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdense : (1 / 2 - ε) * (n.choose 4 : ℝ) ≤ (#(oddBipartite 2 X Y).edges : ℝ) := by
    have h1 := ((lt_div_iff₀ hch4_pos).mp
      (hb4 n ((le_max_right N₂ _).trans ((le_max_right N₁ _).trans (le_max_right 6 _))))).le
    rw [hG_card]
    have hsub : (1 / 2 - ε) ≤ (1 / 2 - ε / 2) := by linarith
    calc (1 / 2 - ε) * (n.choose 4 : ℝ)
        ≤ (1 / 2 - ε / 2) * (n.choose 4 : ℝ) := mul_le_mul_of_nonneg_right hsub hch4_pos.le
      _ ≤ (b4 n : ℝ) := h1
  refine ⟨hpi, ε, hε, max N₁ N₂, n, by dsimp [n]; omega,
    oddBipartite 2 X Y, hpos, hfree_C, hfree_C6, hdense, hG_odd'⟩

/-- Intended-domain witness for Section 5: for every
`k ≥ 1` and all sufficiently large `n`, there exists a $C_{4k+2}^4$-free $4$-graph `H` on `Fin n`
having strictly more than `b4 n` edges (hence not complete odd-bipartite). -/
theorem exists_concrete_tightCycle_nonextremal_witness {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ H : UniformHypergraph 4 (Fin n),
      ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds H ∧
      b4 n < #H.edges ∧
      ¬ IsCompleteOddBipartite H := by
  obtain ⟨c, hc, N₀, hV⟩ := exists_tightCycle_free_extra_edges.{0} hk
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  rcases exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n) with ⟨G, hG, hb4⟩
  rcases isCompleteOddBipartite_iff.mp hG with ⟨A, B, hdisj, hunion, rfl⟩
  obtain ⟨H, _, hfree, hge⟩ := hV (V := Fin n) (by simpa using (le_max_left N₀ 1).trans hn)
    hdisj hunion hb4
  rw [Fintype.card_fin] at hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast ((le_max_right N₀ 1).trans hn)
  have hlt_R : (b4 n : ℝ) < (#H.edges : ℝ) := by linarith [mul_pos hc hn_pos]
  have hlt : b4 n < #H.edges := by exact_mod_cast hlt_R
  refine ⟨H, hfree, hlt, fun hodd ↦ ?_⟩
  have hle := card_edges_le_b4_of_isCompleteOddBipartite hodd
  rw [Fintype.card_fin] at hle
  omega

end Papers.arxiv_2606_22828
