module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Oleg Pikhurko, Mingyuan Rong,
   Shumin Sun, "Rational codegree Turán density of hypergraphs", arXiv:2601.00758,
   https://arxiv.org/abs/2601.00758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00758.Defs

import PaperLib.Probability.Concentration.Serfling
import PaperLib.Probability.Concentration.UniformSubset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mubayi–Zhao Subsampling and Probabilistic Coloring Bounds

Formalization of the probabilistic subsampling and coloring tools required by
Jun Gao, Oleg Pikhurko, Mingyuan Rong, and Shumin Sun, *Rational codegree Turán density of
hypergraphs* (`arXiv:2601.00758`), under standard Lean axioms:

1. **Mubayi–Zhao subsampling lemma (`lem:sub-large-co`, `main.tex:269-273`)**: proved via
   Serfling's finite-population without-replacement lower-tail inequality
   `ProbabilityTheory.powersetCard_serfling_lower_tail`.
2. **Half-density Boolean-coloring tail bound**: an exponential tail bound on balanced mismatch
   counts for random `Bool`-colorings `g : Ω → Bool` over disjoint injective `T₁` and reference
   `ref` maps, used in `prop:MZ1`.

## Main declarations

- `Papers.arxiv_2601_00758.subLargeCodegree_count`
- `Papers.arxiv_2601_00758.exists_subhypergraph_minCodegree_gt`
- `Papers.arxiv_2601_00758.card_boolFun_mismatch_lt_le`

## Source correspondence

All references are to `main.tex` (`arXiv:2601.00758`):

- Lemma (`lem:sub-large-co`, `main.tex:269-273`): `subLargeCodegree_count`,
  `exists_subhypergraph_minCodegree_gt`.
- Probabilistic coloring tail (used in `prop:MZ1`, `main.tex:567-570`):
  `card_boolFun_mismatch_lt_le`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti.UniformHypergraph

namespace Papers.arxiv_2601_00758

/-! ### 1. Mubayi–Zhao Subsampling Lemma (`lem:sub-large-co`) -/

section Subsampling

private lemma choose_mul_choose_sub_eq_mul_choose {n m t : ℕ} (htm : t ≤ m) (hm : m ≤ n) :
    n.choose m * m.choose t = n.choose t * (n - t).choose (m - t) := by
  have hpos : 0 < t.factorial * (m - t).factorial * (n - m).factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc n.choose m * m.choose t * (t.factorial * (m - t).factorial * (n - m).factorial)
      = n.choose m * (m.choose t * t.factorial * (m - t).factorial) * (n - m).factorial := by ring
    _ = n.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial htm, Nat.choose_mul_factorial_mul_factorial hm]
    _ = n.choose t * t.factorial * (n - t).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (htm.trans hm)).symm
    _ = n.choose t * t.factorial * ((n - t).choose (m - t) * (m - t).factorial *
          ((n - t) - (m - t)).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hm t)]
    _ = n.choose t * (n - t).choose (m - t) *
          (t.factorial * (m - t).factorial * (n - m).factorial) := by
          rw [show (n - t) - (m - t) = n - m by omega]; ring

private lemma card_neighborhood_restrict_sdiff {k n : ℕ} (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k (Fin n)) (S : Finset (Fin n)) (T_sub : Finset ↥S)
    (hT : #T_sub = k - 1) :
    (G.restrict S).codegree T_sub =
      #(G.neighborhood (T_sub.map (Function.Embedding.subtype _)) ∩
        (S \ T_sub.map (Function.Embedding.subtype _))) := by
  let T : Finset (Fin n) := T_sub.map (Function.Embedding.subtype _)
  have hT_card : #T = k - 1 := by rw [card_map, hT]
  rw [← (G.restrict S).card_neighborhood_eq_codegree hk hT]
  refine card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun x hx ↦ ?_)
  · have hv_mem := ((G.restrict S).mem_neighborhood_iff_insert hk hT).mp hv
    have hvT : v.1 ∉ T := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨w, hw, hwv⟩
      exact hv_mem.1 (Subtype.ext hwv ▸ hw)
    have hins : insert v.1 T ∈ G.edges := by
      have himg : (insert v T_sub).map (Function.Embedding.subtype _) = insert v.1 T := by
        simp [T]
      exact himg ▸ mem_edges_restrict_iff.mp hv_mem.2
    exact mem_inter.mpr ⟨(G.mem_neighborhood_iff_insert hk hT_card).mpr ⟨hvT, hins⟩,
      mem_sdiff.mpr ⟨v.2, hvT⟩⟩
  · rcases mem_inter.mp hx with ⟨hxN, hxS⟩
    rcases mem_sdiff.mp hxS with ⟨hxS', hxT⟩
    have hx_mem := (G.mem_neighborhood_iff_insert hk hT_card).mp hxN
    refine ⟨⟨x, hxS'⟩, ((G.restrict S).mem_neighborhood_iff_insert hk hT).mpr ⟨?_, ?_⟩, rfl⟩
    · intro h
      exact hxT (Finset.mem_map.mpr ⟨⟨x, hxS'⟩, h, rfl⟩)
    · rw [mem_edges_restrict_iff]
      have himg : (insert ⟨x, hxS'⟩ T_sub).map (Function.Embedding.subtype _) = insert x T := by
        simp [T]
      exact himg ▸ hx_mem.2

/-- **Mubayi–Zhao subsampling lemma (`lem:sub-large-co`, `main.tex:269-273`)**: for `2 ≤ k`,
`0 < δ`, `0 < α` with `α + δ < 1`, and `subLargeCodegreeThreshold k δ ≤ m ≤ n`, any `k`-graph `G` on
`Fin n` with `(α + δ) * n ≤ G.minCodegree` has at least `(1 / 2) * n.choose m` subsets `S` of size
`m` satisfying `α * m < (G.restrict S).minCodegree`. -/
theorem subLargeCodegree_count {k n m : ℕ} (hk : 2 ≤ k)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hsum : α + δ < 1)
    (hm : subLargeCodegreeThreshold k δ ≤ m) (hmn : m ≤ n)
    (G : TauCeti.UniformHypergraph k (Fin n))
    (hdeg : (α + δ) * (n : ℝ) ≤ (G.minCodegree : ℝ)) :
    (1 / 2 : ℝ) * ((n.choose m : ℕ) : ℝ) ≤
      (#(((univ : Finset (Fin n)).powersetCard m).filter fun S ↦
        α * (m : ℝ) < ((G.restrict S).minCodegree : ℝ)) : ℝ) := by
  classical
  have hspec := subLargeCodegreeThreshold_spec hδ hm
  have hδ1 : δ < 1 := by linarith
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hm_real_gt : 2 * ((k : ℝ) - 1) < (m : ℝ) := by
    have hdiv : 2 * ((k : ℝ) - 1) < 2 * ((k : ℝ) - 1) / δ :=
      (lt_div_iff₀ hδ).mpr (by nlinarith)
    exact hdiv.trans_le hspec.1
  have hm_ge : 2 * (k - 1) ≤ m := by
    have hlt : ((2 * (k - 1) : ℕ) : ℝ) < (m : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast
      rw [hk1]
      exact hm_real_gt
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hkm1_le_m : k - 1 ≤ m := by omega
  let s : ℕ := m - (k - 1)
  have hs1 : 1 ≤ s := by omega
  have hsm : s ≤ m := Nat.sub_le _ _
  have hmn_pos : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hmn_pos
  have hs_real_eq : (s : ℝ) = (m : ℝ) - ((k : ℝ) - 1) := by
    rw [Nat.cast_sub hkm1_le_m, Nat.cast_sub (by omega), Nat.cast_one]
  have hs_real_ge : (1 - δ / 2) * (m : ℝ) ≤ (s : ℝ) := by
    have hmul : 2 * ((k : ℝ) - 1) ≤ δ * (m : ℝ) := by
      linarith [(div_le_iff₀ hδ).mp hspec.1]
    linarith
  have hm_eq_exp : (m : ℝ) - (k : ℝ) + 1 = (s : ℝ) := by linarith
  let bad := ((univ : Finset (Fin n)).powersetCard m).filter fun S ↦
    ((G.restrict S).minCodegree : ℝ) ≤ α * (m : ℝ)
  let good := ((univ : Finset (Fin n)).powersetCard m).filter fun S ↦
    α * (m : ℝ) < ((G.restrict S).minCodegree : ℝ)
  let badQ := fun T : Finset (Fin n) ↦
    (((univ : Finset (Fin n)) \ T).powersetCard s).filter fun Q ↦
      (#(G.neighborhood T ∩ Q) : ℝ) ≤ α * (m : ℝ)
  have hbad_sub : bad ⊆ ((univ : Finset (Fin n)).powersetCard (k - 1)).biUnion
      fun T ↦ (badQ T).image (· ∪ T) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSm, hS_le⟩
    rcases mem_powersetCard.mp hSm with ⟨_, hScard⟩
    have hcardS : k - 1 ≤ Fintype.card ↥S := by rw [Fintype.card_coe, hScard]; exact hkm1_le_m
    obtain ⟨T_sub, hT_sub_card, hT_sub_eq⟩ := exists_codegree_eq_minCodegree (G.restrict S) hcardS
    let T : Finset (Fin n) := T_sub.map (Function.Embedding.subtype _)
    have hT_card : #T = k - 1 := by rw [card_map, hT_sub_card]
    have hT_mem : T ∈ (univ : Finset (Fin n)).powersetCard (k - 1) :=
      mem_powersetCard.mpr ⟨subset_univ T, hT_card⟩
    have hTS : T ⊆ S := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hQ_mem : S \ T ∈ ((univ : Finset (Fin n)) \ T).powersetCard s := by
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) subset_rfl, ?_⟩
      rw [card_sdiff_of_subset hTS, hScard, hT_card]
    have hcodeg_eq : (G.restrict S).minCodegree = #(G.neighborhood T ∩ (S \ T)) := by
      rw [← hT_sub_eq]
      exact card_neighborhood_restrict_sdiff (by omega) G S T_sub hT_sub_card
    have hQ_bad : S \ T ∈ badQ T := mem_filter.mpr ⟨hQ_mem, by simpa [← hcodeg_eq] using hS_le⟩
    exact mem_biUnion.mpr ⟨T, hT_mem, mem_image.mpr ⟨S \ T, hQ_bad, sdiff_union_of_subset hTS⟩⟩
  have hper_T : ∀ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1),
      (#(badQ T) : ℝ) ≤
        (((n - (k - 1)).choose s : ℕ) : ℝ) * Real.exp (-δ ^ 2 * (s : ℝ) / 12) := by
    intro T hT
    have hT_card : #T = k - 1 := (mem_powersetCard.mp hT).2
    let A : Finset (Fin n) := univ \ T
    have hA_card : #A = n - (k - 1) := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT_card]
    have hsA : s ≤ #A := by rw [hA_card]; omega
    let x : Fin n → ℝ := fun u ↦ if u ∈ G.neighborhood T then 1 else 0
    have hx_bounds : ∀ u ∈ A, (0 : ℝ) ≤ x u ∧ x u ≤ 1 := fun u _ ↦ by
      dsimp only [x]
      split_ifs <;> norm_num
    have hnbd_sub_A : G.neighborhood T ⊆ A := fun u hu ↦
      mem_sdiff.mpr ⟨mem_univ u, Finset.disjoint_left.mp (G.disjoint_neighborhood T) hu⟩
    have hsum_A : ∑ u ∈ A, x u = (#(G.neighborhood T) : ℝ) := by
      have hflt : A.filter (· ∈ G.neighborhood T) = G.neighborhood T := by
        ext u
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hu ↦ hnbd_sub_A hu
      simp only [x, sum_boole, hflt]
    have hnbd_ge : (α + δ) * (n : ℝ) ≤ (#(G.neighborhood T) : ℝ) := by
      have hmin : G.minCodegree ≤ #(G.neighborhood T) := by
        rw [G.card_neighborhood_eq_codegree (by omega) hT_card]
        exact G.minCodegree_le_codegree hT_card
      exact hdeg.trans (by exact_mod_cast hmin)
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_le_n : (#A : ℝ) ≤ (n : ℝ) := by rw [hA_card]; exact_mod_cast Nat.sub_le n (k - 1)
    let μ : ℝ := (∑ u ∈ A, x u) / (#A : ℝ)
    have hμ_ge : α + δ ≤ μ := by
      dsimp only [μ]
      rw [hsum_A, le_div_iff₀ hA_pos]
      have hnn : 0 ≤ α + δ := by linarith
      exact (mul_le_mul_of_nonneg_left hA_le_n hnn).trans hnbd_ge
    have hsμ_ge : (α + δ / 2) * (m : ℝ) ≤ (s : ℝ) * μ := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : (α + δ / 2) * (m : ℝ) ≤ (1 - δ / 2) * (m : ℝ) * (α + δ) := by
        have hextra : 0 ≤ (δ / 2) * (1 - (α + δ)) * (m : ℝ) := by
          have : 0 ≤ 1 - (α + δ) := by linarith
          positivity
        linarith
      have h2 : (1 - δ / 2) * (m : ℝ) * (α + δ) ≤ (s : ℝ) * (α + δ) :=
        mul_le_mul_of_nonneg_right hs_real_ge (by linarith)
      have h3 : (s : ℝ) * (α + δ) ≤ (s : ℝ) * μ :=
        mul_le_mul_of_nonneg_left hμ_ge (Nat.cast_nonneg s)
      exact h1.trans (h2.trans h3)
    let r : ℝ := (δ / 2) * (s : ℝ)
    have hr_nn : 0 ≤ r := by positivity
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    let _ : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ ↦ trivial⟩
    have hserf := ProbabilityTheory.powersetCard_serfling_lower_tail
      (A := A) (s := s) hs1 hsA (x := x) (a := 0) (b := 1) zero_le_one hx_bounds hr_nn
    have hbad_sub_tail : (badQ T : Set (Finset (Fin n))) ⊆
        (A.powersetCard s : Set (Finset (Fin n))) ∩
          {Q | (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)) ≤ -r} := by
      intro Q hQ
      rcases mem_filter.mp (mem_coe.mp hQ) with ⟨hQs, hQ_le⟩
      refine ⟨mem_coe.mpr hQs, ?_⟩
      have hQA : Q ⊆ A := (mem_powersetCard.mp hQs).1
      have hsum_Q : ∑ u ∈ Q, x u = (#(G.neighborhood T ∩ Q) : ℝ) := by
        have hflt : Q.filter (· ∈ G.neighborhood T) = G.neighborhood T ∩ Q := by
          ext u
          simp [and_comm]
        simp only [x, sum_boole, hflt]
      have hsm_le : r ≤ (δ / 2) * (m : ℝ) := by
        dsimp only [r]
        have : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
        nlinarith
      dsimp only [Set.mem_ofPred_eq]
      change ∑ u ∈ Q, x u - (s : ℝ) * μ ≤ -r
      rw [hsum_Q]
      linarith
    have hset_eq : (A.powersetCard s : Set (Finset (Fin n))) ∩
        (badQ T : Set (Finset (Fin n))) = (badQ T : Set (Finset (Fin n))) := by
      ext Q
      simp only [Set.mem_inter_iff, mem_coe, and_iff_right_iff_imp]
      exact fun hQ ↦ (mem_filter.mp hQ).1
    have hset_fin : A.powersetCard s ∩ badQ T = badQ T := inter_eq_right.mpr (filter_subset _ _)
    have hreal_bad : (ProbabilityTheory.uniformOn (A.powersetCard s : Set (Finset (Fin n)))).real
        (badQ T : Set (Finset (Fin n))) =
        (#(badQ T) : ℝ) / (((n - (k - 1)).choose s : ℕ) : ℝ) := by
      rw [MeasureTheory.Measure.real_def,
        ← ProbabilityTheory.uniformOn_inter_self (A.powersetCard s).finite_toSet,
        hset_eq, ProbabilityTheory.uniformOn_apply_finset, hset_fin,
        card_powersetCard, hA_card, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
    have hmeas_le : (#(badQ T) : ℝ) / (((n - (k - 1)).choose s : ℕ) : ℝ) ≤
        Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - 0) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
      rw [← hreal_bad]
      refine (MeasureTheory.measureReal_mono hbad_sub_tail
        (MeasureTheory.measure_ne_top _ _)).trans ?_
      rw [MeasureTheory.Measure.real_def,
        ProbabilityTheory.uniformOn_inter_self (A.powersetCard s).finite_toSet]
      exact hserf
    have hfac_pos : 0 < 1 - ((s : ℝ) - 1) / (#A : ℝ) := by
      rw [sub_pos, div_lt_one hA_pos]
      have hsA_r : (s : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hsA
      linarith
    have hfac_le : 1 - ((s : ℝ) - 1) / (#A : ℝ) ≤ 1 := by
      rw [sub_le_self_iff]
      have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      exact div_nonneg (by linarith) hA_pos.le
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hden_le : (s : ℝ) * (1 - 0) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)) ≤ (s : ℝ) := by
      have : (1 - 0 : ℝ) ^ 2 = 1 := by norm_num
      rw [this, mul_one]
      nlinarith
    have hden_pos : 0 < (s : ℝ) * (1 - 0) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)) := by
      have : (1 - 0 : ℝ) ^ 2 = 1 := by norm_num
      rw [this, mul_one]
      exact mul_pos hs_pos hfac_pos
    have hexp_le : -2 * r ^ 2 / ((s : ℝ) * (1 - 0) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ))) ≤
        -δ ^ 2 * (s : ℝ) / 12 := by
      have hdiv_le : -2 * r ^ 2 / ((s : ℝ) * (1 - 0) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ))) ≤
          -2 * r ^ 2 / (s : ℝ) := by
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hmid : -2 * r ^ 2 / (s : ℝ) = -δ ^ 2 * (s : ℝ) / 2 := by
        dsimp only [r]
        field_simp [hs_pos.ne']
      have htail : -δ ^ 2 * (s : ℝ) / 2 ≤ -δ ^ 2 * (s : ℝ) / 12 := by
        have hsq : 0 ≤ δ ^ 2 * (s : ℝ) := by positivity
        linarith
      exact hdiv_le.trans (hmid ▸ htail)
    have hch_pos : (0 : ℝ) < (((n - (k - 1)).choose s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact ((div_le_iff₀ hch_pos).mp (hmeas_le.trans (Real.exp_le_exp.mpr hexp_le))).trans_eq
      (mul_comm _ _)
  have hbad_card_le : (#bad : ℝ) ≤ (1 / 2 : ℝ) * ((n.choose m : ℕ) : ℝ) := by
    have hbad_nat : #bad ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1), #(badQ T) := by
      refine (card_le_card hbad_sub).trans (card_biUnion_le.trans (sum_le_sum fun T _ ↦ ?_))
      exact card_image_le
    have hbad_real : (#bad : ℝ) ≤
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1), (#(badQ T) : ℝ) := by
      exact_mod_cast hbad_nat
    have hsum_le : ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1), (#(badQ T) : ℝ) ≤
        ((n.choose (k - 1) : ℕ) : ℝ) * (((n - (k - 1)).choose s : ℕ) : ℝ) *
          Real.exp (-δ ^ 2 * (s : ℝ) / 12) := by
      calc ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1), (#(badQ T) : ℝ)
          ≤ ∑ _T ∈ (univ : Finset (Fin n)).powersetCard (k - 1),
              (((n - (k - 1)).choose s : ℕ) : ℝ) * Real.exp (-δ ^ 2 * (s : ℝ) / 12) :=
            sum_le_sum hper_T
        _ = ((n.choose (k - 1) : ℕ) : ℝ) * (((n - (k - 1)).choose s : ℕ) : ℝ) *
              Real.exp (-δ ^ 2 * (s : ℝ) / 12) := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hchoose_id : ((n.choose (k - 1) : ℕ) : ℝ) * (((n - (k - 1)).choose s : ℕ) : ℝ) =
        ((n.choose m : ℕ) : ℝ) * ((m.choose (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast (choose_mul_choose_sub_eq_mul_choose hkm1_le_m hmn).symm
    have hexp_spec : ((m.choose (k - 1) : ℕ) : ℝ) * Real.exp (-δ ^ 2 * (s : ℝ) / 12) ≤ 1 / 2 := by
      simpa [hm_eq_exp] using hspec.2
    calc (#bad : ℝ)
        ≤ ((n.choose (k - 1) : ℕ) : ℝ) * (((n - (k - 1)).choose s : ℕ) : ℝ) *
            Real.exp (-δ ^ 2 * (s : ℝ) / 12) := hbad_real.trans hsum_le
      _ = ((n.choose m : ℕ) : ℝ) * (((m.choose (k - 1) : ℕ) : ℝ) *
            Real.exp (-δ ^ 2 * (s : ℝ) / 12)) := by rw [hchoose_id, mul_assoc]
      _ ≤ ((n.choose m : ℕ) : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hexp_spec (Nat.cast_nonneg _)
      _ = (1 / 2 : ℝ) * ((n.choose m : ℕ) : ℝ) := mul_comm _ _
  have hpart : #good + #bad = n.choose m := by
    have hdisj : Disjoint good bad := disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
    have hunion : good ∪ bad = (univ : Finset (Fin n)).powersetCard m := by
      ext S
      simp only [good, bad, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
        rcases lt_or_ge (α * (m : ℝ)) ((G.restrict S).minCodegree : ℝ) with hlt | hle
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hle⟩⟩
    rw [← card_union_of_disjoint hdisj, hunion, card_powersetCard, card_univ, Fintype.card_fin]
  have hpart_real : (#good : ℝ) + (#bad : ℝ) = ((n.choose m : ℕ) : ℝ) := by exact_mod_cast hpart
  linarith

/-- **Existence of dense `m`-vertex subhypergraph (`lem:sub-large-co`, second part)**: under the
hypotheses of `subLargeCodegree_count`, `G` contains an `m`-vertex subhypergraph `H` on `Fin m`
with `α * m < H.minCodegree`. -/
theorem exists_subhypergraph_minCodegree_gt {k n m : ℕ} (hk : 2 ≤ k)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hsum : α + δ < 1)
    (hm : subLargeCodegreeThreshold k δ ≤ m) (hmn : m ≤ n)
    (G : TauCeti.UniformHypergraph k (Fin n))
    (hdeg : (α + δ) * (n : ℝ) ≤ (G.minCodegree : ℝ)) :
    ∃ H : TauCeti.UniformHypergraph k (Fin m),
      H.Embeds G ∧ α * (m : ℝ) < (H.minCodegree : ℝ) := by
  classical
  have hcnt := subLargeCodegree_count hk hδ hα hsum hm hmn G hdeg
  have hch_pos : (0 : ℝ) < ((n.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hflt_pos : 0 < #(((univ : Finset (Fin n)).powersetCard m).filter fun S ↦
      α * (m : ℝ) < ((G.restrict S).minCodegree : ℝ)) := by
    by_contra h0
    have hz : (#(((univ : Finset (Fin n)).powersetCard m).filter fun S ↦
        α * (m : ℝ) < ((G.restrict S).minCodegree : ℝ)) : ℝ) = 0 := by
      have := Nat.eq_zero_of_not_pos h0
      simp [this]
    linarith
  rcases Finset.card_pos.mp hflt_pos with ⟨S, hS⟩
  rcases mem_filter.mp hS with ⟨hSm, hS_deg⟩
  have hScard : #S = m := (mem_powersetCard.mp hSm).2
  let φ : ↥S ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hScard])
  let H : TauCeti.UniformHypergraph k (Fin m) := (G.restrict S).mapEquiv φ
  refine ⟨H, ?_, ?_⟩
  · exact isIso_comp_embeds
      (isIso_iff.mpr ⟨((G.restrict S).isoMapEquiv φ).symm⟩) (G.restrict_embeds S)
  · dsimp only [H]
    rwa [minCodegree_mapEquiv]

end Subsampling

/-! ### 2. Half-Density Boolean-Coloring Tail Bound -/

section ColoringTail

private lemma sum_exp_bool_sub_half_le (t : ℝ) (c₀ : Bool) :
    ∑ b : Bool, Real.exp (t * (1 / 2 - if b ≠ c₀ then (1 : ℝ) else 0)) ≤
      2 * Real.exp (t ^ 2 / 8) := by
  let h : Bool → ℝ := fun b ↦ if b ≠ c₀ then 0 else 1
  have hmean : (∑ b ∈ (univ : Finset Bool), h b) / (#(univ : Finset Bool) : ℝ) = 1 / 2 := by
    cases c₀ <;> norm_num [h]
  have hosc : ∀ x ∈ (univ : Finset Bool), ∀ y ∈ (univ : Finset Bool), |h x - h y| ≤ 1 := by
    intro x _ y _
    dsimp only [h]
    split_ifs <;> norm_num
  have hhoeff := ProbabilityTheory.finset_exp_mul_sub_mean_le
    (T := (univ : Finset Bool)) ⟨false, mem_univ _⟩ zero_le_one hosc t
  rw [hmean] at hhoeff
  have hsum_eq : ∑ b : Bool, Real.exp (t * (1 / 2 - if b ≠ c₀ then (1 : ℝ) else 0)) =
      ∑ b ∈ (univ : Finset Bool), Real.exp (t * (h b - 1 / 2)) := by
    refine sum_congr rfl fun b _ ↦ ?_
    dsimp only [h]
    split_ifs <;> ring_nf
  rw [hsum_eq, Fintype.sum_bool]
  have hcard : (#(univ : Finset Bool) : ℝ) = 2 := by norm_num
  rw [hcard] at hhoeff
  norm_num at hhoeff
  nlinarith

/-- **Half-density Boolean-coloring tail bound**: suppose `T₁, ref : V → Ω` satisfy that `T₁` is
injective on `A` and `ref` maps `A` into the complement of `T₁ '' A`. Then for any `ε > 0`, the
number of colorings `g : Ω → Bool` having fewer than `(1 / 2 - ε) * #A` mismatches on `A` is at
most `2 ^ |Ω| * exp (-2 * ε ^ 2 * #A)`. -/
theorem card_boolFun_mismatch_lt_le {V Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Finset V} (T₁ ref : V → Ω)
    (hinj : Set.InjOn T₁ (A : Set V))
    (hdisj : ∀ v ∈ A, ∀ w ∈ A, T₁ w ≠ ref v)
    {ε : ℝ} (hε : 0 < ε) :
    (#((univ : Finset (Ω → Bool)).filter fun g : Ω → Bool ↦
        (#(A.filter fun v ↦ g (T₁ v) ≠ g (ref v)) : ℝ) < (1 / 2 - ε) * (#A : ℝ)) : ℝ) ≤
      (2 ^ Fintype.card Ω : ℝ) * Real.exp (-2 * ε ^ 2 * (#A : ℝ)) := by
  classical
  by_cases hA : A = ∅
  · subst hA
    have hflt : ((univ : Finset (Ω → Bool)).filter fun g : Ω → Bool ↦
        (#((∅ : Finset V).filter fun v ↦ g (T₁ v) ≠ g (ref v)) : ℝ) <
          (1 / 2 - ε) * (#(∅ : Finset V) : ℝ)) = ∅ := by
      ext g
      simp
    rw [hflt, card_empty, Nat.cast_zero]
    positivity
  · have hA_pos : 0 < #A := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    let I : Finset Ω := A.image T₁
    let J : Finset Ω := (univ : Finset Ω) \ I
    have hI_card : #I = #A := card_image_of_injOn hinj
    have hIJ_card : #I + #J = Fintype.card Ω := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right,
        union_sdiff_of_subset (subset_univ I), card_univ]
    have hA_bij : Function.Bijective (fun v : ↥A ↦ (⟨T₁ v.1, mem_image_of_mem T₁ v.2⟩ : ↥I)) := by
      refine ⟨fun v₁ v₂ hEq ↦ Subtype.ext (hinj v₁.2 v₂.2 (congrArg Subtype.val hEq)),
        fun ⟨y, hy⟩ ↦ ?_⟩
      rcases mem_image.mp hy with ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    let eA : ↥A ≃ ↥I := Equiv.ofBijective _ hA_bij
    have heA_val : ∀ v : ↥A, (eA v).1 = T₁ v.1 := fun _ ↦ rfl
    let φ : ((↥A → Bool) × (↥J → Bool)) ≃ (Ω → Bool) :=
      { toFun := fun p x ↦ if hx : x ∈ I then p.1 (eA.symm ⟨x, hx⟩)
          else p.2 ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
        invFun := fun g ↦ (fun v ↦ g (T₁ v.1), fun y ↦ g y.1)
        left_inv := fun ⟨gA, gJ⟩ ↦ by
          ext v
          · dsimp only
            have hvI : T₁ v.1 ∈ I := mem_image_of_mem T₁ v.2
            split_ifs
            have heq : (⟨T₁ v.1, hvI⟩ : ↥I) = eA v := Subtype.ext rfl
            rw [heq, eA.symm_apply_apply]
          · dsimp only
            have hyI : v.1 ∉ I := (mem_sdiff.mp v.2).2
            split_ifs
            rfl
        right_inv := fun g ↦ by
          ext x
          dsimp only
          split_ifs with hx
          · have heq : T₁ (eA.symm ⟨x, hx⟩).1 = x := by
              rw [← heA_val (eA.symm ⟨x, hx⟩), eA.apply_symm_apply]
            rw [heq]
          · rfl }
    let t : ℝ := 4 * ε
    let c : (Ω → Bool) → ℕ := fun g ↦ #(A.filter fun v ↦ g (T₁ v) ≠ g (ref v))
    let f : (Ω → Bool) → ℝ := fun g ↦ Real.exp (t * ((#A : ℝ) / 2 - (c g : ℝ)))
    have hf_prod : ∀ g : Ω → Bool,
        f g = ∏ v : ↥A,
          Real.exp (t * (1 / 2 - if g (T₁ v.1) ≠ g (ref v.1) then (1 : ℝ) else 0)) := by
      intro g
      dsimp only [f]
      rw [← Real.exp_sum]
      congr 1
      rw [← mul_sum]
      congr 1
      have hsum_half : ∑ _v : ↥A, (1 / 2 : ℝ) = (#A : ℝ) / 2 := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        ring
      have hsum_ind : ∑ v : ↥A, (if g (T₁ v.1) ≠ g (ref v.1) then (1 : ℝ) else 0) = (c g : ℝ) := by
        dsimp only [c]
        rw [Finset.sum_coe_sort A (fun v ↦ if g (T₁ v) ≠ g (ref v) then (1 : ℝ) else 0),
          sum_boole]
      rw [sum_sub_distrib, hsum_half, hsum_ind]
    have hsum_total : ∑ g : Ω → Bool, f g ≤
        (2 ^ Fintype.card Ω : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8) := by
      have href_mem : ∀ v : ↥A, ref v.1 ∈ J := fun v ↦
        mem_sdiff.mpr ⟨mem_univ (ref v.1), fun hmem ↦ by
          rcases mem_image.mp hmem with ⟨w, hw, hw_eq⟩
          exact hdisj v.1 v.2 w hw hw_eq⟩
      have hprod_bound : ∀ gJ : ↥J → Bool,
          ∑ gA : ↥A → Bool,
            ∏ v : ↥A, Real.exp (t * (1 / 2 - if gA v ≠ gJ ⟨ref v.1, href_mem v⟩ then 1 else 0)) ≤
            (2 ^ #A : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8) := fun gJ ↦ by
        rw [← Fintype.prod_sum (fun (v : ↥A) (b : Bool) ↦
          Real.exp (t * (1 / 2 - if b ≠ gJ ⟨ref v.1, href_mem v⟩ then (1 : ℝ) else 0)))]
        calc ∏ v : ↥A, ∑ b : Bool,
              Real.exp (t * (1 / 2 - if b ≠ gJ ⟨ref v.1, href_mem v⟩ then (1 : ℝ) else 0))
            ≤ ∏ _v : ↥A, (2 * Real.exp (t ^ 2 / 8)) := prod_le_prod₀
              (fun _ _ ↦ sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (fun v _ ↦ sum_exp_bool_sub_half_le t _)
          _ = (2 * Real.exp (t ^ 2 / 8)) ^ #A := by rw [prod_const, card_univ, Fintype.card_coe]
          _ = (2 ^ #A : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8) := by
              rw [mul_pow, ← Real.exp_nat_mul]
              congr 2
              ring
      calc ∑ g : Ω → Bool, f g
          = ∑ p : (↥A → Bool) × (↥J → Bool), f (φ p) :=
              Fintype.sum_equiv φ.symm _ (fun p ↦ f (φ p)) (fun g ↦ by simp)
        _ = ∑ gJ : ↥J → Bool, ∑ gA : ↥A → Bool, f (φ (gA, gJ)) := by
              rw [Fintype.sum_prod_type, sum_comm]
        _ = ∑ gJ : ↥J → Bool, ∑ gA : ↥A → Bool,
              ∏ v : ↥A,
                Real.exp (t * (1 / 2 - if gA v ≠ gJ ⟨ref v.1, href_mem v⟩ then 1 else 0)) := by
              refine sum_congr rfl fun gJ _ ↦ sum_congr rfl fun gA _ ↦ ?_
              rw [hf_prod]
              refine prod_congr rfl fun v _ ↦ ?_
              have hT : φ (gA, gJ) (T₁ v.1) = gA v := by
                dsimp only [φ, Equiv.coe_fn_mk]
                have hvI : T₁ v.1 ∈ I := mem_image_of_mem T₁ v.2
                simp only [hvI, ↓reduceDIte]
                have heq : (⟨T₁ v.1, hvI⟩ : ↥I) = eA v := Subtype.ext rfl
                rw [heq, eA.symm_apply_apply]
              have hR : φ (gA, gJ) (ref v.1) = gJ ⟨ref v.1, href_mem v⟩ := by
                dsimp only [φ, Equiv.coe_fn_mk]
                have hnot : ref v.1 ∉ I := (mem_sdiff.mp (href_mem v)).2
                simp only [hnot, ↓reduceDIte]
              rw [hT, hR]
        _ ≤ ∑ _gJ : ↥J → Bool, ((2 ^ #A : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8)) :=
              sum_le_sum fun gJ _ ↦ hprod_bound gJ
        _ = (2 ^ #J : ℝ) * ((2 ^ #A : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8)) := by
              rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
                nsmul_eq_mul]
              push_cast
              rfl
        _ = (2 ^ Fintype.card Ω : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8) := by
              have hpow : (2 ^ #J : ℝ) * (2 ^ #A : ℝ) = (2 ^ Fintype.card Ω : ℝ) := by
                rw [← pow_add, add_comm, ← hI_card, hIJ_card]
              linear_combination Real.exp (t ^ 2 * (#A : ℝ) / 8) * hpow
    let bad := (univ : Finset (Ω → Bool)).filter fun g : Ω → Bool ↦
      (c g : ℝ) < (1 / 2 - ε) * (#A : ℝ)
    have hmarkov : (#bad : ℝ) * Real.exp (t * ε * (#A : ℝ)) ≤ ∑ g : Ω → Bool, f g := by
      have hterm : ∀ g ∈ bad, Real.exp (t * ε * (#A : ℝ)) ≤ f g := fun g hg ↦ by
        have hlt := (mem_filter.mp hg).2
        refine Real.exp_le_exp.mpr ?_
        have hdiff : ε * (#A : ℝ) ≤ (#A : ℝ) / 2 - (c g : ℝ) := by linarith
        have ht0 : 0 ≤ t := by positivity
        nlinarith
      calc (#bad : ℝ) * Real.exp (t * ε * (#A : ℝ))
          = ∑ _g ∈ bad, Real.exp (t * ε * (#A : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ bad, f g := sum_le_sum hterm
        _ ≤ ∑ g : Ω → Bool, f g :=
            sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun _ _ _ ↦ (Real.exp_pos _).le
    have hexp_pos : 0 < Real.exp (t * ε * (#A : ℝ)) := Real.exp_pos _
    calc (#bad : ℝ)
        ≤ ((2 ^ Fintype.card Ω : ℝ) * Real.exp (t ^ 2 * (#A : ℝ) / 8)) /
            Real.exp (t * ε * (#A : ℝ)) := (le_div_iff₀ hexp_pos).mpr (hmarkov.trans hsum_total)
      _ = (2 ^ Fintype.card Ω : ℝ) *
            Real.exp (t ^ 2 * (#A : ℝ) / 8 - t * ε * (#A : ℝ)) := by
          rw [mul_div_assoc, ← Real.exp_sub]
      _ = (2 ^ Fintype.card Ω : ℝ) * Real.exp (-2 * ε ^ 2 * (#A : ℝ)) := by
          congr 2
          dsimp only [t]
          ring

end ColoringTail

end Papers.arxiv_2601_00758
