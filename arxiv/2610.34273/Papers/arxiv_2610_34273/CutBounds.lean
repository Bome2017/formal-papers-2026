module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Appendix A: Weighted Flattening Ranks and Maximum Cuts

This module formalizes Appendix A (`app:cuts`, Lemma A.3 `lem:cut-flattening` and Proposition A.4
`prop:cut`) of Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive
Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib

private theorem flatteningRank_one_any (F : Type*) [Field F] {n : ℕ}
    (S : Set (Fin n)) : flatteningRank S (1 : TensorSemiring n F) = 1 := by
  classical
  have h1 : (1 : TensorSemiring n F) = ofArray (diagArray n 1 Nat.one_pos) :=
    PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
  rw [h1]
  refine (PaperLib.TensorSemiring.flatteningRank_ofArray S _).trans ?_
  rw [PaperLib.TensorArray.flatteningRank_eq_rank]
  have hr1 : Fintype.card
      (PaperLib.TensorArray.FlatteningRow S (diagArray (R := F) n 1 Nat.one_pos).dims) = 1 := by
    rw [Fintype.card_pi]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [Fintype.card_fin]; rfl
  have hc1 : Fintype.card
      (PaperLib.TensorArray.FlatteningCol S (diagArray (R := F) n 1 Nat.one_pos).dims) = 1 := by
    rw [Fintype.card_pi]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [Fintype.card_fin]; rfl
  let er := Fintype.equivFinOfCardEq hr1
  let ec := Fintype.equivFinOfCardEq hc1
  rw [← Matrix.rank_submatrix _ er.symm ec.symm]
  have hm : ((diagArray (R := F) n 1 Nat.one_pos).flatteningMatrix S).submatrix
      er.symm ec.symm = (1 : Matrix (Fin 1) (Fin 1) F) := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    simp only [Matrix.submatrix_apply, PaperLib.TensorArray.flatteningMatrix_apply,
      Matrix.one_apply, ↓reduceIte]
    exact PaperLib.TensorArray.diagArray_one_entry n _
  rw [hm, Matrix.rank_one, Fintype.card_fin]

/-- **Lemma A.3 (`lem:cut-flattening`)**: flattening rank of `WT(Q)` across any cut `S`. -/
theorem lem_cut_flattening (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) (S : Finset (Fin n)) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    (flatteningRank (S : Set (Fin n)) (weightedGraphTensor F Q) =
      ∏ p ∈ (upperPairs n).filter
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)), Q p.1 p.2) ∧
    ((flatteningRank (S : Set (Fin n)) (weightedGraphTensor F Q) : ℝ) =
      (2 : ℝ) ^ cutWeight (logWeightMatrix Q) S) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hprod_mul : ∀ s : Finset (Fin n × Fin n), s ⊆ upperPairs n →
      flatteningRank (S : Set (Fin n)) (∏ p ∈ s, edgeTensor F n p.1 p.2 (Q p.1 p.2)) =
        ∏ p ∈ s.filter (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)), Q p.1 p.2 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.filter_empty]
      exact flatteningRank_one_any F (S : Set (Fin n))
    | insert p s hp ih =>
      have hmul : flatteningRank (S : Set (Fin n))
          (edgeTensor F n p.1 p.2 (Q p.1 p.2) * ∏ x ∈ s, edgeTensor F n x.1 x.2 (Q x.1 x.2)) =
          flatteningRank (S : Set (Fin n)) (edgeTensor F n p.1 p.2 (Q p.1 p.2)) *
            flatteningRank (S : Set (Fin n)) (∏ x ∈ s, edgeTensor F n x.1 x.2 (Q x.1 x.2)) :=
        PaperLib.TensorSemiring.flatteningRank_mul _ _ _
      rw [Finset.prod_insert hp, hmul,
        ih (fun x hx ↦ hs (Finset.mem_insert_of_mem hx)),
        flatteningRank_edgeTensor F (hQ.entry_pos p.1 p.2), Finset.filter_insert]
      simp only [Finset.mem_coe]
      split_ifs with hc
      · rw [Finset.prod_insert (by simp [hp])]
      · rw [one_mul]
  have h1 : flatteningRank (S : Set (Fin n)) (weightedGraphTensor F Q) =
      ∏ p ∈ (upperPairs n).filter
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)), Q p.1 p.2 :=
    hprod_mul (upperPairs n) (Finset.Subset.refl _)
  refine ⟨h1, ?_⟩
  rw [h1, Nat.cast_prod, cutWeight_eq_sum, Real.rpow_sum_of_pos zero_lt_two]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [logWeightMatrix_apply]
  exact (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast hQ.entry_pos p.1 p.2)).symm

/-- **Proposition A.4 (`prop:cut`)**: weighted maximum-cut lower bound
`MaxCut(W) ≤ log_2 aR_F(WT(Q))` and bipartite-support equality. -/
theorem prop_cut (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    (∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      maxCut (logWeightMatrix Q) ≤ Real.logb 2 (asymptoticRank (weightedGraphTensor F Q))) ∧
    (∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q → ∀ (L : Finset (Fin n)),
      (∀ i j : Fin n, i < j → 0 < logWeightMatrix Q i j →
        (i ∈ L ∧ j ∉ L) ∨ (i ∉ L ∧ j ∈ L)) →
      Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) = maxCut (logWeightMatrix Q) ∧
      maxCut (logWeightMatrix Q) = ∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2) ∧
    (∀ G : _root_.SimpleGraph (Fin n), graphMaxCut G ≤ graphExponent F G) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hcut_le : ∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      maxCut (logWeightMatrix Q) ≤ Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) := by
    intro Q hQ
    rw [maxCut_eq_sup']
    refine Finset.sup'_le properCuts_nonempty _ fun S hS ↦ ?_
    obtain ⟨hS_ne, hS_ne_univ⟩ := (Finset.mem_filter.mp hS).2
    have hS_set_ne : (S : Set (Fin n)).Nonempty := by simpa using hS_ne
    have hSc_set_ne : (S : Set (Fin n))ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      exact hS_ne_univ (Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x,
        fun _ ↦ by have : x ∈ (S : Set (Fin n)) := hemp ▸ trivial; exact this⟩)
    have hseq : ∀ N : ℕ, 1 ≤ N →
        (2 : ℝ) ^ cutWeight (logWeightMatrix Q) S ≤
          (tensorRank ((weightedGraphTensor F Q) ^ N) : ℝ) ^ (N : ℝ)⁻¹ := by
      intro N hN
      have hfr_le := (lem_flattening_properties (F := F) hS_set_ne hSc_set_ne).1
        ((weightedGraphTensor F Q) ^ N) |>.2
      have hfr_pow : ∀ M : ℕ, 1 ≤ M →
          flatteningRank (S : Set (Fin n)) ((weightedGraphTensor F Q) ^ M) =
            (flatteningRank (S : Set (Fin n)) (weightedGraphTensor F Q)) ^ M := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => rw [pow_one, pow_one]
        | succ m _ ih =>
          rw [pow_succ (weightedGraphTensor F Q) m,
            pow_succ (flatteningRank (S : Set (Fin n)) (weightedGraphTensor F Q)) m, ← ih]
          exact PaperLib.TensorSemiring.flatteningRank_mul (S : Set (Fin n))
            ((weightedGraphTensor F Q) ^ m) (weightedGraphTensor F Q)
      rw [hfr_pow N hN] at hfr_le
      have hcast : (((flatteningRank (S : Set (Fin n)) (weightedGraphTensor F Q)) ^ N : ℕ) : ℝ) ≤
          (tensorRank ((weightedGraphTensor F Q) ^ N) : ℝ) := by exact_mod_cast hfr_le
      rw [Nat.cast_pow, (lem_cut_flattening F hQ S).2, ← Real.rpow_natCast] at hcast
      have hpow_r := Real.rpow_le_rpow (by positivity) hcast (inv_nonneg.mpr (Nat.cast_nonneg N))
      rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one] at hpow_r
    have haR_ge : (2 : ℝ) ^ cutWeight (logWeightMatrix Q) S ≤
        asymptoticRank (weightedGraphTensor F Q) :=
      ge_of_tendsto (PaperLib.TensorSemiring.tendsto_asymptoticRank _)
        ((Filter.eventually_ge_atTop 1).mono hseq)
    have hlog := Real.log_le_log (by positivity) haR_ge
    rw [Real.log_rpow zero_lt_two] at hlog
    dsimp [Real.logb]
    rwa [le_div_iff₀ (Real.log_pos one_lt_two)]
  refine ⟨hcut_le, fun {Q} hQ L hbip ↦ ?_, fun G ↦ ?_⟩
  · have hW := isWeightMatrix_logWeightMatrix hQ
    have hupper : Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) ≤
        ∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 := by
      rw [← (lem_weighted_spectral_formula F).1 hQ]
      obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F (logWeightMatrix Q)
      dsimp only at hφ
      rw [← hφ]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨_, hP1, -⟩ := (lem_edge_weights φ).1 (mem_upperPairs.mp hp).ne
      exact (mul_le_mul_of_nonneg_left hP1 (hW.nonneg _ _)).trans_eq (mul_one _)
    have hcut_ge : ∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 ≤
        maxCut (logWeightMatrix Q) := by
      by_cases hall0 : ∀ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 = 0
      · rw [Finset.sum_eq_zero hall0]
        obtain ⟨S₀, hS₀⟩ := properCuts_nonempty (n := n)
        exact (Finset.sum_nonneg fun p _ ↦ hW.nonneg _ _).trans
          (Finset.le_sup' (cutWeight (logWeightMatrix Q)) hS₀)
      · push Not at hall0
        obtain ⟨p₀, hp₀, hp₀_ne⟩ := hall0
        have hp₀_pos : 0 < logWeightMatrix Q p₀.1 p₀.2 :=
          lt_of_le_of_ne (hW.nonneg _ _) (Ne.symm hp₀_ne)
        have hcross₀ := hbip p₀.1 p₀.2 (mem_upperPairs.mp hp₀) hp₀_pos
        have hL_mem : L ∈ properCuts n := by
          rw [mem_properCuts]
          refine ⟨?_, ?_⟩
          · rcases hcross₀ with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨p₀.1, h1⟩
            · exact ⟨p₀.2, h2⟩
          · intro huniv
            rcases hcross₀ with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2 (huniv ▸ Finset.mem_univ _)
            · exact h1 (huniv ▸ Finset.mem_univ _)
        have hcutL_eq : cutWeight (logWeightMatrix Q) L =
            ∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 := by
          rw [cutWeight_eq_sum]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          by_contra hne0
          have hpos : 0 < logWeightMatrix Q p.1 p.2 :=
            lt_of_le_of_ne (hW.nonneg _ _) (Ne.symm hne0)
          exact hnot (Finset.mem_filter.mpr ⟨hp, hbip p.1 p.2 (mem_upperPairs.mp hp) hpos⟩)
        rw [← hcutL_eq]
        exact Finset.le_sup' (cutWeight (logWeightMatrix Q)) hL_mem
    have hlow := hcut_le hQ
    have hcut_le_sum : maxCut (logWeightMatrix Q) ≤
        ∑ p ∈ upperPairs n, logWeightMatrix Q p.1 p.2 := hlow.trans hupper
    exact ⟨by linarith, by linarith⟩
  · classical
    have hW_eq : graphWeightMatrix G = logWeightMatrix (graphDimMatrix G 2) := by
      ext i j; rw [graphWeightMatrix_apply, logWeightMatrix_apply, graphDimMatrix_apply]
      split_ifs <;> simp
    have hgt : graphTensor F G 2 = weightedGraphTensor F (graphDimMatrix G 2) :=
      graphTensor_eq_weightedGraphTensor F G 2
    rw [graphMaxCut_eq_maxCut, hW_eq, (lem_weighted_spectral_formula F).2.1 G, hgt]
    exact hcut_le (isDimMatrix_graphDimMatrix G (by decide))

end Papers.arxiv_2610_34273
