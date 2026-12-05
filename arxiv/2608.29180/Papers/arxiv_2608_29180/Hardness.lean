module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Ruhul Azgor, Diptarka Chakraborty, Le
   Van Cuong, Debarati Das, Tien Long Nguyen, "Hardness of Approximation of Rank Aggregation on
   Ulam Metric", arXiv:2608.29180, https://arxiv.org/abs/2608.29180. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29180.AnchorPartition

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation of Ulam Median and Ulam Center (Theorems 1.1–1.4 & Lemma 4.2)

This module completes the formalization of `arXiv:2608.29180` under standard Lean axioms:

* **Theorem 1.1** (`thm_four_input_hardness`, `inapproximability.tex:122–125, 929–936`): unless
  `P = NP`, for any `ε > 0`, no polynomial-time algorithm approximates Ulam median within a factor
  of `51 / 50 - ε`, even when the input consists of four permutations.
* **Theorem 1.2** (`thm_median_additive_hardness`, `inapproximability.tex:129–132, 939–947`):
  unless `P = NP`, for any `0 < ε ≤ 1 / 300`, no polynomial-time algorithm computes an `ε m n`-
  additive approximation of Ulam median on `m` permutations over an alphabet of size `n`, even when
  `m = 4`.
* **Lemma 4.2** (`lem_median_to_center`, `inapproximability.tex:957–960, 1018–1060`):
  polynomial-time cyclic-block reduction `medianToCenter` and lossless block extraction
  `extractFromCenter` preserving `m` and `OPT_ctr(C(Π)) = OPT_med(Π)`.
* **Theorem 1.3** (`thm_center_hardness`, `inapproximability.tex:138–141, 1062–1068`): unless
  `P = NP`, for any `ε > 0`, no polynomial-time algorithm approximates Ulam center within a factor
  of `51 / 50 - ε`, even when the input consists of four permutations.
* **Theorem 1.4** (`thm_center_additive_hardness`, `inapproximability.tex:145–148, 1072–1080`):
  unless `P = NP`, for any `0 < ε ≤ 1 / 300`, no polynomial-time algorithm computes an `ε n`-
  additive approximation of Ulam center on `m` permutations over an alphabet of size `n`, even when
  `m = 4`.
-/

public section

namespace Papers.arxiv_2608_29180

open PaperLib Cslib.Algorithms.Lean.EditDistance Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Subsection 3.6: Multiplicative and Additive Hardness of Ulam Median (Theorems 1.1 & 1.2) -/

/-- **Theorem 1.1** (`thm:four-input-hardness`, `inapproximability.tex:122–125, 232, 929–936`):
unless `P = NP`, for any `ε > 0`, there is no polynomial-time algorithm `A` that approximates the
Ulam median within a factor of `51 / 50 - ε`, even when the input consists of four permutations. -/
theorem thm_four_input_hardness {ε : ℝ} (hε : 0 < ε) {A : List (List ℕ) → List ℕ}
    (hA : ComputableInPolyTime A encUlamInstance encRanking)
    (happrox : ∀ insts : List (List ℕ), IsRankingInstance insts → insts.length = 4 →
      IsRankingOf insts (A insts) ∧
        (listMedianCost insts (A insts) : ℝ) ≤ (51 / 50 - ε) * (listOptMedian insts : ℝ))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  let ε' : ℝ := min ε (1 / 100)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_100 : ε' ≤ 1 / 100 := min_le_right _ _
  let K : ℕ := Nat.ceil (2 / ε') + 100
  have hK_ge : 100 ≤ K := Nat.le_add_left 100 _
  have hK_pos : (0 : ℝ) < K := by positivity
  let δ : ℝ := 1 / (K : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδ_lt_ε' : δ < ε' := by
    have hceil : 2 / ε' ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 100)
    rw [div_le_iff₀ hε'0] at hceil
    dsimp only [δ]
    rw [div_lt_iff₀ hK_pos]
    linarith
  let costOf (E : CSP Bool ℕ) : ℕ := listMedianCost (reduceMaxE3Lin E) (A (reduceMaxE3Lin E))
  let decider (E : CSP Bool ℕ) : Bool :=
    decide (2 * K * costOf E < (51 * K - 2) * E.length)
  have hcost_poly : ComputableInPolyTime costOf (encCSP encBool encNat) encNat :=
    computableInPolyTime_listMedianCost.comp
      (computableInPolyTime_reduceMaxE3Lin.prod (hA.comp computableInPolyTime_reduceMaxE3Lin))
  have hdec_poly : ComputableInPolyTime decider (encCSP encBool encNat) encBool :=
    binary_lt' (binary_mul' (const (2 * K)) hcost_poly)
      (binary_mul' (const (51 * K - 2)) (unary_to_binary.comp
        (length_list (encConstraint encBool encNat))))
  have hthresh_iff (E : CSP Bool ℕ) :
      2 * K * costOf E < (51 * K - 2) * E.length ↔
        (costOf E : ℝ) < (51 / 2 - δ) * (E.length : ℝ) := by
    have hsub : ((51 * K - 2 : ℕ) : ℝ) = 51 * (K : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hK_mul : (K : ℝ) * δ = 1 := mul_one_div_cancel hK_pos.ne'
    rw [← @Nat.cast_lt ℝ]
    push_cast
    rw [hsub]
    constructor <;> intro h
    · have h2K : (0 : ℝ) < 2 * K := by positivity
      have hmul : (2 * (K : ℝ)) * (costOf E : ℝ) <
          (2 * (K : ℝ)) * ((51 / 2 - δ) * (E.length : ℝ)) := by
        nlinarith [h, hK_mul]
      exact lt_of_mul_lt_mul_left hmul h2K.le
    · nlinarith [h, hK_mul, hK_pos]
  refine thm_hastad_lin hδ0 hdec_poly (fun E hne hdist hyes => ?_) (fun E _ hdist hno => ?_) enc
  · simp only [decider, decide_eq_true_eq, hthresh_iff]
    have hinst := isRankingInstance_reduceMaxE3Lin hdist.isThreeLinSystem
    obtain ⟨_, hcost_le⟩ := happrox (reduceMaxE3Lin E) hinst (length_reduceMaxE3Lin E)
    have hopt_eq : listOptMedian (reduceMaxE3Lin E) = 26 * E.length - optLin E :=
      lem_affine_opt hdist.isThreeLinSystem
    have hopt_cast : (listOptMedian (reduceMaxE3Lin E) : ℝ) =
        26 * (E.length : ℝ) - (optLin E : ℝ) := by
      rw [hopt_eq, Nat.cast_sub ((optLin_le_length E).trans (by omega))]
      push_cast; ring
    have hopt_nonneg : (0 : ℝ) ≤ (listOptMedian (reduceMaxE3Lin E) : ℝ) := Nat.cast_nonneg _
    have hcost_le' : (costOf E : ℝ) ≤ (51 / 50 - ε') * (listOptMedian (reduceMaxE3Lin E) : ℝ) :=
      hcost_le.trans (mul_le_mul_of_nonneg_right (by linarith) hopt_nonneg)
    have hq_pos : (1 : ℝ) ≤ (E.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
    rw [hopt_cast] at hcost_le'
    have hfactor : 0 < 51 / 50 - ε' := by linarith
    have hbound1 : (costOf E : ℝ) ≤ (51 / 50 - ε') * ((25 + δ) * (E.length : ℝ)) :=
      hcost_le'.trans (mul_le_mul_of_nonneg_left (by linarith) hfactor.le)
    have hstrict : (51 / 50 - ε') * (25 + δ) < 51 / 2 - δ := by nlinarith
    nlinarith
  · simp only [decider, decide_eq_false_iff_not, hthresh_iff, not_lt]
    have hinst := isRankingInstance_reduceMaxE3Lin hdist.isThreeLinSystem
    obtain ⟨hρ, _⟩ := happrox (reduceMaxE3Lin E) hinst (length_reduceMaxE3Lin E)
    have hmin : (listOptMedian (reduceMaxE3Lin E) : ℝ) ≤ (costOf E : ℝ) := by
      exact_mod_cast listOptMedian_le hρ
    have hopt_eq : listOptMedian (reduceMaxE3Lin E) = 26 * E.length - optLin E :=
      lem_affine_opt hdist.isThreeLinSystem
    have hopt_cast : (listOptMedian (reduceMaxE3Lin E) : ℝ) =
        26 * (E.length : ℝ) - (optLin E : ℝ) := by
      rw [hopt_eq, Nat.cast_sub ((optLin_le_length E).trans (by omega))]
      push_cast; ring
    linarith

/-- **Theorem 1.2** (`thm:median-additive-hardness`, `inapproximability.tex:129–132, 939–947`):
unless `P = NP`, for any `0 < ε ≤ 1 / 300`, there is no polynomial-time algorithm `A` that computes
an `ε m n`-additive approximation of Ulam median with `m` input permutations over an alphabet of
size `n`, even when `m = 4`. -/
theorem thm_median_additive_hardness {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 300)
    {A : List (List ℕ) → List ℕ}
    (hA : ComputableInPolyTime A encUlamInstance encRanking)
    (happrox : ∀ insts : List (List ℕ), IsRankingInstance insts → insts.length = 4 →
      IsRankingOf insts (A insts) ∧
        (listMedianCost insts (A insts) : ℝ) ≤
          (listOptMedian insts : ℝ) +
            ε * (numRankings insts : ℝ) * (alphabetSize insts : ℝ))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  let K : ℕ := Nat.ceil (2 / ε) + 2
  have hK_ge : 2 ≤ K := Nat.le_add_left 2 _
  have hK_pos : (0 : ℝ) < K := by positivity
  let δ : ℝ := 1 / (K : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδ_le : 2 * δ ≤ ε := by
    have hceil : 2 / ε ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
    rw [div_le_iff₀ hε0] at hceil
    dsimp only [δ]
    rw [mul_one_div, div_le_iff₀ hK_pos]
    linarith
  let costOf (E : CSP Bool ℕ) : ℕ := listMedianCost (reduceMaxE3Lin E) (A (reduceMaxE3Lin E))
  let decider (E : CSP Bool ℕ) : Bool :=
    decide (2 * K * costOf E < (51 * K - 2) * E.length)
  have hcost_poly : ComputableInPolyTime costOf (encCSP encBool encNat) encNat :=
    computableInPolyTime_listMedianCost.comp
      (computableInPolyTime_reduceMaxE3Lin.prod (hA.comp computableInPolyTime_reduceMaxE3Lin))
  have hdec_poly : ComputableInPolyTime decider (encCSP encBool encNat) encBool :=
    binary_lt' (binary_mul' (const (2 * K)) hcost_poly)
      (binary_mul' (const (51 * K - 2)) (unary_to_binary.comp
        (length_list (encConstraint encBool encNat))))
  have hthresh_iff (E : CSP Bool ℕ) :
      2 * K * costOf E < (51 * K - 2) * E.length ↔
        (costOf E : ℝ) < (51 / 2 - δ) * (E.length : ℝ) := by
    have hsub : ((51 * K - 2 : ℕ) : ℝ) = 51 * (K : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hK_mul : (K : ℝ) * δ = 1 := mul_one_div_cancel hK_pos.ne'
    have h2K : (0 : ℝ) < 2 * (K : ℝ) := by positivity
    have hprod : (2 * (K : ℝ)) * ((51 / 2 - δ) * (E.length : ℝ)) =
        (51 * (K : ℝ) - 2) * (E.length : ℝ) := by
      calc (2 * (K : ℝ)) * ((51 / 2 - δ) * (E.length : ℝ))
          = (51 * (K : ℝ) - 2 * ((K : ℝ) * δ)) * (E.length : ℝ) := by ring
        _ = (51 * (K : ℝ) - 2) * (E.length : ℝ) := by rw [hK_mul]; ring
    rw [← @Nat.cast_lt ℝ]
    push_cast
    rw [hsub]
    constructor <;> intro h
    · have hmul : (2 * (K : ℝ)) * (costOf E : ℝ) <
          (2 * (K : ℝ)) * ((51 / 2 - δ) * (E.length : ℝ)) := by
        linarith [h, hprod]
      exact lt_of_mul_lt_mul_left hmul h2K.le
    · have hmul := mul_lt_mul_of_pos_left h h2K
      linarith [hmul, hprod]
  refine thm_hastad_lin hδ0 hdec_poly (fun E hne hdist hyes => ?_) (fun E _ hdist hno => ?_) enc
  · simp only [decider, decide_eq_true_eq, hthresh_iff]
    have hinst := isRankingInstance_reduceMaxE3Lin hdist.isThreeLinSystem
    obtain ⟨_, hcost_le⟩ := happrox (reduceMaxE3Lin E) hinst (length_reduceMaxE3Lin E)
    have hopt_eq : listOptMedian (reduceMaxE3Lin E) = 26 * E.length - optLin E :=
      lem_affine_opt hdist.isThreeLinSystem
    have hopt_cast : (listOptMedian (reduceMaxE3Lin E) : ℝ) =
        26 * (E.length : ℝ) - (optLin E : ℝ) := by
      rw [hopt_eq, Nat.cast_sub ((optLin_le_length E).trans (by omega))]
      push_cast; ring
    have hm_cast : (numRankings (reduceMaxE3Lin E) : ℝ) = 4 := by
      simp [numRankings]
    have hn_cast : (alphabetSize (reduceMaxE3Lin E) : ℝ) = 36 * (E.length : ℝ) + 1 := by
      rw [alphabetSize_reduceMaxE3Lin hdist.isThreeLinSystem]; push_cast; ring
    have hq_pos : (1 : ℝ) ≤ (E.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
    rw [hopt_cast, hm_cast, hn_cast] at hcost_le
    have hexp : ε * 4 * (36 * (E.length : ℝ) + 1) = 144 * (ε * (E.length : ℝ)) + 4 * ε := by ring
    rw [hexp] at hcost_le
    have hε_q : 4 * ε ≤ 4 * (ε * (E.length : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hq_pos (by linarith : (0 : ℝ) ≤ 4 * ε)
      linarith
    have hδ_q : 2 * (δ * (E.length : ℝ)) ≤ ε * (E.length : ℝ) := by
      have := mul_le_mul_of_nonneg_right hδ_le (by linarith : (0 : ℝ) ≤ (E.length : ℝ))
      linarith
    have hε_300 : ε * (E.length : ℝ) ≤ (1 / 300 : ℝ) * (E.length : ℝ) :=
      mul_le_mul_of_nonneg_right hε (by linarith)
    linarith
  · simp only [decider, decide_eq_false_iff_not, hthresh_iff, not_lt]
    have hinst := isRankingInstance_reduceMaxE3Lin hdist.isThreeLinSystem
    obtain ⟨hρ, _⟩ := happrox (reduceMaxE3Lin E) hinst (length_reduceMaxE3Lin E)
    have hmin : (listOptMedian (reduceMaxE3Lin E) : ℝ) ≤ (costOf E : ℝ) := by
      exact_mod_cast listOptMedian_le hρ
    have hopt_eq : listOptMedian (reduceMaxE3Lin E) = 26 * E.length - optLin E :=
      lem_affine_opt hdist.isThreeLinSystem
    have hopt_cast : (listOptMedian (reduceMaxE3Lin E) : ℝ) =
        26 * (E.length : ℝ) - (optLin E : ℝ) := by
      rw [hopt_eq, Nat.cast_sub ((optLin_le_length E).trans (by omega))]
      push_cast; ring
    linarith

/-! ### Section 4: Cyclic Block Median-to-Center Reduction (Lemma 4.2) & Center Hardness -/

/-- Embed `(i, x) ∈ Fin m × ℕ` into `ℕ` via `x * m + i` (`0 < m`). -/
def encodeCopyEmb (m : ℕ) (hm : 0 < m) : (Fin m × ℕ) ↪ ℕ where
  toFun p := p.2 * m + p.1.1
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨⟨i₁, hi₁⟩, x₁⟩
    rcases p₂ with ⟨⟨i₂, hi₂⟩, x₂⟩
    dsimp at h
    have hmod₁ : (x₁ * m + i₁) % m = i₁ := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi₁]
    have hmod₂ : (x₂ * m + i₂) % m = i₂ := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi₂]
    have hi : i₁ = i₂ := hmod₁.symm.trans ((congrArg (· % m) h).trans hmod₂)
    subst hi
    have hx : x₁ = x₂ := Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)
    subst hx
    rfl

@[simp]
theorem encodeCopyEmb_apply (m : ℕ) (hm : 0 < m) (p : Fin m × ℕ) :
    encodeCopyEmb m hm p = p.2 * m + p.1.1 := by rfl

/-- Concrete polynomial-time cyclic-block reduction `Π ↦ C(Π)` from Ulam median to Ulam center
(`lem:median-to-center`, `inapproximability.tex:957–960, 1019–1023`). -/
def medianToCenter (insts : List (List ℕ)) : List (List ℕ) :=
  let m := insts.length
  (List.range m).map fun j =>
    (List.range m).flatMap fun i =>
      let idx := if j + i < m then j + i else j + i - m
      (insts.getD idx []).map fun x => x * m + i

/-- Extract the `i`-th copy block `ρ_i` from a candidate center ranking `τ` over `C(Π)`. -/
def extractBlock (m : ℕ) (τ : List ℕ) (i : ℕ) : List ℕ :=
  (τ.filter fun y => decide (y % m = i)).map (· / m)

/-- Polynomial-time lossless block extraction returning a median candidate `ρ` of minimum
`listMedianCost insts` among the `m` extracted blocks (`inapproximability.tex:959, 1055–1059`). -/
def extractFromCenter (p : List (List ℕ) × List ℕ) : List ℕ :=
  let insts := p.1
  let τ := p.2
  let m := insts.length
  let cands := (List.range m).map (extractBlock m τ)
  cands.foldl
    (fun best ρ => if decide (listMedianCost insts ρ < listMedianCost insts best) then ρ else best)
    (insts.headD [])

private theorem map_encodeCopyEmb_cyclicCenterInstance {insts : List (List ℕ)}
    (hinst : IsRankingInstance insts) :
    let hm : 0 < (toRankingList hinst).length := by
      rw [length_toRankingList]; exact List.length_pos_of_ne_nil hinst.1
    ((Ranking.cyclicCenterInstance (toRankingList hinst)).map fun σ =>
      (σ.mapEmbedding (encodeCopyEmb (toRankingList hinst).length hm)).toList) =
      medianToCenter insts := by
  intro hm
  have hlen : (toRankingList hinst).length = insts.length := length_toRankingList hinst
  unfold medianToCenter
  apply List.ext_getElem (by simp [Ranking.length_cyclicCenterInstance, hlen])
  intro j hj₁ hj₂
  have hj_cyc : j < (Ranking.cyclicCenterInstance (toRankingList hinst)).length := by
    simpa using hj₁
  simp only [List.getElem_map, List.getElem_range,
    Ranking.getElem_cyclicCenterInstance _ j hj_cyc,
    Ranking.mapEmbedding_toList, Ranking.concatCopies_toList, Ranking.tagCopy_toList,
    List.map_flatMap, List.map_map]
  have hj_lt : j < insts.length := by simpa using hj₂
  have hfin_eq :
      ((List.finRange (toRankingList hinst).length).flatMap fun i =>
        List.map ((encodeCopyEmb (toRankingList hinst).length hm) ∘ fun x => (i, x))
          ((toRankingList hinst)[(j +
            i.1) % (toRankingList hinst).length]'(Nat.mod_lt _ hm)).toList) =
      ((List.range insts.length).flatMap fun i =>
        let idx := if j + i < insts.length then j + i else j + i - insts.length
        (insts.getD idx []).map fun x => x * insts.length + i) := by
    have hflat {α β : Type} (l : List α) (f : α → List β) : l.flatMap f = (l.map f).flatten := by
      induction l with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [hflat, hflat]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi_lt : i < insts.length := by simpa using hi₂
    have hmod_eq : (j + i) % insts.length =
        if j + i < insts.length then j + i else j + i - insts.length := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsub : j + i = (j + i - insts.length) + insts.length := by omega
        calc
          (j + i) % insts.length
            = ((j + i - insts.length) + insts.length) % insts.length :=
              congrArg (· % insts.length) hsub
          _ = j + i - insts.length := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hidx_lt : ((j + i) % insts.length) < insts.length :=
      Nat.mod_lt _ (List.length_pos_of_ne_nil hinst.1)
    have htoList :
        ((toRankingList hinst)[(j + i) % (toRankingList hinst).length]'(Nat.mod_lt _ hm)).toList =
          insts[(j + i) % insts.length]'hidx_lt := by
      have hget := congrArg (fun l : List (List ℕ) => l[(j + i) % (toRankingList hinst).length]?)
        (map_toList_toRankingList hinst)
      simp only [List.getElem?_map, List.getElem?_eq_getElem (Nat.mod_lt (j + i) hm)] at hget
      have hget2 : insts[(j + i) % (toRankingList hinst).length]? =
          some (insts[(j + i) % insts.length]'hidx_lt) := by
        simp [hlen, List.getElem?_eq_getElem hidx_lt]
      exact Option.some.inj (hget.trans hget2)
    dsimp only [Fin.cast]
    rw [htoList, ← hmod_eq, List.getD_eq_getElem _ _ hidx_lt]
    simp [hlen, Function.comp_def]
  exact hfin_eq

/-- `medianToCenter` is computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_medianToCenter :
    ComputableInPolyTime medianToCenter encUlamInstance encUlamInstance := by
  have hm_un : ComputableInPolyTime (fun insts : List (List ℕ) => insts.length)
      encUlamInstance encUnary := length_list encRanking
  refine mapWithInput (range.comp hm_un) ?_
  let encJ := encPair encUlamInstance encUnary
  refine flatMapWithInput (range.comp (hm_un.comp (fst _ _))) ?_
  let encJI := encPair encJ encUnary
  have hm_ji : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.length)
      encJI encUnary := hm_un.comp (fst _ _).fst'
  have hj_ji : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.2)
      encJI encUnary := (fst _ _).snd'
  have hi_ji : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.2)
      encJI encUnary := snd _ _
  have hsum_ji := unary_add' hj_ji hi_ji
  have hidx_ji : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ =>
        if p.1.2 + p.2 < p.1.1.length then p.1.2 + p.2 else p.1.2 + p.2 - p.1.1.length)
      encJI encUnary :=
    ite_decide (unary_lt.comp (hsum_ji.prod hm_ji)) hsum_ji (unary_sub' hsum_ji hm_ji)
  have hperm : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ =>
        p.1.1.getD
          (if p.1.2 + p.2 < p.1.1.length then p.1.2 + p.2 else p.1.2 + p.2 - p.1.1.length) [])
      encJI encRanking :=
    listGetDWithInput (fst _ _).fst' hidx_ji []
  have hm_bin : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.length) encJI
      encNat := unary_to_binary.comp hm_ji
  have hi_bin : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.2) encJI encNat :=
    unary_to_binary.comp hi_ji
  exact mapWith
    (binary_add'
      (binary_mul' (snd (encPair encNat encNat) encNat) (fst (encPair encNat encNat) encNat).fst')
      (fst (encPair encNat encNat) encNat).snd')
    (hm_bin.prod hi_bin) hperm

/-- `extractFromCenter` is computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_extractFromCenter :
    ComputableInPolyTime extractFromCenter (encPair encUlamInstance encRanking) encRanking := by
  let encIT := encPair encUlamInstance encRanking
  have hm_un : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => p.1.length)
      encIT encUnary := (length_list encRanking).comp (fst encUlamInstance encRanking)
  have hcands : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        (List.range p.1.length).map (extractBlock p.1.length p.2))
      encIT encUlamInstance := by
    refine mapWithInput (range.comp hm_un) ?_
    let encITI := encPair encIT encUnary
    have hm_bin : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.length)
        encITI encNat := unary_to_binary.comp (hm_un.comp (fst encIT encUnary))
    have hi_bin : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.2)
        encITI encNat := unary_to_binary.comp (snd encIT encUnary)
    have hτ : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2)
        encITI encRanking := (fst encIT encUnary).snd'
    have hfilt : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ =>
          q.1.2.filter fun y => decide (y % q.1.1.length = q.2))
        encITI encRanking :=
      filterWithInput hτ (decide_eq'
        (binary_mod' (snd encITI encNat) (hm_bin.comp (fst encITI encNat)))
        (hi_bin.comp (fst encITI encNat)))
    exact mapWith (binary_div' (snd encNat encNat) (fst encNat encNat)) hm_bin hfilt
  have hinit : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => p.1.headD [])
      encIT encRanking := (headD []).comp (fst encUlamInstance encRanking)
  have hstep : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × List ℕ =>
        if decide (listMedianCost q.1.1 q.2 < listMedianCost q.1.1 q.1.2) then q.2 else q.1.2)
      (encPair (encPair encUlamInstance encRanking) encRanking) encRanking := by
    let encIB := encPair encUlamInstance encRanking
    have hc_new := computableInPolyTime_listMedianCost.comp
      ((fst encIB encRanking).fst'.prod (snd encIB encRanking))
    have hc_best := computableInPolyTime_listMedianCost.comp (fst encIB encRanking)
    exact ite (binary_lt' hc_new hc_best) (snd encIB encRanking) (fst encIB encRanking).snd'
  obtain ⟨cC, dC, hC_bound⟩ := hcands.polyBounded_length.exists_le
  refine (foldlWith_spec (encIn := encIT) (encA := encRanking) (encB := encRanking)
    (encL := encUlamInstance) (encP := encUlamInstance)
    (step := fun insts best ρ =>
      if decide (listMedianCost insts ρ < listMedianCost insts best) then ρ else best)
    (fst encUlamInstance encRanking) hcands hinit hstep
    (fun p consumed best => best = p.1.headD [] ∨ best ∈ consumed)
    (fun _ => Or.inl rfl)
    (fun p consumed best ρ _ hbest => by
      split_ifs
      · exact Or.inr (by simp)
      · rcases hbest with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append_left _ h))
    (size := fun p => (encIT p).length + cC * ((encIT p).length + 1) ^ dC)
    (PolyBounded.self.add (PolyBounded.of_forall_le cC dC fun _ => le_rfl))
    (fun p consumed best hpref hbest => by
      rcases hbest with rfl | hmem
      · cases hp : p.1 with
        | nil => simp
        | cons π₀ rest =>
          have h1 := SizedListEncoding.length_elem_le (encA := encRanking)
            (encL := encUlamInstance) (π₀ :: rest) π₀ List.mem_cons_self
          have h2 : (encUlamInstance p.1).length ≤ (encIT p).length := by
            simp only [encIT, length_encPair]; omega
          rw [← hp] at h1
          simp only [hp, List.headD_cons] at *
          omega
      · have hmem_all := hpref.subset hmem
        have h1 := SizedListEncoding.length_elem_le (encA := encRanking)
          (encL := encUlamInstance) _ best hmem_all
        have h2 := hC_bound p
        omega)).1

/-- **Lemma 4.2** (`lem:median-to-center`, `inapproximability.tex:957–960, 1018–1060`):
`medianToCenter` and `extractFromCenter` run in polynomial time, and for every Ulam median instance
`insts` of `m` permutations over an alphabet of size `n`:
1. `medianToCenter insts` is a valid Ulam center instance of `m` permutations over an alphabet of
   size `m * n`;
2. `listOptCenter (medianToCenter insts) = listOptMedian insts`;
3. From any valid center candidate `τ` of `medianToCenter insts`, `extractFromCenter (insts, τ)`
   is a valid median candidate of `insts` with
   `listMedianCost insts (extractFromCenter (insts, τ)) ≤
     listCenterRadius (medianToCenter insts) τ`. -/
theorem lem_median_to_center :
    ComputableInPolyTime medianToCenter encUlamInstance encUlamInstance ∧
    ComputableInPolyTime extractFromCenter (encPair encUlamInstance encRanking) encRanking ∧
    ∀ {insts : List (List ℕ)}, IsRankingInstance insts →
      IsRankingInstance (medianToCenter insts) ∧
      (medianToCenter insts).length = insts.length ∧
      alphabetSize (medianToCenter insts) = insts.length * alphabetSize insts ∧
      listOptCenter (medianToCenter insts) = listOptMedian insts ∧
      ∀ {τ : List ℕ}, IsRankingOf (medianToCenter insts) τ →
        IsRankingOf insts (extractFromCenter (insts, τ)) ∧
        listMedianCost insts (extractFromCenter (insts, τ)) ≤
          listCenterRadius (medianToCenter insts) τ := by
  refine ⟨computableInPolyTime_medianToCenter, computableInPolyTime_extractFromCenter, ?_⟩
  intro insts hinst
  set R := toRankingList hinst
  have hR_ne : R ≠ [] := toRankingList_ne_nil hinst
  have hR_len : R.length = insts.length := length_toRankingList hinst
  have hm : 0 < R.length := List.length_pos_iff.mpr hR_ne
  let emb := encodeCopyEmb R.length hm
  set cyc := Ranking.cyclicCenterInstance R
  have hcyc_ne : cyc ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [Ranking.length_cyclicCenterInstance] at this
    exact hR_ne (List.length_eq_zero_iff.mp this)
  let cycEmb :
      List (Ranking (((Finset.univ : Finset (Fin R.length)) ×ˢ instanceAlphabet insts).map emb)) :=
    cyc.map fun σ => σ.mapEmbedding emb
  have hcycEmb_ne : cycEmb ≠ [] := by simp [cycEmb, hcyc_ne]
  have hmed_eq : cycEmb.map Ranking.toList = medianToCenter insts := by
    simpa [cycEmb, List.map_map, Function.comp_def, cyc, R, emb] using
      map_encodeCopyEmb_cyclicCenterInstance hinst
  have hinst_ctr : IsRankingInstance (medianToCenter insts) :=
    hmed_eq ▸ isRankingInstance_map_toList hcycEmb_ne
  have hlen_ctr : (medianToCenter insts).length = insts.length := by
    simp [medianToCenter]
  have halph_ctr : alphabetSize (medianToCenter insts) = insts.length * alphabetSize insts := by
    rw [← hmed_eq, alphabetSize_map_toList hcycEmb_ne, Finset.card_map, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, hR_len, card_instanceAlphabet_eq_alphabetSize hinst]
  have hopt_ctr_emb : Ranking.optCenter cycEmb = Ranking.optCenter cyc := by
    let S' := (Finset.univ : Finset (Fin R.length)) ×ˢ instanceAlphabet insts
    have hbij (r' : Ranking (S'.map emb)) :
        ∃ r : Ranking S', r.mapEmbedding emb = r' := by
      let pre : List (Fin R.length × ℕ) := r'.toList.map fun y =>
        (⟨y % R.length, Nat.mod_lt y hm⟩, y / R.length)
      have hmap_pre : pre.map emb = r'.toList := by
        have hid : ∀ y ∈ r'.toList, emb (⟨y % R.length, Nat.mod_lt y hm⟩, y / R.length) = y := by
          intro y hy
          have hy_mem := (r'.mem_iff y).mp hy
          obtain ⟨⟨i, x⟩, _, rfl⟩ := Finset.mem_map.mp hy_mem
          dsimp only [emb]
          rw [encodeCopyEmb_apply, encodeCopyEmb_apply]
          dsimp only
          have hmod : (x * R.length + i.1) % R.length = i.1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
          have hdiv : (x * R.length + i.1) / R.length = x := by
            rw [Nat.mul_comm x R.length, Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, Nat.add_zero]
          rw [hdiv, hmod]
        rw [List.map_map]
        exact (List.map_congr_left hid).trans (List.map_id _)
      refine ⟨⟨pre, ?_, fun p => ?_⟩, ?_⟩
      · exact List.Nodup.of_map emb (hmap_pre.symm ▸ r'.nodup)
      · rw [← List.mem_map_of_injective emb.injective, hmap_pre, r'.mem_iff, Finset.mem_map' emb]
      · apply Ranking.ext
        rw [Ranking.mapEmbedding_toList]
        exact hmap_pre
    have hrad_map (r : Ranking S') :
        Ranking.centerRadius cycEmb (r.mapEmbedding emb) = Ranking.centerRadius cyc r :=
      Ranking.centerRadius_mapEmbedding emb cyc r
    refine le_antisymm ?_ ?_
    · obtain ⟨r, hr⟩ := Ranking.exists_eq_optCenter cyc
      exact (Ranking.optCenter_le cycEmb (r.mapEmbedding emb)).trans_eq ((hrad_map r).trans hr)
    · obtain ⟨r', hr'⟩ := Ranking.exists_eq_optCenter cycEmb
      obtain ⟨r, rfl⟩ := hbij r'
      exact (Ranking.optCenter_le cyc r).trans_eq ((hrad_map r).symm.trans hr')
  have hopt_eq : listOptCenter (medianToCenter insts) = listOptMedian insts := by
    have hm_opt := listOptMedian_map_toList hR_ne
    rw [map_toList_toRankingList hinst] at hm_opt
    rw [← hmed_eq, listOptCenter_map_toList hcycEmb_ne, hopt_ctr_emb,
      Ranking.optCenter_cyclicCenterInstance hR_ne, hm_opt]
  refine ⟨hinst_ctr, hlen_ctr, halph_ctr, hopt_eq, ?_⟩
  intro τ hτ
  obtain ⟨τEmb, rfl⟩ := (isRankingOf_map_toList_iff hcycEmb_ne τ).mp (hmed_eq ▸ hτ)
  let S' := (Finset.univ : Finset (Fin R.length)) ×ˢ instanceAlphabet insts
  have hbij_τ : ∃ τR : Ranking S', τR.mapEmbedding emb = τEmb := by
    let pre : List (Fin R.length × ℕ) := τEmb.toList.map fun y =>
      (⟨y % R.length, Nat.mod_lt y hm⟩, y / R.length)
    have hmap_pre : pre.map emb = τEmb.toList := by
      have hid : ∀ y ∈ τEmb.toList, emb (⟨y % R.length, Nat.mod_lt y hm⟩, y / R.length) = y := by
        intro y hy
        obtain ⟨⟨i, x⟩, _, rfl⟩ := Finset.mem_map.mp ((τEmb.mem_iff y).mp hy)
        dsimp only [emb]
        rw [encodeCopyEmb_apply, encodeCopyEmb_apply]
        dsimp only
        have hmod : (x * R.length + i.1) % R.length = i.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
        have hdiv : (x * R.length + i.1) / R.length = x := by
          rw [Nat.mul_comm x R.length, Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, Nat.add_zero]
        rw [hdiv, hmod]
      rw [List.map_map]
      exact (List.map_congr_left hid).trans (List.map_id _)
    refine ⟨⟨pre, List.Nodup.of_map emb (hmap_pre.symm ▸ τEmb.nodup), fun p => ?_⟩, ?_⟩
    · rw [← List.mem_map_of_injective emb.injective, hmap_pre, τEmb.mem_iff, Finset.mem_map' emb]
    · apply Ranking.ext
      rw [Ranking.mapEmbedding_toList]
      exact hmap_pre
  obtain ⟨τR, rfl⟩ := hbij_τ
  have hextract_block (i : Fin R.length) :
      extractBlock insts.length (τR.mapEmbedding emb).toList i.1 =
        (Ranking.extractCopy τR i).toList := by
    simp only [extractBlock, Ranking.mapEmbedding_toList, Ranking.extractCopy_toList,
      List.filter_map, List.map_map, ← hR_len]
    have hf : (fun p : Fin R.length × ℕ => decide ((emb p) % R.length = i.1)) =
        fun p => decide (p.1 = i) := by
      funext ⟨j, x⟩
      dsimp only [emb]
      rw [encodeCopyEmb_apply]
      dsimp only
      have hmod : (x * R.length + j.1) % R.length = j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      rw [hmod]
      simp [Fin.ext_iff]
    have hg : ((· / R.length) ∘ emb) = Prod.snd := by
      funext ⟨j, x⟩
      dsimp only [Function.comp_apply, emb]
      rw [encodeCopyEmb_apply]
      dsimp only
      rw [Nat.mul_comm x R.length, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, Nat.add_zero]
    rw [hg]
    congr 1
    exact List.filter_congr fun p _ => congrFun hf p
  obtain ⟨iStar, hiStar⟩ := Ranking.exists_block_medianCost_le_centerRadius hR_ne τR
  have hrad_eq : listCenterRadius (medianToCenter insts) (τR.mapEmbedding emb).toList =
      Ranking.centerRadius cyc τR := by
    rw [← hmed_eq, listCenterRadius_map_toList]
    exact Ranking.centerRadius_mapEmbedding emb cyc τR
  have hcost_iStar :
      listMedianCost insts (extractBlock insts.length (τR.mapEmbedding emb).toList iStar.1) ≤
        listCenterRadius (medianToCenter insts) (τR.mapEmbedding emb).toList := by
    have hm_cost := listMedianCost_map_toList R (Ranking.extractCopy τR iStar)
    rw [map_toList_toRankingList hinst] at hm_cost
    rw [hextract_block iStar, hrad_eq, hm_cost]
    exact hiStar
  -- Fold invariant on `cands`: preserves `IsRankingOf insts` and `cost best ≤ cost ρ` for all `ρ`.
  set cands := (List.range insts.length).map
    (extractBlock insts.length (τR.mapEmbedding emb).toList)
  have hcands_rank : ∀ ρ ∈ cands, IsRankingOf insts ρ := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hρ
    let ik : Fin R.length := ⟨k, hR_len ▸ List.mem_range.mp hk⟩
    have hm_rank := isRankingOf_map_toList_iff hR_ne (Ranking.extractCopy τR ik).toList
    rw [map_toList_toRankingList hinst] at hm_rank
    rw [hextract_block ik]
    exact hm_rank.mpr ⟨Ranking.extractCopy τR ik, rfl⟩
  have hhead_rank : IsRankingOf insts (insts.headD []) := by
    rcases insts with _ | ⟨π₀, rest⟩
    · exact False.elim (hinst.1 rfl)
    · exact ⟨(hinst.2 π₀ List.mem_cons_self).1, List.Perm.refl _⟩
  have hfold_inv : ∀ (l : List (List ℕ)) (acc : List ℕ),
      IsRankingOf insts acc → (∀ ρ ∈ l, IsRankingOf insts ρ) →
      let res := l.foldl (fun best ρ =>
        if decide (listMedianCost insts ρ < listMedianCost insts best) then ρ else best) acc
      IsRankingOf insts res ∧ listMedianCost insts res ≤ listMedianCost insts acc ∧
        ∀ ρ ∈ l, listMedianCost insts res ≤ listMedianCost insts ρ := by
    intro l
    induction l with
    | nil =>
      intro acc hacc _
      exact ⟨hacc, le_rfl, fun _ h => nomatch h⟩
    | cons a tl ih =>
      intro acc hacc hall
      dsimp only [List.foldl_cons]
      let acc' := if decide (listMedianCost insts a < listMedianCost insts acc) then a else acc
      have hacc'_rank : IsRankingOf insts acc' := by
        dsimp only [acc']; split_ifs
        · exact hall a List.mem_cons_self
        · exact hacc
      have hacc'_le_acc : listMedianCost insts acc' ≤ listMedianCost insts acc := by
        dsimp only [acc']; split_ifs with hlt
        · exact (decide_eq_true_eq.mp hlt).le
        · exact le_rfl
      have hacc'_le_a : listMedianCost insts acc' ≤ listMedianCost insts a := by
        dsimp only [acc']; split_ifs with hlt
        · exact le_rfl
        · exact not_lt.mp (decide_eq_false_iff_not.mp
            (Bool.eq_false_iff.mpr hlt))
      obtain ⟨hres_rank, hres_le_acc', hres_tl⟩ :=
        ih acc' hacc'_rank (fun ρ hρ => hall ρ (List.mem_cons_of_mem _ hρ))
      refine ⟨hres_rank, hres_le_acc'.trans hacc'_le_acc, fun ρ hρ => ?_⟩
      rcases List.mem_cons.mp hρ with rfl | htl
      · exact hres_le_acc'.trans hacc'_le_a
      · exact hres_tl ρ htl
  obtain ⟨hout_rank, _, hout_le_all⟩ := hfold_inv cands (insts.headD []) hhead_rank hcands_rank
  have hiStar_mem : extractBlock insts.length (τR.mapEmbedding emb).toList iStar.1 ∈ cands :=
    List.mem_map.mpr ⟨iStar.1, List.mem_range.mpr (hR_len ▸ iStar.2), rfl⟩
  exact ⟨hout_rank, (hout_le_all _ hiStar_mem).trans hcost_iStar⟩

/-- **Theorem 1.3** (`thm:center-hardness`, `inapproximability.tex:138–141, 953, 1062–1068`):
unless `P = NP`, for any `ε > 0`, there is no polynomial-time algorithm `A` that approximates the
Ulam center within a factor of `51 / 50 - ε`, even when the input consists of four permutations. -/
theorem thm_center_hardness {ε : ℝ} (hε : 0 < ε) {A : List (List ℕ) → List ℕ}
    (hA : ComputableInPolyTime A encUlamInstance encRanking)
    (happrox : ∀ insts : List (List ℕ), IsRankingInstance insts → insts.length = 4 →
      IsRankingOf insts (A insts) ∧
        (listCenterRadius insts (A insts) : ℝ) ≤ (51 / 50 - ε) * (listOptCenter insts : ℝ))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  let A_med (insts : List (List ℕ)) : List ℕ :=
    extractFromCenter (insts, A (medianToCenter insts))
  have hA_med_poly : ComputableInPolyTime A_med encUlamInstance encRanking :=
    computableInPolyTime_extractFromCenter.comp
      (id'.prod (hA.comp computableInPolyTime_medianToCenter))
  refine thm_four_input_hardness hε hA_med_poly (fun insts hinst hlen4 => ?_) enc
  obtain ⟨_, _, hred⟩ := lem_median_to_center
  obtain ⟨hctr_inst, hctr_len, _, hopt_eq, hextr⟩ := hred hinst
  obtain ⟨hA_rank, hA_rad⟩ := happrox (medianToCenter insts) hctr_inst (hctr_len.trans hlen4)
  obtain ⟨hmed_rank, hmed_le_rad⟩ := hextr hA_rank
  refine ⟨hmed_rank, ?_⟩
  have hmed_le_real : (listMedianCost insts (A_med insts) : ℝ) ≤
      (listCenterRadius (medianToCenter insts) (A (medianToCenter insts)) : ℝ) := by
    exact_mod_cast hmed_le_rad
  rw [hopt_eq] at hA_rad
  exact hmed_le_real.trans hA_rad

/-- **Theorem 1.4** (`thm:center-additive-hardness`, `inapproximability.tex:145–148, 1072–1080`):
unless `P = NP`, for any `0 < ε ≤ 1 / 300`, there is no polynomial-time algorithm `A` that computes
an `ε n`-additive approximation of the Ulam center with `m` input permutations over an alphabet of
size `n`, even when `m = 4`. -/
theorem thm_center_additive_hardness {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 300)
    {A : List (List ℕ) → List ℕ}
    (hA : ComputableInPolyTime A encUlamInstance encRanking)
    (happrox : ∀ insts : List (List ℕ), IsRankingInstance insts → insts.length = 4 →
      IsRankingOf insts (A insts) ∧
        (listCenterRadius insts (A insts) : ℝ) ≤
          (listOptCenter insts : ℝ) + ε * (alphabetSize insts : ℝ))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  let A_med (insts : List (List ℕ)) : List ℕ :=
    extractFromCenter (insts, A (medianToCenter insts))
  have hA_med_poly : ComputableInPolyTime A_med encUlamInstance encRanking :=
    computableInPolyTime_extractFromCenter.comp
      (id'.prod (hA.comp computableInPolyTime_medianToCenter))
  refine thm_median_additive_hardness hε0 hε hA_med_poly (fun insts hinst hlen4 => ?_) enc
  obtain ⟨_, _, hred⟩ := lem_median_to_center
  obtain ⟨hctr_inst, hctr_len, hctr_alph, hopt_eq, hextr⟩ := hred hinst
  obtain ⟨hA_rank, hA_rad⟩ := happrox (medianToCenter insts) hctr_inst (hctr_len.trans hlen4)
  obtain ⟨hmed_rank, hmed_le_rad⟩ := hextr hA_rank
  refine ⟨hmed_rank, ?_⟩
  have hmed_le_real : (listMedianCost insts (A_med insts) : ℝ) ≤
      (listCenterRadius (medianToCenter insts) (A (medianToCenter insts)) : ℝ) := by
    exact_mod_cast hmed_le_rad
  rw [hopt_eq, hctr_alph, hlen4] at hA_rad
  have hm4 : (numRankings insts : ℝ) = 4 := by exact_mod_cast hlen4
  rw [hm4]
  push_cast at hA_rad
  linarith

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- Concrete 2-equation MAX-E3-LIN-2 instance over distinct variables (`q = 2`) witnessing joint
habitation of `IsDistinctThreeLinSystem`, `reduceMaxE3Lin`, `medianToCenter`, positive
`listOptMedian = 51`, and positive `listOptCenter = 51` on `m = 4` permutations over alphabets of
size `73` and `292`. -/
theorem nonvacuity_four_input_reduction :
    ∃ E : CSP Bool ℕ,
      E.length = 2 ∧
      IsDistinctThreeLinSystem E ∧
      IsRankingInstance (reduceMaxE3Lin E) ∧
      (reduceMaxE3Lin E).length = 4 ∧
      alphabetSize (reduceMaxE3Lin E) = 73 ∧
      listOptMedian (reduceMaxE3Lin E) = 51 ∧
      IsRankingInstance (medianToCenter (reduceMaxE3Lin E)) ∧
      (medianToCenter (reduceMaxE3Lin E)).length = 4 ∧
      alphabetSize (medianToCenter (reduceMaxE3Lin E)) = 292 ∧
      listOptCenter (medianToCenter (reduceMaxE3Lin E)) = 51 := by
  let E : CSP Bool ℕ := [⟨false, [0, 1, 2]⟩, ⟨true, [0, 1, 2]⟩]
  have hdist : IsDistinctThreeLinSystem E := by
    intro e he
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  have hoptLin : optLin E = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨σ, hσ⟩ := exists_valLin_eq_optLin E
      rw [← hσ]
      simp only [E, valLin_cons, valLin_nil, Constraint.eval, List.map, paritySem_eq_parity3]
      cases parity3 (σ 0) (σ 1) (σ 2) <;> decide
    · have h1 : valLin E (fun _ => false) = 1 := by decide
      exact h1 ▸ valLin_le_optLin E (fun _ => false)
  have hinst := isRankingInstance_reduceMaxE3Lin hdist.isThreeLinSystem
  obtain ⟨_, _, hred⟩ := lem_median_to_center
  obtain ⟨hctr_inst, hctr_len, hctr_alph, hopt_ctr, _⟩ := hred hinst
  have hmed_opt : listOptMedian (reduceMaxE3Lin E) = 51 := by
    rw [lem_affine_opt hdist.isThreeLinSystem, hoptLin]
    rfl
  have halph : alphabetSize (reduceMaxE3Lin E) = 73 := by
    rw [alphabetSize_reduceMaxE3Lin hdist.isThreeLinSystem]
    rfl
  exact ⟨E, rfl, hdist, hinst, length_reduceMaxE3Lin E, halph, hmed_opt, hctr_inst,
    hctr_len.trans (length_reduceMaxE3Lin E), by rw [hctr_alph, length_reduceMaxE3Lin, halph],
    hopt_ctr.trans hmed_opt⟩

end Papers.arxiv_2608_29180
