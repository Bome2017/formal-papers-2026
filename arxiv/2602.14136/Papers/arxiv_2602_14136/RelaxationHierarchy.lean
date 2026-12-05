module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14136.RealShorSDP
public import Papers.arxiv_2602_14136.ChordalSDP
public import Papers.arxiv_2602_14136.QCRelaxation

/-!
# Market-Based Convex Relaxation Hierarchy, Exactness Recovery, and Meshed Chordal Benchmark

This module formalizes under standard Lean axioms the unified feasibility and social-welfare
hierarchy across Shor's complex and real semidefinite programming (SDP) relaxations, the chordal
clique-tree SDP relaxation, the Quadratic Convex (QC) relaxation, Jabr's second-order cone
programming (SOCP) relaxation, and the DC linear approximation for market-based AC optimal power
flow (ACOPF), following Ata Keskin, *Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations
for Large-Scale Market-Based AC Optimal Power Flow* (`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.shorToJabrVariables`,
  `Papers.arxiv_2602_14136.jabrShorBlock_shorToJabrVariables`,
  `Papers.arxiv_2602_14136.IsComplexShorFeasible.isJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.IsRealShorFeasible.isJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.IsChordalSDPFeasible.exists_isJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.jabrCycleWitness_not_complexShorFeasible`: projection of Shor's SDP
  variables onto Jabr's pairwise SOCP variables via `2 × 2` principal Hermitian blocks, with
  strictness of `Shor SDP ⊊ Jabr SOCP` in directed line-flow space on meshed networks.
- `Papers.arxiv_2602_14136.IsMarketClassicalACOPFFeasible`,
  `Papers.arxiv_2602_14136.IsMarketBinaryACOPFFeasible`,
  `Papers.arxiv_2602_14136.IsMarketContinuousACOPFFeasible`,
  `Papers.arxiv_2602_14136.IsMarketComplexShorFeasible`,
  `Papers.arxiv_2602_14136.IsMarketRealShorFeasible`,
  `Papers.arxiv_2602_14136.IsMarketChordalSDPFeasible`,
  `Papers.arxiv_2602_14136.IsMarketQCRelaxationFeasible`,
  `Papers.arxiv_2602_14136.IsMarketJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.IsMarketSignConsistentDCOPFFeasible`,
  `Papers.arxiv_2602_14136.IsMarketLiteralDCOPFFeasible`: coupled market-clearing formulations,
  dispatch convexity, nearest-integer commitment rounding (`roundCommitmentScalar`,
  `MarketDispatch.roundCommitment`), tolerance-relaxed flow consistency
  (`IsToleranceFlowConsistent`), and physical accuracy metrics (`currentPhasorDiscrepancy`,
  `thermalLimitExcess`).
- `Papers.arxiv_2602_14136.bddAbove_socialWelfare_image`,
  `Papers.arxiv_2602_14136.optimalMarketWelfare`,
  `Papers.arxiv_2602_14136.marketComplexShorSet_eq_marketRealShorSet`,
  `Papers.arxiv_2602_14136.marketChordalSDPSet_eq_marketComplexShorSet`,
  `Papers.arxiv_2602_14136.optimalMarketWelfare_hierarchy`,
  `Papers.arxiv_2602_14136.optimalMarketWelfare_acopf_le_qc`,
  `Papers.arxiv_2602_14136.optimalMarketWelfare_qc_le_jabr`,
  `Papers.arxiv_2602_14136.exists_globalOptimal_acopf_of_rankOne_complexShor`,
  `Papers.arxiv_2602_14136.exists_globalOptimal_acopf_of_radial_jabr`: supremum boundedness,
  complete dispatch-region and optimal social-welfare hierarchy, and exact global ACOPF welfare
  recovery under rank-one SDP and radial SOCP conditions.
- `Papers.arxiv_2602_14136.diamondPowerNet`,
  `Papers.arxiv_2602_14136.diamondMarket`,
  `Papers.arxiv_2602_14136.diamondACDispatch_jointly_feasible_all_ten`,
  `Papers.arxiv_2602_14136.exists_dcopf_strictly_exceeds_jabr_and_acopf`: 4-bus meshed chordal
  diamond network jointly inhabiting all 10 formulations and proving strict DCOPF welfare
  overestimation relative to Jabr SOCP, Chordal/Shor SDP, QC, and ACOPF.

## Source correspondence

- Section 1, Section 6 & Appendix A (`Introduction`, `Results and Discussion`, `Tolerance-Based
  Flow Consistency`, lines 45–48, 860–965, 1020–1060): relaxation tightness, social-welfare
  ordering, physical current/thermal accuracy metrics, and DCOPF welfare overestimation
  (`optimalMarketWelfare_hierarchy`, `currentPhasorDiscrepancy`, `thermalLimitExcess`,
  `IsToleranceFlowConsistent`, `diamondACDispatch_jointly_feasible_all_ten`,
  `exists_dcopf_strictly_exceeds_jabr_and_acopf`).
- Section 3 (`Problem Formulation`, lines 85–150): coupled market-clearing formulations
  (`IsMarketClassicalACOPFFeasible` through `IsMarketLiteralDCOPFFeasible`) and exact global welfare
  recovery (`exists_globalOptimal_acopf_of_rankOne_complexShor`,
  `exists_globalOptimal_acopf_of_radial_jabr`).
- Section 4.5 (`Jabr's Relaxation (SOCP)`, lines 609–621): projection of Shor's lifted matrix onto
  `2 × 2` Hermitian edge blocks (`shorToJabrVariables`, `jabrShorBlock_shorToJabrVariables`,
  `IsComplexShorFeasible.isJabrSOCPFeasible`, `jabrCycleWitness_not_complexShorFeasible`).
- Section 5 (`Implementation`, lines 824–828): continuous commitment relaxation and nearest-integer
  unit-commitment rounding (`roundCommitmentScalar`, `MarketDispatch.roundCommitment`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix SimpleGraph
open scoped ComplexOrder

namespace Papers.arxiv_2602_14136

/-! ### 1. Shor-to-Jabr Projection (`Shor SDP ⊆ Jabr SOCP`) and Meshed Strictness -/

section ShorToJabr

/-- Canonical projection of a complex Shor matrix trajectory `W : T → Matrix V V ℂ` and directed
line flows `(pFlow, qFlow)` onto Jabr's pairwise variable bundle `(c, s, pFlow, qFlow)`, reading
`c_{vwt} = \mathrm{Re}(W_{vwt})` and `s_{vwt} = \mathrm{Im}(W_{vwt})`. -/
def shorToJabrVariables {V T : Type*} (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) : JabrVariables V T :=
  ⟨fun v w t ↦ (W t v w).re, fun v w t ↦ (W t v w).im, pFlow, qFlow⟩

lemma shorToJabrVariables_def {V T : Type*} (W : T → Matrix V V ℂ) (pFlow qFlow : V → V → T → ℝ) :
    shorToJabrVariables W pFlow qFlow =
      ⟨fun v w t ↦ (W t v w).re, fun v w t ↦ (W t v w).im, pFlow, qFlow⟩ := rfl

@[simp, grind =]
lemma shorToJabrVariables_c {V T : Type*} (W : T → Matrix V V ℂ) (pFlow qFlow : V → V → T → ℝ)
    (v w : V) (t : T) : (shorToJabrVariables W pFlow qFlow).c v w t = (W t v w).re := rfl

@[simp, grind =]
lemma shorToJabrVariables_s {V T : Type*} (W : T → Matrix V V ℂ) (pFlow qFlow : V → V → T → ℝ)
    (v w : V) (t : T) : (shorToJabrVariables W pFlow qFlow).s v w t = (W t v w).im := rfl

@[simp, grind =]
lemma shorToJabrVariables_pFlow {V T : Type*} (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) : (shorToJabrVariables W pFlow qFlow).pFlow = pFlow := rfl

@[simp, grind =]
lemma shorToJabrVariables_qFlow {V T : Type*} (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) : (shorToJabrVariables W pFlow qFlow).qFlow = qFlow := rfl

/-- Compatibility of `shorToJabrVariables` with rank-one lifting: projecting `complexRankOneLift`
recovers `jabrLiftComplex` identically. -/
theorem shorToJabrVariables_complexRankOneLift {V T : Type*} (Vphasor : V → T → ℂ)
    (pFlow qFlow : V → V → T → ℝ) :
    shorToJabrVariables (fun t ↦ complexRankOneLift (Vphasor · t)) pFlow qFlow =
      jabrLiftComplex Vphasor pFlow qFlow := by ext v w t <;> rfl

private lemma hermitian_diag_im_zero {V : Type*} {W : Matrix V V ℂ} (hH : W.IsHermitian) (v : V) :
    (W v v).im = 0 := by
  have h := congrArg Complex.im (hH.apply v v); simp only [RCLike.star_def, Complex.conj_im] at h
  linarith

/-- For any Hermitian matrix `W : Matrix V V ℂ` and any pair of buses `v, w : V`, Jabr's `2 × 2`
block `jabrShorBlock` assembled from the real and imaginary parts of `W` coincides identically with
the `2 × 2` principal submatrix `W.submatrix ![v, w] ![v, w]`. -/
theorem jabrShorBlock_shorToJabrVariables {V : Type*} {W : Matrix V V ℂ} (hH : W.IsHermitian)
    (v w : V) :
    jabrShorBlock (W v v).re (W w w).re (W v w).re (W v w).im = W.submatrix ![v, w] ![v, w] := by
  have hvv := hermitian_diag_im_zero hH v
  have hww := hermitian_diag_im_zero hH w
  have hwv : W w v = star (W v w) := (hH.apply w v).symm
  rw [jabrShorBlock_def]; ext i j; fin_cases i <;> fin_cases j
  · exact Complex.ext (by simp) (by simp [hvv])
  · exact Complex.ext (by simp) (by simp)
  · exact Complex.ext (by simp [hwv]) (by simp [hwv])
  · exact Complex.ext (by simp) (by simp [hww])

/-- **Shor SDP ⊆ Jabr SOCP Inclusion**: projecting any feasible solution `(W, pFlow, qFlow)` of
`IsComplexShorFeasible` via `shorToJabrVariables` yields a feasible solution of
`IsJabrSOCPFeasible` with identical directed line flows. -/
theorem IsComplexShorFeasible.isJabrSOCPFeasible {V T : Type*} {net : PowerNetwork V}
    {W : T → Matrix V V ℂ} {pFlow qFlow : V → V → T → ℝ}
    (h : IsComplexShorFeasible net W pFlow qFlow) :
    IsJabrSOCPFeasible net (shorToJabrVariables W pFlow qFlow) := by
  rw [isComplexShorFeasible_def] at h; rcases h with ⟨hPSD, hHerm, hp, hq, hSOCP, hv, href⟩
  rw [isJabrSOCPFeasible_def]
  refine ⟨fun v w t _ ↦ ?_, fun v w t _ ↦ ?_, fun v w t _ ↦ ?_,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ hv v t, fun t ↦ ?_⟩
  · simpa [RCLike.star_def, Complex.conj_re] using congrArg Complex.re ((hHerm t).apply w v)
  · have hskew := congrArg Complex.im ((hHerm t).apply w v)
    simp only [RCLike.star_def, Complex.conj_im, shorToJabrVariables_s] at hskew ⊢; linarith
  · rw [shorToJabrVariables_c, shorToJabrVariables_c, shorToJabrVariables_c,
      shorToJabrVariables_s, isJabrStandardSOC_iff_posSemidef_jabrShorBlock,
      jabrShorBlock_shorToJabrVariables (hHerm t) v w]
    exact (hPSD t).submatrix ![v, w]
  · rw [shorToJabrVariables_pFlow, hp v w t hadj, shorLiftedComplexFlow_def,
      PowerNetwork.seriesAdmittance_apply, jabrActiveFlow_def]
    simp only [shorToJabrVariables_c, shorToJabrVariables_s, RCLike.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      hermitian_diag_im_zero (hHerm t) v]; ring
  · rw [shorToJabrVariables_qFlow, hq v w t hadj, shorLiftedComplexFlow_def,
      PowerNetwork.seriesAdmittance_apply, jabrReactiveFlow_def]
    simp only [shorToJabrVariables_c, shorToJabrVariables_s, RCLike.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      hermitian_diag_im_zero (hHerm t) v]; ring
  · rw [shorToJabrVariables_c, href t, Complex.one_re]

/-- **Real Shor SDP ⊆ Jabr SOCP Inclusion**: any `2n × 2n` real Shor SDP solution projects via
`realToComplexShorMatrix` and `shorToJabrVariables` into `IsJabrSOCPFeasible`. -/
theorem IsRealShorFeasible.isJabrSOCPFeasible {V T : Type*} {n : ℕ} (e : Fin n ≃ V)
    {net : PowerNetwork V} {W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {pFlow qFlow : V → V → T → ℝ} (h : IsRealShorFeasible e net W_R pFlow qFlow) :
    IsJabrSOCPFeasible net
      (shorToJabrVariables (fun t ↦ realToComplexShorMatrix e (W_R t)) pFlow qFlow) :=
  (h.to_isComplexShorFeasible e).isJabrSOCPFeasible

/-- **Chordal SDP ⊆ Jabr SOCP Inclusion**: for any finite chordal supergraph `G_ext ≥ net.graph`
and tree decomposition `(T_C, C)` covering all maximal cliques of `G_ext`, every chordal SDP
feasible point admits a `JabrVariables` lift with identical directed line flows `(pFlow, qFlow)`
satisfying `IsJabrSOCPFeasible`. -/
theorem IsChordalSDPFeasible.exists_isJabrSOCPFeasible {V I T : Type*} [Fintype V] [Finite I]
    {net : PowerNetwork V} {G_ext : SimpleGraph V} {T_C : SimpleGraph I} {C : I → Finset V}
    (hle : net.graph ≤ G_ext) (hChord : G_ext.IsChordal)
    (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    {η : CliqueSelector net.graph C} {W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ}
    {pFlow qFlow : V → V → T → ℝ}
    (h : IsChordalSDPFeasible net T_C C η W_clique pFlow qFlow) :
    ∃ j : JabrVariables V T, j.pFlow = pFlow ∧ j.qFlow = qFlow ∧ IsJabrSOCPFeasible net j := by
  obtain ⟨W_hat, hW, -⟩ := h.exists_isComplexShorFeasible hle hChord hTD hCov
  exact ⟨shorToJabrVariables W_hat pFlow qFlow, rfl, rfl, hW.isJabrSOCPFeasible⟩

private lemma complex_shor_edge_diff_of_one_neg_one {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : W.IsHermitian) {p q : Fin 3 → Fin 3 → Unit → ℝ}
    (hp : ∀ (v w : Fin 3) (t : Unit), (meshedTriangleNet 1 (-1)).graph.Adj v w →
      p v w t = (shorLiftedComplexFlow ((meshedTriangleNet 1 (-1)).seriesAdmittance v w)
        (W v v) (W v w)).re)
    (hq : ∀ (v w : Fin 3) (t : Unit), (meshedTriangleNet 1 (-1)).graph.Adj v w →
      q v w t = (shorLiftedComplexFlow ((meshedTriangleNet 1 (-1)).seriesAdmittance v w)
        (W v v) (W v w)).im)
    {v w : Fin 3} (hadj : (meshedTriangleNet 1 (-1)).graph.Adj v w) :
    (W v v).re - (W v w).re = (p v w () + q v w ()) / 2 ∧
      (W v w).im = (p v w () - q v w ()) / 2 := by
  have hp' := hp v w () hadj; have hq' := hq v w () hadj
  have hY : (meshedTriangleNet 1 (-1)).seriesAdmittance v w = ⟨1, -1⟩ := rfl
  rw [hY, shorLiftedComplexFlow_def] at hp' hq'
  simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, hermitian_diag_im_zero hH v] at hp' hq'
  exact ⟨by linarith, by linarith⟩

/-- **Strictness of `Shor SDP ⊊ Jabr SOCP` in Directed Line-Flow Space**: on the meshed 3-bus
triangle network `net := meshedTriangleNet 1 (-1)`, `jabrCycleWitness` satisfies both
`IsJabrExactQuadFeasible` and `IsJabrSOCPFeasible`, yet its directed line-flow schedule
`(jabrCycleWitness.pFlow, jabrCycleWitness.qFlow)` admits **no** feasible matrix lift in
`IsComplexShorFeasible` (nor in `IsRealShorFeasible` or `IsChordalSDPFeasible` on `⊤`). -/
theorem jabrCycleWitness_not_complexShorFeasible :
    let net := meshedTriangleNet 1 (-1)
    net.IsMeshed ∧ IsJabrExactQuadFeasible net jabrCycleWitness ∧
      IsJabrSOCPFeasible net jabrCycleWitness ∧
      (¬ ∃ W : Unit → Matrix (Fin 3) (Fin 3) ℂ,
        IsComplexShorFeasible net W jabrCycleWitness.pFlow jabrCycleWitness.qFlow) ∧
      (¬ ∃ W_R : Unit → Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ,
        IsRealShorFeasible (Equiv.refl (Fin 3)) net W_R
          jabrCycleWitness.pFlow jabrCycleWitness.qFlow) := by
  intro net
  obtain ⟨hmesh, hexact, hjabr, -⟩ := jabrCycleWitness_strict_meshed_relaxation
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hnot_shor : ¬ ∃ W : Unit → Matrix (Fin 3) (Fin 3) ℂ,
      IsComplexShorFeasible net W jabrCycleWitness.pFlow jabrCycleWitness.qFlow := by
    rintro ⟨W, hW⟩; rw [isComplexShorFeasible_def] at hW
    rcases hW with ⟨hPSD, hHerm, hp, hq, -, -, href⟩
    let M : Matrix (Fin 3) (Fin 3) ℂ := W ()
    have hMH : M.IsHermitian := hHerm (); have hMP : M.PosSemidef := hPSD ()
    have h00 : M 0 0 = 1 := href ()
    have hedge_fwd {v w : Fin 3} (hadj : net.graph.Adj v w)
        (hp_val : jabrCycleWitness.pFlow v w () = jabrActiveFlow 1 (-1) 1 (1 / 2) (√3 / 2))
        (hq_val : jabrCycleWitness.qFlow v w () = jabrReactiveFlow 1 (-1) 1 (1 / 2) (√3 / 2)) :
        (M v v).re - (M v w).re = 1 / 2 ∧ (M v w).im = √3 / 2 := by
      obtain ⟨hre, him⟩ := complex_shor_edge_diff_of_one_neg_one hMH hp hq hadj
      rw [hp_val, hq_val, jabrActiveFlow_def, jabrReactiveFlow_def] at hre him
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hd01, hi01⟩ := hedge_fwd (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) rfl rfl
    obtain ⟨hd12, hi12⟩ := hedge_fwd (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) rfl rfl
    obtain ⟨hd20, hi20⟩ := hedge_fwd (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) rfl rfl
    have h00_re : (M 0 0).re = 1 := by rw [h00, Complex.one_re]
    have h01_re : (M 0 1).re = 1 / 2 := by linarith
    have h11_re : (M 1 1).re = 1 := by
      obtain ⟨hre10, -⟩ := complex_shor_edge_diff_of_one_neg_one hMH hp hq
        (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 0)
      have h10_re : (M 1 0).re = 1 / 2 := by
        simpa [RCLike.star_def, Complex.conj_re, h01_re] using
          (congrArg Complex.re (hMH.apply 1 0)).symm
      have hp10 : jabrCycleWitness.pFlow 1 0 () = jabrActiveFlow 1 (-1) 1 (1 / 2) (-(√3 / 2)) := rfl
      have hq10 : jabrCycleWitness.qFlow 1 0 () =
        jabrReactiveFlow 1 (-1) 1 (1 / 2) (-(√3 / 2)) := rfl
      rw [hp10, hq10, jabrActiveFlow_def, jabrReactiveFlow_def] at hre10; linarith
    have h12_re : (M 1 2).re = 1 / 2 := by linarith
    have h22_re : (M 2 2).re = 1 := by
      obtain ⟨hre21, -⟩ := complex_shor_edge_diff_of_one_neg_one hMH hp hq
        (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 1)
      have h21_re : (M 2 1).re = 1 / 2 := by
        simpa [RCLike.star_def, Complex.conj_re, h12_re] using
          (congrArg Complex.re (hMH.apply 2 1)).symm
      have hp21 : jabrCycleWitness.pFlow 2 1 () = jabrActiveFlow 1 (-1) 1 (1 / 2) (-(√3 / 2)) := rfl
      have hq21 : jabrCycleWitness.qFlow 2 1 () =
        jabrReactiveFlow 1 (-1) 1 (1 / 2) (-(√3 / 2)) := rfl
      rw [hp21, hq21, jabrActiveFlow_def, jabrReactiveFlow_def] at hre21; linarith
    have h11 : M 1 1 = 1 := Complex.ext h11_re (hermitian_diag_im_zero hMH 1)
    have h22 : M 2 2 = 1 := Complex.ext h22_re (hermitian_diag_im_zero hMH 2)
    let ω : ℂ := ⟨1 / 2, √3 / 2⟩
    have h01 : M 0 1 = ω := Complex.ext h01_re hi01
    have h10 : M 1 0 = star ω := (hMH.apply 1 0).symm.trans (congrArg star h01)
    have h12 : M 1 2 = ω := Complex.ext h12_re hi12
    have h21 : M 2 1 = star ω := (hMH.apply 2 1).symm.trans (congrArg star h12)
    have h20 : M 2 0 = ω := Complex.ext (by change (M 2 0).re = 1 / 2; linarith) hi20
    have h02 : M 0 2 = star ω := (hMH.apply 0 2).symm.trans (congrArg star h20)
    let x : Fin 3 → ℂ := ![1, -star ω, -ω]
    have hquad := (Complex.nonneg_iff.mp (hMP.dotProduct_mulVec_nonneg x)).1
    have hx0 : x 0 = 1 := rfl; have hx1 : x 1 = -star ω := rfl; have hx2 : x 2 = -ω := rfl
    have hval : (star x ⬝ᵥ (M *ᵥ x)).re = -3 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, hx0, hx1, hx2,
        h00, h01, h02, h10, h11, h12, h20, h21, h22, ω,
        RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]
      nlinarith [hs3]
    linarith
  exact ⟨hmesh, hexact, hjabr, hnot_shor,
    mt (exists_isComplexShorFeasible_iff_exists_isRealShorFeasible _ _ _ _).mpr hnot_shor⟩

end ShorToJabr

/-! ### 2. Coupled Market-Clearing Formulations, Commitment Rounding, and Accuracy Metrics -/

section CoupledMarketFormulations

variable {V B S LB LS T I : Type*}

/-- Coupled market-clearing classical non-convex ACOPF feasibility with binary commitment and exact
current-magnitude thermal limits (`IsClassicalACOPFFeasible`). -/
def IsMarketClassicalACOPFFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsBinaryCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ Vphasor : V → T → ℂ, IsClassicalACOPFFeasible net Vphasor d.pFlow d.qFlow

lemma isMarketClassicalACOPFFeasible_def [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketClassicalACOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsBinaryCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ Vphasor : V → T → ℂ, IsClassicalACOPFFeasible net Vphasor d.pFlow d.qFlow := Iff.rfl

@[simp, grind =]
lemma isMarketClassicalACOPFFeasible_iff [Fintype V] [Fintype LB] [Fintype LS]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketClassicalACOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsBinaryCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ Vphasor : V → T → ℂ, IsClassicalACOPFFeasible net Vphasor d.pFlow d.qFlow := Iff.rfl

/-- Coupled market-clearing conservative ACOPF feasibility with binary commitment and conservative
SOCP thermal limits (`IsConservativeACOPFFeasible`). -/
def IsMarketBinaryACOPFFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsBinaryCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ Vphasor : V → T → ℂ, IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow

lemma isMarketBinaryACOPFFeasible_def [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketBinaryACOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsBinaryCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ Vphasor : V → T → ℂ, IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow := Iff.rfl

@[simp, grind =]
lemma isMarketBinaryACOPFFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {net : PowerNetwork V}
    [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketBinaryACOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsBinaryCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ Vphasor : V → T → ℂ, IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow := Iff.rfl

/-- Coupled market-clearing conservative ACOPF feasibility with relaxed continuous commitment
`u_{st} ∈ [0, 1]`. -/
def IsMarketContinuousACOPFFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ Vphasor : V → T → ℂ, IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow

lemma isMarketContinuousACOPFFeasible_def [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketContinuousACOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ Vphasor : V → T → ℂ, IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow := Iff.rfl

@[simp, grind =]
lemma isMarketContinuousACOPFFeasible_iff [Fintype V] [Fintype LB] [Fintype LS]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketContinuousACOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ Vphasor : V → T → ℂ, IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow := Iff.rfl

/-- Coupled market-clearing feasibility under Shor's complex Hermitian SDP relaxation. -/
def IsMarketComplexShorFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ W : T → Matrix V V ℂ, IsComplexShorFeasible net W d.pFlow d.qFlow

lemma isMarketComplexShorFeasible_def [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketComplexShorFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ W : T → Matrix V V ℂ, IsComplexShorFeasible net W d.pFlow d.qFlow := Iff.rfl

@[simp, grind =]
lemma isMarketComplexShorFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {net : PowerNetwork V}
    [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketComplexShorFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ W : T → Matrix V V ℂ, IsComplexShorFeasible net W d.pFlow d.qFlow := Iff.rfl

/-- Coupled market-clearing feasibility under Shor's `2n × 2n` real symmetric SDP relaxation. -/
def IsMarketRealShorFeasible [Fintype V] [Fintype LB] [Fintype LS] {n : ℕ} (e : Fin n ≃ V)
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      IsRealShorFeasible e net W_R d.pFlow d.qFlow

lemma isMarketRealShorFeasible_def [Fintype V] [Fintype LB] [Fintype LS] {n : ℕ} (e : Fin n ≃ V)
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketRealShorFeasible e net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
          IsRealShorFeasible e net W_R d.pFlow d.qFlow := Iff.rfl

@[simp, grind =]
lemma isMarketRealShorFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {n : ℕ} {e : Fin n ≃ V}
    {net : PowerNetwork V} [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketRealShorFeasible e net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
          IsRealShorFeasible e net W_R d.pFlow d.qFlow := Iff.rfl

/-- Coupled market-clearing feasibility under the chordal clique-tree SDP relaxation. -/
def IsMarketChordalSDPFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T) (T_C : SimpleGraph I)
    (C : I → Finset V) (η : CliqueSelector net.graph C) (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ,
      IsChordalSDPFeasible net T_C C η W_clique d.pFlow d.qFlow

lemma isMarketChordalSDPFeasible_def [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T) (T_C : SimpleGraph I)
    (C : I → Finset V) (η : CliqueSelector net.graph C) (d : MarketDispatch V B S LB LS T) :
    IsMarketChordalSDPFeasible net mkt T_C C η d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ,
          IsChordalSDPFeasible net T_C C η W_clique d.pFlow d.qFlow := Iff.rfl

@[simp, grind =]
lemma isMarketChordalSDPFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {net : PowerNetwork V}
    [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T} {T_C : SimpleGraph I}
    {C : I → Finset V} {η : CliqueSelector net.graph C} {d : MarketDispatch V B S LB LS T} :
    IsMarketChordalSDPFeasible net mkt T_C C η d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ W_clique : T → ∀ i : I, Matrix (C i) (C i) ℂ,
          IsChordalSDPFeasible net T_C C η W_clique d.pFlow d.qFlow := Iff.rfl

/-- Coupled market-clearing feasibility under the Quadratic Convex (QC) relaxation. -/
def IsMarketQCRelaxationFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (bds : QCAngleTrigBounds V) (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ q : QCVariables V T,
      q.jabr.pFlow = d.pFlow ∧ q.jabr.qFlow = d.qFlow ∧ IsQCRelaxationFeasible net bds q

lemma isMarketQCRelaxationFeasible_def [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (bds : QCAngleTrigBounds V) (d : MarketDispatch V B S LB LS T) :
    IsMarketQCRelaxationFeasible net mkt bds d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ q : QCVariables V T, q.jabr.pFlow = d.pFlow ∧ q.jabr.qFlow = d.qFlow ∧
          IsQCRelaxationFeasible net bds q := Iff.rfl

@[simp, grind =]
lemma isMarketQCRelaxationFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {net : PowerNetwork V}
    [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {bds : QCAngleTrigBounds V} {d : MarketDispatch V B S LB LS T} :
    IsMarketQCRelaxationFeasible net mkt bds d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ q : QCVariables V T, q.jabr.pFlow = d.pFlow ∧ q.jabr.qFlow = d.qFlow ∧
          IsQCRelaxationFeasible net bds q := Iff.rfl

/-- Coupled market-clearing feasibility under Jabr's second-order cone relaxation. -/
def IsMarketJabrSOCPFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ j : JabrVariables V T,
      j.pFlow = d.pFlow ∧ j.qFlow = d.qFlow ∧ IsJabrSOCPFeasible net j

lemma isMarketJabrSOCPFeasible_def [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketJabrSOCPFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ j : JabrVariables V T, j.pFlow = d.pFlow ∧ j.qFlow = d.qFlow ∧
          IsJabrSOCPFeasible net j := Iff.rfl

@[simp, grind =]
lemma isMarketJabrSOCPFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {net : PowerNetwork V}
    [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketJabrSOCPFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ j : JabrVariables V T, j.pFlow = d.pFlow ∧ j.qFlow = d.qFlow ∧
          IsJabrSOCPFeasible net j := Iff.rfl

/-- Coupled market-clearing feasibility under the sign-consistent DC linear approximation. -/
def IsMarketSignConsistentDCOPFFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ θ : V → T → ℝ, IsSignConsistentDCOPFFeasible net θ d.pFlow

lemma isMarketSignConsistentDCOPFFeasible_def [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketSignConsistentDCOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ θ : V → T → ℝ, IsSignConsistentDCOPFFeasible net θ d.pFlow := Iff.rfl

@[simp, grind =]
lemma isMarketSignConsistentDCOPFFeasible_iff [Fintype V] [Fintype LB] [Fintype LS]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketSignConsistentDCOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ θ : V → T → ℝ, IsSignConsistentDCOPFFeasible net θ d.pFlow := Iff.rfl

/-- Coupled market-clearing feasibility under the literal DC linear approximation. -/
def IsMarketLiteralDCOPFFeasible [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : Prop :=
  IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
    ∃ θ : V → T → ℝ, IsLiteralDCOPFFeasible net θ d.pFlow

lemma isMarketLiteralDCOPFFeasible_def [Fintype V] [Fintype LB] [Fintype LS] (net : PowerNetwork V)
    [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (d : MarketDispatch V B S LB LS T) : IsMarketLiteralDCOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ θ : V → T → ℝ, IsLiteralDCOPFFeasible net θ d.pFlow := Iff.rfl

@[simp, grind =]
lemma isMarketLiteralDCOPFFeasible_iff [Fintype V] [Fintype LB] [Fintype LS] {net : PowerNetwork V}
    [DecidableRel net.graph.Adj] {mkt : MarketParticipants V B S LB LS T}
    {d : MarketDispatch V B S LB LS T} : IsMarketLiteralDCOPFFeasible net mkt d ↔
      IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧
        ∃ θ : V → T → ℝ, IsLiteralDCOPFFeasible net θ d.pFlow := Iff.rfl

/-- Convexity of the dispatch-projected feasible set for `IsMarketComplexShorFeasible`. -/
theorem convex_isMarketComplexShorFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {d : MarketDispatch V B S LB LS T | IsMarketComplexShorFeasible net mkt d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, W₁, hW₁⟩ d₂ ⟨hb₂, hu₂, hn₂, W₂, hW₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  exact ⟨hbid, hu, hn, a • W₁ + b • W₂, convex_isComplexShorFeasible net
    (x := (W₁, d₁.pFlow, d₁.qFlow)) hW₁ (y := (W₂, d₂.pFlow, d₂.qFlow)) hW₂ ha hb hab⟩

/-- Convexity of the dispatch-projected feasible set for `IsMarketRealShorFeasible`. -/
theorem convex_isMarketRealShorFeasible [Fintype V] [Fintype LB] [Fintype LS] {n : ℕ}
    (e : Fin n ≃ V) (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {d : MarketDispatch V B S LB LS T | IsMarketRealShorFeasible e net mkt d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, W₁, hW₁⟩ d₂ ⟨hb₂, hu₂, hn₂, W₂, hW₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  exact ⟨hbid, hu, hn, a • W₁ + b • W₂, convex_isRealShorFeasible e net
    (x := (W₁, d₁.pFlow, d₁.qFlow)) hW₁ (y := (W₂, d₂.pFlow, d₂.qFlow)) hW₂ ha hb hab⟩

/-- Convexity of the dispatch-projected feasible set for `IsMarketChordalSDPFeasible`. -/
theorem convex_isMarketChordalSDPFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (T_C : SimpleGraph I) (C : I → Finset V) (η : CliqueSelector net.graph C) :
    Convex ℝ {d : MarketDispatch V B S LB LS T |
      IsMarketChordalSDPFeasible net mkt T_C C η d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, W₁, hW₁⟩ d₂ ⟨hb₂, hu₂, hn₂, W₂, hW₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  exact ⟨hbid, hu, hn, a • W₁ + b • W₂, convex_isChordalSDPFeasible net T_C C η
    (x := (W₁, d₁.pFlow, d₁.qFlow)) hW₁ (y := (W₂, d₂.pFlow, d₂.qFlow)) hW₂ ha hb hab⟩

/-- Convexity of the dispatch-projected feasible set for `IsMarketQCRelaxationFeasible`. -/
theorem convex_isMarketQCRelaxationFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T)
    (bds : QCAngleTrigBounds V) :
    Convex ℝ {d : MarketDispatch V B S LB LS T | IsMarketQCRelaxationFeasible net mkt bds d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, q₁, hp₁, hq₁, hqc₁⟩
    d₂ ⟨hb₂, hu₂, hn₂, q₂, hp₂, hq₂, hqc₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  refine ⟨hbid, hu, hn, a • q₁ + b • q₂, ?_, ?_,
    convex_isQCRelaxationFeasible net bds hqc₁ hqc₂ ha hb hab⟩
  · ext v w t; change a * q₁.jabr.pFlow v w t + b * q₂.jabr.pFlow v w t = _; rw [hp₁, hp₂]; rfl
  · ext v w t; change a * q₁.jabr.qFlow v w t + b * q₂.jabr.qFlow v w t = _; rw [hq₁, hq₂]; rfl

/-- Convexity of the dispatch-projected feasible set for `IsMarketJabrSOCPFeasible`. -/
theorem convex_isMarketJabrSOCPFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {d : MarketDispatch V B S LB LS T | IsMarketJabrSOCPFeasible net mkt d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, j₁, hp₁, hq₁, hj₁⟩ d₂ ⟨hb₂, hu₂, hn₂, j₂, hp₂, hq₂, hj₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  refine ⟨hbid, hu, hn, a • j₁ + b • j₂, ?_, ?_, convex_isJabrSOCPFeasible net hj₁ hj₂ ha hb hab⟩
  · ext v w t; change a * j₁.pFlow v w t + b * j₂.pFlow v w t = _; rw [hp₁, hp₂]; rfl
  · ext v w t; change a * j₁.qFlow v w t + b * j₂.qFlow v w t = _; rw [hq₁, hq₂]; rfl

/-- Convexity of the dispatch-projected feasible set for `IsMarketSignConsistentDCOPFFeasible`. -/
theorem convex_isMarketSignConsistentDCOPFFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {d : MarketDispatch V B S LB LS T |
      IsMarketSignConsistentDCOPFFeasible net mkt d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, θ₁, hθ₁⟩ d₂ ⟨hb₂, hu₂, hn₂, θ₂, hθ₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  exact ⟨hbid, hu, hn, a • θ₁ + b • θ₂, convex_isSignConsistentDCOPFFeasible net
    (x := (θ₁, d₁.pFlow)) hθ₁ (y := (θ₂, d₂.pFlow)) hθ₂ ha hb hab⟩

/-- Convexity of the dispatch-projected feasible set for `IsMarketLiteralDCOPFFeasible`. -/
theorem convex_isMarketLiteralDCOPFFeasible [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj] (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {d : MarketDispatch V B S LB LS T | IsMarketLiteralDCOPFFeasible net mkt d} := by
  rintro d₁ ⟨hb₁, hu₁, hn₁, θ₁, hθ₁⟩ d₂ ⟨hb₂, hu₂, hn₂, θ₂, hθ₂⟩ a b ha hb hab
  obtain ⟨hbid, hu, hn⟩ :=
    convex_marketContinuousBase net mkt ⟨hb₁, hu₁, hn₁⟩ ⟨hb₂, hu₂, hn₂⟩ ha hb hab
  exact ⟨hbid, hu, hn, a • θ₁ + b • θ₂, convex_isLiteralDCOPFFeasible net
    (x := (θ₁, d₁.pFlow)) hθ₁ (y := (θ₂, d₂.pFlow)) hθ₂ ha hb hab⟩

/-- Scalar nearest-integer unit-commitment rounding `u ↦ 1` for `u ≥ 1 / 2` and `0` otherwise. -/
noncomputable def roundCommitmentScalar (u : ℝ) : ℝ := if (1 / 2 : ℝ) ≤ u then 1 else 0
lemma roundCommitmentScalar_def (u : ℝ) :
    roundCommitmentScalar u = if (1 / 2 : ℝ) ≤ u then 1 else 0 := rfl
/-- `roundCommitmentScalar` always produces a binary value in `{0, 1}`. -/
theorem roundCommitmentScalar_binary (u : ℝ) :
    roundCommitmentScalar u = 0 ∨ roundCommitmentScalar u = 1 := by
  rw [roundCommitmentScalar_def]; split_ifs <;> [exact .inr rfl; exact .inl rfl]
/-- `roundCommitmentScalar` maps `0` to `0`. -/
@[simp, grind =] theorem roundCommitmentScalar_zero : roundCommitmentScalar 0 = 0 := by
  rw [roundCommitmentScalar_def]; norm_num
/-- `roundCommitmentScalar` maps `1` to `1`. -/
@[simp, grind =] theorem roundCommitmentScalar_one : roundCommitmentScalar 1 = 1 := by
  rw [roundCommitmentScalar_def]; norm_num
/-- Idempotence of `roundCommitmentScalar` on binary values `{0, 1}`. -/
theorem roundCommitmentScalar_eq_self_of_binary {u : ℝ} (h : u = 0 ∨ u = 1) :
    roundCommitmentScalar u = u := by rcases h with rfl | rfl <;> simp

/-- Nearest-integer optimality of `roundCommitmentScalar` on `[0, 1]`: for every `u ∈ [0, 1]` and
every binary choice `b ∈ {0, 1}`, `roundCommitmentScalar u` minimizes `|u - b|`. -/
theorem abs_sub_roundCommitmentScalar_le {u b : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hb : b = 0 ∨ b = 1) :
    |u - roundCommitmentScalar u| ≤ |u - b| := by
  rw [roundCommitmentScalar_def]; split_ifs with h
  · rcases hb with rfl | rfl
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · exact le_rfl
  · push Not at h
    rcases hb with rfl | rfl
    · exact le_rfl
    · rw [sub_zero, abs_of_nonneg hu.1, abs_of_nonpos (by linarith)]; linarith

/-- Simultaneous nearest-integer rounding of all unit-commitment variables `d.u s t` in a
`MarketDispatch`, holding block/total power and line-flow schedules fixed prior to fixed-`u`
re-optimization. -/
noncomputable def MarketDispatch.roundCommitment (d : MarketDispatch V B S LB LS T) :
    MarketDispatch V B S LB LS T :=
  { d with u := fun s t ↦ roundCommitmentScalar (d.u s t) }
lemma MarketDispatch.roundCommitment_def (d : MarketDispatch V B S LB LS T) :
    d.roundCommitment = { d with u := fun s t ↦ roundCommitmentScalar (d.u s t) } := rfl
@[simp, grind =] lemma MarketDispatch.roundCommitment_u (d : MarketDispatch V B S LB LS T)
    (s : S) (t : T) : d.roundCommitment.u s t = roundCommitmentScalar (d.u s t) := rfl
@[simp, grind =] lemma MarketDispatch.roundCommitment_pFlow (d : MarketDispatch V B S LB LS T) :
    d.roundCommitment.pFlow = d.pFlow := rfl
@[simp, grind =] lemma MarketDispatch.roundCommitment_qFlow (d : MarketDispatch V B S LB LS T) :
    d.roundCommitment.qFlow = d.qFlow := rfl

/-- Rounding any `MarketDispatch` via `MarketDispatch.roundCommitment` produces a valid binary
unit-commitment schedule (`IsBinaryCommitment`). -/
theorem isBinaryCommitment_roundCommitment (d : MarketDispatch V B S LB LS T) :
    IsBinaryCommitment d.roundCommitment := fun s t ↦ roundCommitmentScalar_binary (d.u s t)

/-- `MarketDispatch.roundCommitment` fixes every dispatch whose commitment schedule is already
binary. -/
theorem MarketDispatch.roundCommitment_eq_self_of_isBinaryCommitment
    {d : MarketDispatch V B S LB LS T} (h : IsBinaryCommitment d) : d.roundCommitment = d := by
  ext <;> try rfl
  exact roundCommitmentScalar_eq_self_of_binary (h _ _)

/-- Tolerance-relaxed active and reactive line power-flow consistency
`|p_{vwt} - p^{\mathrm{model}}_{vwt}| ≤ ε_p` and `|q_{vwt} - q^{\mathrm{model}}_{vwt}| ≤ ε_q`. -/
def IsToleranceFlowConsistent (net : PowerNetwork V) (epsP epsQ : ℝ)
    (pFlow qFlow pModel qModel : V → V → T → ℝ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    |pFlow v w t - pModel v w t| ≤ epsP ∧ |qFlow v w t - qModel v w t| ≤ epsQ

lemma isToleranceFlowConsistent_def (net : PowerNetwork V) (epsP epsQ : ℝ)
    (pFlow qFlow pModel qModel : V → V → T → ℝ) :
    IsToleranceFlowConsistent net epsP epsQ pFlow qFlow pModel qModel ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        |pFlow v w t - pModel v w t| ≤ epsP ∧ |qFlow v w t - qModel v w t| ≤ epsQ := Iff.rfl

/-- At zero tolerances `epsP = 0` and `epsQ = 0`, `IsToleranceFlowConsistent` reduces identically to
exact edgewise power-flow equality. -/
@[simp, grind =]
theorem isToleranceFlowConsistent_zero_iff (net : PowerNetwork V)
    (pFlow qFlow pModel qModel : V → V → T → ℝ) :
    IsToleranceFlowConsistent net 0 0 pFlow qFlow pModel qModel ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        pFlow v w t = pModel v w t ∧ qFlow v w t = qModel v w t := by
  simp only [IsToleranceFlowConsistent, abs_nonpos_iff, sub_eq_zero]

/-- Monotonicity of `IsToleranceFlowConsistent` with respect to nondecreasing flow tolerances. -/
theorem IsToleranceFlowConsistent.mono {net : PowerNetwork V} {epsP₁ epsQ₁ epsP₂ epsQ₂ : ℝ}
    {pFlow qFlow pModel qModel : V → V → T → ℝ} (hp : epsP₁ ≤ epsP₂) (hq : epsQ₁ ≤ epsQ₂)
    (h : IsToleranceFlowConsistent net epsP₁ epsQ₁ pFlow qFlow pModel qModel) :
    IsToleranceFlowConsistent net epsP₂ epsQ₂ pFlow qFlow pModel qModel :=
  fun v w t hadj ↦ ⟨(h v w t hadj).1.trans hp, (h v w t hadj).2.trans hq⟩

/-- Complex current phasor discrepancy `I_{vwt}(V) - conj((p_{vwt} + j q_{vwt}) / V_{vt})` between
Ohm's-law line current on reconstructed voltages and the current phasor implied by dispatched
complex power flow `(p, q)` at nonzero sending-end bus voltage `Vv ≠ 0`. -/
noncomputable def currentPhasorDiscrepancy (Y Vv Vw : ℂ) (p q : ℝ) : ℂ :=
  lineCurrent Y Vv Vw - star (complexFlow p q / Vv)

lemma currentPhasorDiscrepancy_def (Y Vv Vw : ℂ) (p q : ℝ) :
    currentPhasorDiscrepancy Y Vv Vw p q = lineCurrent Y Vv Vw - star (complexFlow p q / Vv) := rfl

/-- Exact norm identity for `currentPhasorDiscrepancy` at any nonzero sending-end bus voltage
`Vv ≠ 0`: `‖I_{vwt} - conj(S_{vwt} / V_{vt})‖ = ‖acComplexPowerFlow Y Vv Vw - S_{vwt}‖ / ‖Vv‖`. -/
theorem norm_currentPhasorDiscrepancy {Y Vv Vw : ℂ} (p q : ℝ) (hVv : Vv ≠ 0) :
    ‖currentPhasorDiscrepancy Y Vv Vw p q‖ =
      ‖acComplexPowerFlow Y Vv Vw - complexFlow p q‖ / ‖Vv‖ := by
  have hnorm_ne : ‖Vv‖ ≠ 0 := norm_ne_zero_iff.mpr hVv
  have hstar_ne : star Vv ≠ 0 := star_ne_zero.mpr hVv
  rw [eq_div_iff hnorm_ne]
  have hmul : star Vv * currentPhasorDiscrepancy Y Vv Vw p q =
      star (acComplexPowerFlow Y Vv Vw - complexFlow p q) := by
    rw [currentPhasorDiscrepancy_def, acComplexPowerFlow_def, mul_sub, star_sub, star_mul',
      star_star, star_div₀, mul_div_cancel₀ _ hstar_ne, mul_comm (star Vv)]
  calc ‖currentPhasorDiscrepancy Y Vv Vw p q‖ * ‖Vv‖
      = ‖star Vv‖ * ‖currentPhasorDiscrepancy Y Vv Vw p q‖ := by rw [norm_star, mul_comm]
    _ = ‖star Vv * currentPhasorDiscrepancy Y Vv Vw p q‖ := (norm_mul _ _).symm
    _ = ‖acComplexPowerFlow Y Vv Vw - complexFlow p q‖ := by rw [hmul, norm_star]

/-- Directed line thermal current-limit excess `max(0, ‖I_{vwt}(V_rec)‖ - I̅_{vw})` evaluated on
reconstructed bus voltages `V_rec`. -/
noncomputable def thermalLimitExcess (net : PowerNetwork V) (V_rec : V → T → ℂ)
    (v w : V) (t : T) : ℝ :=
  max 0 (‖lineCurrent (net.seriesAdmittance v w) (V_rec v t) (V_rec w t)‖ - net.iMax v w)

lemma thermalLimitExcess_def (net : PowerNetwork V) (V_rec : V → T → ℂ) (v w : V) (t : T) :
    thermalLimitExcess net V_rec v w t =
      max 0 (‖lineCurrent (net.seriesAdmittance v w) (V_rec v t) (V_rec w t)‖ -
        net.iMax v w) := rfl

/-- Nonnegativity of `thermalLimitExcess`. -/
theorem thermalLimitExcess_nonneg (net : PowerNetwork V) (V_rec : V → T → ℂ) (v w : V) (t : T) :
    0 ≤ thermalLimitExcess net V_rec v w t := le_max_left 0 _

/-- Under `IsClassicalACOPFFeasible net V_rec pFlow qFlow` with positive minimum voltage bound
`0 < net.vMin v`, both `currentPhasorDiscrepancy` and `thermalLimitExcess` vanish identically on
every transmission edge `(v, w)` at every period `t`. -/
theorem IsClassicalACOPFFeasible.zero_physical_accuracy_errors {net : PowerNetwork V}
    {V_rec : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (h : IsClassicalACOPFFeasible net V_rec pFlow qFlow)
    {v w : V} (t : T) (hadj : net.graph.Adj v w) (hvMin : 0 < net.vMin v) :
    currentPhasorDiscrepancy (net.seriesAdmittance v w) (V_rec v t) (V_rec w t)
        (pFlow v w t) (qFlow v w t) = 0 ∧
      thermalLimitExcess net V_rec v w t = 0 := by
  rw [isClassicalACOPFFeasible_def] at h; rcases h with ⟨hPF, hV, hCurr, -⟩
  have hVv_pos : 0 < ‖V_rec v t‖ := hvMin.trans_le ((isACVoltageBounded_def _ _).mp hV v t).1
  refine ⟨?_, ?_⟩
  · rw [← norm_eq_zero, norm_currentPhasorDiscrepancy _ _ (norm_ne_zero_iff.mp hVv_pos.ne'),
      ← (isACPowerFlowConsistent_def _ _ _ _).mp hPF v w t hadj, sub_self, norm_zero, zero_div]
  · rw [thermalLimitExcess_def, max_eq_left]
    linarith [(isACCurrentBounded_def _ _).mp hCurr v w t hadj]

end CoupledMarketFormulations

/-! ### 3. Optimal Market Social-Welfare Hierarchy and Exact Global Recovery -/

section WelfareHierarchyAndExactness

variable {V B S LB LS T I : Type*}

/-- Unconditional upper boundedness `BddAbove` of `socialWelfare mkt '' D` for any set `D` of
bid-feasible and continuously committed market dispatches. -/
theorem bddAbove_socialWelfare_image [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T)
    {D : Set (MarketDispatch V B S LB LS T)}
    (hD : ∀ d ∈ D, IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d) :
    BddAbove (socialWelfare mkt '' D) := by
  refine ⟨(∑ b : B, ∑ t : T, ∑ l : LB, |mkt.valuation b t l| * mkt.buyerBlockMax b t l) +
      (∑ s : S, ∑ t : T, ∑ l : LS, |mkt.sellerCost s t l| * |mkt.sellerBlockMax s t l|) +
      (∑ s : S, ∑ t : T, |mkt.noLoadCost s t|), ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact socialWelfare_le_of_bidFeasible mkt (hD d hd).1 (hD d hd).2

/-- Supremum market social welfare `\sup_{d \in D} \mathrm{socialWelfare}(d)` over a feasible
dispatch set `D`, guarded on `D.Nonempty` and `BddAbove (socialWelfare mkt '' D)` (via
`bddAbove_socialWelfare_image`) in all comparison theorems. -/
noncomputable def optimalMarketWelfare [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] (mkt : MarketParticipants V B S LB LS T)
    (D : Set (MarketDispatch V B S LB LS T)) : ℝ :=
  sSup (socialWelfare mkt '' D)

/-- Definitional expansion of `optimalMarketWelfare`. -/
lemma optimalMarketWelfare_def [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    (mkt : MarketParticipants V B S LB LS T) (D : Set (MarketDispatch V B S LB LS T)) :
    optimalMarketWelfare mkt D = sSup (socialWelfare mkt '' D) := rfl

private lemma le_optimalMarketWelfare_of_mem [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] {mkt : MarketParticipants V B S LB LS T}
    {D : Set (MarketDispatch V B S LB LS T)} {d : MarketDispatch V B S LB LS T}
    (hd : d ∈ D) (hBdd : BddAbove (socialWelfare mkt '' D)) :
    socialWelfare mkt d ≤ optimalMarketWelfare mkt D :=
  le_csSup hBdd (Set.mem_image_of_mem _ hd)

private lemma optimalMarketWelfare_mono [Fintype B] [Fintype S] [Fintype LB] [Fintype LS]
    [Fintype T] {mkt : MarketParticipants V B S LB LS T}
    {D₁ D₂ : Set (MarketDispatch V B S LB LS T)}
    (hNe : D₁.Nonempty) (hSub : D₁ ⊆ D₂) (hBdd : BddAbove (socialWelfare mkt '' D₂)) :
    optimalMarketWelfare mkt D₁ ≤ optimalMarketWelfare mkt D₂ :=
  csSup_le_csSup hBdd (hNe.image _) (Set.image_mono hSub)

/-- Exact dispatch-set equality between complex Hermitian and `2n × 2n` real symmetric Shor SDP
market formulations. -/
theorem marketComplexShorSet_eq_marketRealShorSet [Fintype V] [Fintype LB] [Fintype LS]
    {n : ℕ} (e : Fin n ≃ V) (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) :
    {d : MarketDispatch V B S LB LS T | IsMarketComplexShorFeasible net mkt d} =
      {d : MarketDispatch V B S LB LS T | IsMarketRealShorFeasible e net mkt d} := by
  ext d
  simp only [Set.mem_ofPred_eq, isMarketComplexShorFeasible_iff, isMarketRealShorFeasible_iff,
    exists_isComplexShorFeasible_iff_exists_isRealShorFeasible e net d.pFlow d.qFlow]

/-- Exact dispatch-set equality between the chordal SDP market formulation and Shor's complex SDP
market formulation on any finite chordal supergraph `G_ext ≥ net.graph` and tree decomposition
`(T_C, C)` covering all maximal cliques of `G_ext`. -/
theorem marketChordalSDPSet_eq_marketComplexShorSet [Fintype V] [Fintype LB] [Fintype LS]
    [Finite I] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) {G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    (η : CliqueSelector net.graph C) :
    {d : MarketDispatch V B S LB LS T | IsMarketChordalSDPFeasible net mkt T_C C η d} =
      {d : MarketDispatch V B S LB LS T | IsMarketComplexShorFeasible net mkt d} := by
  ext d
  simp only [Set.mem_ofPred_eq, isMarketChordalSDPFeasible_iff, isMarketComplexShorFeasible_iff,
    exists_isChordalSDPFeasible_iff_exists_isComplexShorFeasible net hle hChord hTD hCov η
      d.pFlow d.qFlow]

/-- Exact dispatch-set equality between the chordal SDP market formulation on any junction tree of
`symbolicCholesky net.graph π` and Shor's complex SDP market formulation. -/
theorem marketChordalSDPSet_eq_of_isJunctionTree [Fintype V] [Fintype LB] [Fintype LS]
    [Finite I] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) {n : ℕ} (π : Fin n ≃ V)
    {T_C : SimpleGraph I} {C : I → Finset V}
    (hJT : (symbolicCholesky net.graph π).IsJunctionTree T_C (fun i ↦ (C i : Set V)))
    (η : CliqueSelector net.graph C) :
    {d : MarketDispatch V B S LB LS T | IsMarketChordalSDPFeasible net mkt T_C C η d} =
      {d : MarketDispatch V B S LB LS T | IsMarketComplexShorFeasible net mkt d} := by
  ext d
  simp only [Set.mem_ofPred_eq, isMarketChordalSDPFeasible_iff, isMarketComplexShorFeasible_iff,
    exists_isChordalSDP_iff_isComplexShor_of_isJunctionTree net π hJT η d.pFlow d.qFlow]

/-- Polar decomposition identity `polarVoltage ‖z‖ (Complex.arg z) = z` for every complex phasor
`z : ℂ`. -/
theorem polarVoltage_norm_arg (z : ℂ) : polarVoltage ‖z‖ (Complex.arg z) = z := by
  rw [polarVoltage_def, Complex.norm_mul_exp_arg_mul_I]

/-- Under positive minimum voltage bounds `0 < net.vMin v`, every binary conservative ACOPF market
dispatch satisfies `IsMarketClassicalACOPFFeasible`. -/
theorem IsMarketBinaryACOPFFeasible.isMarketClassicalACOPFFeasible [Fintype V] [Fintype LB]
    [Fintype LS] {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} {d : MarketDispatch V B S LB LS T}
    (hvMin : ∀ v : V, 0 < net.vMin v) (h : IsMarketBinaryACOPFFeasible net mkt d) :
    IsMarketClassicalACOPFFeasible net mkt d :=
  let ⟨hbid, hbin, hbal, Vp, hAC⟩ := h
  ⟨hbid, hbin, hbal, Vp, hAC.isClassicalACOPFFeasible hvMin⟩

/-- Every binary conservative ACOPF market dispatch satisfies the continuous-commitment relaxation
`IsMarketContinuousACOPFFeasible`. -/
theorem IsMarketBinaryACOPFFeasible.isMarketContinuousACOPFFeasible [Fintype V] [Fintype LB]
    [Fintype LS] {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} {d : MarketDispatch V B S LB LS T}
    (h : IsMarketBinaryACOPFFeasible net mkt d) :
    IsMarketContinuousACOPFFeasible net mkt d :=
  let ⟨hbid, hbin, hbal, Vp, hAC⟩ := h
  ⟨hbid, hbin.isContinuousCommitment, hbal, Vp, hAC⟩

/-- Under nonnegative minimum voltage bounds `0 ≤ net.vMin v`, every continuous conservative ACOPF
market dispatch lifts into `IsMarketComplexShorFeasible`. -/
theorem IsMarketContinuousACOPFFeasible.isMarketComplexShorFeasible [Fintype V] [Fintype LB]
    [Fintype LS] {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} {d : MarketDispatch V B S LB LS T}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v) (h : IsMarketContinuousACOPFFeasible net mkt d) :
    IsMarketComplexShorFeasible net mkt d :=
  let ⟨hbid, hu, hbal, Vp, hAC⟩ := h
  ⟨hbid, hu, hbal, fun t ↦ complexRankOneLift (Vp · t), hAC.isComplexShorFeasible hvMin⟩

/-- Polar bridge from complex ACOPF voltage profiles into the coupled QC market relaxation: if
`Vphasor` witnesses `IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow` and its phase angles
`Complex.arg (Vphasor v t)` satisfy `IsAdmissibleQCBounds net bds` within `[-π/2, π/2]`, then any
bid-feasible, continuously committed, nodal-balanced dispatch `d` satisfies
`IsMarketQCRelaxationFeasible net mkt bds d`. -/
theorem isMarketQCRelaxationFeasible_of_complexACOPF [Fintype V] [Fintype LB] [Fintype LS]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} {bds : QCAngleTrigBounds V}
    {d : MarketDispatch V B S LB LS T} {Vphasor : V → T → ℂ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (hdTheta : ∀ v w : V, net.graph.Adj v w →
      -(Real.pi / 2) ≤ bds.dThetaL v w ∧ bds.dThetaU v w ≤ Real.pi / 2)
    (hbid : IsMarketBidFeasible mkt d) (hu : IsContinuousCommitment d)
    (hbal : IsNodalBalanced net mkt d)
    (hAC : IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow)
    (hbds : IsAdmissibleQCBounds net bds (fun v t ↦ Complex.arg (Vphasor v t))) :
    IsMarketQCRelaxationFeasible net mkt bds d := by
  have hpol : (fun v t ↦ polarVoltage ‖Vphasor v t‖ (Complex.arg (Vphasor v t))) = Vphasor := by
    ext v t; exact polarVoltage_norm_arg (Vphasor v t)
  have hAC_pol : IsConservativeACOPFFeasible net
      (fun v t ↦ polarVoltage ‖Vphasor v t‖ (Complex.arg (Vphasor v t))) d.pFlow d.qFlow := by
    rwa [hpol]
  exact ⟨hbid, hu, hbal,
    qcLiftPolar (fun v t ↦ ‖Vphasor v t‖) (fun v t ↦ Complex.arg (Vphasor v t)) d.pFlow d.qFlow,
    rfl, rfl, hAC_pol.isQCRelaxationFeasible hvMin hdTheta hbds (fun _ _ ↦ norm_nonneg _)⟩

/-- Every complex Shor SDP market dispatch projects into `IsMarketJabrSOCPFeasible`. -/
theorem IsMarketComplexShorFeasible.isMarketJabrSOCPFeasible [Fintype V] [Fintype LB] [Fintype LS]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} {d : MarketDispatch V B S LB LS T}
    (h : IsMarketComplexShorFeasible net mkt d) :
    IsMarketJabrSOCPFeasible net mkt d :=
  let ⟨hbid, hu, hbal, W, hW⟩ := h
  ⟨hbid, hu, hbal, shorToJabrVariables W d.pFlow d.qFlow, rfl, rfl, hW.isJabrSOCPFeasible⟩

/-- Every QC-relaxed market dispatch projects into `IsMarketJabrSOCPFeasible`. -/
theorem IsMarketQCRelaxationFeasible.isMarketJabrSOCPFeasible [Fintype V] [Fintype LB] [Fintype LS]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} {bds : QCAngleTrigBounds V}
    {d : MarketDispatch V B S LB LS T} (h : IsMarketQCRelaxationFeasible net mkt bds d) :
    IsMarketJabrSOCPFeasible net mkt d :=
  let ⟨hbid, hu, hbal, q, hp, hq, hqc⟩ := h
  ⟨hbid, hu, hbal, q.jabr, hp, hq, hqc.isJabrSOCPFeasible⟩

/-- **Unified Optimal Market Social-Welfare Hierarchy**: given any feasible binary conservative
ACOPF baseline dispatch `d₀` (witnessing joint nonemptiness of all relaxations), positive minimum
bus voltage bounds `0 < net.vMin v`, a bus enumeration `e : Fin n ≃ V`, and any chordal extension
`G_ext ≥ net.graph` with tree decomposition `(T_C, C)` covering maximal cliques of `G_ext`, optimal
social welfare obeys the complete ordering:
- `W(d₀) ≤ W*(Binary ACOPF) ≤ W*(Classical ACOPF)`, and
- `W*(Binary ACOPF) ≤ W*(Continuous ACOPF) ≤ W*(Chordal SDP) = W*(Complex Shor) = W*(Real Shor)
    ≤ W*(Jabr SOCP)`. -/
theorem optimalMarketWelfare_hierarchy [Fintype V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] [Finite I] {n : ℕ} (e : Fin n ≃ V)
    (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) {G_ext : SimpleGraph V}
    {T_C : SimpleGraph I} {C : I → Finset V} (hle : net.graph ≤ G_ext)
    (hChord : G_ext.IsChordal) (hTD : G_ext.IsTreeDecomposition T_C (fun i ↦ (C i : Set V)))
    (hCov : ∀ K ∈ G_ext.maximalCliquesFinset, ∃ i : I, K ⊆ C i)
    (η : CliqueSelector net.graph C) (hvMin : ∀ v : V, 0 < net.vMin v)
    {d₀ : MarketDispatch V B S LB LS T} (hd₀ : IsMarketBinaryACOPFFeasible net mkt d₀) :
    socialWelfare mkt d₀ ≤
        optimalMarketWelfare mkt {d | IsMarketBinaryACOPFFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketBinaryACOPFFeasible net mkt d} ≤
        optimalMarketWelfare mkt {d | IsMarketClassicalACOPFFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketBinaryACOPFFeasible net mkt d} ≤
        optimalMarketWelfare mkt {d | IsMarketContinuousACOPFFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketContinuousACOPFFeasible net mkt d} ≤
        optimalMarketWelfare mkt {d | IsMarketComplexShorFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketComplexShorFeasible net mkt d} =
        optimalMarketWelfare mkt {d | IsMarketRealShorFeasible e net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketChordalSDPFeasible net mkt T_C C η d} =
        optimalMarketWelfare mkt {d | IsMarketComplexShorFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketComplexShorFeasible net mkt d} ≤
        optimalMarketWelfare mkt {d | IsMarketJabrSOCPFeasible net mkt d} := by
  have hvMin_nn : ∀ v : V, 0 ≤ net.vMin v := fun v ↦ (hvMin v).le
  have hBddBin : BddAbove (socialWelfare mkt '' {d | IsMarketBinaryACOPFFeasible net mkt d}) :=
    bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1.isContinuousCommitment⟩
  have hBddCls : BddAbove (socialWelfare mkt '' {d | IsMarketClassicalACOPFFeasible net mkt d}) :=
    bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1.isContinuousCommitment⟩
  have hBddCont :
      BddAbove (socialWelfare mkt '' {d | IsMarketContinuousACOPFFeasible net mkt d}) :=
    bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1⟩
  have hBddShor : BddAbove (socialWelfare mkt '' {d | IsMarketComplexShorFeasible net mkt d}) :=
    bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1⟩
  have hBddJabr : BddAbove (socialWelfare mkt '' {d | IsMarketJabrSOCPFeasible net mkt d}) :=
    bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1⟩
  have hd₀_cont : IsMarketContinuousACOPFFeasible net mkt d₀ :=
    hd₀.isMarketContinuousACOPFFeasible
  have hd₀_shor : IsMarketComplexShorFeasible net mkt d₀ :=
    hd₀_cont.isMarketComplexShorFeasible hvMin_nn
  refine ⟨le_optimalMarketWelfare_of_mem hd₀ hBddBin,
    optimalMarketWelfare_mono ⟨d₀, hd₀⟩
      (fun _ h ↦ h.isMarketClassicalACOPFFeasible hvMin) hBddCls,
    optimalMarketWelfare_mono ⟨d₀, hd₀⟩
      (fun _ h ↦ h.isMarketContinuousACOPFFeasible) hBddCont,
    optimalMarketWelfare_mono ⟨d₀, hd₀_cont⟩
      (fun _ h ↦ h.isMarketComplexShorFeasible hvMin_nn) hBddShor,
    congrArg (optimalMarketWelfare mkt) (marketComplexShorSet_eq_marketRealShorSet e net mkt),
    congrArg (optimalMarketWelfare mkt)
      (marketChordalSDPSet_eq_marketComplexShorSet net mkt hle hChord hTD hCov η),
    optimalMarketWelfare_mono ⟨d₀, hd₀_shor⟩
      (fun _ h ↦ h.isMarketJabrSOCPFeasible) hBddJabr⟩

/-- Under nonnegative minimum bus voltage bounds `0 ≤ net.vMin v` and admissible phase-angle/trig
bounds `bds` in `[-π/2, π/2]`, optimal social welfare of `IsMarketQCRelaxationFeasible` bounds from
above that of conservative ACOPF market dispatches whose voltage phase angles satisfy `bds`. -/
theorem optimalMarketWelfare_acopf_le_qc [Fintype V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (bds : QCAngleTrigBounds V)
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (hdTheta : ∀ v w : V, net.graph.Adj v w →
      -(Real.pi / 2) ≤ bds.dThetaL v w ∧ bds.dThetaU v w ≤ Real.pi / 2)
    (hNe : {d : MarketDispatch V B S LB LS T | IsMarketBidFeasible mkt d ∧
      IsContinuousCommitment d ∧ IsNodalBalanced net mkt d ∧ ∃ Vphasor : V → T → ℂ,
        IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow ∧
        IsAdmissibleQCBounds net bds (fun v t ↦ Complex.arg (Vphasor v t))}.Nonempty) :
    optimalMarketWelfare mkt {d | IsMarketBidFeasible mkt d ∧ IsContinuousCommitment d ∧
        IsNodalBalanced net mkt d ∧ ∃ Vphasor : V → T → ℂ,
          IsConservativeACOPFFeasible net Vphasor d.pFlow d.qFlow ∧
          IsAdmissibleQCBounds net bds (fun v t ↦ Complex.arg (Vphasor v t))} ≤
      optimalMarketWelfare mkt {d | IsMarketQCRelaxationFeasible net mkt bds d} :=
  optimalMarketWelfare_mono hNe
    (fun _ ⟨hbid, hu, hbal, _, hAC, hbds⟩ ↦
      isMarketQCRelaxationFeasible_of_complexACOPF hvMin hdTheta hbid hu hbal hAC hbds)
    (bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1⟩)

/-- Optimal social welfare of the QC relaxation never exceeds that of Jabr's SOCP relaxation
whenever the QC feasible dispatch set is nonempty. -/
theorem optimalMarketWelfare_qc_le_jabr [Fintype V] [Fintype B] [Fintype S] [Fintype LB]
    [Fintype LS] [Fintype T] (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (bds : QCAngleTrigBounds V)
    (hNe : {d : MarketDispatch V B S LB LS T |
      IsMarketQCRelaxationFeasible net mkt bds d}.Nonempty) :
    optimalMarketWelfare mkt {d | IsMarketQCRelaxationFeasible net mkt bds d} ≤
      optimalMarketWelfare mkt {d | IsMarketJabrSOCPFeasible net mkt d} :=
  optimalMarketWelfare_mono hNe (fun _ h ↦ h.isMarketJabrSOCPFeasible)
    (bddAbove_socialWelfare_image mkt fun _ h ↦ ⟨h.1, h.2.1⟩)

/-- **Zero-Relaxation-Gap Global ACOPF Welfare Recovery (Rank-One Complex Shor SDP)**: if an
optimal solution `(dStar, W)` of the convex Complex Shor market-clearing relaxation has rank one at
every period (`∀ t, ∃ v₀, W t = complexRankOneLift v₀`), then spectral reconstruction
`shorReconstructVoltage` recovers a conservative ACOPF-feasible voltage trajectory `V_rec` and
certifies exact global optimality of `dStar` for `IsMarketContinuousACOPFFeasible` (and for
`IsMarketBinaryACOPFFeasible` whenever `IsBinaryCommitment dStar` holds). -/
theorem exists_globalOptimal_acopf_of_rankOne_complexShor [Fintype V] [DecidableEq V]
    [Fintype B] [Fintype S] [Fintype LB] [Fintype LS] [Fintype T]
    {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T}
    {dStar : MarketDispatch V B S LB LS T} {W : T → Matrix V V ℂ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v) (hvMax : ∀ v : V, 0 ≤ net.vMax v)
    (hbid : IsMarketBidFeasible mkt dStar) (hu : IsContinuousCommitment dStar)
    (hbal : IsNodalBalanced net mkt dStar)
    (hShor : IsComplexShorFeasible net W dStar.pFlow dStar.qFlow)
    (hrank1 : ∀ t : T, ∃ v₀ : V → ℂ, W t = complexRankOneLift v₀)
    (hopt : ∀ d : MarketDispatch V B S LB LS T,
      IsMarketComplexShorFeasible net mkt d → socialWelfare mkt d ≤ socialWelfare mkt dStar) :
    let V_rec : V → T → ℂ := fun v t ↦ shorReconstructVoltage net.refBus (W t) v
    (∀ t : T, complexRankOneLift (V_rec · t) = W t) ∧
      IsConservativeACOPFFeasible net V_rec dStar.pFlow dStar.qFlow ∧
      IsMarketContinuousACOPFFeasible net mkt dStar ∧
      socialWelfare mkt dStar =
        optimalMarketWelfare mkt {d | IsMarketContinuousACOPFFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketContinuousACOPFFeasible net mkt d} =
        optimalMarketWelfare mkt {d | IsMarketComplexShorFeasible net mkt d} ∧
      (IsBinaryCommitment dStar →
        IsMarketBinaryACOPFFeasible net mkt dStar ∧
          socialWelfare mkt dStar =
            optimalMarketWelfare mkt {d | IsMarketBinaryACOPFFeasible net mkt d}) := by
  intro V_rec
  obtain ⟨hLift, hAC⟩ := isConservativeACOPFFeasible_of_rankOne_complexShor hvMin hvMax hShor hrank1
  have hCont : IsMarketContinuousACOPFFeasible net mkt dStar := ⟨hbid, hu, hbal, V_rec, hAC⟩
  have hShorMkt : IsMarketComplexShorFeasible net mkt dStar := ⟨hbid, hu, hbal, W, hShor⟩
  have hBddCont := bddAbove_socialWelfare_image mkt
    (D := {d | IsMarketContinuousACOPFFeasible net mkt d}) fun _ h ↦ ⟨h.1, h.2.1⟩
  have hBddShor := bddAbove_socialWelfare_image mkt
    (D := {d | IsMarketComplexShorFeasible net mkt d}) fun _ h ↦ ⟨h.1, h.2.1⟩
  have hle1 := le_optimalMarketWelfare_of_mem hCont hBddCont
  have hle2 := optimalMarketWelfare_mono (D₁ := {d | IsMarketContinuousACOPFFeasible net mkt d})
    ⟨dStar, hCont⟩ (fun _ h ↦ h.isMarketComplexShorFeasible hvMin) hBddShor
  have hle3 : optimalMarketWelfare mkt {d | IsMarketComplexShorFeasible net mkt d} ≤
      socialWelfare mkt dStar := by
    rw [optimalMarketWelfare_def]; refine csSup_le (Set.Nonempty.image _ ⟨dStar, hShorMkt⟩) ?_
    rintro _ ⟨d, hd, rfl⟩; exact hopt d hd
  refine ⟨hLift, hAC, hCont, by linarith, by linarith, fun hbin ↦ ?_⟩
  have hBin : IsMarketBinaryACOPFFeasible net mkt dStar := ⟨hbid, hbin, hbal, V_rec, hAC⟩
  have hBddBin := bddAbove_socialWelfare_image mkt
    (D := {d | IsMarketBinaryACOPFFeasible net mkt d}) fun _ h ↦ ⟨h.1, h.2.1.isContinuousCommitment⟩
  exact ⟨hBin, by
    linarith [le_optimalMarketWelfare_of_mem hBin hBddBin,
      optimalMarketWelfare_mono (D₁ := {d | IsMarketBinaryACOPFFeasible net mkt d})
        ⟨dStar, hBin⟩ (fun _ h ↦ h.isMarketContinuousACOPFFeasible) hBddCont]⟩

/-- **Zero-Relaxation-Gap Global ACOPF Welfare Recovery (Radial Jabr SOCP)**: on any radial tree
network (`htree : net.graph.IsTree`) with `0 < net.vMin v` and `0 ≤ net.vMax v`, if an optimal
solution `(dStar, jStar)` of the convex Jabr SOCP market-clearing relaxation satisfies quadratic
cone tightness (`IsJabrExactQuadFeasible net jStar`), then spanning-tree voltage reconstruction
`jabrTreeReconstructVoltage` recovers a conservative and classical ACOPF-feasible voltage profile
and certifies exact global optimality of `dStar` for `IsMarketContinuousACOPFFeasible` (and for
`IsMarketBinaryACOPFFeasible` whenever `IsBinaryCommitment dStar` holds). -/
theorem exists_globalOptimal_acopf_of_radial_jabr [Fintype V] [Fintype B] [Fintype S]
    [Fintype LB] [Fintype LS] [Fintype T] {net : PowerNetwork V} [DecidableRel net.graph.Adj]
    {mkt : MarketParticipants V B S LB LS T} (htree : net.graph.IsTree)
    (hvMin : ∀ v : V, 0 < net.vMin v) (hvMax : ∀ v : V, 0 ≤ net.vMax v)
    {dStar : MarketDispatch V B S LB LS T} {jStar : JabrVariables V T}
    (hbid : IsMarketBidFeasible mkt dStar) (hu : IsContinuousCommitment dStar)
    (hbal : IsNodalBalanced net mkt dStar)
    (hpFlow : jStar.pFlow = dStar.pFlow) (hqFlow : jStar.qFlow = dStar.qFlow)
    (hexact : IsJabrExactQuadFeasible net jStar)
    (hopt : ∀ d : MarketDispatch V B S LB LS T,
      IsMarketJabrSOCPFeasible net mkt d → socialWelfare mkt d ≤ socialWelfare mkt dStar) :
    let V_rec : V → T → ℂ := jabrTreeReconstructVoltage net htree jStar
    IsConservativeACOPFFeasible net V_rec dStar.pFlow dStar.qFlow ∧
      IsClassicalACOPFFeasible net V_rec dStar.pFlow dStar.qFlow ∧
      IsMarketContinuousACOPFFeasible net mkt dStar ∧
      socialWelfare mkt dStar =
        optimalMarketWelfare mkt {d | IsMarketContinuousACOPFFeasible net mkt d} ∧
      optimalMarketWelfare mkt {d | IsMarketContinuousACOPFFeasible net mkt d} =
        optimalMarketWelfare mkt {d | IsMarketJabrSOCPFeasible net mkt d} ∧
      (IsBinaryCommitment dStar →
        IsMarketBinaryACOPFFeasible net mkt dStar ∧
          IsMarketClassicalACOPFFeasible net mkt dStar ∧
          socialWelfare mkt dStar =
            optimalMarketWelfare mkt {d | IsMarketBinaryACOPFFeasible net mkt d}) := by
  intro V_rec
  have hAC_j := (hexact.radial_conservativeACOPFFeasible htree hvMin hvMax).1
  have hAC : IsConservativeACOPFFeasible net V_rec dStar.pFlow dStar.qFlow := by
    rwa [hpFlow, hqFlow] at hAC_j
  have hCont : IsMarketContinuousACOPFFeasible net mkt dStar := ⟨hbid, hu, hbal, V_rec, hAC⟩
  have hJabrMkt : IsMarketJabrSOCPFeasible net mkt dStar :=
    ⟨hbid, hu, hbal, jStar, hpFlow, hqFlow, hexact.isJabrSOCPFeasible⟩
  have hBddCont := bddAbove_socialWelfare_image mkt
    (D := {d | IsMarketContinuousACOPFFeasible net mkt d}) fun _ h ↦ ⟨h.1, h.2.1⟩
  have hBddJabr := bddAbove_socialWelfare_image mkt
    (D := {d | IsMarketJabrSOCPFeasible net mkt d}) fun _ h ↦ ⟨h.1, h.2.1⟩
  have hle1 := le_optimalMarketWelfare_of_mem hCont hBddCont
  have hle2 := optimalMarketWelfare_mono (D₁ := {d | IsMarketContinuousACOPFFeasible net mkt d})
    ⟨dStar, hCont⟩
    (fun _ h ↦ (h.isMarketComplexShorFeasible (fun v ↦ (hvMin v).le)).isMarketJabrSOCPFeasible)
    hBddJabr
  have hle3 : optimalMarketWelfare mkt {d | IsMarketJabrSOCPFeasible net mkt d} ≤
      socialWelfare mkt dStar := by
    rw [optimalMarketWelfare_def]; refine csSup_le (Set.Nonempty.image _ ⟨dStar, hJabrMkt⟩) ?_
    rintro _ ⟨d, hd, rfl⟩; exact hopt d hd
  refine ⟨hAC, hAC.isClassicalACOPFFeasible hvMin, hCont, by linarith, by linarith, fun hbin ↦ ?_⟩
  have hBin : IsMarketBinaryACOPFFeasible net mkt dStar := ⟨hbid, hbin, hbal, V_rec, hAC⟩
  have hBddBin := bddAbove_socialWelfare_image mkt
    (D := {d | IsMarketBinaryACOPFFeasible net mkt d}) fun _ h ↦ ⟨h.1, h.2.1.isContinuousCommitment⟩
  exact ⟨hBin, hBin.isMarketClassicalACOPFFeasible hvMin, by
    linarith [le_optimalMarketWelfare_of_mem hBin hBddBin,
      optimalMarketWelfare_mono (D₁ := {d | IsMarketBinaryACOPFFeasible net mkt d})
        ⟨dStar, hBin⟩ (fun _ h ↦ h.isMarketContinuousACOPFFeasible) hBddCont]⟩

end WelfareHierarchyAndExactness

/-! ### 4. Meshed 4-Bus Chordal Diamond Benchmark and DCOPF Welfare Overestimation -/

section MeshedDiamondBenchmark

/-- Canonical 4-bus meshed chordal diamond power network (`diamondGraph`, deleting edge `{0, 3}`
from `K₄`) with lossless inductive lines (`G = 0`, `B = -1`), bus voltage limits `[9/10, 11/10]`,
and current rating `10`. -/
noncomputable def diamondPowerNet : PowerNetwork (Fin 4) :=
  ⟨diamondGraph, 0, fun _ _ ↦ 0, fun _ _ ↦ -1, fun _ ↦ 9 / 10, fun _ ↦ 11 / 10, fun _ _ ↦ 10⟩

/-- Reducible decidable adjacency instance for `diamondPowerNet.graph`. -/
@[reducible] instance instDecidableRelDiamondPowerNet : DecidableRel diamondPowerNet.graph.Adj :=
  SimpleGraph.instDecidableRelDiamondGraph

/-- `diamondPowerNet` is both meshed (`¬ IsAcyclic`) and chordal (`IsChordal`). -/
theorem diamondPowerNet_isMeshed_and_isChordal :
    diamondPowerNet.IsMeshed ∧ diamondPowerNet.graph.IsChordal :=
  ⟨not_isAcyclic_diamondGraph, isChordal_diamondGraph⟩

/-- Two-vertex clique tree `0 — 1` on `Fin 2` for `diamondPowerNet`. -/
def diamondCliqueTree : SimpleGraph (Fin 2) := ⊤

/-- Two maximal-clique bags `{0, 1, 2}` and `{1, 2, 3}` of `diamondPowerNet`. -/
def diamondCliqueBag : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {1, 2, 3}]

/-- `diamondCliqueTree` is a tree, and `(diamondCliqueTree, diamondCliqueBag)` forms a valid tree
decomposition of `diamondPowerNet.graph` covering all maximal cliques. -/
theorem isTreeDecomposition_diamondPowerNet :
    diamondPowerNet.graph.IsTreeDecomposition diamondCliqueTree
        (fun i ↦ (diamondCliqueBag i : Set (Fin 4))) ∧
      ∀ K ∈ diamondPowerNet.graph.maximalCliquesFinset, ∃ i : Fin 2, K ⊆ diamondCliqueBag i := by
  have hTree : diamondCliqueTree.IsTree := by
    refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, fun _ c hc ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      exacts [.refl _, SimpleGraph.Adj.reachable (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1),
        SimpleGraph.Adj.reachable (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 0), .refl _]
    · have hlen := hc.three_le_length; have hcard := hc.support_nodup.length_le_card
      rw [List.length_tail, c.length_support, Fintype.card_fin] at hcard; omega
  refine ⟨⟨hTree, ?_, ?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    fin_cases v <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
      exact ⟨1, by decide⟩]
  · intro u v hadj; change diamondGraph.Adj u v at hadj
    fin_cases u <;> fin_cases v <;> (try exact absurd hadj (by decide))
    exacts [⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
      ⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
      ⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩,
      ⟨1, by decide, by decide⟩]
  · intro _ ⟨i, _⟩ ⟨j, _⟩
    by_cases hij : i = j
    · exact hij ▸ .refl _
    · exact SimpleGraph.Adj.reachable (show diamondCliqueTree.Adj i j from hij)
  · intro K hK; change K ∈ diamondGraph.maximalCliquesFinset at hK
    rw [maximalCliquesFinset_diamondGraph] at hK
    rcases Finset.mem_insert.mp hK with rfl | hK1
    · exact ⟨0, le_rfl⟩
    · exact Finset.mem_singleton.mp hK1 ▸ ⟨1, le_rfl⟩

/-- Explicit clique selector on `(diamondPowerNet, diamondCliqueBag)`. -/
noncomputable def diamondCliqueSelector : CliqueSelector diamondPowerNet.graph diamondCliqueBag :=
  defaultCliqueSelector le_rfl isTreeDecomposition_diamondPowerNet.1

/-- Canonical market on `diamondPowerNet`: one generator at reference bus `0` (marginal cost `10`,
no-load cost `1`, capacity `[0, 4]`) serving one buyer at non-adjacent bus `3` (valuation `100`,
demand `[0, 4]`), so all power traverses the parallel 2-hop paths `0 → 1 → 3` and `0 → 2 → 3`. -/
noncomputable def diamondMarket : MarketParticipants (Fin 4) Unit Unit Unit Unit Unit :=
  ⟨fun v ↦ if v = 3 then {()} else ∅, fun v ↦ if v = 0 then {()} else ∅,
    fun _ _ _ ↦ 100, fun _ _ _ ↦ 4, fun _ _ _ ↦ 10, fun _ _ _ ↦ 4, fun _ _ ↦ 1,
    fun _ _ ↦ 0, fun _ _ ↦ 4, fun _ _ ↦ -1, fun _ _ ↦ 1,
    fun _ _ ↦ 0, fun _ _ ↦ 4, fun _ _ ↦ -1, fun _ _ ↦ 1⟩

/-- Non-trivial complex ACOPF voltage profile on `diamondPowerNet` transferring `5 / 13` p.u. of
active power from bus `0` to bus `3` with exact Kirchhoff balance at intermediate buses `1, 2`. -/
noncomputable def diamondACVoltage : Fin 4 → Unit → ℂ :=
  ![fun _ ↦ 1, fun _ ↦ ⟨25 / 26, -5 / 26⟩, fun _ ↦ ⟨25 / 26, -5 / 26⟩,
    fun _ ↦ ⟨12 / 13, -5 / 13⟩]

/-- ACOPF-feasible market dispatch on `(diamondPowerNet, diamondMarket)` with positive active power
transfer `5 / 13` and strictly positive social welfare `437 / 13`. -/
noncomputable def diamondACDispatch : MarketDispatch (Fin 4) Unit Unit Unit Unit Unit :=
  ⟨fun _ _ _ ↦ 5 / 13, fun _ _ _ ↦ 5 / 13, fun _ _ ↦ 5 / 13, fun _ _ ↦ -(1 / 13),
    fun _ _ ↦ 5 / 13, fun _ _ ↦ 1 / 13, fun _ _ ↦ 1,
    fun v w t ↦ (acComplexPowerFlow (diamondPowerNet.seriesAdmittance v w)
      (diamondACVoltage v t) (diamondACVoltage w t)).re,
    fun v w t ↦ (acComplexPowerFlow (diamondPowerNet.seriesAdmittance v w)
      (diamondACVoltage v t) (diamondACVoltage w t)).im⟩

/-- QC phase-angle and trigonometric bounds `[-π/2, π/2]` on `diamondPowerNet`. -/
noncomputable def diamondQCBounds : QCAngleTrigBounds (Fin 4) :=
  ⟨fun _ _ ↦ -(Real.pi / 2), fun _ _ ↦ Real.pi / 2,
    fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ -1, fun _ _ ↦ 1⟩

private lemma diamondNeighborFinsets :
    diamondPowerNet.graph.neighborFinset 0 = {1, 2} ∧
      diamondPowerNet.graph.neighborFinset 1 = {0, 2, 3} ∧
      diamondPowerNet.graph.neighborFinset 2 = {0, 1, 3} ∧
      diamondPowerNet.graph.neighborFinset 3 = {1, 2} := by
  refine ⟨Finset.ext fun w ↦ ?_, Finset.ext fun w ↦ ?_, Finset.ext fun w ↦ ?_,
    Finset.ext fun w ↦ ?_⟩ <;>
    (rw [SimpleGraph.mem_neighborFinset]; change diamondGraph.Adj _ w ↔ _; fin_cases w <;> decide)

private lemma arg_mem_Icc_neg_pi_div_two_zero {z : ℂ} (hre : 0 < z.re) (him : z.im ≤ 0) :
    -(Real.pi / 2) ≤ z.arg ∧ z.arg ≤ 0 := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by rw [h, Complex.zero_re] at hre; linarith
  have hcos : 0 < Real.cos z.arg := by have := Complex.norm_mul_cos_arg z; nlinarith
  have hsin : Real.sin z.arg ≤ 0 := by have := Complex.norm_mul_sin_arg z; nlinarith
  obtain ⟨_, hle⟩ := Complex.arg_mem_Ioc z
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hpos ↦ ?_⟩
  · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -z.arg) (by linarith) (by linarith)
    rw [Real.cos_neg] at hneg; linarith
  · rcases lt_or_eq_of_le hle with hlt_pi | heq_pi
    · linarith [Real.sin_pos_of_pos_of_lt_pi (not_le.mp hpos) hlt_pi]
    · rw [heq_pi, Real.cos_pi] at hcos; linarith

/-- **Joint Non-Vacuity Across All Ten Market-Clearing Formulations**: on the meshed 4-bus chordal
diamond network `diamondPowerNet` and `diamondMarket`, `diamondACDispatch` achieves strictly
positive social welfare `437 / 13 > 0` and simultaneously inhabits all 10 coupled market-clearing
formulations (`Binary`, `Classical`, `Continuous`, `ComplexShor`, `RealShor`, `ChordalSDP`, `QC`,
`Jabr`, `SignConsistentDCOPF`, and `LiteralDCOPF`). -/
theorem diamondACDispatch_jointly_feasible_all_ten :
    diamondPowerNet.IsMeshed ∧ diamondPowerNet.graph.IsChordal ∧
      socialWelfare diamondMarket diamondACDispatch = 437 / 13 ∧
      0 < socialWelfare diamondMarket diamondACDispatch ∧
      IsMarketBinaryACOPFFeasible diamondPowerNet diamondMarket diamondACDispatch ∧
      IsMarketClassicalACOPFFeasible diamondPowerNet diamondMarket diamondACDispatch ∧
      IsMarketContinuousACOPFFeasible diamondPowerNet diamondMarket diamondACDispatch ∧
      IsMarketComplexShorFeasible diamondPowerNet diamondMarket diamondACDispatch ∧
      IsMarketRealShorFeasible (Equiv.refl (Fin 4)) diamondPowerNet diamondMarket
        diamondACDispatch ∧
      IsMarketChordalSDPFeasible diamondPowerNet diamondMarket diamondCliqueTree diamondCliqueBag
        diamondCliqueSelector diamondACDispatch ∧
      IsMarketQCRelaxationFeasible diamondPowerNet diamondMarket diamondQCBounds
        diamondACDispatch ∧
      IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket diamondACDispatch ∧
      IsMarketSignConsistentDCOPFFeasible diamondPowerNet diamondMarket diamondACDispatch ∧
      IsMarketLiteralDCOPFFeasible diamondPowerNet diamondMarket diamondACDispatch := by
  have hwelf : socialWelfare diamondMarket diamondACDispatch = 437 / 13 := by
    norm_num [socialWelfare_def, Finset.univ_unique, diamondMarket, diamondACDispatch]
  have hbid : IsMarketBidFeasible diamondMarket diamondACDispatch := by
    rw [isMarketBidFeasible_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ _; try intro _) <;>
      norm_num [Finset.univ_unique, diamondMarket, diamondACDispatch]
  have hbin : IsBinaryCommitment diamondACDispatch := fun _ _ ↦ .inr rfl
  obtain ⟨hnb0, hnb1, hnb2, hnb3⟩ := diamondNeighborFinsets
  have h4 (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> decide
  have hbal : IsNodalBalanced diamondPowerNet diamondMarket diamondACDispatch := by
    rw [isNodalBalanced_def]; refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩ <;>
      (rcases h4 v with rfl | rfl | rfl | rfl <;>
        [rw [hnb0, Finset.sum_pair (by decide)];
         rw [hnb1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)];
         rw [hnb2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)];
         rw [hnb3, Finset.sum_pair (by decide)]] <;>
        norm_num [Finset.sum_singleton, Finset.sum_empty, diamondPowerNet, diamondMarket,
          diamondACDispatch, diamondACVoltage, acComplexPowerFlow_rect_re,
          acComplexPowerFlow_rect_im, Complex.sq_norm, Complex.normSq_apply])
  have hAC : IsConservativeACOPFFeasible diamondPowerNet diamondACVoltage
      diamondACDispatch.pFlow diamondACDispatch.qFlow := by
    refine ⟨fun _ _ _ _ ↦ Complex.ext rfl rfl, fun v _ ↦ ?_, fun v w _ _ ↦ ?_, fun _ ↦ rfl⟩
    · rw [← sq_le_sq₀ (by norm_num [diamondPowerNet]) (norm_nonneg _),
        ← sq_le_sq₀ (norm_nonneg _) (by norm_num [diamondPowerNet]),
        Complex.sq_norm, Complex.normSq_apply]
      fin_cases v <;> norm_num [diamondPowerNet, diamondACVoltage]
    · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num [diamondPowerNet]),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases v <;> fin_cases w <;>
        norm_num [diamondACDispatch, diamondPowerNet, diamondACVoltage, acComplexPowerFlow_rect_re,
          acComplexPowerFlow_rect_im, Complex.sq_norm, Complex.normSq_apply,
          Real.norm_eq_abs, sq_abs]
  have hvMin_pos : ∀ v : Fin 4, 0 < diamondPowerNet.vMin v := fun _ ↦ by norm_num [diamondPowerNet]
  have hvMin_nn : ∀ v : Fin 4, 0 ≤ diamondPowerNet.vMin v := fun v ↦ (hvMin_pos v).le
  have hBinMkt : IsMarketBinaryACOPFFeasible diamondPowerNet diamondMarket diamondACDispatch :=
    ⟨hbid, hbin, hbal, diamondACVoltage, hAC⟩
  have hContMkt := hBinMkt.isMarketContinuousACOPFFeasible
  have hShorMkt := hContMkt.isMarketComplexShorFeasible hvMin_nn
  have hRealMkt := Eq.mp (congrArg (diamondACDispatch ∈ ·)
    (marketComplexShorSet_eq_marketRealShorSet (Equiv.refl (Fin 4))
      diamondPowerNet diamondMarket)) hShorMkt
  obtain ⟨hTD, hCov⟩ := isTreeDecomposition_diamondPowerNet
  have hChordMkt := Eq.mpr (congrArg (diamondACDispatch ∈ ·)
    (marketChordalSDPSet_eq_marketComplexShorSet diamondPowerNet diamondMarket
      le_rfl isChordal_diamondGraph hTD hCov diamondCliqueSelector)) hShorMkt
  have hQCMkt : IsMarketQCRelaxationFeasible diamondPowerNet diamondMarket diamondQCBounds
      diamondACDispatch := by
    have harg (v : Fin 4) : -(Real.pi / 2) ≤ (diamondACVoltage v ()).arg ∧
        (diamondACVoltage v ()).arg ≤ 0 := by
      fin_cases v <;> exact arg_mem_Icc_neg_pi_div_two_zero (by norm_num [diamondACVoltage])
        (by norm_num [diamondACVoltage])
    refine isMarketQCRelaxationFeasible_of_complexACOPF hvMin_nn
      (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hbid hbin.isContinuousCommitment hbal hAC fun v w _ _ ↦ ?_
    have hdiff : -(Real.pi / 2) ≤ (diamondACVoltage v ()).arg - (diamondACVoltage w ()).arg ∧
        (diamondACVoltage v ()).arg - (diamondACVoltage w ()).arg ≤ Real.pi / 2 :=
      ⟨by linarith [harg v, harg w], by linarith [harg v, harg w]⟩
    exact ⟨hdiff, ⟨Real.cos_nonneg_of_mem_Icc hdiff, Real.cos_le_one _⟩,
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩
  have hSignDC : IsMarketSignConsistentDCOPFFeasible diamondPowerNet diamondMarket
      diamondACDispatch := by
    refine ⟨hbid, hbin.isContinuousCommitment, hbal,
      ![fun _ ↦ 0, fun _ ↦ -(5 / 26), fun _ ↦ -(5 / 26), fun _ ↦ -(5 / 13)], ?_⟩
    rw [isSignConsistentDCOPFFeasible_def]
    refine ⟨fun v w _ hadj ↦ ?_, fun v w _ _ ↦ ?_, fun _ ↦ rfl⟩
    · change diamondGraph.Adj v w at hadj; fin_cases v <;> fin_cases w <;>
        (try exact absurd hadj (by decide)) <;>
        norm_num [diamondACDispatch, diamondPowerNet, diamondACVoltage, acComplexPowerFlow_rect_re]
    · fin_cases v <;> fin_cases w <;>
        norm_num [diamondACDispatch, diamondPowerNet, diamondACVoltage, acComplexPowerFlow_rect_re]
  have hLitDC : IsMarketLiteralDCOPFFeasible diamondPowerNet diamondMarket diamondACDispatch := by
    refine ⟨hbid, hbin.isContinuousCommitment, hbal,
      ![fun _ ↦ 0, fun _ ↦ 5 / 26, fun _ ↦ 5 / 26, fun _ ↦ 5 / 13], ?_⟩
    rw [isLiteralDCOPFFeasible_def]
    refine ⟨fun v w _ hadj ↦ ?_, fun v w _ _ ↦ ?_, fun _ ↦ rfl⟩
    · change diamondGraph.Adj v w at hadj; fin_cases v <;> fin_cases w <;>
        (try exact absurd hadj (by decide)) <;>
        norm_num [diamondACDispatch, diamondPowerNet, diamondACVoltage, acComplexPowerFlow_rect_re]
    · fin_cases v <;> fin_cases w <;>
        norm_num [diamondACDispatch, diamondPowerNet, diamondACVoltage, acComplexPowerFlow_rect_re]
  exact ⟨not_isAcyclic_diamondGraph, isChordal_diamondGraph, hwelf, by linarith,
    hBinMkt, hBinMkt.isMarketClassicalACOPFFeasible hvMin_pos, hContMkt, hShorMkt,
    hRealMkt, hChordMkt, hQCMkt, hShorMkt.isMarketJabrSOCPFeasible, hSignDC, hLitDC⟩

/-- **DCOPF Welfare Overestimation Theorem**: on the meshed 4-bus network `diamondPowerNet` and
`diamondMarket`, optimal social welfare under Jabr's SOCP relaxation (and hence under Chordal SDP,
Complex/Real Shor SDP, QC, and true ACOPF) is bounded above by `198`, whereas both the
sign-consistent and literal DCOPF approximations achieve social welfare at least `359` by ignoring
AC voltage-magnitude limits and reactive power constraints. -/
theorem exists_dcopf_strictly_exceeds_jabr_and_acopf :
    optimalMarketWelfare diamondMarket
        {d | IsMarketContinuousACOPFFeasible diamondPowerNet diamondMarket d} ≤
      optimalMarketWelfare diamondMarket
        {d | IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket d} ∧
    optimalMarketWelfare diamondMarket
        {d | IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket d} ≤ 198 ∧
    359 ≤ optimalMarketWelfare diamondMarket
        {d | IsMarketSignConsistentDCOPFFeasible diamondPowerNet diamondMarket d} ∧
    359 ≤ optimalMarketWelfare diamondMarket
        {d | IsMarketLiteralDCOPFFeasible diamondPowerNet diamondMarket d} ∧
    optimalMarketWelfare diamondMarket
        {d | IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket d} <
      optimalMarketWelfare diamondMarket
        {d | IsMarketSignConsistentDCOPFFeasible diamondPowerNet diamondMarket d} ∧
    optimalMarketWelfare diamondMarket
        {d | IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket d} <
      optimalMarketWelfare diamondMarket
        {d | IsMarketLiteralDCOPFFeasible diamondPowerNet diamondMarket d} := by
  obtain ⟨-, -, -, -, -, -, hCont0, -, -, -, -, hJabr0, -, -⟩ :=
    diamondACDispatch_jointly_feasible_all_ten
  obtain ⟨hnb0, hnb1, hnb2, hnb3⟩ := diamondNeighborFinsets
  have hBddJabr := bddAbove_socialWelfare_image diamondMarket
    (D := {d | IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket d}) fun _ h ↦ ⟨h.1, h.2.1⟩
  have hContLeJabr := optimalMarketWelfare_mono
    (D₁ := {d | IsMarketContinuousACOPFFeasible diamondPowerNet diamondMarket d})
    ⟨diamondACDispatch, hCont0⟩
    (fun _ h ↦ (h.isMarketComplexShorFeasible
      (fun _ ↦ by norm_num [diamondPowerNet])).isMarketJabrSOCPFeasible) hBddJabr
  have hJabrLe198 : optimalMarketWelfare diamondMarket
      {d | IsMarketJabrSOCPFeasible diamondPowerNet diamondMarket d} ≤ 198 := by
    rw [optimalMarketWelfare_def]
    refine csSup_le (Set.Nonempty.image _ ⟨diamondACDispatch, hJabr0⟩) ?_
    rintro _ ⟨d, ⟨hbid, hu, hbal, j, hpEq, -, hj⟩, rfl⟩
    rcases (isJabrSOCPFeasible_def _ _).mp hj with ⟨-, hsSkew, hSOC, hpJabr, -, -, hvJabr, hrefJabr⟩
    have hedge_bound (w : Fin 4) (hadj : diamondPowerNet.graph.Adj 0 w) :
        d.pFlow 0 w () ≤ 11 / 10 := by
      have hp0w : d.pFlow 0 w () = j.s 0 w () := by
        rw [← hpEq, hpJabr 0 w () hadj, jabrActiveFlow_def]; simp [diamondPowerNet]
      have hrot := (isJabrRotatedQuad_def _ _ _ _).mp
        ((isJabrStandardSOC_iff_isJabrRotatedQuad _ _ _ _).mp (hSOC 0 w () hadj))
      have hc00 : j.c 0 0 () = 1 := hrefJabr ()
      have hcww : j.c w w () ≤ (11 / 10) ^ 2 := (hvJabr w ()).2
      have hsq : j.s 0 w () ^ 2 ≤ (11 / 10) ^ 2 := by
        nlinarith [sq_nonneg (j.c 0 w ()), hrot.2.2, hc00, hcww]
      rw [hp0w]; nlinarith [sq_nonneg (j.s 0 w () - 11 / 10)]
    have hp01_le := hedge_bound 1 (by decide : diamondGraph.Adj 0 1)
    have hp02_le := hedge_bound 2 (by decide : diamondGraph.Adj 0 2)
    have hp_anti (v w : Fin 4) (hadj : diamondPowerNet.graph.Adj v w) :
        d.pFlow v w () + d.pFlow w v () = 0 := by
      rw [← hpEq, hpJabr v w () hadj, hpJabr w v () hadj.symm, jabrActiveFlow_def,
        jabrActiveFlow_def, hsSkew v w () hadj]; simp [diamondPowerNet]
    have hb0 := (isNodalBalanced_def _ _ _).mp hbal |>.1 0 ()
    have hb1 := (isNodalBalanced_def _ _ _).mp hbal |>.1 1 ()
    have hb2 := (isNodalBalanced_def _ _ _).mp hbal |>.1 2 ()
    have hb3 := (isNodalBalanced_def _ _ _).mp hbal |>.1 3 ()
    rw [hnb0, Finset.sum_pair (by decide)] at hb0
    rw [hnb1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hb1
    rw [hnb2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hb2
    rw [hnb3, Finset.sum_pair (by decide)] at hb3
    norm_num [diamondMarket, Finset.sum_singleton, Finset.sum_empty] at hb0 hb1 hb2 hb3
    have ha01 := hp_anti 0 1 (by decide : diamondGraph.Adj 0 1)
    have ha02 := hp_anti 0 2 (by decide : diamondGraph.Adj 0 2)
    have ha12 := hp_anti 1 2 (by decide : diamondGraph.Adj 1 2)
    have ha13 := hp_anti 1 3 (by decide : diamondGraph.Adj 1 3)
    have ha23 := hp_anti 2 3 (by decide : diamondGraph.Adj 2 3)
    rw [isMarketBidFeasible_def] at hbid
    have hpb_agg : d.pBuyer () () = d.pBuyerBlock () () () := by simpa using (hbid.1 () ()).symm
    have hps_agg : d.pSeller () () = d.pSellerBlock () () () := by
      simpa using (hbid.2.2.2.2.1 () ()).symm
    rw [socialWelfare_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, diamondMarket]
    linarith [(hu () ()).1]
  let θ_sign : Fin 4 → Unit → ℝ := ![fun _ ↦ 0, fun _ ↦ -2, fun _ ↦ -2, fun _ ↦ -4]
  let d_dc : MarketDispatch (Fin 4) Unit Unit Unit Unit Unit :=
    ⟨fun _ _ _ ↦ 4, fun _ _ _ ↦ 4, fun _ _ ↦ 4, fun _ _ ↦ 0, fun _ _ ↦ 4, fun _ _ ↦ 0,
      fun _ _ ↦ 1, fun v w t ↦ θ_sign v t - θ_sign w t, fun _ _ _ ↦ 0⟩
  have hw_dc : socialWelfare diamondMarket d_dc = 359 := by
    norm_num [socialWelfare_def, Finset.univ_unique, diamondMarket, d_dc]
  have hbid_dc : IsMarketBidFeasible diamondMarket d_dc := by
    rw [isMarketBidFeasible_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ _; try intro _) <;> norm_num [Finset.univ_unique, diamondMarket, d_dc]
  have hbal_dc : IsNodalBalanced diamondPowerNet diamondMarket d_dc := by
    have h4 (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> decide
    rw [isNodalBalanced_def]; refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩ <;>
      (rcases h4 v with rfl | rfl | rfl | rfl <;>
        [rw [hnb0, Finset.sum_pair (by decide)];
         rw [hnb1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)];
         rw [hnb2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)];
         rw [hnb3, Finset.sum_pair (by decide)]] <;>
        norm_num [Finset.sum_singleton, Finset.sum_empty, diamondMarket, d_dc, θ_sign])
  have hu_dc : IsContinuousCommitment d_dc := fun _ _ ↦ ⟨by norm_num [d_dc], by norm_num [d_dc]⟩
  have hSign_dc : IsMarketSignConsistentDCOPFFeasible diamondPowerNet diamondMarket d_dc := by
    refine ⟨hbid_dc, hu_dc, hbal_dc, θ_sign, ?_⟩
    rw [isSignConsistentDCOPFFeasible_def]
    refine ⟨fun v w t _ ↦ by simp [d_dc, diamondPowerNet], ?_, fun _ ↦ rfl⟩
    intro v w _ _; fin_cases v <;> fin_cases w <;> norm_num [d_dc, θ_sign, diamondPowerNet]
  have hLit_dc : IsMarketLiteralDCOPFFeasible diamondPowerNet diamondMarket d_dc := by
    refine ⟨hbid_dc, hu_dc, hbal_dc, fun v t ↦ -θ_sign v t, ?_⟩
    rw [isLiteralDCOPFFeasible_def]
    refine ⟨fun v w t _ ↦ by simp only [d_dc, diamondPowerNet]; ring, ?_,
      fun _ ↦ by simp [θ_sign, diamondPowerNet]⟩
    intro v w _ _; fin_cases v <;> fin_cases w <;> norm_num [d_dc, θ_sign, diamondPowerNet]
  have h359_sign : 359 ≤ optimalMarketWelfare diamondMarket
      {d | IsMarketSignConsistentDCOPFFeasible diamondPowerNet diamondMarket d} :=
    hw_dc ▸ le_optimalMarketWelfare_of_mem hSign_dc
      (bddAbove_socialWelfare_image diamondMarket fun _ h ↦ ⟨h.1, h.2.1⟩)
  have h359_lit : 359 ≤ optimalMarketWelfare diamondMarket
      {d | IsMarketLiteralDCOPFFeasible diamondPowerNet diamondMarket d} :=
    hw_dc ▸ le_optimalMarketWelfare_of_mem hLit_dc
      (bddAbove_socialWelfare_image diamondMarket fun _ h ↦ ⟨h.1, h.2.1⟩)
  exact ⟨hContLeJabr, hJabrLe198, h359_sign, h359_lit, by linarith, by linarith⟩

end MeshedDiamondBenchmark

end Papers.arxiv_2602_14136
