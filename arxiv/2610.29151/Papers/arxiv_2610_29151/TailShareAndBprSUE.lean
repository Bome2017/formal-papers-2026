module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Nagae, "A Link-Based Algorithm for
   Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold", arXiv:2610.29151,
   https://arxiv.org/abs/2610.29151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29151.NetworkWitnesses
public import Papers.arxiv_2610_29151.PrunedDFS

/-!
# End-to-End BPR SUE, Anderson Cycle Collapse, Tail-Share, and Footnote 4 Witnesses

This module establishes full end-to-end algorithmic, equilibrium, tail-share, and zero-free-flow
sharpness witnesses on `Fin4DetourHom` across Takeshi Nagae, *A Link-Based Algorithm for
Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold*
(`bcmldt.tex`, `arXiv:2610.29151`):

1. **Algorithm 1.1 (`prunedDFS`, `bcmLdtLoadingAlg`), BPR SUE, and Anderson 2-cycle collapse**:
   exact `Nodup` path enumeration and link-weight accumulation
   (`Papers.arxiv_2610_29151.fin4_prunedDFS_and_loading_witness`), fixed-point equivalence
   (`Papers.arxiv_2610_29151.fin4_bpr_sue_equilibrium_witness`), and one-step Anderson collapse
   of a Picard 2-cycle at `m = 1`, `ω = 0.2`
   (`Papers.arxiv_2610_29151.fin4_bpr_anderson_cycle_collapse_witness`).
2. **Relative-cost tail share (`Appendix B.1`) and zero free-flow collapse (`Footnote 4`)**:
   two-tier active equilibrium with `0 < tailShare ... 1 < 1`, strict drop across `R₂ = 5/4`,
   and vanishing above `τ = 1.6` (`Papers.arxiv_2610_29151.fin4_twoTier_tailShare_witness`),
   together with totalized `/ 0` collapse in `detourRatio` under zero free-flow travel times
   (`Papers.arxiv_2610_29151.detourRatio_eq_zero_of_shortestPathCost_eq_zero`,
   `Papers.arxiv_2610_29151.shortestPathCost_eq_zero_of_zero_arrow`,
   `Papers.arxiv_2610_29151.fin4_zeroFreeFlow_footnote4_witness`).

## Main declarations

* `Papers.arxiv_2610_29151.fin4_prunedDFS_and_loading_witness`,
  `Papers.arxiv_2610_29151.fin4_bpr_sue_equilibrium_witness`,
  `Papers.arxiv_2610_29151.fin4_bpr_anderson_cycle_collapse_witness`.
* `Papers.arxiv_2610_29151.fin4_twoTier_tailShare_witness`,
  `Papers.arxiv_2610_29151.detourRatio_eq_zero_of_shortestPathCost_eq_zero`,
  `Papers.arxiv_2610_29151.shortestPathCost_eq_zero_of_zero_arrow`,
  `Papers.arxiv_2610_29151.fin4BprCostZeroLink`,
  `Papers.arxiv_2610_29151.fin4_zeroFreeFlow_footnote4_witness`.

## Source correspondence

Compiled statements in `bcmldt.tex` (`arXiv:2610.29151`):
* Section 2, Appendix A: `Papers.arxiv_2610_29151.fin4_prunedDFS_and_loading_witness`.
* Section 3:
  `Papers.arxiv_2610_29151.fin4_bpr_sue_equilibrium_witness`,
  `Papers.arxiv_2610_29151.fin4_bpr_anderson_cycle_collapse_witness`.
* Appendix B.1 (`\label{app:sf}`, `S(r)`):
  `Papers.arxiv_2610_29151.fin4_twoTier_tailShare_witness`.
* Appendix B.2 Footnote 4:
  `Papers.arxiv_2610_29151.shortestPathCost_eq_zero_of_zero_arrow`,
  `Papers.arxiv_2610_29151.fin4_zeroFreeFlow_footnote4_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29151

/-! ### Exact `prunedDFS`, `bcmLdtLoadingAlg`, BPR SUE, and Anderson 2-cycle collapse -/

section AlgorithmsSUEAndAnderson

private lemma fin4_choiceProb_symm_upper_lower {t : TauCeti.Assignment Fin4DetourHom ℝ}
    (hup_pos : 0 < pathWeight 0.2 0.2 1.6 0.4 t fin4PathUpper)
    (hup_lo : pathWeight 0.2 0.2 1.6 0.4 t fin4PathUpper =
      pathWeight 0.2 0.2 1.6 0.4 t fin4PathLower)
    (hdir0 : pathWeight 0.2 0.2 1.6 0.4 t fin4PathDirect = 0)
    (hdet0 : pathWeight 0.2 0.2 1.6 0.4 t fin4PathDetour = 0)
    (k : TauCeti.SimplePath Fin4DetourHom 0 3) :
    choiceProb 0.2 0.2 1.6 0.4 t k =
      if k = fin4PathUpper ∨ k = fin4PathLower then 1 / 2 else 0 := by
  have hne := fin4_paths_ne
  have htot : totalWeight 0.2 0.2 1.6 0.4 t 0 3 =
      2 * pathWeight 0.2 0.2 1.6 0.4 t fin4PathUpper := by
    rw [totalWeight_def, fin4_sum_paths, hdir0, hdet0, ← hup_lo]; ring
  rw [choiceProb_def, htot]
  rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
  · simp [hdir0, hne.1, hne.2.1]
  · simp only [true_or, ↓reduceIte]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hup_pos.ne')]; ring
  · simp only [or_true, ↓reduceIte, ← hup_lo]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hup_pos.ne')]; ring
  · simp [hdet0, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]

private lemma fin4_choiceProb_star_04 (k : TauCeti.SimplePath Fin4DetourHom 0 3) :
    choiceProb 0.2 0.2 1.6 0.4 (fin4BprCost fin4StarFlow) k =
      if k = fin4PathUpper ∨ k = fin4PathLower then 1 / 2 else 0 := by
  obtain ⟨_, _, hd03, hcost, hdet⟩ := fin4_star_bundle
  refine fin4_choiceProb_symm_upper_lower ?_ ?_ ?_ ?_ k
  · exact (pathWeight_pos_iff (by norm_num) (by norm_num) 1.6 0.4 _ fin4PathUpper).mpr
      ⟨by rw [hcost.1, hd03]; norm_num, by rw [hdet.1]; norm_num⟩
  · rw [pathWeight_def, pathWeight_def, hcost.1, hcost.2.1, hdet.1, hdet.2.1]
  · exact (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.4 _ fin4PathDirect).mpr
      (Or.inl (by rw [hcost.2.2.2, hd03]; norm_num))
  · exact (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.4 _ fin4PathDetour).mpr
      (Or.inr (by rw [hdet.2.2]; norm_num))

private def fin4PathDirectOD : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0) :=
  fin4PathDirect

private def fin4PathUpperOD : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0) :=
  fin4PathUpper

private def fin4PathLowerOD : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0) :=
  fin4PathLower

private def fin4PathDetourOD : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0) :=
  fin4PathDetour

private lemma fin4_paths_ne_od :
    fin4PathDirectOD ≠ fin4PathUpperOD ∧ fin4PathDirectOD ≠ fin4PathLowerOD ∧
      fin4PathDirectOD ≠ fin4PathDetourOD ∧ fin4PathUpperOD ≠ fin4PathLowerOD ∧
      fin4PathUpperOD ≠ fin4PathDetourOD ∧ fin4PathLowerOD ≠ fin4PathDetourOD :=
  fin4_paths_ne

private lemma fin4_choiceProb_star_04_od
    (k : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0)) :
    choiceProb 0.2 0.2 1.6 0.4 (fin4BprCost fin4StarFlow) k = by
      classical exact if k = fin4PathUpperOD ∨ k = fin4PathLowerOD then 1 / 2 else 0 :=
  fin4_choiceProb_star_04 k

private lemma fin4StarPathFlow_od_apply
    (k : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0)) :
    fin4StarPathFlow 0 k = by
      classical exact if k = fin4PathUpperOD ∨ k = fin4PathLowerOD then 1 else 0 := by
  rw [fin4StarPathFlow_apply]; split_ifs <;> first | rfl | contradiction

private lemma fin4_sum_paths_od'
    (f : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0) → ℝ) :
    ∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom (fin4Origin 0) (fin4Dest 0), f k =
      f fin4PathDirectOD + f fin4PathUpperOD + f fin4PathLowerOD + f fin4PathDetourOD :=
  fin4_sum_paths f

private lemma fin4_mem_arrows_cases_od {u v : Fin 4} (e : Fin4DetourHom u v) :
    ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathDirectOD.1.arrows ↔ u = 0 ∧ v = 3) ∧
      ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathUpperOD.1.arrows ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3)) ∧
      ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathLowerOD.1.arrows ↔
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)) ∧
      ((⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ fin4PathDetourOD.1.arrows ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)) :=
  fin4_mem_arrows_cases e

private lemma fin4_linkLoading_eq_star_of_prob {t : TauCeti.Assignment Fin4DetourHom ℝ}
    (hprob : ∀ k : TauCeti.SimplePath Fin4DetourHom 0 3,
      choiceProb 0.2 0.2 1.6 0.4 t k =
        if k = fin4PathUpper ∨ k = fin4PathLower then 1 / 2 else 0) :
    linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand t = fin4StarFlow := by
  classical
  have hne := fin4_paths_ne
  funext u v e
  rw [linkLoading_apply_eq_sum, Fin.sum_univ_one]
  generalize hu₀ : fin4Origin 0 = u₀
  generalize hv₀ : fin4Dest 0 = v₀
  rw [fin4Origin_apply] at hu₀; rw [fin4Dest_apply] at hv₀
  subst hu₀; subst hv₀
  rw [Finset.sum_filter, fin4_sum_paths]
  rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hm := fin4_mem_arrows_cases (⟨Or.inl ⟨rfl, rfl⟩⟩ : Fin4DetourHom 0 1)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hprob, fin4Demand_apply,
      true_or, ↓reduceIte, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, or_self]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : Fin4DetourHom 0 2)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hprob, fin4Demand_apply,
      or_true, ↓reduceIte]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases (⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ : Fin4DetourHom 1 2)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hprob, fin4Demand_apply,
      ↓reduceIte, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, or_self, mul_zero]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm :=
      fin4_mem_arrows_cases (⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩ : Fin4DetourHom 1 3)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hprob, fin4Demand_apply,
      true_or, ↓reduceIte]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases
      (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 2 3)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hprob, fin4Demand_apply,
      or_true, ↓reduceIte, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, or_self]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases
      (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 0 3)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hprob, fin4Demand_apply,
      ↓reduceIte, hne.1, hne.2.1, or_self, mul_zero]
    rw [fin4StarFlow_def]; dsimp only; norm_num

private lemma fin4_linkLoading_star_04 :
    linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand (fin4BprCost fin4StarFlow) =
      fin4StarFlow :=
  fin4_linkLoading_eq_star_of_prob fin4_choiceProb_star_04

/-- Exact Algorithm 1.1 (`prunedDFS`, `prunedDFSPaths`) and Algorithm 1 (`bcmLdtLoadingAlg`)
integration witness on `Fin4DetourHom` under `t = fin4BprCost fin4StarFlow` in both `γ = 0.4`
and `γ = 0.6`. -/
theorem fin4_prunedDFS_and_loading_witness :
    let t := fin4BprCost fin4StarFlow
    (prunedDFSPaths 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0).Nodup ∧
      prunedDFSPaths 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0 =
        fin4PathUpper ::ₘ fin4PathLower ::ₘ 0 ∧
      (prunedDFS 0.2 0.2 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0).1 =
        totalWeight 0.2 0.2 1.6 0.4 t 0 3 ∧
      0 < (prunedDFS 0.2 0.2 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0).1 ∧
      (∀ u v (e : Fin4DetourHom u v),
        (prunedDFS 0.2 0.2 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0).2 e =
          linkWeight 0.2 0.2 1.6 0.4 t 0 3 e) ∧
      bcmLdtLoadingAlg 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand t = fin4StarFlow ∧
      (prunedDFSPaths 1.6 0.6 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0).Nodup ∧
      prunedDFSPaths 1.6 0.6 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0 =
        fin4PathUpper ::ₘ fin4PathLower ::ₘ fin4PathDetour ::ₘ 0 ∧
      bcmLdtLoadingAlg 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t =
        linkLoading 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t ∧
      0 < bcmLdtLoadingAlg 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t fin4E12 ∧
      bcmLdtLoadingAlg 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t fin4E03 = 0 ∧
      ∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom 0 3,
        fin4Demand 0 * choiceProb 0.2 0.2 1.6 0.6 t k = fin4Demand 0 := by
  classical
  intro t
  obtain ⟨ht, hpos, hd03, hcost, hdet⟩ := fin4_star_bundle
  have hne := fin4_paths_ne
  have hnd04 := prunedDFSPaths_nodup 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0
  have hnd06 := prunedDFSPaths_nodup 1.6 0.6 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0
  have hpaths04 : prunedDFSPaths 1.6 0.4 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0 =
      fin4PathUpper ::ₘ fin4PathLower ::ₘ 0 := by
    refine (Multiset.Nodup.ext hnd04 (Multiset.nodup_cons.mpr
      ⟨by simp [hne.2.2.2.1], Multiset.nodup_singleton _⟩)).mpr fun k ↦ ?_
    rw [mem_prunedDFSPaths_nil_iff ht (Or.inl (by decide)), pruneCostBound_dest_iff _ ht,
      pruneDetourThreshold_iff, Multiset.mem_cons, Multiset.mem_singleton]
    rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
    · exact ⟨fun ⟨hc, _⟩ ↦ by rw [← pathCost_eq, hcost.2.2.2, hd03] at hc; norm_num at hc,
        fun h ↦ h.elim (absurd · hne.1) (absurd · hne.2.1)⟩
    · simp [← pathCost_eq, ← localDetouredness_eq, hcost.1, hd03, hdet.1]; norm_num
    · simp [← pathCost_eq, ← localDetouredness_eq, hcost.2.1, hd03, hdet.2.1]; norm_num
    · exact ⟨fun ⟨_, hφ⟩ ↦ by rw [← localDetouredness_eq, hdet.2.2] at hφ; norm_num at hφ,
        fun h ↦ h.elim (absurd · hne.2.2.2.2.1.symm) (absurd · hne.2.2.2.2.2.symm)⟩
  have hpaths06 : prunedDFSPaths 1.6 0.6 t 0 3 (TauCeti.ArrowWalk.nil 0) 0 0 =
      fin4PathUpper ::ₘ fin4PathLower ::ₘ fin4PathDetour ::ₘ 0 := by
    refine (Multiset.Nodup.ext hnd06 (Multiset.nodup_cons.mpr
      ⟨by simp [hne.2.2.2.1, hne.2.2.2.2.1], Multiset.nodup_cons.mpr
        ⟨by simp [hne.2.2.2.2.2], Multiset.nodup_singleton _⟩⟩)).mpr fun k ↦ ?_
    rw [mem_prunedDFSPaths_nil_iff ht (Or.inl (by decide)), pruneCostBound_dest_iff _ ht,
      pruneDetourThreshold_iff, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
    · exact ⟨fun ⟨hc, _⟩ ↦ by rw [← pathCost_eq, hcost.2.2.2, hd03] at hc; norm_num at hc,
        fun h ↦ by rcases h with h | h | h <;> simp [hne.1, hne.2.1, hne.2.2.1] at h⟩
    · simp [← pathCost_eq, ← localDetouredness_eq, hcost.1, hd03, hdet.1]; norm_num
    · simp [← pathCost_eq, ← localDetouredness_eq, hcost.2.1, hd03, hdet.2.1]; norm_num
    · simp [← pathCost_eq, ← localDetouredness_eq, hcost.2.2.1, hd03, hdet.2.2]; norm_num
  have halg04 : bcmLdtLoadingAlg 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand t =
      fin4StarFlow := by
    rw [bcmLdtLoadingAlg_eq_linkLoading (by norm_num) (by norm_num) fin4Origin fin4Dest fin4Demand
      ht, fin4_linkLoading_star_04]
  have halg06 : bcmLdtLoadingAlg 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t =
      linkLoading 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t :=
    bcmLdtLoadingAlg_eq_linkLoading (by norm_num) (by norm_num) fin4Origin fin4Dest fin4Demand ht
  have htot06 : 0 < totalWeight 0.2 0.2 1.6 0.6 t 0 3 :=
    totalWeight_pos_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpos
      (by decide) ⟨fin4PathUpper.1⟩
  have hdet06 : 0 < pathWeight 0.2 0.2 1.6 0.6 t fin4PathDetour :=
    (pathWeight_pos_iff (by norm_num) (by norm_num) 1.6 0.6 t fin4PathDetour).mpr
      ⟨by rw [hcost.2.2.1, hd03]; norm_num, by rw [hdet.2.2]; norm_num⟩
  have hdir06 : pathWeight 0.2 0.2 1.6 0.6 t fin4PathDirect = 0 :=
    (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.6 t fin4PathDirect).mpr
      (Or.inl (by rw [hcost.2.2.2, hd03]; norm_num))
  have he12_pos :
      0 < bcmLdtLoadingAlg 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t fin4E12 := by
    rw [halg06, linkLoading_apply_eq_sum, Fin.sum_univ_one]
    generalize hu₀ : fin4Origin 0 = u₀
    generalize hv₀ : fin4Dest 0 = v₀
    rw [fin4Origin_apply] at hu₀; rw [fin4Dest_apply] at hv₀
    subst hu₀; subst hv₀
    rw [Finset.sum_filter, fin4_sum_paths]
    have hm := fin4_mem_arrows_cases fin4E12
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide), zero_add, zero_add,
      zero_add]
    exact mul_pos (by rw [fin4Demand_apply]; norm_num)
      ((choiceProb_pos_iff htot06 fin4PathDetour).mpr hdet06)
  have he03_zero :
      bcmLdtLoadingAlg 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand t fin4E03 = 0 := by
    rw [halg06, linkLoading_apply_eq_sum, Fin.sum_univ_one]
    generalize hu₀ : fin4Origin 0 = u₀
    generalize hv₀ : fin4Dest 0 = v₀
    rw [fin4Origin_apply] at hu₀; rw [fin4Dest_apply] at hv₀
    subst hu₀; subst hv₀
    rw [Finset.sum_filter, fin4_sum_paths]
    have hm := fin4_mem_arrows_cases fin4E03
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide), choiceProb_def,
      hdir06, zero_div, mul_zero, add_zero, add_zero, add_zero]
  exact ⟨hnd04, hpaths04, prunedDFS_nil_fst_eq_totalWeight (by norm_num) (by norm_num) ht 0 3,
    prunedDFS_nil_fst_pos_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpos
      (by decide) ⟨fin4PathUpper.1⟩,
    fun u v e ↦ prunedDFS_nil_snd_eq_linkWeight (by norm_num) (by norm_num) ht 0 3 e,
    halg04, hnd06, hpaths06, halg06, he12_pos, he03_zero,
    by rw [← Finset.mul_sum, sum_choiceProb_eq_one htot06, mul_one]⟩

private lemma fin4_proj_starPathFlow :
    TauCeti.totalArcFlow (TauCeti.pathFlowToArc fin4StarPathFlow) = fin4StarFlow := by
  classical
  have hne := fin4_paths_ne_od
  funext u v e
  rw [TauCeti.totalArcFlow_apply, Fin.sum_univ_one, TauCeti.pathFlowToArc_apply_eq_sum_filter,
    Finset.sum_filter, fin4_sum_paths_od']
  rcases e with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hm := fin4_mem_arrows_cases_od (⟨Or.inl ⟨rfl, rfl⟩⟩ : Fin4DetourHom 0 1)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
      fin4StarPathFlow_od_apply, fin4StarPathFlow_od_apply]
    simp only [true_or, ↓reduceIte, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, or_self]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases_od (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : Fin4DetourHom 0 2)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      fin4StarPathFlow_od_apply]
    simp only [or_true, ↓reduceIte]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases_od (⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ : Fin4DetourHom 1 2)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
      fin4StarPathFlow_od_apply]
    simp only [↓reduceIte, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, or_self]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases_od
      (⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩ : Fin4DetourHom 1 3)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      fin4StarPathFlow_od_apply]
    simp only [true_or, ↓reduceIte]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases_od
      (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 2 3)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_left_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
      fin4StarPathFlow_od_apply, fin4StarPathFlow_od_apply]
    simp only [or_true, ↓reduceIte, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm, or_self]
    rw [fin4StarFlow_def]; dsimp only; norm_num
  · have hm := fin4_mem_arrows_cases_od
      (⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩ : Fin4DetourHom 0 3)
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      fin4StarPathFlow_od_apply]
    simp only [↓reduceIte, hne.1, hne.2.1, or_self]
    rw [fin4StarFlow_def]; dsimp only; norm_num

private lemma fin4_allOrNothing_loading {t : TauCeti.Assignment Fin4DetourHom ℝ} (ht : 0 ≤ t)
    (k₀ : TauCeti.SimplePath Fin4DetourHom 0 3) (hd_pos : 0 < TauCeti.shortestPathCost t 0 3)
    (hk₀ : pathCost t k₀ = TauCeti.shortestPathCost t 0 3)
    (hother : ∀ k : TauCeti.SimplePath Fin4DetourHom 0 3, k ≠ k₀ →
      1.6 * TauCeti.shortestPathCost t 0 3 ≤ pathCost t k) :
    ∀ u v (e : Fin4DetourHom u v),
      linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand t e =
        if (⟨u, v, e⟩ : Σ x y, Fin4DetourHom x y) ∈ k₀.1.arrows then 2 else 0 := by
  have hk0_pos := pathWeight_pos_of_shortestPath (by norm_num : (0 : ℝ) < 0.2)
    (by norm_num : (0 : ℝ) < 0.2) (by norm_num : (1 : ℝ) < 1.6)
    (by norm_num : (0 : ℝ) < 0.4) ht hd_pos k₀ hk₀
  have hother0 : ∀ k, k ≠ k₀ → pathWeight 0.2 0.2 1.6 0.4 t k = 0 := fun k hne ↦
    (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.4 t k).mpr (Or.inl (hother k hne))
  have htot : totalWeight 0.2 0.2 1.6 0.4 t 0 3 = pathWeight 0.2 0.2 1.6 0.4 t k₀ := by
    rw [totalWeight_def]
    exact Finset.sum_eq_single k₀ (fun k _ hne ↦ hother0 k hne)
      (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset k₀)))
  have hprob : ∀ k, choiceProb 0.2 0.2 1.6 0.4 t k = if k = k₀ then 1 else 0 := fun k ↦ by
    rw [choiceProb_def, htot]
    by_cases heq : k = k₀
    · subst heq; simp [div_self hk0_pos.ne']
    · simp [heq, hother0 k heq]
  intro u v e
  rw [linkLoading_apply_eq_sum, Fin.sum_univ_one]
  generalize hu₀ : fin4Origin 0 = u₀
  generalize hv₀ : fin4Dest 0 = v₀
  rw [fin4Origin_apply] at hu₀; rw [fin4Dest_apply] at hv₀
  subst hu₀; subst hv₀
  rw [Finset.sum_filter,
    Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hprob k, hne])
      (fun h ↦ False.elim (h (TauCeti.mem_simplePathFinset k₀)))]
  simp [hprob k₀, fin4Demand_apply]

private lemma fin4_projectedCostMap_zero :
    projectedCostMap (linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand)
      fin4BprCost 0 = fin4StarFlow := by
  rw [projectedCostMap_def, posPartAssignment_eq_self le_rfl]
  let t0 := fin4BprCost (0 : TauCeti.Assignment Fin4DetourHom ℝ)
  have ht0 : 0 ≤ t0 := fin4BprCost_nonneg le_rfl
  have hv0 := fin4BprCost_eq_at (x := 0) (a01 := 0) (a02 := 0) (a12 := 0) (a13 := 0) (a23 := 0)
    (a03 := 0) rfl rfl rfl rfl rfl rfl
  have h04 : (4 : ℝ) ≠ 0 := by norm_num
  simp only [bprLinkCost_eval_zero _ _ _ _ _ h04] at hv0
  have ht0_vals : t0 fin4E01 = 1.15 ∧ t0 fin4E02 = 1.15 ∧ t0 fin4E12 = 0.65 ∧
      t0 fin4E13 = 1.15 ∧ t0 fin4E23 = 1.15 ∧ t0 fin4E03 = 4.3 :=
    ⟨by change fin4BprCost 0 fin4E01 = 1.15; linarith [hv0.1],
     by change fin4BprCost 0 fin4E02 = 1.15; linarith [hv0.2.1],
     by change fin4BprCost 0 fin4E12 = 0.65; linarith [hv0.2.2.1],
     by change fin4BprCost 0 fin4E13 = 1.15; linarith [hv0.2.2.2.1],
     by change fin4BprCost 0 fin4E23 = 1.15; linarith [hv0.2.2.2.2.1],
     by change fin4BprCost 0 fin4E03 = 4.3; linarith [hv0.2.2.2.2.2]⟩
  have hπ0 := fin4_isFeasiblePotential_of_vals (t := t0) (π := ![0, 1.15, 1.15, 2.3])
    (by change (1.15 : ℝ) - 0 ≤ t0 fin4E01; linarith [ht0_vals.1])
    (by change (1.15 : ℝ) - 0 ≤ t0 fin4E02; linarith [ht0_vals.2.1])
    (by change (1.15 : ℝ) - 1.15 ≤ t0 fin4E12; linarith [ht0_vals.2.2.1])
    (by change (2.3 : ℝ) - 1.15 ≤ t0 fin4E13; linarith [ht0_vals.2.2.2.1])
    (by change (2.3 : ℝ) - 1.15 ≤ t0 fin4E23; linarith [ht0_vals.2.2.2.2.1])
    (by change (2.3 : ℝ) - 0 ≤ t0 fin4E03; linarith [ht0_vals.2.2.2.2.2])
  have hpc := fin4_pathCost_03_formulas t0
  have hd03 : TauCeti.shortestPathCost t0 0 3 = 2.3 :=
    fin4_shortestPathCost_eq_of_potential ht0 hπ0 fin4PathUpper.1 2.3
      (by rw [← pathCost_eq, hpc.1]; linarith [ht0_vals.1, ht0_vals.2.2.2.1]) (by norm_num)
  have hd02 : TauCeti.shortestPathCost t0 0 2 = 1.15 :=
    fin4_shortestPathCost_eq_of_potential ht0 hπ0 ((TauCeti.ArrowWalk.nil 0).cons fin4E02) 1.15
      (by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; linarith [ht0_vals.2.1])
      (by norm_num)
  have hup_c : pathCost t0 fin4PathUpper = 2.3 := by
    rw [hpc.1]; linarith [ht0_vals.1, ht0_vals.2.2.2.1]
  have hlo_c : pathCost t0 fin4PathLower = 2.3 := by
    rw [hpc.2.1]; linarith [ht0_vals.2.1, ht0_vals.2.2.2.2.1]
  have hdir_c : pathCost t0 fin4PathDirect = 4.3 := by rw [hpc.2.2.2]; linarith [ht0_vals.2.2.2.2.2]
  have hup_φ := localDetouredness_eq_zero_of_eq_shortestPathCost ht0 fin4PathUpper
    (hup_c.trans hd03.symm)
  have hlo_φ := localDetouredness_eq_zero_of_eq_shortestPathCost ht0 fin4PathLower
    (hlo_c.trans hd03.symm)
  have hdet_φ : 0.4 ≤ localDetouredness t0 fin4PathDetour := by
    have hsub : detourRatio t0 (((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12) ≤
        localDetouredness t0 fin4PathDetour := by
      rw [localDetouredness_eq]
      exact detourRatio_le_walkDetouredness t0 (TauCeti.ArrowWalk.nil 0)
        (((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12)
        ((TauCeti.ArrowWalk.nil 2).cons fin4E23) rfl (by simp)
    have hdr : (13 / 23 : ℝ) ≤
        detourRatio t0 (((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12) := by
      rw [detourRatio_def, hd02]; dsimp only
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
      norm_num [ht0_vals.1, ht0_vals.2.2.1]
    linarith
  refine fin4_linkLoading_eq_star_of_prob (fin4_choiceProb_symm_upper_lower ?_ ?_ ?_ ?_)
  · exact (pathWeight_pos_iff (by norm_num) (by norm_num) 1.6 0.4 t0 fin4PathUpper).mpr
      ⟨by rw [hup_c, hd03]; norm_num, by rw [hup_φ]; norm_num⟩
  · rw [pathWeight_def, pathWeight_def, hup_c, hlo_c, hup_φ, hlo_φ]
  · exact (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.4 t0 fin4PathDirect).mpr
      (Or.inl (by rw [hdir_c, hd03]; norm_num))
  · exact (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.4 t0 fin4PathDetour).mpr
      (Or.inr hdet_φ)

/-- Full nonlinear flow-dependent BPR SUE fixed-point integration witness on `Fin4DetourHom`
(`γ = 0.4`, `τ = 1.6`, `θ₁ = θ₂ = 0.2`, `ω = 0.2`). -/
theorem fin4_bpr_sue_equilibrium_witness :
    let L := linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand
    let y : ℕ → TauCeti.Assignment Fin4DetourHom ℝ := fun _ ↦ fin4StarFlow
    let η : ∀ n : ℕ, Fin (min n 6) → ℝ := fun _ _ ↦ 0
    let F_Euc : EuclideanSpace ℝ (LinkIndex Fin4DetourHom) →
        EuclideanSpace ℝ (LinkIndex Fin4DetourHom) :=
      fun v ↦ assignmentEquivEuclidean
        (projectedCostMap L fin4BprCost (assignmentEquivEuclidean.symm v))
    IsPathSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost fin4StarPathFlow ∧
      IsLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost fin4StarFlow ∧
      (∃ hh : IsPathSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost
          fin4StarPathFlow,
        (pathSUEEquivLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost
          ⟨fin4StarPathFlow, hh⟩).1 = fin4StarFlow) ∧
      (∃ hx : IsLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost fin4StarFlow,
        ((pathSUEEquivLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost).symm
          ⟨fin4StarFlow, hx⟩).1 = fin4StarPathFlow) ∧
      projectedCostMap L fin4BprCost fin4StarFlow = fin4StarFlow ∧
      bcmLdtLoadingAlg 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand
          (fin4BprCost fin4StarFlow) = fin4StarFlow ∧
      IsBcmSUETrajectory L fin4BprCost 6 0.2 y η ∧
      relativeResidualNorm F_Euc (assignmentEquivEuclidean fin4StarFlow) = 0 ∧
      ∀ d K, safeguardedAndersonStep F_Euc (assignmentEquivEuclidean fin4StarFlow) d 0.2 K =
        assignmentEquivEuclidean fin4StarFlow := by
  intro L y η F_Euc
  have hx : IsLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost fin4StarFlow := by
    rw [isLinkSUE_iff, linkUpdate_apply]; exact fin4_linkLoading_star_04.symm
  have hh : IsPathSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost
      fin4StarPathFlow := by
    rw [isPathSUE_iff]; funext w k
    have hw : w = 0 := Subsingleton.elim w 0; subst hw
    rw [pathUpdate_apply, fin4_proj_starPathFlow, fin4_choiceProb_star_04_od k,
      fin4Demand_apply, fin4StarPathFlow_od_apply]
    split_ifs <;> norm_num
  have hfp : projectedCostMap L fin4BprCost fin4StarFlow = fin4StarFlow :=
    (isLinkSUE_iff_fixedPt_projectedCostMap (fun _ ↦ by rw [fin4Demand_apply]; norm_num) fin4BprCost
      fin4StarFlow).mp hx
  have halg : bcmLdtLoadingAlg 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand
      (fin4BprCost fin4StarFlow) = fin4StarFlow := by
    rw [bcmLdtLoadingAlg_eq_linkLoading (by norm_num) (by norm_num) fin4Origin fin4Dest fin4Demand
      (fin4BprCost_nonneg fin4StarFlow_nonneg), fin4_linkLoading_star_04]
  have htraj : IsBcmSUETrajectory L fin4BprCost 6 0.2 y η := by
    rw [isBcmSUETrajectory_iff]
    refine ⟨fin4_projectedCostMap_zero.symm, fun n ↦ ⟨fun θ' ↦ ?_,
      (bcmAndersonUpdate_eq_of_fixedPt hfp (fun _ ↦ rfl) (η n) 0.2).symm⟩⟩
    have hres0 : ∀ j, andersonResidual (projectedCostMap L fin4BprCost)
        (bcmHistoryWindow y 6 n j) = 0 := fun j ↦ by
      rw [andersonResidual_apply, bcmHistoryWindow_apply]
      change projectedCostMap L fin4BprCost fin4StarFlow - fin4StarFlow = 0
      rw [hfp, sub_self]
    have hsub0 : (fun j ↦ andersonResidual (projectedCostMap L fin4BprCost)
        (bcmHistoryWindow y 6 n j)) (Fin.last (min n 6)) -
        ∑ i : Fin (min n 6), η n i •
          ((fun j ↦ andersonResidual (projectedCostMap L fin4BprCost)
            (bcmHistoryWindow y 6 n j)) i.succ -
            (fun j ↦ andersonResidual (projectedCostMap L fin4BprCost)
              (bcmHistoryWindow y 6 n j)) i.castSucc) = 0 := by
      simp only [hres0, sub_self, smul_zero, Finset.sum_const_zero]
    rw [hsub0, formNorm_zero]; exact formNorm_nonneg _ _
  have hres := hx.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq
    (fun _ ↦ by rw [fin4Demand_apply]; norm_num) 0 0.2 0
  have hback : ((pathSUEEquivLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand
      fin4BprCost).symm ⟨fin4StarFlow, hx⟩).1 = fin4StarPathFlow := by
    rw [pathSUEEquivLinkSUE_symm_apply]; funext w k
    have hw : w = 0 := Subsingleton.elim w 0; subst hw
    dsimp only
    rw [inducedPathFlow_apply, fin4_choiceProb_star_04_od k, fin4Demand_apply,
      fin4StarPathFlow_od_apply]
    split_ifs <;> norm_num
  exact ⟨hh, hx, ⟨hh, fin4_proj_starPathFlow⟩, ⟨hx, hback⟩, hfp, halg, htraj, hres.1,
    fun d K ↦ (hx.relativeResidualNorm_eq_zero_and_safeguardedAndersonStep_eq
      (fun _ ↦ by rw [fin4Demand_apply]; norm_num) d 0.2 K).2⟩

private lemma fin4_cycle_step_AB :
    let F := projectedCostMap (linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand)
      fin4BprCost
    F fin4CycleA = fin4CycleB ∧ F fin4CycleB = fin4CycleA := by
  intro F
  have hA0 : 0 ≤ fin4CycleA := fun u v e ↦ by rw [fin4CycleA_apply]; split_ifs <;> norm_num
  have hB0 : 0 ≤ fin4CycleB := fun u v e ↦ by rw [fin4CycleB_apply]; split_ifs <;> norm_num
  have hvA := fin4BprCost_eq_at (x := fin4CycleA) (a01 := 2) (a02 := 0) (a12 := 0) (a13 := 2)
    (a23 := 0) (a03 := 0) (by simp [fin4CycleA_apply]) (by simp [fin4CycleA_apply])
    (by simp [fin4CycleA_apply]) (by simp [fin4CycleA_apply])
    (by simp [fin4CycleA_apply]) (by simp [fin4CycleA_apply])
  have hvB := fin4BprCost_eq_at (x := fin4CycleB) (a01 := 0) (a02 := 2) (a12 := 0) (a13 := 0)
    (a23 := 2) (a03 := 0) (by simp [fin4CycleB_apply]) (by simp [fin4CycleB_apply])
    (by simp [fin4CycleB_apply]) (by simp [fin4CycleB_apply])
    (by simp [fin4CycleB_apply]) (by simp [fin4CycleB_apply])
  have h04 : (4 : ℝ) ≠ 0 := by norm_num
  simp only [bprLinkCost_eval_two, bprLinkCost_eval_zero _ _ _ _ _ h04] at hvA hvB
  have hvA_vals : fin4BprCost fin4CycleA fin4E01 = 3.55 ∧ fin4BprCost fin4CycleA fin4E02 = 1.15 ∧
      fin4BprCost fin4CycleA fin4E12 = 0.65 ∧ fin4BprCost fin4CycleA fin4E13 = 3.55 ∧
      fin4BprCost fin4CycleA fin4E23 = 1.15 ∧ fin4BprCost fin4CycleA fin4E03 = 4.3 :=
    ⟨by linarith [hvA.1], by linarith [hvA.2.1], by linarith [hvA.2.2.1],
     by linarith [hvA.2.2.2.1], by linarith [hvA.2.2.2.2.1], by linarith [hvA.2.2.2.2.2]⟩
  have hvB_vals : fin4BprCost fin4CycleB fin4E01 = 1.15 ∧ fin4BprCost fin4CycleB fin4E02 = 3.55 ∧
      fin4BprCost fin4CycleB fin4E12 = 0.65 ∧ fin4BprCost fin4CycleB fin4E13 = 1.15 ∧
      fin4BprCost fin4CycleB fin4E23 = 3.55 ∧ fin4BprCost fin4CycleB fin4E03 = 4.3 :=
    ⟨by linarith [hvB.1], by linarith [hvB.2.1], by linarith [hvB.2.2.1],
     by linarith [hvB.2.2.2.1], by linarith [hvB.2.2.2.2.1], by linarith [hvB.2.2.2.2.2]⟩
  have htA := fin4BprCost_nonneg hA0
  have htB := fin4BprCost_nonneg hB0
  have hπA := fin4_isFeasiblePotential_of_vals (t := fin4BprCost fin4CycleA)
    (π := ![0, 1.15, 1.15, 2.3])
    (by change (1.15 : ℝ) - 0 ≤ fin4BprCost fin4CycleA fin4E01; linarith [hvA_vals.1])
    (by change (1.15 : ℝ) - 0 ≤ fin4BprCost fin4CycleA fin4E02; linarith [hvA_vals.2.1])
    (by change (1.15 : ℝ) - 1.15 ≤ fin4BprCost fin4CycleA fin4E12; linarith [hvA_vals.2.2.1])
    (by change (2.3 : ℝ) - 1.15 ≤ fin4BprCost fin4CycleA fin4E13; linarith [hvA_vals.2.2.2.1])
    (by change (2.3 : ℝ) - 1.15 ≤ fin4BprCost fin4CycleA fin4E23; linarith [hvA_vals.2.2.2.2.1])
    (by change (2.3 : ℝ) - 0 ≤ fin4BprCost fin4CycleA fin4E03; linarith [hvA_vals.2.2.2.2.2])
  have hπB := fin4_isFeasiblePotential_of_vals (t := fin4BprCost fin4CycleB)
    (π := ![0, 1.15, 1.15, 2.3])
    (by change (1.15 : ℝ) - 0 ≤ fin4BprCost fin4CycleB fin4E01; linarith [hvB_vals.1])
    (by change (1.15 : ℝ) - 0 ≤ fin4BprCost fin4CycleB fin4E02; linarith [hvB_vals.2.1])
    (by change (1.15 : ℝ) - 1.15 ≤ fin4BprCost fin4CycleB fin4E12; linarith [hvB_vals.2.2.1])
    (by change (2.3 : ℝ) - 1.15 ≤ fin4BprCost fin4CycleB fin4E13; linarith [hvB_vals.2.2.2.1])
    (by change (2.3 : ℝ) - 1.15 ≤ fin4BprCost fin4CycleB fin4E23; linarith [hvB_vals.2.2.2.2.1])
    (by change (2.3 : ℝ) - 0 ≤ fin4BprCost fin4CycleB fin4E03; linarith [hvB_vals.2.2.2.2.2])
  have hpcA := fin4_pathCost_03_formulas (fin4BprCost fin4CycleA)
  have hpcB := fin4_pathCost_03_formulas (fin4BprCost fin4CycleB)
  have hdA : TauCeti.shortestPathCost (fin4BprCost fin4CycleA) 0 3 = 2.3 :=
    fin4_shortestPathCost_eq_of_potential htA hπA fin4PathLower.1 2.3
      (by rw [← pathCost_eq, hpcA.2.1]; linarith [hvA_vals.2.1, hvA_vals.2.2.2.2.1]) (by norm_num)
  have hdB : TauCeti.shortestPathCost (fin4BprCost fin4CycleB) 0 3 = 2.3 :=
    fin4_shortestPathCost_eq_of_potential htB hπB fin4PathUpper.1 2.3
      (by rw [← pathCost_eq, hpcB.1]; linarith [hvB_vals.1, hvB_vals.2.2.2.1]) (by norm_num)
  refine ⟨?_, ?_⟩
  · dsimp only [F]
    rw [projectedCostMap_def, posPartAssignment_eq_self hA0]; funext u v e
    rw [fin4_allOrNothing_loading htA fin4PathLower (by rw [hdA]; norm_num)
      (by rw [hpcA.2.1, hdA]; linarith [hvA_vals.2.1, hvA_vals.2.2.2.2.1])
      (fun k hk ↦ by
        rw [hdA]; rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
        · rw [hpcA.2.2.2]; linarith [hvA_vals.2.2.2.2.2]
        · rw [hpcA.1]; linarith [hvA_vals.1, hvA_vals.2.2.2.1]
        · exact absurd rfl hk
        · rw [hpcA.2.2.1]; linarith [hvA_vals.1, hvA_vals.2.2.1, hvA_vals.2.2.2.2.1])]
    simp only [(fin4_mem_arrows_cases e).2.2.1, fin4CycleB_apply]
  · dsimp only [F]
    rw [projectedCostMap_def, posPartAssignment_eq_self hB0]; funext u v e
    rw [fin4_allOrNothing_loading htB fin4PathUpper (by rw [hdB]; norm_num)
      (by rw [hpcB.1, hdB]; linarith [hvB_vals.1, hvB_vals.2.2.2.1])
      (fun k hk ↦ by
        rw [hdB]; rcases fin4_simplePath_03_cases k with rfl | rfl | rfl | rfl
        · rw [hpcB.2.2.2]; linarith [hvB_vals.2.2.2.2.2]
        · exact absurd rfl hk
        · rw [hpcB.2.1]; linarith [hvB_vals.1, hvB_vals.2.2.2.2.1]
        · rw [hpcB.2.2.1]; linarith [hvB_vals.1, hvB_vals.2.2.1, hvB_vals.2.2.2.2.1])]
    simp only [(fin4_mem_arrows_cases e).2.1, fin4CycleA_apply]

/-- Non-trivial depth-1 Anderson acceleration (`m = 1`, `ω = 0.2`) witness on `Fin4DetourHom` with
nonlinear `fin4BprCost`: Picard iteration oscillates on `fin4CycleA ↔ fin4CycleB`, whereas
`bcmAndersonUpdate` with unique minimizer `η = ![1 / 2]` hits `fin4StarFlow` in one step. -/
theorem fin4_bpr_anderson_cycle_collapse_witness :
    let F := projectedCostMap (linkLoading 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand)
      fin4BprCost
    let u : Fin 2 → TauCeti.Assignment Fin4DetourHom ℝ := ![fin4CycleA, fin4CycleB]
    let e : Fin 2 → TauCeti.Assignment Fin4DetourHom ℝ := fun j ↦ andersonResidual F (u j)
    let η : Fin 1 → ℝ := ![1 / 2]
    let F_Euc : EuclideanSpace ℝ (LinkIndex Fin4DetourHom) →
        EuclideanSpace ℝ (LinkIndex Fin4DetourHom) :=
      fun v ↦ assignmentEquivEuclidean (F (assignmentEquivEuclidean.symm v))
    let x1 : EuclideanSpace ℝ (LinkIndex Fin4DetourHom) := assignmentEquivEuclidean fin4CycleB
    let d : EuclideanSpace ℝ (LinkIndex Fin4DetourHom) :=
      assignmentEquivEuclidean (bcmAndersonDir F u η 0.2)
    (F fin4CycleA = fin4CycleB ∧ F fin4CycleB = fin4CycleA ∧
        fin4CycleA ≠ fin4CycleB ∧ fin4CycleA ≠ fin4StarFlow ∧ fin4CycleB ≠ fin4StarFlow) ∧
      LinearIndependent ℝ (fun j : Fin 1 ↦ e j.succ - e j.castSucc) ∧
      (∃! η' : Fin 1 → ℝ, IsAndersonDiffMinimizer (assignmentInnerForm (Q := Fin4DetourHom)) e η') ∧
      Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
        (assignmentEquivEuclidean (e (Fin.last 1))) (WithLp.toLp 2 η) ∧
      IsAndersonDiffMinimizer (assignmentInnerForm (Q := Fin4DetourHom)) e η ∧
      ¬ IsAndersonDiffMinimizer (assignmentInnerForm (Q := Fin4DetourHom)) e 0 ∧
      bcmAndersonUpdate F u η 0.2 = andersonStep F u (andersonDiffToWeight η) 0.2 ∧
      bcmAndersonUpdate F u η 0.2 = fin4StarFlow ∧
      IsLinkSUE 0.2 0.2 1.6 0.4 fin4Origin fin4Dest fin4Demand fin4BprCost
        (bcmAndersonUpdate F u η 0.2) ∧
      HasBoundedHalvingDescent F_Euc x1 d 1 ∧
      ‖andersonResidual F_Euc (safeguardedAndersonStep F_Euc x1 d 0.2 1)‖ <
        ‖andersonResidual F_Euc x1‖ := by
  intro F u e η F_Euc x1 d
  obtain ⟨hFA, hFB⟩ := fin4_cycle_step_AB
  have hFA' : F fin4CycleA = fin4CycleB := hFA
  have hFB' : F fin4CycleB = fin4CycleA := hFB
  have hAB : fin4CycleA ≠ fin4CycleB := fun h ↦ by
    have hv := congrArg (fun f : TauCeti.Assignment Fin4DetourHom ℝ ↦ f fin4E01) h
    simp [fin4CycleA_apply, fin4CycleB_apply] at hv
  have hAstar : fin4CycleA ≠ fin4StarFlow := fun h ↦ by
    have hv := congrArg (fun f : TauCeti.Assignment Fin4DetourHom ℝ ↦ f fin4E01) h
    simp [fin4CycleA_apply, fin4StarFlow_apply] at hv
  have hBstar : fin4CycleB ≠ fin4StarFlow := fun h ↦ by
    have hv := congrArg (fun f : TauCeti.Assignment Fin4DetourHom ℝ ↦ f fin4E01) h
    simp [fin4CycleB_apply, fin4StarFlow_apply] at hv
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have hzero_res : e (Fin.last 1) - ∑ i : Fin 1, η i • (e i.succ - e i.castSucc) = 0 := by
    funext a b q
    simp only [e, u, hlast1, Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, andersonResidual_apply, hFA', hFB',
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_fin_one, η]; ring
  have hmin : IsAndersonDiffMinimizer (assignmentInnerForm (Q := Fin4DetourHom)) e η := fun θ' ↦ by
    rw [hzero_res, formNorm_zero]; exact formNorm_nonneg _ _
  have hli : LinearIndependent ℝ (fun j : Fin 1 ↦ e j.succ - e j.castSucc) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Subsingleton.elim i 0]
    rw [Fin.sum_univ_one] at hg
    have hv := congrArg (fun f : TauCeti.Assignment Fin4DetourHom ℝ ↦ f fin4E01) hg
    simp only [e, u, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, andersonResidual_apply, hFA', hFB', Pi.smul_apply, Pi.sub_apply,
      Pi.zero_apply, fin4CycleA_apply, fin4CycleB_apply, smul_eq_mul] at hv
    norm_num at hv
    exact hv
  have hnot0 : ¬ IsAndersonDiffMinimizer (assignmentInnerForm (Q := Fin4DetourHom)) e 0 := by
    intro h0; have hle := h0 η
    have hsub : e (Fin.last 1) - ∑ i : Fin 1, (0 : Fin 1 → ℝ) i • (e i.succ - e i.castSucc) =
        e (Fin.last 1) := by simp
    rw [hsub, hzero_res, formNorm_zero] at hle
    have he1 : e (Fin.last 1) = 0 :=
      (formNorm_eq_zero_iff isInnerProductForm_assignmentInnerForm).mp
        (le_antisymm hle (formNorm_nonneg _ _))
    have hv := congrArg (fun f : TauCeti.Assignment Fin4DetourHom ℝ ↦ f fin4E01) he1
    dsimp only [e, u] at hv
    rw [andersonResidual_apply, hlast1, Matrix.cons_val_one, Matrix.cons_val_zero, hFB'] at hv
    simp only [Pi.sub_apply, Pi.zero_apply, fin4CycleA_apply, fin4CycleB_apply] at hv
    norm_num at hv
  have hupd : bcmAndersonUpdate F u η 0.2 = fin4StarFlow := by
    funext a b q
    simp only [bcmAndersonUpdate_apply, bcmAndersonDir_apply, u, hlast1, Fin.sum_univ_one,
      Fin.succ_zero_eq_one, Fin.castSucc_zero, sDiff_apply, yDiff_apply, andersonResidual_apply,
      hFA', hFB', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, η, fin4CycleA_apply,
      fin4CycleB_apply, fin4StarFlow_apply]
    rcases q with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      norm_num
  have hhalf : HasBoundedHalvingDescent F_Euc x1 d 1 := by
    refine ⟨0, Nat.zero_le 1, ?_⟩
    have hstep0 : stepHalve x1 d 0 = assignmentEquivEuclidean fin4StarFlow := by
      rw [stepHalve_zero, ← map_add]
      change assignmentEquivEuclidean (bcmAndersonUpdate F u η 0.2) =
        assignmentEquivEuclidean fin4StarFlow; rw [hupd]
    have hFstar : F fin4StarFlow = fin4StarFlow := fin4_bpr_sue_equilibrium_witness.2.2.2.2.1
    have hres_star : andersonResidual F_Euc (stepHalve x1 d 0) = 0 := by
      rw [hstep0, andersonResidual_apply]
      change assignmentEquivEuclidean (F (assignmentEquivEuclidean.symm
        (assignmentEquivEuclidean fin4StarFlow))) - assignmentEquivEuclidean fin4StarFlow = 0
      rw [LinearEquiv.symm_apply_apply, hFstar, sub_self]
    have hx1_ne : andersonResidual F_Euc x1 ≠ 0 := fun h0 ↦ by
      have hv := congrArg (fun v : EuclideanSpace ℝ (LinkIndex Fin4DetourHom) ↦
        v ⟨0, 1, fin4E01⟩) h0
      simp only [andersonResidual_apply, F_Euc, x1, PiLp.sub_apply, assignmentEquivEuclidean_apply,
        LinearEquiv.symm_apply_apply, hFB', fin4CycleA_apply, fin4CycleB_apply,
        PiLp.zero_apply] at hv; norm_num at hv
    rw [hres_star, norm_zero]; exact norm_pos_iff.mpr hx1_ne
  exact ⟨⟨hFA', hFB', hAB, hAstar, hBstar⟩, hli,
    existsUnique_isAndersonDiffMinimizer_assignment_of_linearIndependent e hli,
    (isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e η).mpr hmin, hmin, hnot0,
    bcmAndersonUpdate_eq_andersonStep F u η 0.2, hupd,
    by rw [hupd]; exact fin4_bpr_sue_equilibrium_witness.2.1, hhalf,
    norm_andersonResidual_safeguardedStep_lt hhalf⟩

end AlgorithmsSUEAndAnderson

/-! ### Relative-cost tail share (`Appendix B.1`) and zero free-flow collapse (`Footnote 4`) -/

section TailShareAndFootnote4

/-- Two-tier relative-cost tail-share witness on `Fin4DetourHom` (`γ = 0.6`, `τ = 1.6`,
`θ₁ = θ₂ = 0.2`) at BPR equilibrium link costs `t = fin4BprCost fin4StarFlow`: active tiers
`R = 1` and `R = 5 / 4` give `0 < tailShare ... 1 < 1`, strict drop across `5 / 4`, and
`tailShare ... r = 0` for all `r ≥ 1.6`. -/
theorem fin4_twoTier_tailShare_witness :
    let t := fin4BprCost fin4StarFlow
    let costFnFixed : TauCeti.Assignment Fin4DetourHom ℝ → TauCeti.Assignment Fin4DetourHom ℝ :=
      fun _ ↦ t
    let hTier := inducedPathFlow 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand costFnFixed 0
    IsPathSUE 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand costFnFixed hTier ∧
      IsLinkSUE 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand costFnFixed
        (TauCeti.totalArcFlow (TauCeti.pathFlowToArc hTier)) ∧
      (relativeCost t fin4PathUpper = 1 ∧ relativeCost t fin4PathLower = 1 ∧
        relativeCost t fin4PathDetour = 5 / 4 ∧ relativeCost t fin4PathDirect = 43 / 26) ∧
      tailShare fin4Origin fin4Dest fin4Demand t hTier 1 =
        choiceProb 0.2 0.2 1.6 0.6 t fin4PathDetour ∧
      0 < tailShare fin4Origin fin4Dest fin4Demand t hTier 1 ∧
      tailShare fin4Origin fin4Dest fin4Demand t hTier 1 < 1 ∧
      tailShare fin4Origin fin4Dest fin4Demand t hTier (5 / 4) = 0 ∧
      tailShare fin4Origin fin4Dest fin4Demand t hTier (5 / 4) <
        tailShare fin4Origin fin4Dest fin4Demand t hTier 1 ∧
      ∀ rho : ℝ, 1.6 ≤ rho → tailShare fin4Origin fin4Dest fin4Demand t hTier rho = 0 := by
  classical
  intro t costFnFixed hTier
  obtain ⟨ht, hpos, hd03, hcost, hdet⟩ := fin4_star_bundle
  have hsue : IsPathSUE 0.2 0.2 1.6 0.6 fin4Origin fin4Dest fin4Demand costFnFixed hTier := by
    rw [isPathSUE_iff]; funext w k; rw [pathUpdate_apply]; rfl
  have hR_up : relativeCost t fin4PathUpper = 1 := by
    rw [relativeCost_def, hcost.1, hd03]; norm_num
  have hR_lo : relativeCost t fin4PathLower = 1 := by
    rw [relativeCost_def, hcost.2.1, hd03]; norm_num
  have hR_det : relativeCost t fin4PathDetour = 5 / 4 := by
    rw [relativeCost_def, hcost.2.2.1, hd03]; norm_num
  have hR_dir : relativeCost t fin4PathDirect = 43 / 26 := by
    rw [relativeCost_def, hcost.2.2.2, hd03]; norm_num
  have htot : 0 < totalWeight 0.2 0.2 1.6 0.6 t 0 3 :=
    totalWeight_pos_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpos
      (by decide) ⟨fin4PathUpper.1⟩
  have hdir_p0 : choiceProb 0.2 0.2 1.6 0.6 t fin4PathDirect = 0 := by
    rw [choiceProb_def, (pathWeight_eq_zero_iff (by norm_num) (by norm_num) 1.6 0.6 t
      fin4PathDirect).mpr (Or.inl (by rw [hcost.2.2.2, hd03]; norm_num)), zero_div]
  have hup_pos : 0 < choiceProb 0.2 0.2 1.6 0.6 t fin4PathUpper :=
    (choiceProb_pos_iff htot fin4PathUpper).mpr
      ((pathWeight_pos_iff (by norm_num) (by norm_num) 1.6 0.6 t fin4PathUpper).mpr
        ⟨by rw [hcost.1, hd03]; norm_num, by rw [hdet.1]; norm_num⟩)
  have hdet_pos : 0 < choiceProb 0.2 0.2 1.6 0.6 t fin4PathDetour :=
    (choiceProb_pos_iff htot fin4PathDetour).mpr
      ((pathWeight_pos_iff (by norm_num) (by norm_num) 1.6 0.6 t fin4PathDetour).mpr
        ⟨by rw [hcost.2.2.1, hd03]; norm_num, by rw [hdet.2.2]; norm_num⟩)
  have hts1 : tailShare fin4Origin fin4Dest fin4Demand t hTier 1 =
      choiceProb 0.2 0.2 1.6 0.6 t fin4PathDetour := by
    rw [tailShare_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hsum1 :
        (∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom (fin4Origin 0) (fin4Dest 0),
          if 1 < relativeCost t k then hTier 0 k else 0) =
        ∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom 0 3,
          if 1 < relativeCost t k then
            fin4Demand 0 * choiceProb 0.2 0.2 1.6 0.6 t k else 0 := by
      have hTier_eq : ∀ k : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0),
          hTier 0 k = fin4Demand 0 * choiceProb 0.2 0.2 1.6 0.6 t k := fun k ↦ by
        dsimp only [hTier]; rw [inducedPathFlow_apply]
      simp_rw [hTier_eq]
      simp only [fin4Origin_apply, fin4Dest_apply]
      rfl
    rw [hsum1, fin4_sum_paths, hR_dir, hR_up, hR_lo, hR_det]
    simp only [show (1 : ℝ) < 43 / 26 by norm_num, show ¬ ((1 : ℝ) < 1) by norm_num,
      show (1 : ℝ) < 5 / 4 by norm_num, ↓reduceIte, hdir_p0, fin4Demand_apply,
      mul_zero, add_zero, zero_add]
    ring
  have hsum_p := sum_choiceProb_eq_one htot
  rw [fin4_sum_paths, hdir_p0, zero_add] at hsum_p
  have hlo_nn := choiceProb_nonneg 0.2 0.2 1.6 0.6 t fin4PathLower
  have hts54 : tailShare fin4Origin fin4Dest fin4Demand t hTier (5 / 4) = 0 := by
    rw [tailShare_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hsum54 :
        (∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom (fin4Origin 0) (fin4Dest 0),
          if 5 / 4 < relativeCost t k then hTier 0 k else 0) =
        ∑ k ∈ TauCeti.simplePathFinset Fin4DetourHom 0 3,
          if 5 / 4 < relativeCost t k then
            fin4Demand 0 * choiceProb 0.2 0.2 1.6 0.6 t k else 0 := by
      have hTier_eq : ∀ k : TauCeti.SimplePath Fin4DetourHom (fin4Origin 0) (fin4Dest 0),
          hTier 0 k = fin4Demand 0 * choiceProb 0.2 0.2 1.6 0.6 t k := fun k ↦ by
        dsimp only [hTier]; rw [inducedPathFlow_apply]
      simp_rw [hTier_eq]
      simp only [fin4Origin_apply, fin4Dest_apply]
      rfl
    rw [hsum54, fin4_sum_paths, hR_dir, hR_up, hR_lo, hR_det]
    simp only [show (5 / 4 : ℝ) < 43 / 26 by norm_num, show ¬ ((5 / 4 : ℝ) < 1) by norm_num,
      show ¬ ((5 / 4 : ℝ) < 5 / 4) by norm_num, ↓reduceIte, hdir_p0, fin4Demand_apply,
      mul_zero, add_zero, zero_div]
  exact ⟨hsue, hsue.isLinkSUE_totalArcFlow, ⟨hR_up, hR_lo, hR_det, hR_dir⟩, hts1,
    by rw [hts1]; exact hdet_pos, by rw [hts1]; linarith, hts54,
    by rw [hts54, hts1]; exact hdet_pos, fun rho hrho ↦ by
      have hteq : costFnFixed (TauCeti.totalArcFlow (TauCeti.pathFlowToArc hTier)) = t := rfl
      simpa [hteq] using hsue.tailShare_eq_zero_of_ge_tau (by norm_num) (by norm_num) hrho
        fin4Demand (by simpa [hteq] using ht)⟩

/-- Whenever `shortestPathCost t u v = 0`, Lean's totalized division `x / 0 = 0` collapses
`detourRatio t q` to `0` for every walk `q` from `u` to `v`. -/
theorem detourRatio_eq_zero_of_shortestPathCost_eq_zero {V : Type*} {Q : V → V → Type*}
    {t : TauCeti.Assignment Q ℝ} {u v : V} (hd : TauCeti.shortestPathCost t u v = 0)
    (q : TauCeti.ArrowWalk Q u v) : detourRatio t q = 0 := by
  rw [detourRatio_def, hd]; dsimp only; rw [div_zero]

/-- Appendix B.2 Footnote 4 (`bcmldt.tex`, line 288): if a finite network with nonnegative link
costs `0 ≤ t` has a zero-cost arrow `e : Q u v`, then `shortestPathCost t u v = 0` and
`detourRatio t q = 0` collapses for every walk `q` from `u` to `v`. -/
theorem shortestPathCost_eq_zero_of_zero_arrow {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ u v, Finite (Q u v)] {t : TauCeti.Assignment Q ℝ} (ht : 0 ≤ t)
    {u v : V} (e : Q u v) (he : t e = 0) :
    TauCeti.shortestPathCost t u v = 0 ∧
      ∀ q : TauCeti.ArrowWalk Q u v, detourRatio t q = 0 := by
  have hd : TauCeti.shortestPathCost t u v = 0 :=
    le_antisymm ((TauCeti.shortestPathCost_le_arrow ht e).trans_eq he)
      (TauCeti.shortestPathCost_nonneg ht u v)
  exact ⟨hd, fun q ↦ detourRatio_eq_zero_of_shortestPathCost_eq_zero hd q⟩

/-- BPR link cost operator on `Fin4DetourHom` matching Chicago Sketch's zero free-flow link hazard
(`t₀ = 0, lenFt = 0` on `0 → 1` and `1 → 2`, positive `t₀ = 1` elsewhere). -/
noncomputable def fin4BprCostZeroLink (x : TauCeti.Assignment Fin4DetourHom ℝ) :
    TauCeti.Assignment Fin4DetourHom ℝ :=
  fun u v e ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then bprLinkCost 0 1 0.15 4 0 (x e)
    else bprLinkCost 1 1 0.15 4 1000 (x e)

theorem fin4BprCostZeroLink_def (x : TauCeti.Assignment Fin4DetourHom ℝ) :
    fin4BprCostZeroLink x = fun u v e ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then bprLinkCost 0 1 0.15 4 0 (x e)
      else bprLinkCost 1 1 0.15 4 1000 (x e) := rfl

@[simp, grind =]
theorem fin4BprCostZeroLink_apply (x : TauCeti.Assignment Fin4DetourHom ℝ) {u v : Fin 4}
    (e : Fin4DetourHom u v) :
    fin4BprCostZeroLink x e =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then bprLinkCost 0 1 0.15 4 0 (x e)
      else bprLinkCost 1 1 0.15 4 1000 (x e) := rfl

/-- Concrete Footnote 4 sharpness witness on `Fin4DetourHom`: zero free-flow links `0 → 1`,
`1 → 2` force `shortestPathCost t0 0 2 = 0` for `0 ≠ 2` and collapse `detourRatio t0` on `0 → 2`
despite `walkCost > 0`, whereas positive `fin4BprCost` keeps `0 < shortestPathCost` and
`0 < detourRatio`. -/
theorem fin4_zeroFreeFlow_footnote4_witness :
    let t0 := fin4BprCostZeroLink 0
    let tPos := fin4BprCost fin4StarFlow
    let qDirect02 : TauCeti.ArrowWalk Fin4DetourHom 0 2 := (TauCeti.ArrowWalk.nil 0).cons fin4E02
    let qDetour02 : TauCeti.ArrowWalk Fin4DetourHom 0 2 :=
      ((TauCeti.ArrowWalk.nil 0).cons fin4E01).cons fin4E12
    0 ≤ t0 ∧ (0 : Fin 4) ≠ 2 ∧ TauCeti.shortestPathCost t0 0 2 = 0 ∧
      0 < TauCeti.walkCost t0 qDirect02 ∧ detourRatio t0 qDirect02 = 0 ∧
      0 < TauCeti.shortestPathCost tPos 0 2 ∧ 0 < detourRatio tPos qDetour02 := by
  intro t0 tPos qDirect02 qDetour02
  have ht0 : 0 ≤ t0 := fun u v e ↦ by
    dsimp only [t0]
    rw [fin4BprCostZeroLink_apply]; split_ifs
    · exact bprLinkCost_nonneg le_rfl zero_le_one (by norm_num) le_rfl le_rfl
    · exact bprLinkCost_nonneg zero_le_one zero_le_one (by norm_num) (by norm_num) le_rfl
  have h04 : (4 : ℝ) ≠ 0 := by norm_num
  have he01 : t0 fin4E01 = 0 := by
    dsimp only [t0]
    rw [fin4BprCostZeroLink_apply, ite_eq_left_iff.mpr (by decide)]
    change bprLinkCost 0 1 0.15 4 0 0 = 0
    rw [bprLinkCost_eval_zero _ _ _ _ _ h04]; norm_num
  have he12 : t0 fin4E12 = 0 := by
    dsimp only [t0]
    rw [fin4BprCostZeroLink_apply, ite_eq_left_iff.mpr (by decide)]
    change bprLinkCost 0 1 0.15 4 0 0 = 0
    rw [bprLinkCost_eval_zero _ _ _ _ _ h04]; norm_num
  have he02 : t0 fin4E02 = 1.15 := by
    dsimp only [t0]
    rw [fin4BprCostZeroLink_apply, ite_eq_right_iff.mpr (by decide)]
    change bprLinkCost 1 1 0.15 4 1000 0 = 1.15
    rw [bprLinkCost_eval_zero _ _ _ _ _ h04]; norm_num
  have hcost_012 : TauCeti.walkCost t0 qDetour02 = 0 := by
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, he01, he12,
      zero_add]
  have hd02_zero : TauCeti.shortestPathCost t0 0 2 = 0 :=
    le_antisymm
      ((TauCeti.shortestPathCost_le_walkCost ht0 (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
        (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow ht0 e) qDetour02).trans_eq hcost_012)
      (TauCeti.shortestPathCost_nonneg ht0 0 2)
  have hvals : tPos fin4E01 = 1.3 ∧ tPos fin4E02 = 1.3 ∧ tPos fin4E12 = 0.65 ∧
      tPos fin4E13 = 1.3 ∧ tPos fin4E23 = 1.3 ∧ tPos fin4E03 = 4.3 := fin4BprCost_star_eval
  exact ⟨ht0, by decide, hd02_zero,
    by rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, he02]; norm_num,
    detourRatio_eq_zero_of_shortestPathCost_eq_zero hd02_zero qDirect02,
    by rw [fin4_shortestPathCost_star_eq.2.1]; norm_num,
    by rw [detourRatio_def, fin4_shortestPathCost_star_eq.2.1]; dsimp only
       rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add,
         hvals.1, hvals.2.2.1]; norm_num⟩

end TailShareAndFootnote4

end Papers.arxiv_2610_29151
