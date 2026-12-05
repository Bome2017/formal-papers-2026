module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.Algorithm1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Correctness of Algorithm 1 (Lemma 2) and Restricted-Candidate Meta-Theorem

This module proves soundness and completeness of Algorithm 1 (`algComputeOptM`) from Section 3 of
Pawlowski and Froese (arXiv:2604.24237), yielding both the restricted-candidate meta-theorem used
in Sections 4 and 6 (`algComputeOptM_correct_of_subset`) and Lemma 2 (`algComputeOptM_correct`,
`lem:DP-correct`), together with the concrete counterexample for the literal Line 625 `k`-reset
placement (`algComputeOpt_literal_line625_counterexample`).

## Main results

* `algComputeOptM_sound_and_complete`: soundness and completeness invariant on the `OPT` table.
* `algComputeOptM_correct_of_subset`: running Algorithm 1 on any subset `exposedList ⊆ ℰ_ℐ`
  covering the non-empty exposed parts of some optimal ordering returns `opt(ℐ)`.
* `algComputeOptM_correct` (Lemma 2, `lem:DP-correct`): Algorithm 1 computes `opt(ℐ_C)` for every
  covered interval `C ∈ 𝒞*_ℐ` when given `ℰ_ℐ`.
* `algComputeOpt_literal_line625_counterexample`: concrete 2-interval instance witnessing why
  `k ← |ℐ_C| - 1` must be initialized per `E` (`main.tex:654`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-- Soundness and completeness invariant for Algorithm 1 (`algComputeOptM`). -/
theorem algComputeOptM_sound_and_complete {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount)
    (exposedList : List (List (ℕ × ℕ)))
    (hexp_valid : ∀ runs ∈ exposedList, IsValidCompressedRuns ci.pts.size runs)
    (hexp_sub : ∀ runs ∈ exposedList, setOfRuns ci.pts runs ∈ exposedParts ℐ)
    (f : ℝ → ℝ) :
    let tbl := (algComputeOptM ci.pts ci.intervals coveredList isCovered containedCount
      exposedList f).ret
    (∀ l r : ℕ, (hlr : l < r) → (hr : r < ci.pts.size) →
      ∀ v : ℝ, gridTableGet tbl ci.pts.size l r none = some v →
        optCost f (induced ℐ (hpre.toGrid.intervalOfIdx l r hlr hr).toSet) ≤ v) ∧
    (∀ l r : ℕ, (hlr : l < r) → (hr : r < ci.pts.size) →
      (l, r) ∈ coveredList →
      ∀ σ : Ordering (induced ℐ (hpre.toGrid.intervalOfIdx l r hlr hr).toSet),
        (∀ k, (exposedPart σ k).Nonempty →
          ∃ runs ∈ exposedList, setOfRuns ci.pts runs = exposedPart σ k) →
        ∃ v : ℝ, gridTableGet tbl ci.pts.size l r none = some v ∧ v ≤ seqCost f σ) := by
  classical
  set m := ci.pts.size
  let Sound (tbl : Array (Option ℝ)) : Prop :=
    tbl.size = m * m ∧
    ∀ l r : ℕ, (hlr : l < r) → (hr : r < m) →
      ∀ v : ℝ, gridTableGet tbl m l r none = some v →
        optCost f (induced ℐ (hpre.toGrid.intervalOfIdx l r hlr hr).toSet) ≤ v
  let CompleteOn (done : List (ℕ × ℕ)) (tbl : Array (Option ℝ)) : Prop :=
    ∀ l r : ℕ, (hlr : l < r) → (hr : r < m) → (l, r) ∈ done →
      ∀ σ : Ordering (induced ℐ (hpre.toGrid.intervalOfIdx l r hlr hr).toSet),
        (∀ k, (exposedPart σ k).Nonempty →
          ∃ runs ∈ exposedList, setOfRuns ci.pts runs = exposedPart σ k) →
        ∃ v : ℝ, gridTableGet tbl m l r none = some v ∧ v ≤ seqCost f σ
  have hStep : ∀ (done : List (ℕ × ℕ)) (tbl : Array (Option ℝ)) (l r : ℕ)
      (hlr : l < r) (hr : r < m),
      Sound tbl → CompleteOn done tbl →
      IsCoveredInterval ℐ (hpre.toGrid.intervalOfIdx l r hlr hr) →
      (∀ q : ℕ × ℕ, q ∈ coveredList →
        (l ≤ q.1 ∧ q.2 ≤ r ∧ (l < q.1 ∨ q.2 < r)) → q ∈ done) →
      (l, r) ∉ done →
      let val := (algForExposedM ci.pts ci.intervals isCovered containedCount tbl f l r
        exposedList none).ret
      let tbl' := gridTableSet tbl m l r val
      Sound tbl' ∧ CompleteOn ((l, r) :: done) tbl' := by
    intro done tbl l r hlr hr hS hComp hCcov hproper_done hnotdone
    set C := hpre.toGrid.intervalOfIdx l r hlr hr
    set val := (algForExposedM ci.pts ci.intervals isCovered containedCount tbl f l r
      exposedList none).ret
    set tbl' := gridTableSet tbl m l r val
    have hCcov_area : C.toSet ∈ coveredAreas ℐ :=
      mem_coveredAreas.mpr (isCoveredInterval_iff.mp hCcov)
    have hval_sound : ∀ v : ℝ, val = some v → optCost f (induced ℐ C.toSet) ≤ v := by
      intro v hv
      rcases (algForExposedM_spec ci.pts ci.intervals isCovered containedCount tbl f l r
        exposedList none).1 v hv with hbot | ⟨runs, hruns, heval⟩
      · exact absurd hbot (by simp)
      · have hvalid := hexp_valid runs hruns
        have hE_exp := hexp_sub runs hruns
        cases runs with
        | nil => exact absurd rfl (isValidCompressedRuns_iff.mp hvalid).1
        | cons q0 rest =>
          rcases q0 with ⟨s0, t0⟩
          set E := setOfRuns ci.pts ((s0, t0) :: rest)
          rw [algEvalCandidateM_eq] at heval
          simp only [TimeM.ret_bind, runsSpanM_ret_cons] at heval
          set tLast := (((s0, t0) :: rest).getLast (List.cons_ne_nil _ _)).2
          by_cases hcont : (existsContainingIntervalM ci.intervals l r s0 tLast).ret = true
          · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
              at heval
            obtain ⟨cI, hcI, hI1, hI2, hI3, hI4⟩ :=
              (existsContainingIntervalM_ret ci.intervals l r s0 tLast).mp hcont
            have hv' := isValidCompressedRuns_iff.mp hvalid
            have hrun_span : ∀ q ∈ (s0, t0) :: rest, s0 ≤ q.1 ∧ q.2 ≤ tLast := by
              intro q hq
              constructor
              · rcases List.mem_cons.mp hq with rfl | hqr
                · exact le_refl _
                · have h1 := (List.pairwise_cons.mp hv'.2.1).1 q hqr
                  have h2 := (hv'.2.2 (s0, t0) List.mem_cons_self).1
                  omega
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
                have hlast_eq : tLast =
                    (((s0, t0) :: rest)[((s0, t0) :: rest).length - 1]'(by simp)).2 := by
                  simp [tLast, List.getLast_eq_getElem]
                rw [hlast_eq]
                by_cases hlt : i < ((s0, t0) :: rest).length - 1
                · have hrel := (List.pairwise_iff_getElem.mp hv'.2.1) i
                    (((s0, t0) :: rest).length - 1) hi (by simp) hlt
                  have hbd_last := (hv'.2.2
                    (((s0, t0) :: rest)[((s0, t0) :: rest).length - 1]'(by simp))
                    (List.getElem_mem (by simp))).1
                  omega
                · have heqi : i = ((s0, t0) :: rest).length - 1 := by omega
                  simp [heqi]
            have hin : ∀ q ∈ (s0, t0) :: rest, l ≤ q.1 ∧ q.2 ≤ r := fun q hq =>
              ⟨le_trans hI1 (le_trans hI2 (hrun_span q hq).1),
               le_trans (hrun_span q hq).2 (le_trans hI3 hI4)⟩
            set I0 := hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt (hpre.intervals_inBounds cI hcI)
            have hE_sub_I : E ⊆ I0.toSet := by
              intro x hx
              obtain ⟨q, hq, hxq⟩ := mem_setOfRuns.mp hx
              have hqbd := hv'.2.2 q hq
              rw [array_getD_eq_getElem ci.pts (lt_trans hqbd.1 hqbd.2),
                array_getD_eq_getElem ci.pts hqbd.2] at hxq
              have hq1 : cI.l ≤ q.1 := le_trans hI2 (hrun_span q hq).1
              have hq2 : q.2 ≤ cI.r := le_trans (hrun_span q hq).2 hI3
              exact ⟨le_trans (hpre.toGrid.getElem_le_getElem
                  (lt_trans cI.lt (hpre.intervals_inBounds cI hcI)) (lt_trans hqbd.1 hqbd.2) hq1)
                  hxq.1,
                lt_of_lt_of_le hxq.2 (hpre.toGrid.getElem_le_getElem hqbd.2
                  (hpre.intervals_inBounds cI hcI) hq2)⟩
            have hI_in_ℐC : I0 ∈ induced ℐ C.toSet := by
              refine mem_induced.mpr ⟨(hpre.intervals_mem_iff I0).mpr
                ⟨cI, hcI, hpre.intervals_inBounds cI hcI, rfl, rfl⟩, ?_⟩
              rw [RealInterval.toSet_subset_iff]
              exact ⟨hpre.toGrid.getElem_le_getElem (lt_trans hlr hr)
                  (lt_trans cI.lt (hpre.intervals_inBounds cI hcI)) hI1,
                hpre.toGrid.getElem_le_getElem (hpre.intervals_inBounds cI hcI) hr hI4⟩
            obtain ⟨hcomps_bd, hdecomp⟩ := compDiff_decomp hpre hlr hr hvalid hin
            set comps := (compDiffM l r ((s0, t0) :: rest)).ret
            cases hinner : (algInnerComponentsM ci.pts.size isCovered containedCount tbl comps
                (gridTableGet containedCount ci.pts.size l r 0 - 1)
                (f (compLengthM ci.pts ((s0, t0) :: rest)).ret)).ret with
            | none => simp [hinner] at heval
            | some res =>
              rw [hinner] at heval
              simp only [TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq] at heval
              obtain ⟨hall, hk_eq, hω_eq⟩ := (algInnerComponentsM_spec m isCovered containedCount
                tbl comps (gridTableGet containedCount m l r 0 - 1)
                (f (compLengthM ci.pts ((s0, t0) :: rest)).ret)).1 res hinner
              set compInts : List RealInterval := comps.pmap
                (fun q (hq : q.1 < q.2 ∧ q.2 < m) => hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
                (fun q hq => ⟨(hcomps_bd q hq).2.1, lt_of_le_of_lt (hcomps_bd q hq).2.2 hr⟩)
              have hCE_cov_ℐC : C.toSet \ E ∈ coveredAreas (induced ℐ C.toSet) := by
                have hcov_comp : ∀ D ∈ compInts, D.toSet ∈ coveredAreas (induced ℐ C.toSet) := by
                  intro D hD
                  obtain ⟨q, hq, rfl⟩ := List.mem_pmap.mp hD
                  have hqbd := hcomps_bd q hq
                  have hcovq := (hpre.isCovered_spec q.1 q.2 hqbd.2.1
                    (lt_of_le_of_lt hqbd.2.2 hr)).mp (hall q hq).1
                  obtain ⟨ℐq, hℐq_sub, hℐq_cov⟩ := isCoveredInterval_iff.mp hcovq
                  refine mem_coveredAreas.mpr ⟨ℐq, ?_, hℐq_cov⟩
                  intro J hJ
                  refine mem_induced.mpr ⟨hℐq_sub hJ, ?_⟩
                  intro x hx
                  have hxD : x ∈ (hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.2.1
                      (lt_of_le_of_lt hqbd.2.2 hr)).toSet :=
                    hℐq_cov ▸ mem_coveredArea.mpr ⟨J, hJ, hx⟩
                  exact (hdecomp.mem_iff.mpr ⟨_, hD, hxD⟩).1
                choose S hS_sub hS_cov using fun D (hD : D ∈ compInts) =>
                  mem_coveredAreas.mp (hcov_comp D hD)
                refine mem_coveredAreas.mpr ⟨compInts.attach.toFinset.biUnion
                  (fun D => S D.1 D.2), ?_, ?_⟩
                · rw [Finset.biUnion_subset]
                  intro D _; exact hS_sub D.1 D.2
                · ext x
                  rw [mem_coveredArea, hdecomp.mem_iff]
                  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_attach, true_and,
                    Subtype.exists]
                  constructor
                  · rintro ⟨J, ⟨D, hD, hJS⟩, hxJ⟩
                    exact ⟨D, hD, hS_cov D hD ▸ mem_coveredArea.mpr ⟨J, hJS, hxJ⟩⟩
                  · rintro ⟨D, hD, hxD⟩
                    rw [← hS_cov D hD, mem_coveredArea] at hxD
                    obtain ⟨J, hJS, hxJ⟩ := hxD
                    exact ⟨J, ⟨D, hD, hJS⟩, hxJ⟩
              have hE_in_ℐC : E ∈ exposedParts (induced ℐ C.toSet) := by
                have hEne : E.Nonempty := (mem_exposedParts.mp hE_exp).1
                obtain ⟨P', hP'_sub, hP'_cov⟩ := mem_coveredAreas.mp hCE_cov_ℐC
                have hI0_not_P' : I0 ∉ P' := by
                  intro hmem
                  obtain ⟨x, hxE⟩ := hEne
                  have hxP' : x ∈ C.toSet \ E :=
                    hP'_cov ▸ mem_coveredArea.mpr ⟨I0, hmem, hE_sub_I hxE⟩
                  exact hxP'.2 hxE
                refine mem_exposedParts_iff.mpr ⟨hEne, I0, hI_in_ℐC, P', hP'_sub, hI0_not_P', ?_⟩
                rw [hP'_cov]
                ext x
                simp only [Set.mem_sdiff]
                constructor
                · rintro ⟨hxI0, hnot⟩
                  by_contra hxnotE
                  exact hnot ⟨(mem_induced.mp hI_in_ℐC).2 hxI0, hxnotE⟩
                · intro hxE
                  exact ⟨hE_sub_I hxE, fun ⟨_, hnot⟩ => hnot hxE⟩
              have hcov_ℐC : coveredArea (induced ℐ C.toSet) = C.toSet :=
                coveredArea_induced_eq_of_mem_coveredAreas hCcov_area
              have hrec := optCost_recursion f (induced ℐ C.toSet) C hcov_ℐC
              have hcand_E : E ∈ recursionCandidates (induced ℐ C.toSet) C :=
                mem_recursionCandidates.mpr ⟨hE_in_ℐC, hCE_cov_ℐC⟩
              have hle_E : optCost f (induced ℐ C.toSet) ≤
                  f (intervalSetLength E) +
                    (((induced ℐ C.toSet).card -
                      (induced (induced ℐ C.toSet) (C.toSet \ E)).card - 1 : ℕ) : ℝ) * f 0 +
                    optCost f (induced (induced ℐ C.toSet) (C.toSet \ E)) := by
                rw [hrec]
                exact Finset.inf'_le _ hcand_E
              have hind_eq : induced (induced ℐ C.toSet) (C.toSet \ E) =
                  induced ℐ (C.toSet \ E) := by
                ext J; simp only [mem_induced]
                exact ⟨fun ⟨⟨hJ, _⟩, hsub⟩ => ⟨hJ, hsub⟩,
                  fun ⟨hJ, hsub⟩ => ⟨⟨hJ, Set.Subset.trans hsub Set.sdiff_subset⟩, hsub⟩⟩
              have hcov_CE : coveredArea (induced ℐ (C.toSet \ E)) = C.toSet \ E :=
                coveredArea_induced_eq_of_mem_coveredAreas
                  (let ⟨P', hP's, hP'c⟩ := mem_coveredAreas.mp hCE_cov_ℐC
                   mem_coveredAreas.mpr ⟨P', Finset.Subset.trans hP's (induced_subset ℐ _), hP'c⟩)
              have hdecomp_CE : IsIntervalDecomposition (coveredArea (induced ℐ (C.toSet \ E)))
                  compInts := by
                rw [hcov_CE]
                exact hdecomp
              obtain ⟨hopt_sum, hcard_sum⟩ := optCost_eq_sum_components f
                (induced ℐ (C.toSet \ E)) hdecomp_CE
              have hind_comp : ∀ D ∈ compInts,
                  induced (induced ℐ (C.toSet \ E)) D.toSet = induced ℐ D.toSet := by
                intro D hD
                ext J; simp only [mem_induced]
                exact ⟨fun ⟨⟨hJ, _⟩, hsub⟩ => ⟨hJ, hsub⟩,
                  fun ⟨hJ, hsub⟩ =>
                    ⟨⟨hJ, fun x hx => hdecomp.mem_iff.mpr ⟨D, hD, hsub hx⟩⟩, hsub⟩⟩
              have hcnt_sum : (comps.map (fun q => gridTableGet containedCount m q.1 q.2 0)).sum =
                  (induced ℐ (C.toSet \ E)).card := by
                rw [hcard_sum]
                congr 1
                refine List.ext_getElem (by simp [compInts]) fun i hi₁ hi₂ => ?_
                have hi : i < comps.length := by simpa using hi₁
                have hqbd := hcomps_bd comps[i] (List.getElem_mem hi)
                simp only [compInts, List.getElem_map, List.getElem_pmap]
                rw [hind_comp _ (List.mem_pmap.mpr ⟨comps[i], List.getElem_mem hi, rfl⟩)]
                exact hpre.containedCount_spec comps[i].1 comps[i].2 hqbd.2.1
                  (lt_of_le_of_lt hqbd.2.2 hr)
              have hopt_le_tbl : optCost f (induced ℐ (C.toSet \ E)) ≤
                  (comps.map (fun q => (gridTableGet tbl m q.1 q.2 none).getD 0)).sum := by
                rw [hopt_sum]
                have hlist_le : ∀ (L1 L2 : List ℝ), L1.length = L2.length →
                    (∀ (i : ℕ) (h1 : i < L1.length) (h2 : i < L2.length), L1[i]'h1 ≤ L2[i]'h2) →
                    L1.sum ≤ L2.sum := by
                  intro L1 L2
                  induction L1 generalizing L2 with
                  | nil => intro h _; cases L2 <;> simp at h ⊢
                  | cons a t1 ih1 =>
                    intro h hle
                    cases L2 with
                    | nil => simp at h
                    | cons b t2 =>
                      simp only [List.sum_cons]
                      exact add_le_add (hle 0 (by simp) (by simp))
                        (ih1 t2 (by simpa using h) fun i h1 h2 =>
                          hle (i + 1) (by simpa using h1) (by simpa using h2))
                refine hlist_le _ _ (by simp [compInts]) fun i h1 h2 => ?_
                have hi : i < comps.length := by simpa using h2
                have hqbd := hcomps_bd comps[i] (List.getElem_mem hi)
                obtain ⟨_, vi, hvi⟩ := hall comps[i] (List.getElem_mem hi)
                simp only [compInts, List.getElem_map, List.getElem_pmap, hvi, Option.getD_some]
                rw [hind_comp _ (List.mem_pmap.mpr ⟨comps[i], List.getElem_mem hi, rfl⟩)]
                exact hS.2 comps[i].1 comps[i].2 hqbd.2.1 (lt_of_le_of_lt hqbd.2.2 hr) vi hvi
              have hcnt_C : gridTableGet containedCount m l r 0 = (induced ℐ C.toSet).card :=
                hpre.containedCount_spec l r hlr hr
              have hk_match : res.1 = (induced ℐ C.toSet).card -
                  (induced ℐ (C.toSet \ E)).card - 1 := by
                rw [hk_eq, hcnt_C, hcnt_sum]
                omega
              have hlen_E : (compLengthM ci.pts ((s0, t0) :: rest)).ret = intervalSetLength E :=
                hpre.compLengthM_ret_eq_intervalSetLength hvalid
              rw [hind_eq] at hle_E
              rw [← heval, hω_eq, hk_match, hlen_E]
              linarith
          · have hf : (existsContainingIntervalM ci.intervals l r s0 tLast).ret = false :=
              Bool.eq_false_iff.mpr hcont
            simp [hf] at heval
    have hS' : Sound tbl' := by
      refine ⟨by rw [gridTableSet_size, hS.1], fun l' r' hl'r' hr' v hv => ?_⟩
      by_cases hpair : (l, r) = (l', r')
      · rcases Prod.mk.inj hpair.symm with ⟨rfl, rfl⟩
        rw [gridTableGet_set_eq hS.1 (lt_trans hlr hr) hr] at hv
        exact hval_sound v hv
      · rw [gridTableGet_set_ne hr hr' hpair] at hv
        exact hS.2 l' r' hl'r' hr' v hv
    have hComp' : CompleteOn ((l, r) :: done) tbl' := by
      intro l' r' hl'r' hr' hmem σ hσ_in
      rcases List.mem_cons.mp hmem with hpair | hdone'
      · rcases Prod.mk.inj hpair.symm with ⟨rfl, rfl⟩
        have hcov_ℐC : coveredArea (induced ℐ C.toSet) = C.toSet :=
          coveredArea_induced_eq_of_mem_coveredAreas hCcov_area
        obtain ⟨k, τ, hcand, hτ_sub, hcost_eq⟩ := ordering_last_exposed_decomp f hcov_ℐC σ
        let E := exposedPart σ k
        have hEne : E.Nonempty := (mem_exposedParts.mp (mem_recursionCandidates.mp hcand).1).1
        obtain ⟨runs, hruns, hruns_eq⟩ := hσ_in k hEne
        have hvalid := hexp_valid runs hruns
        have hv' := isValidCompressedRuns_iff.mp hvalid
        have heval_le : ∃ y : ℝ,
            (algEvalCandidateM ci.pts ci.intervals isCovered containedCount tbl f l r runs).ret =
              some y ∧ y ≤ seqCost f σ := by
          cases runs with
          | nil => exact absurd rfl hv'.1
          | cons q0 rest =>
            rcases q0 with ⟨s0, t0⟩
            set tLast := (((s0, t0) :: rest).getLast (List.cons_ne_nil _ _)).2
            have hI_mem : (σ k : RealInterval) ∈ induced ℐ C.toSet := (σ k).2
            obtain ⟨hI_ℐ, hI_subC⟩ := mem_induced.mp hI_mem
            obtain ⟨cI, hcI, hcIr, hcs, hce⟩ := (hpre.intervals_mem_iff _).mp hI_ℐ
            have hE_sub_I : E ⊆ (σ k : RealInterval).toSet := exposedPart_subset σ k
            have hI_bounds : l ≤ cI.l ∧ cI.r ≤ r := by
              obtain ⟨h1, h2⟩ := (RealInterval.toSet_subset_iff _ C).mp hI_subC
              rw [hcs] at h1; rw [hce] at h2
              have h1' : hpre.toGrid.pts[l]'(lt_trans hlr hr) ≤
                  hpre.toGrid.pts[cI.l]'(lt_trans cI.lt hcIr) := h1
              have h2' : hpre.toGrid.pts[cI.r]'hcIr ≤ hpre.toGrid.pts[r]'hr := h2
              constructor
              · by_contra hlt; push Not at hlt
                exact not_lt.mpr h1'
                  (hpre.toGrid.getElem_lt_getElem (lt_trans cI.lt hcIr) (lt_trans hlr hr) hlt)
              · by_contra hlt; push Not at hlt
                exact not_lt.mpr h2' (hpre.toGrid.getElem_lt_getElem hr hcIr hlt)
            have hrun_in_I : ∀ q ∈ (s0, t0) :: rest, cI.l ≤ q.1 ∧ q.2 ≤ cI.r := by
              intro q hq
              have hqbd := hv'.2.2 q hq
              have hq_sub : (hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.1 hqbd.2).toSet ⊆
                  (σ k : RealInterval).toSet := by
                intro x hx
                apply hE_sub_I
                change x ∈ exposedPart σ k
                rw [← hruns_eq, mem_setOfRuns]
                refine ⟨q, hq, ?_⟩
                rw [array_getD_eq_getElem ci.pts (lt_trans hqbd.1 hqbd.2),
                  array_getD_eq_getElem ci.pts hqbd.2]
                exact hx
              obtain ⟨ha, hb⟩ := (RealInterval.toSet_subset_iff
                (hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.1 hqbd.2) (σ k : RealInterval)).mp hq_sub
              rw [hcs] at ha; rw [hce] at hb
              have ha' : hpre.toGrid.pts[cI.l]'(lt_trans cI.lt hcIr) ≤
                  hpre.toGrid.pts[q.1]'(lt_trans hqbd.1 hqbd.2) := ha
              have hb' : hpre.toGrid.pts[q.2]'hqbd.2 ≤ hpre.toGrid.pts[cI.r]'hcIr := hb
              constructor
              · by_contra hlt; push Not at hlt
                exact not_lt.mpr ha'
                  (hpre.toGrid.getElem_lt_getElem (lt_trans hqbd.1 hqbd.2)
                    (lt_trans cI.lt hcIr) hlt)
              · by_contra hlt; push Not at hlt
                exact not_lt.mpr hb' (hpre.toGrid.getElem_lt_getElem hcIr hqbd.2 hlt)
            have hcont : (existsContainingIntervalM ci.intervals l r s0 tLast).ret = true := by
              rw [existsContainingIntervalM_ret]
              refine ⟨cI, hcI, hI_bounds.1, (hrun_in_I (s0, t0) List.mem_cons_self).1, ?_,
                hI_bounds.2⟩
              exact (hrun_in_I _ (List.getLast_mem (List.cons_ne_nil _ _))).2
            have hin : ∀ q ∈ (s0, t0) :: rest, l ≤ q.1 ∧ q.2 ≤ r := fun q hq =>
              ⟨le_trans hI_bounds.1 (hrun_in_I q hq).1, le_trans (hrun_in_I q hq).2 hI_bounds.2⟩
            obtain ⟨hcomps_bd, hdecomp⟩ := compDiff_decomp hpre hlr hr hvalid hin
            rw [hruns_eq] at hdecomp
            set comps := (compDiffM l r ((s0, t0) :: rest)).ret
            set compInts : List RealInterval := comps.pmap
              (fun q (hq : q.1 < q.2 ∧ q.2 < m) => hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
              (fun q hq => ⟨(hcomps_bd q hq).2.1, lt_of_le_of_lt (hcomps_bd q hq).2.2 hr⟩)
            have hCE_cov_ℐC := (mem_recursionCandidates.mp hcand).2
            have hcov_CE : coveredArea (induced (induced ℐ C.toSet) (C.toSet \ E)) =
                C.toSet \ E :=
              coveredArea_induced_eq_of_mem_coveredAreas hCE_cov_ℐC
            have hdecomp_CE : IsIntervalDecomposition
                (coveredArea (induced (induced ℐ C.toSet) (C.toSet \ E))) compInts := by
              rw [hcov_CE]
              exact hdecomp
            have hcomp_done : ∀ (q : ℕ × ℕ) (hq : q ∈ comps),
                let hqbd := hcomps_bd q hq
                let hqr := lt_of_le_of_lt hqbd.2.2 hr
                let D := hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.2.1 hqr
                gridTableGet isCovered m q.1 q.2 false = true ∧
                ∃ v, gridTableGet tbl m q.1 q.2 none = some v ∧
                  v ≤ ∑ i ∈ Finset.univ.filter (fun i => (τ i : RealInterval).toSet ⊆ D.toSet),
                    f (intervalSetLength (exposedPart τ i)) := by
              intro q hq
              have hqbd := hcomps_bd q hq
              have hqr : q.2 < m := lt_of_le_of_lt hqbd.2.2 hr
              set D := hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.2.1 hqr
              have hD_mem : D ∈ compInts := List.mem_pmap.mpr ⟨q, hq, rfl⟩
              have hD_cov : IsCoveredInterval ℐ D :=
                (component_of_coveredArea_isCoveredInterval
                  (Finset.Subset.trans (induced_subset _ _) (induced_subset ℐ _))
                  hdecomp_CE hD_mem).1
              have hq_isCov : gridTableGet isCovered m q.1 q.2 false = true :=
                (hpre.isCovered_spec q.1 q.2 hqbd.2.1 hqr).mpr hD_cov
              have hq_in_cl : q ∈ coveredList :=
                (hpre.coveredList_mem_iff q).mpr ⟨hqbd.2.1, hqr, hD_cov⟩
              have hq_proper : l < q.1 ∨ q.2 < r := by
                by_contra hnot; push Not at hnot
                have hql : q.1 = l := by omega
                have hqr' : q.2 = r := by omega
                have hD_eq : D.toSet = C.toSet := by
                  have hDC : D = C := RealInterval.ext
                    (by change ci.pts[q.1]'_ = ci.pts[l]'_; simp only [hql]; rfl)
                    (by change ci.pts[q.2]'_ = ci.pts[r]'_; simp only [hqr'])
                  rw [hDC]
                obtain ⟨x, hxE⟩ := hEne
                have hxC : x ∈ C.toSet := (mem_induced.mp hI_mem).2 (hE_sub_I hxE)
                have hx_diff : x ∈ C.toSet \ E := hdecomp.mem_iff.mpr ⟨D, hD_mem, hD_eq ▸ hxC⟩
                exact hx_diff.2 hxE
              have hq_done : q ∈ done := hproper_done q hq_in_cl ⟨hqbd.1, hqbd.2.2, hq_proper⟩
              have hD_sub_CE : induced ℐ D.toSet ⊆
                  induced (induced ℐ C.toSet) (C.toSet \ E) := by
                intro J hJ
                obtain ⟨hJℐ, hJD⟩ := mem_induced.mp hJ
                have hJCE : J.toSet ⊆ C.toSet \ E := fun x hx =>
                  hdecomp.mem_iff.mpr ⟨D, hD_mem, hJD hx⟩
                exact mem_induced.mpr ⟨mem_induced.mpr ⟨hJℐ,
                  Set.Subset.trans hJCE Set.sdiff_subset⟩, hJCE⟩
              let τD : Ordering (induced ℐ D.toSet) := restrictOrdering hD_sub_CE τ
              have hτD_same : ∀ j : Fin (induced ℐ D.toSet).card,
                  ∃ i : Fin (induced (induced ℐ C.toSet) (C.toSet \ E)).card,
                    (τ i : RealInterval) = (τD j : RealInterval) ∧
                    exposedPart τD j = exposedPart τ i := by
                intro j
                obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet hD_sub_CE τ j
                refine ⟨i, hi_eq, ?_⟩
                rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef]
                ext x
                simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_inter]
                constructor
                · rintro ⟨hx, hnot⟩
                  refine ⟨hx, ?_⟩
                  rintro ⟨J, hJbef, hxJ⟩
                  refine hnot ⟨J, ⟨hJbef, ?_⟩, hxJ⟩
                  have hJ_mem := beforeSet_subset τ i hJbef
                  have hJ_CE := (mem_induced.mp hJ_mem).2
                  obtain ⟨D', hD', hJD'⟩ := hdecomp.subset_component hJ_CE
                  have hD'eq : D' = D := by
                    by_contra hne
                    obtain ⟨a, ha, hDa⟩ := List.getElem_of_mem hD'
                    obtain ⟨b, hb, hDb⟩ := List.getElem_of_mem hD_mem
                    have hrel := List.pairwise_iff_getElem.mp hdecomp.pairwise
                    have hxD : x ∈ compInts[b].toSet := hDb.symm ▸ (mem_induced.mp (τD j).2).2 hx
                    have hxD' : x ∈ compInts[a].toSet := hDa.symm ▸ hJD' hxJ
                    rcases lt_trichotomy a b with hlt | rfl | hgt
                    · linarith [hrel a b ha hb hlt, hxD'.2, hxD.1]
                    · exact hne (hDa.symm.trans hDb)
                    · linarith [hrel b a hb ha hgt, hxD.2, hxD'.1]
                  exact mem_induced.mpr ⟨(mem_induced.mp (mem_induced.mp hJ_mem).1).1,
                    hD'eq ▸ hJD'⟩
                · rintro ⟨hx, hnot⟩
                  refine ⟨hx, ?_⟩
                  rintro ⟨J, ⟨hJbef, _⟩, hxJ⟩
                  exact hnot ⟨J, hJbef, hxJ⟩
              have hτD_exp : ∀ j, (exposedPart τD j).Nonempty →
                  ∃ runs' ∈ exposedList, setOfRuns ci.pts runs' = exposedPart τD j := by
                intro j hne_j
                obtain ⟨i, _, hexp⟩ := hτD_same j
                rw [hexp] at hne_j ⊢
                obtain ⟨i', hi'⟩ := hτ_sub i hne_j
                rw [hi'] at hne_j ⊢
                exact hσ_in i' hne_j
              obtain ⟨v, hv_eq, hv_le⟩ := hComp q.1 q.2 hqbd.2.1 hqr hq_done τD hτD_exp
              have hcost_D : seqCost f τD =
                  ∑ i ∈ Finset.univ.filter (fun i => (τ i : RealInterval).toSet ⊆ D.toSet),
                    f (intervalSetLength (exposedPart τ i)) := by
                rw [seqCost_eq]
                refine Finset.sum_bij (fun j _ => τ.symm ⟨(τD j : RealInterval),
                    hD_sub_CE (τD j).2⟩) ?_ ?_ ?_ ?_
                · intro j _
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa using (mem_induced.mp (τD j).2).2⟩
                · intro a _ b _ heq
                  have h1 := congrArg (fun x => (τ x : RealInterval)) heq
                  simp only [Equiv.apply_symm_apply] at h1
                  exact τD.injective (Subtype.ext h1)
                · intro i hi
                  have hmemD : (τ i : RealInterval) ∈ induced ℐ D.toSet :=
                    mem_induced.mpr ⟨(mem_induced.mp (mem_induced.mp (τ i).2).1).1,
                      (Finset.mem_filter.mp hi).2⟩
                  refine ⟨τD.symm ⟨_, hmemD⟩, Finset.mem_univ _, ?_⟩
                  apply τ.injective; apply Subtype.ext; simp
                · intro j _
                  obtain ⟨i, hi_eq, hexp⟩ := hτD_same j
                  have hsymm : τ.symm ⟨(τD j : RealInterval), hD_sub_CE (τD j).2⟩ = i := by
                    apply τ.injective; apply Subtype.ext; simpa using hi_eq.symm
                  rw [hsymm, hexp]
              exact ⟨hq_isCov, v, hv_eq, hcost_D ▸ hv_le⟩
            have hsum_τ_le : (comps.map (fun q => (gridTableGet tbl m q.1 q.2 none).getD 0)).sum ≤
                seqCost f τ := by
              have hpart_τ : ∀ (L : List (ℕ × ℕ)) (hL_sub : ∀ q ∈ L, q ∈ comps)
                  (hL_nd : L.Nodup),
                  (L.map (fun q => (gridTableGet tbl m q.1 q.2 none).getD 0)).sum ≤
                    ∑ i ∈ Finset.univ.filter (fun i =>
                      ∃ q ∈ L, (τ i : RealInterval).toSet ⊆
                        Set.Ico (ci.pts.getD q.1 0) (ci.pts.getD q.2 0)),
                      f (intervalSetLength (exposedPart τ i)) := by
                intro L
                induction L with
                | nil => intro _ _; simp
                | cons q rest' ih =>
                  intro hL_sub hL_nd
                  have hq := hL_sub q List.mem_cons_self
                  have hqbd := hcomps_bd q hq
                  have hqr := lt_of_le_of_lt hqbd.2.2 hr
                  obtain ⟨_, v, hv_eq, hv_le⟩ := hcomp_done q hq
                  set D := hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.2.1 hqr
                  have hD_set : D.toSet = Set.Ico (ci.pts.getD q.1 0) (ci.pts.getD q.2 0) := by
                    rw [array_getD_eq_getElem ci.pts (lt_trans hqbd.2.1 hqr),
                      array_getD_eq_getElem ci.pts hqr]; rfl
                  have hD_mem : D ∈ compInts := List.mem_pmap.mpr ⟨q, hq, rfl⟩
                  have hdisj_f : Disjoint
                      (Finset.univ.filter fun i => (τ i : RealInterval).toSet ⊆
                        Set.Ico (ci.pts.getD q.1 0) (ci.pts.getD q.2 0))
                      (Finset.univ.filter fun i => ∃ q' ∈ rest', (τ i : RealInterval).toSet ⊆
                        Set.Ico (ci.pts.getD q'.1 0) (ci.pts.getD q'.2 0)) := by
                    rw [Finset.disjoint_left]
                    intro i hi1 hi2
                    have hsubD := hD_set ▸ (Finset.mem_filter.mp hi1).2
                    obtain ⟨q', hq'r, hsubD'⟩ := (Finset.mem_filter.mp hi2).2
                    have hq'ne : q ≠ q' := fun heq => (List.nodup_cons.mp hL_nd).1 (heq ▸ hq'r)
                    have hq' := hL_sub q' (List.mem_cons_of_mem _ hq'r)
                    have hq'bd := hcomps_bd q' hq'
                    have hq'r_lt := lt_of_le_of_lt hq'bd.2.2 hr
                    set D' := hpre.toGrid.intervalOfIdx q'.1 q'.2 hq'bd.2.1 hq'r_lt
                    have hD'_set : D'.toSet =
                        Set.Ico (ci.pts.getD q'.1 0) (ci.pts.getD q'.2 0) := by
                      rw [array_getD_eq_getElem ci.pts (lt_trans hq'bd.2.1 hq'r_lt),
                        array_getD_eq_getElem ci.pts hq'r_lt]; rfl
                    have hsubD'' : (τ i : RealInterval).toSet ⊆ D'.toSet := hD'_set ▸ hsubD'
                    have hD'_mem : D' ∈ compInts := List.mem_pmap.mpr ⟨q', hq', rfl⟩
                    obtain ⟨a, ha, hDa⟩ := List.getElem_of_mem hD_mem
                    obtain ⟨b, hb, hDb⟩ := List.getElem_of_mem hD'_mem
                    have hab : a ≠ b := by
                      intro heq; subst heq
                      have hdeq : D = D' := hDa.symm.trans hDb
                      have h1 := congrArg RealInterval.startPt hdeq
                      have h2 := congrArg RealInterval.endPt hdeq
                      simp only [D, D'] at h1 h2
                      have hl_eq := hpre.toGrid.getElem_inj (lt_trans hqbd.2.1 hqr)
                        (lt_trans hq'bd.2.1 hq'r_lt) h1
                      have hr_eq := hpre.toGrid.getElem_inj hqr hq'r_lt h2
                      exact hq'ne (Prod.ext hl_eq hr_eq)
                    have hrel := List.pairwise_iff_getElem.mp hdecomp.pairwise
                    have hsD := hsubD (τ i : RealInterval).startPt_mem
                    have hsD' := hsubD'' (τ i : RealInterval).startPt_mem
                    rw [← hDa] at hsD; rw [← hDb] at hsD'
                    rcases lt_or_gt_of_ne hab with hlt | hgt
                    · linarith [hrel a b ha hb hlt, hsD.2, hsD'.1]
                    · linarith [hrel b a hb ha hgt, hsD'.2, hsD.1]
                  have hunion_f :
                      Finset.univ.filter (fun i => ∃ q' ∈ q :: rest',
                        (τ i : RealInterval).toSet ⊆
                          Set.Ico (ci.pts.getD q'.1 0) (ci.pts.getD q'.2 0)) =
                      Finset.univ.filter (fun i => (τ i : RealInterval).toSet ⊆
                        Set.Ico (ci.pts.getD q.1 0) (ci.pts.getD q.2 0)) ∪
                      Finset.univ.filter (fun i => ∃ q' ∈ rest', (τ i : RealInterval).toSet ⊆
                        Set.Ico (ci.pts.getD q'.1 0) (ci.pts.getD q'.2 0)) := by
                    ext i
                    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                      List.mem_cons, exists_eq_or_imp]
                  rw [List.map_cons, List.sum_cons, hv_eq, Option.getD_some, hunion_f,
                    Finset.sum_union hdisj_f]
                  have hv_le' : v ≤ ∑ i ∈ Finset.univ.filter (fun i => (τ i : RealInterval).toSet ⊆
                      Set.Ico (ci.pts.getD q.1 0) (ci.pts.getD q.2 0)),
                      f (intervalSetLength (exposedPart τ i)) := by
                    simpa [hD_set] using hv_le
                  exact add_le_add hv_le'
                    (ih (fun q' hq' => hL_sub q' (List.mem_cons_of_mem _ hq'))
                      (List.nodup_cons.mp hL_nd).2)
              have hcomps_nd : comps.Nodup := by
                have hspec := compDiffAuxM_spec l r ((s0, t0) :: rest) hv'.2.1 (fun q hq =>
                  ⟨(hin q hq).1, (hv'.2.2 q hq).1, (hin q hq).2⟩)
                exact hspec.2.1.imp_of_mem fun {a b} ha _ hlt heq => by
                  subst heq; have := (hspec.2.2.1 a ha).2.1; omega
              have hle := hpart_τ comps (fun _ h => h) hcomps_nd
              have hall_univ : Finset.univ.filter (fun i =>
                  ∃ q ∈ comps, (τ i : RealInterval).toSet ⊆
                    Set.Ico (ci.pts.getD q.1 0) (ci.pts.getD q.2 0)) = Finset.univ := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                obtain ⟨D, hD, hsub⟩ := hdecomp.subset_component (mem_induced.mp (τ i).2).2
                obtain ⟨q, hq, rfl⟩ := List.mem_pmap.mp hD
                have hqbd := hcomps_bd q hq
                have hqr := lt_of_le_of_lt hqbd.2.2 hr
                refine ⟨q, hq, ?_⟩
                rw [array_getD_eq_getElem ci.pts (lt_trans hqbd.2.1 hqr),
                  array_getD_eq_getElem ci.pts hqr]
                exact hsub
              rw [hall_univ, ← seqCost_eq] at hle
              exact hle
            have hall_inner : ∀ q ∈ comps, gridTableGet isCovered m q.1 q.2 false = true ∧
                ∃ v, gridTableGet tbl m q.1 q.2 none = some v := fun q hq => by
              obtain ⟨h1, v, h2, _⟩ := hcomp_done q hq
              exact ⟨h1, v, h2⟩
            obtain ⟨res, hres⟩ := (algInnerComponentsM_spec m isCovered containedCount tbl comps
              (gridTableGet containedCount m l r 0 - 1)
              (f (compLengthM ci.pts ((s0, t0) :: rest)).ret)).2 hall_inner
            obtain ⟨_, hk_eq, hω_eq⟩ := (algInnerComponentsM_spec m isCovered containedCount tbl
              comps (gridTableGet containedCount m l r 0 - 1)
              (f (compLengthM ci.pts ((s0, t0) :: rest)).ret)).1 res hres
            have hcard_CE_eq : (comps.map (fun q => gridTableGet containedCount m q.1 q.2 0)).sum =
                (induced (induced ℐ C.toSet) (C.toSet \ E)).card := by
              obtain ⟨_, hcard_sum⟩ := optCost_eq_sum_components f
                (induced (induced ℐ C.toSet) (C.toSet \ E)) hdecomp_CE
              rw [hcard_sum]
              congr 1
              refine List.ext_getElem (by simp [compInts]) fun i hi₁ hi₂ => ?_
              have hi : i < comps.length := by simpa using hi₁
              have hqbd := hcomps_bd comps[i] (List.getElem_mem hi)
              have hqr := lt_of_le_of_lt hqbd.2.2 hr
              simp only [compInts, List.getElem_map, List.getElem_pmap]
              have hind_d : induced (induced (induced ℐ C.toSet) (C.toSet \ E))
                  (hpre.toGrid.intervalOfIdx comps[i].1 comps[i].2 hqbd.2.1 hqr).toSet =
                  induced ℐ
                    (hpre.toGrid.intervalOfIdx comps[i].1 comps[i].2 hqbd.2.1 hqr).toSet := by
                ext J; simp only [mem_induced]
                constructor
                · exact fun ⟨⟨⟨hJ, _⟩, _⟩, hsub⟩ => ⟨hJ, hsub⟩
                · intro ⟨hJ, hsub⟩
                  have hsubCE : J.toSet ⊆ C.toSet \ E := fun x hx =>
                    hdecomp.mem_iff.mpr ⟨_, List.mem_pmap.mpr ⟨comps[i], List.getElem_mem hi, rfl⟩,
                      hsub hx⟩
                  exact ⟨⟨⟨hJ, Set.Subset.trans hsubCE Set.sdiff_subset⟩, hsubCE⟩, hsub⟩
              rw [hind_d]
              exact hpre.containedCount_spec comps[i].1 comps[i].2 hqbd.2.1 hqr
            have hcnt_C : gridTableGet containedCount m l r 0 = (induced ℐ C.toSet).card :=
              hpre.containedCount_spec l r hlr hr
            have hk_match : res.1 = (induced ℐ C.toSet).card -
                (induced (induced ℐ C.toSet) (C.toSet \ E)).card - 1 := by
              rw [hk_eq, hcnt_C, hcard_CE_eq]
              omega
            have hlen_E : (compLengthM ci.pts ((s0, t0) :: rest)).ret = intervalSetLength E := by
              change (compLengthM ci.pts ((s0, t0) :: rest)).ret =
                intervalSetLength (exposedPart σ k)
              rw [← hruns_eq]
              exact hpre.compLengthM_ret_eq_intervalSetLength hvalid
            refine ⟨res.2 + (res.1 : ℝ) * f 0, ?_, ?_⟩
            · rw [algEvalCandidateM_eq]
              simp only [TimeM.ret_bind, runsSpanM_ret_cons]
              have hcont' : (existsContainingIntervalM ci.intervals l r s0
                  (((s0, t0) :: rest).getLast (List.cons_ne_nil _ _)).2).ret = true := hcont
              simp only [hcont', Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
              have hres' : (algInnerComponentsM ci.pts.size isCovered containedCount tbl
                  (compDiffM l r ((s0, t0) :: rest)).ret
                  (gridTableGet containedCount ci.pts.size l r 0 - 1)
                  (f (compLengthM ci.pts ((s0, t0) :: rest)).ret)).ret = some res := hres
              simp [hres']
            · rw [hω_eq, hk_match, hlen_E, hcost_eq]
              linarith
        obtain ⟨y, hy_eq, hy_le⟩ := heval_le
        obtain ⟨v, hv_eq, hv_le⟩ := (algForExposedM_spec ci.pts ci.intervals isCovered
          containedCount tbl f l r exposedList none).2 runs hruns y hy_eq
        refine ⟨v, ?_, le_trans hv_le hy_le⟩
        rw [gridTableGet_set_eq hS.1 (lt_trans hlr hr) hr]
        exact hv_eq
      · have hne : (l, r) ≠ (l', r') := fun heq => hnotdone (heq ▸ hdone')
        obtain ⟨v, hv_eq, hv_le⟩ := hComp l' r' hl'r' hr' hdone' σ hσ_in
        refine ⟨v, ?_, hv_le⟩
        rw [gridTableGet_set_ne hr hr' hne]
        exact hv_eq
    exact ⟨hS', hComp'⟩
  have hMain : ∀ (done todo : List (ℕ × ℕ)) (tbl : Array (Option ℝ)),
      coveredList = done.reverse ++ todo →
      Sound tbl → CompleteOn done tbl →
      let tbl' := (algComputeOptAuxM ci.pts ci.intervals isCovered containedCount
        exposedList f todo tbl).ret
      Sound tbl' ∧ CompleteOn coveredList tbl' := by
    intro done todo
    induction todo generalizing done with
    | nil =>
      intro tbl hsplit hS hComp
      rw [algComputeOptAuxM_nil]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨hS, fun l r hlr hr hmem => hComp l r hlr hr ?_⟩
      rw [hsplit, List.append_nil, List.mem_reverse] at hmem
      exact hmem
    | cons p rest ih =>
      intro tbl hsplit hS hComp
      rcases p with ⟨l, r⟩
      have hp_mem : (l, r) ∈ coveredList := by rw [hsplit]; simp
      obtain ⟨hlr, hr, hCcov⟩ := (hpre.coveredList_mem_iff (l, r)).mp hp_mem
      have hnd := hpre.coveredList_nodup
      rw [hsplit, List.nodup_append] at hnd
      have hnotdone : (l, r) ∉ done := fun h =>
        hnd.2.2 (l, r) (List.mem_reverse.mpr h) (l, r) List.mem_cons_self rfl
      have hproper : ∀ q ∈ coveredList,
          (l ≤ q.1 ∧ q.2 ≤ r ∧ (l < q.1 ∨ q.2 < r)) → q ∈ done := by
        intro q hq hprop
        rw [hsplit, List.mem_append] at hq
        rcases hq with hq_rev | hq_todo
        · exact List.mem_reverse.mp hq_rev
        · rcases List.mem_cons.mp hq_todo with rfl | hq_rest
          · omega
          · exfalso
            have htopo := hpre.coveredList_topo
            rw [hsplit, List.pairwise_append] at htopo
            have hcons := List.pairwise_cons.mp htopo.2.1
            exact hcons.1 q hq_rest hprop
      obtain ⟨hS1, hComp1⟩ := hStep done tbl l r hlr hr hS hComp hCcov hproper hnotdone
      have hsplit' : coveredList = ((l, r) :: done).reverse ++ rest := by
        rw [hsplit, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [algComputeOptAuxM_cons]
      simp only [TimeM.ret_bind]
      exact ih ((l, r) :: done) _ hsplit' hS1 hComp1
  have hInitSound : Sound (gridTableInit m none) := by
    refine ⟨gridTableInit_size m none, fun l r hlr hr v hv => ?_⟩
    rw [gridTableGet_init] at hv
    exact absurd hv (by simp)
  have hInitComp : CompleteOn [] (gridTableInit m none) :=
    fun _ _ _ _ h => absurd h List.not_mem_nil
  obtain ⟨hS_end, hComp_end⟩ := hMain [] coveredList (gridTableInit m none) rfl hInitSound hInitComp
  exact ⟨hS_end.2, hComp_end⟩

/-- **Meta-Theorem for Restricted-Exposed-Part Algorithm 1**:
If `ℐ` admits an optimal ordering whose non-empty exposed parts all appear in `exposedList`
(and every entry in `exposedList` is a valid exposed part of `ℐ`), then running Algorithm 1 on
`exposedList` and summing over the interval components of `C(ℐ)` returns `some (optCost f ℐ)`. -/
theorem algComputeOptM_correct_of_subset {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount)
    (exposedList : List (List (ℕ × ℕ)))
    (hexp_valid : ∀ runs ∈ exposedList, IsValidCompressedRuns ci.pts.size runs)
    (hexp_sub : ∀ runs ∈ exposedList, setOfRuns ci.pts runs ∈ exposedParts ℐ)
    (f : ℝ → ℝ)
    (hopt : ∃ σ : Ordering ℐ, IsOptimalOrdering f σ ∧
      ∀ k, (exposedPart σ k).Nonempty →
        ∃ runs ∈ exposedList, setOfRuns ci.pts runs = exposedPart σ k)
    (topComps : List (ℕ × ℕ))
    (htop_bd : ∀ q ∈ topComps, q.1 < q.2 ∧ q.2 < ci.pts.size)
    (htop_decomp : IsIntervalDecomposition (coveredArea ℐ)
      (topComps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
        hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) htop_bd)) :
    let tbl := (algComputeOptM ci.pts ci.intervals coveredList isCovered containedCount
      exposedList f).ret
    (sumTableComponentsM ci.pts.size tbl topComps).ret = some (optCost f ℐ) := by
  classical
  dsimp only
  obtain ⟨hSound, hComp⟩ := algComputeOptM_sound_and_complete hpre exposedList hexp_valid hexp_sub f
  set tbl := (algComputeOptM ci.pts ci.intervals coveredList isCovered containedCount
    exposedList f).ret
  obtain ⟨σ, hσ_opt, hσ_in⟩ := hopt
  set compInts : List RealInterval := topComps.pmap
    (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) => hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
    htop_bd
  have hcomp_eq : ∀ (q : ℕ × ℕ) (hq : q ∈ topComps),
      gridTableGet tbl ci.pts.size q.1 q.2 none =
        some (optCost f (induced ℐ (hpre.toGrid.intervalOfIdx q.1 q.2 (htop_bd q hq).1
          (htop_bd q hq).2).toSet)) := by
    intro q hq
    have hqbd := htop_bd q hq
    set D := hpre.toGrid.intervalOfIdx q.1 q.2 hqbd.1 hqbd.2
    have hD_mem : D ∈ compInts := List.mem_pmap.mpr ⟨q, hq, rfl⟩
    have hD_cov : IsCoveredInterval ℐ D :=
      (component_of_coveredArea_isCoveredInterval (Finset.Subset.refl ℐ) htop_decomp hD_mem).1
    have hq_cl : q ∈ coveredList :=
      (hpre.coveredList_mem_iff q).mpr ⟨hqbd.1, hqbd.2, hD_cov⟩
    let σD : Ordering (induced ℐ D.toSet) := restrictOrdering (induced_subset ℐ D.toSet) σ
    have hσD_exp : ∀ j, (exposedPart σD j).Nonempty →
        ∃ runs ∈ exposedList, setOfRuns ci.pts runs = exposedPart σD j := by
      intro j hne
      obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet (induced_subset ℐ D.toSet) σ j
      have hexp_eq : exposedPart σD j = exposedPart σ i := by
        rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef]
        ext x
        simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hnot⟩
          refine ⟨hx, fun ⟨J, hJbef, hxJ⟩ => hnot ⟨J, ⟨hJbef, ?_⟩, hxJ⟩⟩
          have hJ_ℐ := beforeSet_subset σ i hJbef
          have hJ_sub : J.toSet ⊆ coveredArea ℐ := fun y hy => mem_coveredArea.mpr ⟨J, hJ_ℐ, hy⟩
          obtain ⟨D', hD', hJD'⟩ := htop_decomp.subset_component hJ_sub
          have hD'eq : D' = D := by
            by_contra hne'
            obtain ⟨a, ha, hDa⟩ := List.getElem_of_mem hD'
            obtain ⟨b, hb, hDb⟩ := List.getElem_of_mem hD_mem
            have hrel := List.pairwise_iff_getElem.mp htop_decomp.pairwise
            have hxD : x ∈ compInts[b].toSet := hDb.symm ▸ (mem_induced.mp (σD j).2).2 hx
            have hxD' : x ∈ compInts[a].toSet := hDa.symm ▸ hJD' hxJ
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · linarith [hrel a b ha hb hlt, hxD'.2, hxD.1]
            · exact hne' (hDa.symm.trans hDb)
            · linarith [hrel b a hb ha hgt, hxD.2, hxD'.1]
          exact mem_induced.mpr ⟨hJ_ℐ, hD'eq ▸ hJD'⟩
        · rintro ⟨hx, hnot⟩
          exact ⟨hx, fun ⟨J, ⟨hJbef, _⟩, hxJ⟩ => hnot ⟨J, hJbef, hxJ⟩⟩
      rw [hexp_eq] at hne ⊢
      exact hσ_in i hne
    obtain ⟨v, hv_eq, hv_le⟩ := hComp q.1 q.2 hqbd.1 hqbd.2 hq_cl σD hσD_exp
    have hv_ge := hSound q.1 q.2 hqbd.1 hqbd.2 v hv_eq
    have hσD_opt : seqCost f σD = optCost f (induced ℐ D.toSet) := by
      have hge := optCost_le f σD
      apply le_antisymm _ hge
      have hcov_disj : Disjoint (coveredArea (induced ℐ D.toSet))
          (coveredArea (ℐ \ induced ℐ D.toSet)) := by
        refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
        have hxD : x ∈ D.toSet := coveredArea_induced_subset ℐ D.toSet hx1
        obtain ⟨J, hJ, hxJ⟩ := mem_coveredArea.mp hx2
        obtain ⟨hJℐ, hJnot⟩ := Finset.mem_sdiff.mp hJ
        have hJ_sub : J.toSet ⊆ coveredArea ℐ := fun y hy => mem_coveredArea.mpr ⟨J, hJℐ, hy⟩
        obtain ⟨D', hD', hJD'⟩ := htop_decomp.subset_component hJ_sub
        have hD'eq : D' = D := by
          by_contra hne'
          obtain ⟨a, ha, hDa⟩ := List.getElem_of_mem hD'
          obtain ⟨b, hb, hDb⟩ := List.getElem_of_mem hD_mem
          have hrel := List.pairwise_iff_getElem.mp htop_decomp.pairwise
          have hxD_b : x ∈ compInts[b].toSet := hDb.symm ▸ hxD
          have hxD' : x ∈ compInts[a].toSet := hDa.symm ▸ hJD' hxJ
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · linarith [hrel a b ha hb hlt, hxD'.2, hxD_b.1]
          · exact hne' (hDa.symm.trans hDb)
          · linarith [hrel b a hb ha hgt, hxD_b.2, hxD'.1]
        exact hJnot (mem_induced.mpr ⟨hJℐ, hD'eq ▸ hJD'⟩)
      have hunion : induced ℐ D.toSet ∪ (ℐ \ induced ℐ D.toSet) = ℐ :=
        Finset.union_sdiff_of_subset (induced_subset ℐ D.toSet)
      have hopt_split := optCost_union_disjoint f hcov_disj
      rw [hunion] at hopt_split
      let σRest : Ordering (ℐ \ induced ℐ D.toSet) := restrictOrdering Finset.sdiff_subset σ
      have hσ_split : seqCost f σ = seqCost f σD + seqCost f σRest := by
        have hA_sum : seqCost f σD = ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card =>
            (σ i : RealInterval) ∈ induced ℐ D.toSet),
            f (intervalSetLength (exposedPart σ i)) := by
          rw [seqCost_eq]
          refine Finset.sum_bij (fun j _ => σ.symm ⟨(σD j : RealInterval),
              induced_subset ℐ D.toSet (σD j).2⟩) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          · intro a _ b _ heq
            have h1 := congrArg (fun x => (σ x : RealInterval)) heq
            simp only [Equiv.apply_symm_apply] at h1
            exact σD.injective (Subtype.ext h1)
          · intro i hi
            refine ⟨σD.symm ⟨_, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, ?_⟩
            apply σ.injective; apply Subtype.ext; simp
          · intro j _
            obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet (induced_subset ℐ D.toSet) σ j
            have hsymm : σ.symm ⟨(σD j : RealInterval), induced_subset ℐ D.toSet (σD j).2⟩ = i := by
              apply σ.injective; apply Subtype.ext; simpa using hi_eq.symm
            rw [hsymm]; congr 2
            rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef]
            ext x
            simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_inter]
            constructor
            · rintro ⟨hx, hnot⟩
              refine ⟨hx, fun ⟨J, hJbef, hxJ⟩ => hnot ⟨J, ⟨hJbef, ?_⟩, hxJ⟩⟩
              by_contra hnotD
              have hJrest : J ∈ ℐ \ induced ℐ D.toSet :=
                Finset.mem_sdiff.mpr ⟨beforeSet_subset σ i hJbef, hnotD⟩
              exact Set.disjoint_left.mp hcov_disj (mem_coveredArea.mpr ⟨_, (σD j).2, hx⟩)
                (mem_coveredArea.mpr ⟨J, hJrest, hxJ⟩)
            · rintro ⟨hx, hnot⟩
              exact ⟨hx, fun ⟨J, ⟨hJbef, _⟩, hxJ⟩ => hnot ⟨J, hJbef, hxJ⟩⟩
        have hB_sum : seqCost f σRest = ∑ i ∈ Finset.univ.filter (fun i : Fin ℐ.card =>
            (σ i : RealInterval) ∉ induced ℐ D.toSet),
            f (intervalSetLength (exposedPart σ i)) := by
          rw [seqCost_eq]
          refine Finset.sum_bij (fun j _ => σ.symm ⟨(σRest j : RealInterval),
              Finset.sdiff_subset (σRest j).2⟩) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_sdiff.mp (σRest j).2).2⟩
          · intro a _ b _ heq
            have h1 := congrArg (fun x => (σ x : RealInterval)) heq
            simp only [Equiv.apply_symm_apply] at h1
            exact σRest.injective (Subtype.ext h1)
          · intro i hi
            have hmem : (σ i : RealInterval) ∈ ℐ \ induced ℐ D.toSet :=
              Finset.mem_sdiff.mpr ⟨(σ i).2, (Finset.mem_filter.mp hi).2⟩
            refine ⟨σRest.symm ⟨_, hmem⟩, Finset.mem_univ _, ?_⟩
            apply σ.injective; apply Subtype.ext; simp
          · intro j _
            obtain ⟨i, hi_eq, hbef⟩ := restrictOrdering_beforeSet Finset.sdiff_subset σ j
            have hsymm :
                σ.symm ⟨(σRest j : RealInterval), Finset.sdiff_subset (σRest j).2⟩ = i := by
              apply σ.injective; apply Subtype.ext; simpa using hi_eq.symm
            rw [hsymm]; congr 2
            rw [exposedPart_eq, exposedPart_eq, hi_eq, hbef]
            ext x
            simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_inter]
            constructor
            · rintro ⟨hx, hnot⟩
              refine ⟨hx, fun ⟨J, hJbef, hxJ⟩ => hnot ⟨J, ⟨hJbef, ?_⟩, hxJ⟩⟩
              refine Finset.mem_sdiff.mpr ⟨beforeSet_subset σ i hJbef, fun hJD => ?_⟩
              exact Set.disjoint_left.mp hcov_disj (mem_coveredArea.mpr ⟨J, hJD, hxJ⟩)
                (mem_coveredArea.mpr ⟨_, (σRest j).2, hx⟩)
            · rintro ⟨hx, hnot⟩
              exact ⟨hx, fun ⟨J, ⟨hJbef, _⟩, hxJ⟩ => hnot ⟨J, hJbef, hxJ⟩⟩
        rw [hA_sum, hB_sum,
          ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        rw [seqCost_eq]
        congr 1; ext i
        simp [em]
      have hσ_eq : seqCost f σ = optCost f ℐ := (isOptimalOrdering_iff_eq_optCost f σ).mp hσ_opt
      have hrest_le := optCost_le f σRest
      linarith
    have hv_exact : v = optCost f (induced ℐ D.toSet) := le_antisymm (hσD_opt ▸ hv_le) hv_ge
    exact hv_exact ▸ hv_eq
  have hsum_ret : ∀ (L : List (ℕ × ℕ)) (hL_sub : ∀ q ∈ L, q ∈ topComps),
      (sumTableComponentsM ci.pts.size tbl L).ret =
        some ((L.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
          optCost f (induced ℐ (hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2).toSet))
          (fun q hq => htop_bd q (hL_sub q hq))).sum) := by
    intro L
    induction L with
    | nil => intro _; rw [sumTableComponentsM_nil]; simp
    | cons q rest ih =>
      intro hL_sub
      have hq := hL_sub q List.mem_cons_self
      rw [sumTableComponentsM_cons]
      simp only [TimeM.ret_bind, hcomp_eq q hq,
        ih (fun q' hq' => hL_sub q' (List.mem_cons_of_mem _ hq')), TimeM.ret_pure,
        List.pmap, List.sum_cons]
  rw [hsum_ret topComps (fun _ h => h), (optCost_eq_sum_components f ℐ htop_decomp).1]
  congr 2
  refine List.ext_getElem (by simp [compInts]) fun i hi₁ hi₂ => ?_
  simp [compInts]

/-- **Lemma 2 (`lem:DP-correct`)**: When given the full set of exposed parts `ℰ_ℐ`, Algorithm 1
correctly computes `OPT(C) = opt(ℐ_C)` for every covered interval `C ∈ 𝒞*_ℐ`. -/
theorem algComputeOptM_correct {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {containedCount : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered containedCount)
    (exposedList : List (List (ℕ × ℕ)))
    (hexp_valid : ∀ runs ∈ exposedList, IsValidCompressedRuns ci.pts.size runs)
    (hexp_exact : ∀ E : Set ℝ, E ∈ exposedParts ℐ ↔
      ∃ runs ∈ exposedList, setOfRuns ci.pts runs = E)
    (f : ℝ → ℝ) :
    let tbl := (algComputeOptM ci.pts ci.intervals coveredList isCovered containedCount
      exposedList f).ret
    ∀ l r : ℕ, (hlr : l < r) → (hr : r < ci.pts.size) →
      (l, r) ∈ coveredList →
      gridTableGet tbl ci.pts.size l r none =
        some (optCost f (induced ℐ (hpre.toGrid.intervalOfIdx l r hlr hr).toSet)) := by
  intro tbl l r hlr hr hmem
  obtain ⟨hSound, hComp⟩ := algComputeOptM_sound_and_complete hpre exposedList hexp_valid
    (fun runs hruns => (hexp_exact _).mpr ⟨runs, hruns, rfl⟩) f
  set C := hpre.toGrid.intervalOfIdx l r hlr hr
  obtain ⟨σ, hσ⟩ := exists_optimalOrdering f (induced ℐ C.toSet)
  have hσ_in : ∀ k, (exposedPart σ k).Nonempty →
      ∃ runs ∈ exposedList, setOfRuns ci.pts runs = exposedPart σ k := by
    intro k hne
    rw [← hexp_exact]
    have hmem_sub : exposedPart σ k ∈ exposedParts (induced ℐ C.toSet) :=
      mem_exposedParts.mpr ⟨hne, σ, k, rfl⟩
    obtain ⟨_, I, hI, P, hP, hnot, heq⟩ := mem_exposedParts_iff.mp hmem_sub
    exact mem_exposedParts_iff.mpr ⟨hne, I, induced_subset ℐ _ hI, P,
      Finset.Subset.trans hP (induced_subset ℐ _), hnot, heq⟩
  obtain ⟨v, hv_eq, hv_le⟩ := hComp l r hlr hr hmem σ hσ_in
  have hv_ge := hSound l r hlr hr v hv_eq
  rw [hσ] at hv_le
  have heq : v = optCost f (induced ℐ C.toSet) := le_antisymm hv_le hv_ge
  exact heq ▸ hv_eq

/-! ### Formalization Note: Counterexample to literal Line 625 `k`-outside-loop placement -/

/-- **Formalization Note counterexample (`main.tex:625`)**: On the 2-interval instance
`ℐ = {[0, 2), [0, 1)}` with `f(0) = 10`, `f(1) = 100`, `f(2) = 0`, the true optimal cost is
`opt(ℐ) = 10`. Initializing `k ← |ℐ_C| - 1 = 1` outside the `ForEach E` loop as written at
`main.tex:625` and iterating `E₁ = [1, 2)` before `E₂ = [0, 2)` leaves `k = 0` on `E₂` and returns
`0 ≠ 10`. Initializing `k` freshly per `E` (matching `main.tex:654`, as implemented in
`algComputeOptM`) restores correctness. -/
theorem algComputeOpt_literal_line625_counterexample :
    ∃ (ℐ : Finset RealInterval) (f : ℝ → ℝ),
      ℐ.card = 2 ∧
      (∀ I : RealInterval, I ∈ ℐ ↔
        I = ⟨0, 2, by norm_num⟩ ∨ I = ⟨0, 1, by norm_num⟩) ∧
      f 0 = 10 ∧ f 1 = 100 ∧ f 2 = 0 ∧
      optCost f ℐ = 10 ∧
      algLiteralLine625Step (ℐ.card - 1) f [(1, [(1, 100)]), (2, [])] = some 0 ∧
      (0 : ℝ) ≠ optCost f ℐ := by
  classical
  let I1 : RealInterval := ⟨0, 2, by norm_num⟩
  let I2 : RealInterval := ⟨0, 1, by norm_num⟩
  let ℐ : Finset RealInterval := {I1, I2}
  let f : ℝ → ℝ := fun x => if x = 0 then 10 else if x = 1 then 100 else 0
  have hne12 : I1 ≠ I2 := by intro h; have := congrArg RealInterval.endPt h; norm_num at this
  have hcard : ℐ.card = 2 := Finset.card_pair hne12
  have hopt_eq : optCost f ℐ = 10 := by
    apply le_antisymm
    · obtain ⟨σ, k, hσk, hbef⟩ := exists_ordering_beforeSet (ℐ := ℐ) (I := I2)
        (by simp [ℐ]) (P := {I1}) (by simp [ℐ]) (by simp [hne12.symm])
      have hcard_bef : k.val = 1 := by
        have h1 : (beforeSet σ k).card = 1 := by rw [hbef]; simp
        have h2 := card_beforeSet σ k
        omega
      let k0 : Fin ℐ.card := ⟨0, by omega⟩
      have hσ0 : (σ k0 : RealInterval) = I1 := by
        have hmem : (σ k0 : RealInterval) ∈ beforeSet σ k :=
          (mem_beforeSet σ k).mpr ⟨k0, Fin.lt_def.mpr (by dsimp only [k0]; omega), rfl⟩
        rw [hbef, Finset.mem_singleton] at hmem
        exact hmem
      have hexp0 : exposedPart σ k0 = I1.toSet := by
        rw [exposedPart_eq, hσ0, beforeSet_zero σ (by omega), coveredArea_empty, Set.sdiff_empty]
      have hexpk : exposedPart σ k = ∅ := by
        rw [exposedPart_eq, hσk, hbef, coveredArea_singleton, Set.sdiff_eq_empty,
          RealInterval.toSet_subset_iff]
        norm_num [I1, I2]
      have hcost : seqCost f σ = 10 := by
        rw [seqCost_eq]
        have huniv : (Finset.univ : Finset (Fin ℐ.card)) = {k0, k} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hi := i.isLt
          by_cases h0 : i.val = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by omega))
        have hkne : k0 ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp only [k0] at this; omega
        rw [huniv, Finset.sum_pair hkne, hexp0, hexpk, intervalSetLength_singleton,
          intervalSetLength_empty, RealInterval.length_eq]
        norm_num [f, I1]
      exact hcost ▸ optCost_le f σ
    · rw [le_optCost_iff]
      intro σ
      let i0 : Fin ℐ.card := ⟨0, by omega⟩
      let i1 : Fin ℐ.card := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
      have huniv : (Finset.univ : Finset (Fin ℐ.card)) = {i0, i1} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hi : i.val < 2 := hcard ▸ i.isLt
        by_cases h0 : i.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by dsimp only [i1]; omega))
      rw [seqCost_eq, huniv, Finset.sum_pair hne01]
      have hb0 : beforeSet σ i0 = ∅ := beforeSet_zero σ (by omega)
      have hb1 : beforeSet σ i1 = {(σ i0 : RealInterval)} := by
        ext J
        rw [mem_beforeSet, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = i0 := Fin.ext (by have : j.val < 1 := hj; dsimp only [i0]; omega)
          rw [hj0]
        · rintro rfl
          exact ⟨i0, Fin.lt_def.mpr (by dsimp only [i0, i1]; omega), rfl⟩
      rcases Finset.mem_insert.mp (σ i0).2 with h0 | h0
      · have h1 : (σ i1 : RealInterval) = I2 := by
          rcases Finset.mem_insert.mp (σ i1).2 with h1 | h1
          · exact absurd (σ.injective (Subtype.ext (h0.trans h1.symm))) hne01
          · exact Finset.mem_singleton.mp h1
        have he0 : exposedPart σ i0 = I1.toSet := by
          rw [exposedPart_eq, h0, hb0, coveredArea_empty, Set.sdiff_empty]
        have he1 : exposedPart σ i1 = ∅ := by
          rw [exposedPart_eq, h1, hb1, h0, coveredArea_singleton, Set.sdiff_eq_empty,
            RealInterval.toSet_subset_iff]
          norm_num [I1, I2]
        rw [he0, he1, intervalSetLength_singleton, intervalSetLength_empty, RealInterval.length_eq]
        norm_num [f, I1]
      · have h0' : (σ i0 : RealInterval) = I2 := Finset.mem_singleton.mp h0
        have h1 : (σ i1 : RealInterval) = I1 := by
          rcases Finset.mem_insert.mp (σ i1).2 with h1 | h1
          · exact h1
          · exact absurd (σ.injective (Subtype.ext (h0'.trans (Finset.mem_singleton.mp h1).symm)))
              hne01
        have he0 : exposedPart σ i0 = I2.toSet := by
          rw [exposedPart_eq, h0', hb0, coveredArea_empty, Set.sdiff_empty]
        have he1 : exposedPart σ i1 = (⟨1, 2, by norm_num⟩ : RealInterval).toSet := by
          rw [exposedPart_eq, h1, hb1, h0', coveredArea_singleton]
          ext x
          simp only [Set.mem_sdiff, RealInterval.mem_toSet_iff, I1, I2]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, hnot⟩
            refine ⟨?_, hx2⟩
            by_contra hlt; push Not at hlt
            exact hnot ⟨hx1, hlt⟩
          · rintro ⟨hx1, hx2⟩
            exact ⟨⟨by linarith, hx2⟩, fun ⟨_, hlt⟩ => by linarith⟩
        rw [he0, he1, intervalSetLength_singleton, intervalSetLength_singleton,
          RealInterval.length_eq, RealInterval.length_eq]
        norm_num [f, I2]
  refine ⟨ℐ, f, hcard, fun I => by simp [ℐ, I1, I2], by norm_num [f], by norm_num [f],
    by norm_num [f], hopt_eq, ?_, by rw [hopt_eq]; norm_num⟩
  rw [hcard]
  simp only [algLiteralLine625Step_eq, algLiteralLine625StepGo_cons, algLiteralLine625StepGo_nil,
    List.foldl, optMin_none_left, optMin_some_some]
  norm_num [f]

end Papers.arxiv_2604_24237
