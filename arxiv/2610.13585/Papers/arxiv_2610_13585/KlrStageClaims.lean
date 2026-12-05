module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.KlrStageProofs

import TauCeti.Computability.Primrec.List

/-!
# Stage Propositions and Computability (`arXiv:2610.13585v1`, Section 4)

Formalizes the main Section 4 claims, and stage
computability for `KLR=_EMLR.tex` (`L509-781`):

- `stageFMinus_inv`, `claim_cl_F`.
- `stageRMinus_inv`, `claim_cl_R_minus`, `claim_cl_R`.
- `le_stageGridBound`, `stageGrid_stageZ_lt`, `lemma_Z_cond_f_plus`.
- Computability of `stageGridBound`, `stageMakeExits`, `stagePhaseF`, `stagePhaseR`, `stagePhaseC`,
  `stageStepWithWord`, `stageStep`, `stageRun`, `stageExits`, `stageEmitsF`, and `stageEmitsR`.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section StageClaimsPart2

private lemma stageNuF_nonneg {capF : ℚ} (hF : 0 < capF) : 0 ≤ stageNuF capF := by
  rw [stageNuF_def]; positivity

private lemma stageNuR_nonneg {capR : ℚ} (hR : 0 < capR) : 0 ≤ stageNuR capR := by
  rw [stageNuR_def]; positivity

private lemma stageEtaF_nonneg {capF : ℚ} (hF : 0 < capF) : 0 ≤ stageEtaF capF := by
  rw [stageEtaF_def]; positivity

private lemma stageEtaR_nonneg {capR : ℚ} (hR : 0 < capR) : 0 ≤ stageEtaR capR := by
  rw [stageEtaR_def]; positivity

lemma stageFMinus_inv (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    ∀ fMinus ∈ stageFMinus c capF capR n,
      (assignPos fMinus.2.1).Nodup ∧ fMinus.2.2 = stageNuF capF ∧
        ∃ y : List Bool, stageAnchor c <+: y ∧
          AssignEquiv fMinus.2.1
            (stringAssign c ++ (encAssign y).drop (stageAnchor c).length) ∧
          (y = stageAnchor c ∨
            ∃ i < n, ∃ m : ℕ, ∃ hm : (stageAnchor c).length ≤ m ∧
              m < (stageWord c capF capR i).length,
              y = (stageWord c capF capR i).take m ++
                [!((stageWord c capF capR i)[m]'(hm.2))]) := by
  let s := stageAnchor c
  induction n with
  | zero =>
    intro fMinus hf
    rw [stageFMinus_zero, List.mem_singleton] at hf
    subst hf
    refine ⟨by rw [assignPos_stringAssign]; exact List.nodup_range, rfl, s, List.prefix_rfl, ?_,
      Or.inl rfl⟩
    rw [List.drop_of_length_le (length_encAssign s).le, List.append_nil]
    exact assignEquiv_iff.mpr fun _ ↦ Iff.rfl
  | succ n ih =>
    intro f' hf'
    rw [stageFMinus_succ, stageFPrime_def, stagePhaseF_def] at hf'
    obtain ⟨r, hr, hf'_r⟩ := List.mem_flatMap.mp hf'
    obtain ⟨fMinus, hfMinus, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hnd, hd, y, hsy, heq, hy⟩ := ih fMinus hfMinus
    let s_n := stageWord c capF capR n
    have hsn_ext := stageWord_ext (c := c) hF hFR n
    by_cases hc : AssignConsistent fMinus.2.1 (encAssign s_n)
    · have hysn : y <+: s_n := by
        rcases hy with rfl | ⟨i, hi, m, ⟨hsm, hmi⟩, rfl⟩
        · exact hsn_ext.1
        · exact consistent_branch_isPrefix (stageWord_ext (c := c) hF hFR i).1 hsn_ext.1
            (stageWord_not_prefix (c := c) hF hFR hi.ne) (stageWord_not_prefix (c :=
              c) hF hFR hi.ne.symm)
            hsm hmi heq hc
      have hnd' := (phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length
        (hd ▸ stageNuF_nonneg hF)).mem_leaves_props hnd (hd ▸ stageNuF_nonneg hF)
        (List.mem_append_left _ hf'_r)
      rw [phaseFOnLeaf_of_consistent hc, filter_encAssign_drop_eq hsy hysn heq] at hf'_r
      obtain ⟨j, hj, hfa', hd'⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 f' hf'_r
      have hj' : j < s_n.length - y.length := by
        have := hj; rwa [List.length_drop, length_encAssign] at this
      let m := y.length + j
      have hm_lt : m < s_n.length := by omega
      have hsm : s.length ≤ m := hsy.length_le.trans (Nat.le_add_right _ _)
      let y' := s_n.take m ++ [!s_n[m]]
      have hsy' : s <+: y' := by
        have h1 : s <+: s_n.take m := by
          rw [List.prefix_iff_getElem]
          refine ⟨by simp [hm_lt.le, hsm], fun i hi ↦ ?_⟩
          rw [List.getElem_take]; exact hsn_ext.1.getElem hi
        exact h1.trans (List.prefix_append _ _)
      have htake_sn_drop : ((encAssign s_n).drop s.length).take (m - s.length) =
          (encAssign y).drop s.length ++ ((encAssign s_n).drop y.length).take j := by
        have hsy_len : s.length ≤ y.length := hsy.length_le
        rw [← encAssign_drop_append hsy_len hysn, List.take_append]
        rw [List.take_of_length_le (by rw [List.length_drop, length_encAssign]; omega),
          List.length_drop, length_encAssign, show m - s.length - (y.length - s.length) = j by
            omega]
      have hgetj : ((encAssign s_n).drop y.length)[j]'hj = (encPos (s_n.take m), s_n[m]) := by
        rw [List.getElem_drop]; exact encAssign_getElem hm_lt
      have heq' : AssignEquiv f'.2.1 (stringAssign c ++ (encAssign y').drop s.length) := by
        rw [hfa', hgetj, encAssign_take_append_neg_drop hsm hm_lt (!s_n[m]), htake_sn_drop]
        rw [assignEquiv_iff] at heq ⊢
        intro pb
        simp only [List.append_assoc, List.mem_append, List.mem_singleton]
        rw [heq pb]
        simp only [List.mem_append]; tauto
      exact ⟨hnd'.2.2.2, hd'.trans hd, y', hsy', heq',
        Or.inr ⟨n, Nat.lt_succ_self n, m, ⟨hsm, hm_lt⟩, rfl⟩⟩
    · rw [phaseFOnLeaf_of_not_consistent hc] at hf'_r
      rw [List.mem_singleton.mp hf'_r]
      exact ⟨hnd, hd, y, hsy, heq,
        hy.imp_right fun ⟨i, hi, rest⟩ ↦ ⟨i, hi.trans (Nat.lt_succ_self n), rest⟩⟩

/-- **Claim (`\label{cl_F}`, `L522-547`)**: exact characterization of Phase F and Phase C on any
`fMinus ∈ stageFMinus c capF capR n`. -/
theorem claim_cl_F (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR) (n : ℕ)
    {fMinus : StageLeaf} (hf : fMinus ∈ stageFMinus c capF capR n) :
    let s := stageAnchor c
    let s_n := stageWord c capF capR n
    let e_n := encAssign s_n
    let res := phaseFOnLeaf e_n s.length fMinus
    (¬ AssignConsistent fMinus.2.1 e_n → res = ([fMinus], [], [])) ∧
      (AssignConsistent fMinus.2.1 e_n →
        ∀ f' ∈ res.1, ∃ x v, s <+: x ++ [v] ∧ x ++ [v] <+: s_n ∧
          AssignEquiv f'.2.1 (stringAssign c ++ (encAssign (x ++ [!v])).drop s.length) ∧
          f'.2.2 = stageNuF capF) ∧
      (AssignConsistent fMinus.2.1 e_n →
        ∃ fPlus : StageLeaf, res.2.1 = [fPlus] ∧
          AssignEquiv fPlus.2.1 (stringAssign c ++ e_n.drop s.length) ∧
          AssignRefines fPlus.2.1 e_n ∧ fPlus.2.2 = stageNuF capF ∧
          (assignPos fPlus.2.1).Nodup) ∧
      (∀ (g : ℕ) (Z : List FiniteAssignment), ∀ fPlus ∈ res.2.1,
        0 < countZCompletions Z fPlus.2.1 ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)) →
        ∀ fCirc ∈ (phaseCOnFLeaf g Z fPlus).1,
          ((∃ z ∈ Z, AssignRefines fCirc.2.1 z) →
            fCirc.2.2 = fPlus.2.2 / condMeasZ Z fPlus.2.1 g) ∧
          ((∀ z ∈ Z, ¬ AssignRefines fCirc.2.1 z) → fCirc.2.2 = 0)) := by
  intro s s_n e_n res
  obtain ⟨hnd, hd, y, hsy, heq, hy⟩ := stageFMinus_inv c hF hFR n fMinus hf
  have hsn_ext := stageWord_ext (c := c) hF hFR n
  refine ⟨fun hnc ↦ phaseFOnLeaf_of_not_consistent hnc, fun hc ↦ ?_, fun hc ↦ ?_,
    fun g Z fPlus hfPlus hpos fCirc hfCirc ↦ ?_⟩
  · have hysn : y <+: s_n := by
      rcases hy with rfl | ⟨i, hi, m, ⟨hsm, hmi⟩, rfl⟩
      · exact hsn_ext.1
      · exact consistent_branch_isPrefix (stageWord_ext (c := c) hF hFR i).1 hsn_ext.1
          (stageWord_not_prefix (c := c) hF hFR hi.ne)
          (stageWord_not_prefix (c := c) hF hFR hi.ne.symm) hsm hmi heq hc
    intro f' hf'
    dsimp only [res] at hf'
    rw [phaseFOnLeaf_of_consistent hc, filter_encAssign_drop_eq hsy hysn heq] at hf'
    obtain ⟨j, hj, hfa', hd'⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 f' hf'
    have hj' : j < s_n.length - y.length := by
      have := hj; rwa [List.length_drop, length_encAssign] at this
    let m := y.length + j
    have hm_lt : m < s_n.length := by omega
    have hsm : s.length ≤ m := hsy.length_le.trans (Nat.le_add_right _ _)
    refine ⟨s_n.take m, s_n[m], ?_, ?_, ?_, hd'.trans hd⟩
    · rw [List.prefix_iff_getElem]
      refine ⟨by rw [List.length_append, List.length_singleton, List.length_take,
        Nat.min_eq_left hm_lt.le]; omega, fun i hi ↦ ?_⟩
      rw [List.getElem_append_left (by simp [hm_lt.le]; omega), List.getElem_take]
      exact hsn_ext.1.getElem hi
    · rw [← List.take_succ_eq_append_getElem hm_lt]; exact List.take_prefix (m + 1) s_n
    · have htake_sn_drop : ((encAssign s_n).drop s.length).take (m - s.length) =
          (encAssign y).drop s.length ++ ((encAssign s_n).drop y.length).take j := by
        have hsy_len : s.length ≤ y.length := hsy.length_le
        rw [← encAssign_drop_append hsy_len hysn, List.take_append]
        rw [List.take_of_length_le (by rw [List.length_drop, length_encAssign]; omega),
          List.length_drop, length_encAssign, show m - s.length - (y.length - s.length) = j by
            omega]
      have hgetj : ((encAssign s_n).drop y.length)[j]'hj = (encPos (s_n.take m), s_n[m]) := by
        rw [List.getElem_drop]; exact encAssign_getElem hm_lt
      rw [hfa', hgetj, encAssign_take_append_neg_drop hsm hm_lt (!s_n[m]), htake_sn_drop]
      rw [assignEquiv_iff] at heq ⊢
      intro pb
      simp only [List.append_assoc, List.mem_append, List.mem_singleton]
      rw [heq pb]
      simp only [List.mem_append]; tauto
  · have hysn : y <+: s_n := by
      rcases hy with rfl | ⟨i, hi, m, ⟨hsm, hmi⟩, rfl⟩
      · exact hsn_ext.1
      · exact consistent_branch_isPrefix (stageWord_ext (c := c) hF hFR i).1 hsn_ext.1
          (stageWord_not_prefix (c := c) hF hFR hi.ne)
          (stageWord_not_prefix (c := c) hF hFR hi.ne.symm) hsm hmi heq hc
    have hres : res = phaseFBranch fMinus.1 fMinus.2.1 fMinus.2.2 (e_n.drop y.length) := by
      dsimp only [res]; rw [phaseFOnLeaf_of_consistent hc, filter_encAssign_drop_eq hsy hysn heq]
    obtain ⟨u', hu'⟩ := (phaseFBranch_leaves_spec fMinus.1 fMinus.2.1 fMinus.2.2
      (e_n.drop y.length)).2
    have hmem_fp : (u', fMinus.2.1 ++ e_n.drop y.length, fMinus.2.2) ∈ res.2.1 := by
      rw [hres, hu']; exact List.mem_singleton_self _
    have hnd_fp := (phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length
      (hd ▸ stageNuF_nonneg hF)).mem_leaves_props hnd (hd ▸ stageNuF_nonneg hF)
      (List.mem_append_right _ hmem_fp)
    have heqv_fp : AssignEquiv (fMinus.2.1 ++ e_n.drop y.length)
        (stringAssign c ++ e_n.drop s.length) := by
      dsimp only [e_n]
      rw [← encAssign_drop_append hsy.length_le hysn]
      rw [assignEquiv_iff] at heq ⊢
      intro pb
      simp only [List.mem_append]
      rw [heq pb]
      simp only [List.mem_append]; tauto
    have href_fp : AssignRefines (fMinus.2.1 ++ e_n.drop y.length) e_n := by
      rw [assignRefines_iff]
      intro ⟨p, v⟩ hpb
      rw [assignEquiv_iff.mp heqv_fp (p, v), List.mem_append]
      rcases mem_encAssign_iff.mp hpb with ⟨i, hi, rfl, rfl⟩
      rcases lt_or_ge i s.length with his | hsi
      · left
        have hs_take : s_n.take i = s.take i := by
          obtain ⟨r, hr⟩ := hsn_ext.1
          dsimp only [s, s_n]; rw [← hr, List.take_append_of_le_length his.le]
        have hs_get : s_n[i] = s[i] := (hsn_ext.1.getElem his).symm
        rw [hs_take, hs_get]
        exact assignRefines_iff.mp (assignRefines_stringAssign_encAssign_stageAnchor c) _
          (mem_encAssign_iff.mpr ⟨i, his, rfl, rfl⟩)
      · right; exact mem_encAssign_drop_iff.mpr ⟨i, hi, hsi, rfl⟩
    refine ⟨(u', fMinus.2.1 ++ e_n.drop y.length, fMinus.2.2), by rw [hres, hu'], heqv_fp,
      href_fp, hd, hnd_fp.2.2.2⟩
  · have hfp_prop := (phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length
      (hd ▸ stageNuF_nonneg hF)).mem_leaves_props hnd (hd ▸ stageNuF_nonneg hF)
      (List.mem_append_right _ hfPlus)
    have hrem_nd : ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hrem_disj : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p),
        p ∉ assignPos fPlus.2.1 := fun p hp ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
    have hspec := (phaseCBranchF_spec Z fPlus.1 fPlus.2.1 hfp_prop.2.1 _ hrem_nd hrem_disj).2.2.2
      hpos fCirc (by simpa [phaseCOnFLeaf_def] using hfCirc)
    rw [hspec, condMeasZ_def]
    constructor
    · rintro ⟨z, hz, href⟩
      have hany : Z.any (fun z ↦ assignRefinesBool fCirc.2.1 z) = true :=
        List.any_eq_true.mpr ⟨z, hz, assignRefinesBool_eq_true_iff.mpr href⟩
      simp only [hany, ↓reduceIte]
      have hcnt_ne : (countZCompletions Z fPlus.2.1
          ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have hpow_ne : (2 : ℚ) ^ ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)).length ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      field_simp [hcnt_ne, hpow_ne]
    · intro hno
      have hany : Z.any (fun z ↦ assignRefinesBool fCirc.2.1 z) = false := by
        rw [Bool.eq_false_iff]; intro htrue
        obtain ⟨z, hz, href⟩ := List.any_eq_true.mp htrue
        exact hno z hz (assignRefinesBool_eq_true_iff.mp href)
      simp [hany]

lemma stageRMinus_inv (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    ∀ rMinus ∈ stageRMinus c capF capR n,
      (assignPos rMinus.2.1).Nodup ∧ AssignRefines rMinus.2.1 (stringAssign c) ∧
        ((encPos (stageAnchor c) ∉ assignPos rMinus.2.1 ∧ rMinus.2.2 = stageNuR capR) ∨
          (encPos (stageAnchor c) ∈ assignPos rMinus.2.1 ∧ rMinus.2.2 = 0 ∧
            ∃ i < n, let s_i := stageWord c capF capR i
              AssignRefines rMinus.2.1 ((encAssign s_i).drop ((stageAnchor c).length + 1)) ∧
              (encPos (stageAnchor c), !(s_i.getD (stageAnchor c).length false)) ∈
                rMinus.2.1)) := by
  let s := stageAnchor c
  have hR : 0 < capR := hF.trans_le hFR
  induction n with
  | zero =>
    intro rMinus hr
    rw [stageRMinus_zero, List.mem_singleton] at hr
    subst hr
    refine ⟨by rw [assignPos_stringAssign]; exact List.nodup_range,
      assignRefines_iff.mpr (fun _ h ↦ h), Or.inl ⟨?_, rfl⟩⟩
    rw [assignPos_stringAssign, List.mem_range]
    exact not_lt.mpr (length_le_encPos_stageAnchor c)
  | succ n ih =>
    intro r' hr'
    rw [stageRMinus_succ, stageRPrime_def] at hr'
    dsimp only at hr'
    rw [stagePhaseR_def] at hr'
    obtain ⟨res, hres, hr'_res⟩ := List.mem_flatMap.mp hr'
    obtain ⟨rMinus, hrMinus, rfl⟩ := List.mem_map.mp hres
    obtain ⟨hnd, href_c, hcases⟩ := ih rMinus hrMinus
    have hr_nn : 0 ≤ rMinus.2.2 := by
      rcases hcases with ⟨_, heq⟩ | ⟨_, heq, _⟩
      · exact heq ▸ stageNuR_nonneg hR
      · exact heq.ge
    let s_n := stageWord c capF capR n
    let vAnc := s_n.getD s.length false
    have hprop := (phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s)
      vAnc hr_nn).mem_leaves_props hnd hr_nn (List.mem_append_left _ hr'_res)
    refine ⟨hprop.2.2.2, hprop.2.2.1.trans href_c, ?_⟩
    by_cases hc : AssignConsistent rMinus.2.1 (encAssign s_n)
    · rw [phaseROnLeaf_of_consistent hc] at hr'_res
      dsimp only at hr'_res
      set missing := ((encAssign s_n).drop (s.length + 1)).filter
        (fun pb ↦ !hasPos rMinus.2.1 pb.1)
      set r := phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2 missing
      obtain ⟨_, hr1_eq, hr2_eq, _, _⟩ :=
        phaseRHighBranch_eq rMinus.1 rMinus.2.1 rMinus.2.2 missing
      have hmiss_gt : ∀ pb ∈ missing, encPos s < pb.1 := fun pb hpb ↦
        lt_of_mem_encAssign_drop_succ (List.mem_filter.mp hpb).1
      have hp_not_miss : encPos s ∉ assignPos missing := fun hmem ↦ by
        obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hmem
        exact (hmiss_gt (encPos s, v) hv).false
      have hp_iff : encPos s ∈ assignPos r.2.1.2.1 ↔ encPos s ∈ assignPos rMinus.2.1 := by
        dsimp only [r]; rw [hr2_eq, assignPos_append, List.mem_append]
        exact ⟨fun h ↦ h.resolve_right hp_not_miss, Or.inl⟩
      rcases hcases with ⟨hp_not, hd_eq⟩ | ⟨hp_in, hd_eq, i, hi, href_i, hmem_i⟩
      · have hp_not_r : encPos s ∉ assignPos r.2.1.2.1 := mt hp_iff.mp hp_not
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_not_r] at hr'_res
        rcases List.mem_append.mp hr'_res with hr1 | hsing
        · rw [hr1_eq] at hr1
          obtain ⟨j, hj, hfa', hd'⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 r' hr1
          refine Or.inl ⟨fun hmem ↦ ?_, hd'.trans hd_eq⟩
          rw [hfa', assignPos_append, assignPos_append, List.mem_append, List.mem_append,
            assignPos_cons, assignPos_nil, List.mem_singleton] at hmem
          rcases hmem with (h1 | h2) | h3
          · exact hp_not h1
          · obtain ⟨v, hv⟩ := mem_assignPos_iff.mp h2
            exact (hmiss_gt _ (List.take_subset _ _ hv)).false
          · dsimp only at h3; exact (hmiss_gt _ (List.getElem_mem hj)).ne h3
        · rw [List.mem_singleton.mp hsing]
          refine Or.inr ⟨mem_assignPos_iff.mpr ⟨!(s_n.getD s.length false), by
            rw [hr2_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩, rfl, n,
            Nat.lt_succ_self n, ?_, ?_⟩
          · rw [assignRefines_iff]
            intro pb hpb
            dsimp only [r]; rw [hr2_eq]
            simp only [List.append_assoc, List.mem_append]
            by_cases hpos : pb.1 ∈ assignPos rMinus.2.1
            · obtain ⟨w, hw⟩ := mem_assignPos_iff.mp hpos
              have hweq : w = pb.2 := assignConsistent_iff.mp hc (pb.1, w) hw pb
                ((List.drop_sublist _ _).subset hpb) rfl
              subst hweq; exact Or.inl hw
            · exact Or.inr (Or.inl (List.mem_filter.mpr
                ⟨hpb, by simp [hasPos_eq_false_iff.mpr hpos]⟩))
          · rw [hr2_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hp_in_r : encPos s ∈ assignPos r.2.1.2.1 := hp_iff.mpr hp_in
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_in_r h] at hr'_res
        rw [hr1_eq] at hr'_res
        obtain ⟨_, _, _, hd'⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 r' hr'_res
        refine Or.inr ⟨hprop.2.2.1.subset_assignPos hp_in, hd'.trans hd_eq, i,
          hi.trans (Nat.lt_succ_self n), hprop.2.2.1.trans href_i,
          assignRefines_iff.mp hprop.2.2.1 _ hmem_i⟩
    · rw [phaseROnLeaf_of_not_consistent hc] at hr'_res
      rw [List.mem_singleton.mp hr'_res]
      exact hcases.imp_right fun ⟨hp_in, hd_eq, i, hi, rest⟩ ↦
        ⟨hp_in, hd_eq, i, hi.trans (Nat.lt_succ_self n), rest⟩

/-- **Claim (`\label{cl_R-}`, `L636-640`)**: every `rMinus ∈ stageRMinus c capF capR n` either
does not assign `encPos (stageAnchor c)` and has `dotNu = stageNuR capR`, or assigns it and has
`dotNu = 0`. -/
theorem claim_cl_R_minus (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) {rMinus : StageLeaf} (hr : rMinus ∈ stageRMinus c capF capR n) :
    (encPos (stageAnchor c) ∉ assignPos rMinus.2.1 ∧ rMinus.2.2 = stageNuR capR) ∨
      (encPos (stageAnchor c) ∈ assignPos rMinus.2.1 ∧ rMinus.2.2 = 0) := by
  rcases (stageRMinus_inv c hF hFR n rMinus hr).2.2 with h | ⟨hp, hd, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨hp, hd⟩

/-- **Claim (`\label{cl_R}`, `L591-614`)**: exact characterization of Phase R and Phase C on any
`rMinus ∈ stageRMinus c capF capR n`. -/
theorem claim_cl_R (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR) (n : ℕ)
    {rMinus : StageLeaf} (hr : rMinus ∈ stageRMinus c capF capR n) :
    let s := stageAnchor c
    let s_n := stageWord c capF capR n
    let e_n := encAssign s_n
    let res := phaseROnLeaf e_n s.length (encPos s) (s_n.getD s.length false) rMinus
    (¬ AssignConsistent rMinus.2.1 e_n → res = ([rMinus], [], [])) ∧
      (AssignConsistent rMinus.2.1 e_n → encPos s ∈ assignPos rMinus.2.1 →
        (∀ r' ∈ res.1, r'.2.2 = rMinus.2.2) ∧
          ∃ rPlus : StageLeaf, res.2.1 = [rPlus] ∧ AssignRefines rPlus.2.1 e_n ∧
            rPlus.2.2 = rMinus.2.2 ∧ (assignPos rPlus.2.1).Nodup ∧
            ∀ (g : ℕ), ∀ rCirc ∈ (phaseCOnRLeaf g rPlus).1, rCirc.2.2 = rMinus.2.2) ∧
      (AssignConsistent rMinus.2.1 e_n → encPos s ∉ assignPos rMinus.2.1 →
        (∃ rPlus : StageLeaf, res.2.1 = [rPlus] ∧ AssignRefines rPlus.2.1 e_n ∧
          rPlus.2.2 = 2 * rMinus.2.2 ∧ (assignPos rPlus.2.1).Nodup ∧
          ∀ (g : ℕ), ∀ rCirc ∈ (phaseCOnRLeaf g rPlus).1, rCirc.2.2 = rPlus.2.2) ∧
        (∃ z ∈ res.1, (∀ p ∈ assignPos e_n, p ∈ assignPos z.2.1) ∧
          AssignRefines z.2.1 (e_n.drop (s.length + 1)) ∧
          (encPos s, !(s_n.getD s.length false)) ∈ z.2.1 ∧ z.2.2 = 0 ∧
          ∀ r' ∈ res.1, r' ≠ z → encPos s ∉ assignPos r'.2.1 ∧ r'.2.2 = rMinus.2.2)) := by
  intro s s_n e_n res
  have hR : 0 < capR := hF.trans_le hFR
  obtain ⟨hnd, href_c, hcases⟩ := stageRMinus_inv c hF hFR n rMinus hr
  have hr_nn : 0 ≤ rMinus.2.2 := by
    rcases hcases with ⟨_, heq⟩ | ⟨_, heq, _⟩
    · exact heq ▸ stageNuR_nonneg hR
    · exact heq.ge
  have hsn_ext := stageWord_ext (c := c) hF hFR n
  have hbit_eq : s_n.getD s.length false = s_n[s.length]'hsn_ext.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn_ext.2, Option.getD_some]
  refine ⟨fun hnc ↦ phaseROnLeaf_of_not_consistent hnc, fun hc hp_in ↦ ?_,
    fun hc hp_not ↦ ?_⟩
  · have hexp := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s)
      (s_n.getD s.length false) hr_nn
    set missing := (e_n.drop (s.length + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1)
    set r := phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2 missing
    obtain ⟨u', hr1_eq, hr2_eq, _, _⟩ :=
      phaseRHighBranch_eq rMinus.1 rMinus.2.1 rMinus.2.2 missing
    have hp_in_r : encPos s ∈ assignPos r.2.1.2.1 := by
      dsimp only [r]; rw [hr2_eq, assignPos_append, List.mem_append]; exact Or.inl hp_in
    have hres_eq : res = (r.1, [r.2.1], r.2.2) := by
      dsimp only [res]; rw [phaseROnLeaf_of_consistent hc]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_in_r h, hr2_eq]
    have hr'_spec : ∀ r' ∈ r.1, r'.2.2 = rMinus.2.2 := fun r' hr' ↦ by
      rw [hr1_eq] at hr'
      obtain ⟨_, _, _, h⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 r' hr'
      exact h
    have hmem_rp : r.2.1 ∈ res.2.1 := by rw [hres_eq]; exact List.mem_singleton_self _
    have hprop_rp := hexp.mem_leaves_props hnd hr_nn (List.mem_append_right _ hmem_rp)
    have href_rp : AssignRefines r.2.1.2.1 e_n := by
      rw [assignRefines_iff]
      intro ⟨p, v⟩ hpb
      dsimp only [r]; rw [hr2_eq]
      rcases mem_encAssign_iff.mp hpb with ⟨i, hi, rfl, rfl⟩
      rcases lt_trichotomy i s.length with his | rfl | hsi
      · apply List.mem_append_left
        apply assignRefines_iff.mp
          (href_c.trans (assignRefines_stringAssign_encAssign_stageAnchor c))
        have hs_take : s_n.take i = s.take i := by
          obtain ⟨t, ht⟩ := hsn_ext.1
          dsimp only [s, s_n]; rw [← ht, List.take_append_of_le_length his.le]
        rw [hs_take, (hsn_ext.1.getElem his).symm]
        exact mem_encAssign_iff.mpr ⟨i, his, rfl, rfl⟩
      · apply List.mem_append_left
        have htake_s : s_n.take s.length = s := by
          obtain ⟨t, ht⟩ := hsn_ext.1; dsimp only [s, s_n]; rw [← ht, List.take_left' rfl]
        have hmem_s : (encPos s, s_n[s.length]'hsn_ext.2) ∈ e_n := by
          have h0 := mem_encAssign_iff.mpr ⟨s.length, hsn_ext.2, rfl, rfl⟩
          rwa [htake_s] at h0
        obtain ⟨w, hw⟩ := mem_assignPos_iff.mp hp_in
        have hweq : w = s_n[s.length] :=
          assignConsistent_iff.mp hc (encPos s, w) hw _ hmem_s rfl
        rw [htake_s]; subst hweq; exact hw
      · have hmem_drop : (encPos (s_n.take i), s_n[i]) ∈ e_n.drop (s.length + 1) :=
          mem_encAssign_drop_iff.mpr ⟨i, hi, hsi, rfl⟩
        by_cases hpos : encPos (s_n.take i) ∈ assignPos rMinus.2.1
        · obtain ⟨w, hw⟩ := mem_assignPos_iff.mp hpos
          have hweq : w = s_n[i] := assignConsistent_iff.mp hc _ hw _
            (mem_encAssign_iff.mpr ⟨i, hi, rfl, rfl⟩) rfl
          subst hweq; exact List.mem_append_left _ hw
        · exact List.mem_append_right _ (List.mem_filter.mpr
            ⟨hmem_drop, by simp [hasPos_eq_false_iff.mpr hpos]⟩)
    refine ⟨by rw [hres_eq]; exact hr'_spec, r.2.1, by rw [hres_eq], href_rp, by rw [hr2_eq],
      hprop_rp.2.2.2, fun g rCirc hfC ↦ ?_⟩
    have hrem_nd : ((List.range g).filter (fun p ↦ !hasPos r.2.1.2.1 p)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hrem_disj : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos r.2.1.2.1 p),
        p ∉ assignPos r.2.1.2.1 := fun p hp ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
    have hce := (phaseCBranchEven_spec r.2.1.1 r.2.1.2.1 hprop_rp.2.1 _ hrem_nd hrem_disj).2 rCirc
      (by simpa [phaseCOnRLeaf_def] using hfC)
    exact hce.2.trans (by rw [hr2_eq])
  · have hexp := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s)
      (s_n.getD s.length false) hr_nn
    set missing := (e_n.drop (s.length + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1)
    set r := phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2 missing
    obtain ⟨u', hr1_eq, hr2_eq, _, _⟩ :=
      phaseRHighBranch_eq rMinus.1 rMinus.2.1 rMinus.2.2 missing
    have hmiss_gt : ∀ pb ∈ missing, encPos s < pb.1 := fun pb hpb ↦
      lt_of_mem_encAssign_drop_succ (List.mem_filter.mp hpb).1
    have hp_not_miss : encPos s ∉ assignPos missing := fun hmem ↦ by
      obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hmem
      exact (hmiss_gt (encPos s, v) hv).false
    have hp_not_r : encPos s ∉ assignPos r.2.1.2.1 := by
      dsimp only [r]; rw [hr2_eq, assignPos_append, List.mem_append]
      rintro (h | h)
      · exact hp_not h
      · exact hp_not_miss h
    let vAnc := s_n.getD s.length false
    let z : StageLeaf := (r.2.1.1 ++ [!vAnc], r.2.1.2.1 ++ [(encPos s, !vAnc)], 0)
    let rPlus : StageLeaf :=
      (r.2.1.1 ++ [vAnc], r.2.1.2.1 ++ [(encPos s, vAnc)], 2 * r.2.1.2.2)
    have hres_eq : res.1 = r.1 ++ [z] ∧ res.2.1 = [rPlus] := by
      dsimp only [res]; rw [phaseROnLeaf_of_consistent hc]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_not_r]
      exact ⟨rfl, rfl⟩
    have hmem_rp : rPlus ∈ res.2.1 := by rw [hres_eq.2]; exact List.mem_singleton_self _
    have hprop_rp := hexp.mem_leaves_props hnd hr_nn (List.mem_append_right _ hmem_rp)
    have href_drop : ∀ fa0 : FiniteAssignment, AssignRefines (r.2.1.2.1 ++ fa0)
        (e_n.drop (s.length + 1)) := fun fa0 ↦ by
      rw [assignRefines_iff]; intro pb hpb
      dsimp only [r]; rw [hr2_eq]
      simp only [List.append_assoc, List.mem_append]
      by_cases hpos : pb.1 ∈ assignPos rMinus.2.1
      · obtain ⟨w, hw⟩ := mem_assignPos_iff.mp hpos
        have hweq : w = pb.2 := assignConsistent_iff.mp hc _ hw _
          ((List.drop_sublist _ _).subset hpb) rfl
        subst hweq; exact Or.inl hw
      · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hpb, by simp [hasPos_eq_false_iff.mpr hpos]⟩))
    have href_rp : AssignRefines rPlus.2.1 e_n := by
      rw [assignRefines_iff]; intro ⟨p, v⟩ hpb
      rcases mem_encAssign_iff.mp hpb with ⟨i, hi, rfl, rfl⟩
      rcases lt_trichotomy i s.length with his | rfl | hsi
      · dsimp only [rPlus, r]; rw [hr2_eq, List.append_assoc, List.mem_append]; left
        apply assignRefines_iff.mp
          (href_c.trans (assignRefines_stringAssign_encAssign_stageAnchor c))
        have hs_take : s_n.take i = s.take i := by
          obtain ⟨t, ht⟩ := hsn_ext.1
          dsimp only [s, s_n]; rw [← ht, List.take_append_of_le_length his.le]
        rw [hs_take, (hsn_ext.1.getElem his).symm]
        exact mem_encAssign_iff.mpr ⟨i, his, rfl, rfl⟩
      · have htake_s : s_n.take s.length = s := by
          obtain ⟨t, ht⟩ := hsn_ext.1; dsimp only [s, s_n]; rw [← ht, List.take_left' rfl]
        rw [htake_s, ← hbit_eq]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact assignRefines_iff.mp (href_drop [(encPos s, vAnc)]) _
          (mem_encAssign_drop_iff.mpr ⟨i, hi, hsi, rfl⟩)
    refine ⟨⟨rPlus, hres_eq.2, href_rp, by dsimp only [rPlus, r]; rw [hr2_eq], hprop_rp.2.2.2,
      fun g rCirc hfC ↦ ?_⟩, ?_⟩
    · have hrem_nd : ((List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have hrem_disj : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p),
          p ∉ assignPos rPlus.2.1 := fun p hp ↦
        hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
      exact ((phaseCBranchEven_spec rPlus.1 rPlus.2.1 hprop_rp.2.1 _ hrem_nd hrem_disj).2 rCirc
        (by simpa [phaseCOnRLeaf_def] using hfC)).2
    · refine ⟨z, by rw [hres_eq.1]; exact List.mem_append_right _ (List.mem_singleton_self _),
          ?_, href_drop _, List.mem_append_right _ (List.mem_singleton_self _), rfl,
          fun r' hr' hne ↦ ?_⟩
      · intro p hp
        obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hp
        rcases mem_encAssign_iff.mp hv with ⟨i, hi, rfl, rfl⟩
        rcases lt_trichotomy i s.length with his | rfl | hsi
        · dsimp only [z, r]; rw [hr2_eq, assignPos_append, assignPos_append, List.mem_append,
            List.mem_append]; left; left
          have hpos_i : encPos (s_n.take i) ∈ assignPos (encAssign s) := by
            have hs_take : s_n.take i = s.take i := by
              obtain ⟨t, ht⟩ := hsn_ext.1
              dsimp only [s, s_n]; rw [← ht, List.take_append_of_le_length his.le]
            rw [hs_take]
            exact mem_assignPos_iff.mpr ⟨s[i], mem_encAssign_iff.mpr ⟨i, his, rfl, rfl⟩⟩
          exact (href_c.trans (assignRefines_stringAssign_encAssign_stageAnchor c)).subset_assignPos
            hpos_i
        · have htake_s : s_n.take s.length = s := by
            obtain ⟨t, ht⟩ := hsn_ext.1; dsimp only [s, s_n]; rw [← ht, List.take_left' rfl]
          rw [htake_s]; exact mem_assignPos_iff.mpr ⟨!vAnc, List.mem_append_right _ (by simp)⟩
        · exact (href_drop [(encPos s, !vAnc)]).subset_assignPos
            (mem_assignPos_iff.mpr ⟨s_n[i], mem_encAssign_drop_iff.mpr ⟨i, hi, hsi, rfl⟩⟩)
      · rw [hres_eq.1] at hr'
        rcases List.mem_append.mp hr' with hr1 | hsing
        · rw [hr1_eq] at hr1
          obtain ⟨j, hj, hfa', hd'⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 r' hr1
          refine ⟨fun hmem ↦ ?_, hd'⟩
          rw [hfa', assignPos_append, assignPos_append, List.mem_append, List.mem_append,
            assignPos_cons, assignPos_nil, List.mem_singleton] at hmem
          rcases hmem with (h1 | h2) | h3
          · exact hp_not h1
          · obtain ⟨v, hv⟩ := mem_assignPos_iff.mp h2
            exact (hmiss_gt _ (List.take_subset _ _ hv)).false
          · dsimp only at h3; exact (hmiss_gt _ (List.getElem_mem hj)).ne h3
        · exact absurd (List.mem_singleton.mp hsing) hne

lemma le_stageGridBound (leaves : List StageLeaf) (cLen : ℕ) :
    cLen ≤ stageGridBound leaves cLen ∧
      ∀ l ∈ leaves, assignMaxPosSucc l.2.1 ≤ stageGridBound leaves cLen := by
  have hgen : ∀ (xs : List StageLeaf) (acc : ℕ),
      acc ≤ xs.foldl (fun a l ↦ max a (assignMaxPosSucc l.2.1)) acc ∧
        ∀ l ∈ xs, assignMaxPosSucc l.2.1 ≤
          xs.foldl (fun a l ↦ max a (assignMaxPosSucc l.2.1)) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc (assignMaxPosSucc x.2.1))
      refine ⟨(le_max_left _ _).trans h1, fun l hl ↦ ?_⟩
      rcases List.mem_cons.mp hl with rfl | hxs
      · exact (le_max_right _ _).trans h1
      · exact h2 l hxs
  rw [stageGridBound_def]
  exact hgen leaves cLen

lemma stageGrid_stageZ_lt (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    ∀ z ∈ stageZ c capF capR n, ∀ pb ∈ z, pb.1 < stageGrid c capF capR n := by
  have hR : 0 < capR := hF.trans_le hFR
  intro z hz pb hpb
  rw [stageZ_def, List.mem_map] at hz
  obtain ⟨rMinus, hrM, rfl⟩ := hz
  have hrM_mem := (List.mem_filter.mp hrM).1
  obtain ⟨hnd, _, hcases⟩ := stageRMinus_inv c hF hFR n rMinus hrM_mem
  have hr_nn : 0 ≤ rMinus.2.2 := by
    rcases hcases with ⟨_, heq⟩ | ⟨_, heq, _⟩
    · exact heq ▸ stageNuR_nonneg hR
    · exact heq.ge
  let s := stageAnchor c
  let s_n := stageWord c capF capR n
  let res := phaseROnLeaf (encAssign s_n) s.length (encPos s) (s_n.getD s.length false) rMinus
  have hexp := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s)
    (s_n.getD s.length false) hr_nn
  have hle_grid : ∀ l ∈ res.1 ++ res.2.1,
      assignMaxPosSucc l.2.1 ≤ stageGrid c capF capR n := fun l hl ↦ by
    rw [stageGrid_def]
    refine (le_stageGridBound _ c.length).2 l ?_
    rcases List.mem_append.mp hl with h1 | h2
    · apply List.mem_append_left
      apply List.mem_append_right
      rw [stageRPrime_def]; dsimp only; rw [stagePhaseR_def]
      exact List.mem_flatMap.mpr ⟨res, List.mem_map.mpr ⟨rMinus, hrM_mem, rfl⟩, h1⟩
    · apply List.mem_append_right
      rw [stageRPlus_def]; dsimp only; rw [stagePhaseR_def]
      exact List.mem_flatMap.mpr ⟨res, List.mem_map.mpr ⟨rMinus, hrM_mem, rfl⟩, h2⟩
  have hne : res.1 ++ res.2.1 ≠ [] := by
    by_cases hc : AssignConsistent rMinus.2.1 (encAssign s_n)
    · dsimp only [res]; rw [phaseROnLeaf_of_consistent hc]
      intro hnil
      simp only [List.append_eq_nil_iff] at hnil
      split_ifs at hnil <;> simp at hnil
    · dsimp only [res]; rw [phaseROnLeaf_of_not_consistent hc]; simp
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
  have href := (hexp.mem_leaves_props hnd hr_nn hl).2.2.1
  exact (lt_assignMaxPosSucc (assignRefines_iff.mp href pb hpb)).trans_le (hle_grid l hl)

/-- **Lemma (`\label{lem_Z|f+}`, `L663-690`)**: conditional measure of `Z̃` given `fa(f⁺)` is at
most `stageNuF capF / stageThresh capR`, so any `fCirc ∈ F^\circ | f⁺` refining some `z ∈ Z`
attains `dotNu ≥ stageThresh capR`. -/
theorem lemma_Z_cond_f_plus (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) {fPlus : StageLeaf} (hfPlus : fPlus ∈ stageFPlus c capF capR n) :
    fairCoinMeasure ((⋃ z ∈ stageZ c capF capR n, assignCyl z) ∩ assignCyl fPlus.2.1) ≤
      ENNReal.ofReal ((stageNuF capF / stageThresh capR : ℚ) : ℝ) *
        fairCoinMeasure (assignCyl fPlus.2.1) ∧
    (∀ g : ℕ, (∀ z ∈ stageZ c capF capR n, ∀ pb ∈ z, pb.1 < g) →
      condMeasZ (stageZ c capF capR n) fPlus.2.1 g ≤ stageNuF capF / stageThresh capR) ∧
    (∀ g : ℕ, (∀ z ∈ stageZ c capF capR n, ∀ pb ∈ z, pb.1 < g) →
      0 < countZCompletions (stageZ c capF capR n) fPlus.2.1
        ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)) →
      ∀ fCirc ∈ (phaseCOnFLeaf g (stageZ c capF capR n) fPlus).1,
        (∃ z ∈ stageZ c capF capR n, AssignRefines fCirc.2.1 z) →
        stageThresh capR ≤ fCirc.2.2) := by
  have hR : 0 < capR := hF.trans_le hFR
  let s := stageAnchor c
  let s_n := stageWord c capF capR n
  let e_n := encAssign s_n
  let Z := stageZ c capF capR n
  rw [stageFPlus_def, stagePhaseF_def] at hfPlus
  obtain ⟨rF, hrF, hfPlus_r⟩ := List.mem_flatMap.mp hfPlus
  obtain ⟨fMinus, hfMinus, rfl⟩ := List.mem_map.mp hrF
  have hclF := claim_cl_F c hF hFR n hfMinus
  have hcF : AssignConsistent fMinus.2.1 e_n := by
    by_contra hnc
    rw [(hclF.1 hnc)] at hfPlus_r
    simp at hfPlus_r
  obtain ⟨fPlus', hfp_eq, heqv_fp, href_fp, hnu_fp, hnd_fp⟩ := hclF.2.2.1 hcF
  rw [hfp_eq, List.mem_singleton] at hfPlus_r
  subst hfPlus_r
  have hsn_ext := stageWord_ext (c := c) hF hFR n
  let I : Finset ℕ := (Finset.range n).filter
    (fun i ↦ (stageWord c capF capR i).getD s.length false ≠ s_n.getD s.length false)
  have hsub : (⋃ z ∈ Z, assignCyl z) ∩ assignCyl fPlus.2.1 ⊆
      ⋃ i ∈ I, assignCyl ((encAssign (stageWord c capF capR i)).drop (s.length + 1)) ∩
        assignCyl fPlus.2.1 := by
    intro α ⟨hαZ, hαf⟩
    obtain ⟨z, hz, hαz⟩ := Set.mem_iUnion₂.mp hαZ
    dsimp only [Z] at hz
    rw [stageZ_def, List.mem_map] at hz
    obtain ⟨rMinus, hrM, rfl⟩ := hz
    obtain ⟨hrM_mem, hrM_zero⟩ := List.mem_filter.mp hrM
    have hrM_z : rMinus.2.2 = 0 := of_decide_eq_true hrM_zero
    obtain ⟨_, _, hcases⟩ := stageRMinus_inv c hF hFR n rMinus hrM_mem
    rcases hcases with ⟨_, hnu⟩ | ⟨_, _, i, hi, href_i, hmem_i⟩
    · have hnu_pos : 0 < stageNuR capR := by rw [stageNuR_def]; positivity
      exact False.elim (hnu_pos.ne' (hnu.symm.trans hrM_z))
    · have hs_take : s_n.take s.length = s := by
        obtain ⟨t, ht⟩ := hsn_ext.1; dsimp only [s, s_n]; rw [← ht, List.take_left' rfl]
      have hα_s : α (encPos s) = s_n[s.length]'hsn_ext.2 := by
        have hmem_en : (encPos s, s_n[s.length]'hsn_ext.2) ∈ e_n := by
          have h0 := mem_encAssign_iff.mpr ⟨s.length, hsn_ext.2, rfl, rfl⟩
          rwa [hs_take] at h0
        exact mem_assignCyl_iff.mp hαf _ (assignRefines_iff.mp href_fp _ hmem_en)
      have hα_neg : α (encPos s) = !(stageWord c capF capR i).getD s.length false :=
        mem_assignCyl_iff.mp hαz _ hmem_i
      have hbit_sn : s_n.getD s.length false = s_n[s.length]'hsn_ext.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn_ext.2, Option.getD_some]
      have hne_bit : (stageWord c capF capR i).getD s.length false ≠ s_n.getD s.length false := by
        intro heqb
        rw [hα_s, ← hbit_sn, heqb] at hα_neg
        cases s_n.getD s.length false <;> simp at hα_neg
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne_bit⟩,
        href_i.assignCyl_subset hαz, hαf⟩
  have hmeas_term : ∀ i ∈ I,
      fairCoinMeasure (assignCyl ((encAssign (stageWord c capF capR i)).drop (s.length + 1)) ∩
        assignCyl fPlus.2.1) =
        fairCoinMeasure (assignCyl fPlus.2.1) *
          ((2 : ℝ≥0∞) ^ (s.length + 1) *
            (2 : ℝ≥0∞)⁻¹ ^ (stageWord c capF capR i).length) := by
    intro i hi
    have hsi_ext := stageWord_ext (c := c) hF hFR i
    let s_i := stageWord c capF capR i
    let h_i := (encAssign s_i).drop (s.length + 1)
    have hnd_hi : (assignPos h_i).Nodup := nodup_assignPos_drop (nodup_assignPos_encAssign s_i)
    have hdisj_pos : ∀ x ∈ assignPos fPlus.2.1, x ∉ assignPos h_i := by
      intro x hxf hxh
      rw [heqv_fp.mem_assignPos_iff, assignPos_append, List.mem_append] at hxf
      obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hxh
      obtain ⟨j, hj, hle_j, hjp⟩ := mem_encAssign_drop_iff.mp hv
      rcases hxf with hxc | hxn
      · obtain ⟨w, hw⟩ := mem_assignPos_iff.mp hxc
        have hlt_c := (mem_stringAssign_iff.mp hw).1
        have hlt_x := lt_of_mem_encAssign_drop_succ hv
        have hcs := length_le_encPos_stageAnchor c
        dsimp only [s] at hlt_x
        omega
      · obtain ⟨w, hw⟩ := mem_assignPos_iff.mp hxn
        obtain ⟨k, hk, _, hkp⟩ := mem_encAssign_drop_iff.mp hw
        have hpos : encPos (s_n.take k) = encPos (s_i.take j) :=
          (Prod.mk.inj hkp).1.trans (Prod.mk.inj hjp).1.symm
        have heq_w := encPos_injective hpos
        have hlen := congr_arg List.length heq_w
        rw [List.length_take, Nat.min_eq_left hk.le, List.length_take,
          Nat.min_eq_left hj.le] at hlen
        have hne_b := (Finset.mem_filter.mp hi).2
        apply hne_b
        have hs_lt_j : s.length < j := hle_j
        have hs_lt_k : s.length < k := hlen ▸ hs_lt_j
        have hs_lt_j' : s.length < (s_i.take j).length := by
          rw [List.length_take, Nat.min_eq_left hj.le]; exact hs_lt_j
        have hs_lt_k' : s.length < (s_n.take k).length := by
          rw [List.length_take, Nat.min_eq_left hk.le]; exact hs_lt_k
        have h1 : (s_i.take j).getD s.length false = s_i.getD s.length false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hs_lt_j', List.getElem?_eq_getElem hsi_ext.2,
            List.getElem_take]
        have h2 : (s_n.take k).getD s.length false = s_n.getD s.length false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hs_lt_k', List.getElem?_eq_getElem hsn_ext.2,
            List.getElem_take]
        rw [← h1, ← h2, ← heq_w]
    have hnd_app : (assignPos (fPlus.2.1 ++ h_i)).Nodup := by
      rw [assignPos_append, List.nodup_append]
      exact ⟨hnd_fp, hnd_hi, fun x hx y hy heq ↦ hdisj_pos x hx (heq ▸ hy)⟩
    rw [Set.inter_comm, ← assignCyl_append, fairCoinMeasure_assignCyl hnd_app,
      fairCoinMeasure_assignCyl hnd_fp, List.length_append, pow_add]
    congr 1
    dsimp only [h_i]
    rw [List.length_drop, length_encAssign]
    have hmul_cancel : (2 : ℝ≥0∞) ^ (s.length + 1) * (2 : ℝ≥0∞)⁻¹ ^ (s.length + 1) = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofNat_ne_top, one_pow]
    have hsplit : (2 : ℝ≥0∞)⁻¹ ^ s_i.length =
        (2 : ℝ≥0∞)⁻¹ ^ (s_i.length - (s.length + 1)) * (2 : ℝ≥0∞)⁻¹ ^ (s.length + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hsi_ext.2]
    rw [hsplit, mul_left_comm, hmul_cancel, mul_one]
  have hmeas_union :
      fairCoinMeasure ((⋃ z ∈ Z, assignCyl z) ∩ assignCyl fPlus.2.1) ≤
        ENNReal.ofReal ((stageNuF capF / stageThresh capR : ℚ) : ℝ) *
          fairCoinMeasure (assignCyl fPlus.2.1) := by
    have h1 := (MeasureTheory.measure_mono hsub).trans
      (MeasureTheory.measure_biUnion_finset_le (μ := fairCoinMeasure) I fun i ↦
        assignCyl ((encAssign (stageWord c capF capR i)).drop (s.length + 1)) ∩
          assignCyl fPlus.2.1)
    have hsum_eq :
        ∑ i ∈ I, fairCoinMeasure
            (assignCyl ((encAssign (stageWord c capF capR i)).drop (s.length + 1)) ∩
              assignCyl fPlus.2.1) =
          fairCoinMeasure (assignCyl fPlus.2.1) * (2 : ℝ≥0∞) ^ (s.length + 1) *
            ∑ i ∈ I, (2 : ℝ≥0∞)⁻¹ ^ (stageWord c capF capR i).length := by
      rw [Finset.sum_congr rfl hmeas_term, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
    have hsum_le : ∑ i ∈ I, (2 : ℝ≥0∞)⁻¹ ^ (stageWord c capF capR i).length ≤
        ∑ i ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (stageWord c capF capR i).length :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsum_mstr :
        ∑ i ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (stageWord c capF capR i).length =
          fairCoinMeasure (⋃ i ∈ Finset.range n,
            PiNat.wordCylinder (stageWord c capF capR i)) := by
      rw [MeasureTheory.measure_biUnion_finset (μ := fairCoinMeasure)
        (f := fun i ↦ PiNat.wordCylinder (stageWord c capF capR i))]
      · refine Finset.sum_congr rfl fun i _ ↦ (fairCoinMeasure_wordCylinder _).symm
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [stageWord_def, stageWord_def]
        exact disjoint_wordCylinder_stageMStr
          (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) hij
      · intro _ _; exact PiNat.measurableSet_wordCylinder _
    have hville : fairCoinMeasure (⋃ i ∈ Finset.range n,
          PiNat.wordCylinder (stageWord c capF capR i)) ≤
        ENNReal.ofReal (1 / (stageHeight c capF capR : ℝ)) := by
      simp_rw [stageWord_def]
      exact fairCoinMeasure_biUnion_stageMStr_le
        (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) n
    have hcoef : (2 : ℝ≥0∞) ^ (s.length + 1) *
          ENNReal.ofReal (1 / (stageHeight c capF capR : ℝ)) =
        ENNReal.ofReal ((stageNuF capF / stageThresh capR : ℚ) : ℝ) := by
      have hpow_cast : (2 : ℝ≥0∞) ^ (s.length + 1) = ENNReal.ofReal ((2 : ℝ) ^ (s.length + 1)) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
      rw [hpow_cast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrat : ((2 : ℚ) ^ (s.length + 1) : ℚ) * (1 / stageHeight c capF capR) =
          stageNuF capF / stageThresh capR := by
        rw [stageHeight_def, stageThresh_def, stageNuF_def]
        have h2 : (2 : ℚ) ^ s.length ≠ 0 := by positivity
        field_simp [hF.ne', hR.ne', h2]
        dsimp only [s]; rw [pow_succ']
      have hrat_r := congr_arg (fun q : ℚ ↦ (q : ℝ)) hrat
      push_cast at hrat_r ⊢
      exact hrat_r
    refine h1.trans ?_
    rw [hsum_eq, mul_assoc (fairCoinMeasure (assignCyl fPlus.2.1)) ((2 : ℝ≥0∞) ^ (s.length + 1))]
    calc fairCoinMeasure (assignCyl fPlus.2.1) *
            ((2 : ℝ≥0∞) ^ (s.length + 1) *
              ∑ i ∈ I, (2 : ℝ≥0∞)⁻¹ ^ (stageWord c capF capR i).length)
        ≤ fairCoinMeasure (assignCyl fPlus.2.1) *
            ((2 : ℝ≥0∞) ^ (s.length + 1) *
              ENNReal.ofReal (1 / (stageHeight c capF capR : ℝ))) := by
          gcongr; exact (hsum_le.trans hsum_mstr.le).trans hville
      _ = ENNReal.ofReal ((stageNuF capF / stageThresh capR : ℚ) : ℝ) *
            fairCoinMeasure (assignCyl fPlus.2.1) := by rw [hcoef, mul_comm]
  have hmeas_pos : 0 < fairCoinMeasure (assignCyl fPlus.2.1) := by
    rw [fairCoinMeasure_assignCyl hnd_fp]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  have hmeas_ne_top : fairCoinMeasure (assignCyl fPlus.2.1) ≠ ⊤ := by
    rw [fairCoinMeasure_assignCyl hnd_fp]
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  have hle_rat_of : ∀ g : ℕ, (∀ z ∈ Z, ∀ pb ∈ z, pb.1 < g) →
      condMeasZ Z fPlus.2.1 g ≤ stageNuF capF / stageThresh capR := fun g hg ↦ by
    have hcm := (condMeasZ_eq_fairCoinMeasure Z fPlus.2.1 g hnd_fp hg).1
    rw [hcm] at hmeas_union
    have hle_ofReal :
        ENNReal.ofReal ((condMeasZ Z fPlus.2.1 g : ℚ) : ℝ) ≤
          ENNReal.ofReal ((stageNuF capF / stageThresh capR : ℚ) : ℝ) :=
      (ENNReal.mul_le_mul_iff_left hmeas_pos.ne' hmeas_ne_top).mp
        (by simpa [mul_comm] using hmeas_union)
    have hrhs_nn : 0 ≤ ((stageNuF capF / stageThresh capR : ℚ) : ℝ) := by
      rw [Rat.cast_nonneg, stageNuF_def, stageThresh_def]; positivity
    exact Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_ofReal)
  refine ⟨hmeas_union, hle_rat_of, fun g hg hpos fCirc hfCirc ⟨z, hz, href⟩ ↦ ?_⟩
  have hle_rat := hle_rat_of g hg
  have hval := (hclF.2.2.2 g Z fPlus (by rw [hfp_eq]; exact List.mem_singleton_self _)
    hpos fCirc hfCirc).1 ⟨z, hz, href⟩
  have hcm_pos : 0 < condMeasZ Z fPlus.2.1 g := by
    rw [condMeasZ_def]
    exact div_pos (Nat.cast_pos.mpr hpos) (by positivity)
  have hT_pos : 0 < stageThresh capR := by rw [stageThresh_def]; positivity
  rw [hval, hnu_fp]
  exact (le_div_iff₀ hcm_pos).mpr ((mul_le_mul_of_nonneg_left hle_rat hT_pos.le).trans_eq
    (by field_simp [hT_pos.ne']))

end StageClaimsPart2

section StageComputability

/-- Computing `stageGridBound` is primitive recursive. -/
theorem primrec_stageGridBound :
    Primrec (fun q : List StageLeaf × ℕ ↦ stageGridBound q.1 q.2) := by
  have hop : Primrec₂ (fun (_ : List StageLeaf × ℕ) (x : ℕ × StageLeaf) ↦
      max x.1 (assignMaxPosSucc x.2.2.1)) :=
    Primrec₂.mk <| Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_assignMaxPosSucc.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.snd))))
  exact (Primrec.list_foldl Primrec.fst Primrec.snd hop).of_eq fun _ ↦
    (stageGridBound_def _ _).symm

private lemma primrec_stageMakeExitWords :
    Primrec (fun x : (ℕ × ℚ × ℚ) × StageLeaf × StageLeaf ↦
      (x.2.1.1, x.2.2.1, wordOfAssign x.1.1 x.2.1.2.1)) := by
  have hf : Primrec (fun x : (ℕ × ℚ × ℚ) × StageLeaf × StageLeaf ↦ x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun x : (ℕ × ℚ × ℚ) × StageLeaf × StageLeaf ↦ x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hw := primrec₂_wordOfAssign.comp
    (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp hf))
  exact ((Primrec.fst.comp hf).pair ((Primrec.fst.comp hr).pair hw)).of_eq fun _ ↦ rfl

private lemma primrec_stageMakeExitSingleton :
    Primrec (fun p : (List Bool × List Bool × List Bool) × (ℚ × ℚ) ↦
      [(p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2)]) :=
  (Primrec.list_cons.comp
    ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
    (Primrec.const ([] : List StageExit))).of_eq fun _ ↦ rfl

private lemma computable_stageMakeExitItem :
    Computable (fun x : (ℕ × ℚ × ℚ) × StageLeaf × StageLeaf ↦
      [(x.2.1.1, x.2.2.1, wordOfAssign x.1.1 x.2.1.2.1,
        x.1.2.1 + x.2.1.2.2, x.1.2.2 + x.2.2.2.2)]) := by
  have hmuF : Computable (fun x : (ℕ × ℚ × ℚ) × StageLeaf × StageLeaf ↦
      x.1.2.1 + x.2.1.2.2) :=
    computable_rat_add.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.snd)))
  have hmuR : Computable (fun x : (ℕ × ℚ × ℚ) × StageLeaf × StageLeaf ↦
      x.1.2.2 + x.2.2.2.2) :=
    computable_rat_add.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact (primrec_stageMakeExitSingleton.to_comp.comp
    (primrec_stageMakeExitWords.to_comp.pair (hmuF.pair hmuR))).of_eq fun _ ↦ rfl

private lemma computable_stageMakeExitBody :
    Computable₂ (fun (q : (ℕ × ℚ × ℚ) × (List StageLeaf × List StageLeaf)) (fCirc : StageLeaf) ↦
      Option.casesOn (motive := fun _ ↦ List StageExit)
        (q.2.2.find? (fun rCirc ↦ assignEquivBool fCirc.2.1 rCirc.2.1))
        [] fun rCirc ↦
        [(fCirc.1, rCirc.1, wordOfAssign q.1.1 fCirc.2.1,
          q.1.2.1 + fCirc.2.2, q.1.2.2 + rCirc.2.2)]) := by
  refine Computable₂.mk ?_
  have hrc : Primrec (fun p : ((ℕ × ℚ × ℚ) × (List StageLeaf × List StageLeaf)) × StageLeaf ↦
      p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hpred : Primrec₂ (fun (p : ((ℕ × ℚ × ℚ) × (List StageLeaf × List StageLeaf)) × StageLeaf)
      (rCirc : StageLeaf) ↦ assignEquivBool p.2.2.1 rCirc.2.1) :=
    Primrec₂.mk <| primrec₂_assignEquivBool.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hfind := (Primrec.list_find? hrc hpred).to_comp
  have hnone : Computable (fun _ : ((ℕ × ℚ × ℚ) × (List StageLeaf × List StageLeaf)) × StageLeaf ↦
      ([] : List StageExit)) := Computable.const []
  have hsome : Computable₂ (fun (p : ((ℕ × ℚ × ℚ) × (List StageLeaf × List StageLeaf)) × StageLeaf)
      (rCirc : StageLeaf) ↦
      [(p.2.1, rCirc.1, wordOfAssign p.1.1.1 p.2.2.1,
        p.1.1.2.1 + p.2.2.2, p.1.1.2.2 + rCirc.2.2)]) :=
    Computable₂.mk <| (computable_stageMakeExitItem.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))).of_eq fun _ ↦ rfl
  exact (Computable.option_casesOn hfind hnone hsome).of_eq fun _ ↦ rfl

/-- Computing `stageMakeExits` is computable. -/
theorem computable_stageMakeExits :
    Computable (fun q : (ℕ × ℚ × ℚ) × (List StageLeaf × List StageLeaf) ↦
      stageMakeExits q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) :=
  (computable_list_flatMap (Computable.fst.comp Computable.snd)
    computable_stageMakeExitBody).of_eq fun _ ↦ (stageMakeExits_def _ _ _ _ _).symm

private lemma computable_list_flatMap_fst {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List (List β × γ)} (hf : Computable f) :
    Computable (fun a ↦ (f a).flatMap Prod.fst) :=
  Primrec.list_flatten.to_comp.comp
    (Computable.list_map hf (Primrec.fst.comp Primrec.snd).to_comp.to₂)

private lemma computable_list_flatMap_snd {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List (β × List γ)} (hf : Computable f) :
    Computable (fun a ↦ (f a).flatMap Prod.snd) :=
  Primrec.list_flatten.to_comp.comp
    (Computable.list_map hf (Primrec.snd.comp Primrec.snd).to_comp.to₂)

/-- Computing `stagePhaseF` is computable. -/
theorem computable_stagePhaseF :
    Computable (fun q : (FiniteAssignment × ℕ) × List StageLeaf ↦
      stagePhaseF q.1.1 q.1.2 q.2) := by
  let Q := (FiniteAssignment × ℕ) × List StageLeaf
  have hfRes : Computable (fun q : Q ↦ q.2.map (phaseFOnLeaf q.1.1 q.1.2)) :=
    Computable.list_map Computable.snd
      (primrec_phaseFOnLeaf.to_comp.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have h1 := computable_list_flatMap_fst hfRes
  have h2 := Primrec.list_flatten.to_comp.comp
    (Computable.list_map hfRes (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to_comp.to₂)
  have h3 := Primrec.list_flatten.to_comp.comp
    (Computable.list_map hfRes (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to_comp.to₂)
  exact (h1.pair (h2.pair h3)).of_eq fun _ ↦ (stagePhaseF_def _ _ _).symm

/-- Computing `stagePhaseR` is computable. -/
theorem computable_stagePhaseR :
    Computable (fun q : (FiniteAssignment × ℕ × ℕ × Bool) × List StageLeaf ↦
      stagePhaseR q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let Q := (FiniteAssignment × ℕ × ℕ × Bool) × List StageLeaf
  have hrRes : Computable (fun q : Q ↦
      q.2.map (phaseROnLeaf q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)) :=
    Computable.list_map Computable.snd
      (computable_phaseROnLeaf.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have h1 := computable_list_flatMap_fst hrRes
  have h2 := Primrec.list_flatten.to_comp.comp
    (Computable.list_map hrRes (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to_comp.to₂)
  have h3 := Primrec.list_flatten.to_comp.comp
    (Computable.list_map hrRes (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to_comp.to₂)
  exact (h1.pair (h2.pair h3)).of_eq fun _ ↦ (stagePhaseR_def _ _ _ _ _).symm

/-- Computing `stagePhaseC` is computable. -/
theorem computable_stagePhaseC :
    Computable (fun q : (ℕ × ℚ × ℚ × List FiniteAssignment) × (List StageLeaf × List StageLeaf) ↦
      stagePhaseC q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2) := by
  let Q := (ℕ × ℚ × ℚ × List FiniteAssignment) × (List StageLeaf × List StageLeaf)
  have hg : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hetaF : Computable (fun q : Q ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hetaR : Computable (fun q : Q ↦ q.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hZ : Computable (fun q : Q ↦ q.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hrCRes : Computable (fun q : Q ↦ q.2.2.map (phaseCOnRLeaf q.1.1)) :=
    Computable.list_map (Computable.snd.comp Computable.snd)
      (primrec_phaseCOnRLeaf.to_comp.comp
        ((hg.comp Computable.fst).pair Computable.snd)).to₂
  have hfCRes : Computable (fun q : Q ↦ q.2.1.map (phaseCOnFLeaf q.1.1 q.1.2.2.2)) :=
    Computable.list_map (Computable.fst.comp Computable.snd)
      (computable_phaseCOnFLeaf.comp
        (((hg.comp Computable.fst).pair (hZ.comp Computable.fst)).pair Computable.snd)).to₂
  have hfEm := computable_list_flatMap_snd hfCRes
  have hrEm := computable_list_flatMap_snd hrCRes
  have hexits := computable_stageMakeExits.comp
    ((hg.pair (hetaF.pair hetaR)).pair
      ((computable_list_flatMap_fst hfCRes).pair (computable_list_flatMap_fst hrCRes)))
  exact (hfEm.pair (hrEm.pair hexits)).of_eq fun _ ↦ (stagePhaseC_def _ _ _ _ _ _).symm

/-- Computing `stageStepWithWord` is computable. -/
theorem computable_stageStepWithWord :
    Computable (fun q : (List Bool × ℚ × ℚ × List Bool) × StageState ↦
      stageStepWithWord q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let Q := (List Bool × ℚ × ℚ × List Bool) × StageState
  have hc : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hcapF : Computable (fun q : Q ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hcapR : Computable (fun q : Q ↦ q.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hsn : Computable (fun q : Q ↦ q.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hst : Computable (fun q : Q ↦ q.2) := Computable.snd
  have hs := computable_stageAnchor.comp hc
  have hsLen := Primrec.list_length.to_comp.comp hs
  have hen := computable_encAssign.comp hsn
  have hpAnc := computable_encPos.comp hs
  have hvAnc := (Primrec.list_getD false).to_comp.comp hsn hsLen
  have hfP := computable_stagePhaseF.comp ((hen.pair hsLen).pair (Computable.fst.comp hst))
  have hrP := computable_stagePhaseR.comp
    ((hen.pair (hsLen.pair (hpAnc.pair hvAnc))).pair (Computable.snd.comp hst))
  have hfP1 := Computable.fst.comp hfP
  have hfP21 := Computable.fst.comp (Computable.snd.comp hfP)
  have hfP22 := Computable.snd.comp (Computable.snd.comp hfP)
  have hrP1 := Computable.fst.comp hrP
  have hrP21 := Computable.fst.comp (Computable.snd.comp hrP)
  have hrP22 := Computable.snd.comp (Computable.snd.comp hrP)
  have hall := Computable.list_append.comp (Computable.list_append.comp
    (Computable.list_append.comp hfP1 hfP21) hrP1) hrP21
  have hg := primrec_stageGridBound.to_comp.comp (hall.pair (Primrec.list_length.to_comp.comp hc))
  have hZ_filt : Primrec (fun q : Q ↦ q.2.2.filter (fun r ↦ decide (r.2.2 = 0))) :=
    primrec_list_filter (Primrec.snd.comp Primrec.snd)
      (Primrec₂.mk <| Primrec.eq.decide.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const (0 : ℚ)))
  have hZ : Computable (fun q : Q ↦
      (q.2.2.filter (fun r ↦ decide (r.2.2 = 0))).map (fun r ↦ r.2.1)) :=
    ((Primrec.list_map hZ_filt (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to₂).to_comp)
  have hetaF := computable_rat_div.comp hcapF (Computable.const (2 : ℚ))
  have hetaR := computable_rat_div.comp hcapR (Computable.const (2 : ℚ))
  have hcP := computable_stagePhaseC.comp
    ((hg.pair (hetaF.pair (hetaR.pair hZ))).pair (hfP21.pair hrP21))
  exact (hfP1.pair (hrP1.pair ((Computable.list_append.comp hfP22 (Computable.fst.comp hcP)).pair
    ((Computable.list_append.comp hrP22 (Computable.fst.comp (Computable.snd.comp hcP))).pair
      (Computable.snd.comp (Computable.snd.comp hcP)))))).of_eq fun _ ↦ by
    rw [stageStepWithWord_def, stageEtaF_def, stageEtaR_def]

/-- Computing `stageStep` is computable. -/
theorem computable_stageStep :
    Computable (fun q : (List Bool × ℚ × ℚ) × ℕ × StageState ↦
      stageStep q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  let Q := (List Bool × ℚ × ℚ) × ℕ × StageState
  have hc : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hcapF : Computable (fun q : Q ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hcapR : Computable (fun q : Q ↦ q.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hn : Computable (fun q : Q ↦ q.2.1) := Computable.fst.comp Computable.snd
  have hst : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hsw : Computable (fun q : Q ↦ stageWord q.1.1 q.1.2.1 q.1.2.2 q.2.1) :=
    computable_stageWord.comp ((Computable.fst : Computable (fun q : Q ↦ q.1)).pair hn)
  exact (computable_stageStepWithWord.comp
    ((hc.pair (hcapF.pair (hcapR.pair hsw))).pair hst)).of_eq fun _ ↦ (stageStep_def _ _ _ _ _).symm

/-- Computing `stageRun` is computable. -/
theorem computable_stageRun :
    Computable (fun q : (List Bool × ℚ × ℚ) × ℕ ↦ stageRun q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let A := List Bool × ℚ × ℚ
  have hinit : Computable (fun a : A ↦
      (([([], stringAssign a.1, stageNuF a.2.1)],
        [([], stringAssign a.1, stageNuR a.2.2)]) : StageState)) := by
    have hfa := computable_stringAssign.comp (Computable.fst : Computable (fun a : A ↦ a.1))
    have hnuF := computable_rat_div.comp
      (Computable.fst.comp (Computable.snd : Computable (fun a : A ↦ a.2)))
      (Computable.const (2 : ℚ))
    have hnuR := computable_rat_div.comp
      (Computable.snd.comp (Computable.snd : Computable (fun a : A ↦ a.2)))
      (Computable.const (2 : ℚ))
    have lF := (Computable.const ([] : List Bool)).pair (hfa.pair hnuF)
    have lR := (Computable.const ([] : List Bool)).pair (hfa.pair hnuR)
    exact ((Computable.list_cons.comp lF (Computable.const ([] : List StageLeaf))).pair
      (Computable.list_cons.comp lR (Computable.const ([] : List StageLeaf)))).of_eq fun _ ↦ by
      simp [stageNuF_def, stageNuR_def]
  have hstep : Computable₂ (fun (q : A × ℕ) (p : ℕ × StageState) ↦
      let res := stageStep q.1.1 q.1.2.1 q.1.2.2 p.1 p.2
      (res.1, res.2.1)) := by
    refine Computable₂.mk ?_
    have harg : Computable (fun x : (A × ℕ) × (ℕ × StageState) ↦ (x.1.1, x.2)) :=
      (Computable.fst.comp Computable.fst).pair Computable.snd
    have hr := computable_stageStep.comp harg
    exact (Computable.fst.comp hr).pair (Computable.fst.comp (Computable.snd.comp hr))
  refine (Computable.nat_rec (α := A × ℕ) Computable.snd
    (hinit.comp (Computable.fst : Computable (fun q : A × ℕ ↦ q.1))) hstep).of_eq
      fun ⟨a, n⟩ ↦ ?_
  induction n with
  | zero => simp [stageRun_zero]
  | succ n ih => dsimp only; rw [ih, stageRun_succ]

/-- Computing `stageExits` is computable. -/
theorem computable_stageExits :
    Computable (fun q : (List Bool × ℚ × ℚ) × ℕ ↦ stageExits q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hstep := computable_stageStep.comp
    (Computable.fst.pair (Computable.snd.pair computable_stageRun))
  exact (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp hstep)))).of_eq fun _ ↦ (stageExits_def _ _ _ _).symm

/-- Computing `stageEmitsF` is computable. -/
theorem computable_stageEmitsF :
    Computable (fun q : (List Bool × ℚ × ℚ) × ℕ ↦ stageEmitsF q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hstep := computable_stageStep.comp
    (Computable.fst.pair (Computable.snd.pair computable_stageRun))
  exact (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hstep))).of_eq
    fun _ ↦ (stageEmitsF_def _ _ _ _).symm

/-- Computing `stageEmitsR` is computable. -/
theorem computable_stageEmitsR :
    Computable (fun q : (List Bool × ℚ × ℚ) × ℕ ↦ stageEmitsR q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hstep := computable_stageStep.comp
    (Computable.fst.pair (Computable.snd.pair computable_stageRun))
  exact (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp hstep)))).of_eq fun _ ↦ (stageEmitsR_def _ _ _ _).symm

end StageComputability

end Papers.arxiv_2610_13585
