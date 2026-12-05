module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Nordic32Masks

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nordic32 Branch-and-Bound and Dual-LP Certificate Verifier

Provides the certificate data type `Cert`, base-`4096` dual-LP and fort-cover verifier
`checkCert`, its soundness theorem `checkCert_sound`, and compositional subtree combinators
`CoreObsBound`, `coreObsBound_branch`, `coreObsBound_of_checkCert`, and
`maxObs_le_of_coreObsBound`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Branch-and-Bound + Dual-LP Certificate Verifier -/

section CertVerifier

/-- Branch-and-bound + dual-LP certificate tree. -/
inductive Cert where
  | b (v : ℕ) (y n : Cert)
  | r0 (fids : List ℕ)
  | r1 (base : List ℕ) (groups : List (List ℕ × ℕ))
  | lp (D lam : ℕ) (items : List (ℕ × List ℕ))

/-- Boolean conjunction over a list. -/
@[expose] def listAll {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then listAll p xs else false

private lemma listAll_eq_true {α : Type*} {p : α → Bool} {xs : List α}
    (h : listAll p xs = true) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rw [listAll] at h
    cases hpy : p y
    · simp [hpy] at h
    · simp only [hpy, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hpy
      · exact ih h x hx'

/-- Bitwise union of fort vertex masks for fort IDs in `fids`. -/
@[expose] def unionMask (fm : FortMap) : List ℕ → ℕ
  | [] => 0
  | fid :: rest => Nat.lor (fm.get fid).1 (unionMask fm rest)

private lemma mem_maskToSet_unionMask {fm : FortMap} {fids : List ℕ} {v : Fin 60}
    (hv : v ∈ maskToSet (unionMask fm fids)) :
    ∃ fid ∈ fids, v ∈ maskToSet (fm.get fid).1 := by
  induction fids with
  | nil => simp [unionMask, maskToSet_zero] at hv
  | cons a as ih =>
    rw [unionMask, maskToSet_lor] at hv
    rcases hv with hva | hvas
    · exact ⟨a, by simp, hva⟩
    · obtain ⟨fid, hfid, hfv⟩ := ih hvas
      exact ⟨fid, by simp [hfid], hfv⟩

/-- Verifies a base fort cover assuming `S = maskToSet pMask`. -/
@[expose] def checkBase (fm : FortMap) (need pMask : ℕ) (fids : List ℕ) : Bool :=
  listAll (fun fid ↦ Nat.land pMask (fm.get fid).2.1 == 0) fids &&
  pop60 (unionMask fm fids) >= need

/-- Bitwise union of group vertex masks in `r1`. -/
@[expose] def groupsCovMask : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | (_, vsMask) :: rest => Nat.lor vsMask (groupsCovMask rest)

private lemma mem_maskToSet_groupsCovMask {groups : List (List ℕ × ℕ)} {x : Fin 60}
    (hx : x ∈ maskToSet (groupsCovMask groups)) :
    ∃ g ∈ groups, x ∈ maskToSet g.2 := by
  induction groups with
  | nil => simp [groupsCovMask, maskToSet_zero] at hx
  | cons g gs ih =>
    rw [groupsCovMask, maskToSet_lor] at hx
    rcases hx with hxg | hxgs
    · exact ⟨g, by simp, hxg⟩
    · obtain ⟨g', hg', hxg'⟩ := ih hxgs
      exact ⟨g', by simp [hg'], hxg'⟩

/-- Verifies all groups and availability coverage for an `r ≤ 1` leaf. -/
@[expose] def checkR1Groups (fm : FortMap) (need pMask avMask : ℕ)
    (groups : List (List ℕ × ℕ)) : Bool :=
  listAll (fun (fids, vsMask) ↦
    let pm := Nat.lor pMask vsMask
    listAll (fun fid ↦ Nat.land pm (fm.get fid).2.1 == 0) fids &&
    pop60 (unionMask fm fids) >= need) groups &&
  Nat.land avMask (groupsCovMask groups) == avMask

/-- Checks every `(v + 64 * w)` entry of `wl` has `v ∈ maskToSet fMask`. -/
@[expose] def wlCheck (fMask : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => bitAt fMask (p % 64) && wlCheck fMask ps

/-- Accumulates total weight and base-`4096` packed vertex weights over a single fort's list. -/
@[expose] def wlAccum : List ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0, 0, 0, 0)
  | p :: ps =>
    let v := p % 64
    let w := p / 64
    let (al, s0, s1, s2, s3, s4, s5) := wlAccum ps
    let s0 := if v < 10 then s0 + w * pow4096 v else s0
    let s1 := if 10 ≤ v && v < 20 then s1 + w * pow4096 (v - 10) else s1
    let s2 := if 20 ≤ v && v < 30 then s2 + w * pow4096 (v - 20) else s2
    let s3 := if 30 ≤ v && v < 40 then s3 + w * pow4096 (v - 30) else s3
    let s4 := if 40 ≤ v && v < 50 then s4 + w * pow4096 (v - 40) else s4
    let s5 := if 50 ≤ v && v < 60 then s5 + w * pow4096 (v - 50) else s5
    (al + w, s0, s1, s2, s3, s4, s5)

/-- Validates and accumulates all dual-LP fort items in one pass. -/
@[expose] def itemsAccum (fm : FortMap) (pMask : ℕ) :
    List (ℕ × List ℕ) → Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [] => (true, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
  | (fid, wl) :: rest =>
    let (f, fc, p2, p3, p4, p5) := fm.get fid
    if Nat.land pMask fc != 0 || !wlCheck f wl then (false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    else
      let (ok, totAl, v0, v1, v2, v3, v4, v5, h2, h3, h4, h5) := itemsAccum fm pMask rest
      if !ok then (false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
      else
        let (al, s0, s1, s2, s3, s4, s5) := wlAccum wl
        (true, totAl + al,
          v0 + s0, v1 + s1, v2 + s2, v3 + s3, v4 + s4, v5 + s5,
          h2 + al * p2, h3 + al * p3, h4 + al * p4, h5 + al * p5)

/-- Extracts the excess `∑ (c_j - D)` over a 10-digit base-`4096` packed counter `x`. -/
@[expose] def sumExcess10 (D x : ℕ) : ℕ :=
  (x % 4096 - D) + ((x / 4096) % 4096 - D) + ((x / 16777216) % 4096 - D) +
  ((x / 68719476736) % 4096 - D) + ((x / 281474976710656) % 4096 - D) +
  ((x / 1152921504606846976) % 4096 - D) + ((x / 4722366482869645213696) % 4096 - D) +
  ((x / 19342813113834066795298816) % 4096 - D) +
  ((x / 79228162514264337593543950336) % 4096 - D) +
  ((x / 324518553658426726783156020576256) % 4096 - D)

/-- Extracts the slack `∑ (if av_j then c_j - lam else 0)` over a 10-digit base-`4096`
counter `x`. -/
@[expose] def sumSlack10 (avShift lam x : ℕ) : ℕ :=
  (if avShift % 2 == 1 then x % 4096 - lam else 0) +
  (if (avShift / 2) % 2 == 1 then (x / 4096) % 4096 - lam else 0) +
  (if (avShift / 4) % 2 == 1 then (x / 16777216) % 4096 - lam else 0) +
  (if (avShift / 8) % 2 == 1 then (x / 68719476736) % 4096 - lam else 0) +
  (if (avShift / 16) % 2 == 1 then (x / 281474976710656) % 4096 - lam else 0) +
  (if (avShift / 32) % 2 == 1 then (x / 1152921504606846976) % 4096 - lam else 0) +
  (if (avShift / 64) % 2 == 1 then (x / 4722366482869645213696) % 4096 - lam else 0) +
  (if (avShift / 128) % 2 == 1 then (x / 19342813113834066795298816) % 4096 - lam else 0) +
  (if (avShift / 256) % 2 == 1 then
    (x / 79228162514264337593543950336) % 4096 - lam else 0) +
  (if (avShift / 512) % 2 == 1 then
    (x / 324518553658426726783156020576256) % 4096 - lam else 0)

/-- Verifies a dual-LP leaf inequality using packed base-`4096` arithmetic. -/
@[expose] def checkDual (fm : FortMap) (r need pMask avMask D lam : ℕ)
    (items : List (ℕ × List ℕ)) : Bool :=
  if D == 0 || avMask % 1048576 != 0 then false
  else
    let (ok, totAlpha, v0, v1, v2, v3, v4, v5, h2, h3, h4, h5) := itemsAccum fm pMask items
    if !ok || totAlpha >= 4096 then false
    else
      let excess := sumExcess10 D v0 + sumExcess10 D v1 + sumExcess10 D v2 +
        sumExcess10 D v3 + sumExcess10 D v4 + sumExcess10 D v5
      let slackSum := sumSlack10 (avMask / 1048576) lam h2 +
        sumSlack10 (avMask / 1073741824) lam h3 +
        sumSlack10 (avMask / 1099511627776) lam h4 +
        sumSlack10 (avMask / 1125899906842624) lam h5
      totAlpha > excess + D * (need - 1) + r * lam + slackSum

/-- Verifies a branch-and-bound certificate tree `c` at state `(r, pMask, avMask)`. -/
@[expose] def checkCert (fm : FortMap) (need : ℕ) : ℕ → ℕ → ℕ → Cert → Bool
  | r, pMask, avMask, .b v y n =>
    if r == 0 || v >= 60 || !bitAt avMask v then false
    else
      let av2 := Nat.xor avMask (2 ^ v)
      checkCert fm need (r - 1) (Nat.lor pMask (2 ^ v)) av2 y &&
      checkCert fm need r pMask av2 n
  | r, pMask, _, .r0 fids =>
    r == 0 && checkBase fm need pMask fids
  | r, pMask, avMask, .r1 base groups =>
    r <= 1 && checkBase fm need pMask base && checkR1Groups fm need pMask avMask groups
  | r, pMask, avMask, .lp D lam items =>
    checkDual fm r need pMask avMask D lam items

private lemma checkBase_sound {fm : FortMap} (hfm : fmValid fm = true)
    {need pMask : ℕ} {fids : List ℕ} (h : checkBase fm need pMask fids = true)
    {S : Finset (Fin 60)} (hdisjS : Disjoint (S : Set (Fin 60)) (maskToSet pMask)ᶜ) :
    need ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard := by
  rw [checkBase, Bool.and_eq_true, decide_eq_true_eq] at h
  have hS_sub : (S : Set (Fin 60)) ⊆ maskToSet pMask :=
    Set.disjoint_compl_right_iff_subset.mp hdisjS
  have hall := listAll_eq_true h.1
  have hunion_sub : maskToSet (unionMask fm fids) ⊆
      (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ := by
    intro v hv
    obtain ⟨fid, hfid, hfv⟩ := mem_maskToSet_unionMask hv
    have hent := isFortEntry_sound (fmValid_get hfm fid)
    have hdisj_fc : Disjoint (S : Set (Fin 60))
        (nordic32Graph.fortClosure (maskToSet (fm.get fid).1)) := by
      rw [hent.2.2.2.1]
      have hland0 : Nat.land pMask (fm.get fid).2.1 = 0 := of_decide_eq_true (hall fid hfid)
      exact (disjoint_maskToSet_of_land_eq_zero hland0).mono_left hS_sub
    exact (powerDomClosure_subset_compl_of_disjoint_fortClosure hent.2.2.1 hdisj_fc) |>
      fun hsub huv ↦ hsub huv hfv
  rw [← ncard_maskToSet_eq_pop60] at h
  exact h.2.trans (Set.ncard_le_ncard hunion_sub (Set.toFinite _))

private lemma checkR1_sound {fm : FortMap} (hfm : fmValid fm = true)
    {need r pMask avMask : ℕ} {base : List ℕ} {groups : List (List ℕ × ℕ)}
    (hr : r ≤ 1) (hbase : checkBase fm need pMask base = true)
    (hgrp : checkR1Groups fm need pMask avMask groups = true)
    {S : Finset (Fin 60)} (hSav : (S : Set (Fin 60)) ⊆ maskToSet pMask ∪ maskToSet avMask)
    (hcard : ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard ≤ r) :
    need ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard := by
  by_cases hemp : ((S : Set (Fin 60)) ∩ maskToSet avMask) = ∅
  · have hSsub : (S : Set (Fin 60)) ⊆ maskToSet pMask := fun x hx ↦
      (hSav hx).elim id fun hxav ↦ absurd ⟨hx, hxav⟩ (Set.eq_empty_iff_forall_notMem.mp hemp x)
    exact checkBase_sound hfm hbase (Set.disjoint_compl_right_iff_subset.mpr hSsub)
  · have hne : ((S : Set (Fin 60)) ∩ maskToSet avMask).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hemp
    have hpos : 0 < ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr hne
    have h1 : ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard = 1 := by omega
    obtain ⟨x, hxeq⟩ := Set.ncard_eq_one.mp h1
    have hx_in : x ∈ (S : Set (Fin 60)) ∩ maskToSet avMask := by rw [hxeq]; exact rfl
    have hxav : x ∈ maskToSet avMask := hx_in.2
    have hSsub : (S : Set (Fin 60)) ⊆ insert x (maskToSet pMask) := fun y hy ↦ by
      rcases hSav hy with hyp | hyav
      · exact Or.inr hyp
      · have hyin : y ∈ (S : Set (Fin 60)) ∩ maskToSet avMask := ⟨hy, hyav⟩
        rw [hxeq, Set.mem_singleton_iff] at hyin
        exact Or.inl hyin
    rw [checkR1Groups, Bool.and_eq_true, beq_iff_eq] at hgrp
    have hcov_sub : maskToSet avMask ⊆ maskToSet (groupsCovMask groups) := by
      intro z hz
      rw [← hgrp.2, maskToSet_land] at hz
      exact hz.2
    obtain ⟨⟨fids, vsMask⟩, hgmem, hxvs⟩ := mem_maskToSet_groupsCovMask (hcov_sub hxav)
    have hallg := listAll_eq_true hgrp.1 ⟨fids, vsMask⟩ hgmem
    rw [Bool.and_eq_true, decide_eq_true_eq] at hallg
    have hallf := listAll_eq_true hallg.1
    have hunion_sub : maskToSet (unionMask fm fids) ⊆
        (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ := by
      intro v hv
      obtain ⟨fid, hfid, hfv⟩ := mem_maskToSet_unionMask hv
      have hent := isFortEntry_sound (fmValid_get hfm fid)
      have hdisj_pm : Disjoint (maskToSet (Nat.lor pMask vsMask)) (maskToSet (fm.get fid).2.1) :=
        disjoint_maskToSet_of_land_eq_zero (of_decide_eq_true (hallf fid hfid))
      have hSsub_pm : (S : Set (Fin 60)) ⊆ maskToSet (Nat.lor pMask vsMask) := by
        rw [maskToSet_lor]
        exact hSsub.trans (Set.insert_subset_iff.mpr ⟨Or.inr hxvs, Set.subset_union_left⟩)
      have hdisj_fc : Disjoint (S : Set (Fin 60))
          (nordic32Graph.fortClosure (maskToSet (fm.get fid).1)) := by
        rw [hent.2.2.2.1]; exact hdisj_pm.mono_left hSsub_pm
      exact (powerDomClosure_subset_compl_of_disjoint_fortClosure hent.2.2.1 hdisj_fc) |>
        fun hsub huv ↦ hsub huv hfv
    rw [← ncard_maskToSet_eq_pop60] at hallg
    exact hallg.2.trans (Set.ncard_le_ncard hunion_sub (Set.toFinite _))

private lemma wlAccum_band_eq {lo p : ℕ} {cond : Bool}
    (hcond : cond = true ↔ lo ≤ p % 64 ∧ p % 64 < lo + 10)
    (ps : List ℕ) {acc : ℕ} (hacc : acc = ∑ j ∈ Finset.range 10,
      (ps.map fun q ↦ if q % 64 = lo + j then q / 64 else 0).sum * 4096 ^ j) :
    (if cond = true then acc + (p / 64) * pow4096 (p % 64 - lo) else acc) =
      ∑ j ∈ Finset.range 10,
        ((p :: ps).map fun q ↦ if q % 64 = lo + j then q / 64 else 0).sum * 4096 ^ j := by
  by_cases hc : cond = true
  · have hv := hcond.mp hc
    rw [ite_eq_left hc, hacc, pow4096_eq (by omega)]
    have hsing : p / 64 * 4096 ^ (p % 64 - lo) =
        ∑ j ∈ Finset.range 10, (if p % 64 = lo + j then p / 64 else 0) * 4096 ^ j := by
      rw [Finset.sum_eq_single (p % 64 - lo)]
      · simp [show lo + (p % 64 - lo) = p % 64 by omega]
      · intro b _ hne; have : p % 64 ≠ lo + b := by omega
        simp [this]
      · intro hm; exfalso; exact hm (Finset.mem_range.mpr (by omega))
    rw [hsing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [List.map_cons, List.sum_cons]; ring
  · have hc' : ¬ cond = true := hc
    have hv : ¬ (lo ≤ p % 64 ∧ p % 64 < lo + 10) := fun h ↦ hc' (hcond.mpr h)
    rw [ite_eq_right hc', hacc]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj10 := Finset.mem_range.mp hj
    have hne : p % 64 ≠ lo + j := by omega
    simp [hne]

private lemma wlAccum_spec (fMask : ℕ) (wl : List ℕ) (hwl : wlCheck fMask wl = true) :
    let (al, s0, s1, s2, s3, s4, s5) := wlAccum wl
    al = (wl.map (fun p ↦ p / 64)).sum ∧
    (∀ p ∈ wl, bitAt fMask (p % 64) = true) ∧
    let wt : ℕ → ℕ := fun b ↦ (wl.map (fun p ↦ if p % 64 = b then p / 64 else 0)).sum
    s0 = (∑ j ∈ Finset.range 10, wt j * 4096 ^ j) ∧
    s1 = (∑ j ∈ Finset.range 10, wt (10 + j) * 4096 ^ j) ∧
    s2 = (∑ j ∈ Finset.range 10, wt (20 + j) * 4096 ^ j) ∧
    s3 = (∑ j ∈ Finset.range 10, wt (30 + j) * 4096 ^ j) ∧
    s4 = (∑ j ∈ Finset.range 10, wt (40 + j) * 4096 ^ j) ∧
    s5 = (∑ j ∈ Finset.range 10, wt (50 + j) * 4096 ^ j) := by
  induction wl with
  | nil => simp [wlAccum]
  | cons p ps ih =>
    rw [wlCheck, Bool.and_eq_true] at hwl
    obtain ⟨ih_al, ih_bit, ih0, ih1, ih2, ih3, ih4, ih5⟩ := ih hwl.2
    rw [wlAccum]
    dsimp only
    refine ⟨by simp [ih_al]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hwl.1
      · exact ih_bit q hq'
    · simpa using wlAccum_band_eq (lo := 0) (p := p) (cond := decide (p % 64 < 10))
        (by simp) ps ih0
    · exact wlAccum_band_eq (lo := 10) (p := p) (cond := 10 ≤ p % 64 && p % 64 < 20)
        (by simp) ps ih1
    · exact wlAccum_band_eq (lo := 20) (p := p) (cond := 20 ≤ p % 64 && p % 64 < 30)
        (by simp) ps ih2
    · exact wlAccum_band_eq (lo := 30) (p := p) (cond := 30 ≤ p % 64 && p % 64 < 40)
        (by simp) ps ih3
    · exact wlAccum_band_eq (lo := 40) (p := p) (cond := 40 ≤ p % 64 && p % 64 < 50)
        (by simp) ps ih4
    · exact wlAccum_band_eq (lo := 50) (p := p) (cond := 50 ≤ p % 64 && p % 64 < 60)
        (by simp) ps ih5

private lemma sumExcess10_eq (D x : ℕ) (c : ℕ → ℕ) (hc : ∀ j < 10, c j < 4096)
    (hx : x = ∑ j ∈ Finset.range 10, c j * 4096 ^ j) :
    sumExcess10 D x = ∑ j ∈ Finset.range 10, (c j - D) := by
  have hd : ∀ j < 10, (x / 4096 ^ j) % 4096 = c j := fun j hj ↦ by
    rw [hx]; exact sum_base4096_digit c hc j hj
  have h0 := hd 0 (by omega); have h1 := hd 1 (by omega); have h2 := hd 2 (by omega)
  have h3 := hd 3 (by omega); have h4 := hd 4 (by omega); have h5 := hd 5 (by omega)
  have h6 := hd 6 (by omega); have h7 := hd 7 (by omega); have h8 := hd 8 (by omega)
  have h9 := hd 9 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [sumExcess10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sumSlack10_eq (avMask lo lam x : ℕ) (c : ℕ → ℕ) (hc : ∀ j < 10, c j < 4096)
    (hx : x = ∑ j ∈ Finset.range 10, c j * 4096 ^ j) :
    sumSlack10 (avMask / 2 ^ lo) lam x =
      ∑ j ∈ Finset.range 10, if bitAt avMask (lo + j) = true then (c j - lam) else 0 := by
  have hd : ∀ j < 10, (x / 4096 ^ j) % 4096 = c j := fun j hj ↦ by
    rw [hx]; exact sum_base4096_digit c hc j hj
  have hb : ∀ j < 10, ((avMask / 2 ^ lo / 2 ^ j) % 2 == 1) = bitAt avMask (lo + j) :=
    fun j _ ↦ by
      rw [bitAt_eq_testBit, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
        ← Nat.pow_add]
      rfl
  have h0 := hd 0 (by omega); have h1 := hd 1 (by omega); have h2 := hd 2 (by omega)
  have h3 := hd 3 (by omega); have h4 := hd 4 (by omega); have h5 := hd 5 (by omega)
  have h6 := hd 6 (by omega); have h7 := hd 7 (by omega); have h8 := hd 8 (by omega)
  have h9 := hd 9 (by omega)
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega); have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega); have b8 := hb 8 (by omega)
  have b9 := hb 9 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  rw [sumSlack10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero]

private lemma bitAt_eq_false_of_mod_two_pow_eq_zero {m k i : ℕ}
    (hm : m % 2 ^ k = 0) (hi : i < k) : bitAt m i = false := by
  rw [bitAt_eq_testBit]
  have htb : (m % 2 ^ k).testBit i = (decide (i < k) && m.testBit i) :=
    Nat.testBit_mod_two_pow m k i
  rw [hm, Nat.zero_testBit, decide_eq_true hi, Bool.true_and] at htb
  exact htb.symm

private lemma mod_two_pow_eq_zero_of_forall_lt {m k : ℕ}
    (h : ∀ i < k, bitAt m i = false) : m % 2 ^ k = 0 := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, ← bitAt_eq_testBit, h i hi]
  · simp [hi]

private lemma wl_sum_le_finset {fMask : ℕ} (hf : fMask < 2 ^ 60) {wl : List ℕ}
    (hwl : wlCheck fMask wl = true) {U : Finset (Fin 60)}
    (hfU : maskToSet fMask ⊆ (U : Set (Fin 60))) :
    (wl.map (fun p ↦ p / 64)).sum ≤
      ∑ v : Fin 60, if v ∈ U then (wl.map fun p ↦ if p % 64 = v.val then p / 64 else 0).sum
        else 0 := by
  induction wl with
  | nil => simp
  | cons p ps ih =>
    rw [wlCheck, Bool.and_eq_true] at hwl
    have hp60 : p % 64 < 60 := bitAt_lt_sixty hf hwl.1
    let v₀ : Fin 60 := ⟨p % 64, hp60⟩
    have hv₀ : v₀ ∈ U := Finset.mem_coe.mp (hfU hwl.1)
    have hhead : p / 64 ≤
        ∑ v : Fin 60, if v ∈ U then (if p % 64 = v.val then p / 64 else 0) else 0 := by
      have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 60)))
        (f := fun v : Fin 60 ↦ if v ∈ U then (if p % 64 = v.val then p / 64 else 0) else 0)
        (fun v _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
      simpa [v₀, hv₀] using hsingle
    have htail := ih hwl.2
    have hsplit : ∑ v : Fin 60, (if v ∈ U then
          ((p :: ps).map fun q ↦ if q % 64 = v.val then q / 64 else 0).sum else 0) =
        (∑ v : Fin 60, if v ∈ U then (if p % 64 = v.val then p / 64 else 0) else 0) +
        (∑ v : Fin 60, if v ∈ U then
          (ps.map fun q ↦ if q % 64 = v.val then q / 64 else 0).sum else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvU : v ∈ U
      · by_cases hpv : p % 64 = v.val <;> simp [hvU, hpv]
      · simp [hvU]
    rw [hsplit]
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma sum_ite_div64_le (b : ℕ) :
    ∀ wl : List ℕ, (wl.map fun p ↦ if p % 64 = b then p / 64 else 0).sum ≤
      (wl.map fun p ↦ p / 64).sum
  | [] => by simp
  | q :: qs => by
    have ih := sum_ite_div64_le b qs
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> omega

private def itemsTotAl (items : List (ℕ × List ℕ)) : ℕ :=
  (items.map fun (_, wl) ↦ (wl.map fun p ↦ p / 64).sum).sum

private def itemsV (items : List (ℕ × List ℕ)) (b : ℕ) : ℕ :=
  (items.map fun (_, wl) ↦ (wl.map fun p ↦ if p % 64 = b then p / 64 else 0).sum).sum

private def itemsH (fm : FortMap) (items : List (ℕ × List ℕ)) (b : ℕ) : ℕ :=
  (items.map fun (fid, wl) ↦
    if bitAt (fm.get fid).2.1 b then (wl.map fun p ↦ p / 64).sum else 0).sum

private lemma itemsAccum_spec {fm : FortMap} (hfm : fmValid fm = true) (pMask : ℕ)
    (items : List (ℕ × List ℕ)) (hok : (itemsAccum fm pMask items).1 = true) :
    let (_, totAl, v0, v1, v2, v3, v4, v5, h2, h3, h4, h5) := itemsAccum fm pMask items
    totAl = itemsTotAl items ∧
    (∀ b : ℕ, itemsV items b ≤ totAl) ∧
    (∀ b : ℕ, itemsH fm items b ≤ totAl) ∧
    v0 = (∑ j ∈ Finset.range 10, itemsV items j * 4096 ^ j) ∧
    v1 = (∑ j ∈ Finset.range 10, itemsV items (10 + j) * 4096 ^ j) ∧
    v2 = (∑ j ∈ Finset.range 10, itemsV items (20 + j) * 4096 ^ j) ∧
    v3 = (∑ j ∈ Finset.range 10, itemsV items (30 + j) * 4096 ^ j) ∧
    v4 = (∑ j ∈ Finset.range 10, itemsV items (40 + j) * 4096 ^ j) ∧
    v5 = (∑ j ∈ Finset.range 10, itemsV items (50 + j) * 4096 ^ j) ∧
    h2 = (∑ j ∈ Finset.range 10, itemsH fm items (20 + j) * 4096 ^ j) ∧
    h3 = (∑ j ∈ Finset.range 10, itemsH fm items (30 + j) * 4096 ^ j) ∧
    h4 = (∑ j ∈ Finset.range 10, itemsH fm items (40 + j) * 4096 ^ j) ∧
    h5 = (∑ j ∈ Finset.range 10, itemsH fm items (50 + j) * 4096 ^ j) ∧
    (∀ {S U A : Finset (Fin 60)},
      maskToSet pMask ⊆ (S : Set (Fin 60)) →
      (S : Set (Fin 60)) ⊆ maskToSet pMask ∪ (A : Set (Fin 60)) →
      (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ ⊆ (U : Set (Fin 60)) →
      totAl ≤ (∑ v : Fin 60, if v ∈ U then itemsV items v.val else 0) +
        (∑ x : Fin 60, if x ∈ A then itemsH fm items x.val else 0)) := by
  induction items with
  | nil => simp [itemsAccum, itemsTotAl, itemsV, itemsH]
  | cons item rest ih =>
    rcases item with ⟨fid, wl⟩
    rcases hd : fm.get fid with ⟨f, fc, p2, p3, p4, p5⟩
    have hcond : (Nat.land pMask fc != 0 || !wlCheck f wl) = false := by
      by_contra h
      simp only [Bool.not_eq_false] at h
      have hfalse : itemsAccum fm pMask ((fid, wl) :: rest) =
          (false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) := by
        rw [itemsAccum, hd]
        dsimp only
        rw [h]
        rfl
      rw [hfalse] at hok
      exact Bool.false_ne_true hok
    have hland : Nat.land pMask fc = 0 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hcond
      exact hcond.1
    have hwl : wlCheck f wl = true := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hcond
      exact hcond.2
    rcases hr : itemsAccum fm pMask rest with
      ⟨ok, totAl, v0, v1, v2, v3, v4, v5, h2, h3, h4, h5⟩
    have hok_rest : ok = true := by
      by_contra h
      simp only [Bool.not_eq_true] at h
      have hfalse : itemsAccum fm pMask ((fid, wl) :: rest) =
          (false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) := by
        rw [itemsAccum, hd]
        dsimp only
        rw [hcond, ite_eq_right (by decide), hr]
        dsimp only
        rw [h]
        rfl
      rw [hfalse] at hok
      exact Bool.false_ne_true hok
    have ih' := ih (by rw [hr]; exact hok_rest)
    rw [hr] at ih'
    dsimp only at ih'
    obtain ⟨ih_tot, ihV_le, ihH_le, ihv0, ihv1, ihv2, ihv3, ihv4, ihv5,
      ihh2, ihh3, ihh4, ihh5, ih_bd⟩ := ih'
    rcases hwl_res : wlAccum wl with ⟨al, s0, s1, s2, s3, s4, s5⟩
    have hws := wlAccum_spec f wl hwl
    rw [hwl_res] at hws
    dsimp only at hws
    obtain ⟨hw_al, _, hs0, hs1, hs2, hs3, hs4, hs5⟩ := hws
    have hent := isFortEntry_sound (fmValid_get hfm fid)
    rw [hd] at hent
    obtain ⟨hf60, hfc60, hfort, hfc, hp2, hp3, hp4, hp5⟩ := hent
    have hstep_eq : itemsAccum fm pMask ((fid, wl) :: rest) =
        (true, totAl + al, v0 + s0, v1 + s1, v2 + s2, v3 + s3, v4 + s4, v5 + s5,
          h2 + al * p2, h3 + al * p3, h4 + al * p4, h5 + al * p5) := by
      rw [itemsAccum, hd]
      dsimp only
      rw [hcond]
      simp [hr, hok_rest, hwl_res]
    rw [hstep_eq]
    dsimp only
    have htot_eq : totAl + al = itemsTotAl ((fid, wl) :: rest) := by
      simp [itemsTotAl, ih_tot, hw_al]; ring
    have hV_step : ∀ b : ℕ, itemsV ((fid, wl) :: rest) b =
        (wl.map fun p ↦ if p % 64 = b then p / 64 else 0).sum + itemsV rest b := by
      intro b; simp [itemsV]
    have hH_step : ∀ b : ℕ, itemsH fm ((fid, wl) :: rest) b =
        (if bitAt fc b = true then al else 0) + itemsH fm rest b := by
      intro b; simp [itemsH, hd, hw_al]
    have hV_add_pack : ∀ (lo vacc sacc : ℕ),
        vacc = (∑ j ∈ Finset.range 10, itemsV rest (lo + j) * 4096 ^ j) →
        sacc = (∑ j ∈ Finset.range 10,
          (wl.map fun p ↦ if p % 64 = lo + j then p / 64 else 0).sum * 4096 ^ j) →
        vacc + sacc = ∑ j ∈ Finset.range 10, itemsV ((fid, wl) :: rest) (lo + j) * 4096 ^ j := by
      intro lo vacc sacc hv hs
      rw [hv, hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hV_step, add_mul, add_comm (itemsV rest (lo + j) * 4096 ^ j)]
    have hH_add_pack : ∀ (lo hacc ppack : ℕ),
        hacc = (∑ j ∈ Finset.range 10, itemsH fm rest (lo + j) * 4096 ^ j) →
        ppack = (∑ j ∈ Finset.range 10, (if bitAt fc (lo + j) then 1 else 0) * 4096 ^ j) →
        hacc + al * ppack =
          ∑ j ∈ Finset.range 10, itemsH fm ((fid, wl) :: rest) (lo + j) * 4096 ^ j := by
      intro lo hacc ppack hh hp
      rw [hh, hp, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hH_step]
      by_cases hbit : bitAt fc (lo + j) = true
      · simp [hbit]; ring
      · simp [hbit]
    have hw_le_al : ∀ b : ℕ,
        (wl.map fun p ↦ if p % 64 = b then p / 64 else 0).sum ≤ al := by
      intro b; rw [hw_al]; exact sum_ite_div64_le b wl
    refine ⟨htot_eq, ?_, ?_,
      by simpa using hV_add_pack 0 v0 s0 (by simpa using ihv0) (by simpa using hs0),
      hV_add_pack 10 v1 s1 ihv1 hs1, hV_add_pack 20 v2 s2 ihv2 hs2,
      hV_add_pack 30 v3 s3 ihv3 hs3, hV_add_pack 40 v4 s4 ihv4 hs4,
      hV_add_pack 50 v5 s5 ihv5 hs5,
      hH_add_pack 20 h2 p2 ihh2 hp2, hH_add_pack 30 h3 p3 ihh3 hp3,
      hH_add_pack 40 h4 p4 ihh4 hp4, hH_add_pack 50 h5 p5 ihh5 hp5, ?_⟩
    · intro b; rw [hV_step]; have := ihV_le b; have := hw_le_al b; omega
    · intro b; rw [hH_step]; have := ihH_le b; split_ifs <;> omega
    · intro S U A hpS hSA hU
      have hhead_le : al ≤ (∑ v : Fin 60,
            if v ∈ U then (wl.map fun p ↦ if p % 64 = v.val then p / 64 else 0).sum else 0) +
          (∑ x : Fin 60, if x ∈ A then (if bitAt fc x.val = true then al else 0) else 0) := by
        by_cases hdisj : Disjoint (S : Set (Fin 60)) (maskToSet fc)
        · have hdisj_fc : Disjoint (S : Set (Fin 60))
              (nordic32Graph.fortClosure (maskToSet f)) := by
            rwa [hfc]
          have hsub := powerDomClosure_subset_compl_of_disjoint_fortClosure hfort hdisj_fc
          have hfU : maskToSet f ⊆ (U : Set (Fin 60)) :=
            fun u hu ↦ hU (fun huobs ↦ hsub huobs hu)
          have hw1 := wl_sum_le_finset hf60 hwl hfU
          rw [← hw_al] at hw1
          omega
        · rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨x, hxS, hxfc⟩ := hdisj
          have hdisj_p : Disjoint (maskToSet pMask) (maskToSet fc) :=
            disjoint_maskToSet_of_land_eq_zero hland
          have hxnp : x ∉ maskToSet pMask := fun hxp ↦
            Set.disjoint_left.mp hdisj_p hxp hxfc
          have hxA : x ∈ A := Finset.mem_coe.mp ((hSA hxS).resolve_left hxnp)
          have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 60)))
            (f := fun y : Fin 60 ↦ if y ∈ A then (if bitAt fc y.val = true then al else 0) else 0)
            (fun y _ ↦ Nat.zero_le _) (Finset.mem_univ x)
          have hxbit : bitAt fc x.val = true := hxfc
          simp only [hxA, ↓reduceIte, hxbit] at hsingle
          omega
      have htail := ih_bd hpS hSA hU
      have hVsum : ∑ v : Fin 60, (if v ∈ U then itemsV ((fid, wl) :: rest) v.val else 0) =
          (∑ v : Fin 60,
            if v ∈ U then (wl.map fun p ↦ if p % 64 = v.val then p / 64 else 0).sum else 0) +
          (∑ v : Fin 60, if v ∈ U then itemsV rest v.val else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvU : v ∈ U <;> simp [hvU, hV_step]
      have hHsum : ∑ x : Fin 60, (if x ∈ A then itemsH fm ((fid, wl) :: rest) x.val else 0) =
          (∑ x : Fin 60, if x ∈ A then (if bitAt fc x.val = true then al else 0) else 0) +
          (∑ x : Fin 60, if x ∈ A then itemsH fm rest x.val else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxA : x ∈ A <;> simp [hxA, hH_step]
      rw [hVsum, hHsum]
      omega

private lemma checkDual_sound {fm : FortMap} (hfm : fmValid fm = true)
    {r need pMask avMask D lam : ℕ} {items : List (ℕ × List ℕ)}
    (h : checkDual fm r need pMask avMask D lam items = true)
    (hav20 : avMask % 1048576 = 0)
    {S : Finset (Fin 60)} (hpS : maskToSet pMask ⊆ (S : Set (Fin 60)))
    (hSav : (S : Set (Fin 60)) ⊆ maskToSet pMask ∪ maskToSet avMask)
    (hcard : ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard ≤ r) :
    need ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard := by
  have hguard : (D == 0 || avMask % 1048576 != 0) = false := by
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    simp [checkDual, hc] at h
  rw [checkDual, hguard] at h
  dsimp only at h
  rcases hia : itemsAccum fm pMask items with
    ⟨ok, totAl, v0, v1, v2, v3, v4, v5, h2, h3, h4, h5⟩
  rw [hia] at h
  dsimp only at h
  have hok_lt : (!ok || totAl >= 4096) = false := by
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    rw [ite_eq_left hc] at h
    exact Bool.false_ne_true h
  rw [ite_eq_right (Bool.eq_false_iff.mp hok_lt)] at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_le] at hok_lt
  have his := itemsAccum_spec hfm pMask items (by rw [hia]; exact hok_lt.1)
  rw [hia] at his
  dsimp only at his
  obtain ⟨_, hV_le, hH_le, hv0, hv1, hv2, hv3, hv4, hv5, hh2, hh3, hh4, hh5, hbd⟩ := his
  have hV4096 : ∀ b : ℕ, itemsV items b < 4096 := fun b ↦ (hV_le b).trans_lt hok_lt.2
  have hH4096 : ∀ b : ℕ, itemsH fm items b < 4096 := fun b ↦ (hH_le b).trans_lt hok_lt.2
  have he0 := sumExcess10_eq D v0 (fun j ↦ itemsV items j) (fun j _ ↦ hV4096 j) hv0
  have he1 := sumExcess10_eq D v1 (fun j ↦ itemsV items (10 + j)) (fun j _ ↦ hV4096 _) hv1
  have he2 := sumExcess10_eq D v2 (fun j ↦ itemsV items (20 + j)) (fun j _ ↦ hV4096 _) hv2
  have he3 := sumExcess10_eq D v3 (fun j ↦ itemsV items (30 + j)) (fun j _ ↦ hV4096 _) hv3
  have he4 := sumExcess10_eq D v4 (fun j ↦ itemsV items (40 + j)) (fun j _ ↦ hV4096 _) hv4
  have he5 := sumExcess10_eq D v5 (fun j ↦ itemsV items (50 + j)) (fun j _ ↦ hV4096 _) hv5
  have hs2 := sumSlack10_eq avMask 20 lam h2 (fun j ↦ itemsH fm items (20 + j))
    (fun j _ ↦ hH4096 _) hh2
  have hs3 := sumSlack10_eq avMask 30 lam h3 (fun j ↦ itemsH fm items (30 + j))
    (fun j _ ↦ hH4096 _) hh3
  have hs4 := sumSlack10_eq avMask 40 lam h4 (fun j ↦ itemsH fm items (40 + j))
    (fun j _ ↦ hH4096 _) hh4
  have hs5 := sumSlack10_eq avMask 50 lam h5 (fun j ↦ itemsH fm items (50 + j))
    (fun j _ ↦ hH4096 _) hh5
  norm_num at hs2 hs3 hs4 hs5
  let fv : ℕ → ℕ := fun i ↦ itemsV items i - D
  have hex_eq : sumExcess10 D v0 + sumExcess10 D v1 + sumExcess10 D v2 + sumExcess10 D v3 +
      sumExcess10 D v4 + sumExcess10 D v5 = ∑ v : Fin 60, (itemsV items v.val - D) := by
    rw [he0, he1, he2, he3, he4, he5, Fin.sum_univ_eq_sum_range (fun i ↦ itemsV items i - D) 60]
    have hadd : ∀ n : ℕ, (∑ i ∈ Finset.range n, fv i) + ∑ j ∈ Finset.range 10, fv (n + j) =
        ∑ i ∈ Finset.range (n + 10), fv i :=
      fun n ↦ (Finset.sum_range_add fv n 10).symm
    change (∑ j ∈ Finset.range 10, fv j) + (∑ j ∈ Finset.range 10, fv (10 + j)) +
        (∑ j ∈ Finset.range 10, fv (20 + j)) + (∑ j ∈ Finset.range 10, fv (30 + j)) +
        (∑ j ∈ Finset.range 10, fv (40 + j)) + (∑ j ∈ Finset.range 10, fv (50 + j)) =
      ∑ i ∈ Finset.range 60, fv i
    rw [hadd 10, hadd 20, hadd 30, hadd 40, hadd 50]
  let fh : ℕ → ℕ := fun i ↦
    if 20 ≤ i ∧ bitAt avMask i = true then itemsH fm items i - lam else 0
  have h20_zero : ∑ i ∈ Finset.range 20, fh i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi20 := Finset.mem_range.mp hi
    simp [fh, show ¬ (20 ≤ i) by omega]
  have hsl_eq : sumSlack10 (avMask / 1048576) lam h2 +
      sumSlack10 (avMask / 1073741824) lam h3 +
      sumSlack10 (avMask / 1099511627776) lam h4 +
      sumSlack10 (avMask / 1125899906842624) lam h5 =
      ∑ x : Fin 60, (if 20 ≤ x.val ∧ bitAt avMask x.val = true
        then itemsH fm items x.val - lam else 0) := by
    rw [hs2, hs3, hs4, hs5, Fin.sum_univ_eq_sum_range fh 60]
    have hadd : ∀ n : ℕ, (∑ i ∈ Finset.range n, fh i) + ∑ j ∈ Finset.range 10, fh (n + j) =
        ∑ i ∈ Finset.range (n + 10), fh i :=
      fun n ↦ (Finset.sum_range_add fh n 10).symm
    have hsub : ∀ (lo j : ℕ), 20 ≤ lo →
        (if bitAt avMask (lo + j) = true then itemsH fm items (lo + j) - lam else 0) =
          fh (lo + j) := by
      intro lo j hlo; simp [fh, show 20 ≤ lo + j by omega]
    have hs2' : ∑ j ∈ Finset.range 10, (if bitAt avMask (20 + j) = true
          then itemsH fm items (20 + j) - lam else 0) = ∑ j ∈ Finset.range 10, fh (20 + j) :=
      Finset.sum_congr rfl fun j _ ↦ hsub 20 j (by omega)
    have hs3' : ∑ j ∈ Finset.range 10, (if bitAt avMask (30 + j) = true
          then itemsH fm items (30 + j) - lam else 0) = ∑ j ∈ Finset.range 10, fh (30 + j) :=
      Finset.sum_congr rfl fun j _ ↦ hsub 30 j (by omega)
    have hs4' : ∑ j ∈ Finset.range 10, (if bitAt avMask (40 + j) = true
          then itemsH fm items (40 + j) - lam else 0) = ∑ j ∈ Finset.range 10, fh (40 + j) :=
      Finset.sum_congr rfl fun j _ ↦ hsub 40 j (by omega)
    have hs5' : ∑ j ∈ Finset.range 10, (if bitAt avMask (50 + j) = true
          then itemsH fm items (50 + j) - lam else 0) = ∑ j ∈ Finset.range 10, fh (50 + j) :=
      Finset.sum_congr rfl fun j _ ↦ hsub 50 j (by omega)
    rw [hs2', hs3', hs4', hs5']
    change (∑ j ∈ Finset.range 10, fh (20 + j)) + (∑ j ∈ Finset.range 10, fh (30 + j)) +
        (∑ j ∈ Finset.range 10, fh (40 + j)) + (∑ j ∈ Finset.range 10, fh (50 + j)) =
      ∑ i ∈ Finset.range 60, fh i
    rw [← zero_add (∑ j ∈ Finset.range 10, fh (20 + j)), ← h20_zero, hadd 20, hadd 30,
      hadd 40, hadd 50]
  obtain ⟨U, hU_coe⟩ : ∃ U : Finset (Fin 60),
      (U : Set (Fin 60)) = (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ :=
    ⟨(Set.toFinite _).toFinset, Set.Finite.coe_toFinset _⟩
  obtain ⟨A, hA_coe⟩ : ∃ A : Finset (Fin 60),
      (A : Set (Fin 60)) = (S : Set (Fin 60)) ∩ maskToSet avMask :=
    ⟨(Set.toFinite _).toFinset, Set.Finite.coe_toFinset _⟩
  have hU_ncard : (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard = U.card := by
    rw [← hU_coe, Set.ncard_coe_finset]
  have hA_ncard : ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard = A.card := by
    rw [← hA_coe, Set.ncard_coe_finset]
  have hS_sub_A : (S : Set (Fin 60)) ⊆ maskToSet pMask ∪ (A : Set (Fin 60)) := fun x hx ↦ by
    rw [hA_coe]; exact (hSav hx).elim Or.inl fun hxav ↦ Or.inr ⟨hx, hxav⟩
  have htot_bd := hbd hpS hS_sub_A (by rw [hU_coe])
  have hU_card : U.card = ∑ v : Fin 60, if v ∈ U then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]; symm; simp [Finset.sum_ite_mem]
  have hU_sum : (∑ v : Fin 60, if v ∈ U then D else 0) = D * U.card := by
    rw [hU_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvU : v ∈ U <;> simp [hvU]
  have hU_bd : (∑ v : Fin 60, if v ∈ U then itemsV items v.val else 0) ≤
      D * U.card + ∑ v : Fin 60, (itemsV items v.val - D) := by
    calc (∑ v : Fin 60, if v ∈ U then itemsV items v.val else 0)
        ≤ ∑ v : Fin 60, ((if v ∈ U then D else 0) + (itemsV items v.val - D)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs <;> omega
      _ = (∑ v : Fin 60, if v ∈ U then D else 0) + ∑ v : Fin 60, (itemsV items v.val - D) :=
          Finset.sum_add_distrib
      _ = D * U.card + ∑ v : Fin 60, (itemsV items v.val - D) := by
          rw [hU_sum]
  have hA_card : A.card = ∑ x : Fin 60, if x ∈ A then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]; symm; simp [Finset.sum_ite_mem]
  have hA_sum : (∑ x : Fin 60, if x ∈ A then lam else 0) = lam * A.card := by
    rw [hA_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxA : x ∈ A <;> simp [hxA]
  have h20_av : ∀ x : Fin 60, x ∈ A → 20 ≤ x.val := fun x hx ↦ by
    have hx' : x ∈ (S : Set (Fin 60)) ∩ maskToSet avMask := by rwa [← hA_coe, Finset.mem_coe]
    by_contra hx20
    have hfalse : bitAt avMask x.val = false :=
      bitAt_eq_false_of_mod_two_pow_eq_zero (show avMask % 2 ^ 20 = 0 by simpa using hav20)
        (by omega)
    exact Bool.false_ne_true (hfalse ▸ (hx'.2 : bitAt avMask x.val = true))
  have hA_bd : (∑ x : Fin 60, if x ∈ A then itemsH fm items x.val else 0) ≤
      lam * A.card + ∑ x : Fin 60, (if 20 ≤ x.val ∧ bitAt avMask x.val = true
        then itemsH fm items x.val - lam else 0) := by
    calc (∑ x : Fin 60, if x ∈ A then itemsH fm items x.val else 0)
        ≤ ∑ x : Fin 60, ((if x ∈ A then lam else 0) +
            (if 20 ≤ x.val ∧ bitAt avMask x.val = true
              then itemsH fm items x.val - lam else 0)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hxA : x ∈ A
          · have hx20 := h20_av x hxA
            have hx' : x ∈ (S : Set (Fin 60)) ∩ maskToSet avMask := by
              rwa [← hA_coe, Finset.mem_coe]
            have hxbit : bitAt avMask x.val = true := hx'.2
            simp only [hxA, ↓reduceIte, hx20, hxbit, and_self]
            omega
          · simp [hxA]
      _ = (∑ x : Fin 60, if x ∈ A then lam else 0) +
            ∑ x : Fin 60, (if 20 ≤ x.val ∧ bitAt avMask x.val = true
              then itemsH fm items x.val - lam else 0) := Finset.sum_add_distrib
      _ = lam * A.card + ∑ x : Fin 60, (if 20 ≤ x.val ∧ bitAt avMask x.val = true
            then itemsH fm items x.val - lam else 0) := by
          rw [hA_sum]
  by_contra hlt
  rw [hU_ncard] at hlt
  have hU_le : U.card ≤ need - 1 := by omega
  have hDU : D * U.card ≤ D * (need - 1) := Nat.mul_le_mul_left D hU_le
  have hlA : lam * A.card ≤ r * lam := by
    calc lam * A.card ≤ lam * r := Nat.mul_le_mul_left lam (hA_ncard ▸ hcard)
      _ = r * lam := Nat.mul_comm lam r
  have hgt : totAl > (∑ v : Fin 60, (itemsV items v.val - D)) + D * (need - 1) + r * lam +
      ∑ x : Fin 60, (if 20 ≤ x.val ∧ bitAt avMask x.val = true
        then itemsH fm items x.val - lam else 0) := by
    rw [← hex_eq, ← hsl_eq]
    exact of_decide_eq_true h
  omega

/-- Soundness of the branch-and-bound + dual-LP certificate verifier `checkCert`. -/
theorem checkCert_sound {fm : FortMap} (hfm : fmValid fm = true) {need : ℕ} {c : Cert} :
    ∀ {r pMask avMask : ℕ},
      checkCert fm need r pMask avMask c = true →
      avMask % 1048576 = 0 →
      ∀ {S : Finset (Fin 60)},
        maskToSet pMask ⊆ (S : Set (Fin 60)) →
        (S : Set (Fin 60)) ⊆ maskToSet pMask ∪ maskToSet avMask →
        ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard ≤ r →
        need ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard := by
  induction c with
  | b v y n ihy ihn =>
    intro r pMask avMask hc hav20 S hpS hSav hcard
    have hguard : (r == 0 || v >= 60 || !bitAt avMask v) = false := by
      by_contra h
      simp only [Bool.not_eq_false] at h
      simp [checkCert, h] at hc
    rw [checkCert, hguard, ite_eq_right (by decide), Bool.and_eq_true] at hc
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
      Bool.not_eq_false'] at hguard
    obtain ⟨⟨hr0, hv60⟩, hbit_av⟩ := hguard
    let vf : Fin 60 := ⟨v, hv60⟩
    have hv20 : 20 ≤ v := by
      by_contra hlt20
      have hfalse : bitAt avMask v = false :=
        bitAt_eq_false_of_mod_two_pow_eq_zero (show avMask % 2 ^ 20 = 0 by simpa using hav20)
          (by omega)
      exact Bool.false_ne_true (hfalse ▸ hbit_av)
    have hav2_mod : Nat.xor avMask (2 ^ v) % 1048576 = 0 := by
      rw [show (1048576 : ℕ) = 2 ^ 20 by decide]
      refine mod_two_pow_eq_zero_of_forall_lt fun i hi ↦ ?_
      have h1 := bitAt_eq_false_of_mod_two_pow_eq_zero (k := 20)
        (show avMask % 2 ^ 20 = 0 by simpa using hav20) hi
      have h2 : bitAt (2 ^ v) i = false := by
        rw [bitAt_two_pow]; exact decide_eq_false (by omega)
      rw [bitAt_xor, h1, h2]
      rfl
    have hav2_set : maskToSet (Nat.xor avMask (2 ^ v)) = maskToSet avMask \ {vf} :=
      maskToSet_xor_pow2 (v := vf) hbit_av
    by_cases hvS : vf ∈ (S : Set (Fin 60))
    · refine ihy hc.1 hav2_mod ?_ ?_ ?_
      · rw [maskToSet_lor_pow2 pMask vf]
        exact Set.insert_subset_iff.mpr ⟨hvS, hpS⟩
      · rw [maskToSet_lor_pow2 pMask vf, hav2_set]
        intro x hx
        by_cases hxv : x = vf
        · exact Or.inl (by simp [hxv])
        · rcases hSav hx with hxp | hxav
          · exact Or.inl (Or.inr hxp)
          · exact Or.inr ⟨hxav, hxv⟩
      · have hins : (S : Set (Fin 60)) ∩ maskToSet avMask =
            insert vf ((S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v))) := by
          rw [hav2_set]
          ext x
          by_cases hxv : x = vf
          · subst hxv; simp [hvS, show vf ∈ maskToSet avMask from hbit_av]
          · simp [hxv]
        have hnot : vf ∉ (S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v)) := by
          rw [hav2_set]; simp
        have hnc : ((S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v))).ncard + 1 =
            ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard := by
          rw [hins, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
        omega
    · refine ihn hc.2 hav2_mod hpS ?_ ?_
      · rw [hav2_set]
        intro x hx
        rcases hSav hx with hxp | hxav
        · exact Or.inl hxp
        · exact Or.inr ⟨hxav, fun hxv ↦ hvS (hxv ▸ hx)⟩
      · have hsub : (S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v)) ⊆
            (S : Set (Fin 60)) ∩ maskToSet avMask := by
          rw [hav2_set]; exact Set.inter_subset_inter_right _ Set.sdiff_subset
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard
  | r0 fids =>
    intro r pMask avMask hc _ S _ hSav hcard
    rw [checkCert, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, hbase⟩
    have hcard0 : ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard = 0 := Nat.eq_zero_of_le_zero hcard
    have hemp : ((S : Set (Fin 60)) ∩ maskToSet avMask) = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hcard0
    have hSsub : (S : Set (Fin 60)) ⊆ maskToSet pMask := fun x hx ↦
      (hSav hx).elim id fun hxav ↦ absurd ⟨hx, hxav⟩ (Set.eq_empty_iff_forall_notMem.mp hemp x)
    exact checkBase_sound hfm hbase (Set.disjoint_compl_right_iff_subset.mpr hSsub)
  | r1 base groups =>
    intro r pMask avMask hc _ S _ hSav hcard
    rw [checkCert, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact checkR1_sound hfm hc.1.1 hc.1.2 hc.2 hSav hcard
  | lp D lam items =>
    intro r pMask avMask hc hav20 S hpS hSav hcard
    exact checkDual_sound hfm hc hav20 hpS hSav hcard

/-- Root entry point: a verified certificate starting at `(k, 0, nordic32CoreMask)` proves
`nordic32Graph.powerDomMaxObs k ≤ 60 - need`. -/
theorem checkCert_sound_core {fm : FortMap} (hfm : fmValid fm = true)
    {k need : ℕ} (hneed : need ≤ 60) {c : Cert}
    (hc : checkCert fm need k 0 nordic32CoreMask c = true) :
    nordic32Graph.powerDomMaxObs k ≤ 60 - need := by
  refine nordic32_maxObs_le_of_core hneed fun S hScore hScard ↦ ?_
  refine checkCert_sound hfm hc (by decide) (by simp [maskToSet_zero])
    (by rw [maskToSet_zero, Set.empty_union]; exact hScore) ?_
  calc ((S : Set (Fin 60)) ∩ maskToSet nordic32CoreMask).ncard
      ≤ (S : Set (Fin 60)).ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ k := hScard

/-- Core certificate invariant over a subtree `(need, r, pMask, avMask)`. -/
def CoreObsBound (need r pMask avMask : ℕ) : Prop :=
  ∀ {S : Finset (Fin 60)},
    maskToSet pMask ⊆ (S : Set (Fin 60)) →
    (S : Set (Fin 60)) ⊆ maskToSet pMask ∪ maskToSet avMask →
    ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard ≤ r →
    need ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard

/-- Combines left (`v ∈ S`) and right (`v ∉ S`) subtree bounds across a branching vertex `v`. -/
theorem coreObsBound_branch {need r pMask avMask v : ℕ}
    (hguard : (r == 0 || v >= 60 || !bitAt avMask v) = false)
    (hy : CoreObsBound need (r - 1) (Nat.lor pMask (2 ^ v)) (Nat.xor avMask (2 ^ v)))
    (hn : CoreObsBound need r pMask (Nat.xor avMask (2 ^ v))) :
    CoreObsBound need r pMask avMask := by
  intro S hpS hSav hcard
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le,
    Bool.not_eq_false'] at hguard
  obtain ⟨⟨_, hv60⟩, hbit_av⟩ := hguard
  let vf : Fin 60 := ⟨v, hv60⟩
  have hav2_set : maskToSet (Nat.xor avMask (2 ^ v)) = maskToSet avMask \ {vf} :=
    maskToSet_xor_pow2 (v := vf) hbit_av
  by_cases hvS : vf ∈ (S : Set (Fin 60))
  · refine hy ?_ ?_ ?_
    · rw [maskToSet_lor_pow2 pMask vf]
      exact Set.insert_subset_iff.mpr ⟨hvS, hpS⟩
    · rw [maskToSet_lor_pow2 pMask vf, hav2_set]
      intro x hx
      by_cases hxv : x = vf
      · exact Or.inl (by simp [hxv])
      · rcases hSav hx with hxp | hxav
        · exact Or.inl (Or.inr hxp)
        · exact Or.inr ⟨hxav, hxv⟩
    · have hins : (S : Set (Fin 60)) ∩ maskToSet avMask =
          insert vf ((S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v))) := by
        rw [hav2_set]
        ext x
        by_cases hxv : x = vf
        · subst hxv; simp [hvS, show vf ∈ maskToSet avMask from hbit_av]
        · simp [hxv]
      have hnot : vf ∉ (S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v)) := by
        rw [hav2_set]; simp
      have hnc : ((S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v))).ncard + 1 =
          ((S : Set (Fin 60)) ∩ maskToSet avMask).ncard := by
        rw [hins, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
      omega
  · refine hn hpS ?_ ?_
    · rw [hav2_set]
      intro x hx
      rcases hSav hx with hxp | hxav
      · exact Or.inl hxp
      · exact Or.inr ⟨hxav, fun hxv ↦ hvS (hxv ▸ hx)⟩
    · have hsub : (S : Set (Fin 60)) ∩ maskToSet (Nat.xor avMask (2 ^ v)) ⊆
          (S : Set (Fin 60)) ∩ maskToSet avMask := by
        rw [hav2_set]; exact Set.inter_subset_inter_right _ Set.sdiff_subset
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard

/-- Derives a `CoreObsBound` directly from a verified subtree certificate `c`. -/
theorem coreObsBound_of_checkCert {fm : FortMap} (hfm : fmValid fm = true)
    {need r pMask avMask : ℕ} {c : Cert}
    (hc : checkCert fm need r pMask avMask c = true)
    (hav20 : avMask % 1048576 = 0) :
    CoreObsBound need r pMask avMask :=
  fun hpS hSav hcard ↦ checkCert_sound hfm hc hav20 hpS hSav hcard

/-- Root bound conversion from `CoreObsBound need k 0 nordic32CoreMask` to
`nordic32Graph.powerDomMaxObs k ≤ 60 - need`. -/
theorem maxObs_le_of_coreObsBound {k need : ℕ} (hneed : need ≤ 60)
    (hb : CoreObsBound need k 0 nordic32CoreMask) :
    nordic32Graph.powerDomMaxObs k ≤ 60 - need := by
  refine nordic32_maxObs_le_of_core hneed fun S hScore hScard ↦ ?_
  refine hb (by simp [maskToSet_zero]) (by rw [maskToSet_zero, Set.empty_union]; exact hScore) ?_
  calc ((S : Set (Fin 60)) ∩ maskToSet nordic32CoreMask).ncard
      ≤ (S : Set (Fin 60)).ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ k := hScard

end CertVerifier

end Papers.arxiv_2601_19775
