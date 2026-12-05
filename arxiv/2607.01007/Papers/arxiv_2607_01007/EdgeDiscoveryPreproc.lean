module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.EdgeSort
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Edge Discovery Data Structure (Lemma 2)

This module formalizes **Lemma 2** (`lemma:edge_discovery`, `main.tex:184–196`) unconditionally on
the standard Word-RAM (`Cslib.WordRAM.Code .standard 56`): given a sorted Wheeler NFA `A` (as an
edge list over any linearly ordered alphabet embedded into `ℕ`), we build an edge discovery data
structure (`EdgeDiscRep`) in `O(|A|)` time and space (`≤ 28 * n + 673 * m + 360` instructions,
`3 * n + 35 * m + 32` words) that answers any vertex-interval edge-discovery query `[i, j]` in
`O(1 + occ)` worst-case time (`≤ 560 * occ + 380` instructions), where `occ` is the number of
distinct outgoing labels from `[i, j]`, returning the exact duplicate-free set of
`(a, stepSet [i, j] a)` pairs while preserving the data structure without cleanup.

## Main definitions

* `Papers.arxiv_2607_01007.intervalOutLabels`: the exact `Finset` of labels with nonempty
  `A.stepSet I.toSet a`.
* `Papers.arxiv_2607_01007.EdgeDiscRep`: combined CSR + first/last Muthukrishnan CRQ invariant.
* `Papers.arxiv_2607_01007.edgeDiscPreprocCode`, `Papers.arxiv_2607_01007.edgeDiscQueryCode`:
  Word-RAM preprocessing and query subroutines.

## Main results

* `Papers.arxiv_2607_01007.edgeDiscPreprocCode_spec`: builds `EdgeDiscRep` in `O(|A|)` time.
* `Papers.arxiv_2607_01007.edgeDiscQueryCode_spec`: answers any `[i, j]` query in `O(1 + occ)`
  time with exact duplicate-free output matching `A.stepSet` and preserving `EdgeDiscRep`.
* `Papers.arxiv_2607_01007.lemma_edge_discovery`: **Lemma 2** (`main.tex:194–196`).
* `Papers.arxiv_2607_01007.lemma_edge_discovery_witness`: concrete non-vacuity witness on a
  4-vertex, 4-edge Wheeler NFA.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Outgoing label set and `EdgeDiscRep` representation invariant -/

/-- Exact finite set of alphabet labels admitting at least one outgoing edge from interval `I`. -/
@[expose]
noncomputable def intervalOutLabels {n : ℕ} {α : Type*}
    (A : Automaton (Fin n) α) (I : Interval n) : Finset α :=
  by classical exact (A.edges.filter (fun e ↦ e.1 ∈ I.toSet)).image (fun e ↦ e.2.2)

theorem mem_intervalOutLabels {n : ℕ} {α : Type*}
    {A : Automaton (Fin n) α} {I : Interval n} {a : α} :
    a ∈ intervalOutLabels A I ↔ (A.stepSet I.toSet a).Nonempty := by
  classical
  simp only [intervalOutLabels, Finset.mem_image, Finset.mem_filter, Set.Nonempty,
    Automaton.mem_stepSet_iff]
  constructor
  · rintro ⟨⟨u, v, a'⟩, ⟨hedge, hu⟩, rfl⟩
    exact ⟨v, u, hu, hedge⟩
  · rintro ⟨v, u, hu, hedge⟩
    exact ⟨(u, v, a), ⟨hedge, hu⟩, rfl⟩

/-- Combined edge-discovery data structure invariant at workspace `eb`: `(u, a', v)`-sorted CSR
with rank-space relabelling together with first- and last-occurrence Muthukrishnan CRQ structures
on `L[0..m-1]` whenever `1 ≤ m`. -/
structure EdgeDiscRep {n : ℕ} {α : Type*} [LinearOrder α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ) (m eb : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Sorted CSR + rank-space table. -/
  csr : CSREncodes A code m eb mem
  /-- First-occurrence colored range query structure on `L` (`1 ≤ m`). -/
  crq_first : 1 ≤ m →
    CRQRep false (fun e ↦ mem (edLAddr eb n + e)) m (edCrqFirstAddr eb n m) mem
  /-- Last-occurrence colored range query structure on `L` (`1 ≤ m`). -/
  crq_last : 1 ≤ m →
    CRQRep true (fun e ↦ mem (edLAddr eb n + e)) m (edCrqLastAddr eb n m) mem

/-! ### Memory framing lemmas for `CSREncodes`, `CRQRep`, and `EdgeDiscRep` -/

theorem csrEncodes_of_eq {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb : ℕ} {mem mem' : ℕ → ℕ}
    (hcsr : CSREncodes A code m eb mem)
    (heq : ∀ a, (Block.mk eb (n + 3 * m + 2)).Owns a → mem' a = mem a) :
    CSREncodes A code m eb mem' := by
  have hS : mem' (edSigmaAddr eb) = mem (edSigmaAddr eb) :=
    heq _ (by simp only [Block.Owns]; lia)
  have hO : ∀ u ≤ n, mem' (edOutOffAddr eb + u) = mem (edOutOffAddr eb + u) := fun u hu ↦
    heq _ (by simp only [Block.Owns]; lia)
  have hL : ∀ e < m, mem' (edLAddr eb n + e) = mem (edLAddr eb n + e) := fun e he ↦
    heq _ (by simp only [Block.Owns]; lia)
  have hH : ∀ e < m, mem' (edHeadAddr eb n m + e) = mem (edHeadAddr eb n m + e) := fun e he ↦
    heq _ (by simp only [Block.Owns]; lia)
  have hR : ∀ r < m, mem' (edOrigAddr eb n m + r) = mem (edOrigAddr eb n m + r) := fun r hr ↦
    heq _ (by simp only [Block.Owns]; lia)
  have hσm : mem (edSigmaAddr eb) ≤ m := hcsr.sigma_le
  refine ⟨by rw [hS]; exact hσm,
    fun hm ↦ by
    rw [hS]; exact hcsr.sigma_pos hm,
    fun hm ↦ by
    rw [hS]; exact hcsr.sigma_zero hm,
    by simpa using (hO 0 (Nat.zero_le n)).trans (by simpa using hcsr.off_zero),
    (hO n le_rfl).trans hcsr.off_end,
    fun u hu ↦ by
    rw [hO u (by lia), hO (u + 1) (by lia)]; exact hcsr.off_mono u hu,
    fun r₁ r₂ h1 h2 ↦ by
      rw [hS] at h2; rw [hR r₁ (by omega), hR r₂ (by omega)]; exact hcsr.orig_strict r₁ r₂ h1 h2,
    fun r hr ↦ by
    rw [hS] at hr; rw [hR r (by omega)]; exact hcsr.orig_mem r hr,
    fun e he ↦ by
    rw [hL e he, hS]; exact hcsr.L_lt e he,
    fun e he ↦ by
    rw [hH e he]; exact hcsr.Head_lt e he,
    ?_, ?_, ?_⟩
  · intro u e h1 h2
    rw [hO u.val (by omega)] at h1
    rw [hO (u.val + 1) (by omega)] at h2
    have he_lt : e < m := by
      have := csr_off_mono_le hcsr (u₁ := u.val + 1) (u₂ := n) (by omega) le_rfl
      rw [hcsr.off_end] at this; omega
    obtain ⟨v, a, hv, ha, hedge⟩ := hcsr.edge_of_slot u e h1 h2
    have hr_lt : mem (edLAddr eb n + e) < m := lt_of_lt_of_le (hcsr.L_lt e he_lt) hσm
    exact ⟨v, a, by
      rw [hH e he_lt]; exact hv,
      by rw [hL e he_lt, hR _ hr_lt]; exact ha, hedge⟩
  · intro u v a hedge
    obtain ⟨e, h1, h2, horig, hhead⟩ := hcsr.slot_of_edge u v a hedge
    have he_lt : e < m := by
      have := csr_off_mono_le hcsr (u₁ := u.val + 1) (u₂ := n) (by omega) le_rfl
      rw [hcsr.off_end] at this; lia
    have hr_lt : mem (edLAddr eb n + e) < m := lt_of_lt_of_le (hcsr.L_lt e he_lt) hσm
    exact ⟨e, by
      rw [hO u.val (by lia)]; exact h1,
      by rw [hO (u.val + 1) (by lia)]; exact h2,
      by rw [hL e he_lt, hR _ hr_lt]; exact horig,
      by rw [hH e he_lt]; exact hhead⟩
  · intro u hu e₁ e₂ h1 h12 h2
    rw [hO u (by omega)] at h1
    rw [hO (u + 1) (by omega)] at h2
    have he2_lt : e₂ < m := by
      have := csr_off_mono_le hcsr (u₁ := u + 1) (u₂ := n) (by omega) le_rfl
      rw [hcsr.off_end] at this; omega
    rw [hL e₁ (by omega), hL e₂ he2_lt, hH e₁ (by omega), hH e₂ he2_lt]
    exact hcsr.sorted_within u hu e₁ e₂ h1 h12 h2

theorem crqRep_of_eq (isLast : Bool) {m cb : ℕ} {A A' mem mem' : ℕ → ℕ}
    (hm : 1 ≤ m)
    (hrep : CRQRep isLast A m cb mem)
    (hA_eq : ∀ e < m, A' e = A e)
    (hR_eq : ∀ a, (Block.mk cb (9 * m + 7)).Owns a → mem' a = mem a) :
    CRQRep isLast A' m cb mem' := by
  have hps_eq : ∀ i < m, mem' (crqPSAddr cb + i) = mem (crqPSAddr cb + i) := fun i hi ↦
    hR_eq _ (by simp only [Block.Owns]; lia)
  have hrmq_eq : ∀ a, (Block.mk (crqRmqAddr cb m) (rmqSpace m)).Owns a → mem' a = mem a :=
    fun a ha ↦ hR_eq a (by simp only [Block.Owns] at ha ⊢; lia)
  refine ⟨fun i hi ↦ ?_,
    ⟨by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_b,
     by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_twoB,
     by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_m,
     by rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]; exact hrep.rmq_ok.hdr_L,
     fun v hv1 hv2 ↦ by
       have := rmqTwoB_le hm
       rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]
       exact hrep.rmq_ok.lsb_ok v hv1 hv2,
     fun k hk1 hk2 ↦ by
       have := rmqM_le hm
       rw [hrmq_eq _ (by simp only [Block.Owns]; lia)]
       exact hrep.rmq_ok.log_ok k hk1 hk2,
     fun r' hr' ↦ by
       have hmeq : mem' (rmqMaskAddr (crqRmqAddr cb m) m + r') =
           mem (rmqMaskAddr (crqRmqAddr cb m) m + r') :=
         hrmq_eq _ (by simp only [Block.Owns]; lia)
       have ⟨h1, h2⟩ := hrep.rmq_ok.mask_ok r' hr'
       dsimp only
       rw [hmeq]
       refine ⟨h1, fun offL hoffL ↦ ?_⟩
       have ⟨hp, hd⟩ := h2 offL hoffL
       refine ⟨hp, fun d hlsb ↦ ?_⟩
       have ⟨hle, hopt⟩ := hd d hlsb
       refine ⟨hle, fun t ht1 ht2 ↦ ?_⟩
       have hidx_lt : r' / rmqB m * rmqB m + offL + d < m := by
         have hdm : r' / rmqB m * rmqB m + r' % rmqB m = r' := by
           rw [Nat.mul_comm]; exact Nat.div_add_mod r' (rmqB m)
         omega
       rw [hps_eq _ hidx_lt, hps_eq t (by omega)]
       exact hopt t ht1 ht2,
     fun k hk j hj ↦ by
       have hmL := rmqM_mul_L_lt hm
       have hkm : k * rmqM m + j < rmqM m * rmqL m := by
         have h1 : (k + 1) * rmqM m ≤ rmqL m * rmqM m := Nat.mul_le_mul_right _ (by lia)
         rw [Nat.add_mul, one_mul] at h1
         have : j < rmqM m := by have := Nat.two_pow_pos k; lia
         have hcomm : rmqL m * rmqM m = rmqM m * rmqL m := Nat.mul_comm _ _
         lia
       have hmeq : mem' (rmqStAddr (crqRmqAddr cb m) m + k * rmqM m + j) =
           mem (rmqStAddr (crqRmqAddr cb m) m + k * rmqM m + j) :=
         hrmq_eq _ (by simp only [Block.Owns]; lia)
       rw [hmeq]
       have ⟨h1, h2, h3⟩ := hrep.rmq_ok.st_ok k hk j hj
       refine ⟨h1, h2, fun t ht1 ht2 ↦ ?_⟩
       have hidx_lt : mem (rmqStAddr (crqRmqAddr cb m) m + k * rmqM m + j) < m :=
         lt_of_lt_of_le h2 (Nat.min_le_left _ _)
       have ht_lt : t < m := lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
       rw [hps_eq _ hidx_lt, hps_eq t ht_lt]
       exact h3 t ht1 ht2⟩⟩
  · have hps := hrep.ps_ok i hi
    rw [hps_eq i hi]
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte] at hps ⊢
      exact isPredVal_of_eq hps (fun j hj ↦ (hA_eq j (by omega)).symm)
    · simp only [↓reduceIte] at hps ⊢
      exact isSuccVal_of_eq hps hi (fun j hj ↦ (hA_eq j hj).symm)

/-- Any memory modification disjoint from `[eb, eb + edSpace n m)` preserves `EdgeDiscRep`. -/
theorem edgeDiscRep_of_modifies_disj {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb : ℕ} {S : Finset ℕ} {mem mem' : ℕ → ℕ}
    (hrep : EdgeDiscRep A code m eb mem)
    (hmod : Modifies S mem mem')
    (hdisj : ∀ a, (Block.mk eb (edSpace n m)).Owns a → a ∉ S) :
    EdgeDiscRep A code m eb mem' := by
  refine ⟨csrEncodes_of_eq hrep.csr (fun a ha ↦ hmod a (hdisj a (by
        simp only [Block.Owns] at ha ⊢; lia))),
    fun hm ↦ crqRep_of_eq false hm (hrep.crq_first hm)
      (fun e he ↦ hmod _ (hdisj _ (by simp only [Block.Owns]; lia)))
      (fun a ha ↦ hmod a (hdisj a (by simp only [Block.Owns] at ha ⊢; lia))),
    fun hm ↦ crqRep_of_eq true hm (hrep.crq_last hm)
      (fun e he ↦ hmod _ (hdisj _ (by simp only [Block.Owns]; lia)))
      (fun a ha ↦ hmod a (hdisj a (by simp only [Block.Owns] at ha ⊢; lia)))⟩

/-- Number of distinct rank-space labels in `L[outOff[i] .. outOff[j + 1] - 1]` equals
`(intervalOutLabels A I).card` when `outOff[i] < outOff[j + 1]`. -/
theorem csr_crq_card_eq_outLabels (isLast : Bool) {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb : ℕ} {mem : ℕ → ℕ}
    (hcsr : CSREncodes A code m eb mem) (I : Interval n)
    (hie_lt : mem (edOutOffAddr eb + I.lo.val) < mem (edOutOffAddr eb + (I.hi.val + 1))) :
    (crqTargets isLast (fun e ↦ mem (edLAddr eb n + e))
      (mem (edOutOffAddr eb + I.lo.val)) (mem (edOutOffAddr eb + (I.hi.val + 1)) - 1)).card =
      (intervalOutLabels A I).card := by
  rw [crqTargets_card_eq_distinct]
  classical
  have hj_le : mem (edOutOffAddr eb + (I.hi.val + 1)) ≤ m := by
    rw [← hcsr.off_end]; exact csr_off_mono_le hcsr (by lia) le_rfl
  -- Bijection between `intervalOutLabels A I` and `(Icc ie (je - 1)).image L`
  refine (Finset.card_bij (s := intervalOutLabels A I)
      (t := (Finset.Icc (mem (edOutOffAddr eb + I.lo.val))
        (mem (edOutOffAddr eb + (I.hi.val + 1)) - 1)).image (fun e ↦ mem (edLAddr eb n + e)))
      (fun a ha ↦
        have hne := mem_intervalOutLabels.1 ha
        have hstep := (Automaton.mem_stepSet_iff _ _ _ _).1 hne.choose_spec
        let e := (hcsr.slot_of_edge hstep.choose hne.choose a hstep.choose_spec.2).choose
        mem (edLAddr eb n + e))
      ?_ ?_ ?_).symm
  · intro a ha
    have hne := mem_intervalOutLabels.1 ha
    have hstep := (Automaton.mem_stepSet_iff _ _ _ _).1 hne.choose_spec
    set u := hstep.choose
    have huI : u ∈ I.toSet := hstep.choose_spec.1
    rw [Interval.mem_toSet, Interval.mem_iff] at huI
    have hslot := (hcsr.slot_of_edge u hne.choose a hstep.choose_spec.2).choose_spec
    set e := (hcsr.slot_of_edge u hne.choose a hstep.choose_spec.2).choose
    have he1 : mem (edOutOffAddr eb + I.lo.val) ≤ e :=
      le_trans (csr_off_mono_le hcsr (Fin.le_def.1 huI.1) (by lia)) hslot.1
    have he2 : e ≤ mem (edOutOffAddr eb + (I.hi.val + 1)) - 1 := by
      have := csr_off_mono_le hcsr (u₁ := u.val + 1) (u₂ := I.hi.val + 1)
        (Nat.add_le_add_right (Fin.le_def.1 huI.2) 1) (by lia)
      lia
    exact Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he1, he2⟩, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hs₁ := (Automaton.mem_stepSet_iff _ _ _ _).1 (mem_intervalOutLabels.1 ha₁).choose_spec
    have hs₂ := (Automaton.mem_stepSet_iff _ _ _ _).1 (mem_intervalOutLabels.1 ha₂).choose_spec
    have h1 := (hcsr.slot_of_edge _ _ a₁ hs₁.choose_spec.2).choose_spec
    have h2 := (hcsr.slot_of_edge _ _ a₂ hs₂.choose_spec.2).choose_spec
    apply code.injective
    rw [← h1.2.2.1, ← h2.2.2.1, heq]
  · intro r hr
    obtain ⟨e, heIcc, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨he1, he2⟩ := Finset.mem_Icc.1 heIcc
    obtain ⟨u, hu1, hu2, hu_lo, hu_hi⟩ := csr_owner_of_slot hcsr (Fin.le_def.1 I.le) I.hi.isLt
      he1 (by omega)
    obtain ⟨v, a, _, ha_code, hedge⟩ := hcsr.edge_of_slot u e hu_lo hu_hi
    have ha_mem : a ∈ intervalOutLabels A I := by
      rw [mem_intervalOutLabels]
      exact ⟨v, (Automaton.mem_stepSet_iff _ _ _ _).2 ⟨u,
        (Interval.mem_toSet _ _).2 ((Interval.mem_iff _ _).2
          ⟨Fin.le_def.2 hu1, Fin.le_def.2 hu2⟩), hedge⟩⟩
    refine ⟨a, ha_mem, ?_⟩
    dsimp only
    have hst := (Automaton.mem_stepSet_iff _ _ _ _).1 (mem_intervalOutLabels.1 ha_mem).choose_spec
    set hu' := hst.choose
    have hslot := (hcsr.slot_of_edge hu' (mem_intervalOutLabels.1 ha_mem).choose a
      hst.choose_spec.2).choose_spec
    set e' := (hcsr.slot_of_edge hu' (mem_intervalOutLabels.1 ha_mem).choose a
      hst.choose_spec.2).choose
    have he'_lt : e' < m := by
      have := csr_off_mono_le hcsr (u₁ := hu'.val + 1) (u₂ := n) (by omega) le_rfl
      rw [hcsr.off_end] at this; have := hslot.2.1; lia
    have hr1 : mem (edLAddr eb n + e') < mem (edSigmaAddr eb) := hcsr.L_lt e' he'_lt
    have hr2 : mem (edLAddr eb n + e) < mem (edSigmaAddr eb) := hcsr.L_lt e (by lia)
    have horig : mem (edOrigAddr eb n m + mem (edLAddr eb n + e')) =
        mem (edOrigAddr eb n m + mem (edLAddr eb n + e)) :=
      hslot.2.2.1.trans ha_code
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hcsr.orig_strict _ _ hlt hr2; lia
    · have := hcsr.orig_strict _ _ hgt hr1; lia

/-! ### Register bank (`Fin 56`) with disjoint embedded sort (`22..41`) & CRQ (`22..55`) banks -/

namespace EdReg

/-- Vertex count `n`. -/ abbrev edN : Fin 56 := ⟨0, by decide⟩
/-- Edge count `m`. -/ abbrev edM : Fin 56 := ⟨1, by decide⟩
/-- Input edge-list base address `eBase`. -/ abbrev edEBase : Fin 56 := ⟨2, by decide⟩
/-- Edge-discovery workspace base address `eb`. -/ abbrev edEb : Fin 56 := ⟨3, by decide⟩
/-- Query interval lower endpoint `i`. -/ abbrev edI : Fin 56 := ⟨4, by decide⟩
/-- Query interval upper endpoint `j`. -/ abbrev edJ : Fin 56 := ⟨5, by decide⟩
/-- Output distinct-label count `occ`. -/ abbrev edOcc : Fin 56 := ⟨6, by decide⟩
/-- Constant register `1`. -/ abbrev edOne : Fin 56 := ⟨7, by decide⟩
/-- Constant register `0`. -/ abbrev edZero : Fin 56 := ⟨8, by decide⟩
/-- Base address of CSR offset array `outOff`. -/ abbrev edOutOff : Fin 56 := ⟨9, by decide⟩
/-- Base address of rank-label array `L`. -/ abbrev edL : Fin 56 := ⟨10, by decide⟩
/-- Base address of edge-head array `Head`. -/ abbrev edHead : Fin 56 := ⟨11, by decide⟩
/-- Base address of output queue `Q`. -/ abbrev edQ : Fin 56 := ⟨12, by decide⟩
/-- Base address of lower-endpoint table `Elo`. -/ abbrev edElo : Fin 56 := ⟨13, by decide⟩
/-- Base address of upper-endpoint table `Ehi`. -/ abbrev edEhi : Fin 56 := ⟨14, by decide⟩
/-- Base address of temporary CRQ buffer `tmpOut`. -/ abbrev edTmpOut : Fin 56 := ⟨15, by decide⟩
/-- Scratch register `edS0`. -/ abbrev edS0 : Fin 56 := ⟨16, by decide⟩
/-- Scratch register `edS1`. -/ abbrev edS1 : Fin 56 := ⟨17, by decide⟩
/-- Scratch register `edS2`. -/ abbrev edS2 : Fin 56 := ⟨18, by decide⟩
/-- Scratch register `edS3`. -/ abbrev edS3 : Fin 56 := ⟨19, by decide⟩
/-- Scratch register `edS4`. -/ abbrev edS4 : Fin 56 := ⟨20, by decide⟩
/-- Scratch register `edS5`. -/ abbrev edS5 : Fin 56 := ⟨21, by decide⟩

/-- Disjoint embedding of `EdSortReg` (`Fin 20`) into registers `22..41`. -/
@[expose]
def edSortEmbed (i : Fin 20) : Fin 56 := ⟨22 + i.val, by omega⟩

/-- Disjoint embedding of `CRQReg` (`Fin 34`) into registers `22..55`. -/
@[expose]
def edCrqEmbed (i : Fin 34) : Fin 56 := ⟨22 + i.val, by omega⟩

theorem edSortEmbed_injective : Function.Injective edSortEmbed := fun i j h ↦ by
  apply Fin.ext; have := congrArg Fin.val h; simp only [edSortEmbed] at this; omega

theorem edCrqEmbed_injective : Function.Injective edCrqEmbed := fun i j h ↦ by
  apply Fin.ext; have := congrArg Fin.val h; simp only [edCrqEmbed] at this; omega

/-- Embedded sort `sN` register. -/ abbrev edSN : Fin 56 := edSortEmbed EdSortReg.sN
/-- Embedded sort `sM` register. -/ abbrev edSM : Fin 56 := edSortEmbed EdSortReg.sM
/-- Embedded sort `sEBase` register. -/ abbrev edSEBase : Fin 56 := edSortEmbed EdSortReg.sEBase
/-- Embedded sort `sEb` register. -/ abbrev edSEb : Fin 56 := edSortEmbed EdSortReg.sEb
/-- Embedded CRQ `cA` register. -/ abbrev edCA : Fin 56 := edCrqEmbed CRQReg.cA
/-- Embedded CRQ `cN` register. -/ abbrev edCN : Fin 56 := edCrqEmbed CRQReg.cN
/-- Embedded CRQ `cU` register. -/ abbrev edCU : Fin 56 := edCrqEmbed CRQReg.cU
/-- Embedded CRQ `cCb` register. -/ abbrev edCCb : Fin 56 := edCrqEmbed CRQReg.cCb
/-- Embedded CRQ `cL` register. -/ abbrev edCL : Fin 56 := edCrqEmbed CRQReg.cL
/-- Embedded CRQ `cR` register. -/ abbrev edCR : Fin 56 := edCrqEmbed CRQReg.cR
/-- Embedded CRQ `cOut` register. -/ abbrev edCOut : Fin 56 := edCrqEmbed CRQReg.cOut
/-- Embedded CRQ `cOcc` register. -/ abbrev edCOcc : Fin 56 := edCrqEmbed CRQReg.cOcc

end EdReg

open EdReg

/-! ### Phase 1: `O(|A|)` Edge Discovery Preprocessing -/

/-- Word-RAM preprocessing program for Lemma 2: builds the sorted CSR + rank-space table via
`edBuildCSRCode`, and if `0 < m`, builds both first- and last-occurrence Muthukrishnan CRQ
structures on `L[0..m-1]`. -/
@[expose]
def edgeDiscPreprocCode : Code .standard 56 :=
  (ram[
    edSN ← edN;
    edSM ← edM;
    edSEBase ← edEBase;
    edSEb ← edEb
  ]).seq ((edBuildCSRCode.rename edSortEmbed).seq
  ((ram[ edZero ← #0 ]).seq
  (Code.branch (.lt edZero edM)
    ((ram[
      edS0 ← *edEb;
      edS1 ← edEb + edN;
      edS2 ← #2;
      edL ← edS1 + edS2;
      edS3 ← #7;
      edS4 ← edS3 * edM;
      edS5 ← edL + edS4;
      edCA ← edL;
      edCN ← edM;
      edCU ← edS0;
      edCCb ← edS5
    ]).seq (((crqPreprocCode false).rename edCrqEmbed).seq
    ((ram[
      edS3 ← #12;
      edS4 ← edS3 * edM;
      edS5 ← edS5 + edS4;
      edS3 ← #7;
      edS5 ← edS5 + edS3;
      edCA ← edL;
      edCN ← edM;
      edCU ← edS0;
      edCCb ← edS5
    ]).seq ((crqPreprocCode true).rename edCrqEmbed))))
    (ram[ edZero ← edZero ]))))

private theorem edPreprocPrep1_spec {n m w eBase eb σEff : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32)) {s₂ : Data 56}
    (s₂N : s₂.regs edN = n) (s₂M : s₂.regs edM = m) (s₂E : s₂.regs edEBase = eBase)
    (s₂Eb : s₂.regs edEb = eb) (hsig : s₂.mem eb = σEff) :
    let prep1 : Code .standard 56 := ram[
      edS0 ← *edEb; edS1 ← edEb + edN; edS2 ← #2; edL ← edS1 + edS2;
      edS3 ← #7; edS4 ← edS3 * edM; edS5 ← edL + edS4;
      edCA ← edL; edCN ← edM; edCU ← edS0; edCCb ← edS5 ]
    ∃ z, ExecWithin w prep1 s₂ z 11 ∧ z.mem = s₂.mem ∧
      z.regs edN = n ∧ z.regs edM = m ∧ z.regs edEBase = eBase ∧ z.regs edEb = eb ∧
      z.regs edL = edLAddr eb n ∧ z.regs edS0 = σEff ∧
      z.regs edS5 = edCrqFirstAddr eb n m ∧
      z.regs (edCrqEmbed CRQReg.cA) = edLAddr eb n ∧
      z.regs (edCrqEmbed CRQReg.cN) = m ∧ z.regs (edCrqEmbed CRQReg.cU) = σEff ∧
      z.regs (edCrqEmbed CRQReg.cCb) = edCrqFirstAddr eb n m := by
  intro prep1
  have hL_addr : eb + n + 2 = edLAddr eb n := rfl
  have hCF_addr : edLAddr eb n + 7 * m = edCrqFirstAddr eb n m := by lia
  refine WP.exists_execWithin (by
    dsimp only [prep1]
    wram_exec [s₂N, s₂M, s₂Eb]
    exact ⟨rfl, by
      wram_simp [s₂N], by wram_simp [s₂M], by wram_simp [s₂E],
      by wram_simp [s₂Eb], by wram_simp [hL_addr], by wram_simp [hsig],
      by wram_simp [hL_addr, hCF_addr], by wram_simp [hL_addr], by wram_simp,
      by wram_simp [hsig], by wram_simp [hL_addr, hCF_addr]⟩)

private theorem edPreprocPrep2_spec {n m w eBase eb σEff : ℕ}
    (hfitS : Fits w (eb + 3 * n + 35 * m + 32)) {t₂ : Data 56}
    (t₂N : t₂.regs edN = n) (t₂M : t₂.regs edM = m) (t₂E : t₂.regs edEBase = eBase)
    (t₂Eb : t₂.regs edEb = eb) (t₂L : t₂.regs edL = edLAddr eb n)
    (t₂S0 : t₂.regs edS0 = σEff) (t₂S5 : t₂.regs edS5 = edCrqFirstAddr eb n m) :
    let prep2 : Code .standard 56 := ram[
      edS3 ← #12; edS4 ← edS3 * edM; edS5 ← edS5 + edS4; edS3 ← #7; edS5 ← edS5 + edS3;
      edCA ← edL; edCN ← edM; edCU ← edS0; edCCb ← edS5 ]
    ∃ z, ExecWithin w prep2 t₂ z 9 ∧ z.mem = t₂.mem ∧
      z.regs edN = n ∧ z.regs edM = m ∧ z.regs edEBase = eBase ∧ z.regs edEb = eb ∧
      z.regs (edCrqEmbed CRQReg.cA) = edLAddr eb n ∧
      z.regs (edCrqEmbed CRQReg.cN) = m ∧ z.regs (edCrqEmbed CRQReg.cU) = σEff ∧
      z.regs (edCrqEmbed CRQReg.cCb) = edCrqLastAddr eb n m := by
  intro prep2
  have hCL_addr : edCrqFirstAddr eb n m + 12 * m + 7 = edCrqLastAddr eb n m := by lia
  refine WP.exists_execWithin (by
    dsimp only [prep2]
    wram_exec [t₂M, t₂L, t₂S0, t₂S5]
    · exact ⟨rfl, by
        wram_simp [t₂N], by wram_simp [t₂M], by wram_simp [t₂E],
        by wram_simp [t₂Eb], by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hCL_addr]⟩
    all_goals exact hfitS.of_le (by lia))

/-- **`O(|A|)` edge-discovery preprocessing specification**: constructs `EdgeDiscRep A code m eb`
in at most `28 * n + 673 * m + 360` instructions, modifying only `[eb, eb + edSpace n m)` and
preserving `(edN, edM, edEBase, edEb)`. -/
theorem edgeDiscPreprocCode_spec {n m w eBase eb : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {x : Data 56}
    (hW : A.IsWheeler) (hEnc : EdgeListEncodes A code m eBase x.mem)
    (hfit : Fits w (eb + edSpace n m)) (hfitE : Fits w (eBase + 3 * m))
    (hE_disj : ∀ j < 3 * m, ¬ (Block.mk eb (edSpace n m)).Owns (eBase + j))
    (hN : x.regs edN = n) (hM : x.regs edM = m) (hE : x.regs edEBase = eBase)
    (hEb : x.regs edEb = eb) :
    ∃ y, ExecWithin w edgeDiscPreprocCode x y (28 * n + 673 * m + 360) ∧
      y.regs edN = n ∧ y.regs edM = m ∧ y.regs edEBase = eBase ∧ y.regs edEb = eb ∧
      EdgeDiscRep A code m eb y.mem ∧
      Modifies (Block.mk eb (edSpace n m)).footprint x.mem y.mem := by
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by lia
    rwa [← this]
  -- Step 1: copy arguments into embedded sort bank
  let copyArgs : Code .standard 56 := ram[
    edSN ← edN; edSM ← edM; edSEBase ← edEBase; edSEb ← edEb ]
  obtain ⟨s₀, hs₀, hs₀_mem, s₀N, s₀M, s₀E, s₀Eb, s₀sN, s₀sM, s₀sE, s₀sEb⟩ :
      ∃ z, ExecWithin w copyArgs x z 4 ∧ z.mem = x.mem ∧
        z.regs edN = n ∧ z.regs edM = m ∧ z.regs edEBase = eBase ∧ z.regs edEb = eb ∧
        z.regs (edSortEmbed EdSortReg.sN) = n ∧ z.regs (edSortEmbed EdSortReg.sM) = m ∧
        z.regs (edSortEmbed EdSortReg.sEBase) = eBase ∧
        z.regs (edSortEmbed EdSortReg.sEb) = eb := by
    refine WP.exists_execWithin (by
      dsimp only [copyArgs]
      wram_exec [hN, hM, hE, hEb]
      exact ⟨rfl, by
        wram_simp [hN], by wram_simp [hM], by wram_simp [hE], by wram_simp [hEb],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
  -- Step 2: run `edBuildCSRCode.rename edSortEmbed`
  obtain ⟨ySort, hySort, hcsr₁, hmod₁⟩ :=
    edBuildCSRCode_spec (x := s₀.comap edSortEmbed) hW
      (by simpa only [Data.comap_mem, hs₀_mem] using hEnc) hfit hfitE hE_disj
      s₀sN s₀sM s₀sE s₀sEb
  let s₁ := ySort.extend edSortEmbed s₀
  have hs₁ : ExecWithin w (edBuildCSRCode.rename edSortEmbed) s₀ s₁ (28 * n + 73 * m + 75) :=
    hySort.rename edSortEmbed_injective
  have hs₁_reg : ∀ r : Fin 56, r.val < 22 → s₁.regs r = s₀.regs r := fun r hr ↦ by
    dsimp only [s₁]; rw [Data.extend_regs_of_notMem]
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [edSortEmbed] at this; omega
  have s₁N : s₁.regs edN = n := (hs₁_reg edN (by decide)).trans s₀N
  have s₁M : s₁.regs edM = m := (hs₁_reg edM (by decide)).trans s₀M
  have s₁E : s₁.regs edEBase = eBase := (hs₁_reg edEBase (by decide)).trans s₀E
  have s₁Eb : s₁.regs edEb = eb := (hs₁_reg edEb (by decide)).trans s₀Eb
  -- Step 3: set `edZero ← #0`
  let s₂ := s₁.set edZero 0
  have hs₂ : ExecWithin (B := .standard) w (ram[ edZero ← #0 ]) s₁ s₂ 1 :=
    ExecWithin.const (hfitS.of_le (by lia))
  by_cases hm0 : m = 0
  · subst hm0
    have hc : ¬ (Cond.lt edZero edM).Holds s₂ := by
      change ¬ s₂.regs edZero < s₂.regs edM
      simp only [s₂, Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : edM ≠ edZero), s₁M]; omega
    have hnop : ExecWithin (B := .standard) w (ram[ edZero ← edZero ]) s₂
        (s₂.set edZero (s₂.regs edZero)) 1 := ExecWithin.copy
    refine ⟨_, (hs₀.seq (hs₁.seq (hs₂.seq (ExecWithin.branch_neg hc hnop)))).mono (by omega),
      by wram_simp [s₂, s₁N], by wram_simp [s₂, s₁M], by wram_simp [s₂, s₁E],
      by wram_simp [s₂, s₁Eb],
      ⟨by simpa only [s₂, Data.set_mem, s₁, Data.extend_mem] using hcsr₁,
       fun h ↦ by omega, fun h ↦ by omega⟩,
      fun a ha ↦ by
        simp only [s₂, Data.set_mem, s₁, Data.extend_mem]
        rw [hmod₁ a ha, Data.comap_mem, hs₀_mem]⟩
  · have hm1 : 1 ≤ m := by
      omega
    have hc : (Cond.lt edZero edM).Holds s₂ := by
      change s₂.regs edZero < s₂.regs edM
      simp only [s₂, Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : edM ≠ edZero), s₁M]; lia
    set σEff := ySort.mem (edSigmaAddr eb)
    have hσ1 : 1 ≤ σEff := hcsr₁.sigma_pos hm1
    have hσm : σEff ≤ m := hcsr₁.sigma_le
    have hs₂_mem : s₂.mem = ySort.mem := rfl
    -- Setup 1 for `crqPreprocCode false`
    obtain ⟨t₁, ht₁, ht₁_mem, t₁N, t₁M, t₁E, t₁Eb, t₁L, t₁S0, t₁S5,
        t₁cA, t₁cN, t₁cU, t₁cCb⟩ := edPreprocPrep1_spec (eBase := eBase) (s₂ := s₂) (σEff := σEff)
      hfitS (by wram_simp [s₂, s₁N]) (by wram_simp [s₂, s₁M]) (by wram_simp [s₂, s₁E])
      (by wram_simp [s₂, s₁Eb]) rfl
    -- Call 1: `crqPreprocCode false`
    have hfitCF : Fits w (edCrqFirstAddr eb n m + crqSpace m σEff) :=
      hfitS.of_le (by lia)
    have hfitL : Fits w (edLAddr eb n + m) := hfitS.of_le (by lia)
    have hL_disj1 : ∀ i < m, ¬ (Block.mk (edCrqFirstAddr eb n m) (crqSpace m σEff)).Owns
        (edLAddr eb n + i) := fun i hi ho ↦ by simp only [Block.Owns] at ho; lia
    obtain ⟨yC1, hyC1, hrep1, hmodC1⟩ :=
      crqPreprocCode_spec false (n := m) (u := σEff) (w := w) (aBase := edLAddr eb n)
        (cb := edCrqFirstAddr eb n m) (A := fun e ↦ ySort.mem (edLAddr eb n + e))
        hm1 hσ1 (fun e he ↦ hcsr₁.L_lt e he) hfitCF hfitL hL_disj1
        (x := t₁.comap edCrqEmbed) t₁cA t₁cN t₁cU t₁cCb
        (fun e _ ↦ by rw [Data.comap_mem, ht₁_mem, hs₂_mem])
    let t₂ := yC1.extend edCrqEmbed t₁
    have ht₂ : ExecWithin w ((crqPreprocCode false).rename edCrqEmbed) t₁ t₂
        (295 * m + 5 * σEff + 115) := hyC1.rename edCrqEmbed_injective
    have ht₂_reg : ∀ r : Fin 56, r.val < 22 → t₂.regs r = t₁.regs r := fun r hr ↦ by
      dsimp only [t₂]; rw [Data.extend_regs_of_notMem]
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [edCrqEmbed] at this; omega
    -- Setup 2 for `crqPreprocCode true`
    obtain ⟨t₃, ht₃, ht₃_mem, t₃N, t₃M, t₃E, t₃Eb, t₃cA, t₃cN, t₃cU, t₃cCb⟩ :=
      edPreprocPrep2_spec hfitS ((ht₂_reg edN (by decide)).trans t₁N)
        ((ht₂_reg edM (by decide)).trans t₁M) ((ht₂_reg edEBase (by decide)).trans t₁E)
        ((ht₂_reg edEb (by decide)).trans t₁Eb) ((ht₂_reg edL (by decide)).trans t₁L)
        ((ht₂_reg edS0 (by decide)).trans t₁S0) ((ht₂_reg edS5 (by decide)).trans t₁S5)
    -- Call 2: `crqPreprocCode true`
    have hfitCL : Fits w (edCrqLastAddr eb n m + crqSpace m σEff) :=
      hfitS.of_le (by lia)
    have hL_disj2 : ∀ i < m, ¬ (Block.mk (edCrqLastAddr eb n m) (crqSpace m σEff)).Owns
        (edLAddr eb n + i) := fun i hi ho ↦ by simp only [Block.Owns] at ho; lia
    have hyC1_L : ∀ e < m, yC1.mem (edLAddr eb n + e) = ySort.mem (edLAddr eb n + e) :=
      fun e he ↦ by
        rw [hmodC1 _ (by simp only [Block.mem_footprint, Block.Owns]; lia),
          Data.comap_mem, ht₁_mem, hs₂_mem]
    obtain ⟨yC2, hyC2, hrep2, hmodC2⟩ :=
      crqPreprocCode_spec true (n := m) (u := σEff) (w := w) (aBase := edLAddr eb n)
        (cb := edCrqLastAddr eb n m) (A := fun e ↦ ySort.mem (edLAddr eb n + e))
        hm1 hσ1 (fun e he ↦ hcsr₁.L_lt e he) hfitCL hfitL hL_disj2
        (x := t₃.comap edCrqEmbed) t₃cA t₃cN t₃cU t₃cCb
        (fun e he ↦ by rw [Data.comap_mem, ht₃_mem, Data.extend_mem]; exact hyC1_L e he)
    let y := yC2.extend edCrqEmbed t₃
    have hy : ExecWithin w ((crqPreprocCode true).rename edCrqEmbed) t₃ y
        (295 * m + 5 * σEff + 115) := hyC2.rename edCrqEmbed_injective
    have hy_reg : ∀ r : Fin 56, r.val < 22 → y.regs r = t₃.regs r := fun r hr ↦ by
      dsimp only [y]; rw [Data.extend_regs_of_notMem]
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [edCrqEmbed] at this; omega
    have hy_mem : y.mem = yC2.mem := rfl
    have hy_eq_sort_csr : ∀ a, (Block.mk eb (n + 3 * m + 2)).Owns a → y.mem a = ySort.mem a := by
      intro a ha
      rw [hy_mem,
        hmodC2 a (by simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia),
        Data.comap_mem, ht₃_mem, Data.extend_mem,
        hmodC1 a (by simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia),
        Data.comap_mem, ht₁_mem, hs₂_mem]
    have hy_L : ∀ e < m, y.mem (edLAddr eb n + e) = ySort.mem (edLAddr eb n + e) := fun e he ↦
      hy_eq_sort_csr _ (by simp only [Block.Owns]; lia)
    have hrep1_y : CRQRep false (fun e ↦ y.mem (edLAddr eb n + e)) m
        (edCrqFirstAddr eb n m) y.mem :=
      crqRep_of_eq false hm1 hrep1 hy_L (fun a ha ↦ by
        rw [hy_mem, hmodC2 a (by
          simp only [Block.mem_footprint, Block.Owns] at ha ⊢
          lia), Data.comap_mem, ht₃_mem, Data.extend_mem])
    have hrep2_y : CRQRep true (fun e ↦ y.mem (edLAddr eb n + e)) m
        (edCrqLastAddr eb n m) y.mem :=
      crqRep_of_eq true hm1 hrep2 hy_L (fun _ _ ↦ rfl)
    refine ⟨y, (hs₀.seq (hs₁.seq (hs₂.seq (ExecWithin.branch_pos hc
        (ht₁.seq (ht₂.seq (ht₃.seq hy))))))).mono (by lia),
      (hy_reg edN (by decide)).trans t₃N, (hy_reg edM (by decide)).trans t₃M,
      (hy_reg edEBase (by decide)).trans t₃E, (hy_reg edEb (by decide)).trans t₃Eb,
      ⟨csrEncodes_of_eq hcsr₁ hy_eq_sort_csr, fun _ ↦ hrep1_y, fun _ ↦ hrep2_y⟩,
      fun a ha ↦ by
        simp only [Block.mem_footprint, Block.Owns] at ha
        rw [hy_mem,
          hmodC2 a (by simp only [Block.mem_footprint, Block.Owns]; lia),
          Data.comap_mem, ht₃_mem, Data.extend_mem,
          hmodC1 a (by simp only [Block.mem_footprint, Block.Owns]; lia),
          Data.comap_mem, ht₁_mem, hs₂_mem,
          hmod₁ a (by simp only [Block.mem_footprint, Block.Owns]; lia),
          Data.comap_mem, hs₀_mem]⟩


end Papers.arxiv_2607_01007
