module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11388.Precedence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 (Corollary 6.2): Precedence-Constrained `PMSSC`

Formalizes Corollary 6.2 (`main.tex:418-420`) of Michał Szyfelbein, *Min-Sum Set Cover on Parallel
Machines* (`arXiv:2604.11388`): applying the greedy `PMSSC` scheme with Theorem 6.1
(`Precedence.lean`) as the `PCDST` oracle yields a `4 * k ^ (2 / 3)`-approximation for unit-cost
`PMSSC` with precedence constraints.

## Main results

* `corollary_prec_pmssc_approx`: **Corollary 6.2** (`main.tex:418-420`),
  `4 * (family.card : ℝ) ^ (2 / 3)`-approximation for unit-cost `PMSSC` subject to precedence
  constraints.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

section Corollary62

variable {U S : Type*}

/-- A single recorded greedy iteration for precedence-constrained `PMSSC`. -/
private structure PrecStep (U S : Type*) where
  rem : Finset U
  avail : Finset S
  subset : Finset S
  start : S → ℕ
  ms : ℕ
  covered : Finset U

/-- Non-dependent lookup into a trace list of `PrecStep`s. -/
private def stepAt (steps : List (PrecStep U S)) (i : Fin steps.length) : PrecStep U S :=
  steps[i.val]'i.2

private theorem stepAt_cons_zero (st : PrecStep U S) (rest : List (PrecStep U S))
    (h : 0 < (st :: rest).length) :
    stepAt (st :: rest) ⟨0, h⟩ = st := rfl

private theorem stepAt_cons_succ (st : PrecStep U S) (rest : List (PrecStep U S))
    (j : ℕ) (h : j + 1 < (st :: rest).length) :
    stepAt (st :: rest) ⟨j + 1, h⟩ = stepAt rest ⟨j, Nat.lt_of_succ_lt_succ h⟩ := rfl

private theorem stepAt_cons_last_eq_nil (st : PrecStep U S) (rest : List (PrecStep U S))
    (h : rest = []) :
    stepAt (st :: rest) ⟨(st :: rest).length - 1, by simp⟩ = st := by
  subst h; rfl

private theorem stepAt_cons_last_pos (st : PrecStep U S) (rest : List (PrecStep U S))
    (hpos : 0 < rest.length) :
    stepAt (st :: rest) ⟨(st :: rest).length - 1, by simp⟩ =
      stepAt rest ⟨rest.length - 1, Nat.sub_lt hpos one_pos⟩ := by
  cases rest with
  | nil => simp at hpos
  | cons r rs => rfl

variable [DecidableEq U]

/-- Auxiliary recursive builder for greedy precedence-constrained `PMSSC`. -/
private noncomputable def buildPrecSteps [DecidableEq S] (m : ℕ) (hm : 0 < m)
    (prec : S → S → Prop) (hwf : WellFounded prec) (sets : S → Finset U) (family : Finset S)
    (rem : Finset U) (avail : Finset S) :
    List (PrecStep U S) :=
  if hrem : rem.Nonempty then
    if hok : avail ⊆ family ∧ (∀ u ∈ rem, ∃ s ∈ avail, u ∈ sets s) then
      have hav_ne : avail.Nonempty := by
        obtain ⟨u₀, hu₀⟩ := hrem
        obtain ⟨s₀, hs₀, -⟩ := hok.2 u₀ hu₀
        exact ⟨s₀, hs₀⟩
      let hEx := theorem_pcdst_approx m hm prec hwf sets rem avail hav_ne
      let F := Classical.choose hEx
      let X := familyCoverage sets F.subset rem
      if hX : X.Nonempty then
        have hlt : (rem \ X).card < rem.card :=
          Finset.card_lt_card
            (Finset.sdiff_ssubset (fun _ hx ↦ (mem_familyCoverage.mp hx).2) hX)
        let st : PrecStep U S := {
          rem := rem
          avail := avail
          subset := F.subset
          start := fun s ↦ if hs : s ∈ F.subset then F.start ⟨s, hs⟩ else 0
          ms := F.makespan
          covered := X
        }
        st :: buildPrecSteps m hm prec hwf sets family (rem \ X) (avail \ F.subset)
      else []
    else []
  else []
termination_by rem.card
decreasing_by exact hlt

/-- Invariant satisfied by `buildPrecSteps`. -/
private structure PrecTraceInv [DecidableEq S] (m : ℕ) (prec : S → S → Prop) (sets : S → Finset U)
    (family : Finset S) (rem₀ : Finset U) (avail₀ : Finset S) (steps : List (PrecStep U S)) :
    Prop where
  empty_of_nil : steps = [] → rem₀ = ∅
  head_init : ∀ h : 0 < steps.length,
    (stepAt steps ⟨0, h⟩).rem = rem₀ ∧ (stepAt steps ⟨0, h⟩).avail = avail₀
  step_ok : ∀ i : Fin steps.length,
    let st := stepAt steps i
    st.rem.Nonempty ∧ st.avail ⊆ family ∧ st.subset ⊆ st.avail ∧ st.subset.Nonempty ∧
    (∀ s ∈ st.subset, ∀ t ∈ st.avail, prec t s → t ∈ st.subset) ∧
    IsFeasible m (fun a b : { s // s ∈ st.subset } ↦ prec a.1 b.1) (fun _ ↦ 1)
      (fun a ↦ st.start a.1) ∧
    st.ms = makespan (fun _ : { s // s ∈ st.subset } ↦ 1) (fun a ↦ st.start a.1) ∧
    0 < st.ms ∧
    st.covered = familyCoverage sets st.subset st.rem ∧ st.covered.Nonempty ∧
    (∀ s ∈ family \ st.avail, Disjoint (sets s) st.rem) ∧
    (∀ G : PrecAssignment S m prec st.avail, G.subset.Nonempty →
      (1 / ((family.card : ℝ) ^ ((2 : ℝ) / 3))) * G.density sets st.rem ≤
        ((st.covered.card : ℝ) / (st.ms : ℝ)))
  step_next : ∀ (i : ℕ) (hi : i + 1 < steps.length),
    let cur := stepAt steps ⟨i, Nat.lt_of_succ_lt hi⟩
    let nxt := stepAt steps ⟨i + 1, hi⟩
    nxt.rem = cur.rem \ cur.covered ∧ nxt.avail = cur.avail \ cur.subset
  last_done : ∀ h : 0 < steps.length,
    let lst := stepAt steps ⟨steps.length - 1, Nat.sub_lt h one_pos⟩
    lst.rem \ lst.covered = ∅

private theorem buildPrecSteps_inv [DecidableEq S] (m : ℕ) (hm : 0 < m) (prec : S → S → Prop)
    (hwf : WellFounded prec) (sets : S → Finset U) (family : Finset S) :
    ∀ (k : ℕ) (rem : Finset U) (avail : Finset S), rem.card = k →
      avail ⊆ family → (∀ u ∈ rem, ∃ s ∈ avail, u ∈ sets s) →
      (∀ s ∈ family \ avail, Disjoint (sets s) rem) →
      PrecTraceInv m prec sets family rem avail
        (buildPrecSteps m hm prec hwf sets family rem avail) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro rem avail hcard hav_sub hcov hdisj
    rw [buildPrecSteps.eq_def]
    by_cases hrem : rem.Nonempty
    · have hok : avail ⊆ family ∧ (∀ u ∈ rem, ∃ s ∈ avail, u ∈ sets s) := ⟨hav_sub, hcov⟩
      rw [dite_eq_left hrem, dite_eq_left hok]
      dsimp only
      have hav_ne : avail.Nonempty := by
        obtain ⟨u₀, hu₀⟩ := hrem; obtain ⟨s₀, hs₀, -⟩ := hcov u₀ hu₀; exact ⟨s₀, hs₀⟩
      set hEx := theorem_pcdst_approx m hm prec hwf sets rem avail hav_ne
      set F := Classical.choose hEx
      have hF_spec := Classical.choose_spec hEx
      set X := familyCoverage sets F.subset rem
      have hX_ne : X.Nonempty := pcdst_chosen_covers_nonempty (hwf := hwf) hm hrem hcov hF_spec.2
      rw [dite_eq_left hX_ne]
      let st : PrecStep U S := {
        rem := rem
        avail := avail
        subset := F.subset
        start := fun s ↦ if hs : s ∈ F.subset then F.start ⟨s, hs⟩ else 0
        ms := F.makespan
        covered := X
      }
      have hlt : (rem \ X).card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset
          (fun _ hx ↦ (mem_familyCoverage.mp hx).2) hX_ne)
      have hav'_sub : avail \ F.subset ⊆ family := Finset.sdiff_subset.trans hav_sub
      have hdisj' : ∀ s ∈ family \ (avail \ F.subset), Disjoint (sets s) (rem \ X) := by
        intro s hs
        rw [Finset.mem_sdiff] at hs
        rw [Finset.disjoint_left]
        intro u hus hu
        rw [Finset.mem_sdiff] at hu
        by_cases hsa : s ∈ avail
        · have hsF : s ∈ F.subset := by
            by_contra hnot; exact hs.2 (Finset.mem_sdiff.mpr ⟨hsa, hnot⟩)
          exact hu.2 (mem_familyCoverage.mpr ⟨⟨s, hsF, hus⟩, hu.1⟩)
        · exact Finset.disjoint_left.mp (hdisj s (Finset.mem_sdiff.mpr ⟨hs.1, hsa⟩)) hus hu.1
      have hcov' : ∀ u ∈ rem \ X, ∃ s ∈ avail \ F.subset, u ∈ sets s := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        obtain ⟨s, hs_av, hus⟩ := hcov u hu.1
        refine ⟨s, Finset.mem_sdiff.mpr ⟨hs_av, fun hsF ↦ hu.2 ?_⟩, hus⟩
        exact mem_familyCoverage.mpr ⟨⟨s, hsF, hus⟩, hu.1⟩
      have htail := ih (rem \ X).card hlt (rem \ X) (avail \ F.subset) rfl hav'_sub hcov' hdisj'
      set rest := buildPrecSteps m hm prec hwf sets family (rem \ X) (avail \ F.subset)
      have hst_start : (fun a : { s // s ∈ st.subset } ↦ st.start a.1) = F.start := by
        funext a; simp [st, a.2]
      have hfam_card_le : (avail.card : ℝ) ^ ((2 : ℝ) / 3) ≤ (family.card : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hav_sub))
          (by norm_num)
      have hav_card_pos : (0 : ℝ) < (avail.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hav_ne)
      refine ⟨fun hnil ↦ by simp at hnil, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · rintro ⟨idx, hidx⟩
        cases idx with
        | zero =>
          rw [stepAt_cons_zero]
          refine ⟨hrem, hav_sub, F.subset_avail, hF_spec.1, F.prec_closed, ?_, ?_,
            F.makespan_pos hF_spec.1, rfl, hX_ne, hdisj, fun G hGne ↦ ?_⟩
          · rw [hst_start]; exact F.feasible
          · rw [hst_start]; exact F.makespan_eq
          · have h1 := hF_spec.2 G hGne
            have hFdens : F.density sets rem = (X.card : ℝ) / (F.makespan : ℝ) :=
              PrecAssignment.density_eq_div sets F rem
            rw [hFdens] at h1
            have hcoef : (1 / ((family.card : ℝ) ^ ((2 : ℝ) / 3))) ≤
                (1 / ((avail.card : ℝ) ^ ((2 : ℝ) / 3))) :=
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos hav_card_pos _) hfam_card_le
            exact (mul_le_mul_of_nonneg_right hcoef (G.density_nonneg sets rem)).trans h1
        | succ j =>
          rw [stepAt_cons_succ]
          exact htail.step_ok ⟨j, Nat.lt_of_succ_lt_succ hidx⟩
      · intro i hi
        cases i with
        | zero =>
          have hrest_pos : 0 < rest.length := by simp only [List.length_cons] at hi; omega
          change (stepAt rest ⟨0, hrest_pos⟩).rem = rem \ X ∧
            (stepAt rest ⟨0, hrest_pos⟩).avail = avail \ F.subset
          exact htail.head_init hrest_pos
        | succ j =>
          have hj_lt : j + 1 < rest.length := by simp only [List.length_cons] at hi; omega
          simpa [stepAt_cons_succ] using htail.step_next j hj_lt
      · intro _
        by_cases hrest_pos : 0 < rest.length
        · rw [stepAt_cons_last_pos st rest hrest_pos]
          exact htail.last_done hrest_pos
        · have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hemp := htail.empty_of_nil hrest_nil
          dsimp only
          rw [stepAt_cons_last_eq_nil st rest hrest_nil]
          exact hemp
    · rw [dite_eq_right hrem]
      have hemp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
      refine ⟨fun _ ↦ hemp, fun h ↦ by simp at h, fun i ↦ (Nat.not_lt_zero i.val i.2).elim,
        fun _ hi ↦ by simp at hi, fun h ↦ by simp at h⟩

private theorem precTrace_avail_antitone [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (a b : Fin steps.length) (hab : a.val ≤ b.val) :
    (stepAt steps b).avail ⊆ (stepAt steps a).avail := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact Subset.rfl
  | succ d ih =>
    have hprev_lt : a.val + d < steps.length := by omega
    have hcurr_lt : a.val + d + 1 < steps.length := by omega
    have hstep := (hinv.step_next (a.val + d) hcurr_lt).2
    have hb_eq : b = ⟨a.val + d + 1, hcurr_lt⟩ := Fin.ext (by omega)
    rw [hb_eq]
    have hsub1 : (stepAt steps ⟨a.val + d + 1, hcurr_lt⟩).avail ⊆
        (stepAt steps ⟨a.val + d, hprev_lt⟩).avail := by
      rw [hstep]; exact Finset.sdiff_subset
    exact hsub1.trans (ih ⟨a.val + d, hprev_lt⟩ (Nat.le_add_right a.val d) rfl)

private theorem precTrace_subset_disjoint [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (a b : Fin steps.length) (hab : a ≠ b) :
    Disjoint (stepAt steps a).subset (stepAt steps b).subset := by
  have hlt_disj : ∀ (x y : Fin steps.length), x.val < y.val →
      Disjoint (stepAt steps x).subset (stepAt steps y).subset := by
    intro x y hxy
    have hx1_lt : x.val + 1 < steps.length := by omega
    have hnext := (hinv.step_next x.val hx1_lt).2
    have h1 : (stepAt steps y).subset ⊆ (stepAt steps y).avail := (hinv.step_ok y).2.2.1
    have h2 : (stepAt steps y).avail ⊆ (stepAt steps ⟨x.val + 1, hx1_lt⟩).avail :=
      precTrace_avail_antitone hinv ⟨x.val + 1, hx1_lt⟩ y (by dsimp; omega)
    have h3 : (stepAt steps ⟨x.val + 1, hx1_lt⟩).avail =
        (stepAt steps x).avail \ (stepAt steps x).subset := hnext
    exact Finset.disjoint_sdiff.mono_right (h1.trans (h2.trans (by rw [h3])))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hlt_disj a b h
  · exact (hlt_disj b a h).symm

private theorem precTrace_rem_antitone [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (a b : Fin steps.length) (hab : a.val ≤ b.val) :
    (stepAt steps b).rem ⊆ (stepAt steps a).rem := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact Subset.rfl
  | succ d ih =>
    have hprev_lt : a.val + d < steps.length := by omega
    have hcurr_lt : a.val + d + 1 < steps.length := by omega
    have hstep := (hinv.step_next (a.val + d) hcurr_lt).1
    have hb_eq : b = ⟨a.val + d + 1, hcurr_lt⟩ := Fin.ext (by omega)
    rw [hb_eq]
    have h1 : (stepAt steps ⟨a.val + d + 1, hcurr_lt⟩).rem ⊆
        (stepAt steps ⟨a.val + d, hprev_lt⟩).rem := by
      rw [hstep]; exact Finset.sdiff_subset
    exact h1.trans (ih ⟨a.val + d, hprev_lt⟩ (Nat.le_add_right a.val d) rfl)

private theorem precTrace_covered_subset_rem [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps) (i : Fin steps.length) :
    (stepAt steps i).covered ⊆ (stepAt steps i).rem := by
  rw [(hinv.step_ok i).2.2.2.2.2.2.2.2.1]
  intro u hu; exact (mem_familyCoverage.mp hu).2

private theorem precTrace_rem_subset_elems [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps) (i : Fin steps.length) :
    (stepAt steps i).rem ⊆ elems := by
  have hpos : 0 < steps.length := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.2
  have h0 : (stepAt steps ⟨0, hpos⟩).rem = elems := (hinv.head_init hpos).1
  rw [← h0]
  exact precTrace_rem_antitone hinv ⟨0, hpos⟩ i (Nat.zero_le _)

private theorem precTrace_covered_disjoint [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (a b : Fin steps.length) (hab : a ≠ b) :
    Disjoint (stepAt steps a).covered (stepAt steps b).covered := by
  have hlt_disj : ∀ (x y : Fin steps.length), x.val < y.val →
      Disjoint (stepAt steps x).covered (stepAt steps y).covered := by
    intro x y hxy
    have hx1_lt : x.val + 1 < steps.length := by omega
    have hnext : (stepAt steps ⟨x.val + 1, hx1_lt⟩).rem =
        (stepAt steps x).rem \ (stepAt steps x).covered := (hinv.step_next x.val hx1_lt).1
    have h1 := precTrace_covered_subset_rem hinv y
    have h2 := precTrace_rem_antitone hinv ⟨x.val + 1, hx1_lt⟩ y (by dsimp; omega)
    exact Finset.disjoint_sdiff.mono_right (h1.trans (h2.trans (by rw [hnext])))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hlt_disj a b h
  · exact (hlt_disj b a h).symm

private theorem precTrace_step_rem_dec [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (a b : Fin steps.length) (hab : a.val < b.val) :
    (stepAt steps b).rem.card ≤ (stepAt steps a).rem.card - (stepAt steps a).covered.card := by
  have ha1_lt : a.val + 1 < steps.length := by omega
  have hnext : (stepAt steps ⟨a.val + 1, ha1_lt⟩).rem =
      (stepAt steps a).rem \ (stepAt steps a).covered := (hinv.step_next a.val ha1_lt).1
  have hanti := precTrace_rem_antitone hinv ⟨a.val + 1, ha1_lt⟩ b (by dsimp; omega)
  calc (stepAt steps b).rem.card
      ≤ (stepAt steps ⟨a.val + 1, ha1_lt⟩).rem.card := Finset.card_le_card hanti
    _ = ((stepAt steps a).rem \ (stepAt steps a).covered).card := by rw [hnext]
    _ = (stepAt steps a).rem.card - (stepAt steps a).covered.card :=
        Finset.card_sdiff_of_subset (precTrace_covered_subset_rem hinv a)

private theorem precTrace_rem_eq_tail [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps) (i : Fin steps.length) :
    (stepAt steps i).rem = (Finset.univ.filter fun r : Fin steps.length ↦ i.val ≤ r.val).biUnion
      fun r ↦ (stepAt steps r).covered := by
  rcases i with ⟨idx, hidx⟩
  induction hd : steps.length - 1 - idx generalizing idx with
  | zero =>
    have hidx_last : idx = steps.length - 1 := by omega
    have hlast := hinv.last_done (by omega)
    have hsub_cov : (stepAt steps ⟨idx, hidx⟩).rem ⊆ (stepAt steps ⟨idx, hidx⟩).covered := by
      have heq_fin : (⟨idx, hidx⟩ : Fin steps.length) = ⟨steps.length - 1, by omega⟩ :=
        Fin.ext hidx_last
      have : (stepAt steps ⟨idx, hidx⟩).rem \ (stepAt steps ⟨idx, hidx⟩).covered = ∅ := by
        rw [heq_fin]; exact hlast
      exact Finset.sdiff_eq_empty_iff_subset.mp this
    have hcov_sub := precTrace_covered_subset_rem hinv ⟨idx, hidx⟩
    have hfilt : (Finset.univ.filter fun r : Fin steps.length ↦ idx ≤ r.val) = {⟨idx, hidx⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.singleton_biUnion]
    exact Finset.Subset.antisymm hsub_cov hcov_sub
  | succ d ih =>
    have hnext_lt : idx + 1 < steps.length := by omega
    have hstep := (hinv.step_next idx hnext_lt).1
    have hrec := ih (idx + 1) hnext_lt (by omega)
    have hcov_sub := precTrace_covered_subset_rem hinv ⟨idx, hidx⟩
    have hfilt : (Finset.univ.filter fun r : Fin steps.length ↦ idx ≤ r.val) =
        insert ⟨idx, hidx⟩ (Finset.univ.filter fun r : Fin steps.length ↦ idx + 1 ≤ r.val) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.biUnion_insert, ← hrec, hstep]
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hu; by_cases huc : u ∈ (stepAt steps ⟨idx, hidx⟩).covered
      · exact Or.inl huc
      · exact Or.inr ⟨hu, huc⟩
    · rintro (huc | ⟨hu, -⟩)
      · exact hcov_sub huc
      · exact hu

private theorem precTrace_elems_eq_biUnion [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps) :
    elems = Finset.univ.biUnion fun i : Fin steps.length ↦ (stepAt steps i).covered := by
  by_cases hL : 0 < steps.length
  · have h0 : (stepAt steps ⟨0, hL⟩).rem = elems := (hinv.head_init hL).1
    rw [← h0, precTrace_rem_eq_tail hinv ⟨0, hL⟩]
    congr 1; ext r; simp
  · have hnil : steps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hemp := hinv.empty_of_nil hnil
    rw [hemp]
    ext u; simp only [Finset.notMem_empty, Finset.mem_biUnion, Finset.mem_univ, true_and,
      false_iff, not_exists]
    intro i; exact (Nat.not_lt_zero i.val (by omega)).elim

private theorem precTrace_sum_swap [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps) :
    ∑ i : Fin steps.length, ((stepAt steps i).covered.card : ℝ) *
        (((∑ r ∈ Finset.univ.filter (fun r : Fin steps.length ↦ r.val < i.val),
          (stepAt steps r).ms : ℕ) : ℝ) + ((stepAt steps i).ms : ℝ)) =
      ∑ r : Fin steps.length, ((stepAt steps r).rem.card : ℝ) * ((stepAt steps r).ms : ℝ) := by
  have hoff_plus : ∀ i : Fin steps.length,
      (((∑ r ∈ Finset.univ.filter (fun r : Fin steps.length ↦ r.val < i.val),
        (stepAt steps r).ms : ℕ) : ℝ) + ((stepAt steps i).ms : ℝ)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin steps.length ↦ r.val ≤ i.val),
        ((stepAt steps r).ms : ℝ) := by
    intro i
    have hfilt : (Finset.univ.filter fun r : Fin steps.length ↦ r.val ≤ i.val) =
        insert i (Finset.univ.filter fun r : Fin steps.length ↦ r.val < i.val) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : i ∉ Finset.univ.filter fun r : Fin steps.length ↦ r.val < i.val := by simp
    rw [hfilt, Finset.sum_insert hnot, add_comm]
    push_cast; rfl
  simp_rw [hoff_plus, Finset.mul_sum]
  calc ∑ i : Fin steps.length,
          ∑ r ∈ Finset.univ.filter (fun r : Fin steps.length ↦ r.val ≤ i.val),
            ((stepAt steps i).covered.card : ℝ) * ((stepAt steps r).ms : ℝ)
      = ∑ i : Fin steps.length, ∑ r : Fin steps.length,
          if r.val ≤ i.val then
            ((stepAt steps i).covered.card : ℝ) * ((stepAt steps r).ms : ℝ)
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    _ = ∑ r : Fin steps.length, ∑ i : Fin steps.length,
          if r.val ≤ i.val then
            ((stepAt steps i).covered.card : ℝ) * ((stepAt steps r).ms : ℝ)
          else 0 :=
        Finset.sum_comm
    _ = ∑ r : Fin steps.length,
          (∑ i ∈ Finset.univ.filter (fun i : Fin steps.length ↦ r.val ≤ i.val),
            ((stepAt steps i).covered.card : ℝ)) * ((stepAt steps r).ms : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ r : Fin steps.length, ((stepAt steps r).rem.card : ℝ) * ((stepAt steps r).ms : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        rw [precTrace_rem_eq_tail hinv r,
          Finset.card_biUnion (fun a _ b _ hab ↦ precTrace_covered_disjoint hinv a b hab)]
        push_cast; rfl

/-- Combine a valid `PrecTraceInv` into a single global `PrecAssignment` covering `elems`, with
`precScheduleCost ≤ ∑ i, |rem_i| * ms_i`. -/
private theorem combine_precSteps [DecidableEq S] (m : ℕ) (prec : S → S → Prop)
    (sets : S → Finset U) (elems : Finset U) (family : Finset S) (steps : List (PrecStep U S))
    (hinv : PrecTraceInv m prec sets family elems family steps) :
    ∃ π : PrecAssignment S m prec family,
      familyCoverage sets π.subset elems = elems ∧
      precScheduleCost sets elems π ≤
        ∑ i : Fin steps.length, ((stepAt steps i).rem.card : ℝ) * ((stepAt steps i).ms : ℝ) := by
  classical
  have hav_antitone := precTrace_avail_antitone hinv
  have hsub_disj := precTrace_subset_disjoint hinv
  have hav_union_past : ∀ (i : Fin steps.length),
      (stepAt steps i).avail = family \ ((Finset.univ.filter fun r : Fin steps.length ↦
        r.val < i.val).biUnion fun r ↦ (stepAt steps r).subset) := by
    intro i
    rcases i with ⟨idx, hidx⟩
    induction idx with
    | zero =>
      have h0 := (hinv.head_init hidx).2
      have hemp : (Finset.univ.filter fun r : Fin steps.length ↦ r.val < 0) = ∅ := by ext r; simp
      simpa [hemp] using h0
    | succ idx ih =>
      have hstep := (hinv.step_next idx hidx).2
      have hprev := ih (Nat.lt_of_succ_lt hidx)
      have hfilt : (Finset.univ.filter fun r : Fin steps.length ↦ r.val < idx + 1) =
          insert ⟨idx, Nat.lt_of_succ_lt hidx⟩
            (Finset.univ.filter fun r : Fin steps.length ↦ r.val < idx) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      rw [hstep, hfilt, Finset.biUnion_insert, Finset.sdiff_union_distrib, ← hprev]
      ext s
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      have hsub : (stepAt steps ⟨idx, Nat.lt_of_succ_lt hidx⟩).avail ⊆ family :=
        (hinv.step_ok ⟨idx, Nat.lt_of_succ_lt hidx⟩).2.1
      constructor
      · rintro ⟨ha, hns⟩; exact ⟨⟨hsub ha, hns⟩, ha⟩
      · rintro ⟨⟨_, hns⟩, ha⟩; exact ⟨ha, hns⟩
  let subAll : Finset S := Finset.univ.biUnion fun i : Fin steps.length ↦ (stepAt steps i).subset
  let off : Fin steps.length → ℕ := fun i ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin steps.length ↦ r.val < i.val), (stepAt steps r).ms
  have hoff_step : ∀ (r i : Fin steps.length), r.val < i.val →
      off r + (stepAt steps r).ms ≤ off i := by
    intro r i hri
    have hsub : insert r (Finset.univ.filter fun q : Fin steps.length ↦ q.val < r.val) ⊆
        Finset.univ.filter fun q : Fin steps.length ↦ q.val < i.val := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with rfl | hlt
      · exact hri
      · omega
    have hnot : r ∉ Finset.univ.filter fun q : Fin steps.length ↦ q.val < r.val := by simp
    have h1 : off r + (stepAt steps r).ms =
        ∑ q ∈ insert r (Finset.univ.filter fun q : Fin steps.length ↦ q.val < r.val),
          (stepAt steps q).ms := by
      rw [Finset.sum_insert hnot, add_comm]
    rw [h1]
    exact Finset.sum_le_sum_of_subset hsub
  have hmem_ex : ∀ s ∈ subAll, ∃ i : Fin steps.length, s ∈ (stepAt steps i).subset := fun s hs ↦ by
    obtain ⟨i, -, hsi⟩ := Finset.mem_biUnion.mp hs
    exact ⟨i, hsi⟩
  let stepOf : { s // s ∈ subAll } → Fin steps.length := fun s ↦ Classical.choose (hmem_ex s.1 s.2)
  have hstepOf_mem : ∀ s : { s // s ∈ subAll }, s.1 ∈ (stepAt steps (stepOf s)).subset := fun s ↦
    Classical.choose_spec (hmem_ex s.1 s.2)
  have hstepOf_eq : ∀ (s : { s // s ∈ subAll }) (i : Fin steps.length),
      s.1 ∈ (stepAt steps i).subset → stepOf s = i := by
    intro s i hsi
    by_contra hne
    exact Finset.disjoint_left.mp (hsub_disj (stepOf s) i hne) (hstepOf_mem s) hsi
  let gStart : { s // s ∈ subAll } → ℕ := fun s ↦
    off (stepOf s) + (stepAt steps (stepOf s)).start s.1
  have hsubAll_fam : subAll ⊆ family :=
    Finset.biUnion_subset.mpr fun i _ ↦ (hinv.step_ok i).2.2.1.trans (hinv.step_ok i).2.1
  have hsubAll_closed : ∀ s ∈ subAll, ∀ t ∈ family, prec t s → t ∈ subAll := by
    intro s hs t ht hts
    set i := stepOf ⟨s, hs⟩
    have hsi : s ∈ (stepAt steps i).subset := hstepOf_mem ⟨s, hs⟩
    by_cases hti : t ∈ (stepAt steps i).avail
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        (hinv.step_ok i).2.2.2.2.1 s hsi t hti hts⟩
    · rw [hav_union_past i, Finset.mem_sdiff] at hti
      have hpast : t ∈ (Finset.univ.filter fun r : Fin steps.length ↦ r.val < i.val).biUnion
          fun r ↦ (stepAt steps r).subset := by tauto
      obtain ⟨r, -, htr⟩ := Finset.mem_biUnion.mp hpast
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, htr⟩
  have hstart_lt_ms : ∀ s : { s // s ∈ subAll },
      (stepAt steps (stepOf s)).start s.1 + 1 ≤ (stepAt steps (stepOf s)).ms := by
    intro s
    set i := stepOf s
    have hms_eq := (hinv.step_ok i).2.2.2.2.2.2.1
    rw [hms_eq]
    exact @le_makespan _ (Finset.Subtype.fintype (stepAt steps i).subset)
      (fun _ : { x // x ∈ (stepAt steps i).subset } ↦ 1)
      (fun a ↦ (stepAt steps i).start a.1) ⟨s.1, hstepOf_mem s⟩
  have hfeas : IsFeasible m (fun a b : { s // s ∈ subAll } ↦ prec a.1 b.1) (fun _ ↦ 1) gStart := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      set i := stepOf a
      set j := stepOf b
      have hai : a.1 ∈ (stepAt steps i).subset := hstepOf_mem a
      have hbj : b.1 ∈ (stepAt steps j).subset := hstepOf_mem b
      have hij_le : i.val ≤ j.val := by
        by_contra hgt; push Not at hgt
        have ha_av_j : a.1 ∈ (stepAt steps j).avail :=
          hav_antitone j i (le_of_lt hgt) ((hinv.step_ok i).2.2.1 hai)
        have ha_sub_j : a.1 ∈ (stepAt steps j).subset :=
          (hinv.step_ok j).2.2.2.2.1 b.1 hbj a.1 ha_av_j hab
        have hij_ne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        exact Finset.disjoint_left.mp (hsub_disj i j hij_ne) hai ha_sub_j
      rcases eq_or_lt_of_le hij_le with heq | hlt
      · have hij : i = j := Fin.ext heq
        have hbi : b.1 ∈ (stepAt steps i).subset := by rw [hij]; exact hbj
        have hfe := (hinv.step_ok i).2.2.2.2.2.1.prec_le ⟨a.1, hai⟩ ⟨b.1, hbi⟩ hab
        change off i + (stepAt steps i).start a.1 + 1 ≤ off j + (stepAt steps j).start b.1
        rw [← hij]
        exact Nat.add_le_add_left hfe (off i)
      · have h1 : (stepAt steps i).start a.1 + 1 ≤ (stepAt steps i).ms := hstart_lt_ms a
        have h2 := hoff_step i j hlt
        change off i + (stepAt steps i).start a.1 + 1 ≤ off j + (stepAt steps j).start b.1
        omega
    · intro t
      by_cases hne : (running (fun _ ↦ 1) gStart t).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        set i₀ := stepOf a₀
        have ha₀_t : off i₀ + (stepAt steps i₀).start a₀.1 = t := by
          have := (mem_running (p := fun _ ↦ 1) (s := gStart)).mp ha₀
          change off i₀ + (stepAt steps i₀).start a₀.1 ≤ t ∧
            t < off i₀ + (stepAt steps i₀).start a₀.1 + 1 at this
          omega
        have hsame : ∀ a ∈ running (fun _ ↦ 1) gStart t, stepOf a = i₀ := by
          intro a ha
          have ha_t : off (stepOf a) + (stepAt steps (stepOf a)).start a.1 = t := by
            have := (mem_running (p := fun _ ↦ 1) (s := gStart)).mp ha
            dsimp only [gStart] at this; omega
          by_contra hneq
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hneq) with hlt | hgt
          · have h1 := hstart_lt_ms a
            have h2 := hoff_step (stepOf a) i₀ hlt
            omega
          · have h1 : (stepAt steps i₀).start a₀.1 + 1 ≤ (stepAt steps i₀).ms := hstart_lt_ms a₀
            have h2 := hoff_step i₀ (stepOf a) hgt
            omega
        have hfe := (hinv.step_ok i₀).2.2.2.2.2.1.card_running_le (t - off i₀)
        let fInj : { s // s ∈ subAll } → { s // s ∈ (stepAt steps i₀).subset } := fun a ↦
          if h : a.1 ∈ (stepAt steps i₀).subset then ⟨a.1, h⟩ else ⟨a₀.1, hstepOf_mem a₀⟩
        refine (Finset.card_le_card_of_injOn fInj ?_ ?_).trans hfe
        · intro a ha
          have hai₀ : stepOf a = i₀ := hsame a ha
          have hamem : a.1 ∈ (stepAt steps i₀).subset := by rw [← hai₀]; exact hstepOf_mem a
          dsimp only [fInj]
          rw [dite_eq_left hamem, Finset.mem_coe, mem_running]
          have ha_t : off (stepOf a) + (stepAt steps (stepOf a)).start a.1 = t := by
            have := (mem_running (p := fun _ ↦ 1) (s := gStart)).mp ha
            dsimp only [gStart] at this; omega
          rw [hai₀] at ha_t
          dsimp only
          omega
        · intro a ha b hb hab
          have hamem : a.1 ∈ (stepAt steps i₀).subset := by rw [← hsame a ha]; exact hstepOf_mem a
          have hbmem : b.1 ∈ (stepAt steps i₀).subset := by rw [← hsame b hb]; exact hstepOf_mem b
          dsimp only [fInj] at hab
          rw [dite_eq_left hamem, dite_eq_left hbmem] at hab
          exact Subtype.ext (congrArg (fun x : { s // s ∈ (stepAt steps i₀).subset } ↦ x.1) hab)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let π : PrecAssignment S m prec family := ⟨subAll, hsubAll_fam, hsubAll_closed, gStart, hfeas⟩
  have helems_part := precTrace_elems_eq_biUnion hinv
  have hcov_elems : familyCoverage sets π.subset elems = elems := by
    apply Finset.Subset.antisymm (fun _ hu ↦ (mem_familyCoverage.mp hu).2)
    intro u hu
    have hu_part := helems_part ▸ hu
    rw [Finset.mem_biUnion] at hu_part
    obtain ⟨i, -, hui⟩ := hu_part
    rw [(hinv.step_ok i).2.2.2.2.2.2.2.2.1, mem_familyCoverage] at hui
    obtain ⟨⟨s, hsi, hus⟩, -⟩ := hui
    exact mem_familyCoverage.mpr
      ⟨⟨s, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hsi⟩, hus⟩, hu⟩
  refine ⟨π, hcov_elems, ?_⟩
  have hct_le : ∀ (i : Fin steps.length), ∀ u ∈ (stepAt steps i).covered,
      precCoveringTime sets π u ≤ off i + (stepAt steps i).ms := by
    intro i u hu
    rw [(hinv.step_ok i).2.2.2.2.2.2.2.2.1, mem_familyCoverage] at hu
    obtain ⟨⟨s, hsi, hus⟩, -⟩ := hu
    have hsAll : s ∈ π.subset := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hsi⟩
    have hsi_eq : stepOf ⟨s, hsAll⟩ = i := hstepOf_eq ⟨s, hsAll⟩ i hsi
    have hmin_le : precCoveringTime sets π u ≤ π.start ⟨s, hsAll⟩ + 1 :=
      precCoveringTime_le_of_mem ⟨s, hsAll⟩ hus
    have hfin_le : π.start ⟨s, hsAll⟩ + 1 ≤ off i + (stepAt steps i).ms := by
      have h1 : (stepAt steps (stepOf ⟨s, hsAll⟩)).start s + 1 ≤
          (stepAt steps (stepOf ⟨s, hsAll⟩)).ms := hstart_lt_ms ⟨s, hsAll⟩
      rw [hsi_eq] at h1
      change off (stepOf ⟨s, hsAll⟩) + (stepAt steps (stepOf ⟨s, hsAll⟩)).start s + 1 ≤
        off i + (stepAt steps i).ms
      rw [hsi_eq]
      exact Nat.add_le_add_left h1 (off i)
    exact hmin_le.trans hfin_le
  have hcost_step : precScheduleCost sets elems π ≤
      ∑ i : Fin steps.length, ((stepAt steps i).covered.card : ℝ) *
        ((off i : ℝ) + ((stepAt steps i).ms : ℝ)) := by
    rw [precScheduleCost_eq_sum, helems_part,
      Finset.sum_biUnion (fun a _ b _ hab ↦ precTrace_covered_disjoint hinv a b hab)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∑ u ∈ (stepAt steps i).covered, (precCoveringTime sets π u : ℝ)
        ≤ ∑ _u ∈ (stepAt steps i).covered, ((off i : ℝ) + ((stepAt steps i).ms : ℝ)) :=
          Finset.sum_le_sum fun u hu ↦ by
            have := hct_le i u hu
            exact_mod_cast this
      _ = ((stepAt steps i).covered.card : ℝ) * ((off i : ℝ) + ((stepAt steps i).ms : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact hcost_step.trans_eq (precTrace_sum_swap hinv)

/-- Prefix-half bound at each iteration of a valid precedence trace. -/
private theorem precTrace_prefix_half [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (σ : PrecAssignment S m prec family) (hσ_cov : familyCoverage sets σ.subset elems = elems)
    (hfam_pos : (0 : ℝ) < (family.card : ℝ)) (i : Fin steps.length) :
    let α : ℝ := 1 / ((family.card : ℝ) ^ ((2 : ℝ) / 3))
    let stepH : ℝ := (α / 2) *
      (((stepAt steps i).rem.card : ℝ) * ((stepAt steps i).ms : ℝ) /
        ((stepAt steps i).covered.card : ℝ))
    (((stepAt steps i).rem.filter fun u ↦ (precCoveringTime sets σ u : ℝ) < stepH).card : ℝ) ≤
      ((stepAt steps i).rem.card : ℝ) / 2 := by
  classical
  intro α stepH
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set T : ℕ := Nat.floor stepH
  let At : Finset S := (stepAt steps i).avail.filter fun s ↦
    ∃ hs : s ∈ σ.subset, σ.start ⟨s, hs⟩ + 1 ≤ T
  have hAt_av : At ⊆ (stepAt steps i).avail := Finset.filter_subset _ _
  have hAt_cl : ∀ s ∈ At, ∀ t ∈ (stepAt steps i).avail, prec t s → t ∈ At := by
    intro s hs t ht hts
    obtain ⟨hsσ, hfin⟩ := (Finset.mem_filter.mp hs).2
    have ht_fam : t ∈ family := (hinv.step_ok i).2.1 ht
    have htσ : t ∈ σ.subset := σ.prec_closed s hsσ t ht_fam hts
    have hple := σ.feasible.prec_le ⟨t, htσ⟩ ⟨s, hsσ⟩ hts
    exact Finset.mem_filter.mpr ⟨ht, ⟨htσ, by omega⟩⟩
  let stAt : { s // s ∈ At } → ℕ := fun s ↦
    σ.start ⟨s.1, (Finset.mem_filter.mp s.2).2.choose⟩
  have hAt_feas : IsFeasible m (fun a b : { s // s ∈ At } ↦ prec a.1 b.1) (fun _ ↦ 1) stAt := by
    refine ⟨fun a b hab ↦ σ.feasible.prec_le _ _ hab, fun t ↦ ?_⟩
    refine (Finset.card_le_card_of_injOn
      (fun a : { s // s ∈ At } ↦ (⟨a.1, (Finset.mem_filter.mp a.2).2.choose⟩ :
        { s // s ∈ σ.subset })) ?_ ?_).trans (σ.feasible.card_running_le t)
    · intro a ha
      rw [Finset.mem_coe, mem_running] at ha ⊢; exact ha
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun x : { s // s ∈ σ.subset } ↦ x.1) hab)
  let GAt : PrecAssignment S m prec (stepAt steps i).avail :=
    ⟨At, hAt_av, hAt_cl, stAt, hAt_feas⟩
  have hfilt_sub : ((stepAt steps i).rem.filter fun u ↦ (precCoveringTime sets σ u : ℝ) < stepH) ⊆
      familyCoverage sets At (stepAt steps i).rem := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_cov : u ∈ familyCoverage sets σ.subset elems :=
      hσ_cov.symm ▸ precTrace_rem_subset_elems hinv i hu.1
    obtain ⟨x, hux, hx_fin⟩ := exists_mem_of_precCoveringTime hu_cov
    have hx_leT : σ.start x + 1 ≤ T := by
      have hlt_r : ((σ.start x + 1 : ℕ) : ℝ) < stepH := by rw [hx_fin]; exact hu.2
      exact Nat.le_floor hlt_r.le
    have hx_av : x.1 ∈ (stepAt steps i).avail := by
      by_contra hnot
      have hdisj := (hinv.step_ok i).2.2.2.2.2.2.2.2.2.2.1 x.1
        (Finset.mem_sdiff.mpr ⟨σ.subset_avail x.2, hnot⟩)
      exact Finset.disjoint_left.mp hdisj hux hu.1
    exact mem_familyCoverage.mpr
      ⟨⟨x.1, Finset.mem_filter.mpr ⟨hx_av, ⟨x.2, hx_leT⟩⟩, hux⟩, hu.1⟩
  by_cases hAt_ne : At.Nonempty
  · have hAt_ms_le : GAt.makespan ≤ T := by
      rw [PrecAssignment.makespan_eq, makespan_le_iff]
      intro s
      exact (Finset.mem_filter.mp s.2).2.choose_spec
    have hAt_ms_pos : 0 < GAt.makespan := GAt.makespan_pos hAt_ne
    have happrox := (hinv.step_ok i).2.2.2.2.2.2.2.2.2.2.2 GAt hAt_ne
    have hAt_ms_leH : (GAt.makespan : ℝ) ≤ stepH := by
      have hH_nn : 0 ≤ stepH := by dsimp only [stepH, α]; positivity
      exact (Nat.cast_le.mpr hAt_ms_le).trans (Nat.floor_le hH_nn)
    have hX_pos : (0 : ℝ) < ((stepAt steps i).covered.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hinv.step_ok i).2.2.2.2.2.2.2.2.2.1)
    have hms_pos : (0 : ℝ) < ((stepAt steps i).ms : ℝ) :=
      Nat.cast_pos.mpr (hinv.step_ok i).2.2.2.2.2.2.2.1
    have hAt_cov_le : ((familyCoverage sets At (stepAt steps i).rem).card : ℝ) ≤
        ((stepAt steps i).rem.card : ℝ) / 2 := by
      rw [PrecAssignment.density_eq_div] at happrox
      dsimp only [GAt] at happrox
      have h1 : α * ((familyCoverage sets At (stepAt steps i).rem).card : ℝ) ≤
          (((stepAt steps i).covered.card : ℝ) / ((stepAt steps i).ms : ℝ)) *
            (GAt.makespan : ℝ) := by
        have := mul_le_mul_of_nonneg_right happrox (Nat.cast_pos.mpr hAt_ms_pos).le
        rw [mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hAt_ms_pos).ne'] at this
        exact this
      have h2 : (((stepAt steps i).covered.card : ℝ) / ((stepAt steps i).ms : ℝ)) *
            (GAt.makespan : ℝ) ≤
          (((stepAt steps i).covered.card : ℝ) / ((stepAt steps i).ms : ℝ)) * stepH :=
        mul_le_mul_of_nonneg_left hAt_ms_leH (by positivity)
      have h3 : (((stepAt steps i).covered.card : ℝ) / ((stepAt steps i).ms : ℝ)) * stepH =
          α * (((stepAt steps i).rem.card : ℝ) / 2) := by
        dsimp only [stepH]
        field_simp [hX_pos.ne', hms_pos.ne']
      exact le_of_mul_le_mul_left (h1.trans (h2.trans_eq h3)) hα_pos
    exact (Nat.cast_le.mpr (Finset.card_le_card hfilt_sub)).trans hAt_cov_le
  · have hemp : At = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAt_ne
    rw [hemp, familyCoverage_empty, Finset.subset_empty] at hfilt_sub
    rw [hfilt_sub, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Pure histogram charging inequality for any trace satisfying the half-prefix bound. -/
private theorem precTrace_histogram_bound [DecidableEq S] {m : ℕ} {prec : S → S → Prop}
    {sets : S → Finset U} {elems : Finset U} {family : Finset S} {steps : List (PrecStep U S)}
    (hinv : PrecTraceInv m prec sets family elems family steps)
    (ct : U → ℝ) (hct_nn : ∀ u, 0 ≤ ct u) (stepH : Fin steps.length → ℝ)
    (hprefix_half : ∀ i : Fin steps.length,
      (((stepAt steps i).rem.filter fun u ↦ ct u < stepH i).card : ℝ) ≤
        ((stepAt steps i).rem.card : ℝ) / 2) :
    ∑ i : Fin steps.length, ((stepAt steps i).covered.card : ℝ) * stepH i ≤
      2 * ∑ u ∈ elems, ct u := by
  classical
  have hrem_sub := precTrace_rem_subset_elems hinv
  have hcov_sub_rem := precTrace_covered_subset_rem hinv
  let leBool : U → U → Bool := fun u v ↦ decide (ct u ≤ ct v)
  let sorted : List U := elems.toList.mergeSort leBool
  have hperm : sorted.Perm elems.toList := List.mergeSort_perm _ _
  have hlen_sorted : sorted.length = elems.card := by
    rw [hperm.length_eq, Finset.length_toList]
  set n := elems.card
  have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted_mem : ∀ u, u ∈ sorted ↔ u ∈ elems := fun u ↦ by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted_pair : sorted.Pairwise (fun u v ↦ leBool u v = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [leBool, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by
        simp only [leBool, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (ct a) (ct b))
      elems.toList
  have hsorted_mono : ∀ a b : Fin n, a.val ≤ b.val →
      ct (sorted[a.val]'(by omega)) ≤ ct (sorted[b.val]'(by omega)) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · simp [heq]
    · have h := List.pairwise_iff_getElem.mp hsorted_pair a.val b.val (by omega) (by omega) hlt
      simpa [leBool, decide_eq_true_eq] using h
  let t : Fin n → ℝ := fun r ↦ ct (sorted[r.val]'(by omega))
  have ht_nonneg : ∀ k : Fin n, 0 ≤ t k := fun k ↦ hct_nn _
  have ht_sum : ∑ k : Fin n, t k = ∑ u ∈ elems, ct u := by
    have htoFin : sorted.toFinset = elems := by ext u; simp [hsorted_mem]
    rw [← htoFin, List.sum_toFinset _ hsorted_nodup]
    have hlist_sum : ∀ (l : List U), (l.map ct).sum = ∑ r : Fin l.length, ct l[r] := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ, Fin.getElem_fin]
    change ∑ k : Fin n, t k = (sorted.map ct).sum
    rw [hlist_sum sorted]
    let e : Fin sorted.length ≃ Fin n := finCongr hlen_sorted
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun _ _ ↦ rfl
  have htail_ge : ∀ (i : Fin steps.length) (r : Fin n),
      2 * r.val + 1 ≥ 2 * n - (stepAt steps i).rem.card → stepH i ≤ t r := by
    intro i r hr
    by_contra hlt; push Not at hlt
    have hbad_le : (elems.filter fun u ↦ stepH i ≤ ct u).card ≤ n - (r.val + 1) := by
      have hgood_ge : r.val + 1 ≤ (elems.filter fun u ↦ ct u < stepH i).card := by
        let pref : Finset U := (Finset.range (r.val + 1)).image fun k ↦
          if hk : k < n then sorted[k]'(by omega) else sorted[0]'(by omega)
        have hpref_sub : pref ⊆ elems.filter fun u ↦ ct u < stepH i := by
          intro u hu
          rw [Finset.mem_image] at hu
          obtain ⟨k, hk, rfl⟩ := hu
          have hklt : k < n := by have := Finset.mem_range.mp hk; omega
          rw [dite_eq_left hklt, Finset.mem_filter]
          refine ⟨(hsorted_mem _).mp (List.getElem_mem _), ?_⟩
          have hle := hsorted_mono ⟨k, hklt⟩ r
            (by have := Finset.mem_range.mp hk; dsimp; omega)
          exact hle.trans_lt hlt
        have hpref_card : pref.card = r.val + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb hab
          dsimp only at hab
          have halt : a < n := by have := Finset.mem_range.mp ha; omega
          have hblt : b < n := by have := Finset.mem_range.mp hb; omega
          rw [dite_eq_left halt, dite_eq_left hblt] at hab
          exact (List.Nodup.getElem_inj_iff hsorted_nodup).mp hab
        exact hpref_card ▸ Finset.card_le_card hpref_sub
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := elems) (p := fun u ↦ ct u < stepH i)
      have hneg : elems.filter (fun u ↦ ¬ ct u < stepH i) =
          elems.filter fun u ↦ stepH i ≤ ct u := by ext u; simp [not_lt]
      rw [hneg] at hcompl
      omega
    have hge_sub : ((stepAt steps i).rem.filter fun u ↦ stepH i ≤ ct u) ⊆
        (elems.filter fun u ↦ stepH i ≤ ct u) :=
      Finset.filter_subset_filter _ (hrem_sub i)
    have hge_card : (stepAt steps i).rem.card -
        ((stepAt steps i).rem.filter fun u ↦ ct u < stepH i).card ≤
        (elems.filter fun u ↦ stepH i ≤ ct u).card := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (stepAt steps i).rem) (p := fun u ↦ ct u < stepH i)
      have hneg : (stepAt steps i).rem.filter (fun u ↦ ¬ ct u < stepH i) =
          (stepAt steps i).rem.filter fun u ↦ stepH i ≤ ct u := by ext u; simp [not_lt]
      rw [hneg] at hcompl
      have hle := Finset.card_le_card hge_sub
      omega
    have hlt_nat : 2 * ((stepAt steps i).rem.filter fun u ↦ ct u < stepH i).card ≤
        (stepAt steps i).rem.card := by
      have hph := hprefix_half i
      have : (2 * ((stepAt steps i).rem.filter fun u ↦ ct u < stepH i).card : ℝ) ≤
          ((stepAt steps i).rem.card : ℝ) := by linarith
      exact_mod_cast this
    omega
  let slotSet : Fin steps.length → Finset (Fin (2 * n)) := fun i ↦
    Finset.univ.filter fun q : Fin (2 * n) ↦
      2 * n - (stepAt steps i).rem.card ≤ q.val ∧
      q.val < 2 * n - (stepAt steps i).rem.card + (stepAt steps i).covered.card
  have hrem_cov_le : ∀ i : Fin steps.length,
      (stepAt steps i).covered.card ≤ (stepAt steps i).rem.card :=
    fun i ↦ Finset.card_le_card (hcov_sub_rem i)
  have hrem_le_n : ∀ i : Fin steps.length, (stepAt steps i).rem.card ≤ n :=
    fun i ↦ Finset.card_le_card (hrem_sub i)
  have hslot_card : ∀ i : Fin steps.length, (slotSet i).card = (stepAt steps i).covered.card :=
    fun i ↦ by
      have h1 := hrem_cov_le i
      have h2 := hrem_le_n i
      have hbij : (slotSet i).card =
          (Finset.Ico (2 * n - (stepAt steps i).rem.card)
            (2 * n - (stepAt steps i).rem.card + (stepAt steps i).covered.card)).card := by
        refine Finset.card_bij (fun q _ ↦ q.val)
          (fun q hq ↦ by
            simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_Ico.mpr hq)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ by
            rw [Finset.mem_Ico] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      rw [hbij, Nat.card_Ico]; omega
  have hslot_disj : ∀ a b : Fin steps.length, a ≠ b → Disjoint (slotSet a) (slotSet b) := by
    have hstep_dec := precTrace_step_rem_dec hinv
    intro a b hab
    rw [Finset.disjoint_left]
    intro q hqa hqb
    simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hqa hqb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have := hstep_dec a b hlt; have := hrem_cov_le a; have := hrem_le_n a; omega
    · have := hstep_dec b a hgt; have := hrem_cov_le b; have := hrem_le_n b; omega
  let halfIdx : Fin (2 * n) → Fin n := fun q ↦ ⟨q.val / 2, by omega⟩
  have hslot_ge : ∀ (i : Fin steps.length) (q : Fin (2 * n)), q ∈ slotSet i →
      stepH i ≤ t (halfIdx q) := fun i q hq ↦ by
    simp only [slotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hle_n := hrem_le_n i
    exact htail_ge i (halfIdx q) (by dsimp only [halfIdx]; omega)
  have hslot_sum : ∑ q : Fin (2 * n), t (halfIdx q) = 2 * ∑ u ∈ elems, ct u := by
    rw [← ht_sum]
    have hfib : ∀ k : Fin n,
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * n) ↦ halfIdx q = k),
          t (halfIdx q) = 2 * t k := fun k ↦ by
      have hpair : (Finset.univ.filter fun q : Fin (2 * n) ↦ halfIdx q = k) =
          {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, halfIdx]
        omega
      rw [hpair, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
      have h1 : halfIdx ⟨2 * k.val, by omega⟩ = k := Fin.ext (by dsimp only [halfIdx]; omega)
      have h2 : halfIdx ⟨2 * k.val + 1, by omega⟩ = k := Fin.ext (by dsimp only [halfIdx]; omega)
      rw [h1, h2]; ring
    calc ∑ q : Fin (2 * n), t (halfIdx q)
        = ∑ k : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * n) ↦ halfIdx q = k),
            t (halfIdx q) :=
          (Finset.sum_fiberwise_of_maps_to (g := halfIdx) (fun _ _ ↦ Finset.mem_univ _)
            (fun q ↦ t (halfIdx q))).symm
      _ = ∑ k : Fin n, 2 * t k := Finset.sum_congr rfl fun k _ ↦ hfib k
      _ = 2 * ∑ k : Fin n, t k := by rw [← Finset.mul_sum]
  rw [← hslot_sum]
  calc ∑ i : Fin steps.length, ((stepAt steps i).covered.card : ℝ) * stepH i
      = ∑ i : Fin steps.length, ∑ _q ∈ slotSet i, stepH i := by
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_const, hslot_card i, nsmul_eq_mul]
    _ ≤ ∑ i : Fin steps.length, ∑ q ∈ slotSet i, t (halfIdx q) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q hq ↦ hslot_ge i q hq
    _ = ∑ q ∈ (Finset.univ.biUnion slotSet), t (halfIdx q) :=
        (Finset.sum_biUnion fun a _ b _ hab ↦ hslot_disj a b hab).symm
    _ ≤ ∑ q : Fin (2 * n), t (halfIdx q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ ht_nonneg _

/-- Histogram approximation bound on an abstract valid `PrecTraceInv` `steps`. -/
private theorem precTrace_cost_le [DecidableEq S] (m : ℕ) (prec : S → S → Prop)
    (sets : S → Finset U) (elems : Finset U) (family : Finset S)
    (steps : List (PrecStep U S)) (hinv : PrecTraceInv m prec sets family elems family steps)
    (π : PrecAssignment S m prec family)
    (hπ_cost : precScheduleCost sets elems π ≤
      ∑ i : Fin steps.length, ((stepAt steps i).rem.card : ℝ) * ((stepAt steps i).ms : ℝ))
    (σ : PrecAssignment S m prec family)
    (hσ_cov : familyCoverage sets σ.subset elems = elems) :
    precScheduleCost sets elems π ≤
      4 * ((family.card : ℝ) ^ ((2 : ℝ) / 3)) * precScheduleCost sets elems σ := by
  by_cases helems : elems.Nonempty
  · have hL_pos : 0 < steps.length := by
      by_contra h0
      have hnil : steps = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact helems.ne_empty (hinv.empty_of_nil hnil)
    have hfam_ne : family.Nonempty := by
      obtain ⟨s, hs⟩ := (hinv.step_ok ⟨0, hL_pos⟩).2.2.2.1
      exact ⟨s, (hinv.step_ok ⟨0, hL_pos⟩).2.1 ((hinv.step_ok ⟨0, hL_pos⟩).2.2.1 hs)⟩
    have hfam_pos : (0 : ℝ) < (family.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hfam_ne)
    set α : ℝ := 1 / ((family.card : ℝ) ^ ((2 : ℝ) / 3))
    have hα_pos : 0 < α := by positivity
    let stepH : Fin steps.length → ℝ := fun i ↦
      (α / 2) * (((stepAt steps i).rem.card : ℝ) * ((stepAt steps i).ms : ℝ) /
        ((stepAt steps i).covered.card : ℝ))
    have hhist := precTrace_histogram_bound hinv (fun u ↦ (precCoveringTime sets σ u : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) stepH
      (fun i ↦ precTrace_prefix_half hinv σ hσ_cov hfam_pos i)
    rw [← precScheduleCost_eq_sum] at hhist
    have hmain : (α / 2) * ∑ i : Fin steps.length,
          ((stepAt steps i).rem.card : ℝ) * ((stepAt steps i).ms : ℝ) ≤
        2 * precScheduleCost sets elems σ := by
      calc (α / 2) * ∑ i : Fin steps.length,
              ((stepAt steps i).rem.card : ℝ) * ((stepAt steps i).ms : ℝ)
          = ∑ i : Fin steps.length, ((stepAt steps i).covered.card : ℝ) * stepH i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hXpos : (0 : ℝ) < ((stepAt steps i).covered.card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr (hinv.step_ok i).2.2.2.2.2.2.2.2.2.1)
            dsimp only [stepH]; field_simp [hXpos.ne']
        _ ≤ 2 * precScheduleCost sets elems σ := hhist
    have hstep : (α / 2) * precScheduleCost sets elems π ≤ 2 * precScheduleCost sets elems σ :=
      (mul_le_mul_of_nonneg_left hπ_cost (by positivity)).trans hmain
    have h4div : 4 / α = 4 * ((family.card : ℝ) ^ ((2 : ℝ) / 3)) := by
      dsimp only [α]; field_simp [hfam_pos.ne']
    calc precScheduleCost sets elems π
        = (2 / α) * ((α / 2) * precScheduleCost sets elems π) := by field_simp [hα_pos.ne']
      _ ≤ (2 / α) * (2 * precScheduleCost sets elems σ) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (4 / α) * precScheduleCost sets elems σ := by ring
      _ = 4 * ((family.card : ℝ) ^ ((2 : ℝ) / 3)) * precScheduleCost sets elems σ := by rw [h4div]
  · have hemp : elems = ∅ := Finset.not_nonempty_iff_eq_empty.mp helems
    simp [precScheduleCost_eq_sum, hemp]

/-- **Corollary 6.2 (`main.tex:418-420`)**:
Greedy unit-cost precedence-constrained `PMSSC` using Theorem 6.1's `1 / k ^ (2 / 3)`-approximate
`PCDST` oracle produces a feasible precedence-closed schedule `π` covering `elems` with
`precScheduleCost sets elems π ≤ 4 * (family.card : ℝ) ^ (2 / 3) * precScheduleCost sets elems σ`
for every feasible precedence-closed schedule `σ` covering `elems`. -/
theorem corollary_prec_pmssc_approx (m : ℕ) (hm : 0 < m) (prec : S → S → Prop)
    (hwf : WellFounded prec) (sets : S → Finset U) (elems : Finset U) (family : Finset S)
    (hcov : ∀ u ∈ elems, ∃ s ∈ family, u ∈ sets s) :
    ∃ π : PrecAssignment S m prec family,
      familyCoverage sets π.subset elems = elems ∧
      ∀ σ : PrecAssignment S m prec family,
        familyCoverage sets σ.subset elems = elems →
        precScheduleCost sets elems π ≤
          4 * ((family.card : ℝ) ^ ((2 : ℝ) / 3)) * precScheduleCost sets elems σ := by
  classical
  have hinv := buildPrecSteps_inv m hm prec hwf sets family elems.card elems family rfl Subset.rfl
    hcov (by intro s hs; simp at hs)
  obtain ⟨π, hπ_cov, hπ_cost⟩ := combine_precSteps m prec sets elems family _ hinv
  exact ⟨π, hπ_cov, fun σ hσ_cov ↦ precTrace_cost_le m prec sets elems family _ hinv π hπ_cost σ
    hσ_cov⟩

end Corollary62

end Papers.arxiv_2604_11388
