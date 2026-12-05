module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.LengthTuningBase

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Target Ballot Length Attainability

This module proves the equivalence between `tunedExpectedLength` and the recursive remaining-length
functions for `terminate`, `keepFirst`, and `sarw`, and proves Proposition `P:target_length`
(`target_ballot_length_attainable`) from Section 5 (`sec:tuning-length`) of Duchin and Tapp
(`arXiv:2610.33035v1`).

## Main declarations

- `target_ballot_length_attainable`: continuity, monotonicity, `λ → ∞` limit `1`, and intermediate
  value attainability of every target length `ℓ ∈ (1, L_R(0)]` for
  `R ∈ {.terminate, .keepFirst, .sarw}` (Proposition `P:target_length`).
- `terminate_target_length_iff`: characterization of attainable target lengths for `.terminate`.
- `IsTunedTargetLength`: attainability predicate for tuned methods `R_ℓ`.

## Source correspondence

- Section 5 (`sec:tuning-length`, Proposition `P:target_length`, L496–533).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped Matrix

section LengthTuning

variable {C : Type*}

private lemma sum_sarw_cons_bij [Fintype C] [DecidableEq C] (V : Finset C) (F : List C → ℝ) :
    ∑ p ∈ ((Finset.univ \ V) ×ˢ (Finset.univ : Finset (Ballot C))).filter
        (fun p : C × Ballot C ↦ ∀ c ∈ p.2.1, c ∉ insert p.1 V), F (p.1 :: p.2.1) =
      ∑ b ∈ (Finset.univ.erase (⟨[], List.nodup_nil⟩ : Ballot C)).filter
        (fun b : Ballot C ↦ ∀ c ∈ b.1, c ∉ V), F b.1 := by
  refine Finset.sum_bij (fun p hp ↦ (⟨p.1 :: p.2.1, List.nodup_cons.mpr
    ⟨fun hm ↦ (Finset.mem_filter.mp hp).2 p.1 hm (Finset.mem_insert_self ..),
      p.2.2⟩⟩ : Ballot C)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hp_mem, hp_cond⟩ := Finset.mem_filter.mp hp
    have hyV : p.1 ∉ V := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp_mem).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ List.cons_ne_nil p.1 p.2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hyV
    · exact fun hcV ↦ hp_cond c hc' (Finset.mem_insert_of_mem hcV)
  · intro p₁ _ p₂ _ heq
    have hl : p₁.1 :: p₁.2.1 = p₂.1 :: p₂.2.1 := congrArg Subtype.val heq
    simp only [List.cons.injEq] at hl; exact Prod.ext hl.1 (Subtype.ext hl.2)
  · intro b hb
    obtain ⟨hb_erase, hb_cond⟩ := Finset.mem_filter.mp hb
    obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil
      (fun h ↦ (Finset.mem_erase.mp hb_erase).1 (Subtype.ext h))
    have hnd : (y :: ys).Nodup := hy_eq ▸ b.2
    refine ⟨(y, ⟨ys, (List.nodup_cons.mp hnd).2⟩), ?_, Subtype.ext hy_eq.symm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ y, hb_cond y (by rw [hy_eq]; simp)⟩, Finset.mem_univ _⟩, ?_⟩
    intro c hc
    exact Finset.mem_insert.not.mpr (not_or.mpr
      ⟨fun heq ↦ (List.nodup_cons.mp hnd).1 (by dsimp at heq; exact heq ▸ hc),
        hb_cond c (by rw [hy_eq]; exact List.mem_cons_of_mem y hc)⟩)

private lemma local_sum_sarwAux_eq_one [Fintype C] [DecidableEq C]
    {M' : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M' x y) (n : ℕ) :
    ∀ (x : Option C) (V : Finset C), (Finset.univ \ V).card = n →
      (∑ b : Ballot C, if ∀ c ∈ b.1, c ∉ V then sarwAux M' x V b.1 else 0) = 1 := by
  induction n with
  | zero =>
    intro x V hcard
    have hemp : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp hcard
    have hV : ∀ c : C, c ∈ V := fun c ↦ by
      by_contra hc
      exact Finset.notMem_empty c (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [Finset.sum_eq_single b0]
    · simp only [b0, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte, sarwAux_nil]
      split_ifs with h0
      · rfl
      · have hm_eq : sarwAvailMass M' x V = M' x none := by simp [sarwAvailMass_def, hemp]
        rw [hm_eq] at h0 ⊢; exact div_self h0
    · intro b _ hbne
      obtain ⟨y, _, hy_eq⟩ := List.exists_cons_of_ne_nil (fun h ↦ hbne (Subtype.ext h))
      simp [show ¬ ∀ c ∈ b.1, c ∉ V from fun h ↦ h y (by rw [hy_eq]; simp) (hV y)]
    · intro hmem; exact absurd (Finset.mem_univ b0) hmem
  | succ n ih =>
    intro x V hcard
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0),
      show (if ∀ c ∈ b0.1, c ∉ V then sarwAux M' x V b0.1 else 0) =
        if sarwAvailMass M' x V = 0 then 1 else M' x none / sarwAvailMass M' x V by
        simp [b0, sarwAux_nil], ← Finset.sum_filter]
    rw [← sum_sarw_cons_bij V (sarwAux M' x V)]
    have hsum_t : (∑ p ∈ ((Finset.univ \ V) ×ˢ (Finset.univ : Finset (Ballot C))).filter
          (fun p : C × Ballot C ↦ ∀ c ∈ p.2.1, c ∉ insert p.1 V),
          sarwAux M' x V (p.1 :: p.2.1)) =
        ∑ y ∈ Finset.univ \ V, M' x (some y) / sarwAvailMass M' x V := by
      simp only [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyV : y ∉ V := (Finset.mem_sdiff.mp hy).2
      have hcard' : (Finset.univ \ insert y V).card = n := by
        have hsub : Finset.univ \ insert y V = (Finset.univ \ V).erase y := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        rw [hsub, Finset.card_erase_of_mem hy, hcard, Nat.add_sub_cancel]
      have hcon : (∑ b' : Ballot C,
          if ∀ c ∈ b'.1, c ∉ insert y V then sarwAux M' x V (y :: b'.1) else 0) =
          (M' x (some y) / sarwAvailMass M' x V) * (∑ b' : Ballot C,
            if ∀ c ∈ b'.1, c ∉ insert y V then
              sarwAux M' (some y) (insert y V) b'.1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        simp only [sarwAux_cons, hyV, ↓reduceIte]; split_ifs <;> ring
      rw [hcon, ih (some y) (insert y V) hcard', mul_one]
    rw [hsum_t, ← Finset.sum_div]
    split_ifs with h0
    · have hsz : ∑ y ∈ Finset.univ \ V, M' x (some y) = 0 := by
        rw [sarwAvailMass_def] at h0
        linarith [hM x none, Finset.sum_nonneg (s := Finset.univ \ V) fun y _ ↦ hM x (some y)]
      simp [hsz]
    · rw [← add_div, ← sarwAvailMass_def]; exact div_self h0

private lemma sum_sarwAux_len_eq [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), i ∈ V → (Finset.univ \ V).card = n →
      (∑ b : Ballot C,
        if ∀ c ∈ b.1, c ∉ V then
          (b.1.length : ℝ) * sarwAux (tunedMatrix M lam) (some i) V b.1
        else 0) = sarwRemLen M lam n V i
  | 0, V, i, _, hcard => by
    have hemp : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp hcard
    have hV : ∀ c : C, c ∈ V := fun c ↦ by
      by_contra hc
      exact Finset.notMem_empty c (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [Finset.sum_eq_single b0]
    · simp [b0, sarwRemLen_zero]
    · intro b _ hbne
      obtain ⟨y, _, hy_eq⟩ := List.exists_cons_of_ne_nil (fun h ↦ hbne (Subtype.ext h))
      simp [show ¬ ∀ c ∈ b.1, c ∉ V from fun h ↦ h y (by rw [hy_eq]; simp) (hV y)]
    · intro hmem; exact absurd (Finset.mem_univ b0) hmem
  | n + 1, V, i, _, hcard => by
    let M' := tunedMatrix M lam
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0),
      show (if ∀ c ∈ b0.1, c ∉ V then
        (b0.1.length : ℝ) * sarwAux M' (some i) V b0.1 else 0) = 0 by simp [b0], zero_add,
      ← Finset.sum_filter]
    rw [← sum_sarw_cons_bij V (fun l ↦ (l.length : ℝ) * sarwAux M' (some i) V l)]
    have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam
    have hsum_t : (∑ p ∈ ((Finset.univ \ V) ×ˢ (Finset.univ : Finset (Ballot C))).filter
          (fun p : C × Ballot C ↦ ∀ c ∈ p.2.1, c ∉ insert p.1 V),
          ((p.1 :: p.2.1).length : ℝ) * sarwAux M' (some i) V (p.1 :: p.2.1)) =
        ∑ y ∈ Finset.univ \ V, (M' (some i) (some y) / sarwAvailMass M' (some i) V) *
          (1 + sarwRemLen M lam n (insert y V) y) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyV : y ∉ V := (Finset.mem_sdiff.mp hy).2
      have hcard' : (Finset.univ \ insert y V).card = n := by
        have hsub : Finset.univ \ insert y V = (Finset.univ \ V).erase y := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        rw [hsub, Finset.card_erase_of_mem hy, hcard, Nat.add_sub_cancel]
      have hlen_ih := sum_sarwAux_len_eq hstoch hT1 hlam n (insert y V) y
        (Finset.mem_insert_self y V) hcard'
      have hprob_ih : (∑ b : Ballot C,
          if ∀ c ∈ b.1, c ∉ insert y V then sarwAux M' (some y) (insert y V) b.1 else 0) = 1 :=
        local_sum_sarwAux_eq_one hM'_stoch.1 n (some y) (insert y V) hcard'
      calc
        _ = (M' (some i) (some y) / sarwAvailMass M' (some i) V) *
              ((∑ b : Ballot C, if ∀ c ∈ b.1, c ∉ insert y V then
                  (b.1.length : ℝ) * sarwAux M' (some y) (insert y V) b.1 else 0) +
               (∑ b : Ballot C, if ∀ c ∈ b.1, c ∉ insert y V then
                  sarwAux M' (some y) (insert y V) b.1 else 0)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, sarwAux_cons, hyV, ↓reduceIte]
            split_ifs <;> ring
        _ = _ := by rw [hlen_ih, hprob_ih]; ring
    rw [hsum_t, sarwRemLen_succ]
    dsimp only
    split_ifs with hu
    · refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hc0 : candTransProb M i y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ candTransProb_nonneg hstoch hT1 i z).mp hu y hy
      have hm0 : M' (some i) (some y) = 0 := by
        rw [show M' = tunedMatrix M lam from rfl, tunedMatrix_some_some_factor, hc0, mul_zero]
      simp [hm0]
    · have hu_pos : 0 < ∑ c ∈ Finset.univ \ V, candTransProb M i c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ candTransProb_nonneg hstoch hT1 i c)
          (Ne.symm hu)
      have havail_eq : sarwAvailMass M' (some i) V =
          tunedStoppingWeight (M (some i) none) lam +
            (1 - tunedStoppingWeight (M (some i) none) lam) *
              ∑ c ∈ Finset.univ \ V, candTransProb M i c := by
        simp only [sarwAvailMass_def, M', tunedMatrix_some_none, tunedMatrix_some_some_factor,
          ← Finset.mul_sum]
      have hden_pos := sarwStopFactor_denom_pos (hstoch.1 (some i) none) (hT1 i) hu_pos hlam
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [M', tunedMatrix_some_some_factor, havail_eq]
      have hu_ne : (∑ c ∈ Finset.univ \ V, candTransProb M i c) ≠ 0 := hu
      field_simp [hu_ne, hden_pos.ne']

private lemma tunedExpectedLength_sarw_eq [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hT1 : ∀ i : C, M (some i) none < 1) (hstar : M none none = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    tunedExpectedLength .sarw M lam =
      ∑ c : C, M none (some c) * (1 + ruleRemLen .sarw M lam {c} c) := by
  have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam
  have hM'_star : tunedMatrix M lam none none = 0 := by simp [hstar]
  have havail0 : sarwAvailMass (tunedMatrix M lam) none ∅ = 1 := by
    have hrow := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow
    rw [sarwAvailMass_def, hM'_star, zero_add, Finset.sdiff_empty]
    simp_rw [tunedMatrix_none]; exact hrow
  have hsum_ballots :
      distAvgLength (genBallotDist .sarw (tunedMatrix M lam)) =
        ∑ c : C, M none (some c) * (1 + ruleRemLen .sarw M lam {c} c) := by
    rw [distAvgLength_def]
    simp_rw [genBallotDist_sarw_toReal hM'_stoch hM'_star, sarwBallotProb_def]
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    have hbij : ∑ σ : NonemptyBallot C, (σ.1.length : ℝ) * sarwAux (tunedMatrix M lam) none ∅ σ.1 =
        ∑ b ∈ Finset.univ.erase b0,
          (b.1.length : ℝ) * sarwAux (tunedMatrix M lam) none ∅ b.1 := by
      refine Finset.sum_bij (fun σ _ ↦ (⟨σ.1, σ.2.1⟩ : Ballot C))
        (fun σ _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ σ.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Ballot C → List C) h))
        (fun b hb ↦ ⟨⟨b.1, b.2, fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hfilt : (Finset.univ.erase b0).filter (fun b : Ballot C ↦ ∀ c ∈ b.1, c ∉ (∅ : Finset C)) =
        Finset.univ.erase b0 := by ext b; simp
    rw [hbij, ← hfilt, ← sum_sarw_cons_bij (∅ : Finset C)
      (fun l ↦ (l.length : ℝ) * sarwAux (tunedMatrix M lam) none ∅ l)]
    simp only [Finset.sum_filter, Finset.sum_product, ruleRemLen_def]
    rw [Finset.sdiff_empty]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsing : insert c (∅ : Finset C) = {c} := by ext; simp
    have hlen_ih := sum_sarwAux_len_eq hstoch hT1 hlam (Finset.univ \ ({c} : Finset C)).card
      {c} c (Finset.mem_singleton_self c) rfl
    have hprob_ih : (∑ b : Ballot C,
        if ∀ d ∈ b.1, d ∉ ({c} : Finset C) then
          sarwAux (tunedMatrix M lam) (some c) {c} b.1 else 0) = 1 :=
      local_sum_sarwAux_eq_one hM'_stoch.1 (Finset.univ \ ({c} : Finset C)).card (some c) {c} rfl
    calc
      _ = M none (some c) *
            ((∑ b : Ballot C, if ∀ d ∈ b.1, d ∉ ({c} : Finset C) then
                (b.1.length : ℝ) * sarwAux (tunedMatrix M lam) (some c) {c} b.1 else 0) +
             (∑ b : Ballot C, if ∀ d ∈ b.1, d ∉ ({c} : Finset C) then
                sarwAux (tunedMatrix M lam) (some c) {c} b.1 else 0)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [hsing, List.length_cons, Nat.cast_add, Nat.cast_one, sarwAux_cons,
            Finset.notMem_empty, ↓reduceIte, havail0, div_one, tunedMatrix_none]
          split_ifs <;> ring
      _ = _ := by rw [hlen_ih, hprob_ih]; ring
  rw [tunedExpectedLength_def]
  split_ifs with hpos
  · exact hsum_ballots
  · have hlam0 : lam = 0 := le_antisymm (not_lt.mp hpos) hlam
    subst hlam0; rfl

private noncomputable def tailOpenWalkWeight (M' : Matrix (Option C) (Option C) ℝ)
    (i : C) (k : ℕ) (f : Fin (k + 1) → C) : ℝ :=
  M' (some i) (some (f 0)) * (∏ t : Fin k, M' (some (f t.castSucc)) (some (f t.succ)))

private noncomputable def tailRawWalkWeight (M' : Matrix (Option C) (Option C) ℝ)
    (i : C) (w : RawWalk C) : ℝ :=
  tailOpenWalkWeight M' i w.1 w.2 * M' (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none

private lemma tailOpenWalkWeight_nonneg {M' : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M' x y) (i : C) (k : ℕ) (f : Fin (k + 1) → C) :
    0 ≤ tailOpenWalkWeight M' i k f :=
  mul_nonneg (hM _ _) (Finset.prod_nonneg fun _ _ ↦ hM _ _)

private lemma tailRawWalkWeight_nonneg {M' : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M' x y) (i : C) (w : RawWalk C) :
    0 ≤ tailRawWalkWeight M' i w :=
  mul_nonneg (tailOpenWalkWeight_nonneg hM i w.1 w.2) (hM _ _)

private lemma tailOpenWalkWeight_snoc (M' : Matrix (Option C) (Option C) ℝ)
    (i : C) (k : ℕ) (f : Fin (k + 1) → C) (c : C) :
    tailOpenWalkWeight M' i (k + 1) (Fin.snoc f c) =
      tailOpenWalkWeight M' i k f * M' (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c) := by
  unfold tailOpenWalkWeight
  have h0 : Fin.snoc (α := fun _ ↦ C) f c 0 = f 0 := by simp
  have hcs : ∀ j : Fin (k + 1), Fin.snoc (α := fun _ ↦ C) f c j.castSucc = f j := fun j ↦ by simp
  have hlast : Fin.snoc (α := fun _ ↦ C) f c (Fin.last (k + 1)) = c := by simp
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  have hprod : (∏ t : Fin k, M' (some (Fin.snoc (α := fun _ ↦ C) f c t.castSucc.castSucc))
      (some (Fin.snoc (α := fun _ ↦ C) f c t.castSucc.succ))) =
      ∏ t : Fin k, M' (some (f t.castSucc)) (some (f t.succ)) :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [hcs t.castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, hcs t.succ]
  rw [hprod]
  congr 1
  rw [hcs (Fin.last k), show (Fin.last k).succ = Fin.last (k + 1) from rfl, hlast]; rfl

private lemma sum_tailOpenWalkWeight_succ [Fintype C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (i : C) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, tailOpenWalkWeight M' i (k + 1) f) =
      (∑ f : Fin (k + 1) → C, tailOpenWalkWeight M' i k f) -
        ∑ f : Fin (k + 1) → C, tailRawWalkWeight M' i ⟨k, f⟩ := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ C))
      (tailOpenWalkWeight M' i (k + 1)), Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply]
  have hinner : ∀ f : Fin (k + 1) → C,
      (∑ c : C, tailOpenWalkWeight M' i (k + 1) (Fin.snoc f c)) =
        tailOpenWalkWeight M' i k f - tailRawWalkWeight M' i ⟨k, f⟩ := fun f ↦ by
    simp_rw [tailOpenWalkWeight_snoc, ← Finset.mul_sum]
    have hrow := hstoch.2 (some (f ⟨k, Nat.lt_succ_self k⟩))
    rw [Fintype.sum_option] at hrow
    rw [show (∑ c : C, M' (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c)) =
        1 - M' (some (f ⟨k, Nat.lt_succ_self k⟩)) none by linarith, mul_sub, mul_one]
    rfl
  simp_rw [hinner, Finset.sum_sub_distrib]

private lemma sum_tailOpenWalkWeight_le [Fintype C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    {ε : ℝ} (hε : ∀ c : C, ε ≤ M' (some c) none) (hε1 : ε ≤ 1) (i : C) (k : ℕ) :
    (∑ f : Fin (k + 1) → C, tailOpenWalkWeight M' i k f) ≤ (1 - ε) ^ (k + 1) := by
  induction k with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm (tailOpenWalkWeight M' i 0), pow_one]
    have h0 : (∑ c : C, tailOpenWalkWeight M' i 0 ((Equiv.funUnique (Fin 1) C).symm c)) =
        ∑ c : C, M' (some i) (some c) :=
      Finset.sum_congr rfl fun c _ ↦ by simp [tailOpenWalkWeight]
    rw [h0]
    have hrow := hstoch.2 (some i); rw [Fintype.sum_option] at hrow; linarith [hε i]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ C))
        (tailOpenWalkWeight M' i (k + 1)), Fintype.sum_prod_type_right]
    simp only [Fin.snocEquiv_apply]
    have hinner : ∀ f : Fin (k + 1) → C,
        (∑ c : C, tailOpenWalkWeight M' i (k + 1) (Fin.snoc f c)) ≤
          tailOpenWalkWeight M' i k f * (1 - ε) := fun f ↦ by
      simp_rw [tailOpenWalkWeight_snoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (tailOpenWalkWeight_nonneg hstoch.1 i k f)
      have hrow := hstoch.2 (some (f ⟨k, Nat.lt_succ_self k⟩))
      rw [Fintype.sum_option] at hrow; linarith [hε (f ⟨k, Nat.lt_succ_self k⟩)]
    calc
      ∑ f : Fin (k + 1) → C, ∑ c : C, tailOpenWalkWeight M' i (k + 1) (Fin.snoc f c)
        ≤ ∑ f : Fin (k + 1) → C, tailOpenWalkWeight M' i k f * (1 - ε) :=
          Finset.sum_le_sum fun f _ ↦ hinner f
      _ = (∑ f : Fin (k + 1) → C, tailOpenWalkWeight M' i k f) * (1 - ε) := (Finset.sum_mul ..).symm
      _ ≤ (1 - ε) ^ (k + 1) * (1 - ε) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε1)
      _ = (1 - ε) ^ (k + 2) := (pow_succ ..).symm

private lemma exists_stop_eps [Fintype C] [Nonempty C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ c : C, ε ≤ M' (some c) none := by
  have htwo' := (isTwoSided_iff M').mp htwo
  obtain ⟨i₀⟩ := ‹Nonempty C›
  let ε := Finset.univ.inf' Finset.univ_nonempty (fun c : C ↦ M' (some c) none)
  have hε0 : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ htwo'.2 c
  have hε : ∀ c : C, ε ≤ M' (some c) none := fun c ↦ Finset.inf'_le _ (Finset.mem_univ c)
  have hrow := hstoch.2 (some i₀); rw [Fintype.sum_option] at hrow
  have hnn : 0 ≤ ∑ c : C, M' (some i₀) (some c) := Finset.sum_nonneg fun _ _ ↦ hstoch.1 _ _
  exact ⟨ε, hε0, by linarith [hε i₀], hε⟩

private lemma summable_tailRawWalkWeight [Fintype C] [Nonempty C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') (i : C) :
    Summable (tailRawWalkWeight M' i) := by
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_stop_eps hstoch htwo
  have hW_le : ∀ k : ℕ,
      (∑ f : Fin (k + 1) → C, tailRawWalkWeight M' i ⟨k, f⟩) ≤ (1 - ε) ^ (k + 1) := fun k ↦ by
    have hsub := sum_tailOpenWalkWeight_succ hstoch i k
    have hnn : 0 ≤ ∑ f : Fin (k + 2) → C, tailOpenWalkWeight M' i (k + 1) f :=
      Finset.sum_nonneg fun f _ ↦ tailOpenWalkWeight_nonneg hstoch.1 i _ f
    linarith [sum_tailOpenWalkWeight_le hstoch hε hε1 i k]
  have hgeom : Summable fun k : ℕ ↦ (1 - ε) ^ (k + 1) :=
    (summable_geometric_of_lt_one (sub_nonneg.mpr hε1) (by linarith)).mul_right (1 - ε)
  refine (summable_sigma_of_nonneg (tailRawWalkWeight_nonneg hstoch.1 i)).mpr
    ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  exact Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun f _ ↦ tailRawWalkWeight_nonneg hstoch.1 i _) hW_le hgeom

private lemma tsum_tailRawWalkWeight_eq_one_sub [Fintype C] [Nonempty C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') (i : C) :
    ∑' w : RawWalk C, tailRawWalkWeight M' i w = 1 - M' (some i) none := by
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_stop_eps hstoch htwo
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, tailOpenWalkWeight M' i k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, tailRawWalkWeight M' i ⟨k, f⟩
  have hsumm := summable_tailRawWalkWeight hstoch htwo i
  have hlim_zero :
      Filter.Tendsto (fun k : ℕ ↦ (1 - ε) ^ k * (1 - ε)) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε1)
        (by linarith)).mul_const (1 - ε)
  have hS_lim : Filter.Tendsto S Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_zero
      (fun k ↦ Finset.sum_nonneg fun f _ ↦ tailOpenWalkWeight_nonneg hstoch.1 i k f)
      (fun k ↦ by simpa [pow_succ] using sum_tailOpenWalkWeight_le hstoch hε hε1 i k)
  have hS0 : S 0 = 1 - M' (some i) none := by
    rw [show S 0 = ∑ c : C, tailOpenWalkWeight M' i 0 ((Equiv.funUnique (Fin 1) C).symm c) from
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm (tailOpenWalkWeight M' i 0)).symm]
    have h0 : (∑ c : C, tailOpenWalkWeight M' i 0 ((Equiv.funUnique (Fin 1) C).symm c)) =
        ∑ c : C, M' (some i) (some c) :=
      Finset.sum_congr rfl fun c _ ↦ by simp [tailOpenWalkWeight]
    rw [h0]
    have hrow := hstoch.2 (some i); rw [Fintype.sum_option] at hrow; linarith
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, W k = (1 - M' (some i) none) - S N := fun N ↦ by
    have hWeq : ∀ k, W k = S k - S (k + 1) := fun k ↦ by
      linarith [sum_tailOpenWalkWeight_succ hstoch i k]
    simp_rw [hWeq]; rw [Finset.sum_range_sub' S N, hS0]
  have hhas : HasSum W (1 - M' (some i) none) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ Finset.sum_nonneg fun f _ ↦ tailRawWalkWeight_nonneg hstoch.1 i _) _).mpr ?_
    rw [show (fun N ↦ ∑ k ∈ Finset.range N, W k) = fun N ↦ (1 - M' (some i) none) - S N from
      funext hpart]
    simpa [sub_zero] using (tendsto_const_nhds (x := 1 - M' (some i) none)).sub hS_lim
  rw [hsumm.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  simp only [tsum_fintype]
  exact hhas.tsum_eq

private lemma summable_tailRawWalk_len [Fintype C] [Nonempty C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') (i : C) :
    Summable fun w : RawWalk C ↦ ((w.1 : ℝ) + 1) * tailRawWalkWeight M' i w := by
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_stop_eps hstoch htwo
  have hr0 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hr1 : 1 - ε < 1 := by linarith
  have hnorm : ‖1 - ε‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsum_maj : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * (1 - ε) ^ (k + 1) := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one (k := 1) hnorm).mul_left (1 - ε)
    have h2 := (summable_geometric_of_lt_one hr0 hr1).mul_left (1 - ε)
    convert h1.add h2 using 1
    ext k; simp only [pow_succ]; ring
  have hW_le : ∀ k : ℕ,
      (∑ f : Fin (k + 1) → C, ((k : ℝ) + 1) * tailRawWalkWeight M' i ⟨k, f⟩) ≤
        ((k : ℝ) + 1) * (1 - ε) ^ (k + 1) := fun k ↦ by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub := sum_tailOpenWalkWeight_succ hstoch i k
    have hnn : 0 ≤ ∑ f : Fin (k + 2) → C, tailOpenWalkWeight M' i (k + 1) f :=
      Finset.sum_nonneg fun f _ ↦ tailOpenWalkWeight_nonneg hstoch.1 i _ f
    linarith [sum_tailOpenWalkWeight_le hstoch hε hε1 i k]
  refine (summable_sigma_of_nonneg fun w ↦
    mul_nonneg (by positivity) (tailRawWalkWeight_nonneg hstoch.1 i w)).mpr
    ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  exact Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun f _ ↦
      mul_nonneg (by positivity) (tailRawWalkWeight_nonneg hstoch.1 i _))
    hW_le hsum_maj

private lemma tailRawWalkWeight_funUnique (M' : Matrix (Option C) (Option C) ℝ) (i c : C) :
    tailRawWalkWeight M' i ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ =
      M' (some i) (some c) * M' (some c) none := by
  simp [tailRawWalkWeight, tailOpenWalkWeight]

private lemma rawWalkWeight_funUnique (M' : Matrix (Option C) (Option C) ℝ) (c : C) :
    rawWalkWeight M' ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ =
      M' none (some c) * M' (some c) none := by
  simp [rawWalkWeight_def]

private lemma tailRawWalkWeight_cons (M' : Matrix (Option C) (Option C) ℝ)
    (i c : C) (k : ℕ) (g : Fin (k + 1) → C) :
    tailRawWalkWeight M' i ⟨k + 1, Fin.cons c g⟩ =
      M' (some i) (some c) * tailRawWalkWeight M' c ⟨k, g⟩ := by
  have h0 : Fin.cons (α := fun _ ↦ C) c g 0 = c := by simp
  have hlast : (Fin.cons (α := fun _ ↦ C) c g) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
      g ⟨k, Nat.lt_succ_self k⟩ := by
    rw [show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
        (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ from Fin.ext rfl]
    exact Fin.cons_succ (α := fun _ ↦ C) c g ⟨k, Nat.lt_succ_self k⟩
  simp only [tailRawWalkWeight, tailOpenWalkWeight, h0, hlast]
  rw [Fin.prod_univ_succ]
  have h1 : (Fin.cons (α := fun _ ↦ C) c g) (0 : Fin (k + 1)).castSucc = c := by simp
  have h2 : (Fin.cons (α := fun _ ↦ C) c g) (0 : Fin (k + 1)).succ = g 0 := by simp
  have hprod : (∏ x : Fin k,
      M' (some (Fin.cons (α := fun _ ↦ C) c g x.succ.castSucc))
        (some (Fin.cons (α := fun _ ↦ C) c g x.succ.succ))) =
      ∏ x : Fin k, M' (some (g x.castSucc)) (some (g x.succ)) :=
    Finset.prod_congr rfl fun x _ ↦ by
      rw [show x.succ.castSucc = x.castSucc.succ from Fin.ext rfl]; simp
  rw [h1, h2, hprod]; ring

private lemma rawWalkWeight_cons (M' : Matrix (Option C) (Option C) ℝ)
    (c : C) (k : ℕ) (g : Fin (k + 1) → C) :
    rawWalkWeight M' ⟨k + 1, Fin.cons c g⟩ =
      M' none (some c) * tailRawWalkWeight M' c ⟨k, g⟩ := by
  have h0 : Fin.cons (α := fun _ ↦ C) c g 0 = c := by simp
  have hlast : (Fin.cons (α := fun _ ↦ C) c g) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
      g ⟨k, Nat.lt_succ_self k⟩ := by
    rw [show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
        (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ from Fin.ext rfl]
    exact Fin.cons_succ (α := fun _ ↦ C) c g ⟨k, Nat.lt_succ_self k⟩
  simp only [rawWalkWeight_def, tailRawWalkWeight, tailOpenWalkWeight, h0, hlast]
  rw [Fin.prod_univ_succ]
  have h1 : (Fin.cons (α := fun _ ↦ C) c g) (0 : Fin (k + 1)).castSucc = c := by simp
  have h2 : (Fin.cons (α := fun _ ↦ C) c g) (0 : Fin (k + 1)).succ = g 0 := by simp
  have hprod : (∏ x : Fin k,
      M' (some (Fin.cons (α := fun _ ↦ C) c g x.succ.castSucc))
        (some (Fin.cons (α := fun _ ↦ C) c g x.succ.succ))) =
      ∏ x : Fin k, M' (some (g x.castSucc)) (some (g x.succ)) :=
    Finset.prod_congr rfl fun x _ ↦ by
      rw [show x.succ.castSucc = x.castSucc.succ from Fin.ext rfl]; simp
  rw [h1, h2, hprod]; ring

private lemma rawWalk_toList_funUnique (c : C) :
    RawWalk.toList (⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ : RawWalk C) = [c] := by
  rw [RawWalk.toList_def]; simp

private lemma rawWalk_toList_cons (c : C) (k : ℕ) (g : Fin (k + 1) → C) :
    RawWalk.toList (⟨k + 1, Fin.cons c g⟩ : RawWalk C) =
      c :: RawWalk.toList (⟨k, g⟩ : RawWalk C) := by
  rw [RawWalk.toList_def, RawWalk.toList_def, List.ofFn_succ]; simp

private lemma tsum_rawWalk_split [Fintype C] {F : RawWalk C → ℝ} (hF : Summable F) :
    ∑' w : RawWalk C, F w =
      (∑ c : C, F ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩) +
      ∑ c : C, ∑' u : RawWalk C, F ⟨u.1 + 1, Fin.cons c u.2⟩ := by
  have hrow : ∀ k : ℕ, Summable (fun f : Fin (k + 1) → C ↦ F ⟨k, f⟩) :=
    fun k ↦ (hasSum_fintype _).summable
  have hsigma : Summable (fun k : ℕ ↦ ∑' f : Fin (k + 1) → C, F ⟨k, f⟩) := hF.sigma
  rw [hF.tsum_sigma' hrow, hsigma.tsum_eq_zero_add]
  congr 1
  · rw [tsum_fintype, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm]
  · have hinj : ∀ c : C,
        Function.Injective (fun u : RawWalk C ↦ (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C)) := by
      intro c u₁ u₂ h
      have hk : u₁.1 = u₂.1 := Nat.succ.inj (congrArg Sigma.fst h)
      rcases u₁ with ⟨k₁, f₁⟩; rcases u₂ with ⟨k₂, f₂⟩
      dsimp at hk h; subst hk
      have hf : Fin.cons (α := fun _ ↦ C) c f₁ = Fin.cons (α := fun _ ↦ C) c f₂ :=
        eq_of_heq (Sigma.ext_iff.mp h).2
      congr 1; funext i; simpa using congrFun hf i.succ
    have hFc : ∀ c : C, Summable (fun u : RawWalk C ↦ F ⟨u.1 + 1, Fin.cons c u.2⟩) :=
      fun c ↦ hF.comp_injective (hinj c)
    have hFck : ∀ c : C, Summable (fun k : ℕ ↦ ∑ g : Fin (k + 1) → C, F ⟨k + 1, Fin.cons c g⟩) :=
      fun c ↦ by simpa only [tsum_fintype] using (hFc c).sigma
    have hswap : (∑' k : ℕ, ∑' f : Fin (k + 2) → C, F ⟨k + 1, f⟩) =
        ∑' k : ℕ, ∑ c : C, ∑ g : Fin (k + 1) → C, F ⟨k + 1, Fin.cons c g⟩ := by
      refine tsum_congr fun k ↦ ?_
      rw [tsum_fintype, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 2) ↦ C)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Fin.consEquiv_apply]
    rw [hswap, Summable.tsum_finsetSum (fun c _ ↦ hFck c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [(hFc c).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    simp only [tsum_fintype]

private lemma sum_ballot_fiber_len_eq [Fintype C] [DecidableEq C] [Nonempty C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') (φ : RawWalk C → NonemptyBallot C) :
    (∑ σ : NonemptyBallot C, (σ.1.length : ℝ) *
      ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M' w else 0) =
      ∑' w : RawWalk C, ((φ w).1.length : ℝ) * rawWalkWeight M' w := by
  have hsum_fib : ∀ σ : NonemptyBallot C,
      Summable fun w : RawWalk C ↦ if φ w = σ then (σ.1.length : ℝ) * rawWalkWeight M' w else 0 :=
    fun σ ↦ Summable.of_nonneg_of_le (fun w ↦ by
        split_ifs <;> [exact mul_nonneg (by positivity) (rawWalkWeight_nonneg hstoch.1 w);
          exact le_rfl])
      (fun w ↦ by
        split_ifs
        · refine mul_le_mul_of_nonneg_right ?_ (rawWalkWeight_nonneg hstoch.1 w)
          have hle : σ.1.length ≤ Fintype.card C := by
            simpa only [ballotLength_eq] using ballotLength_le_card σ
          exact_mod_cast hle
        · exact mul_nonneg (by positivity) (rawWalkWeight_nonneg hstoch.1 w))
      ((summable_rawWalkWeight hstoch htwo).mul_left (Fintype.card C : ℝ))
  have h_eq1 : (∑ σ : NonemptyBallot C, (σ.1.length : ℝ) *
      ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M' w else 0) =
      ∑ σ : NonemptyBallot C, ∑' w : RawWalk C,
        if φ w = σ then (σ.1.length : ℝ) * rawWalkWeight M' w else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← (summable_rawWalkWeight_fiber hstoch htwo φ σ).tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    split_ifs <;> ring
  rw [h_eq1, ← Summable.tsum_finsetSum (fun σ _ ↦ hsum_fib σ)]
  refine tsum_congr fun w ↦ ?_
  have h_ite : (∑ σ : NonemptyBallot C,
      if φ w = σ then (σ.1.length : ℝ) * rawWalkWeight M' w else 0) =
      ∑ σ : NonemptyBallot C,
        if σ = φ w then ((φ w).1.length : ℝ) * rawWalkWeight M' w else 0 :=
    Finset.sum_congr rfl fun σ _ ↦ by
      split_ifs with h1 h2 h3
      · rw [h1]
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · rfl
  rw [h_ite, Finset.sum_ite_eq' Finset.univ (φ w)]
  simp

private lemma sdiff_insert_eq [Fintype C] [DecidableEq C] (V : Finset C) (c : C) :
    Finset.univ \ insert c V = (Finset.univ \ V).erase c := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
    Finset.mem_erase]

private lemma sum_ite_mem_sdiff [Fintype C] [DecidableEq C] (V : Finset C) (f g : C → ℝ) :
    (∑ c : C, if c ∈ V then f c else g c) = (∑ c ∈ V, f c) + ∑ c ∈ Finset.univ \ V, g c := by
  rw [← Finset.sum_sdiff (Finset.subset_univ V), add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_sdiff.mp hc).2]

private lemma summable_ballot_mul_rawWalkWeight [Fintype C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') (φ : RawWalk C → NonemptyBallot C) :
    Summable fun w : RawWalk C ↦ ((φ w).1.length : ℝ) * rawWalkWeight M' w :=
  Summable.of_nonneg_of_le
    (fun w ↦ mul_nonneg (by positivity) (rawWalkWeight_nonneg hstoch.1 w))
    (fun w ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by simpa only [ballotLength_eq] using ballotLength_le_card (φ w)))
      (rawWalkWeight_nonneg hstoch.1 w))
    ((summable_rawWalkWeight hstoch htwo).mul_left (Fintype.card C : ℝ))

private lemma summable_mul_tailRawWalkWeight_le [Fintype C] [Nonempty C]
    {M' : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M')
    (htwo : IsTwoSided M') (i : C) {f : RawWalk C → ℕ}
    (hf : ∀ w : RawWalk C, f w ≤ w.1 + 1) :
    Summable fun w : RawWalk C ↦ (f w : ℝ) * tailRawWalkWeight M' i w :=
  Summable.of_nonneg_of_le
    (fun w ↦ mul_nonneg (by positivity) (tailRawWalkWeight_nonneg hstoch.1 i w))
    (fun w ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hf w)
      (tailRawWalkWeight_nonneg hstoch.1 i w))
    (summable_tailRawWalk_len hstoch htwo i)

private lemma terminatePrefixAux_len_le [DecidableEq C] (seen l : List C) :
    (terminatePrefixAux seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [terminatePrefixAux_cons, List.length_cons]
    split_ifs
    · simp
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih (x :: seen))

private lemma terminatePrefixAux_len_eq_tsum [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) (seen : List C) (V : Finset C) (i : C),
      (∀ x : C, x ∈ seen ↔ x ∈ V) → (Finset.univ \ V).card = n →
      (∑' w : RawWalk C,
        ((terminatePrefixAux seen w.toList).length : ℝ) *
          tailRawWalkWeight (tunedMatrix M lam) i w) = termRemLen M lam n V i
  | 0, seen, V, i, hV, hcard => by
    have hemp : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp hcard
    have hall : ∀ c : C, c ∈ V := fun c ↦ by
      by_contra hc
      exact Finset.notMem_empty c (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    have h0 : ∀ w : RawWalk C, (terminatePrefixAux seen w.toList).length = 0 := fun w ↦ by
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil w.toList_ne_nil
      rw [hc, terminatePrefixAux_cons]
      simp [(hV c).mpr (hall c)]
    simp [h0, termRemLen_zero]
  | n + 1, seen, V, i, hV, hcard => by
    let M' := tunedMatrix M lam
    have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam.le
    have hM'_two := isTwoSided_tunedMatrix htwo hT1 hlam
    have hsumm : Summable fun w : RawWalk C ↦
        ((terminatePrefixAux seen w.toList).length : ℝ) * tailRawWalkWeight M' i w :=
      summable_mul_tailRawWalkWeight_le hM'_stoch hM'_two i fun w ↦ by
        simpa [RawWalk.length_toList] using terminatePrefixAux_len_le seen w.toList
    rw [tsum_rawWalk_split hsumm]
    have h0_sum : (∑ c : C,
        ((terminatePrefixAux seen
          (RawWalk.toList (⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ : RawWalk C))).length : ℝ) *
          tailRawWalkWeight M' i ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩) =
        ∑ c ∈ Finset.univ \ V, M' (some i) (some c) * M' (some c) none := by
      have hterm : ∀ c : C,
          ((terminatePrefixAux seen
            (RawWalk.toList
              (⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ : RawWalk C))).length : ℝ) *
            tailRawWalkWeight M' i ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ =
          if c ∈ V then 0 else M' (some i) (some c) * M' (some c) none := fun c ↦ by
        rw [rawWalk_toList_funUnique, tailRawWalkWeight_funUnique, terminatePrefixAux_cons,
          terminatePrefixAux_nil]
        by_cases hc : c ∈ V
        · simp [(hV c).mpr hc, hc]
        · simp [mt (hV c).mp hc, hc]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, sum_ite_mem_sdiff V, Finset.sum_const_zero,
        zero_add]
    have h1_sum : (∑ c : C, ∑' u : RawWalk C,
        ((terminatePrefixAux seen
          (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C))).length : ℝ) *
          tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
        ∑ c ∈ Finset.univ \ V, M' (some i) (some c) *
          ((1 - M' (some c) none) + termRemLen M lam n (insert c V) c) := by
      have hterm : ∀ c : C, (∑' u : RawWalk C,
          ((terminatePrefixAux seen
            (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C))).length : ℝ) *
            tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
          if c ∈ V then 0
          else M' (some i) (some c) *
            ((1 - M' (some c) none) + termRemLen M lam n (insert c V) c) := fun c ↦ by
        by_cases hc : c ∈ V
        · simp only [hc, ↓reduceIte]
          have h0 : ∀ u : RawWalk C,
              ((terminatePrefixAux seen
                (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C))).length : ℝ) *
                tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩ = 0 := fun u ↦ by
            rw [rawWalk_toList_cons, terminatePrefixAux_cons]
            simp [(hV c).mpr hc]
          simp [h0]
        · simp only [hc, ↓reduceIte]
          have hc' : c ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
          have hcard' : (Finset.univ \ insert c V).card = n := by
            rw [sdiff_insert_eq, Finset.card_erase_of_mem hc', hcard, Nat.add_sub_cancel]
          have hV' : ∀ x : C, x ∈ c :: seen ↔ x ∈ insert c V := fun x ↦ by
            simp [List.mem_cons, Finset.mem_insert, hV x]
          have hih := terminatePrefixAux_len_eq_tsum hstoch htwo hT1 hlam n (c :: seen)
            (insert c V) c hV' hcard'
          have hsumm_u : Summable fun u : RawWalk C ↦
              ((terminatePrefixAux (c :: seen) u.toList).length : ℝ) *
                tailRawWalkWeight M' c u :=
            summable_mul_tailRawWalkWeight_le hM'_stoch hM'_two c fun u ↦ by
              simpa [RawWalk.length_toList] using terminatePrefixAux_len_le (c :: seen) u.toList
          have hsumm_w := summable_tailRawWalkWeight hM'_stoch hM'_two c
          have hrew : (∑' u : RawWalk C,
              ((terminatePrefixAux seen
                (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C))).length : ℝ) *
                tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
              ∑' u : RawWalk C, M' (some i) (some c) *
                (tailRawWalkWeight M' c u +
                  ((terminatePrefixAux (c :: seen) u.toList).length : ℝ) *
                    tailRawWalkWeight M' c u) := by
            refine tsum_congr fun u ↦ ?_
            rw [rawWalk_toList_cons, terminatePrefixAux_cons,
              ite_eq_right_iff.mpr (fun hm ↦ absurd ((hV c).mp hm) hc),
              List.length_cons, Nat.cast_add, Nat.cast_one, tailRawWalkWeight_cons]
            ring
          rw [hrew, tsum_mul_left, (hsumm_w.tsum_add hsumm_u),
            tsum_tailRawWalkWeight_eq_one_sub hM'_stoch hM'_two c, hih]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, sum_ite_mem_sdiff V, Finset.sum_const_zero,
        zero_add]
    rw [h0_sum, h1_sum, ← Finset.sum_add_distrib, termRemLen_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [M', tunedMatrix_some_some_factor]
    ring

private lemma tunedExpectedLength_terminate_eq [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) (hstar : M none none = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    tunedExpectedLength .terminate M lam =
      ∑ c : C, M none (some c) * (1 + ruleRemLen .terminate M lam {c} c) := by
  rw [tunedExpectedLength_def]
  split_ifs with hpos
  · let M' := tunedMatrix M lam
    have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam
    have hM'_two := isTwoSided_tunedMatrix htwo hT1 hpos
    have hM'_star : M' none none = 0 := by simp [M', hstar]
    have hsumm_raw := summable_ballot_mul_rawWalkWeight hM'_stoch hM'_two terminateWalk
    rw [distAvgLength_def]
    simp_rw [genBallotDist_terminate_toReal hM'_stoch hM'_two hM'_star, terminateBallotProb_def]
    rw [sum_ballot_fiber_len_eq hM'_stoch hM'_two terminateWalk, tsum_rawWalk_split hsumm_raw]
    have h0_sum : (∑ c : C,
        ((terminateWalk ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩).1.length : ℝ) *
          rawWalkWeight M' ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩) =
        ∑ c : C, M none (some c) * M' (some c) none := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [coe_terminateWalk, rawWalk_toList_funUnique, rawWalkWeight_funUnique,
        terminatePrefix_def, terminatePrefixAux_cons, terminatePrefixAux_nil]
      simp [M', tunedMatrix_none]
    have h1_sum : (∑ c : C, ∑' u : RawWalk C,
        ((terminateWalk ⟨u.1 + 1, Fin.cons c u.2⟩).1.length : ℝ) *
          rawWalkWeight M' ⟨u.1 + 1, Fin.cons c u.2⟩) =
        ∑ c : C, M none (some c) *
          ((1 - M' (some c) none) +
            termRemLen M lam (Finset.univ \ ({c} : Finset C)).card {c} c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hV : ∀ x : C, x ∈ [c] ↔ x ∈ ({c} : Finset C) := fun x ↦ by simp
      have hts := terminatePrefixAux_len_eq_tsum hstoch htwo hT1 hpos
        (Finset.univ \ ({c} : Finset C)).card [c] {c} c hV rfl
      have hsumm_u : Summable fun u : RawWalk C ↦
          ((terminatePrefixAux [c] u.toList).length : ℝ) * tailRawWalkWeight M' c u :=
        summable_mul_tailRawWalkWeight_le hM'_stoch hM'_two c fun u ↦ by
          simpa [RawWalk.length_toList] using terminatePrefixAux_len_le [c] u.toList
      have hsumm_w := summable_tailRawWalkWeight hM'_stoch hM'_two c
      have hrew : (∑' u : RawWalk C,
          ((terminateWalk ⟨u.1 + 1, Fin.cons c u.2⟩).1.length : ℝ) *
            rawWalkWeight M' ⟨u.1 + 1, Fin.cons c u.2⟩) =
          ∑' u : RawWalk C, M' none (some c) *
            (tailRawWalkWeight M' c u +
              ((terminatePrefixAux [c] u.toList).length : ℝ) * tailRawWalkWeight M' c u) := by
        refine tsum_congr fun u ↦ ?_
        rw [coe_terminateWalk, rawWalk_toList_cons, terminatePrefix_def, terminatePrefixAux_cons,
          ite_eq_right_iff.mpr (fun hm ↦ absurd hm List.not_mem_nil), List.length_cons,
          Nat.cast_add, Nat.cast_one, rawWalkWeight_cons]
        ring
      rw [hrew, tsum_mul_left, hsumm_w.tsum_add hsumm_u,
        tsum_tailRawWalkWeight_eq_one_sub hM'_stoch hM'_two c, hts]
      simp [M', tunedMatrix_none]
    rw [h0_sum, h1_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [ruleRemLen_def]
    ring
  · have hlam0 : lam = 0 := le_antisymm (not_lt.mp hpos) hlam
    subst hlam0; rfl

private noncomputable def kfApprox [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (lam : ℝ) : ℕ → Finset C → C → ℝ
  | 0, _, _ => 0
  | N + 1, V, i =>
      (1 - tunedStoppingWeight (M (some i) none) lam) *
        ((∑ u ∈ V, candTransProb M i u * kfApprox M lam N V u) +
         (∑ c ∈ Finset.univ \ V, candTransProb M i c * (1 + kfApprox M lam N (insert c V) c)))

private lemma kfApprox_eq_kfRemLen [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) (V : Finset C) (i : C), i ∈ V → (Finset.univ \ V).card = n →
      Filter.Tendsto (fun N ↦ kfApprox M lam N V i) Filter.atTop (nhds (kfRemLen M lam n V i))
  | 0, V, i, hi, hcard => by
    have hemp : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp hcard
    have h0 : ∀ N : ℕ, ∀ u : C, u ∈ V → kfApprox M lam N V u = 0 := by
      intro N
      induction N with
      | zero => intro u _; simp [kfApprox]
      | succ N ih =>
        intro u _
        simp only [kfApprox, hemp, Finset.sum_empty, add_zero]
        rw [Finset.sum_eq_zero fun w hw ↦ by rw [ih w hw, mul_zero], mul_zero]
    simp only [h0 _ i hi, kfRemLen_zero]
    exact tendsto_const_nhds
  | n + 1, V, i, hi, hcard => by
    have : Nonempty V := ⟨⟨i, hi⟩⟩
    let r_seq : ℕ → V → ℝ := fun N u ↦
      ∑ c ∈ Finset.univ \ V, kfExitVec M lam V c u * (1 + kfApprox M lam N (insert c V) c)
    let r_lim : V → ℝ := fun u ↦
      ∑ c ∈ Finset.univ \ V, kfExitVec M lam V c u * (1 + kfRemLen M lam n (insert c V) c)
    have hr_lim : ∀ u : V, Filter.Tendsto (fun N ↦ r_seq N u) Filter.atTop (nhds (r_lim u)) := by
      intro u
      refine tendsto_finsetSum _ fun c hc ↦ Filter.Tendsto.const_mul _ ?_
      have hcard' : (Finset.univ \ insert c V).card = n := by
        rw [sdiff_insert_eq, Finset.card_erase_of_mem hc, hcard, Nat.add_sub_cancel]
      exact tendsto_const_nhds.add
        (kfApprox_eq_kfRemLen hstoch htwo hT1 hlam n (insert c V) c (Finset.mem_insert_self c V)
          hcard')
    have h_unroll : ∀ (N : ℕ) (u : V),
        kfApprox M lam N V u.1 =
          ∑ k ∈ Finset.range N, ((kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k)) u := by
      intro N
      induction N with
      | zero => intro u; simp [kfApprox]
      | succ N ih =>
        intro u
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
        have h0_eq : r_seq N u = (1 - tunedStoppingWeight (M (some u.1) none) lam) *
            ∑ c ∈ Finset.univ \ V,
              candTransProb M u.1 c * (1 + kfApprox M lam N (insert c V) c) := by
          simp only [r_seq, kfExitVec_apply, mul_assoc, ← Finset.mul_sum]
        have hstep : ((kfSubMat M lam V) *ᵥ fun w : V ↦
            ∑ k ∈ Finset.range N, ((kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k)) w) u =
            ∑ k ∈ Finset.range N, ((kfSubMat M lam V ^ (k + 1)) *ᵥ r_seq (N - 1 - k)) u := by
          have hfun : (fun w : V ↦
              ∑ k ∈ Finset.range N, ((kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k)) w) =
              ∑ k ∈ Finset.range N, (kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k) := by
            ext w; simp
          rw [hfun, Matrix.mulVec_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        have hsub_u : (1 - tunedStoppingWeight (M (some u.1) none) lam) *
            (∑ w ∈ V, candTransProb M u.1 w * kfApprox M lam N V w) =
            ((kfSubMat M lam V) *ᵥ fun w : V ↦ kfApprox M lam N V w.1) u := by
          simp only [Matrix.mulVec, dotProduct, kfSubMat_apply, Finset.mul_sum]
          rw [Finset.sum_coe_sort V
            (fun w ↦ (1 - tunedStoppingWeight (M (some u.1) none) lam) *
              candTransProb M u.1 w * kfApprox M lam N V w)]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [kfApprox, mul_add, hsub_u, ← h0_eq]
        congr 1
        · simp_rw [ih]; rw [hstep]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show N + 1 - 1 - (k + 1) = N - 1 - k from by omega]
    have hkf_bound : ∀ (N : ℕ) (W : Finset C) (z : C), 0 ≤ kfApprox M lam N W z ∧
        kfApprox M lam N W z ≤ (N : ℝ) := by
      intro N
      induction N with
      | zero => intro W z; simp [kfApprox]
      | succ N ihN =>
        intro W z
        simp only [kfApprox, Nat.cast_add, Nat.cast_one]
        have h1_nn : 0 ≤ 1 - tunedStoppingWeight (M (some z) none) lam := by
          linarith [tunedStoppingWeight_lt_one (hstoch.1 (some z) none) (hT1 z) hlam.le]
        have h1_le : 1 - tunedStoppingWeight (M (some z) none) lam ≤ 1 := by
          linarith [tunedStoppingWeight_nonneg (hstoch.1 (some z) none) (hT1 z) hlam.le]
        have hsum_nn : 0 ≤ (∑ w ∈ W, candTransProb M z w * kfApprox M lam N W w) +
            ∑ c ∈ Finset.univ \ W,
              candTransProb M z c * (1 + kfApprox M lam N (insert c W) c) :=
          add_nonneg
            (Finset.sum_nonneg fun w _ ↦
              mul_nonneg (candTransProb_nonneg hstoch hT1 z w) (ihN W w).1)
            (Finset.sum_nonneg fun c _ ↦
              mul_nonneg (candTransProb_nonneg hstoch hT1 z c)
                (by linarith [(ihN (insert c W) c).1]))
        refine ⟨mul_nonneg h1_nn hsum_nn, ?_⟩
        have hs1 : ∑ w ∈ W, candTransProb M z w * kfApprox M lam N W w ≤
            (∑ w ∈ W, candTransProb M z w) * ((N : ℝ) + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [(ihN W w).2]) (candTransProb_nonneg hstoch hT1 z w)
        have hs2 : ∑ c ∈ Finset.univ \ W,
            candTransProb M z c * (1 + kfApprox M lam N (insert c W) c) ≤
            (∑ c ∈ Finset.univ \ W, candTransProb M z c) * ((N : ℝ) + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [(ihN (insert c W) c).2]) (candTransProb_nonneg hstoch hT1 z c)
        have htot :
            (∑ w ∈ W, candTransProb M z w) + ∑ c ∈ Finset.univ \ W, candTransProb M z c = 1 := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ W),
            sum_candTransProb_eq_one hstoch hT1 z]
        have hsum_le : (∑ w ∈ W, candTransProb M z w * kfApprox M lam N W w) +
            ∑ c ∈ Finset.univ \ W,
              candTransProb M z c * (1 + kfApprox M lam N (insert c W) c) ≤
            (N : ℝ) + 1 := by
          calc
            _ ≤ (∑ w ∈ W, candTransProb M z w) * ((N : ℝ) + 1) +
                  (∑ c ∈ Finset.univ \ W, candTransProb M z c) * ((N : ℝ) + 1) :=
                add_le_add hs1 hs2
            _ = ((∑ w ∈ W, candTransProb M z w) + ∑ c ∈ Finset.univ \ W, candTransProb M z c) *
                  ((N : ℝ) + 1) := (add_mul ..).symm
            _ = (N : ℝ) + 1 := by rw [htot, one_mul]
        calc
          _ ≤ 1 * ((N : ℝ) + 1) := mul_le_mul h1_le hsum_le hsum_nn zero_le_one
          _ = (N : ℝ) + 1 := one_mul _
    have hr_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∀ u : V, 0 ≤ r_seq N u ∧ r_seq N u ≤ B := by
      let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ |r_lim u| + 1
      have hB_nn : 0 ≤ B := le_trans (by positivity)
        (Finset.le_sup' (f := fun u : V ↦ |r_lim u| + 1) (Finset.mem_univ ⟨i, hi⟩))
      have h_all : ∀ u : V, ∃ N₀ : ℕ, ∀ N ≥ N₀, r_seq N u ≤ |r_lim u| + 1 := by
        intro u
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hr_lim u)) 1 zero_lt_one
        exact ⟨N₀, fun N hN ↦ by have hd := abs_lt.mp (hN₀ N hN); linarith [le_abs_self (r_lim u)]⟩
      choose N_of hN_of using h_all
      let M_max : ℕ := Finset.univ.sup N_of
      refine ⟨max B ((M_max : ℝ) + 1), le_trans hB_nn (le_max_left _ _), fun N u ↦ ⟨?_, ?_⟩⟩
      · refine Finset.sum_nonneg fun c _ ↦
          mul_nonneg ?_ (by linarith [(hkf_bound N (insert c V) c).1])
        rw [kfExitVec_apply]
        exact mul_nonneg
          (by linarith [tunedStoppingWeight_lt_one (hstoch.1 (some u.1) none) (hT1 u.1) hlam.le])
          (candTransProb_nonneg hstoch hT1 u.1 c)
      · by_cases hNM : N_of u ≤ N
        · exact le_trans (hN_of u N hNM) (le_trans
            (Finset.le_sup' (f := fun z : V ↦ |r_lim z| + 1) (Finset.mem_univ u))
            (le_max_left _ _))
        · have hN_cast : (N : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr
            (le_trans (Nat.le_of_not_ge hNM) (Finset.le_sup (f := N_of) (Finset.mem_univ u)))
          have hsum_le : r_seq N u ≤ (N : ℝ) + 1 := by
            calc
              r_seq N u ≤ ∑ c ∈ Finset.univ \ V, kfExitVec M lam V c u * ((N : ℝ) + 1) := by
                refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
                  (by linarith [(hkf_bound N (insert c V) c).2]) ?_
                rw [kfExitVec_apply]
                have hts := tunedStoppingWeight_lt_one
                  (hstoch.1 (some u.1) none) (hT1 u.1) hlam.le
                exact mul_nonneg (by linarith) (candTransProb_nonneg hstoch hT1 u.1 c)
              _ = (∑ c ∈ Finset.univ \ V, kfExitVec M lam V c u) * ((N : ℝ) + 1) :=
                  (Finset.sum_mul ..).symm
              _ ≤ 1 * ((N : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right
                    (sum_kfExitVec_le hstoch hT1 hlam.le V u) (by positivity)
              _ = (N : ℝ) + 1 := one_mul _
          linarith [le_max_right B ((M_max : ℝ) + 1)]
    obtain ⟨B, hB_nn, hB_bound⟩ := hr_bdd
    have htwo' := (isTwoSided_iff M).mp htwo
    let r := Finset.univ.sup' Finset.univ_nonempty
      fun w : V ↦ 1 - tunedStoppingWeight (M (some w.1) none) lam
    have hr : ∀ w : V, 1 - tunedStoppingWeight (M (some w.1) none) lam ≤ r := fun w ↦
      Finset.le_sup' (f := fun z : V ↦ 1 - tunedStoppingWeight (M (some z.1) none) lam)
        (Finset.mem_univ w)
    have hr_lt : r < 1 := by
      rw [Finset.sup'_lt_iff]
      intro w _
      linarith [tunedStoppingWeight_pos (htwo'.2 w.1) (hT1 w.1) hlam]
    have hr_nn : 0 ≤ r := by
      have h1 : 0 ≤ 1 - tunedStoppingWeight (M (some i) none) lam := by
        linarith [tunedStoppingWeight_lt_one (hstoch.1 (some i) none) (hT1 i) hlam.le]
      linarith [hr ⟨i, hi⟩]
    let f_dom : ℕ → ℝ := fun k ↦ B * r ^ k
    have hf_summ : Summable f_dom :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left B
    let g_N : ℕ → ℕ → ℝ := fun N k ↦
      if k < N then ((kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k)) ⟨i, hi⟩ else 0
    let g_lim : ℕ → ℝ := fun k ↦ ((kfSubMat M lam V ^ k) *ᵥ r_lim) ⟨i, hi⟩
    have h_tsum_gN : ∀ N : ℕ, ∑' k : ℕ, g_N N k = kfApprox M lam N V i := by
      intro N
      rw [tsum_eq_sum (s := Finset.range N) (fun k hk ↦ by simp [g_N, Finset.mem_range.not.mp hk]),
        h_unroll N ⟨i, hi⟩]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [g_N, Finset.mem_range.mp hk]
    have h_tsum_glim : ∑' k : ℕ, g_lim k = kfRemLen M lam (n + 1) V i := by
      simp only [kfRemLen_succ, g_lim]
      have hsum_raw : ∀ c ∈ Finset.univ \ V,
          Summable fun k : ℕ ↦ ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩ := by
        intro c hc
        refine Summable.of_nonneg_of_le
          (kfExitTerm_nonneg hstoch hT1 hlam.le V c · ⟨i, hi⟩) (fun k ↦ ?_)
          (summable_geometric_of_lt_one hr_nn hr_lt)
        calc
          ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩
            ≤ ∑ d ∈ Finset.univ \ V,
                ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V d) ⟨i, hi⟩ :=
              Finset.single_le_sum
                (fun d _ ↦ kfExitTerm_nonneg hstoch hT1 hlam.le V d k ⟨i, hi⟩) hc
          _ ≤ r ^ k := sum_kfExitTerm_bound hstoch hT1 hlam.le V hr k ⟨i, hi⟩
      have hsum_c : ∀ c ∈ Finset.univ \ V,
          Summable fun k : ℕ ↦
            ((kfSubMat M lam V ^ k) *ᵥ kfExitVec M lam V c) ⟨i, hi⟩ *
              (1 + kfRemLen M lam n (insert c V) c) :=
        fun c hc ↦ (hsum_raw c hc).mul_right _
      simp only [kfExitProb_def, not_le.mpr hlam, ↓reduceIte, kfExitProbPos_def, hi, ↓reduceDIte]
      rw [Finset.sum_congr rfl fun c hc ↦ (Summable.tsum_mul_right _ (hsum_raw c hc)).symm,
        ← Summable.tsum_finsetSum hsum_c]
      refine tsum_congr fun k ↦ ?_
      simp only [Matrix.mulVec, dotProduct, r_lim, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    rw [← h_tsum_glim]
    refine Filter.Tendsto.congr (fun N ↦ h_tsum_gN N) ?_
    refine tendsto_tsum_of_dominated_convergence hf_summ (fun k ↦ ?_) ?_
    · have h_ev : Filter.Tendsto (fun N ↦ ((kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k)) ⟨i, hi⟩)
          Filter.atTop (nhds (g_lim k)) := by
        simp only [Matrix.mulVec, dotProduct, g_lim]
        refine tendsto_finsetSum _ fun w _ ↦ Filter.Tendsto.const_mul _ ?_
        exact (hr_lim w).comp
          (Filter.tendsto_sub_atTop_nat (k) |>.comp (Filter.tendsto_sub_atTop_nat 1))
      refine h_ev.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hN
      simp [g_N, hN]
    · filter_upwards with N k
      simp only [g_N, f_dom]
      split_ifs with hk
      · have hpow := kfSubMat_pow_nonneg_and_le hstoch hT1 hlam.le V hr k
        have hnn : 0 ≤ ((kfSubMat M lam V ^ k) *ᵥ r_seq (N - 1 - k)) ⟨i, hi⟩ := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hpow.1 ⟨i, hi⟩ w) (hB_bound _ w).1
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        simp only [Matrix.mulVec, dotProduct]
        calc
          ∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w * r_seq (N - 1 - k) w
            ≤ ∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w * B :=
              Finset.sum_le_sum fun w _ ↦
                mul_le_mul_of_nonneg_left (hB_bound _ w).2 (hpow.1 ⟨i, hi⟩ w)
          _ = (∑ w : V, (kfSubMat M lam V ^ k) ⟨i, hi⟩ w) * B := (Finset.sum_mul ..).symm
          _ ≤ r ^ k * B := mul_le_mul_of_nonneg_right (hpow.2 ⟨i, hi⟩) hB_nn
          _ = B * r ^ k := mul_comm _ _
      · rw [Real.norm_eq_abs, abs_zero]
        exact mul_nonneg hB_nn (pow_nonneg hr_nn k)

private def keepFirstBoundedLen [DecidableEq C] (V : Finset C) : ℕ → List C → ℕ
  | 0, _ => 0
  | _, [] => 0
  | N + 1, x :: xs =>
      if x ∈ V then keepFirstBoundedLen V N xs
      else 1 + keepFirstBoundedLen (insert x V) N xs

@[simp]
private lemma keepFirstBoundedLen_nil [DecidableEq C] (V : Finset C) (N : ℕ) :
    keepFirstBoundedLen V N [] = 0 := by
  cases N <;> rfl

private lemma keepFirstBoundedLen_le_length [DecidableEq C] (V : Finset C) (N : ℕ) (l : List C) :
    keepFirstBoundedLen V N l ≤ l.length := by
  induction N generalizing V l with
  | zero => simp [keepFirstBoundedLen]
  | succ N ih =>
    cases l with
    | nil => simp [keepFirstBoundedLen]
    | cons x xs =>
      simp only [keepFirstBoundedLen, List.length_cons]
      split_ifs
      · exact le_trans (ih V xs) (Nat.le_succ _)
      · have h := ih (insert x V) xs; omega

private lemma keepFirstBoundedLen_eq_of_le [DecidableEq C] :
    ∀ (l seen : List C) (V : Finset C) (N : ℕ),
      (∀ y : C, y ∈ seen ↔ y ∈ V) → l.length ≤ N →
      keepFirstBoundedLen V N l = (keepFirstAux seen l).length
  | [], seen, V, N, _, _ => by
    cases N <;> simp [keepFirstBoundedLen]
  | x :: xs, seen, V, 0, _, hle => by
    simp only [List.length_cons] at hle
    omega
  | x :: xs, seen, V, N + 1, hV, hle => by
    simp only [List.length_cons] at hle
    simp only [keepFirstBoundedLen, keepFirstAux_cons, hV x]
    split_ifs with hx
    · exact keepFirstBoundedLen_eq_of_le xs seen V N hV (by omega)
    · rw [List.length_cons, Nat.add_comm _ 1]
      congr 1
      exact keepFirstBoundedLen_eq_of_le xs (x :: seen) (insert x V) N
        (fun y ↦ by simp [List.mem_cons, Finset.mem_insert, hV y]) (by omega)

private lemma tsum_keepFirstBoundedLen_eq_kfApprox [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 < lam) :
    ∀ (N : ℕ) (V : Finset C) (i : C),
      (∑' w : RawWalk C,
        (keepFirstBoundedLen V N w.toList : ℝ) * tailRawWalkWeight (tunedMatrix M lam) i w) =
        kfApprox M lam N V i
  | 0, V, i => by
    simp [keepFirstBoundedLen, kfApprox]
  | N + 1, V, i => by
    let M' := tunedMatrix M lam
    have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam.le
    have hM'_two := isTwoSided_tunedMatrix htwo hT1 hlam
    have hsumm : Summable fun w : RawWalk C ↦
        (keepFirstBoundedLen V (N + 1) w.toList : ℝ) * tailRawWalkWeight M' i w :=
      summable_mul_tailRawWalkWeight_le hM'_stoch hM'_two i fun w ↦ by
        simpa [RawWalk.length_toList] using keepFirstBoundedLen_le_length V (N + 1) w.toList
    rw [tsum_rawWalk_split hsumm]
    have h0_sum : (∑ c : C,
        (keepFirstBoundedLen V (N + 1)
          (RawWalk.toList (⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ : RawWalk C)) : ℝ) *
          tailRawWalkWeight M' i ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩) =
        ∑ c ∈ Finset.univ \ V, M' (some i) (some c) * M' (some c) none := by
      have hterm : ∀ c : C,
          (keepFirstBoundedLen V (N + 1)
            (RawWalk.toList (⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ : RawWalk C)) : ℝ) *
            tailRawWalkWeight M' i ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩ =
          if c ∈ V then 0 else M' (some i) (some c) * M' (some c) none := fun c ↦ by
        rw [rawWalk_toList_funUnique, tailRawWalkWeight_funUnique]
        by_cases hc : c ∈ V <;> simp [keepFirstBoundedLen, hc]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, sum_ite_mem_sdiff V, Finset.sum_const_zero,
        zero_add]
    have h1_sum : (∑ c : C, ∑' u : RawWalk C,
        (keepFirstBoundedLen V (N + 1)
          (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C)) : ℝ) *
          tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
        (∑ u ∈ V, M' (some i) (some u) * kfApprox M lam N V u) +
          ∑ c ∈ Finset.univ \ V, M' (some i) (some c) *
            ((1 - M' (some c) none) + kfApprox M lam N (insert c V) c) := by
      have hterm : ∀ c : C, (∑' u : RawWalk C,
          (keepFirstBoundedLen V (N + 1)
            (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C)) : ℝ) *
            tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
          if c ∈ V then M' (some i) (some c) * kfApprox M lam N V c
          else M' (some i) (some c) *
            ((1 - M' (some c) none) + kfApprox M lam N (insert c V) c) := fun c ↦ by
        by_cases hc : c ∈ V
        · simp only [hc, ↓reduceIte]
          have hih := tsum_keepFirstBoundedLen_eq_kfApprox hstoch htwo hT1 hlam N V c
          have hrew : (∑' u : RawWalk C,
              (keepFirstBoundedLen V (N + 1)
                (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C)) : ℝ) *
                tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
              ∑' u : RawWalk C, M' (some i) (some c) *
                ((keepFirstBoundedLen V N u.toList : ℝ) * tailRawWalkWeight M' c u) := by
            refine tsum_congr fun u ↦ ?_
            simp only [rawWalk_toList_cons, keepFirstBoundedLen, hc, ↓reduceIte,
              tailRawWalkWeight_cons]
            ring
          rw [hrew, tsum_mul_left, hih]
        · simp only [hc, ↓reduceIte]
          have hih := tsum_keepFirstBoundedLen_eq_kfApprox hstoch htwo hT1 hlam N (insert c V) c
          have hsumm_u : Summable fun u : RawWalk C ↦
              (keepFirstBoundedLen (insert c V) N u.toList : ℝ) * tailRawWalkWeight M' c u :=
            summable_mul_tailRawWalkWeight_le hM'_stoch hM'_two c fun u ↦ by
              simpa [RawWalk.length_toList] using
                keepFirstBoundedLen_le_length (insert c V) N u.toList
          have hsumm_w := summable_tailRawWalkWeight hM'_stoch hM'_two c
          have hrew : (∑' u : RawWalk C,
              (keepFirstBoundedLen V (N + 1)
                (RawWalk.toList (⟨u.1 + 1, Fin.cons c u.2⟩ : RawWalk C)) : ℝ) *
                tailRawWalkWeight M' i ⟨u.1 + 1, Fin.cons c u.2⟩) =
              ∑' u : RawWalk C, M' (some i) (some c) *
                (tailRawWalkWeight M' c u +
                  (keepFirstBoundedLen (insert c V) N u.toList : ℝ) *
                    tailRawWalkWeight M' c u) := by
            refine tsum_congr fun u ↦ ?_
            simp only [rawWalk_toList_cons, keepFirstBoundedLen, hc, ↓reduceIte, Nat.cast_add,
              Nat.cast_one, tailRawWalkWeight_cons]
            ring
          rw [hrew, tsum_mul_left, hsumm_w.tsum_add hsumm_u,
            tsum_tailRawWalkWeight_eq_one_sub hM'_stoch hM'_two c, hih]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, sum_ite_mem_sdiff V]
    have hcombine :
        (∑ c ∈ Finset.univ \ V, M' (some i) (some c) * M' (some c) none) +
          ∑ c ∈ Finset.univ \ V, M' (some i) (some c) *
            ((1 - M' (some c) none) + kfApprox M lam N (insert c V) c) =
        ∑ c ∈ Finset.univ \ V, M' (some i) (some c) * (1 + kfApprox M lam N (insert c V) c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h0_sum, h1_sum, add_left_comm, hcombine, kfApprox, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [M', tunedMatrix_some_some_factor]; ring
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [M', tunedMatrix_some_some_factor]; ring

private lemma keepFirstAux_len_eq_tsum [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) {lam : ℝ} (hlam : 0 < lam)
    (seen : List C) (V : Finset C) (i : C) (hi : i ∈ V) (hV : ∀ y : C, y ∈ seen ↔ y ∈ V) :
    (∑' w : RawWalk C,
      ((keepFirstAux seen w.toList).length : ℝ) * tailRawWalkWeight (tunedMatrix M lam) i w) =
      kfRemLen M lam (Finset.univ \ V).card V i := by
  let M' := tunedMatrix M lam
  have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam.le
  have hM'_two := isTwoSided_tunedMatrix htwo hT1 hlam
  have hlim1 : Filter.Tendsto
      (fun N ↦ ∑' w : RawWalk C,
        (keepFirstBoundedLen V N w.toList : ℝ) * tailRawWalkWeight M' i w)
      Filter.atTop
      (nhds (∑' w : RawWalk C,
        ((keepFirstAux seen w.toList).length : ℝ) * tailRawWalkWeight M' i w)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_tailRawWalk_len hM'_stoch hM'_two i)
      (fun w ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop w.toList.length] with N hN
      rw [keepFirstBoundedLen_eq_of_le w.toList seen V N hV hN]
    · filter_upwards with N w
      have hnn : 0 ≤ (keepFirstBoundedLen V N w.toList : ℝ) * tailRawWalkWeight M' i w :=
        mul_nonneg (by positivity) (tailRawWalkWeight_nonneg hM'_stoch.1 i w)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_right ?_ (tailRawWalkWeight_nonneg hM'_stoch.1 i w)
      have hle := keepFirstBoundedLen_le_length V N w.toList
      rw [RawWalk.length_toList] at hle
      exact_mod_cast hle
  have hlim2 : Filter.Tendsto (fun N ↦ kfApprox M lam N V i) Filter.atTop
      (nhds (kfRemLen M lam (Finset.univ \ V).card V i)) :=
    kfApprox_eq_kfRemLen hstoch htwo hT1 hlam (Finset.univ \ V).card V i hi rfl
  have hlim1' : Filter.Tendsto (fun N ↦ kfApprox M lam N V i) Filter.atTop
      (nhds (∑' w : RawWalk C,
        ((keepFirstAux seen w.toList).length : ℝ) * tailRawWalkWeight M' i w)) :=
    hlim1.congr fun N ↦ tsum_keepFirstBoundedLen_eq_kfApprox hstoch htwo hT1 hlam N V i
  exact tendsto_nhds_unique hlim1' hlim2

private lemma tunedExpectedLength_keepFirst_eq [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) (hstar : M none none = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    tunedExpectedLength .keepFirst M lam =
      ∑ c : C, M none (some c) * (1 + ruleRemLen .keepFirst M lam {c} c) := by
  rw [tunedExpectedLength_def]
  split_ifs with hpos
  · let M' := tunedMatrix M lam
    have hM'_stoch := isStochasticMatrix_tunedMatrix hstoch hT1 hlam
    have hM'_two := isTwoSided_tunedMatrix htwo hT1 hpos
    have hM'_star : M' none none = 0 := by simp [M', hstar]
    have hsumm_raw := summable_ballot_mul_rawWalkWeight hM'_stoch hM'_two keepFirstWalk
    rw [distAvgLength_def]
    simp_rw [genBallotDist_keepFirst_toReal hM'_stoch hM'_two hM'_star, keepFirstBallotProb_def]
    rw [sum_ballot_fiber_len_eq hM'_stoch hM'_two keepFirstWalk, tsum_rawWalk_split hsumm_raw]
    have h0_sum : (∑ c : C,
        ((keepFirstWalk ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩).1.length : ℝ) *
          rawWalkWeight M' ⟨0, (Equiv.funUnique (Fin 1) C).symm c⟩) =
        ∑ c : C, M none (some c) * M' (some c) none := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [coe_keepFirstWalk, rawWalk_toList_funUnique, rawWalkWeight_funUnique,
        keepFirstList_def, keepFirstAux_cons, keepFirstAux_nil]
      simp [M', tunedMatrix_none]
    have h1_sum : (∑ c : C, ∑' u : RawWalk C,
        ((keepFirstWalk ⟨u.1 + 1, Fin.cons c u.2⟩).1.length : ℝ) *
          rawWalkWeight M' ⟨u.1 + 1, Fin.cons c u.2⟩) =
        ∑ c : C, M none (some c) *
          ((1 - M' (some c) none) +
            kfRemLen M lam (Finset.univ \ ({c} : Finset C)).card {c} c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hV : ∀ x : C, x ∈ [c] ↔ x ∈ ({c} : Finset C) := fun x ↦ by simp
      have hts := keepFirstAux_len_eq_tsum hstoch htwo hT1 hpos [c] {c} c
        (Finset.mem_singleton_self c) hV
      have hsumm_u : Summable fun u : RawWalk C ↦
          ((keepFirstAux [c] u.toList).length : ℝ) * tailRawWalkWeight M' c u :=
        Summable.of_nonneg_of_le
          (fun u ↦ mul_nonneg (by positivity) (tailRawWalkWeight_nonneg hM'_stoch.1 c u))
          (fun u ↦ by
            refine mul_le_mul_of_nonneg_right ?_ (tailRawWalkWeight_nonneg hM'_stoch.1 c u)
            have hle : (keepFirstAux [c] u.toList).length ≤ Fintype.card C := by
              have hnd : (keepFirstAux [c] u.toList).Nodup := by
                have hnd_full := keepFirstList_nodup (c :: u.toList)
                rw [keepFirstList_def, keepFirstAux_cons,
                  ite_eq_right_iff.mpr (fun hm ↦ absurd hm List.not_mem_nil)] at hnd_full
                exact (List.nodup_cons.mp hnd_full).2
              exact hnd.length_le_card
            exact_mod_cast hle)
          ((summable_tailRawWalkWeight hM'_stoch hM'_two c).mul_left (Fintype.card C : ℝ))
      have hsumm_w := summable_tailRawWalkWeight hM'_stoch hM'_two c
      have hrew : (∑' u : RawWalk C,
          ((keepFirstWalk ⟨u.1 + 1, Fin.cons c u.2⟩).1.length : ℝ) *
            rawWalkWeight M' ⟨u.1 + 1, Fin.cons c u.2⟩) =
          ∑' u : RawWalk C, M' none (some c) *
            (tailRawWalkWeight M' c u +
              ((keepFirstAux [c] u.toList).length : ℝ) * tailRawWalkWeight M' c u) := by
        refine tsum_congr fun u ↦ ?_
        rw [coe_keepFirstWalk, rawWalk_toList_cons, keepFirstList_def, keepFirstAux_cons,
          ite_eq_right_iff.mpr (fun hm ↦ absurd hm List.not_mem_nil), List.length_cons,
          Nat.cast_add, Nat.cast_one, rawWalkWeight_cons]
        ring
      rw [hrew, tsum_mul_left, hsumm_w.tsum_add hsumm_u,
        tsum_tailRawWalkWeight_eq_one_sub hM'_stoch hM'_two c, hts]
      simp [M', tunedMatrix_none]
    rw [h0_sum, h1_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [ruleRemLen_def]
    ring
  · have hlam0 : lam = 0 := le_antisymm (not_lt.mp hpos) hlam
    subst hlam0; rfl

/-- **Proposition `P:target_length`** (`target_ballot_length_attainable`, Section 5, L496–512):
for `R ∈ {.terminate, .keepFirst, .sarw}` and a row-stochastic two-sided transition matrix `M`
with `M none none = 0` and `M (some i) none < 1` for every `i : C`:
1. `λ ↦ tunedExpectedLength R M λ` is continuous on `[0, ∞)`,
2. `λ ↦ tunedExpectedLength R M λ` is antitone (non-increasing) on `[0, ∞)`,
3. `tunedExpectedLength R M λ → 1` as `λ → ∞`, and
4. every target length `ℓ ∈ (1, tunedExpectedLength R M 0]` is attained at some `λ ≥ 0`. -/
theorem target_ballot_length_attainable [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R = .terminate ∨ R = .keepFirst ∨ R = .sarw)
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) (hstar : M none none = 0) :
    ContinuousOn (tunedExpectedLength R M) (Set.Ici 0) ∧
    AntitoneOn (tunedExpectedLength R M) (Set.Ici 0) ∧
    Filter.Tendsto (tunedExpectedLength R M) Filter.atTop (nhds 1) ∧
    ∀ ℓ ∈ Set.Ioc 1 (tunedExpectedLength R M 0),
      ∃ lam : ℝ, 0 ≤ lam ∧ tunedExpectedLength R M lam = ℓ := by
  have hrow0 : ∑ c : C, M none (some c) = 1 := by
    have hrow := hstoch.2 none
    rw [Fintype.sum_option, hstar, zero_add] at hrow
    exact hrow
  have heq : ∀ lam : ℝ, 0 ≤ lam →
      tunedExpectedLength R M lam =
        ∑ c : C, M none (some c) * (1 + ruleRemLen R M lam {c} c) := by
    intro lam hlam
    rcases hR with rfl | rfl | rfl
    · exact tunedExpectedLength_terminate_eq hstoch htwo hT1 hstar hlam
    · exact tunedExpectedLength_keepFirst_eq hstoch htwo hT1 hstar hlam
    · exact tunedExpectedLength_sarw_eq hstoch hT1 hstar hlam
  have hrem_props : ∀ c : C,
      ContinuousOn (fun lam ↦ ruleRemLen R M lam {c} c) (Set.Ici 0) ∧
      AntitoneOn (fun lam ↦ ruleRemLen R M lam {c} c) (Set.Ici 0) ∧
      Filter.Tendsto (fun lam ↦ ruleRemLen R M lam {c} c) Filter.atTop (nhds 0) := by
    intro c
    rcases hR with rfl | rfl | rfl
    · simp only [ruleRemLen_def]
      exact ⟨continuousOn_termRemLen hstoch hT1 _ {c} c,
        antitoneOn_termRemLen hstoch hT1 _ {c} c,
        tendsto_termRemLen_atTop hstoch htwo hT1 _ {c} c⟩
    · simp only [ruleRemLen_def]
      exact ⟨continuousOn_kfRemLen hstoch htwo hT1 _ {c} c,
        antitoneOn_kfRemLen hstoch htwo hT1 _ {c} c,
        tendsto_kfRemLen_atTop hstoch htwo hT1 _ {c} c⟩
    · simp only [ruleRemLen_def]
      exact ⟨continuousOn_sarwRemLen hstoch hT1 _ {c} c,
        antitoneOn_sarwRemLen hstoch hT1 _ {c} c,
        tendsto_sarwRemLen_atTop hstoch htwo hT1 _ {c} c⟩
  let g : ℝ → ℝ := fun lam ↦ ∑ c : C, M none (some c) * (1 + ruleRemLen R M lam {c} c)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine continuousOn_finsetSum Finset.univ fun c _ ↦ continuousOn_const.mul ?_
    exact continuousOn_const.add (hrem_props c).1
  have hcont : ContinuousOn (tunedExpectedLength R M) (Set.Ici 0) :=
    hg_cont.congr fun lam hlam ↦ heq lam hlam
  have hanti : AntitoneOn (tunedExpectedLength R M) (Set.Ici 0) := by
    intro a ha b hb hab
    rw [heq a ha, heq b hb]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hstoch.1 none (some c))
    linarith [(hrem_props c).2.1 ha hb hab]
  have hlim : Filter.Tendsto (tunedExpectedLength R M) Filter.atTop (nhds 1) := by
    have hg_lim : Filter.Tendsto g Filter.atTop (nhds 1) := by
      have hterm : ∀ c : C, Filter.Tendsto
          (fun lam ↦ M none (some c) * (1 + ruleRemLen R M lam {c} c))
          Filter.atTop (nhds (M none (some c))) := fun c ↦ by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hrem_props c).2.2).const_mul
          (M none (some c))
        simpa [add_zero, mul_one] using h1
      rw [← hrow0]
      exact tendsto_finsetSum Finset.univ fun c _ ↦ hterm c
    refine hg_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact (heq lam hlam).symm
  refine ⟨hcont, hanti, hlim, fun ℓ ⟨hℓ1, hℓ0⟩ ↦ ?_⟩
  have hev : ∀ᶠ lam : ℝ in Filter.atTop, tunedExpectedLength R M lam < ℓ :=
    hlim.eventually (eventually_lt_nhds hℓ1)
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp hev
  let B : ℝ := max 0 B₀
  have hB0 : 0 ≤ B := le_max_left 0 B₀
  have hBL : tunedExpectedLength R M B < ℓ := hB₀ B (le_max_right 0 B₀)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hB0 (hcont.mono Set.Icc_subset_Ici_self) ⟨hBL.le, hℓ0⟩
  exact ⟨lam, hlam_mem.1, hlam_eq⟩

/-- For `.terminate`, a target length `ℓ > 1` is attainable iff
`ℓ ≤ tunedExpectedLength .terminate M 0` (Section 5, L514). -/
theorem terminate_target_length_iff [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hT1 : ∀ i : C, M (some i) none < 1) (hstar : M none none = 0)
    {ℓ : ℝ} (hℓ : 1 < ℓ) :
    (∃ lam : ℝ, 0 ≤ lam ∧ tunedExpectedLength .terminate M lam = ℓ) ↔
      ℓ ≤ tunedExpectedLength .terminate M 0 := by
  obtain ⟨_, hanti, _, hatt⟩ :=
    target_ballot_length_attainable (Or.inl rfl) hstoch htwo hT1 hstar
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    exact hanti le_rfl hlam hlam
  · intro hle
    exact hatt ℓ ⟨hℓ, hle⟩

/-- Predicate expressing that target ballot length `ℓ` is attainable under rule `R` and matrix `M`
(Definition, Section 5, L526–528). -/
def IsTunedTargetLength [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (ℓ : ℝ) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ tunedExpectedLength R M lam = ℓ

@[simp]
lemma isTunedTargetLength_iff [Fintype C] [DecidableEq C] [Nonempty C]
    (R : GenerationRule) (M : Matrix (Option C) (Option C) ℝ) (ℓ : ℝ) :
    IsTunedTargetLength R M ℓ ↔ ∃ lam : ℝ, 0 ≤ lam ∧ tunedExpectedLength R M lam = ℓ := by
  unfold IsTunedTargetLength; rfl

end LengthTuning

end Papers.arxiv_2610_33035

end
