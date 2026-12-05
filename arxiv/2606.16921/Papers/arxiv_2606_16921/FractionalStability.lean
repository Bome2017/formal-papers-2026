module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity

/-!
# Fractional Set-Cover Integrality Bound and Stable Fractional Matchings

This module provides self-contained proofs in Lean with standard axioms of two classical results
used in Berger and Holzman's study of the `3`-set cover integrality gap and stable edge covers
(`arXiv:2606.16921v1`):

1. **Lovász's harmonic bound** (`Hypergraph.harmonic_le_one_add_log` and
   `Hypergraph.exists_edgeCover_card_le_harmonic_mul`): for any finite hypergraph `H` of maximum
   edge size at most `k` without isolated vertices, any fractional edge cover `f` yields an
   integral edge cover of cardinality at most `H_k · ∑ e, f e`, where
   `H_k = ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i ≤ 1 + Real.log k`.
2. **Aharoni–Fleiner stable fractional matching theorem**
   (`Hypergraph.exists_stable_fractionalMatching`): for any finite hypergraph `H` with nonempty
   edges and any system of linear vertex preferences on incident edges, there exists a fractional
   matching that dominates every edge at some incident vertex, proved combinatorially via Scarf's
   lemma (lexicographic simplex pivoting, ordinal basis replacement, and the handshaking lemma).

## Main declarations

- `Hypergraph.harmonic_le_one_add_log`: upper bound `∑ i ∈ Icc 1 k, 1 / i ≤ 1 + log k`.
- `Hypergraph.exists_edgeCover_card_le_harmonic_mul`: Lovász's greedy set-cover bound.
- `Hypergraph.exists_stable_fractionalMatching`: Aharoni–Fleiner stable fractional matching theorem.

## Source correspondence

- `\label{thm:Lo1}` (`3_cover.tex`, `arXiv:2606.16921v1`):
  `Hypergraph.harmonic_le_one_add_log`, `Hypergraph.exists_edgeCover_card_le_harmonic_mul`.
- `\label{thm:AF}` (`3_cover.tex`, `arXiv:2606.16921v1`):
  `Hypergraph.exists_stable_fractionalMatching`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph

namespace Hypergraph

/-! ## Part 1: Lovász's Harmonic Integrality Gap Bound -/

section LovaszBound

/-- The `k`-th harmonic number `∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i` is bounded above by
`1 + Real.log k` for every `k : ℕ`. -/
theorem harmonic_le_one_add_log (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i) ≤ 1 + Real.log k := by
  have h := _root_.harmonic_le_one_add_log k
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  have h1 : (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i) =
      ∑ i ∈ Finset.Icc 1 k, (((i : ℚ)⁻¹ : ℚ) : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  rwa [h1]

private lemma harmonic_step_bound {a b c : ℕ} (hab : b ≤ a) (hac : a ≤ c) :
    ((a - b : ℕ) : ℝ) / (c : ℝ) + ∑ i ∈ Finset.Icc 1 b, (1 : ℝ) / i ≤
      ∑ i ∈ Finset.Icc 1 a, (1 : ℝ) / i := by
  have hdisj : Disjoint (Finset.Icc 1 b) (Finset.Icc (b + 1) a) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 b ∪ Finset.Icc (b + 1) a = Finset.Icc 1 a := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, add_comm]; gcongr
  have hcard : (Finset.Icc (b + 1) a).card = a - b := by rw [Nat.card_Icc]; omega
  calc ((a - b : ℕ) : ℝ) / (c : ℝ)
      = ((Finset.Icc (b + 1) a).card : ℝ) * ((1 : ℝ) / (c : ℝ)) := by rw [hcard, mul_one_div]
    _ = ∑ _i ∈ Finset.Icc (b + 1) a, (1 : ℝ) / (c : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Icc (b + 1) a, (1 : ℝ) / (i : ℝ) := Finset.sum_le_sum fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
          (Nat.cast_le.mpr (hi.2.trans hac))

private lemma greedy_charge_step {V : Type*} [DecidableEq V] (E : Finset (Finset V))
    (U : Finset V) (hU : ∀ v ∈ U, ∃ e ∈ E, v ∈ e) :
    ∃ (C : Finset (Finset V)) (c : V → ℝ),
      C ⊆ E ∧ (∀ v ∈ U, ∃ e ∈ C, v ∈ e) ∧ (∀ v, 0 ≤ c v) ∧ (C.card : ℝ) ≤ ∑ v ∈ U, c v ∧
      ∀ e ∈ E, ∑ v ∈ e ∩ U, c v ≤ ∑ i ∈ Finset.Icc 1 (e ∩ U).card, (1 : ℝ) / i := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    by_cases hUemp : U = ∅
    · subst hUemp
      exact ⟨∅, fun _ ↦ 0, Finset.empty_subset _, by simp, fun _ ↦ le_rfl, by simp, by simp⟩
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hUemp
      obtain ⟨e₀, he₀E, hv₀e₀⟩ := hU v₀ hv₀
      obtain ⟨e_max, he_maxE, hmax⟩ := E.exists_max_image (fun e ↦ (e ∩ U).card) ⟨e₀, he₀E⟩
      have hpos_nat : 0 < (e_max ∩ U).card := lt_of_lt_of_le
        (Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀e₀, hv₀⟩⟩) (hmax e₀ he₀E)
      set S := e_max ∩ U; set U' := U \ S
      have hSsub : S ⊆ U := Finset.inter_subset_right
      have hU'lt : U'.card < m := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq; obtain ⟨x, hxS⟩ := Finset.card_pos.mp hpos_nat
        exact (Finset.mem_sdiff.mp (heq ▸ hSsub hxS)).2 hxS
      obtain ⟨C', c', hC'sub, hC'cov, hc'nn, hC'card, hc'bound⟩ :=
        ih U'.card hU'lt U' (fun v hv ↦ hU v (Finset.mem_sdiff.mp hv).1) rfl
      refine ⟨insert e_max C', fun v ↦ if v ∈ S then (1 : ℝ) / S.card else c' v,
        Finset.insert_subset he_maxE hC'sub, ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hvS : v ∈ S
        · exact ⟨e_max, Finset.mem_insert_self _ _, (Finset.mem_inter.mp hvS).1⟩
        · obtain ⟨e, heC', hve⟩ := hC'cov v (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)
          exact ⟨e, Finset.mem_insert_of_mem heC', hve⟩
      · intro v; dsimp only; split_ifs <;> [positivity; exact hc'nn v]
      · have hsum : ∑ v ∈ U, (if v ∈ S then (1 : ℝ) / S.card else c' v) =
            1 + ∑ v ∈ U', c' v := by
          rw [← Finset.union_sdiff_of_subset hSsub, Finset.sum_union Finset.disjoint_sdiff]
          congr 1
          · rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
              Finset.sum_const, nsmul_eq_mul, mul_one_div,
              div_self (Nat.cast_ne_zero.mpr hpos_nat.ne')]
          · exact Finset.sum_congr rfl fun v hv ↦
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_sdiff.mp hv).2)
        have hle : (insert e_max C').card ≤ C'.card + 1 := Finset.card_insert_le e_max C'
        have hcard_le : ((insert e_max C').card : ℝ) ≤ 1 + (C'.card : ℝ) :=
          by exact_mod_cast (by omega : (insert e_max C').card ≤ 1 + C'.card)
        rw [hsum]; linarith
      · intro e heE
        have hdisj : Disjoint (e ∩ S) (e ∩ U') :=
          Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
        have hunion : (e ∩ S) ∪ (e ∩ U') = e ∩ U := by
          rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hSsub]
        have hsum_e : ∑ v ∈ e ∩ U, (if v ∈ S then (1 : ℝ) / S.card else c' v) =
            ((e ∩ S).card : ℝ) / (S.card : ℝ) + ∑ v ∈ e ∩ U', c' v := by
          rw [← hunion, Finset.sum_union hdisj]; congr 1
          · rw [Finset.sum_congr rfl fun v hv ↦
                ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_inter.mp hv).2 h),
              Finset.sum_const, nsmul_eq_mul, mul_one_div]
          · exact Finset.sum_congr rfl fun v hv ↦ ite_eq_right_iff.mpr
              (fun h ↦ absurd h (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2)
        have hcard_split : (e ∩ U).card = (e ∩ S).card + (e ∩ U').card := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        have hcard_eq : (e ∩ S).card = (e ∩ U).card - (e ∩ U').card := by omega
        have hle_a : (e ∩ U').card ≤ (e ∩ U).card := by omega
        rw [hsum_e, hcard_eq]
        linarith [hc'bound e heE, harmonic_step_bound hle_a (hmax e heE)]

/-- Lovász's harmonic integrality gap bound for hypergraph edge covers: if `H` is a finite
hypergraph with no isolated vertices and maximum edge size at most `k`, then for every fractional
edge cover `f` of `H`, there exists an integral edge cover `C ⊆ E(H)` whose cardinality is at most
`H_k · ∑ e ∈ E(H), f e`, where `H_k = ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i`. -/
theorem exists_edgeCover_card_le_harmonic_mul {V : Type*} [Finite V] (H : Hypergraph V)
    (hcov : ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e)
    (k : ℕ) (hrank : ∀ e ∈ E(H), e.ncard ≤ k)
    (f : Set V → ℝ) (hf_nn : ∀ e ∈ E(H), 0 ≤ f e)
    (hf_cov : ∀ v ∈ V(H),
      1 ≤ ∑ e ∈ @Finset.filter (Set V) (v ∈ ·) (Classical.decPred _)
        (Set.toFinite E(H)).toFinset, f e) :
    ∃ C : Finset (Set V),
      (C : Set (Set V)) ⊆ E(H) ∧ V(H) ⊆ ⋃₀ (C : Set (Set V)) ∧
      (C.card : ℝ) ≤ (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i) *
        ∑ e ∈ (Set.toFinite E(H)).toFinset, f e := by
  classical
  let U : Finset V := (Set.toFinite V(H)).toFinset
  let E_set : Finset (Set V) := (Set.toFinite E(H)).toFinset
  let toFin : Set V → Finset V := fun e ↦ (Set.toFinite e).toFinset
  let E : Finset (Finset V) := E_set.image toFin
  have hU_mem : ∀ v, v ∈ U ↔ v ∈ V(H) := fun _ ↦ Set.Finite.mem_toFinset _
  have hE_set_mem : ∀ e, e ∈ E_set ↔ e ∈ E(H) := fun _ ↦ Set.Finite.mem_toFinset _
  have htoFin_mem : ∀ (e : Set V) (v : V), v ∈ toFin e ↔ v ∈ e :=
    fun _ _ ↦ Set.Finite.mem_toFinset _
  have htoFin_coe : ∀ e : Set V, (toFin e : Set V) = e := fun _ ↦ Set.Finite.coe_toFinset _
  have hUcov : ∀ v ∈ U, ∃ e ∈ E, v ∈ e := fun v hv ↦ by
    obtain ⟨e, heE, hve⟩ := hcov v ((hU_mem v).mp hv)
    exact ⟨toFin e, Finset.mem_image.mpr ⟨e, (hE_set_mem e).mpr heE, rfl⟩,
      (htoFin_mem e v).mpr hve⟩
  obtain ⟨C_fin, c, hC_sub, hC_cov, hc_nn, hC_card, hc_bound⟩ := greedy_charge_step E U hUcov
  let C : Finset (Set V) := C_fin.image (fun s : Finset V ↦ (s : Set V))
  refine ⟨C, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨e', he'E, rfl⟩ := Finset.mem_image.mp (hC_sub hsC)
    rw [htoFin_coe]; exact (hE_set_mem e').mp he'E
  · intro v hv
    obtain ⟨s, hsC, hvs⟩ := hC_cov v ((hU_mem v).mpr hv)
    exact Set.mem_sUnion.mpr
      ⟨(s : Set V), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsC), hvs⟩
  · have hC_card_eq : C.card = C_fin.card :=
      Finset.card_image_of_injective _ Finset.coe_injective
    have hstep2 : ∑ v ∈ U, c v ≤ ∑ v ∈ U, (∑ e ∈ E_set.filter (v ∈ ·), f e) * c v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hfilt_eq : E_set.filter (v ∈ ·) =
          @Finset.filter (Set V) (v ∈ ·) (Classical.decPred _)
            (Set.toFinite E(H)).toFinset := by
        ext e; simp only [@Finset.mem_filter _ _ (Classical.decPred _), hE_set_mem,
          Set.Finite.mem_toFinset]
      have h1 : 1 ≤ ∑ e ∈ E_set.filter (v ∈ ·), f e := by
        rw [hfilt_eq]; exact hf_cov v ((hU_mem v).mp hv)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (hc_nn v)
    have hstep3 : ∑ v ∈ U, (∑ e ∈ E_set.filter (v ∈ ·), f e) * c v =
        ∑ e ∈ E_set, f e * ∑ v ∈ toFin e ∩ U, c v := by
      calc ∑ v ∈ U, (∑ e ∈ E_set.filter (v ∈ ·), f e) * c v
          = ∑ v ∈ U, ∑ e ∈ E_set, if v ∈ e then f e * c v else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ e ∈ E_set, ∑ v ∈ U, if v ∈ e then f e * c v else 0 := Finset.sum_comm
        _ = ∑ e ∈ E_set, f e * ∑ v ∈ toFin e ∩ U, c v :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext v
              simp only [Finset.mem_filter, Finset.mem_inter, htoFin_mem, and_comm]
    have hstep4 : ∑ e ∈ E_set, f e * ∑ v ∈ toFin e ∩ U, c v ≤
        ∑ e ∈ E_set, f e * (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have heE : e ∈ E(H) := (hE_set_mem e).mp he
      refine mul_le_mul_of_nonneg_left ?_ (hf_nn e heE)
      have hcard_le : (toFin e ∩ U).card ≤ k := by
        have h1 : (toFin e ∩ U).card ≤ (toFin e).card :=
          Finset.card_le_card Finset.inter_subset_left
        have h2 : (toFin e).card = e.ncard := by
          rw [← Set.ncard_coe_finset (toFin e), htoFin_coe]
        exact h1.trans (h2 ▸ hrank e heE)
      exact (hc_bound (toFin e) (Finset.mem_image.mpr ⟨e, he, rfl⟩)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hcard_le) fun _ _ _ ↦ by positivity)
    calc (C.card : ℝ) ≤ ∑ v ∈ U, c v := hC_card_eq ▸ hC_card
      _ ≤ ∑ v ∈ U, (∑ e ∈ E_set.filter (v ∈ ·), f e) * c v := hstep2
      _ = ∑ e ∈ E_set, f e * ∑ v ∈ toFin e ∩ U, c v := hstep3
      _ ≤ ∑ e ∈ E_set, f e * (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i) := hstep4
      _ = (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i) * ∑ e ∈ E_set, f e := by
          rw [← Finset.sum_mul, mul_comm]

end LovaszBound

/-! ## Part 2: Scarf's Lemma and the Aharoni–Fleiner Stable Fractional Matching Theorem -/

section ScarfAndAharoniFleiner

section ScarfEngine

variable {n m : ℕ}

private abbrev ScarfCol (n m : ℕ) := Fin n ⊕ Fin m

private def LexPos (r : Fin (n + 1) → ℝ) : Prop :=
  ∃ k : Fin (n + 1), (∀ l < k, r l = 0) ∧ 0 < r k

private def LexLt (r₁ r₂ : Fin (n + 1) → ℝ) : Prop :=
  LexPos (fun k ↦ r₂ k - r₁ k)

private lemma lexPos_head_nonneg {r : Fin (n + 1) → ℝ} (hr : LexPos r) : 0 ≤ r 0 := by
  obtain ⟨k, hzero, hpos⟩ := hr
  by_cases hk : k = 0
  · exact hk ▸ hpos.le
  · exact (hzero 0 (Fin.pos_iff_ne_zero.mpr hk)).ge

private lemma lexPos_ne_zero {r : Fin (n + 1) → ℝ} (hr : LexPos r) : r ≠ 0 := by
  obtain ⟨k, _, hpos⟩ := hr; intro h; have hk : r k = 0 := congrFun h k; linarith

private lemma lexPos_smul {r : Fin (n + 1) → ℝ} {c : ℝ} (hc : 0 < c) (hr : LexPos r) :
    LexPos (fun k ↦ c * r k) :=
  let ⟨k, hzero, hpos⟩ := hr; ⟨k, fun l hl ↦ by simp [hzero l hl], mul_pos hc hpos⟩

private lemma lexPos_add {r₁ r₂ : Fin (n + 1) → ℝ} (h₁ : LexPos r₁) (h₂ : LexPos r₂) :
    LexPos (fun k ↦ r₁ k + r₂ k) := by
  obtain ⟨k₁, hz₁, hp₁⟩ := h₁; obtain ⟨k₂, hz₂, hp₂⟩ := h₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun l hl ↦ by simp [hz₁ l hl, hz₂ l (hl.trans hlt)], ?_⟩
    dsimp only; rw [hz₂ k₁ hlt, add_zero]; exact hp₁
  · exact ⟨k₁, fun l hl ↦ by simp [hz₁ l hl, hz₂ l hl], add_pos hp₁ hp₂⟩
  · refine ⟨k₂, fun l hl ↦ by simp [hz₁ l (hl.trans hgt), hz₂ l hl], ?_⟩
    dsimp only; rw [hz₁ k₂ hgt, zero_add]; exact hp₂

private lemma lexPos_not_neg {r : Fin (n + 1) → ℝ} (hr : LexPos r) :
    ¬ LexPos (fun k ↦ -r k) := fun hneg ↦ lexPos_ne_zero (lexPos_add hr hneg) (by ext k; simp)

private lemma lexLt_irrefl (r : Fin (n + 1) → ℝ) : ¬ LexLt r r :=
  fun h ↦ lexPos_ne_zero h (by ext k; simp)

private lemma lexLt_trans {r₁ r₂ r₃ : Fin (n + 1) → ℝ} (h₁₂ : LexLt r₁ r₂)
    (h₂₃ : LexLt r₂ r₃) : LexLt r₁ r₃ := by
  have hsum := lexPos_add h₁₂ h₂₃
  have heq : (fun k ↦ (r₂ k - r₁ k) + (r₃ k - r₂ k)) = fun k ↦ r₃ k - r₁ k := by ext k; ring
  rwa [heq] at hsum

private lemma lexLt_trichotomy (r₁ r₂ : Fin (n + 1) → ℝ) :
    LexLt r₁ r₂ ∨ r₁ = r₂ ∨ LexLt r₂ r₁ := by
  classical
  by_cases heq : r₁ = r₂
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ k, r₁ k ≠ r₂ k := by by_contra hall; push Not at hall; exact heq (funext hall)
    let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ r₁ k ≠ r₂ k)
    have hSne : S.Nonempty := let ⟨k, hk⟩ := hne; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ := S.min' hSne
    have hk₀_ne : r₁ k₀ ≠ r₂ k₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt_zero : ∀ l < k₀, r₁ l = r₂ l := fun l hl ↦ by
      by_contra hneq
      exact (Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hneq⟩)).not_gt hl
    rcases lt_or_gt_of_ne hk₀_ne with hlt | hgt
    · exact Or.inl ⟨k₀, fun l hl ↦ sub_eq_zero.mpr (hlt_zero l hl).symm, sub_pos.mpr hlt⟩
    · exact Or.inr (Or.inr ⟨k₀, fun l hl ↦ sub_eq_zero.mpr (hlt_zero l hl), sub_pos.mpr hgt⟩)

private def scarfTarget (n : ℕ) (i : Fin n) (k : Fin (n + 1)) : ℝ :=
  if k = 0 then 1 else if i.succ = k then 1 else 0

private def IsLexFeasible (A : Fin n → ScarfCol n m → ℝ) (B : Finset (ScarfCol n m)) : Prop :=
  B.card = n ∧ ∃ X : B → Fin (n + 1) → ℝ, (∀ j : B, LexPos (X j)) ∧
    ∀ (i : Fin n) (k : Fin (n + 1)), ∑ j : B, A i j.1 * X j k = scarfTarget n i k

private lemma lexFeasible_matrix_inv {A : Fin n → ScarfCol n m → ℝ} {B : Finset (ScarfCol n m)}
    (hB : B.card = n) {X : B → Fin (n + 1) → ℝ}
    (hX : ∀ (i : Fin n) (k : Fin (n + 1)), ∑ j : B, A i j.1 * X j k = scarfTarget n i k) :
    (∀ (j₁ j₂ : B), ∑ i : Fin n, X j₁ i.succ * A i j₂.1 = if j₁ = j₂ then 1 else 0) ∧
    (∀ (X' : B → Fin (n + 1) → ℝ),
      (∀ i k, ∑ j : B, A i j.1 * X' j k = scarfTarget n i k) → X' = X) := by
  classical
  let e : B ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l ↦ A i (e.symm l).1
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l i ↦ X (e.symm l) i.succ
  have hMY : M * Y = 1 := by
    ext i₁ i₂; simp only [Matrix.mul_apply, Matrix.of_apply, M, Y, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun j : B ↦ A i₁ j.1 * X j i₂.succ), hX i₁ i₂.succ]
    simp only [scarfTarget, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
  have hYM : Y * M = 1 := _root_.mul_eq_one_comm.mp hMY
  have hleft : ∀ (j₁ j₂ : B), ∑ i : Fin n, X j₁ i.succ * A i j₂.1 = if j₁ = j₂ then 1 else 0 :=
    fun j₁ j₂ ↦ by
      simpa only [Matrix.mul_apply, Matrix.of_apply, M, Y, Equiv.symm_apply_apply,
        Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using congrFun (congrFun hYM (e j₁)) (e j₂)
  refine ⟨hleft, fun X' hX' ↦ funext fun j ↦ funext fun k ↦ ?_⟩
  have hcollapse : ∀ (Z : B → Fin (n + 1) → ℝ),
      ∑ i : Fin n, X j i.succ * ∑ j' : B, A i j'.1 * Z j' k = Z j k := fun Z ↦ by
    calc ∑ i : Fin n, X j i.succ * ∑ j' : B, A i j'.1 * Z j' k
        = ∑ i : Fin n, ∑ j' : B, (X j i.succ * A i j'.1) * Z j' k :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j' : B, (∑ i : Fin n, X j i.succ * A i j'.1) * Z j' k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
      _ = ∑ j' : B, (if j = j' then 1 else 0) * Z j' k :=
          Finset.sum_congr rfl fun j' _ ↦ by rw [hleft j j']
      _ = Z j k := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ i : Fin n, X j i.succ * ∑ j' : B, A i j'.1 * X' j' k =
      ∑ i : Fin n, X j i.succ * ∑ j' : B, A i j'.1 * X j' k :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hX' i k, hX i k]
  rwa [hcollapse X', hcollapse X] at h1

private lemma lexFeasible_rows_not_prop {A : Fin n → ScarfCol n m → ℝ}
    {B : Finset (ScarfCol n m)} (hB : B.card = n) {X : B → Fin (n + 1) → ℝ}
    (hX : ∀ (i : Fin n) (k : Fin (n + 1)), ∑ j : B, A i j.1 * X j k = scarfTarget n i k)
    {j₁ j₂ : B} (hne : j₁ ≠ j₂) (c : ℝ) :
    (fun k ↦ X j₁ k) ≠ fun k ↦ c * X j₂ k := by
  intro heq
  have hleft := (lexFeasible_matrix_inv hB hX).1
  have h1 := hleft j₁ j₁; have h2 := hleft j₂ j₁
  simp only [↓reduceIte, hne.symm] at h1 h2
  have hsum : ∑ i : Fin n, X j₁ i.succ * A i j₁.1 =
      c * ∑ i : Fin n, X j₂ i.succ * A i j₁.1 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun heq i.succ]; ring
  rw [h1, h2, mul_zero] at hsum; norm_num at hsum

private lemma exists_lexLt_min_ratio {A : Fin n → ScarfCol n m → ℝ} {B : Finset (ScarfCol n m)}
    (hBcard : B.card = n) {X : B → Fin (n + 1) → ℝ}
    (hXeq : ∀ (i : Fin n) (k : Fin (n + 1)), ∑ j : B, A i j.1 * X j k = scarfTarget n i k)
    (u : B → ℝ) (P : Finset B) (hP_pos : ∀ j ∈ P, 0 < u j) (hPne : P.Nonempty) :
    ∃ jstar ∈ P, ∀ j ∈ P, j ≠ jstar →
      LexLt (fun k ↦ (u jstar)⁻¹ * X jstar k) (fun k ↦ (u j)⁻¹ * X j k) := by
  classical
  let ratio : B → Fin (n + 1) → ℝ := fun j k ↦ (u j)⁻¹ * X j k
  have hratio_ne : ∀ {j₁ j₂ : B}, j₁ ∈ P → j₂ ∈ P → j₁ ≠ j₂ → ratio j₁ ≠ ratio j₂ := by
    intro j₁ j₂ hj₁ _ hne hEq
    refine lexFeasible_rows_not_prop hBcard hXeq hne (u j₁ * (u j₂)⁻¹) (funext fun k ↦ ?_)
    have hk : (u j₁)⁻¹ * X j₁ k = (u j₂)⁻¹ * X j₂ k := congrFun hEq k
    calc X j₁ k = u j₁ * ((u j₁)⁻¹ * X j₁ k) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hP_pos j₁ hj₁).ne', one_mul]
      _ = (u j₁ * (u j₂)⁻¹) * X j₂ k := by rw [hk, mul_assoc]
  have haux : ∀ S : Finset B, S ⊆ P → S.Nonempty →
      ∃ js ∈ S, ∀ j ∈ S, j ≠ js → LexLt (ratio js) (ratio j) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hsub _
      by_cases hs : s.Nonempty
      · have hs_sub : s ⊆ P := (Finset.subset_insert a s).trans hsub
        obtain ⟨js, hjs_s, hjs_min⟩ := ih hs_sub hs
        have hne_a : a ≠ js := fun h ↦ ha (h ▸ hjs_s)
        rcases lexLt_trichotomy (ratio a) (ratio js) with hlt | heq | hgt
        · refine ⟨a, Finset.mem_insert_self a s, fun j hj hjne ↦ ?_⟩
          by_cases hjjs : j = js
          · exact hjjs ▸ hlt
          · exact lexLt_trans hlt (hjs_min j (Finset.mem_of_mem_insert_of_ne hj hjne) hjjs)
        · exact absurd heq (hratio_ne (hsub (Finset.mem_insert_self a s)) (hs_sub hjs_s) hne_a)
        · refine ⟨js, Finset.mem_insert_of_mem hjs_s, fun j hj hjne ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs_mem
          · exact hgt
          · exact hjs_min j hjs_mem hjne
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨a, Finset.mem_singleton_self a,
          fun j hj hne ↦ absurd (Finset.mem_singleton.mp hj) hne⟩
  exact haux P (Finset.Subset.refl P) hPne

private lemma isLexFeasible_pivot_of_min_ratio {A : Fin n → ScarfCol n m → ℝ}
    {B : Finset (ScarfCol n m)} (hBcard : B.card = n) {X : B → Fin (n + 1) → ℝ}
    (hXpos : ∀ j : B, LexPos (X j))
    (hXeq : ∀ (i : Fin n) (k : Fin (n + 1)), ∑ j : B, A i j.1 * X j k = scarfTarget n i k)
    {c : ScarfCol n m} (hc : c ∉ B) (u : B → ℝ)
    (hu_eq : ∀ i : Fin n, ∑ j : B, A i j.1 * u j = A i c)
    (jstar : B) (hu_jstar : 0 < u jstar)
    (hjstar_min : ∀ j : B, 0 < u j → j ≠ jstar →
      LexLt (fun k ↦ (u jstar)⁻¹ * X jstar k) (fun k ↦ (u j)⁻¹ * X j k)) :
    IsLexFeasible A (insert c (B.erase jstar.1)) := by
  classical
  let b := jstar.1; have hb : b ∈ B := jstar.2
  let B' : Finset (ScarfCol n m) := insert c (B.erase b)
  have hc_not_erase : c ∉ B.erase b := fun h ↦ hc (Finset.mem_of_mem_erase h)
  have hB'card : B'.card = n := by
    rw [Finset.card_insert_of_notMem hc_not_erase, Finset.card_erase_add_one hb, hBcard]
  let rstar : Fin (n + 1) → ℝ := fun k ↦ (u jstar)⁻¹ * X jstar k
  have hrstar_pos : LexPos rstar := lexPos_smul (inv_pos.mpr hu_jstar) (hXpos jstar)
  let xVal : ScarfCol n m → Fin (n + 1) → ℝ := fun col k ↦ if h : col ∈ B then X ⟨col, h⟩ k else 0
  let uVal : ScarfCol n m → ℝ := fun col ↦ if h : col ∈ B then u ⟨col, h⟩ else 0
  let x'Val : ScarfCol n m → Fin (n + 1) → ℝ :=
    fun col k ↦ if col = c then rstar k else xVal col k - uVal col * rstar k
  refine ⟨hB'card, fun j' k ↦ x'Val j'.1 k, ?_, ?_⟩
  · intro j'; dsimp only
    by_cases hjc : j'.1 = c
    · have heq : (fun k ↦ x'Val j'.1 k) = rstar := funext fun k ↦ by simp [x'Val, hjc]
      exact heq ▸ hrstar_pos
    · obtain ⟨hjne_b, hj_B⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_insert_of_ne j'.2 hjc)
      let jb : B := ⟨j'.1, hj_B⟩
      have hjb_ne : jb ≠ jstar := fun h ↦ hjne_b (congrArg Subtype.val h)
      have heq : (fun k ↦ x'Val j'.1 k) = fun k ↦ X jb k - u jb * rstar k :=
        funext fun k ↦ by simp [x'Val, hjc, xVal, uVal, hj_B, jb]
      rw [heq]
      rcases lt_trichotomy (u jb) 0 with hneg | hzero | hpos
      · have hsum := lexPos_add (hXpos jb) (lexPos_smul (neg_pos.mpr hneg) hrstar_pos)
        have hrew : (fun k ↦ X jb k + -u jb * rstar k) = fun k ↦ X jb k - u jb * rstar k := by
          ext k; ring
        rwa [hrew] at hsum
      · have hrew : (fun k ↦ X jb k - u jb * rstar k) = X jb := by ext k; simp [hzero]
        rw [hrew]; exact hXpos jb
      · have hscaled := lexPos_smul hpos (hjstar_min jb hpos hjb_ne)
        have hrew : (fun k ↦ u jb * ((u jb)⁻¹ * X jb k - rstar k)) =
            fun k ↦ X jb k - u jb * rstar k := funext fun k ↦ by
          calc u jb * ((u jb)⁻¹ * X jb k - rstar k)
              = (u jb * (u jb)⁻¹) * X jb k - u jb * rstar k := by ring
            _ = X jb k - u jb * rstar k := by rw [mul_inv_cancel₀ hpos.ne', one_mul]
        rwa [hrew] at hscaled
  · intro i k
    rw [Finset.sum_coe_sort B' (fun col ↦ A i col * x'Val col k), Finset.sum_insert hc_not_erase]
    have hc_term : A i c * x'Val c k = A i c * rstar k := by simp [x'Val]
    have herase_eq : ∑ col ∈ B.erase b, A i col * x'Val col k =
        ∑ col ∈ B.erase b, A i col * (xVal col k - uVal col * rstar k) :=
      Finset.sum_congr rfl fun col hcol ↦ by
        simp [x'Val, show col ≠ c from fun h ↦ hc (h ▸ Finset.mem_of_mem_erase hcol)]
    have hb_zero : A i b * (xVal b k - uVal b * rstar k) = 0 := by
      have hdiff : xVal b k - uVal b * rstar k = 0 := by
        simp only [xVal, uVal, hb, ↓reduceDIte, b, Subtype.coe_eta, rstar]
        rw [← mul_assoc, mul_inv_cancel₀ hu_jstar.ne', one_mul, sub_self]
      rw [hdiff, mul_zero]
    have hfull_sum : ∑ col ∈ B, A i col * (xVal col k - uVal col * rstar k) =
        scarfTarget n i k - A i c * rstar k := by
      calc ∑ col ∈ B, A i col * (xVal col k - uVal col * rstar k)
          = (∑ col ∈ B, A i col * xVal col k) - (∑ col ∈ B, A i col * uVal col) * rstar k := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ j : B, A i j.1 * X j k) - (∑ j : B, A i j.1 * u j) * rstar k := by
            congr 1
            · rw [← Finset.sum_coe_sort B]; exact Finset.sum_congr rfl fun j _ ↦ by simp [xVal, j.2]
            · congr 1; rw [← Finset.sum_coe_sort B]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [uVal, j.2]
        _ = scarfTarget n i k - A i c * rstar k := by rw [hXeq i k, hu_eq i]
    have hsplit := Finset.add_sum_erase B
      (fun col ↦ A i col * (xVal col k - uVal col * rstar k)) hb
    rw [hc_term, herase_eq]; linarith

-- Cardinal Pivot Lemma: entering column `c ∉ B` uniquely determines leaving column `b ∈ B`.
private lemma cardinal_pivot {A : Fin n → ScarfCol n m → ℝ}
    (hAnn : ∀ i col, 0 ≤ A i col) (hApos : ∀ col, ∃ i, 0 < A i col)
    {B : Finset (ScarfCol n m)} (hB : IsLexFeasible A B) {c : ScarfCol n m} (hc : c ∉ B) :
    ∃! b : ScarfCol n m, b ∈ B ∧ IsLexFeasible A (insert c (B.erase b)) := by
  classical
  obtain ⟨hBcard, X, hXpos, hXeq⟩ := hB
  let u : B → ℝ := fun j ↦ ∑ i : Fin n, X j i.succ * A i c
  have hu_eq : ∀ i : Fin n, ∑ j : B, A i j.1 * u j = A i c := fun i ↦ by
    calc ∑ j : B, A i j.1 * u j
        = ∑ j : B, ∑ i' : Fin n, A i j.1 * X j i'.succ * A i' c :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i' : Fin n, (∑ j : B, A i j.1 * X j i'.succ) * A i' c := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
      _ = ∑ i' : Fin n, (if i = i' then 1 else 0) * A i' c :=
          Finset.sum_congr rfl fun i' _ ↦ by
            rw [hXeq i i'.succ]; simp only [scarfTarget, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      _ = A i c := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hu_pos_exists : ∃ j : B, 0 < u j := by
    obtain ⟨i₀, hi₀⟩ := hApos c; by_contra hall; push Not at hall
    have hle : ∑ j : B, A i₀ j.1 * u j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hAnn i₀ j.1) (hall j)
    linarith [hu_eq i₀]
  let P : Finset B := Finset.univ.filter (fun j : B ↦ 0 < u j)
  have hP_pos : ∀ j ∈ P, 0 < u j := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hPne : P.Nonempty :=
    let ⟨j₀, hj₀⟩ := hu_pos_exists; ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  obtain ⟨jstar, hjstar_P, hjstar_min⟩ := exists_lexLt_min_ratio hBcard hXeq u P hP_pos hPne
  have hu_jstar : 0 < u jstar := hP_pos jstar hjstar_P
  have hjstar_min' : ∀ j : B, 0 < u j → j ≠ jstar →
      LexLt (fun k ↦ (u jstar)⁻¹ * X jstar k) (fun k ↦ (u j)⁻¹ * X j k) :=
    fun j hj hne ↦ hjstar_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hne
  refine ⟨jstar.1, ⟨jstar.2,
    isLexFeasible_pivot_of_min_ratio hBcard hXpos hXeq hc u hu_eq jstar hu_jstar hjstar_min'⟩, ?_⟩
  rintro b₂ ⟨hb₂, _, X₂, hX₂pos, hX₂eq⟩
  let B₂ : Finset (ScarfCol n m) := insert c (B.erase b₂)
  have hc_in_B₂ : c ∈ B₂ := Finset.mem_insert_self c _
  let c₂ : B₂ := ⟨c, hc_in_B₂⟩
  let x₂Val : ScarfCol n m → Fin (n + 1) → ℝ :=
    fun col k ↦ if h : col ∈ B₂ then X₂ ⟨col, h⟩ k else 0
  have hb₂_not_B₂ : b₂ ∉ B₂ := by
    simp only [B₂, Finset.mem_insert, Finset.mem_erase]
    rintro (rfl | ⟨hne, _⟩) <;> [exact hc hb₂; exact hne rfl]
  let Z : B → Fin (n + 1) → ℝ := fun j k ↦ x₂Val j.1 k + u j * X₂ c₂ k
  have hZeq : ∀ i k, ∑ j : B, A i j.1 * Z j k = scarfTarget n i k := fun i k ↦ by
    have hsplit : ∑ j : B, A i j.1 * Z j k =
        (∑ col ∈ B, A i col * x₂Val col k) + (∑ j : B, A i j.1 * u j) * X₂ c₂ k := by
      calc ∑ j : B, A i j.1 * Z j k
          = (∑ j : B, A i j.1 * x₂Val j.1 k) + ∑ j : B, A i j.1 * (u j * X₂ c₂ k) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Z]; ring
        _ = (∑ col ∈ B, A i col * x₂Val col k) + (∑ j : B, A i j.1 * u j) * X₂ c₂ k := by
            congr 1
            · exact Finset.sum_coe_sort B (fun col ↦ A i col * x₂Val col k)
            · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have herase : ∑ col ∈ B, A i col * x₂Val col k =
        ∑ col ∈ B.erase b₂, A i col * x₂Val col k := by
      have h := (Finset.add_sum_erase B (fun col ↦ A i col * x₂Val col k) hb₂).symm
      have hz0 : A i b₂ * x₂Val b₂ k = 0 := by simp [x₂Val, hb₂_not_B₂]
      linarith
    have hc_not_erase₂ : c ∉ B.erase b₂ := fun h ↦ hc (Finset.mem_of_mem_erase h)
    have hc_val : A i c * X₂ c₂ k = A i c * x₂Val c k := by simp [x₂Val, hc_in_B₂, c₂]
    have hins : A i c * x₂Val c k + ∑ col ∈ B.erase b₂, A i col * x₂Val col k =
        ∑ col ∈ B₂, A i col * x₂Val col k :=
      (Finset.sum_insert (f := fun col ↦ A i col * x₂Val col k) hc_not_erase₂).symm
    have hB₂_eq : (∑ col ∈ B₂, A i col * x₂Val col k) = ∑ j' : B₂, A i j'.1 * X₂ j' k := by
      rw [← Finset.sum_coe_sort B₂]; exact Finset.sum_congr rfl fun j' _ ↦ by simp [x₂Val, j'.2]
    rw [hsplit, herase, hu_eq i, hc_val, add_comm, hins, hB₂_eq, hX₂eq i k]
  have hZX : Z = X := (lexFeasible_matrix_inv hBcard hXeq).2 Z hZeq
  let jb₂ : B := ⟨b₂, hb₂⟩
  have hjb₂_row : ∀ k, u jb₂ * X₂ c₂ k = X jb₂ k := fun k ↦ by
    simpa [Z, jb₂, x₂Val, hb₂_not_B₂] using congrFun (congrFun hZX jb₂) k
  have hu_jb₂ : 0 < u jb₂ := by
    rcases lt_trichotomy (u jb₂) 0 with hneg | hzero | hpos
    · exfalso
      have hnegX : (fun k ↦ -X jb₂ k) = fun k ↦ (-u jb₂) * X₂ c₂ k :=
        funext fun k ↦ by rw [← hjb₂_row k]; ring
      exact lexPos_not_neg (hXpos jb₂) (hnegX ▸ lexPos_smul (neg_pos.mpr hneg) (hX₂pos c₂))
    · exfalso
      exact lexPos_ne_zero (hXpos jb₂) (funext fun k ↦ by rw [← hjb₂_row k, hzero, zero_mul]; rfl)
    · exact hpos
  have hc₂_eq : ∀ k, X₂ c₂ k = (u jb₂)⁻¹ * X jb₂ k := fun k ↦ by
    rw [← hjb₂_row k, ← mul_assoc, inv_mul_cancel₀ hu_jb₂.ne', one_mul]
  by_contra hne_b
  have hjb₂_ne : jb₂ ≠ jstar := fun h ↦ hne_b (congrArg Subtype.val h)
  have hjstar_B₂ : jstar.1 ∈ B₂ :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne_b, jstar.2⟩)
  let jstar₂ : B₂ := ⟨jstar.1, hjstar_B₂⟩
  have hdiff : (fun k ↦ (u jstar)⁻¹ * X jstar k - (u jb₂)⁻¹ * X jb₂ k) =
      fun k ↦ (u jstar)⁻¹ * X₂ jstar₂ k := funext fun k ↦ by
    have hk := congrFun (congrFun hZX jstar) k; dsimp only [Z] at hk
    have hx₂ : x₂Val jstar.1 k = X₂ jstar₂ k := by simp [x₂Val, hjstar_B₂, jstar₂]
    rw [hx₂, hc₂_eq k] at hk
    calc (u jstar)⁻¹ * X jstar k - (u jb₂)⁻¹ * X jb₂ k
        = (u jstar)⁻¹ * (X₂ jstar₂ k + u jstar * ((u jb₂)⁻¹ * X jb₂ k)) -
            (u jb₂)⁻¹ * X jb₂ k := by rw [← hk]
      _ = (u jstar)⁻¹ * X₂ jstar₂ k +
            ((u jstar)⁻¹ * u jstar) * ((u jb₂)⁻¹ * X jb₂ k) - (u jb₂)⁻¹ * X jb₂ k := by ring
      _ = (u jstar)⁻¹ * X₂ jstar₂ k := by
          rw [inv_mul_cancel₀ hu_jstar.ne', one_mul, add_sub_cancel_right]
  have hlt₁ : LexLt (fun k ↦ (u jb₂)⁻¹ * X jb₂ k) (fun k ↦ (u jstar)⁻¹ * X jstar k) := by
    unfold LexLt; rw [hdiff]; exact lexPos_smul (inv_pos.mpr hu_jstar) (hX₂pos jstar₂)
  exact lexLt_irrefl _ (lexLt_trans hlt₁ (hjstar_min' jb₂ hu_jb₂ hjb₂_ne))

/-! ### Ordinal Bases and the Ordinal Pivot Lemma -/

private def IsOrdBasis (ordRank : Fin n → ScarfCol n m → ℕ)
    (C : Finset (ScarfCol n m)) : Prop :=
  C.card = n ∧ ∀ x : ScarfCol n m, ∃ i : Fin n, ∀ c ∈ C, ordRank i x ≤ ordRank i c

private lemma ordBasis_rowMin_bijective {ordRank : Fin n → ScarfCol n m → ℕ}
    (hn : 0 < n) (hInj : ∀ i, Function.Injective (ordRank i))
    {C : Finset (ScarfCol n m)} (hC : IsOrdBasis ordRank C) :
    ∃ rowMin : Fin n ≃ C, ∀ (i : Fin n), ∀ c ∈ C, ordRank i (rowMin i).1 ≤ ordRank i c := by
  classical
  choose g hg_mem hg_min using
    fun i : Fin n ↦ C.exists_min_image (ordRank i) (Finset.card_pos.mp (hC.1.symm ▸ hn))
  let f : Fin n → C := fun i ↦ ⟨g i, hg_mem i⟩
  have hsurj : Function.Surjective f := fun x ↦ by
    obtain ⟨i, hi⟩ := hC.2 x.1
    exact ⟨i, Subtype.ext (hInj i (le_antisymm (hg_min i x.1 x.2) (hi (g i) (hg_mem i))))⟩
  let e₀ : Fin n ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC.1])).symm
  exact ⟨Equiv.ofBijective f ⟨(Finite.injective_iff_surjective_of_equiv e₀).mpr hsurj, hsurj⟩,
    fun i c hc ↦ hg_min i c hc⟩

private lemma not_isOrdBasis_slacks {ordRank : Fin n → ScarfCol n m → ℕ}
    (hm : 0 < m) (hInj : ∀ i, Function.Injective (ordRank i))
    (hOwn : ∀ i, ordRank i (Sum.inl i) = 0) :
    ¬ IsOrdBasis ordRank (Finset.univ.image Sum.inl) := by
  intro hOrd
  obtain ⟨i, hi⟩ := hOrd.2 (Sum.inr ⟨0, hm⟩)
  have hle := hi (Sum.inl i) (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i))
  rw [hOwn i, Nat.le_zero] at hle
  exact Sum.inr_ne_inl (hInj i (hle.trans (hOwn i).symm))

private lemma exists_unique_ordBasis_slacks_erase {ordRank : Fin n → ScarfCol n m → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hInj : ∀ i, Function.Injective (ordRank i))
    (hOwn : ∀ i, ordRank i (Sum.inl i) = 0) (hReal : ∀ i j, ordRank i (Sum.inr j) ≤ m)
    (hOther : ∀ i i', i' ≠ i → m < ordRank i (Sum.inl i')) :
    let Slacks : Finset (ScarfCol n m) := Finset.univ.image Sum.inl
    let U₀ : Finset (ScarfCol n m) := Slacks.erase (Sum.inl ⟨0, hn⟩)
    ∃! cstar : ScarfCol n m, cstar ∉ U₀ ∧ IsOrdBasis ordRank (insert cstar U₀) := by
  classical
  intro Slacks U₀
  let i₀ : Fin n := ⟨0, hn⟩; let Reals : Finset (ScarfCol n m) := Finset.univ.image Sum.inr
  obtain ⟨cstar, hcstar_R, hcstar_max⟩ := Reals.exists_max_image (ordRank i₀)
    ⟨Sum.inr ⟨0, hm⟩, Finset.mem_image_of_mem Sum.inr (Finset.mem_univ _)⟩
  obtain ⟨_, _, hcj⟩ := Finset.mem_image.mp hcstar_R
  have hcstar_not_U₀ : cstar ∉ U₀ := fun h ↦ by
    have hs := Finset.mem_of_mem_erase h; rw [← hcj] at hs; simp [Slacks] at hs
  have hs₀_mem : (Sum.inl i₀ : ScarfCol n m) ∈ Slacks :=
    Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i₀)
  have hcard_ins : (insert cstar U₀).card = n := by
    rw [Finset.card_insert_of_notMem hcstar_not_U₀, Finset.card_erase_add_one hs₀_mem,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hOrd_cstar : IsOrdBasis ordRank (insert cstar U₀) := by
    refine ⟨hcard_ins, fun x ↦ ?_⟩
    rcases x with i | j
    · exact ⟨i, fun _ _ ↦ by rw [hOwn i]; exact Nat.zero_le _⟩
    · refine ⟨i₀, fun c hc ↦ ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hcU₀
      · exact hcstar_max (Sum.inr j) (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j))
      · obtain ⟨hci₀, hcS⟩ := Finset.mem_erase.mp hcU₀
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hcS
        exact (hReal i₀ j).trans (hOther i₀ i' (fun h ↦ hci₀ (congrArg Sum.inl h))).le
  refine ⟨cstar, ⟨hcstar_not_U₀, hOrd_cstar⟩, ?_⟩
  rintro col ⟨hcol_not_U₀, hOrd_col⟩
  by_cases hcol_s₀ : col = Sum.inl i₀
  · exfalso; rw [hcol_s₀, Finset.insert_erase hs₀_mem] at hOrd_col
    exact not_isOrdBasis_slacks hm hInj hOwn hOrd_col
  · have hcol_R : col ∈ Reals := by
      rcases col with i | j
      · exact (hcol_not_U₀ (Finset.mem_erase.mpr
          ⟨hcol_s₀, Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)⟩)).elim
      · exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)
    obtain ⟨i, hi⟩ := hOrd_col.2 cstar
    have hi_eq : i = i₀ := by
      by_contra hne
      have hle0 := hi (Sum.inl i) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ hne (Sum.inl_injective h), Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)⟩))
      rw [hOwn i, Nat.le_zero] at hle0
      exact Sum.inr_ne_inl (hcj.trans (hInj i (hle0.trans (hOwn i).symm)))
    rw [hi_eq] at hi
    exact hInj i₀ (le_antisymm (hcstar_max col hcol_R) (hi col (Finset.mem_insert_self col U₀)))

private lemma ordinal_pivot_exists {ordRank : Fin n → ScarfCol n m → ℕ}
    (hInj : ∀ i, Function.Injective (ordRank i)) (hReal : ∀ i j, ordRank i (Sum.inr j) ≤ m)
    (hOther : ∀ i i', i' ≠ i → m < ordRank i (Sum.inl i'))
    {C : Finset (ScarfCol n m)} (hC : IsOrdBasis ordRank C) {z : ScarfCol n m} (hz : z ∈ C)
    (rowMin : Fin n ≃ C) (hrowMin : ∀ i, ∀ c ∈ C, ordRank i (rowMin i).1 ≤ ordRank i c)
    (r₀ r₁ : Fin n) (hr₁_ne : r₁ ≠ r₀)
    (uMin : Fin n → ScarfCol n m) (huMin_mem : ∀ i, uMin i ∈ C.erase z)
    (huMin_le : ∀ i, ∀ c ∈ C.erase z, ordRank i (uMin i) ≤ ordRank i c)
    (hustar : (rowMin r₁).1 = uMin r₀) (huMin_eq : ∀ i, i ≠ r₀ → uMin i = (rowMin i).1)
    (hU_real : ∃ j₀ : Fin m, Sum.inr j₀ ∈ C.erase z) :
    let T := Finset.univ.filter
      (fun x : ScarfCol n m ↦ ∀ i : Fin n, i ≠ r₁ → ordRank i (uMin i) < ordRank i x)
    ∃ z' ∈ T, (∀ x ∈ T, ordRank r₁ x ≤ ordRank r₁ z') ∧
      z' ∉ C ∧ IsOrdBasis ordRank (insert z' (C.erase z)) := by
  classical
  intro T; obtain ⟨j₀, hj₀U⟩ := hU_real
  have hsr₁_T : (Sum.inl r₁ : ScarfCol n m) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      lt_of_le_of_lt ((huMin_le i (Sum.inr j₀) hj₀U).trans (hReal i j₀)) (hOther i r₁ hi.symm)⟩
  obtain ⟨z', hz'T, hz'max⟩ := T.exists_max_image (ordRank r₁) ⟨Sum.inl r₁, hsr₁_T⟩
  have hz'T_prop : ∀ i : Fin n, i ≠ r₁ → ordRank i (uMin i) < ordRank i z' :=
    (Finset.mem_filter.mp hz'T).2
  have hz'_lt_r₁ : ordRank r₁ z' < ordRank r₁ (uMin r₁) := by
    by_contra hge
    have hne_z' : z' ≠ uMin r₁ := fun heq ↦ by
      have hu_eq : uMin r₁ = uMin r₀ := (huMin_eq r₁ hr₁_ne).trans hustar
      have hlt0 := hz'T_prop r₀ hr₁_ne.symm; rw [heq, hu_eq] at hlt0; exact lt_irrefl _ hlt0
    have hlt_r₁ : ordRank r₁ (uMin r₁) < ordRank r₁ z' :=
      lt_of_le_of_ne (Nat.not_lt.mp hge) fun h ↦ hne_z' (hInj r₁ h.symm)
    obtain ⟨i, hi⟩ := hC.2 z'
    have hcC : uMin i ∈ C := Finset.mem_of_mem_erase (huMin_mem i)
    by_cases hir₁ : i = r₁
    · rw [hir₁] at hi hcC; exact hlt_r₁.not_ge (hi (uMin r₁) hcC)
    · exact (hz'T_prop i hir₁).not_ge (hi (uMin i) hcC)
  have hz'_not_C : z' ∉ C := fun hz'C ↦ by
    by_cases hzz : z' = z
    · have hle : ordRank r₁ (uMin r₁) ≤ ordRank r₁ z := huMin_eq r₁ hr₁_ne ▸ hrowMin r₁ z hz
      rw [hzz] at hz'_lt_r₁; exact hz'_lt_r₁.not_ge hle
    · exact hz'_lt_r₁.not_ge (huMin_le r₁ z' (Finset.mem_erase.mpr ⟨hzz, hz'C⟩))
  have hz'_not_U : z' ∉ C.erase z := fun h ↦ hz'_not_C (Finset.mem_of_mem_erase h)
  have hcard' : (insert z' (C.erase z)).card = n := by
    rw [Finset.card_insert_of_notMem hz'_not_U, Finset.card_erase_add_one hz, hC.1]
  refine ⟨z', hz'T, hz'max, hz'_not_C, hcard', fun x ↦ ?_⟩
  by_cases hxT : x ∈ T
  · refine ⟨r₁, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcU
    · exact hz'max x hxT
    · exact (hz'max x hxT).trans (hz'_lt_r₁.le.trans (huMin_le r₁ c hcU))
  · have hnot : ∃ i : Fin n, i ≠ r₁ ∧ ordRank i x ≤ ordRank i (uMin i) := by
      by_contra hall; push Not at hall; exact hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
    obtain ⟨i, hir₁, hle_i⟩ := hnot
    refine ⟨i, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcU
    · exact hle_i.trans (hz'T_prop i hir₁).le
    · exact hle_i.trans (huMin_le i c hcU)

-- Ordinal Pivot Lemma: leaving column `z ∈ C` uniquely determines entering column `z' ∉ C`.
private lemma ordinal_pivot {ordRank : Fin n → ScarfCol n m → ℕ}
    (hn : 0 < n) (hInj : ∀ i, Function.Injective (ordRank i))
    (hReal : ∀ i j, ordRank i (Sum.inr j) ≤ m)
    (hOther : ∀ i i', i' ≠ i → m < ordRank i (Sum.inl i'))
    {C : Finset (ScarfCol n m)} (hC : IsOrdBasis ordRank C) {z : ScarfCol n m} (hz : z ∈ C)
    (hU_real : ∃ j₀ : Fin m, Sum.inr j₀ ∈ C.erase z) :
    ∃! z' : ScarfCol n m, z' ∉ C ∧ IsOrdBasis ordRank (insert z' (C.erase z)) := by
  classical
  let U := C.erase z; obtain ⟨j₀, hj₀U⟩ := hU_real
  obtain ⟨rowMin, hrowMin⟩ := ordBasis_rowMin_bijective hn hInj hC
  let r₀ : Fin n := rowMin.symm ⟨z, hz⟩; have hr₀ : (rowMin r₀).1 = z := by simp [r₀]
  choose uMin huMin_mem huMin_le using
    fun i : Fin n ↦ U.exists_min_image (ordRank i) ⟨Sum.inr j₀, hj₀U⟩
  have huMin_eq : ∀ i : Fin n, i ≠ r₀ → uMin i = (rowMin i).1 := fun i hi ↦ by
    have hne_z : (rowMin i).1 ≠ z := fun heq ↦ hi <| by
      have hsub : rowMin i = ⟨z, hz⟩ := Subtype.ext heq; rw [← rowMin.symm_apply_apply i, hsub]
    exact hInj i (le_antisymm
      (huMin_le i (rowMin i).1 (Finset.mem_erase.mpr ⟨hne_z, (rowMin i).2⟩))
      (hrowMin i (uMin i) (Finset.mem_of_mem_erase (huMin_mem i))))
  let r₁ : Fin n := rowMin.symm ⟨uMin r₀, Finset.mem_of_mem_erase (huMin_mem r₀)⟩
  have hustar : (rowMin r₁).1 = uMin r₀ := by simp [r₁]
  have hr₁_ne : r₁ ≠ r₀ := fun heq ↦
    (Finset.mem_erase.mp (huMin_mem r₀)).1 (hustar.symm.trans (heq ▸ hr₀))
  let T := Finset.univ.filter
    (fun x : ScarfCol n m ↦ ∀ i : Fin n, i ≠ r₁ → ordRank i (uMin i) < ordRank i x)
  obtain ⟨z', hz'T, hz'max, hz'notC, hOrd_z'⟩ :=
    ordinal_pivot_exists hInj hReal hOther hC hz rowMin hrowMin r₀ r₁ hr₁_ne
      uMin huMin_mem huMin_le hustar huMin_eq ⟨j₀, hj₀U⟩
  refine ⟨z', ⟨hz'notC, hOrd_z'⟩, ?_⟩
  rintro z'' ⟨hz''notC, hOrd_z''⟩
  obtain ⟨rowMin'', hrowMin''⟩ := ordBasis_rowMin_bijective hn hInj hOrd_z''
  have hz''C'' : z'' ∈ insert z'' U := Finset.mem_insert_self z'' U
  let istar := rowMin''.symm ⟨z'', hz''C''⟩
  have hother_rows : ∀ i : Fin n, i ≠ istar →
      (rowMin'' i).1 = uMin i ∧ ordRank i (uMin i) < ordRank i z'' := fun i hi ↦ by
    have hne_z'' : (rowMin'' i).1 ≠ z'' := fun heq ↦ hi <| by
      rw [← rowMin''.symm_apply_apply i, (Subtype.ext heq : rowMin'' i = ⟨z'', hz''C''⟩)]
    have heq_u : (rowMin'' i).1 = uMin i := hInj i (le_antisymm
      (hrowMin'' i (uMin i) (Finset.mem_insert_of_mem (huMin_mem i)))
      (huMin_le i (rowMin'' i).1 (Finset.mem_of_mem_insert_of_ne (rowMin'' i).2 hne_z'')))
    have hu_ne_z'' : uMin i ≠ z'' := fun h ↦ hz''notC (h ▸ Finset.mem_of_mem_erase (huMin_mem i))
    exact ⟨heq_u, lt_of_le_of_ne (heq_u ▸ hrowMin'' i z'' hz''C'') fun h ↦ hu_ne_z'' (hInj i h)⟩
  have histar_or : istar = r₀ ∨ istar = r₁ := by
    by_contra hnot; push Not at hnot
    have h0 := (hother_rows r₀ hnot.1.symm).1; have h1 := (hother_rows r₁ hnot.2.symm).1
    have hu10 : uMin r₁ = uMin r₀ := (huMin_eq r₁ hr₁_ne).trans hustar
    exact hr₁_ne (rowMin''.injective (Subtype.ext (h1.trans (hu10.trans h0.symm))))
  have histar_r₁ : istar = r₁ := by
    rcases histar_or with hist0 | h
    · exfalso; obtain ⟨i₁, hi₁⟩ := hOrd_z''.2 z
      have hi₁_eq : i₁ = r₀ := by
        by_contra hne
        have hle := hi₁ (uMin i₁) (Finset.mem_insert_of_mem (huMin_mem i₁))
        have hge : ordRank i₁ (uMin i₁) ≤ ordRank i₁ z := huMin_eq i₁ hne ▸ hrowMin i₁ z hz
        exact (Finset.mem_erase.mp (huMin_mem i₁)).1 (hInj i₁ (le_antisymm hge hle))
      have hle₁ : ordRank r₀ z ≤ ordRank r₀ z'' := hi₁_eq ▸ hi₁ z'' hz''C''
      obtain ⟨i₂, hi₂⟩ := hC.2 z''
      have hi₂_eq : i₂ = r₀ := by
        by_contra hne
        exact ((hother_rows i₂ (hist0 ▸ hne)).2).not_ge
          (hi₂ (uMin i₂) (Finset.mem_of_mem_erase (huMin_mem i₂)))
      exact hz''notC (hInj r₀ (le_antisymm (hi₂_eq ▸ hi₂ z hz) hle₁) ▸ hz)
    · exact h
  have hz''T : z'' ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z'', fun i hi ↦ (hother_rows i (histar_r₁ ▸ hi)).2⟩
  have hz''max : ∀ x ∈ T, ordRank r₁ x ≤ ordRank r₁ z'' := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hOrd_z''.2 x
    have hi_eq : i = r₁ := by
      by_contra hne
      exact (((Finset.mem_filter.mp hx).2) i hne).not_ge
        (hi (uMin i) (Finset.mem_insert_of_mem (huMin_mem i)))
    exact hi_eq ▸ hi z'' hz''C''
  exact hInj r₁ (le_antisymm (hz'max z'' hz''T) (hz''max z' hz'T))

/-! ### Scarf's Parity Argument -/

private lemma isLexFeasible_slacks {A : Fin n → ScarfCol n m → ℝ}
    (hAslack : ∀ i i' : Fin n, A i (Sum.inl i') = if i = i' then 1 else 0) :
    IsLexFeasible A (Finset.univ.image Sum.inl) := by
  classical
  let Slacks : Finset (ScarfCol n m) := Finset.univ.image Sum.inl
  have hcard : Slacks.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  let xSlack : ScarfCol n m → Fin (n + 1) → ℝ := fun col k ↦
    match col with | Sum.inl i => scarfTarget n i k | Sum.inr _ => 0
  refine ⟨hcard, fun j k ↦ xSlack j.1 k, ?_, ?_⟩
  · intro j; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.2
    refine ⟨0, fun l hl ↦ absurd hl (Fin.not_lt_zero l), ?_⟩
    dsimp only; rw [← hi]; simp [xSlack, scarfTarget]
  · intro i k
    rw [Finset.sum_coe_sort Slacks (fun col ↦ A i col * xSlack col k),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
    simp only [xSlack, hAslack, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

private lemma scarf_state_decomp {B C : Finset (ScarfCol n m)} {s₀ : ScarfCol n m}
    (hBcard : B.card = n) (hCcard : C.card = n) (hsub : B ⊆ insert s₀ C) (hne : B ≠ C) :
    s₀ ∈ B ∧ s₀ ∉ C ∧ B.erase s₀ ⊆ C ∧
      ∃ d ∈ C, d ∉ B ∧ C = insert d (B.erase s₀) ∧ B.erase s₀ = C.erase d := by
  classical
  have hs₀_B : s₀ ∈ B := by
    by_contra hnot
    have hBC : B ⊆ C := fun x hx ↦
      Finset.mem_of_mem_insert_of_ne (hsub hx) (fun h ↦ hnot (h ▸ hx))
    exact hne (Finset.eq_of_subset_of_card_le hBC (by omega))
  have hs₀_not_C : s₀ ∉ C := fun hmem ↦ by
    have hBC : B ⊆ C := by rwa [Finset.insert_eq_of_mem hmem] at hsub
    exact hne (Finset.eq_of_subset_of_card_le hBC (by omega))
  have hU_sub_C : B.erase s₀ ⊆ C := fun x hx ↦
    Finset.mem_of_mem_insert_of_ne (hsub (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1
  have hdiff_card : (C \ B.erase s₀).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hU_sub_C
    have h2 := Finset.card_erase_add_one hs₀_B; omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff_card
  obtain ⟨hdC, hd_not_U⟩ := Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)
  have hd_not_B : d ∉ B :=
    fun h ↦ hd_not_U (Finset.mem_erase.mpr ⟨fun hs ↦ hs₀_not_C (hs ▸ hdC), h⟩)
  have hC_eq : C = insert d (B.erase s₀) := by
    ext x; simp only [Finset.mem_insert]
    refine ⟨fun hxC ↦ ?_, by rintro (rfl | hxU) <;> [exact hdC; exact hU_sub_C hxU]⟩
    by_cases hxU : x ∈ B.erase s₀
    · exact Or.inr hxU
    · exact Or.inl (Finset.mem_singleton.mp (hd_eq ▸ Finset.mem_sdiff.mpr ⟨hxC, hxU⟩))
  exact ⟨hs₀_B, hs₀_not_C, hU_sub_C, d, hdC, hd_not_B, hC_eq,
    by rw [hC_eq, Finset.erase_insert hd_not_U]⟩

-- Scarf's Lemma via handshaking parity on `(B, C)` states.
private lemma scarf_lemma (hn : 0 < n) (hm : 0 < m)
    {A : Fin n → ScarfCol n m → ℝ}
    (hAnn : ∀ i col, 0 ≤ A i col) (hApos : ∀ col, ∃ i, 0 < A i col)
    (hAslack : ∀ i i' : Fin n, A i (Sum.inl i') = if i = i' then 1 else 0)
    {ordRank : Fin n → ScarfCol n m → ℕ}
    (hInj : ∀ i, Function.Injective (ordRank i)) (hOwn : ∀ i, ordRank i (Sum.inl i) = 0)
    (hReal : ∀ i j, ordRank i (Sum.inr j) ≤ m)
    (hOther : ∀ i i', i' ≠ i → m < ordRank i (Sum.inl i')) :
    ∃ B : Finset (ScarfCol n m), IsLexFeasible A B ∧ IsOrdBasis ordRank B := by
  classical
  by_contra hNoSol
  let i₀ : Fin n := ⟨0, hn⟩; let s₀ : ScarfCol n m := Sum.inl i₀
  let Slacks : Finset (ScarfCol n m) := Finset.univ.image Sum.inl
  let U₀ : Finset (ScarfCol n m) := Slacks.erase s₀
  let State := {p : Finset (ScarfCol n m) × Finset (ScarfCol n m) //
    IsLexFeasible A p.1 ∧ IsOrdBasis ordRank p.2 ∧ p.1 ⊆ insert s₀ p.2}
  let G : SimpleGraph State :=
    { Adj x y := (x.1.1 ≠ y.1.1 ∧ x.1.2 = y.1.2) ∨ (x.1.1 = y.1.1 ∧ x.1.2 ≠ y.1.2)
      symm := ⟨by rintro _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact Or.inl ⟨h1.symm, h2.symm⟩
                  · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨by rintro _ (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact h1 rfl; exact h2 rfl]⟩ }
  obtain ⟨cstar, ⟨_, hOrd_cstar⟩, hcstar_uniq⟩ :=
    exists_unique_ordBasis_slacks_erase hn hm hInj hOwn hReal hOther
  have hs₀_Slacks : s₀ ∈ Slacks := Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i₀)
  have hSlacks_sub : Slacks ⊆ insert s₀ (insert cstar U₀) := fun x hx ↦ by
    by_cases hxs : x = s₀
    · exact hxs ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxs, hx⟩))
  let st₀ : State := ⟨(Slacks, insert cstar U₀), isLexFeasible_slacks hAslack, hOrd_cstar,
    hSlacks_sub⟩
  have hcard_nbr : ∀ st : State, ∃! y : State, y.1.1 ≠ st.1.1 ∧ y.1.2 = st.1.2 := fun st ↦ by
    have hBC_ne : st.1.1 ≠ st.1.2 := fun heq ↦ hNoSol ⟨st.1.1, st.2.1, heq ▸ st.2.2.1⟩
    obtain ⟨hs₀B, _, _, d, hdC, hdnotB, hCeq, _⟩ :=
      scarf_state_decomp st.2.1.1 st.2.2.1.1 st.2.2.2 hBC_ne
    obtain ⟨b, ⟨_, hLex_b⟩, hb_uniq⟩ := cardinal_pivot hAnn hApos st.2.1 hdnotB
    let B' := insert d (st.1.1.erase b)
    have hsub_B' : B' ⊆ insert s₀ st.1.2 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx_er
      · exact Finset.mem_insert_of_mem hdC
      · exact st.2.2.2 (Finset.mem_of_mem_erase hx_er)
    have hB'_ne : B' ≠ st.1.1 := fun heq ↦ hdnotB (heq ▸ Finset.mem_insert_self d _)
    refine ⟨⟨(B', st.1.2), hLex_b, st.2.2.1, hsub_B'⟩, ⟨hB'_ne, rfl⟩, ?_⟩
    rintro y ⟨hy_ne, hy_C⟩
    have hins_eq : insert s₀ st.1.2 = insert d st.1.1 := by
      rw [hCeq, Finset.insert_comm, Finset.insert_erase hs₀B]
    have hy_sub : y.1.1 ⊆ insert d st.1.1 := by have h := y.2.2.2; rwa [hy_C, hins_eq] at h
    have hd_in_y : d ∈ y.1.1 := by
      by_contra hd_not
      have hsubB : y.1.1 ⊆ st.1.1 := fun x hx ↦
        Finset.mem_of_mem_insert_of_ne (hy_sub hx) (fun h ↦ hd_not (h ▸ hx))
      have hyc := y.2.1.1; have hsc := st.2.1.1
      exact hy_ne (Finset.eq_of_subset_of_card_le hsubB (by omega))
    have her_sub : y.1.1.erase d ⊆ st.1.1 := fun x hx ↦
      Finset.mem_of_mem_insert_of_ne (hy_sub (Finset.mem_of_mem_erase hx))
        (Finset.mem_erase.mp hx).1
    have hdiff1 : (st.1.1 \ y.1.1.erase d).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card her_sub
      have h2 := Finset.card_erase_add_one hd_in_y
      have hyc := y.2.1.1; have hsc := st.2.1.1; omega
    obtain ⟨b₂, hb₂_eq⟩ := Finset.card_eq_one.mp hdiff1
    obtain ⟨hb₂B, hb₂_not_er⟩ := Finset.mem_sdiff.mp (hb₂_eq ▸ Finset.mem_singleton_self b₂)
    have her_sub₂ : y.1.1.erase d ⊆ st.1.1.erase b₂ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hb₂_not_er (h ▸ hx), her_sub hx⟩
    have her_eq : y.1.1.erase d = st.1.1.erase b₂ := by
      have h1 := Finset.card_erase_add_one hd_in_y; have h2 := Finset.card_erase_add_one hb₂B
      have hyc := y.2.1.1; have hsc := st.2.1.1
      exact Finset.eq_of_subset_of_card_le her_sub₂ (by omega)
    have hyB_eq : y.1.1 = insert d (st.1.1.erase b₂) := by
      rw [← her_eq, Finset.insert_erase hd_in_y]
    have hb₂_eq_b : b₂ = b := hb_uniq b₂ ⟨hb₂B, hyB_eq ▸ y.2.1⟩
    exact Subtype.ext (Prod.ext (by rw [hyB_eq, hb₂_eq_b]) hy_C)
  have hst₀_ord : ∀ y : State, ¬ (st₀.1.1 = y.1.1 ∧ st₀.1.2 ≠ y.1.2) := by
    rintro y ⟨hyB, hyC_ne⟩
    have hyBC_ne : y.1.1 ≠ y.1.2 := fun heq ↦ hNoSol ⟨y.1.1, y.2.1, heq ▸ y.2.2.1⟩
    obtain ⟨_, _, _, d, _, hdnotB, hyCeq, _⟩ :=
      scarf_state_decomp y.2.1.1 y.2.2.1.1 y.2.2.2 hyBC_ne
    have hyB' : y.1.1 = Slacks := hyB.symm
    have hd_not_U₀ : d ∉ U₀ := fun h ↦ hdnotB (hyB' ▸ Finset.mem_of_mem_erase h)
    have hyC_ins : y.1.2 = insert d U₀ := by simpa [hyB', U₀] using hyCeq
    have hd_eq : d = cstar := hcstar_uniq d ⟨hd_not_U₀, hyC_ins ▸ y.2.2.1⟩
    exact hyC_ne (by rw [hyC_ins, hd_eq])
  have hdeg_st₀ : G.degree st₀ = 1 := by
    obtain ⟨y₀, ⟨hy₀_ne, hy₀_C⟩, hy₀_uniq⟩ := hcard_nbr st₀
    have hnbr : G.neighborFinset st₀ = {y₀} := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, G]
      exact ⟨by rintro (⟨h1, h2⟩ | h_ord)
                · exact hy₀_uniq y ⟨h1.symm, h2.symm⟩
                · exact (hst₀_ord y h_ord).elim,
             by rintro rfl; exact Or.inl ⟨hy₀_ne.symm, hy₀_C.symm⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]
  have hdeg_other : ∀ st : State, st ≠ st₀ → G.degree st = 2 := fun st hst_ne ↦ by
    have hBC_ne : st.1.1 ≠ st.1.2 := fun heq ↦ hNoSol ⟨st.1.1, st.2.1, heq ▸ st.2.2.1⟩
    obtain ⟨hs₀B, _, _, d, hdC, hdnotB, hCeq, hUeq⟩ :=
      scarf_state_decomp st.2.1.1 st.2.2.1.1 st.2.2.2 hBC_ne
    have hB_ne_Slacks : st.1.1 ≠ Slacks := fun hBS ↦ by
      have hd_not_U₀ : d ∉ U₀ := fun h ↦ hdnotB (hBS ▸ Finset.mem_of_mem_erase h)
      have hC_ins : st.1.2 = insert d U₀ := by simpa [hBS, U₀] using hCeq
      have hd_eq : d = cstar := hcstar_uniq d ⟨hd_not_U₀, hC_ins ▸ st.2.2.1⟩
      exact hst_ne (Subtype.ext (Prod.ext hBS (by rw [hC_ins, hd_eq])))
    have hU_real : ∃ j₀ : Fin m, Sum.inr j₀ ∈ st.1.2.erase d := by
      rw [← hUeq]; by_contra hall; push Not at hall
      have hsub_U₀ : st.1.1.erase s₀ ⊆ U₀ := fun x hx ↦ by
        obtain ⟨hx_ne, _⟩ := Finset.mem_erase.mp hx
        rcases x with i | j
        · exact Finset.mem_erase.mpr ⟨hx_ne, Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)⟩
        · exact (hall j hx).elim
      have hSlacks_card : Slacks.card = n := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      have hc1 := Finset.card_erase_add_one hs₀B; have hc2 := Finset.card_erase_add_one hs₀_Slacks
      have hsc := st.2.1.1
      have hU_eq_U₀ : st.1.1.erase s₀ = U₀ :=
        Finset.eq_of_subset_of_card_le hsub_U₀ (by dsimp only [U₀]; omega)
      exact hB_ne_Slacks
        (by rw [← Finset.insert_erase hs₀B, hU_eq_U₀, Finset.insert_erase hs₀_Slacks])
    obtain ⟨z', ⟨hz'notC, hOrd_z'⟩, hz'_uniq⟩ :=
      ordinal_pivot hn hInj hReal hOther st.2.2.1 hdC hU_real
    let C' := insert z' (st.1.2.erase d)
    have hsub_C' : st.1.1 ⊆ insert s₀ C' := fun x hx ↦ by
      by_cases hxs : x = s₀
      · exact hxs ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (hUeq ▸ Finset.mem_erase.mpr ⟨hxs, hx⟩))
    have hC'_ne : C' ≠ st.1.2 := fun heq ↦ hz'notC (heq ▸ Finset.mem_insert_self z' _)
    let y_ord : State := ⟨(st.1.1, C'), st.2.1, hOrd_z', hsub_C'⟩
    obtain ⟨y_card, ⟨hyc_ne, hyc_C⟩, hyc_uniq⟩ := hcard_nbr st
    have hy_ne : y_card ≠ y_ord :=
      fun heq ↦ hyc_ne (by simpa [y_ord] using congrArg (fun s : State ↦ s.1.1) heq)
    have hnbr : G.neighborFinset st = {y_card, y_ord} := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, G]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨hB_eq, hC_ne⟩)
        · exact Or.inl (hyc_uniq y ⟨h1.symm, h2.symm⟩)
        · right
          have hyBC_ne : y.1.1 ≠ y.1.2 := fun heq ↦ hNoSol ⟨y.1.1, y.2.1, heq ▸ y.2.2.1⟩
          obtain ⟨_, _, _, d₂, _, hd₂_not_yB, hyCeq, _⟩ :=
            scarf_state_decomp y.2.1.1 y.2.2.1.1 y.2.2.2 hyBC_ne
          have hyC_ins : y.1.2 = insert d₂ (st.1.2.erase d) := by rw [← hUeq, hB_eq]; exact hyCeq
          have hd₂_notC : d₂ ∉ st.1.2 := fun hmem ↦ by
            by_cases hd₂d : d₂ = d
            · exact hC_ne (by rw [hyC_ins, hd₂d, Finset.insert_erase hdC])
            · exact hd₂_not_yB (hB_eq ▸
                Finset.mem_of_mem_erase (hUeq.symm ▸ Finset.mem_erase.mpr ⟨hd₂d, hmem⟩))
          have hd₂_eq : d₂ = z' := hz'_uniq d₂ ⟨hd₂_notC, hyC_ins ▸ y.2.2.1⟩
          exact Subtype.ext (Prod.ext hB_eq.symm (by rw [hyC_ins, hd₂_eq]))
      · rintro (rfl | rfl)
        · exact Or.inl ⟨hyc_ne.symm, hyc_C.symm⟩
        · exact Or.inr ⟨rfl, hC'_ne.symm⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hy_ne]
  obtain ⟨st₁, hst₁_ne, hodd₁⟩ :=
    G.exists_ne_odd_degree_of_exists_odd_degree st₀ (hdeg_st₀ ▸ odd_one)
  rw [hdeg_other st₁ hst₁_ne] at hodd₁; obtain ⟨k, hk⟩ := hodd₁; omega

end ScarfEngine

/-! ### Deduction of the Aharoni–Fleiner Stable Fractional Matching Theorem -/

private def realEdgeLt {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m → E(H)) (v : V) (j₁ j₂ : Fin m) : Prop :=
  (∃ (h₁ : v ∈ (eOf j₁).1) (h₂ : v ∈ (eOf j₂).1),
    (pref v).lt ⟨(eOf j₁).1, (eOf j₁).2, h₁⟩ ⟨(eOf j₂).1, (eOf j₂).2, h₂⟩) ∨
  (v ∈ (eOf j₁).1 ∧ v ∉ (eOf j₂).1) ∨
  (v ∉ (eOf j₁).1 ∧ v ∉ (eOf j₂).1 ∧ j₁ < j₂)

private lemma realEdgeLt_irrefl {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m → E(H)) (v : V) (j : Fin m) :
    ¬ realEdgeLt H pref eOf v j j := by
  rintro (⟨_, _, hlt⟩ | ⟨h₁, hn₁⟩ | ⟨_, _, hlt⟩)
  · exact @lt_irrefl _ (pref v).toPreorder _ hlt
  · exact hn₁ h₁
  · exact lt_irrefl j hlt

private lemma realEdgeLt_trans {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m → E(H)) (v : V) {j₁ j₂ j₃ : Fin m}
    (h₁₂ : realEdgeLt H pref eOf v j₁ j₂) (h₂₃ : realEdgeLt H pref eOf v j₂ j₃) :
    realEdgeLt H pref eOf v j₁ j₃ := by
  rcases h₁₂ with ⟨h₁, h₂, h12⟩ | ⟨h₁, hn₂⟩ | ⟨hn₁, hn₂, h12⟩ <;>
    rcases h₂₃ with ⟨h₂', h₃, h23⟩ | ⟨h₂', hn₃⟩ | ⟨hn₂', hn₃, h23⟩
  · exact Or.inl ⟨h₁, h₃, @lt_trans _ (pref v).toPreorder _ _ _ h12 h23⟩
  · exact Or.inr (Or.inl ⟨h₁, hn₃⟩)
  · exact (hn₂' h₂).elim
  · exact (hn₂ h₂').elim
  · exact (hn₂ h₂').elim
  · exact Or.inr (Or.inl ⟨h₁, hn₃⟩)
  · exact (hn₂ h₂').elim
  · exact (hn₂ h₂').elim
  · exact Or.inr (Or.inr ⟨hn₁, hn₃, lt_trans h12 h23⟩)

private lemma realEdgeLt_trichotomy {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m ≃ E(H)) (v : V) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    realEdgeLt H pref eOf v j₁ j₂ ∨ realEdgeLt H pref eOf v j₂ j₁ := by
  by_cases h₁ : v ∈ (eOf j₁).1 <;> by_cases h₂ : v ∈ (eOf j₂).1
  · have hsub_ne : (⟨(eOf j₁).1, (eOf j₁).2, h₁⟩ : {e : Set V // e ∈ E(H) ∧ v ∈ e}) ≠
        ⟨(eOf j₂).1, (eOf j₂).2, h₂⟩ := fun heq ↦
      hne (eOf.injective (Subtype.ext (congrArg (fun x ↦ x.1) heq)))
    rcases @lt_or_gt_of_ne _ (pref v) _ _ hsub_ne with hlt | hgt <;>
      [exact Or.inl (Or.inl ⟨h₁, h₂, hlt⟩); exact Or.inr (Or.inl ⟨h₂, h₁, hgt⟩)]
  · exact Or.inl (Or.inr (Or.inl ⟨h₁, h₂⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₁⟩))
  · rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [exact Or.inl (Or.inr (Or.inr ⟨h₁, h₂, hlt⟩)); exact Or.inr (Or.inr (Or.inr ⟨h₂, h₁, hgt⟩))]

private noncomputable def realEdgeRank {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m ≃ E(H)) (v : V) (j : Fin m) : ℕ := by
  classical exact 1 + (Finset.univ.filter (fun j' : Fin m ↦ realEdgeLt H pref eOf v j' j)).card

private lemma realEdgeRank_strictMono {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m ≃ E(H)) (v : V) {j₁ j₂ : Fin m}
    (hlt : realEdgeLt H pref eOf v j₁ j₂) :
    realEdgeRank H pref eOf v j₁ < realEdgeRank H pref eOf v j₂ := by
  classical
  unfold realEdgeRank
  refine Nat.add_lt_add_left (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)) 1
  · intro j' hj'; rw [Finset.mem_filter] at hj' ⊢
    exact ⟨Finset.mem_univ j', realEdgeLt_trans H pref eOf v hj'.2 hlt⟩
  · intro heq
    have hj₁_in : j₁ ∈ Finset.univ.filter (fun j' ↦ realEdgeLt H pref eOf v j' j₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt⟩
    rw [← heq, Finset.mem_filter] at hj₁_in
    exact realEdgeLt_irrefl H pref eOf v j₁ hj₁_in.2

private lemma realEdgeRank_bounds_and_inj {V : Type*} (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    {m : ℕ} (eOf : Fin m ≃ E(H)) (v : V) :
    Function.Injective (realEdgeRank H pref eOf v) ∧
      ∀ j : Fin m, 1 ≤ realEdgeRank H pref eOf v j ∧ realEdgeRank H pref eOf v j ≤ m := by
  classical
  refine ⟨fun j₁ j₂ heq ↦ ?_, fun j ↦ ⟨by unfold realEdgeRank; omega, ?_⟩⟩
  · by_contra hne
    rcases realEdgeLt_trichotomy H pref eOf v hne with hlt | hgt <;>
      [exact (realEdgeRank_strictMono H pref eOf v hlt).ne heq;
       exact (realEdgeRank_strictMono H pref eOf v hgt).ne heq.symm]
  · unfold realEdgeRank
    have hsub : Finset.univ.filter (fun j' : Fin m ↦ realEdgeLt H pref eOf v j' j) ⊆
        Finset.univ.erase j := fun j' hj' ↦
      Finset.mem_erase.mpr ⟨fun h ↦ realEdgeLt_irrefl H pref eOf v j
        (h ▸ (Finset.mem_filter.mp hj').2), Finset.mem_univ j'⟩
    have hle := Finset.card_le_card hsub
    have her := Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.card_univ, Fintype.card_fin] at her; omega

/-- Aharoni–Fleiner stable fractional matching theorem: for any hypergraph `H` on a finite vertex
type `V` whose hyperedges are all nonempty, and any vertex preference system `pref` assigning a
linear order on the incident hyperedges `{e : Set V // e ∈ E(H) ∧ v ∈ e}` at each vertex `v`
(where `(pref v).le x y` means `v` weakly prefers `y` to `x`), there exists a nonnegative weight
function `f : Set V → ℝ` supported on `E(H)` satisfying the fractional matching capacity bound
`(∑ᶠ e ∈ H.incEdges v, f e) ≤ 1` at every vertex `v ∈ V(H)` and dominating every hyperedge
`e ∈ E(H)` at some vertex `v ∈ e` via
`(∑ᶠ e' ∈ {e' : Set V | ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
  (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩}, f e') = 1`. -/
theorem exists_stable_fractionalMatching {V : Type*} [Finite V] (H : Hypergraph V)
    (hne : H.HasNonemptyEdges)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}) :
    ∃ f : Set V → ℝ,
      (∀ e, 0 ≤ f e) ∧ (∀ e ∉ E(H), f e = 0) ∧
      (∀ v ∈ V(H), (∑ᶠ e ∈ H.incEdges v, f e) ≤ 1) ∧
      ∀ (e : Set V) (he : e ∈ E(H)), ∃ (v : V) (hv : v ∈ e),
        (∑ᶠ e' ∈ {e' : Set V | ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
          (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩}, f e') = 1 := by
  classical
  cases nonempty_fintype V
  by_cases hE_nonempty : E(H).Nonempty
  · obtain ⟨e₀, he₀⟩ := hE_nonempty; obtain ⟨v₀, hv₀e₀⟩ := hne e₀ he₀
    let n := Fintype.card V(H); let m := Fintype.card E(H)
    have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨⟨v₀, H.mem_vertexSet_of_mem_edgeSet he₀ hv₀e₀⟩⟩
    have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨e₀, he₀⟩⟩
    let vOf : Fin n ≃ V(H) := (Fintype.equivFin V(H)).symm
    let eOf : Fin m ≃ E(H) := (Fintype.equivFin E(H)).symm
    let A : Fin n → ScarfCol n m → ℝ := fun i col ↦ match col with
      | Sum.inl i' => if i = i' then 1 else 0
      | Sum.inr j => if (vOf i).1 ∈ (eOf j).1 then 1 else 0
    have hAnn : ∀ i col, 0 ≤ A i col := fun _ col ↦ by
      rcases col with _ | _ <;> dsimp [A] <;> split_ifs <;> norm_num
    have hApos : ∀ col, ∃ i, 0 < A i col := by
      rintro (i | j); · exact ⟨i, by simp [A]⟩
      obtain ⟨v, hv⟩ := hne (eOf j).1 (eOf j).2
      let i := vOf.symm ⟨v, H.mem_vertexSet_of_mem_edgeSet (eOf j).2 hv⟩
      have hvi : (vOf i).1 ∈ (eOf j).1 := by simpa [i] using hv
      exact ⟨i, by simp [A, hvi]⟩
    let ordRank : Fin n → ScarfCol n m → ℕ := fun i col ↦ match col with
      | Sum.inl i' => if i' = i then 0 else m + 1 + i'.1
      | Sum.inr j => realEdgeRank H pref eOf (vOf i).1 j
    have hOwn : ∀ i, ordRank i (Sum.inl i) = 0 := fun i ↦ by simp [ordRank]
    have hReal : ∀ i j, ordRank i (Sum.inr j) ≤ m :=
      fun i j ↦ ((realEdgeRank_bounds_and_inj H pref eOf (vOf i).1).2 j).2
    have hOther : ∀ i i', i' ≠ i → m < ordRank i (Sum.inl i') := fun i i' hne' ↦ by
      simp only [ordRank, hne', ↓reduceIte]; omega
    have hInj : ∀ i, Function.Injective (ordRank i) := fun i c₁ c₂ heq ↦ by
      obtain ⟨hr_inj, hr_bds⟩ := realEdgeRank_bounds_and_inj H pref eOf (vOf i).1
      rcases c₁ with i₁ | j₁ <;> rcases c₂ with i₂ | j₂
      · dsimp [ordRank] at heq
        by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i <;> simp only [h1, h2, ↓reduceIte] at heq <;>
          [exact congrArg Sum.inl (h1.trans h2.symm); omega; omega;
           exact congrArg Sum.inl (Fin.ext (by omega))]
      · dsimp [ordRank] at heq; have := hr_bds j₂
        by_cases h1 : i₁ = i <;> simp only [h1, ↓reduceIte] at heq <;> omega
      · dsimp [ordRank] at heq; have := hr_bds j₁
        by_cases h2 : i₂ = i <;> simp only [h2, ↓reduceIte] at heq <;> omega
      · exact congrArg Sum.inr (hr_inj heq)
    obtain ⟨B, ⟨_, X, hXpos, hXeq⟩, hOrd⟩ :=
      scarf_lemma hn hm hAnn hApos (fun _ _ ↦ rfl) hInj hOwn hReal hOther
    let wCol : ScarfCol n m → ℝ := fun col ↦ if h : col ∈ B then X ⟨col, h⟩ 0 else 0
    have hw_nn : ∀ col, 0 ≤ wCol col := fun col ↦ by
      dsimp [wCol]; split_ifs with h <;> [exact lexPos_head_nonneg (hXpos ⟨col, h⟩); exact le_rfl]
    have hrow_sum : ∀ i : Fin n,
        wCol (Sum.inl i) + ∑ j : Fin m, (if (vOf i).1 ∈ (eOf j).1 then wCol (Sum.inr j) else 0) =
          1 := fun i ↦ by
      have hB_sum : ∑ col : ScarfCol n m, A i col * wCol col = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ B) (fun col _ hnot ↦ by simp [wCol, hnot]),
          ← Finset.sum_coe_sort B (fun col ↦ A i col * wCol col)]
        have h2 : (∑ b : B, A i b.1 * wCol b.1) = ∑ b : B, A i b.1 * X b 0 :=
          Finset.sum_congr rfl fun b _ ↦ by simp [wCol, b.2]
        rw [h2, hXeq i 0]; simp [scarfTarget]
      rw [Fintype.sum_sum_type] at hB_sum
      have hsl : ∑ i' : Fin n, A i (Sum.inl i') * wCol (Sum.inl i') = wCol (Sum.inl i) := by
        simp [A]
      have hrl : ∑ j : Fin m, A i (Sum.inr j) * wCol (Sum.inr j) =
          ∑ j : Fin m, if (vOf i).1 ∈ (eOf j).1 then wCol (Sum.inr j) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [A, ite_mul]
      linarith
    let f : Set V → ℝ := fun e ↦ if he : e ∈ E(H) then wCol (Sum.inr (eOf.symm ⟨e, he⟩)) else 0
    have hf_nn : ∀ e, 0 ≤ f e := fun e ↦ by
      dsimp [f]; split_ifs <;> [exact hw_nn _; exact le_rfl]
    have hf_inc_sum : ∀ i : Fin n, (∑ᶠ e ∈ H.incEdges (vOf i).1, f e) =
        ∑ j : Fin m, if (vOf i).1 ∈ (eOf j).1 then wCol (Sum.inr j) else 0 := fun i ↦ by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← Finset.sum_filter]
      refine Finset.sum_bij (fun e heS ↦ eOf.symm ⟨e, ((Set.Finite.mem_toFinset _).mp heS).1⟩)
        (fun _ heS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using ((Set.Finite.mem_toFinset _).mp heS).2⟩)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val (eOf.symm.injective heq))
        (fun j hj ↦ ⟨(eOf j).1,
          (Set.Finite.mem_toFinset _).mpr ⟨(eOf j).2, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
        (fun _ heS ↦ by simp [f, ((Set.Finite.mem_toFinset _).mp heS).1])
    refine ⟨f, hf_nn, fun e he ↦ by simp [f, he], fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · let i := vOf.symm ⟨v, hv⟩; have hvi : (vOf i).1 = v := by simp [i]
      rw [← hvi, hf_inc_sum i]; linarith [hrow_sum i, hw_nn (Sum.inl i)]
    · let j := eOf.symm ⟨e, he⟩; have hje : (eOf j).1 = e := by simp [j]
      obtain ⟨i, hi_dom⟩ := hOrd.2 (Sum.inr j); let v := (vOf i).1
      have hslack_not_B : (Sum.inl i : ScarfCol n m) ∉ B := fun hmem ↦ by
        have hle0 := hi_dom (Sum.inl i) hmem; rw [hOwn i] at hle0
        have h1 := ((realEdgeRank_bounds_and_inj H pref eOf v).2 j).1
        dsimp [ordRank, v] at hle0 h1; omega
      have hw_slack_zero : wCol (Sum.inl i) = 0 := by simp [wCol, hslack_not_B]
      have hsat_i : ∑ j' : Fin m, (if v ∈ (eOf j').1 then wCol (Sum.inr j') else 0) = 1 := by
        have h1 := hrow_sum i
        change wCol (Sum.inl i) +
          ∑ j' : Fin m, (if v ∈ (eOf j').1 then wCol (Sum.inr j') else 0) = 1 at h1
        linarith
      have hv_in_e : v ∈ e := by
        rw [← hje]; by_contra hv_not
        have hex_inc_B : ∃ j' : Fin m, Sum.inr j' ∈ B ∧ v ∈ (eOf j').1 := by
          by_contra hall; push Not at hall
          have hz : ∑ j' : Fin m, (if v ∈ (eOf j').1 then wCol (Sum.inr j') else 0) = 0 :=
            Finset.sum_eq_zero fun j' _ ↦ by
              split_ifs with hvj' <;>
                [simp [wCol, show (Sum.inr j' : ScarfCol n m) ∉ B from fun hb ↦ hall j' hb hvj'];
                 rfl]
          linarith
        obtain ⟨j', hj'B, hvj'⟩ := hex_inc_B
        exact (realEdgeRank_strictMono H pref eOf v (Or.inr (Or.inl ⟨hvj', hv_not⟩))).not_ge
          (hi_dom (Sum.inr j') hj'B)
      refine ⟨v, hv_in_e, ?_⟩
      let D : Set (Set V) := {e' : Set V | ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
        (pref v).le ⟨e, he, hv_in_e⟩ ⟨e', he', hv'⟩}
      have hD_eq_inc : (∑ᶠ e' ∈ D, f e') = ∑ᶠ e' ∈ H.incEdges v, f e' := by
        rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite D),
          finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (H.incEdges v))]
        refine Finset.sum_subset (fun e' he' ↦ ?_) (fun e' he'inc he'notD ↦ ?_)
        · rw [Set.Finite.mem_toFinset] at he'
          rw [Set.Finite.mem_toFinset, _root_.Hypergraph.mem_incEdges_iff]
          obtain ⟨he'E, hv', _⟩ := he'; exact ⟨he'E, hv'⟩
        · rw [Set.Finite.mem_toFinset, _root_.Hypergraph.mem_incEdges_iff] at he'inc
          rw [Set.Finite.mem_toFinset] at he'notD; obtain ⟨he'E, hv'⟩ := he'inc
          have hlt_pref : (pref v).lt ⟨e', he'E, hv'⟩ ⟨e, he, hv_in_e⟩ :=
            @lt_of_not_ge _ (pref v) _ _ (fun hle ↦ he'notD ⟨he'E, hv', hle⟩)
          let j' := eOf.symm ⟨e', he'E⟩; have hj'e : (eOf j').1 = e' := by simp [j']
          have hvj' : v ∈ (eOf j').1 := hj'e ▸ hv'; have hvj : v ∈ (eOf j).1 := hje ▸ hv_in_e
          have hsub₁ : (⟨(eOf j').1, (eOf j').2, hvj'⟩ : {x : Set V // x ∈ E(H) ∧ v ∈ x}) =
              ⟨e', he'E, hv'⟩ := Subtype.ext hj'e
          have hsub₂ : (⟨(eOf j).1, (eOf j).2, hvj⟩ : {x : Set V // x ∈ E(H) ∧ v ∈ x}) =
              ⟨e, he, hv_in_e⟩ := Subtype.ext hje
          have hlt_rk := realEdgeRank_strictMono H pref eOf v
            (Or.inl ⟨hvj', hvj, by rw [hsub₁, hsub₂]; exact hlt_pref⟩)
          simp [f, he'E, j', wCol,
            show (Sum.inr j' : ScarfCol n m) ∉ B from fun hb ↦ hlt_rk.not_ge (hi_dom _ hb)]
      rw [hD_eq_inc, hf_inc_sum i]; exact hsat_i
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp,
      fun e he ↦ (hE_nonempty ⟨e, he⟩).elim⟩

end ScarfAndAharoniFleiner

end Hypergraph

end Papers.arxiv_2606_16921
