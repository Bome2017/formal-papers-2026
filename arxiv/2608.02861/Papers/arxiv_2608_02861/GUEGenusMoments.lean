module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02861.CombinatoricsGenus
public import Papers.arxiv_2608_02861.GUETraceMoments

import PaperLib.Order.Partition.Pairing
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing

/-!
# GUE Ribbon Wick Formula, Genus-$g$ Moments, and Planar Schwinger--Dyson Recursion

This module formalizes the exact finite-$N$ topological genus expansion of GUE trace moments,
connected two-trace correlators, and the large-$N$ planar moment recursion under standard Lean
axioms:

- Colour-matched pair partitions (`IsColorMatched`) and the general ribbon Wick formula on finite
  vertex sets (`gue_ribbon_wick`).
- Odd-length vanishing (`gueTraceExp_odd_eq_zero`, `gueMomentFinN_odd_eq_zero`) and the exact
  finite-$N$ pair-partition genus expansion (`gueTraceExp_even_eq_sum_pairGenus`).
- Genus-$g$ moments (`genusMoment`), exact finite-$N$ genus polynomial expansion
  (`gueMomentFinN_eq_sum_genusMoment`), connected two-trace genus expansion
  (`gueTwoTraceConnExp_eq_sum_bipartiteGenus`, `gueConnMomentFinN_eq_sum_connGenusMoment`), and
  planar moments (`planarMoment`, `planarMoment_even_eq_nc2`, `norm_planarMoment_le`,
  `tendsto_gueMomentFinN`, `planarMoment_sd`).
-/

public section

open Complex Equiv Equiv.Perm Filter Finset Function MeasureTheory Matrix ProbabilityTheory
open TauCeti Topology
open scoped BigOperators Matrix Nat

namespace Papers.arxiv_2608_02861

noncomputable section

/-! ### 1. Colour-Matched Pairings and General Ribbon Wick Formula -/

/-- A perfect matching $\pi$ on $V$ is colour-matched to $w : V \to \mathrm{Fin}\, d$ when every
paired chord joins vertices of equal colour. -/
def IsColorMatched {d : ℕ} {V : Type*} (w : V → Fin d) (π : PerfectMatching V) : Prop :=
  ∀ v, w (π.val v) = w v

theorem isColorMatched_iff {d : ℕ} {V : Type*} (w : V → Fin d) (π : PerfectMatching V) :
    IsColorMatched w π ↔ ∀ v, w (π.val v) = w v := by
  unfold IsColorMatched; rfl

instance instDecidableIsColorMatched {d : ℕ} {V : Type*} [Fintype V] (w : V → Fin d)
    (π : PerfectMatching V) : Decidable (IsColorMatched w π) := by
  rw [isColorMatched_iff]; infer_instance

private lemma forall_apply_eq_iff_sameCycle {V α : Type*} (ρ : Perm V) (f : V → α) :
    (∀ v, f v = f (ρ v)) ↔ ∀ x y, ρ.SameCycle x y → f x = f y := by
  refine ⟨fun h ↦ ?_, fun h v ↦ h v (ρ v) ⟨1, by simp⟩⟩
  have hn : ∀ (n : ℕ) (v : V), f ((ρ ^ n) v) = f v := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [pow_succ', Perm.mul_apply, ← h, ih v]
  rintro x y ⟨k, rfl⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact (hn n x).symm
  · rw [_root_.zpow_neg, zpow_natCast]
    simpa using hn n ((ρ ^ n)⁻¹ x)

private lemma card_const_on_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Perm V) (N : ℕ) :
    (Finset.univ.filter (fun α : V → Fin N ↦ ∀ v, α v = α (ρ v))).card = N ^ orbitCount ρ := by
  classical
  let S := Equiv.Perm.SameCycle.setoid ρ
  let _ : Fintype (Quotient S) := Fintype.ofFinite (Quotient S)
  have hiff := forall_apply_eq_iff_sameCycle ρ (α := Fin N)
  let e : (Quotient S → Fin N) ≃ {α : V → Fin N // ∀ v, α v = α (ρ v)} :=
    { toFun := fun f ↦ ⟨fun v ↦ f ⟦v⟧, fun v ↦ congrArg f (Quotient.sound ⟨1, by simp⟩)⟩
      invFun := fun α ↦ Quotient.lift α.1 fun x y hxy ↦ (hiff α.1).mp α.2 x y hxy
      left_inv := fun f ↦ funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, ← TauCeti.orbitCount_def]

/-- General ribbon Wick formula for GUE entry products along an arbitrary vertex permutation
$\tau \in \mathrm{Perm}(V)$. -/
theorem gue_ribbon_wick {V : Type*} [Fintype V] [DecidableEq V] {d N : ℕ} [NeZero N]
    (τ : Perm V) (w : V → Fin d) :
    ∫ ω, (∑ α : V → Fin N, ∏ v : V, gueTuple d N ω (w v) (α v) (α (τ v)))
        ∂gueTupleMeasure d N =
      ∑ π : PerfectMatching V,
        if IsColorMatched w π then
          (1 / (N : ℂ)) ^ (Fintype.card V / 2) * (N : ℂ) ^ orbitCount (τ * π.val)
        else 0 := by
  rw [integral_finsetSum Finset.univ fun α _ ↦
    gue_integrable_prod_entries Finset.univ w α (fun v ↦ α (τ v))]
  let K : (V → Fin N) → V → V → ℂ := fun α u v ↦
    ∫ ω, gueTuple d N ω (w u) (α u) (α (τ u)) * gueTuple d N ω (w v) (α v) (α (τ v))
      ∂gueTupleMeasure d N
  have hwick : ∀ α : V → Fin N,
      (∫ ω, (∏ v : V, gueTuple d N ω (w v) (α v) (α (τ v))) ∂gueTupleMeasure d N) =
        ∑ π : PerfectMatching V,
          ∏ B ∈ π.toFinpartition.parts, ProbabilityTheory.pairBlockWeight (K α) B := fun α ↦ by
    rw [gue_integral_prod_entries Finset.univ w α (fun v ↦ α (τ v))]
    change ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        P.IsPairing), ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight (K α) B = _
    rw [Finset.sum_subtype (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset V) ↦
        P.IsPairing) (p := fun P ↦ P.IsPairing) (fun _ ↦ by simp)
        (fun P ↦ ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight (K α) B),
      ← TauCeti.PerfectMatching.pairingEquiv.sum_comp]
    exact Finset.sum_congr rfl fun π _ ↦ by rw [TauCeti.PerfectMatching.pairingEquiv_apply_coe]
  simp_rw [hwick]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hparts_card : π.toFinpartition.parts.card = Fintype.card V / 2 := by
    have h2 := π.isPairing_toFinpartition.card_eq_two_mul
    simp only [Finset.card_univ] at h2
    omega
  have hblock : ∀ (α : V → Fin N) {B : Finset V}, B ∈ π.toFinpartition.parts →
      ProbabilityTheory.pairBlockWeight (K α) B =
        if ∀ x ∈ B, w (π.val x) = w x ∧ α x = α ((τ * π.val) x) then (1 / (N : ℂ)) else 0 := by
    intro α B hB
    obtain ⟨u, hu⟩ := π.toFinpartition.nonempty_of_mem_parts hB
    have hBeq : B = {u, π.val u} :=
      (π.toFinpartition.part_eq_of_mem hB hu).symm.trans (π.part_toFinpartition u)
    have hsym : K α u (π.val u) = K α (π.val u) u :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
    rw [hBeq, ProbabilityTheory.pairBlockWeight_pair (π.apply_ne u).symm hsym]
    dsimp only [K]
    rw [integral_gueTuple_entry_mul]
    have hiff : (w u = w (π.val u) ∧ α u = α (τ (π.val u)) ∧ α (τ u) = α (π.val u)) ↔
        ∀ x ∈ ({u, π.val u} : Finset V), w (π.val x) = w x ∧ α x = α ((τ * π.val) x) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        Perm.mul_apply, π.apply_apply]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.symm, h2⟩, ⟨h1, h3.symm⟩⟩,
        fun ⟨⟨_, h2⟩, ⟨h1, h3⟩⟩ ↦ ⟨h1, h2, h3.symm⟩⟩
    exact if_congr hiff rfl rfl
  have hprod : ∀ α : V → Fin N,
      (∏ B ∈ π.toFinpartition.parts, ProbabilityTheory.pairBlockWeight (K α) B) =
        if IsColorMatched w π ∧ ∀ v : V, α v = α ((τ * π.val) v) then
          (1 / (N : ℂ)) ^ (Fintype.card V / 2)
        else 0 := fun α ↦ by
    rw [Finset.prod_congr rfl fun B hB ↦ hblock α hB]
    have hall : (IsColorMatched w π ∧ ∀ v : V, α v = α ((τ * π.val) v)) ↔
        ∀ B ∈ π.toFinpartition.parts, ∀ x ∈ B, w (π.val x) = w x ∧ α x = α ((τ * π.val) x) := by
      rw [isColorMatched_iff]
      refine ⟨fun ⟨hw, hα⟩ B _ x _ ↦ ⟨hw x, hα x⟩, fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩ <;>
        have hv := h (π.toFinpartition.part v)
          (π.toFinpartition.part_mem.mpr (Finset.mem_univ v)) v
          (by rw [π.part_toFinpartition]; simp)
      · exact hv.1
      · exact hv.2
    split_ifs with h
    · have h1 := hall.mp h
      rw [Finset.prod_congr rfl fun B hB ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (h1 B hB)),
        Finset.prod_const, hparts_card]
    · obtain ⟨B, hBnot⟩ := Classical.not_forall.mp (mt hall.mpr h)
      rw [not_imp] at hBnot
      exact Finset.prod_eq_zero hBnot.1 (ite_eq_right_iff.mpr fun hBx ↦ False.elim (hBnot.2 hBx))
  simp_rw [hprod]
  by_cases hw : IsColorMatched w π
  · simp only [hw, true_and, ↓reduceIte]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_const_on_cycles, mul_comm]
    push_cast; rfl
  · simp only [hw, false_and, ↓reduceIte, Finset.sum_const_zero]

/-! ### 2. Cyclic Trace Expansion and Exact One-Trace Genus Formula -/

private lemma matWord_apply_eq_sum_chain {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    ∀ (I : List (Fin d)) (x y : Fin N),
      matWord A I x y =
        if h : I.length = 0 then (if x = y then 1 else 0)
        else ∑ f : Fin I.length → Fin N,
          if f ⟨0, Nat.pos_of_ne_zero h⟩ = x then
            ∏ k : Fin I.length,
              A (I.get k) (f k) (if hk : k.1 + 1 < I.length then f ⟨k.1 + 1, hk⟩ else y)
          else 0
  | [], x, y => by simp [Matrix.one_apply]
  | μ :: I', x, y => by
    dsimp only [List.length_cons]
    rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ I'.length + 1 = 0)),
      matWord_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (I'.length + 1) ↦ Fin N).sum_comp, Fintype.sum_prod_type]
    have hcollapse : ∀ a : Fin N,
        (∑ g : Fin I'.length → Fin N,
          if (Fin.consEquiv fun _ : Fin (I'.length + 1) ↦ Fin N) (a, g)
              ⟨0, Nat.zero_lt_succ _⟩ = x then
            ∏ k : Fin (I'.length + 1),
              A ((μ :: I').get k) ((Fin.consEquiv fun _ : Fin (I'.length + 1) ↦ Fin N) (a, g) k)
                (if hk : k.1 + 1 < I'.length + 1 then
                  (Fin.consEquiv fun _ : Fin (I'.length + 1) ↦ Fin N) (a, g) ⟨k.1 + 1, hk⟩
                else y)
          else 0) =
        if a = x then
          ∑ g : Fin I'.length → Fin N,
            ∏ k : Fin (I'.length + 1),
              A ((μ :: I').get k) (Fin.cons (α := fun _ ↦ Fin N) x g k)
                (if hk : k.1 + 1 < I'.length + 1 then
                  Fin.cons (α := fun _ ↦ Fin N) x g ⟨k.1 + 1, hk⟩
                else y)
        else 0 := fun a ↦ by
      have h0 : ∀ g : Fin I'.length → Fin N,
          (Fin.consEquiv fun _ : Fin (I'.length + 1) ↦ Fin N) (a, g)
            ⟨0, Nat.zero_lt_succ _⟩ = a := fun _ ↦ rfl
      by_cases hax : a = x
      · subst hax
        simp only [h0, ↓reduceIte]
        rfl
      · simp only [h0, hax, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hcollapse]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte]
    rcases eq_or_ne I'.length 0 with h0 | hne
    · obtain rfl : I' = [] := List.eq_nil_of_length_eq_zero h0
      simp [matWord_nil, Matrix.one_apply, mul_ite, Finset.sum_const]
    · simp_rw [matWord_apply_eq_sum_chain A I' _ y,
        dite_eq_right_of_eq_false (eq_false hne), Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (g ⟨0, Nat.pos_of_ne_zero hne⟩)]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Fin.prod_univ_succ]
      congr 1
      · have hlt : (0 : ℕ) + 1 < I'.length + 1 := Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)
        split_ifs with hk
        · rfl
        · exact False.elim (hk hlt)
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.cons_succ]
        refine congrArg (A I'[j.1] (g j)) ?_
        by_cases hj : j.1 + 1 < I'.length
        · have hj' : j.1 + 1 + 1 < I'.length + 1 := Nat.succ_lt_succ hj
          rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj')]
          rfl
        · have hj' : ¬ (j.1 + 1 + 1 < I'.length + 1) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hj')]

/-- Cyclic index expansion of $\mathrm{tr}\, A_I$ along `finRotate I.length` for nonempty words
$I$. -/
theorem trace_matWord_eq_sum_finRotate {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {I : List (Fin d)} (hI : 0 < I.length) :
    (matWord A I).trace =
      ∑ α : Fin I.length → Fin N,
        ∏ k : Fin I.length, A (I.get k) (α k) (α (finRotate I.length k)) := by
  rw [Matrix.trace]
  have hdiag : ∀ x : Fin N, (matWord A I).diag x =
      ∑ f : Fin I.length → Fin N,
        if f ⟨0, hI⟩ = x then
          ∏ k : Fin I.length,
            A (I.get k) (f k) (if hk : k.1 + 1 < I.length then f ⟨k.1 + 1, hk⟩ else x)
        else 0 := fun x ↦ by
    rw [Matrix.diag_apply, matWord_apply_eq_sum_chain A I,
      dite_eq_right_of_eq_false (eq_false hI.ne')]
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (α ⟨0, hI⟩)]
  simp only [Finset.mem_univ, ↓reduceIte]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hrot : finRotate I.length k =
      if hk : k.1 + 1 < I.length then ⟨k.1 + 1, hk⟩ else ⟨0, hI⟩ := by
    by_cases hk : k.1 + 1 < I.length
    · rw [dite_eq_left_of_eq_true (eq_true hk)]
      ext
      rcases I with _ | ⟨hd, tl⟩
      · cases hI
      · dsimp only [List.length_cons] at hk ⊢
        simpa using congrArg Fin.val (finRotate_of_lt (Nat.lt_succ_iff.mp hk))
    · rw [dite_eq_right_of_eq_false (eq_false hk)]
      ext
      rcases I with _ | ⟨hd, tl⟩
      · cases hI
      · dsimp only [List.length_cons] at hk ⊢
        have hlast : k = Fin.last tl.length := Fin.ext (by simp; omega)
        rw [hlast, finRotate_last, Fin.val_zero]
  rw [hrot]
  split_ifs <;> rfl

/-- Vanishing of odd-length GUE one-trace expectations. -/
theorem gueTraceExp_odd_eq_zero {d N : ℕ} {I : List (Fin d)} (hodd : Odd I.length) :
    gueTraceExp d N I = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [gueTraceExp_def, Matrix.trace]
  · have : NeZero N := ⟨hN⟩
    have hpos : 0 < I.length := by obtain ⟨k, hk⟩ := hodd; omega
    rw [gueTraceExp_def]
    have hlhs : (∫ ω, (matWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N) =
        ∫ ω, (∑ α : Fin I.length → Fin N,
          ∏ k : Fin I.length, gueTuple d N ω (I.get k) (α k) (α (finRotate I.length k)))
          ∂gueTupleMeasure d N :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        trace_matWord_eq_sum_finRotate (gueTuple d N ω) hpos)
    rw [hlhs, gue_ribbon_wick]
    have hemp : IsEmpty (PerfectMatching (Fin I.length)) :=
      TauCeti.isEmpty_perfectMatching_of_not_even (by simpa using Nat.not_even_iff_odd.mpr hodd)
    simp

/-- Vanishing of odd-length normalized skew-Hermitian GUE moments. -/
theorem gueMomentFinN_odd_eq_zero {d N : ℕ} {I : List (Fin d)} (hodd : Odd I.length) :
    gueMomentFinN d N I = 0 := by
  rw [gueMomentFinN_eq, gueTraceExp_odd_eq_zero hodd, mul_zero]

private lemma finRotate_permCongr_finCongr {a b : ℕ} (h : a = b) :
    (finCongr h).permCongr (finRotate a) = finRotate b := by
  subst h; ext x; simp

private lemma ribbon_sum_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {d N : ℕ} (e : V ≃ W)
    (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (τ : Perm W) (w : W → Fin d) :
    (∑ α : V → Fin N, ∏ v : V, A (w (e v)) (α v) (α (e.symm (τ (e v))))) =
      ∑ β : W → Fin N, ∏ u : W, A (w u) (β u) (β (τ u)) := by
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin N))).sum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [Equiv.arrowCongr]

private def finZeroPM : PerfectMatching (Fin (2 * 0)) :=
  PerfectMatching.ofInvolutive (f := (1 : Perm (Fin (2 * 0))))
    (fun x ↦ Fin.elim0 x) (fun x ↦ Fin.elim0 x)

private lemma univ_perfectMatching_fin_zero :
    (Finset.univ : Finset (PerfectMatching (Fin (2 * 0)))) = {finZeroPM} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)

/-- Exact finite-$N$ Wick genus expansion for even-length GUE one-trace expectations:
$\frac{1}{N} \langle \mathrm{tr}\, A_I \rangle =
\sum_{\pi \in \mathrm{Pair}(2n)} N^{-2 g(\pi)} \mathbf{1}_{\text{colour-matched}}(\pi)$. -/
theorem gueTraceExp_even_eq_sum_pairGenus {d N n : ℕ} [NeZero N] (I : List (Fin d))
    (hI : I.length = 2 * n) :
    (1 / (N : ℂ)) * gueTraceExp d N I =
      ∑ π : PerfectMatching (Fin (2 * n)),
        if IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π then
          (1 / (N : ℂ)) ^ (2 * pairGenus π)
        else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : I = [] := List.eq_nil_of_length_eq_zero hI
    have hcm : IsColorMatched (fun i : Fin (2 * 0) ↦ ([] : List (Fin d)).get (finCongr hI.symm i))
        finZeroPM := fun i ↦ Fin.elim0 i
    rw [gueTraceExp_nil, one_div_mul_cancel hN, univ_perfectMatching_fin_zero,
      Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcm),
      pairGenus_zero_size, mul_zero, pow_zero]
  · have : NeZero n := ⟨hn.ne'⟩
    have hpos : 0 < I.length := by omega
    let w : Fin (2 * n) → Fin d := fun i ↦ I.get (finCongr hI.symm i)
    have hlhs : gueTraceExp d N I =
        ∫ ω, (∑ β : Fin (2 * n) → Fin N,
          ∏ u : Fin (2 * n), gueTuple d N ω (w u) (β u) (β (finRotate (2 * n) u)))
          ∂gueTupleMeasure d N := by
      rw [gueTraceExp_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [trace_matWord_eq_sum_finRotate (gueTuple d N ω) hpos,
        ← ribbon_sum_congr (finCongr hI) (gueTuple d N ω) (finRotate (2 * n)) w]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      have hrot : (finCongr hI).symm (finRotate (2 * n) (finCongr hI k)) =
          finRotate I.length k := by
        have hperm := finRotate_permCongr_finCongr hI.symm
        have := congrArg (fun p : Perm (Fin I.length) ↦ p k) hperm
        simpa [permCongr_apply] using this
      dsimp only [w]
      rw [hrot]
      simp
    rw [hlhs, gue_ribbon_wick, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    change (1 / (N : ℂ)) * (if IsColorMatched w π then _ else 0) =
      if IsColorMatched w π then _ else 0
    by_cases hcm : IsColorMatched w π
    · simp only [hcm, ↓reduceIte, Fintype.card_fin, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hgen := two_mul_pairGenus_add π
      have hpow : (1 / (N : ℂ)) * ((1 / (N : ℂ)) ^ n * (N : ℂ) ^
            orbitCount (finRotate (2 * n) * π.val)) =
          (1 / (N : ℂ)) ^ (n + 1) * (N : ℂ) ^ orbitCount (finRotate (2 * n) * π.val) := by
        rw [pow_succ']; ring
      rw [hpow, ← hgen, pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel hN, one_pow, mul_one]
    · simp only [hcm, ↓reduceIte, mul_zero]

/-! ### 3. Genus-$g$ Moments and Finite-$N$ Genus Polynomial Identity -/

/-- Genus-$g$ normalized GUE moment $M_{I; g}$: vanishes when $|I|$ is odd, and for $|I| = 2n$
equals $(-1)^n$ times the number of colour-matched pair partitions of genus $g$. -/
def genusMoment (d g : ℕ) (I : List (Fin d)) : ℂ :=
  if h : Even I.length then
    let n := I.length / 2
    have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := h; omega
    (-1 : ℂ) ^ n *
      ((Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
        pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card : ℂ)
  else 0

theorem genusMoment_def (d g : ℕ) (I : List (Fin d)) :
    genusMoment d g I =
      if h : Even I.length then
        let n := I.length / 2
        have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := h; omega
        (-1 : ℂ) ^ n *
          ((Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
            pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card : ℂ)
      else 0 := by
  unfold genusMoment; rfl

/-- Formula for `genusMoment` on an even-length word $|I| = 2n$. -/
theorem genusMoment_even {d g n : ℕ} (I : List (Fin d)) (hI : I.length = 2 * n) :
    genusMoment d g I =
      (-1 : ℂ) ^ n *
        ((Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
          pairGenus π = g ∧
            IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card : ℂ) := by
  have hev : Even I.length := ⟨n, by omega⟩
  rw [genusMoment_def, dite_eq_left_of_eq_true (eq_true hev)]
  let F : ∀ m : ℕ, I.length = 2 * m → ℂ := fun m hm ↦
    (-1 : ℂ) ^ m *
      ((Finset.univ.filter (fun π : PerfectMatching (Fin (2 * m)) ↦
        pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hm.symm i)) π)).card : ℂ)
  have hF : ∀ (m : ℕ) (hm1 : m = n) (hm2 : I.length = 2 * m), F m hm2 = F n hI := by
    rintro m rfl _; rfl
  exact hF (I.length / 2) (by omega) (by obtain ⟨k, hk⟩ := hev; omega)

/-- Vanishing of `genusMoment` on odd-length words. -/
theorem genusMoment_odd {d g : ℕ} {I : List (Fin d)} (hodd : Odd I.length) :
    genusMoment d g I = 0 := by
  rw [genusMoment_def, dite_eq_right_of_eq_false (eq_false (Nat.not_even_iff_odd.mpr hodd))]

@[simp]
theorem genusMoment_nil (d g : ℕ) : genusMoment d g [] = if g = 0 then 1 else 0 := by
  rw [genusMoment_even [] (n := 0) rfl, pow_zero, one_mul, univ_perfectMatching_fin_zero,
    Finset.filter_singleton]
  have hcm : IsColorMatched (fun i : Fin (2 * 0) ↦ ([] : List (Fin d)).get (finCongr rfl i))
      finZeroPM := fun i ↦ Fin.elim0 i
  by_cases hg : g = 0
  · subst hg
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨pairGenus_zero_size finZeroPM, hcm⟩),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦
        False.elim (hg (h.1.symm.trans (pairGenus_zero_size finZeroPM))),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hg h)]
    simp

/-- Exact finite-$N$ genus polynomial expansion of normalized GUE moments:
$M^N_I = \sum_{g = 0}^{\lfloor |I|/2 \rfloor} N^{-2g} M_{I; g}$. -/
theorem gueMomentFinN_eq_sum_genusMoment {d N : ℕ} [NeZero N] (I : List (Fin d)) :
    gueMomentFinN d N I =
      ∑ g ∈ Finset.range (I.length / 2 + 1), ((1 / (N : ℂ)) ^ (2 * g)) * genusMoment d g I := by
  rcases Nat.even_or_odd I.length with heven | hodd
  · let n := I.length / 2
    have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := heven; omega
    have hpowI : Complex.I ^ I.length = (-1 : ℂ) ^ n := by
      rw [hI, pow_mul, Complex.I_sq]
    have hcalc : gueMomentFinN d N I = (-1 : ℂ) ^ n * ((1 / (N : ℂ)) * gueTraceExp d N I) := by
      rw [gueMomentFinN_eq, hpowI]; ring
    rw [hcalc, gueTraceExp_even_eq_sum_pairGenus I hI, Finset.mul_sum]
    have hmaps : ∀ π ∈ (Finset.univ : Finset (PerfectMatching (Fin (2 * n)))),
        pairGenus π ∈ Finset.range (n + 1) := by
      intro π _
      rw [Finset.mem_range]
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · have hzero : ∀ (m : ℕ), m = 0 → ∀ q : PerfectMatching (Fin (2 * m)), pairGenus q = 0 := by
          rintro m rfl q; exact pairGenus_zero_size q
        have hq := hzero n hn0 π
        omega
      · have : NeZero n := ⟨hn.ne'⟩
        have hpos : 0 < orbitCount (finRotate (2 * n) * π.val) := by
          have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
          exact Equiv.Perm.orbitCount_pos _
        have hgen := two_mul_pairGenus_add π
        omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [genusMoment_even I hI]
    simp_rw [mul_ite, mul_zero]
    have hfib : (∑ π ∈ Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
          pairGenus π = g),
        if IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π then
          (-1 : ℂ) ^ n * (1 / (N : ℂ)) ^ (2 * pairGenus π)
        else 0) =
      ∑ π ∈ Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
          pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π),
        ((-1 : ℂ) ^ n * (1 / (N : ℂ)) ^ (2 * g)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext π; simp) fun π hπ ↦ ?_
      rw [(Finset.mem_filter.mp hπ).2.1]
    rw [hfib, Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [gueMomentFinN_odd_eq_zero hodd]
    symm
    exact Finset.sum_eq_zero fun g _ ↦ by rw [genusMoment_odd hodd, mul_zero]

/-! ### 4. Connected Two-Trace Genus Expansion -/

private def sumCongrPM {m₁ m₂ : ℕ}
    (p : PerfectMatching (Fin m₁) × PerfectMatching (Fin m₂)) :
    PerfectMatching (Fin m₁ ⊕ Fin m₂) :=
  PerfectMatching.ofInvolutive (f := Perm.sumCongr p.1.val p.2.val)
    (by rintro (i | j) <;> simp [p.1.apply_apply, p.2.apply_apply])
    (by rintro (i | j) <;> simp [p.1.apply_ne, p.2.apply_ne])

private lemma sumCongrPM_val {m₁ m₂ : ℕ}
    (p : PerfectMatching (Fin m₁) × PerfectMatching (Fin m₂)) :
    (sumCongrPM p).val = Perm.sumCongr p.1.val p.2.val :=
  Equiv.ext fun z ↦ PerfectMatching.ofInvolutive_apply _ _ z

private lemma hR_disc {m₁ m₂ : ℕ}
    (π : {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) // ¬ IsConnectedBipartite π}) (j : Fin m₂) :
    (π.1.val (Sum.inr j)).isRight := by
  rcases h : π.1.val (Sum.inr j) with i | _
  · exact False.elim (π.2 ⟨i, j, π.1.apply_eq_of_apply_eq h⟩)
  · rfl

private lemma hR'_disc {m₁ m₂ : ℕ}
    (π : {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) // ¬ IsConnectedBipartite π}) (i : Fin m₁) :
    ((PerfectMatching.congr (Equiv.sumComm (Fin m₁) (Fin m₂)) π.1).val (Sum.inr i)).isRight := by
  have hL := π.1.isLeft_apply_inl (hR_disc π) i
  rcases h : π.1.val (Sum.inl i) with _ | _
  · simp [h]
  · rw [h] at hL; cases hL

private def splitDisconnectedPM {m₁ m₂ : ℕ}
    (π : {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) // ¬ IsConnectedBipartite π}) :
    PerfectMatching (Fin m₁) × PerfectMatching (Fin m₂) :=
  (π.1.restrictInl (hR_disc π),
    (PerfectMatching.congr (Equiv.sumComm (Fin m₁) (Fin m₂)) π.1).restrictInl (hR'_disc π))

private def disconnectedBipartiteEquiv (m₁ m₂ : ℕ) :
    (PerfectMatching (Fin m₁) × PerfectMatching (Fin m₂)) ≃
      {π : PerfectMatching (Fin m₁ ⊕ Fin m₂) // ¬ IsConnectedBipartite π} where
  toFun p := ⟨sumCongrPM p, by rintro ⟨i, j, h⟩; rw [sumCongrPM_val] at h; simp at h⟩
  invFun := splitDisconnectedPM
  left_inv p := by
    refine Prod.ext (Subtype.ext (Equiv.ext fun i ↦ ?_)) (Subtype.ext (Equiv.ext fun j ↦ ?_))
    · apply @Sum.inl_injective (Fin m₁) (Fin m₂)
      dsimp only [splitDisconnectedPM]
      rw [TauCeti.PerfectMatching.inl_restrictInl_val, sumCongrPM_val]; rfl
    · apply @Sum.inl_injective (Fin m₂) (Fin m₁)
      dsimp only [splitDisconnectedPM]
      rw [TauCeti.PerfectMatching.inl_restrictInl_val]
      simp [sumCongrPM_val]
  right_inv π := by
    apply Subtype.ext; apply Subtype.ext; ext z
    rw [sumCongrPM_val]
    rcases z with i | j
    · dsimp only [Perm.sumCongr_apply, Sum.map_inl, splitDisconnectedPM]
      exact TauCeti.PerfectMatching.inl_restrictInl_val _ _ i
    · dsimp only [Perm.sumCongr_apply, Sum.map_inr, splitDisconnectedPM]
      have h := TauCeti.PerfectMatching.inl_restrictInl_val
        (PerfectMatching.congr (Equiv.sumComm (Fin m₁) (Fin m₂)) π.1) (hR'_disc π) j
      simp only [PerfectMatching.congr_val_apply, Equiv.sumComm_symm, Equiv.sumComm_apply] at h
      exact (Equiv.sumComm (Fin m₁) (Fin m₂)).injective h

/-- For every connected bipartite matching $\pi$ on `Fin m₁ ⊕ Fin m₂`,
$2 h(\pi) + c(\tau_{m_1, m_2} \sigma_\pi) = (m_1 + m_2) / 2$. -/
theorem two_mul_bipartiteGenus_add {m₁ m₂ : ℕ}
    {π : PerfectMatching (Fin m₁ ⊕ Fin m₂)} (hconn : IsConnectedBipartite π) :
    2 * bipartiteGenus π + orbitCount (bipartiteCycle m₁ m₂ * π.val) = (m₁ + m₂) / 2 := by
  obtain ⟨i₀, j₀, hij₀⟩ := hconn
  have hm1 : 0 < m₁ := Fin.pos i₀
  have hm2 : 0 < m₂ := Fin.pos j₀
  have heven : Even (m₁ + m₂) := by
    simpa using TauCeti.even_card_of_nonempty_perfectMatching (Fin m₁ ⊕ Fin m₂) ⟨π⟩
  have horb_pi : 2 * orbitCount π.val = m₁ + m₂ := by
    simpa using π.prop.two_mul_orbitCount
  have horb_cyc : orbitCount (bipartiteCycle m₁ m₂) = 2 := by
    rw [bipartiteCycle_def, Perm.orbitCount_sumCongr, TauCeti.orbitCount_finRotate,
      TauCeti.orbitCount_finRotate,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hm1.ne' h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hm2.ne' h)]
  let H := Subgroup.closure ({π.val, bipartiteCycle m₁ m₂} : Set (Perm (Fin m₁ ⊕ Fin m₂)))
  have hpiH : π.val ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hcycH : bipartiteCycle m₁ m₂ ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hsub : Subsingleton (MulAction.orbitRel.Quotient H (Fin m₁ ⊕ Fin m₂)) := by
    have horb : ∀ z : Fin m₁ ⊕ Fin m₂, z ∈ MulAction.orbit H (Sum.inl i₀) := by
      rintro (i | j)
      · have hle1 : orbitCount (finRotate m₁) ≤ 1 := by
          rw [TauCeti.orbitCount_finRotate]; split_ifs <;> omega
        obtain ⟨k, hk⟩ := (TauCeti.orbitCount_le_one_iff.mp hle1) i₀ i
        refine ⟨⟨bipartiteCycle m₁ m₂ ^ k, zpow_mem hcycH k⟩, ?_⟩
        change ((bipartiteCycle m₁ m₂ ^ k) (Sum.inl i₀)) = Sum.inl i
        rw [bipartiteCycle_def, Perm.sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl, hk]
      · have hle2 : orbitCount (finRotate m₂) ≤ 1 := by
          rw [TauCeti.orbitCount_finRotate]; split_ifs <;> omega
        obtain ⟨k, hk⟩ := (TauCeti.orbitCount_le_one_iff.mp hle2) j₀ j
        refine ⟨⟨(bipartiteCycle m₁ m₂ ^ k) * π.val, mul_mem (zpow_mem hcycH k) hpiH⟩, ?_⟩
        change ((bipartiteCycle m₁ m₂ ^ k) (π.val (Sum.inl i₀))) = Sum.inr j
        rw [hij₀, bipartiteCycle_def, Perm.sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr, hk]
    refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound ?_⟩
    exact @Setoid.trans _ (MulAction.orbitRel H (Fin m₁ ⊕ Fin m₂)) x (Sum.inl i₀) y
      (horb x) (@Setoid.symm _ (MulAction.orbitRel H (Fin m₁ ⊕ Fin m₂)) _ _ (horb y))
  have hne_q : Nonempty (MulAction.orbitRel.Quotient H (Fin m₁ ⊕ Fin m₂)) := ⟨⟦Sum.inl i₀⟧⟩
  have hcard_q : Nat.card (MulAction.orbitRel.Quotient H (Fin m₁ ⊕ Fin m₂)) = 1 :=
    @Nat.card_unique _ hne_q hsub
  have hineq := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le π.val
    (bipartiteCycle m₁ m₂)
  simp only [Nat.card_sum, Nat.card_fin] at hineq
  rw [hcard_q, horb_cyc] at hineq
  have hle : orbitCount (bipartiteCycle m₁ m₂ * π.val) ≤ (m₁ + m₂) / 2 := by omega
  have hs_prod := Perm.sign_eq_neg_one_pow_card_sub_orbitCount (bipartiteCycle m₁ m₂ * π.val)
  have hs_cyc := Perm.sign_eq_neg_one_pow_card_sub_orbitCount (bipartiteCycle m₁ m₂)
  have hs_pi := Perm.sign_eq_neg_one_pow_card_sub_orbitCount π.val
  simp only [Fintype.card_sum, Fintype.card_fin, horb_cyc] at hs_prod hs_cyc hs_pi
  rw [Perm.sign_mul, hs_cyc, hs_pi, ← pow_add] at hs_prod
  have hpow_iff : ∀ a b : ℕ, ((-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) ↔ a % 2 = b % 2 := fun a b ↦ by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
  have hmod := (hpow_iff _ _).mp hs_prod
  have hdvd : 2 ∣ ((m₁ + m₂) / 2 - orbitCount (bipartiteCycle m₁ m₂ * π.val)) := by
    obtain ⟨m, hm⟩ := heven; omega
  rw [bipartiteGenus_def, Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]

/-- Exact finite-$N$ connected two-trace Wick genus expansion: disconnected matchings cancel
against $\langle \mathrm{tr}\, A_K \rangle \langle \mathrm{tr}\, A_L \rangle$, leaving connected
bipartite matchings weighted by $N^{-2 h(\pi)}$. -/
theorem gueTwoTraceConnExp_eq_sum_bipartiteGenus {d N : ℕ} [NeZero N]
    (K L : List (Fin d)) :
    gueTwoTraceConnExp d N K L =
      ∑ π : PerfectMatching (Fin K.length ⊕ Fin L.length),
        if IsConnectedBipartite π ∧ IsColorMatched (Sum.elim K.get L.get) π then
          (1 / (N : ℂ)) ^ (2 * bipartiteGenus π)
        else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases eq_or_ne K.length 0 with hK0 | hK
  · obtain rfl : K = [] := List.eq_nil_of_length_eq_zero hK0
    have hlhs : gueTwoTraceConnExp d N [] L = 0 := by
      rw [gueTwoTraceConnExp_def, gueTwoTraceExp_def, gueTraceExp_nil, gueTraceExp_def,
        ← integral_const_mul]
      simp
    rw [hlhs]
    symm
    exact Finset.sum_eq_zero fun π _ ↦ by
      have hnc : ¬ IsConnectedBipartite π := fun ⟨i, _⟩ ↦ Fin.elim0 i
      simp [hnc]
  · rcases eq_or_ne L.length 0 with hL0 | hL
    · obtain rfl : L = [] := List.eq_nil_of_length_eq_zero hL0
      have hlhs : gueTwoTraceConnExp d N K [] = 0 := by
        rw [gueTwoTraceConnExp_def, gueTwoTraceExp_def, gueTraceExp_nil, gueTraceExp_def,
          ← integral_mul_const]
        simp
      rw [hlhs]
      symm
      exact Finset.sum_eq_zero fun π _ ↦ by
        have hnc : ¬ IsConnectedBipartite π := fun ⟨_, j, _⟩ ↦ Fin.elim0 j
        simp [hnc]
    · have hKp : 0 < K.length := Nat.pos_of_ne_zero hK
      have hLp : 0 < L.length := Nat.pos_of_ne_zero hL
      let m₁ := K.length
      let m₂ := L.length
      have h2 : gueTwoTraceExp d N K L =
          ∑ π : PerfectMatching (Fin m₁ ⊕ Fin m₂),
            if IsColorMatched (Sum.elim K.get L.get) π then
              (1 / (N : ℂ)) ^ ((m₁ + m₂) / 2) *
                (N : ℂ) ^ orbitCount (bipartiteCycle m₁ m₂ * π.val)
            else 0 := by
        rw [gueTwoTraceExp_def]
        have hae : ∀ ω, (matWord (gueTuple d N ω) K).trace * (matWord (gueTuple d N ω) L).trace =
            ∑ α : Fin m₁ ⊕ Fin m₂ → Fin N,
              ∏ v : Fin m₁ ⊕ Fin m₂,
                gueTuple d N ω (Sum.elim K.get L.get v) (α v) (α (bipartiteCycle m₁ m₂ v)) := by
          intro ω
          rw [trace_matWord_eq_sum_finRotate (gueTuple d N ω) hKp,
            trace_matWord_eq_sum_finRotate (gueTuple d N ω) hLp, Finset.sum_mul_sum,
            (Fintype.sum_prod_type (fun p : (Fin m₁ → Fin N) × (Fin m₂ → Fin N) ↦
              (∏ k : Fin m₁, gueTuple d N ω (K.get k) (p.1 k) (p.1 (finRotate m₁ k))) *
                ∏ k : Fin m₂, gueTuple d N ω (L.get k) (p.2 k) (p.2 (finRotate m₂ k)))).symm,
            ← (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) (Fin N)).sum_comp]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Fintype.prod_sum_type]
          rfl
        rw [integral_congr_ae (Filter.Eventually.of_forall hae), gue_ribbon_wick]
        simp [m₁, m₂]
      have h1K : gueTraceExp d N K =
          ∑ π₁ : PerfectMatching (Fin m₁),
            if IsColorMatched K.get π₁ then
              (1 / (N : ℂ)) ^ (m₁ / 2) * (N : ℂ) ^ orbitCount (finRotate m₁ * π₁.val)
            else 0 := by
        rw [gueTraceExp_def, integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          trace_matWord_eq_sum_finRotate (gueTuple d N ω) hKp), gue_ribbon_wick]
        simp [m₁]
      have h1L : gueTraceExp d N L =
          ∑ π₂ : PerfectMatching (Fin m₂),
            if IsColorMatched L.get π₂ then
              (1 / (N : ℂ)) ^ (m₂ / 2) * (N : ℂ) ^ orbitCount (finRotate m₂ * π₂.val)
            else 0 := by
        rw [gueTraceExp_def, integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          trace_matWord_eq_sum_finRotate (gueTuple d N ω) hLp), gue_ribbon_wick]
        simp [m₂]
      have hdisc : gueTraceExp d N K * gueTraceExp d N L =
          ∑ π : PerfectMatching (Fin m₁ ⊕ Fin m₂),
            if ¬ IsConnectedBipartite π then
              if IsColorMatched (Sum.elim K.get L.get) π then
                (1 / (N : ℂ)) ^ ((m₁ + m₂) / 2) *
                  (N : ℂ) ^ orbitCount (bipartiteCycle m₁ m₂ * π.val)
              else 0
            else 0 := by
        symm
        rw [← Finset.sum_filter,
          Finset.sum_subtype (Finset.univ.filter fun π : PerfectMatching (Fin m₁ ⊕ Fin m₂) ↦
            ¬ IsConnectedBipartite π) (p := fun π ↦ ¬ IsConnectedBipartite π) (fun _ ↦ by simp)
            (fun π ↦ if IsColorMatched (Sum.elim K.get L.get) π then
              (1 / (N : ℂ)) ^ ((m₁ + m₂) / 2) *
                (N : ℂ) ^ orbitCount (bipartiteCycle m₁ m₂ * π.val)
              else 0),
          ← (disconnectedBipartiteEquiv m₁ m₂).sum_comp, h1K, h1L, Finset.sum_mul_sum,
          (Fintype.sum_prod_type (fun p : PerfectMatching (Fin m₁) × PerfectMatching (Fin m₂) ↦
            (if IsColorMatched K.get p.1 then
              (1 / (N : ℂ)) ^ (m₁ / 2) * (N : ℂ) ^ orbitCount (finRotate m₁ * p.1.val) else 0) *
            (if IsColorMatched L.get p.2 then
              (1 / (N : ℂ)) ^ (m₂ / 2) * (N : ℂ) ^ orbitCount (finRotate m₂ * p.2.val)
              else 0))).symm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hval : ((disconnectedBipartiteEquiv m₁ m₂ p).1).val =
            Perm.sumCongr p.1.val p.2.val := sumCongrPM_val p
        have hcm_iff : IsColorMatched (Sum.elim K.get L.get)
              (disconnectedBipartiteEquiv m₁ m₂ p).1 ↔
            IsColorMatched K.get p.1 ∧ IsColorMatched L.get p.2 := by
          simp only [isColorMatched_iff, Sum.forall, hval, Perm.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
        have he₁ : Even m₁ := by
          simpa using TauCeti.even_card_of_nonempty_perfectMatching (Fin m₁) ⟨p.1⟩
        have he₂ : Even m₂ := by
          simpa using TauCeti.even_card_of_nonempty_perfectMatching (Fin m₂) ⟨p.2⟩
        have hdiv : (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 := by
          obtain ⟨a, ha⟩ := he₁; obtain ⟨b, hb⟩ := he₂; omega
        have hmul_cyc : bipartiteCycle m₁ m₂ * Perm.sumCongr p.1.val p.2.val =
            Perm.sumCongr (finRotate m₁ * p.1.val) (finRotate m₂ * p.2.val) := by
          ext (i | j) <;> simp
        have horb : orbitCount (bipartiteCycle m₁ m₂ *
              ((disconnectedBipartiteEquiv m₁ m₂ p).1).val) =
            orbitCount (finRotate m₁ * p.1.val) + orbitCount (finRotate m₂ * p.2.val) := by
          rw [hval, hmul_cyc, Perm.orbitCount_sumCongr]
        by_cases hc : IsColorMatched K.get p.1 ∧ IsColorMatched L.get p.2
        · simp only [hc.1, hc.2, hcm_iff.mpr hc, ↓reduceIte, hdiv, horb, pow_add]
          ring
        · simp only [hcm_iff.not.mpr hc, ↓reduceIte]
          rcases not_and_or.mp hc with h1 | h2
          · simp [h1]
          · simp [h2]
      rw [gueTwoTraceConnExp_def, h2, hdisc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      by_cases hconn : IsConnectedBipartite π
      · simp only [hconn, not_true_eq_false, ↓reduceIte, sub_zero, true_and]
        by_cases hcm : IsColorMatched (Sum.elim K.get L.get) π
        · simp only [hcm, ↓reduceIte]
          rw [← two_mul_bipartiteGenus_add hconn, pow_add, mul_assoc, ← mul_pow,
            one_div_mul_cancel hN, one_pow, mul_one]
        · simp only [hcm, ↓reduceIte]
      · simp [hconn]

/-- Connected genus-$h$ two-trace moment $M^{\mathrm{conn}}_{K; L; h}$. -/
def connGenusMoment (d h : ℕ) (K L : List (Fin d)) : ℂ :=
  Complex.I ^ (K.length + L.length) *
    ((Finset.univ.filter (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
      IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
        IsColorMatched (Sum.elim K.get L.get) π)).card : ℂ)

theorem connGenusMoment_def (d h : ℕ) (K L : List (Fin d)) :
    connGenusMoment d h K L =
      Complex.I ^ (K.length + L.length) *
        ((Finset.univ.filter (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
          IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
            IsColorMatched (Sum.elim K.get L.get) π)).card : ℂ) := by
  unfold connGenusMoment; rfl

/-- Exact finite-$N$ genus polynomial expansion of connected two-trace moments:
$M^{\mathrm{conn}}_{K; L} = \sum_{h = 0}^{\lfloor (|K| + |L|) / 4 \rfloor}
N^{-2h} M^{\mathrm{conn}}_{K; L; h}$. -/
theorem gueConnMomentFinN_eq_sum_connGenusMoment {d N : ℕ} [NeZero N] (K L : List (Fin d)) :
    gueConnMomentFinN d N K L =
      ∑ h ∈ Finset.range ((K.length + L.length) / 4 + 1),
        ((1 / (N : ℂ)) ^ (2 * h)) * connGenusMoment d h K L := by
  rw [gueConnMomentFinN_def, gueTwoTraceConnExp_eq_sum_bipartiteGenus, Finset.mul_sum]
  have hmaps : ∀ π ∈ (Finset.univ : Finset (PerfectMatching (Fin K.length ⊕ Fin L.length))),
      bipartiteGenus π ∈ Finset.range ((K.length + L.length) / 4 + 1) := by
    intro π _
    rw [Finset.mem_range, bipartiteGenus_def]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [connGenusMoment_def]
  simp_rw [mul_ite, mul_zero]
  have hfib : (∑ π ∈ Finset.univ.filter
        (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦ bipartiteGenus π = h),
      if IsConnectedBipartite π ∧ IsColorMatched (Sum.elim K.get L.get) π then
        Complex.I ^ (K.length + L.length) * (1 / (N : ℂ)) ^ (2 * bipartiteGenus π)
      else 0) =
    ∑ π ∈ Finset.univ.filter
        (fun π : PerfectMatching (Fin K.length ⊕ Fin L.length) ↦
          IsConnectedBipartite π ∧ bipartiteGenus π = h ∧
            IsColorMatched (Sum.elim K.get L.get) π),
      (Complex.I ^ (K.length + L.length) * (1 / (N : ℂ)) ^ (2 * h)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext π; simp [and_left_comm]) fun π hπ ↦ ?_
    rw [(Finset.mem_filter.mp hπ).2.2.1]
  rw [hfib, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### 5. Planar Moments, Growth Bound, Large-$N$ Limit, and Planar Schwinger--Dyson -/

/-- Planar (genus-$0$) GUE moment $M_I = M_{I; 0}$. -/
def planarMoment (d : ℕ) (I : List (Fin d)) : ℂ :=
  genusMoment d 0 I

theorem planarMoment_def (d : ℕ) (I : List (Fin d)) :
    planarMoment d I = genusMoment d 0 I := by
  unfold planarMoment; rfl

@[simp]
theorem planarMoment_nil (d : ℕ) : planarMoment d [] = 1 := by
  simp [planarMoment_def]

/-- Odd-length planar moments vanish. -/
theorem planarMoment_odd {d : ℕ} {I : List (Fin d)} (hodd : Odd I.length) :
    planarMoment d I = 0 := by
  rw [planarMoment_def, genusMoment_odd hodd]

/-- Even-length planar moments count colour-matched noncrossing pair partitions:
$M_I = (-1)^n \#\{\pi \in \mathrm{NC}_2(2n) \mid \text{colour-matched}\}$. -/
theorem planarMoment_even_eq_nc2 {d n : ℕ} (I : List (Fin d)) (hI : I.length = 2 * n) :
    planarMoment d I =
      (-1 : ℂ) ^ n *
        ((Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
          π.val.IsNoncrossingMatching ∧
            IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card : ℂ) := by
  rw [planarMoment_def, genusMoment_even I hI]
  congr 3
  ext π
  simp [pairGenus_eq_zero_iff]

/-- Exponential growth bound on planar moments: $|M_I| \le 2^{|I|}$. -/
theorem norm_planarMoment_le (d : ℕ) (I : List (Fin d)) :
    ‖planarMoment d I‖ ≤ (2 : ℝ) ^ I.length := by
  rcases Nat.even_or_odd I.length with heven | hodd
  · let n := I.length / 2
    have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := heven; omega
    rw [planarMoment_def, genusMoment_even I hI, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hsub : (Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
        pairGenus π = 0 ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card ≤
      Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0} := by
      calc (Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
              pairGenus π = 0 ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card
          ≤ (Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = 0)).card :=
            Finset.card_le_card fun π hπ ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ π, (Finset.mem_filter.mp hπ).2.1⟩
        _ = Fintype.card {π : PerfectMatching (Fin (2 * n)) // pairGenus π = 0} :=
            (Fintype.card_subtype _).symm
    have hcard : (Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦
        pairGenus π = 0 ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π)).card ≤
      2 ^ I.length := by
      calc _ ≤ 4 ^ n := hsub.trans (card_pairGenus_zero_le n)
        _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
        _ = 2 ^ I.length := by rw [hI]
    exact_mod_cast hcard
  · rw [planarMoment_odd hodd, norm_zero]
    positivity

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_pow_one_div_nat (m : ℕ) (c : ℕ → ℂ) :
    Tendsto (fun N : ℕ ↦ ∑ g ∈ Finset.range (m + 1), ((1 / (N : ℂ)) ^ (2 * g)) * c g)
      atTop (𝓝 (c 0)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 / (N : ℂ))) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum : (fun N : ℕ ↦ ∑ g ∈ Finset.range (m + 1), ((1 / (N : ℂ)) ^ (2 * g)) * c g) =
      fun N : ℕ ↦ c 0 + ∑ g ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * (g + 1))) * c (g + 1) := by
    ext N
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsum]
  have htail : Tendsto
      (fun N : ℕ ↦ ∑ g ∈ Finset.range m, ((1 / (N : ℂ)) ^ (2 * (g + 1))) * c (g + 1))
      atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _g ∈ Finset.range m, (0 : ℂ) by simp]
    refine tendsto_sum_finset (Finset.range m) fun g _ ↦ ?_
    simpa [zero_pow (by omega : 2 * (g + 1) ≠ 0)] using
      (h1.pow (2 * (g + 1))).mul_const (c (g + 1))
  simpa only [add_zero] using (tendsto_const_nhds (x := c 0)).add htail

/-- Large-$N$ convergence of normalized finite-$N$ GUE moments to planar moments:
$\lim_{N \to \infty} M^N_I = M_I$. -/
theorem tendsto_gueMomentFinN (d : ℕ) (I : List (Fin d)) :
    Tendsto (fun N : ℕ ↦ gueMomentFinN d N I) atTop (𝓝 (planarMoment d I)) := by
  rw [planarMoment_def]
  refine (tendsto_sum_pow_one_div_nat (I.length / 2) (genusMoment d · I)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  exact (gueMomentFinN_eq_sum_genusMoment I).symm

/-- Large-$N$ convergence of connected two-trace correlators to their planar (genus-$0$) part. -/
theorem tendsto_gueConnMomentFinN (d : ℕ) (K L : List (Fin d)) :
    Tendsto (fun N : ℕ ↦ gueConnMomentFinN d N K L) atTop (𝓝 (connGenusMoment d 0 K L)) := by
  refine (tendsto_sum_pow_one_div_nat ((K.length + L.length) / 4)
    (connGenusMoment d · K L)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  exact (gueConnMomentFinN_eq_sum_connGenusMoment K L).symm

/-- Planar Schwinger--Dyson recursion:
$M_{I\mu} = -\sum_{I = K \mu L} M_K M_L$. -/
theorem planarMoment_sd (d : ℕ) (I : List (Fin d)) (μ : Fin d) :
    planarMoment d (I ++ [μ]) =
      -∑ k : Fin I.length,
        if I.get k = μ then
          planarMoment d (I.take k.1) * planarMoment d (I.drop (k.1 + 1))
        else 0 := by
  have hlhs := tendsto_gueMomentFinN d (I ++ [μ])
  have hinv2 : Tendsto (fun N : ℕ ↦ (1 / (N : ℂ) ^ 2)) atTop (𝓝 0) := by
    simpa [_root_.one_div_pow] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).pow 2
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ -∑ k : Fin I.length,
        if I.get k = μ then
          gueMomentFinN d N (I.take k.1) * gueMomentFinN d N (I.drop (k.1 + 1)) +
            (1 / (N : ℂ) ^ 2) * gueConnMomentFinN d N (I.take k.1) (I.drop (k.1 + 1))
        else 0)
      atTop
      (𝓝 (-∑ k : Fin I.length,
        if I.get k = μ then
          planarMoment d (I.take k.1) * planarMoment d (I.drop (k.1 + 1))
        else 0)) := by
    refine Tendsto.neg (tendsto_sum_finset Finset.univ fun k _ ↦ ?_)
    by_cases hk : I.get k = μ
    · simp only [hk, ↓reduceIte]
      rw [← add_zero (planarMoment d (I.take k.1) * planarMoment d (I.drop (k.1 + 1)))]
      refine ((tendsto_gueMomentFinN d (I.take k.1)).mul
        (tendsto_gueMomentFinN d (I.drop (k.1 + 1)))).add ?_
      simpa using hinv2.mul (tendsto_gueConnMomentFinN d (I.take k.1) (I.drop (k.1 + 1)))
    · simp only [hk, ↓reduceIte]
      exact tendsto_const_nhds
  have hev : (fun N : ℕ ↦ gueMomentFinN d N (I ++ [μ])) =ᶠ[atTop]
      fun N : ℕ ↦ -∑ k : Fin I.length,
        if I.get k = μ then
          gueMomentFinN d N (I.take k.1) * gueMomentFinN d N (I.drop (k.1 + 1)) +
            (1 / (N : ℂ) ^ 2) * gueConnMomentFinN d N (I.take k.1) (I.drop (k.1 + 1))
        else 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    exact gueMomentFinN_sd I μ
  exact tendsto_nhds_unique hlhs (hrhs_lim.congr' hev.symm)

end

end Papers.arxiv_2608_02861
