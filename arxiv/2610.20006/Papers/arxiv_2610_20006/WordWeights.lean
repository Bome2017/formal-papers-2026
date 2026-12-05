module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.TransferMatrix
public import Papers.arxiv_2610_20006.EventSequences
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision

import Mathlib.Tactic.Ring

/-!
# Scalar Period Weights, Count Polynomials, and Count-Class Invisibility

Formalizes the algebraic weight theory of closed event sequences from Sections 7.2--7.3 of
Behtash and Kamata (`arXiv:2610.20006v1`):

* Scalar period weight `wordPeriod` and exact identification with `TransferMatrix.eventPathWeight`
  and `channelOpProd` along any closed event sequence (`eq:rawWordWeight`,
  `eq:physicalChannelTelescopingPhysics`).
* Reduced scalar weight `wordPeriod_reduced`, sign derivation `wordSignDerivation`, and formal
  count polynomial `perPoly` in $\mathbb{Q}[B_e, z_v]$ (`eq:reducedWordWeight`--
  `eq:countPolynomial`).
* Exact count-signature resolution theorem `perPoly_eq_iff_countSignature_eq`: two closed event
  sequences yield identical polynomials $\mathrm{Per}_w(\mathbf{B}, \mathbf{z})$ if and only if
  their count signatures $(\mathbf{k}, \mathbf{R}, \mathbf{X})$ agree (`subsec:wordWeights`).
* Rooted normalized weight `piWeight`, formal polynomial `piWeightPoly`, count-class finset
  $W_\sigma$, and zero-sum invisibility `sum_piWeight_eq_zero_of_countClass`
  (`eq:PiPhysics`, `eq:invisibleCombination`).

## Source correspondence

`arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`: Section 7.2 (`subsec:wordWeights`,
Eqs. `eq:rawWordWeight`--`eq:countPolynomial`) and Section 7.3 (`subsec:projection`,
Eqs. `eq:PiPhysics`, `eq:invisibleCombination`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20006

open Finset

section WordPeriodAndResolution

variable {N : ℕ}

/-- Scalar period weight $\mathrm{Per}_w = \mathbf{B}^{\mathbf{k}(w)} i^{R(w)}
\prod_v u_v^{R_v(w)} r_v^{X_v(w)}$ (`eq:rawWordWeight`). -/
@[expose]
def wordPeriod {R : Type*} [CommRing R] (imag : R) (u r : Fin N → R) (B : Fin (N - 1) → R)
    (w : ClosedEventSeq N) : R :=
  (∏ e : Fin (N - 1), B e ^ w.barrierCount e) * imag ^ w.totalReflCount *
    ∏ v : Fin N, u v ^ w.reflCount v * r v ^ w.transCount v

theorem wordPeriod_def {R : Type*} [CommRing R] (imag : R) (u r : Fin N → R)
    (B : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    wordPeriod imag u r B w =
      (∏ e : Fin (N - 1), B e ^ w.barrierCount e) * imag ^ w.totalReflCount *
        ∏ v : Fin N, u v ^ w.reflCount v * r v ^ w.transCount v := rfl

private theorem eventPathWeight_append_closed {R : Type*} [CommRing R]
    (T : Matrix (OrientedEvent N) (OrientedEvent N) R) (d₀ : OrientedEvent N)
    (L₁ L₂ : List (OrientedEvent N)) :
    eventPathWeight T d₀ (L₁ ++ L₂) =
      eventPathWeight T d₀ L₁ * eventPathWeight T (L₁.getLastD d₀) L₂ := by
  induction L₁ generalizing d₀ with
  | nil => simp [eventPathWeight_nil]
  | cons d₁ rest ih =>
    rw [List.cons_append, eventPathWeight_cons, eventPathWeight_cons, ih d₁, mul_assoc]
    cases rest <;> rfl

private theorem getLastD_append_single {α : Type*} (L : List α) (a d : α) :
    (L ++ [a]).getLastD d = a := by
  induction L generalizing d with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.getLastD_cons, ih x]

private theorem eventPathWeight_ofFn_closed {R : Type*} [CommRing R]
    (T : Matrix (OrientedEvent N) (OrientedEvent N) R)
    (m : ℕ) (f : Fin (m + 1) → OrientedEvent N) :
    eventPathWeight T (f 0) (List.ofFn fun k : Fin m ↦ f k.succ) =
      (∏ k : Fin m, T (f k.castSucc) (f k.succ)) ∧
    (List.ofFn fun k : Fin m ↦ f k.succ).getLastD (f 0) = f (Fin.last m) := by
  induction m with
  | zero => simp [eventPathWeight_nil]
  | succ m ih =>
    obtain ⟨hw, hl⟩ := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at hw hl
    rw [show (List.ofFn fun k : Fin (m + 1) ↦ f k.succ) =
        (List.ofFn fun k : Fin m ↦ f k.castSucc.succ) ++ [f (Fin.last (m + 1))] by
      rw [List.ofFn_succ']; simp [Fin.succ_last]]
    exact ⟨by rw [eventPathWeight_append_closed, hw, hl, eventPathWeight_cons,
        eventPathWeight_nil, mul_one, Fin.prod_univ_castSucc]; rfl,
      by rw [getLastD_append_single]⟩

/-- **Transfer-Matrix Event-Path Match** (`eq:rawWordWeight`): multiplying `transferMatrix` entries
along any closed event sequence `w` yields `wordPeriod imag u r (fun e ↦ b e ^ 2) w`. -/
theorem eventPathWeight_transferMatrix_eq_wordPeriod {R : Type*} [CommRing R]
    (imag : R) (u r : Fin N → R) (b : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    eventPathWeight (transferMatrix imag u r b) w.firstEvent w.eventCycleTail =
      wordPeriod imag u r (fun e ↦ b e ^ 2) w := by
  set L := w.wells.length
  have hL : 0 < L := w.length_pos
  let m := L - 1
  have hm : L = m + 1 := (Nat.sub_add_cancel hL).symm
  let f : Fin (m + 1) → OrientedEvent N := fun k ↦ w.eventAt ⟨k.val, by omega⟩
  have hevents : w.events.tail = List.ofFn fun k : Fin m ↦ f k.succ := by
    have hofFn : w.events = List.ofFn f := by
      rw [ClosedEventSeq.events_def]
      refine List.ext_getElem (by simpa using hm) fun i h1 h2 ↦ ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
    rw [hofFn, List.ofFn_succ, List.tail_cons]
  obtain ⟨hw, hl⟩ := eventPathWeight_ofFn_closed (transferMatrix imag u r b) m f
  have hf0 : f 0 = w.firstEvent := rfl
  rw [ClosedEventSeq.eventCycleTail_def, hevents, eventPathWeight_append_closed, ← hf0, hw, hl,
    eventPathWeight_cons, eventPathWeight_nil, mul_one]
  have hprod_cyc : (∏ k : Fin m, transferMatrix imag u r b (f k.castSucc) (f k.succ)) *
      transferMatrix imag u r b (f (Fin.last m)) (f 0) =
      ∏ j : Fin L, transferMatrix imag u r b (w.eventAt (w.prevIdx j)) (w.eventAt j) := by
    have hbij : (∏ j : Fin L, transferMatrix imag u r b (w.eventAt (w.prevIdx j)) (w.eventAt j)) =
        ∏ i : Fin L, transferMatrix imag u r b (w.eventAt i) (w.eventAt (w.nextIdx i)) := by
      refine Finset.prod_bij (fun j _ ↦ w.prevIdx j) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by simpa [w.nextIdx_prevIdx] using congrArg w.nextIdx h)
        (fun i _ ↦ ⟨w.nextIdx i, Finset.mem_univ _, w.prevIdx_nextIdx i⟩)
        (fun j _ ↦ by rw [w.nextIdx_prevIdx])
    rw [hbij]
    have hreidx : (∏ i : Fin L,
        transferMatrix imag u r b (w.eventAt i) (w.eventAt (w.nextIdx i))) =
        (∏ k : Fin m, transferMatrix imag u r b (f k.castSucc) (f k.succ)) *
          transferMatrix imag u r b (f (Fin.last m)) (f 0) := by
      rw [show (∏ i : Fin L,
          transferMatrix imag u r b (w.eventAt i) (w.eventAt (w.nextIdx i))) =
          ∏ k : Fin (m + 1), transferMatrix imag u r b (f k)
            (w.eventAt (w.nextIdx ⟨k.val, by omega⟩)) by
        refine Finset.prod_bij (fun i _ ↦ (⟨i.val, hm ▸ i.isLt⟩ : Fin (m + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h))
          (fun k _ ↦ ⟨⟨k.val, hm.symm ▸ k.isLt⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl), Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only [f]; congr 2; apply Fin.ext; rw [ClosedEventSeq.nextIdx_val]
        change (k.val + 1) % L = k.val + 1
        exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
      · dsimp only [f]; congr 2; apply Fin.ext; rw [ClosedEventSeq.nextIdx_val]
        change (m + 1) % L = 0
        rw [← hm, Nat.mod_self]
    exact hreidx.symm
  rw [hprod_cyc]
  have hterm : ∀ j : Fin L,
      transferMatrix imag u r b (w.eventAt (w.prevIdx j)) (w.eventAt j) =
        b (w.eventAt j).barrier *
          (if w.IsReflAt j then imag * u (w.wellAt j.val) else r (w.wellAt j.val)) := fun j ↦ by
    have hc : (w.eventAt (w.prevIdx j)).targetWell = (w.eventAt j).sourceWell :=
      w.eventAt_consecutive j
    have htw : (w.eventAt j).sourceWell = w.wellAt j.val := w.sourceWell_eventAt j
    rw [transferMatrix_apply, ite_eq_left hc]
    simp only [OrientedEvent.isConsecutive_targetWell_eq_sourceWell_iff (w.eventAt_consecutive j),
      ← w.isReflAt_iff_event_reverse, ← htw, hc]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hb : (∏ j : Fin L, b (w.eventAt j).barrier) =
      ∏ e : Fin (N - 1), (b e ^ 2) ^ w.barrierCount e := by
    rw [← Finset.prod_fiberwise Finset.univ (fun j ↦ (w.eventAt j).barrier)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Finset.prod_congr rfl fun j hj ↦ congrArg b (Finset.mem_filter.mp hj).2,
      Finset.prod_const]
    change b e ^ (w.totalBarrierCrossings e) = _
    rw [← w.two_mul_barrierCount_eq_total e, pow_mul]
  have hu : (∏ j : Fin L,
      if w.IsReflAt j then imag * u (w.wellAt j.val) else r (w.wellAt j.val)) =
      imag ^ w.totalReflCount * ∏ v : Fin N, u v ^ w.reflCount v * r v ^ w.transCount v := by
    rw [← Finset.prod_fiberwise Finset.univ (fun j : Fin L ↦ w.wellAt j.val),
      ClosedEventSeq.totalReflCount_def]
    calc
      ∏ v : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ w.wellAt j.val = v),
          (if w.IsReflAt j then imag * u (w.wellAt j.val) else r (w.wellAt j.val))
        = ∏ v : Fin N, ((∏ _j ∈ Finset.univ.filter
              (fun j : Fin L ↦ w.wellAt j.val = v ∧ w.IsReflAt j), imag * u v) *
            ∏ _j ∈ Finset.univ.filter
              (fun j : Fin L ↦ w.wellAt j.val = v ∧ ¬ w.IsReflAt j), r v) := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [Finset.prod_ite, Finset.filter_filter, Finset.filter_filter]
          congr 1
          · exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2.1]
          · exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2.1]
      _ = ∏ v : Fin N, (imag ^ w.reflCount v * (u v ^ w.reflCount v * r v ^ w.transCount v)) := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [Finset.prod_const, Finset.prod_const, mul_pow]
          change (imag ^ w.reflCount v * u v ^ w.reflCount v) * r v ^ w.transCount v = _
          rw [mul_assoc]
      _ = (∏ v : Fin N, imag ^ w.reflCount v) *
            ∏ v : Fin N, u v ^ w.reflCount v * r v ^ w.transCount v := Finset.prod_mul_distrib
      _ = imag ^ (∑ v : Fin N, w.reflCount v) *
            ∏ v : Fin N, u v ^ w.reflCount v * r v ^ w.transCount v := by
          rw [Finset.prod_pow_eq_pow_sum]
  rw [hb, hu, wordPeriod_def]; ring

/-- Channel operator product along `w` collapses to the scalar period times the root-event
projector (`eq:physicalChannelTelescopingPhysics`, `eq:tripleSameRootPhysicalAlias`). -/
theorem channelOpProd_eq_wordPeriod_smul {R : Type*} [CommRing R]
    (imag : R) (u r : Fin N → R) (b : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    channelOpProd (transferMatrix imag u r b) w.firstEvent w.eventCycleTail =
      wordPeriod imag u r (fun e ↦ b e ^ 2) w •
        Matrix.single w.firstEvent w.firstEvent (1 : R) := by
  rw [channelOp_list_prod, ClosedEventSeq.eventCycleTail_def, getLastD_append_single,
    ← ClosedEventSeq.eventCycleTail_def, eventPathWeight_transferMatrix_eq_wordPeriod]

/-- Reduced scalar weight depending only on $(\mathbf{k}, \mathbf{R}, \mathbf{X})$
(`eq:reducedWordWeight`). -/
theorem wordPeriod_reduced {R : Type*} [CommRing R] {imag : R} (himag : imag ^ 2 = -1)
    {uPlus uMinus r u : Fin N → R} (hr : ∀ v, r v ^ 2 = uPlus v * uMinus v)
    (B : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    wordPeriod imag u r B w =
      (-1 : R) ^ (w.totalReflCount / 2) * (∏ e : Fin (N - 1), B e ^ w.barrierCount e) *
        ∏ v : Fin N, u v ^ w.reflCount v * (uPlus v * uMinus v) ^ (w.transCount v / 2) := by
  obtain ⟨m, hm⟩ := w.even_totalReflCount
  have hm_div : w.totalReflCount / 2 = m := by omega
  have him : imag ^ w.totalReflCount = (-1 : R) ^ (w.totalReflCount / 2) := by
    rw [hm_div, show w.totalReflCount = 2 * m by omega, pow_mul, himag]
  have hprod : (∏ v : Fin N, u v ^ w.reflCount v * r v ^ w.transCount v) =
      ∏ v : Fin N, u v ^ w.reflCount v * (uPlus v * uMinus v) ^ (w.transCount v / 2) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    obtain ⟨xv, hxv⟩ := w.even_transCount v
    have hxv_div : w.transCount v / 2 = xv := by omega
    rw [hxv_div, show w.transCount v = 2 * xv by omega, pow_mul, hr v]
  rw [wordPeriod_def, him, hprod]; ring

/-- Sign derivation $(-1)^{R/2} \prod_v (1 - z_v)^{X_v/2} = (-1)^{|\mathbf{k}|}
\prod_v (z_v - 1)^{X_v/2}$ (`eq:wordSignDerivation`). -/
theorem wordSignDerivation {R : Type*} [CommRing R] (z : Fin N → R) (w : ClosedEventSeq N) :
    (-1 : R) ^ (w.totalReflCount / 2) * ∏ v : Fin N, (1 - z v) ^ (w.transCount v / 2) =
      (-1 : R) ^ w.grade * ∏ v : Fin N, (z v - 1) ^ (w.transCount v / 2) := by
  have hsub : ∀ v : Fin N, (1 - z v) ^ (w.transCount v / 2) =
      (-1 : R) ^ (w.transCount v / 2) * (z v - 1) ^ (w.transCount v / 2) := fun v ↦ by
    rw [← mul_pow]; congr 1; ring
  simp_rw [hsub, Finset.prod_mul_distrib, ← mul_assoc]
  rw [mul_assoc ((-1 : R) ^ (w.totalReflCount / 2)), Finset.prod_pow_eq_pow_sum, ← mul_assoc,
    ← pow_add]
  congr 2
  have hR : 2 * (w.totalReflCount / 2) = w.totalReflCount := by
    obtain ⟨m, hm⟩ := w.even_totalReflCount; omega
  have hX : 2 * (∑ v : Fin N, w.transCount v / 2) = w.totalTransCount := by
    rw [Finset.mul_sum, ClosedEventSeq.totalTransCount_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    obtain ⟨xv, hxv⟩ := w.even_transCount v; omega
  have htot := w.totalReflCount_add_totalTransCount
  omega

/-- Count-polynomial representation of the scalar period weight (`eq:countPolynomial`). -/
theorem wordPeriod_eq_countPolynomial {R : Type*} [CommRing R] {imag : R} (himag : imag ^ 2 = -1)
    {z r : Fin N → R} (hr : ∀ v, r v ^ 2 = z v * (1 - z v))
    (B : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    wordPeriod imag z r B w =
      (-1 : R) ^ w.grade * (∏ e : Fin (N - 1), B e ^ w.barrierCount e) *
        ∏ v : Fin N,
          z v ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
              w.transCount v / 2) *
            (z v - 1) ^ (w.transCount v / 2) := by
  rw [wordPeriod_reduced himag hr B w,
    show (∏ v : Fin N, z v ^ w.reflCount v * (z v * (1 - z v)) ^ (w.transCount v / 2)) =
      (∏ v : Fin N, z v ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
          w.transCount v / 2)) * ∏ v : Fin N, (1 - z v) ^ (w.transCount v / 2) by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    obtain ⟨xv, hxv⟩ := w.even_transCount v
    have harr := w.reflCount_add_transCount v
    have hexp : w.reflCount v + w.transCount v / 2 =
        barrierLeft w.barrierCount v + barrierRight w.barrierCount v - w.transCount v / 2 := by
      omega
    rw [mul_pow, ← mul_assoc, ← pow_add, hexp]]
  calc
    (-1 : R) ^ (w.totalReflCount / 2) * (∏ e : Fin (N - 1), B e ^ w.barrierCount e) *
        ((∏ v : Fin N, z v ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
            w.transCount v / 2)) *
          ∏ v : Fin N, (1 - z v) ^ (w.transCount v / 2))
      = (∏ e : Fin (N - 1), B e ^ w.barrierCount e) *
          (∏ v : Fin N, z v ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
            w.transCount v / 2)) *
          ((-1 : R) ^ (w.totalReflCount / 2) *
            ∏ v : Fin N, (1 - z v) ^ (w.transCount v / 2)) := by ring
    _ = (∏ e : Fin (N - 1), B e ^ w.barrierCount e) *
          (∏ v : Fin N, z v ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
            w.transCount v / 2)) *
          ((-1 : R) ^ w.grade * ∏ v : Fin N, (z v - 1) ^ (w.transCount v / 2)) := by
        rw [wordSignDerivation]
    _ = (-1 : R) ^ w.grade * (∏ e : Fin (N - 1), B e ^ w.barrierCount e) *
          ∏ v : Fin N,
            z v ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
                w.transCount v / 2) *
              (z v - 1) ^ (w.transCount v / 2) := by
        rw [Finset.prod_mul_distrib]; ring

/-- Formal count polynomial $\mathrm{Per}_w(\mathbf{B}, \mathbf{z}) \in
\mathbb{Q}[B_e, z_v]$ (`eq:countPolynomial`). -/
@[expose]
noncomputable def perPoly (w : ClosedEventSeq N) : MvPolynomial (Fin (N - 1) ⊕ Fin N) ℚ :=
  (-1 : ℚ) ^ w.grade •
    ((∏ e : Fin (N - 1), MvPolynomial.X (Sum.inl e) ^ w.barrierCount e) *
      ∏ v : Fin N,
        MvPolynomial.X (Sum.inr v) ^ (barrierLeft w.barrierCount v +
            barrierRight w.barrierCount v - w.transCount v / 2) *
          (MvPolynomial.X (Sum.inr v) - 1) ^ (w.transCount v / 2))

theorem perPoly_def (w : ClosedEventSeq N) :
    perPoly w = (-1 : ℚ) ^ w.grade •
      ((∏ e : Fin (N - 1), MvPolynomial.X (Sum.inl e) ^ w.barrierCount e) *
        ∏ v : Fin N,
          MvPolynomial.X (Sum.inr v) ^ (barrierLeft w.barrierCount v +
              barrierRight w.barrierCount v - w.transCount v / 2) *
            (MvPolynomial.X (Sum.inr v) - 1) ^ (w.transCount v / 2)) := rfl

/-- Evaluating `perPoly w` at `(B, z)` over any `ℚ`-algebra reproduces `wordPeriod`. -/
theorem aeval_perPoly_eq_wordPeriod {R : Type*} [CommRing R] [Algebra ℚ R]
    {imag : R} (himag : imag ^ 2 = -1) {z r : Fin N → R} (hr : ∀ v, r v ^ 2 = z v * (1 - z v))
    (B : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    MvPolynomial.aeval (Sum.elim B z) (perPoly w) = wordPeriod imag z r B w := by
  rw [perPoly_def, wordPeriod_eq_countPolynomial himag hr B w, map_smul, map_mul, map_prod,
    map_prod, Algebra.smul_def]
  simp only [map_neg, map_one, map_pow, map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr]
  ring

private theorem eval_perPoly_at_two (w : ClosedEventSeq N) :
    let val : Fin (N - 1) ⊕ Fin N → MvPolynomial (Fin (N - 1)) ℚ :=
      Sum.elim MvPolynomial.X (fun _ ↦ 2)
    MvPolynomial.aeval val (perPoly w) =
      ((-1 : ℚ) ^ w.grade *
        ∏ v : Fin N, (2 : ℚ) ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
          w.transCount v / 2)) •
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm w.barrierCount) (1 : ℚ) := by
  intro val
  rw [perPoly_def, map_smul, map_mul, map_prod, map_prod]
  simp only [val, map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr]
  have h2sub : (2 : MvPolynomial (Fin (N - 1)) ℚ) - 1 = 1 := by norm_num
  have hprod : (∏ e : Fin (N - 1), MvPolynomial.X e ^ w.barrierCount e :
      MvPolynomial (Fin (N - 1)) ℚ) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm w.barrierCount) (1 : ℚ) := by
    rw [MvPolynomial.monic_monomial_eq, Finsupp.prod]
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hd : (Finsupp.equivFunOnFinite.symm w.barrierCount) e = 0 :=
      Finsupp.notMem_support_iff.mp he
    rw [hd, pow_zero]
  have hV : (∏ v : Fin N, (2 : MvPolynomial (Fin (N - 1)) ℚ) ^ (barrierLeft w.barrierCount v +
      barrierRight w.barrierCount v - w.transCount v / 2) *
      ((2 : MvPolynomial (Fin (N - 1)) ℚ) - 1) ^ (w.transCount v / 2)) =
      MvPolynomial.C (∏ v : Fin N, (2 : ℚ) ^ (barrierLeft w.barrierCount v +
        barrierRight w.barrierCount v - w.transCount v / 2)) := by
    simp_rw [h2sub, one_pow, mul_one, map_prod, map_pow]
    rfl
  rw [hprod, hV, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul,
    map_mul]
  ring

/-- **Exact count-signature resolution** (`subsec:wordWeights`): in $\mathbb{Q}[B_e, z_v]$, two
closed event sequences have equal count polynomials if and only if their count signatures
$(\mathbf{k}, \mathbf{R}, \mathbf{X})$ agree. -/
theorem perPoly_eq_iff_countSignature_eq (w₁ w₂ : ClosedEventSeq N) :
    perPoly w₁ = perPoly w₂ ↔ w₁.countSignature = w₂.countSignature := by
  refine ⟨fun hpoly ↦ ?_, fun hsig ↦ ?_⟩
  · have hbar : w₁.barrierCount = w₂.barrierCount := by
      let val : Fin (N - 1) ⊕ Fin N → MvPolynomial (Fin (N - 1)) ℚ :=
        Sum.elim MvPolynomial.X (fun _ ↦ 2)
      have heval := congrArg (MvPolynomial.aeval val) hpoly
      rw [eval_perPoly_at_two w₁, eval_perPoly_at_two w₂] at heval
      set d₁ := Finsupp.equivFunOnFinite.symm w₁.barrierCount
      set d₂ := Finsupp.equivFunOnFinite.symm w₂.barrierCount
      set c₁ : ℚ := (-1 : ℚ) ^ w₁.grade *
        ∏ v : Fin N, (2 : ℚ) ^ (barrierLeft w₁.barrierCount v + barrierRight w₁.barrierCount v -
          w₁.transCount v / 2)
      have hc1 : c₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
      have hc := congrArg (fun p ↦ p.coeff d₁) heval
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite,
        mul_one, mul_zero, ↓reduceIte] at hc
      by_contra hne
      have hdne : d₂ ≠ d₁ := fun h ↦ hne (Finsupp.equivFunOnFinite.symm.injective h.symm)
      rw [ite_eq_right hdne] at hc
      exact hc1 hc
    have htrans : w₁.transCount = w₂.transCount := by
      ext v
      let valV : Fin (N - 1) ⊕ Fin N → Polynomial ℚ :=
        Sum.elim (fun _ ↦ 1) (fun v' ↦ if v' = v then Polynomial.X else 2)
      let evalV (w : ClosedEventSeq N) : Polynomial ℚ := MvPolynomial.aeval valV (perPoly w)
      have hevalV : evalV w₁ = evalV w₂ := congrArg (MvPolynomial.aeval valV) hpoly
      have hform : ∀ w : ClosedEventSeq N, ∃ c : ℚ, c ≠ 0 ∧
          evalV w = Polynomial.C c *
            Polynomial.X ^ (barrierLeft w.barrierCount v + barrierRight w.barrierCount v -
              w.transCount v / 2) *
            (Polynomial.X - 1) ^ (w.transCount v / 2) := fun w ↦ by
        let q : ℚ := (-1 : ℚ) ^ w.grade *
          ∏ v' ∈ Finset.univ.erase v, (2 : ℚ) ^ (barrierLeft w.barrierCount v' +
            barrierRight w.barrierCount v' - w.transCount v' / 2)
        have hq : q ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
        refine ⟨q, hq, ?_⟩
        dsimp only [evalV]; rw [perPoly_def, map_smul, map_mul, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), map_mul]
        have hB : (∏ e : Fin (N - 1), (MvPolynomial.aeval valV)
            ((MvPolynomial.X (Sum.inl e) : MvPolynomial (Fin (N - 1) ⊕ Fin N) ℚ) ^
              w.barrierCount e)) = 1 :=
          Finset.prod_eq_one fun e _ ↦ by simp [valV]
        have hV' : (MvPolynomial.aeval valV) (∏ v' ∈ Finset.univ.erase v,
              (MvPolynomial.X (Sum.inr v') : MvPolynomial (Fin (N - 1) ⊕ Fin N) ℚ) ^
                (barrierLeft w.barrierCount v' + barrierRight w.barrierCount v' -
                  w.transCount v' / 2) *
              ((MvPolynomial.X (Sum.inr v') : MvPolynomial (Fin (N - 1) ⊕ Fin N) ℚ) - 1) ^
                (w.transCount v' / 2)) =
            Polynomial.C (∏ v' ∈ Finset.univ.erase v, (2 : ℚ) ^ (barrierLeft w.barrierCount v' +
              barrierRight w.barrierCount v' - w.transCount v' / 2)) := by
          rw [map_prod, map_prod (Polynomial.C : ℚ →+* Polynomial ℚ)]
          refine Finset.prod_congr rfl fun v' hv' ↦ ?_
          have hne : v' ≠ v := (Finset.mem_erase.mp hv').1
          simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Sum.elim_inr, valV,
            ite_eq_right hne]
          rw [show (2 : Polynomial ℚ) - 1 = 1 by norm_num, one_pow, mul_one,
            show (2 : Polynomial ℚ) = Polynomial.C 2 from
              (map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2).symm,
            ← map_pow (Polynomial.C : ℚ →+* Polynomial ℚ)]
        rw [hB, one_mul, hV', Algebra.smul_def, Polynomial.algebraMap_eq]
        simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, valV, Sum.elim_inr,
          ↓reduceIte]
        rw [← map_pow (Polynomial.C : ℚ →+* Polynomial ℚ)]
        dsimp only [q]; rw [map_mul]; ring
      obtain ⟨c₁, hc1, hf1⟩ := hform w₁
      obtain ⟨c₂, hc2, hf2⟩ := hform w₂
      have hroot : ∀ (c : ℚ), c ≠ 0 → ∀ (a b : ℕ),
          Polynomial.rootMultiplicity 1
            (Polynomial.C c * Polynomial.X ^ a * (Polynomial.X - 1) ^ b) = b :=
        fun c hc a b ↦ by
          have hp0 : Polynomial.C c * Polynomial.X ^ a ≠ 0 :=
            mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero a Polynomial.X_ne_zero)
          rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl,
            Polynomial.rootMultiplicity_mul_X_sub_C_pow hp0]
          have hnot : ¬ Polynomial.IsRoot (Polynomial.C c * Polynomial.X ^ a) 1 := by
            simp [Polynomial.IsRoot, hc]
          rw [Polynomial.rootMultiplicity_eq_zero hnot, zero_add]
      have hb : w₁.transCount v / 2 = w₂.transCount v / 2 := by
        have hm1 := congrArg (Polynomial.rootMultiplicity 1) hevalV
        rw [hf1] at hm1; rw [hf2] at hm1
        rw [hroot c₁ hc1, hroot c₂ hc2] at hm1
        exact hm1
      obtain ⟨x1, hx1⟩ := w₁.even_transCount v; obtain ⟨x2, hx2⟩ := w₂.even_transCount v
      omega
    have hrefl : w₁.reflCount = w₂.reflCount := by
      ext v
      have h1 := w₁.reflCount_add_transCount v; have h2 := w₂.reflCount_add_transCount v
      rw [hbar, htrans] at h1; omega
    ext x
    · exact congrFun hbar x
    · exact congrFun hrefl x
    · exact congrFun htrans x
  · have hbar : w₁.barrierCount = w₂.barrierCount :=
      congrArg ClosedEventSeq.CountSignature.barriers hsig
    have htrans : w₁.transCount = w₂.transCount :=
      congrArg ClosedEventSeq.CountSignature.trans hsig
    have hgrade : w₁.grade = w₂.grade := by
      rw [← w₁.sum_barrierCount_eq_grade, ← w₂.sum_barrierCount_eq_grade, hbar]
    rw [perPoly_def, perPoly_def, hbar, htrans, hgrade]

/-- Rooted scalar contribution $\Pi_{K,\pm}(w) = -\frac{1}{2k(w)} \mathrm{Per}_{w,\pm}$
(`eq:PiPhysics`). -/
@[expose]
def piWeight {R : Type*} [CommRing R] [Algebra ℚ R] (imag : R) (u r : Fin N → R)
    (B : Fin (N - 1) → R) (w : ClosedEventSeq N) : R :=
  (-(1 / (2 * (w.grade : ℚ)))) • wordPeriod imag u r B w

theorem piWeight_def {R : Type*} [CommRing R] [Algebra ℚ R] (imag : R) (u r : Fin N → R)
    (B : Fin (N - 1) → R) (w : ClosedEventSeq N) :
    piWeight imag u r B w = (-(1 / (2 * (w.grade : ℚ)))) • wordPeriod imag u r B w := rfl

/-- Formal observable-ring image $\Pi_{K,+}(w) = -\frac{1}{2k(w)} \mathrm{Per}_w(\mathbf{B},
\mathbf{z})$ in $\mathbb{Q}[B_e, z_v]$ (`eq:PiPhysics`). -/
@[expose]
noncomputable def piWeightPoly (w : ClosedEventSeq N) : MvPolynomial (Fin (N - 1) ⊕ Fin N) ℚ :=
  (-(1 / (2 * (w.grade : ℚ)))) • perPoly w

theorem piWeightPoly_def (w : ClosedEventSeq N) :
    piWeightPoly w = (-(1 / (2 * (w.grade : ℚ)))) • perPoly w := rfl

theorem wordPeriod_eq_of_countSignature_eq {R : Type*} [CommRing R] (imag : R)
    (u r : Fin N → R) (B : Fin (N - 1) → R) {w₁ w₂ : ClosedEventSeq N}
    (hsig : w₁.countSignature = w₂.countSignature) :
    wordPeriod imag u r B w₁ = wordPeriod imag u r B w₂ := by
  have hbar : w₁.barrierCount = w₂.barrierCount :=
    congrArg ClosedEventSeq.CountSignature.barriers hsig
  have hrefl : w₁.reflCount = w₂.reflCount :=
    congrArg ClosedEventSeq.CountSignature.refls hsig
  have htrans : w₁.transCount = w₂.transCount :=
    congrArg ClosedEventSeq.CountSignature.trans hsig
  have htotR : w₁.totalReflCount = w₂.totalReflCount := by
    simp only [ClosedEventSeq.totalReflCount_def, hrefl]
  rw [wordPeriod_def, wordPeriod_def, hbar, hrefl, htrans, htotR]

theorem piWeight_eq_of_countSignature_eq {R : Type*} [CommRing R] [Algebra ℚ R] (imag : R)
    (u r : Fin N → R) (B : Fin (N - 1) → R) {w₁ w₂ : ClosedEventSeq N}
    (hsig : w₁.countSignature = w₂.countSignature) :
    piWeight imag u r B w₁ = piWeight imag u r B w₂ := by
  have hbar : w₁.barrierCount = w₂.barrierCount :=
    congrArg ClosedEventSeq.CountSignature.barriers hsig
  have hgrade : w₁.grade = w₂.grade := by
    rw [← w₁.sum_barrierCount_eq_grade, ← w₂.sum_barrierCount_eq_grade, hbar]
  rw [piWeight_def, piWeight_def, hgrade, wordPeriod_eq_of_countSignature_eq imag u r B hsig]

theorem piWeightPoly_eq_of_countSignature_eq {w₁ w₂ : ClosedEventSeq N}
    (hsig : w₁.countSignature = w₂.countSignature) :
    piWeightPoly w₁ = piWeightPoly w₂ := by
  have hbar : w₁.barrierCount = w₂.barrierCount :=
    congrArg ClosedEventSeq.CountSignature.barriers hsig
  have hgrade : w₁.grade = w₂.grade := by
    rw [← w₁.sum_barrierCount_eq_grade, ← w₂.sum_barrierCount_eq_grade, hbar]
  rw [piWeightPoly_def, piWeightPoly_def, hgrade,
    (perPoly_eq_iff_countSignature_eq w₁ w₂).mpr hsig]

/-- Finite set $W_\sigma \subseteq \mathcal{W}_{\le K}$ of closed event sequences with count
signature $\sigma$ (`eq:invisibleCombination`). -/
noncomputable def countClass (N K : ℕ) (σ : ClosedEventSeq.CountSignature N) :
    Finset (ClosedEventSeqLe N K) :=
  Finset.univ.filter fun w ↦ w.1.countSignature = σ

/-- **Count-class zero-sum invisibility** (`eq:invisibleCombination`): any zero-sum linear
combination within a fixed count class $W_\sigma$ vanishes under $\Pi_{K,\pm}$. -/
theorem sum_piWeight_eq_zero_of_countClass {K : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (imag : R) (u r : Fin N → R) (B : Fin (N - 1) → R)
    (σ : ClosedEventSeq.CountSignature N) (c : ClosedEventSeqLe N K → R)
    (hc : ∑ w ∈ countClass N K σ, c w = 0) :
    ∑ w ∈ countClass N K σ, c w * piWeight imag u r B w.1 = 0 := by
  rcases (countClass N K σ).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · rw [hemp, Finset.sum_empty]
  · have hconst : ∀ w ∈ countClass N K σ, piWeight imag u r B w.1 = piWeight imag u r B w₀.1 :=
      fun w hw ↦ piWeight_eq_of_countSignature_eq imag u r B
        ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw₀).2.symm)
    calc
      ∑ w ∈ countClass N K σ, c w * piWeight imag u r B w.1
        = ∑ w ∈ countClass N K σ, c w * piWeight imag u r B w₀.1 :=
          Finset.sum_congr rfl fun w hw ↦ by rw [hconst w hw]
      _ = (∑ w ∈ countClass N K σ, c w) * piWeight imag u r B w₀.1 := by rw [← Finset.sum_mul]
      _ = 0 := by rw [hc, zero_mul]

end WordPeriodAndResolution

end Papers.arxiv_2610_20006
