module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.Defs
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.OrthogonalVectors
import CslibFrontier.Computability.Complexity.FineGrained.Diameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Infrastructure: Multi-Query Indexing Model and Streaming OV Chunker

This module provides the shared Turing-machine indexing complexity infrastructure for Section 4.1
of Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*
(`arXiv:2607.08566`), reused by both Lemma 5 (`OVLowerBounds.lean`) and Theorem 6
(`GDIndexingLowerBound.lean`).

## Main definitions

* `Papers.arxiv_2607_08566.HasMultiQueryIndex`: static multi-query indexing complexity predicate
  built on `Cslib.Complexity.DecidableInTimeO`.
* `Papers.arxiv_2607_08566.ovChunkSize`, `Papers.arxiv_2607_08566.ovChunkList`: dyadic chunk
  size `g = 2 ^ (⌊log₂(|X| + |Y| + 1)⌋ / q)` and contiguous chunk partition of `X`.

## Main results

* `Papers.arxiv_2607_08566.exists_computableInO_ovMeta`: single-pass streaming computation of
  `((ovChunkSize q p, p.1.length), OV.dim p)`.
* `Papers.arxiv_2607_08566.exists_computableInO_ovChunkList`: single-pass streaming partition
  of `p.1` into chunks of size at most `ovChunkSize q p` with chunker degree independent of `q`.
* `Papers.arxiv_2607_08566.computableInO_foldl_index`: generic fold invoking a multi-query index
  over a list of texts with a shared query batch.
* `Papers.arxiv_2607_08566.decidableInTimeO_OV_of_shifted_bound`,
  `Papers.arxiv_2607_08566.ovChunkList_time_rle`: real-exponent envelopes transferring chunked
  index bounds into `DecidableInTimeO OV encOV`.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.Complexity Turing.MultiTapeTM

section MultiQueryIndex

/-- A static multi-query index for a predicate `Pred : Text → Query → Prop` with preprocessing
time `Tprep` and per-query time `Tquery`: given a text `T` and a batch of queries `qs`, decides
whether some `q ∈ qs` satisfies `Pred T q` within time
`O(Tprep T + ∑_{q ∈ qs} Tquery T q + |enc(T, qs)|)` on a multi-tape Turing machine
(`Cslib.Complexity.DecidableInTimeO`). -/
@[expose] def HasMultiQueryIndex {Text Query : Type} (Pred : Text → Query → Prop)
    (encT : Text ↪ List Bool) (encQ : Query ↪ List Bool)
    (Tprep : Text → ℝ) (Tquery : Text → Query → ℝ) : Prop :=
  DecidableInTimeO
    { p : Text × List Query | ∃ q ∈ p.2, Pred p.1 q }
    (encPair encT (encList encQ))
    (fun p ↦ Tprep p.1 + (p.2.map fun q ↦ Tquery p.1 q).sum +
      ((encPair encT (encList encQ) p).length : ℝ))

/-- Monotonicity of `HasMultiQueryIndex` under larger preprocessing and query bounds. -/
theorem HasMultiQueryIndex.mono {Text Query : Type} {Pred : Text → Query → Prop}
    {encT : Text ↪ List Bool} {encQ : Query ↪ List Bool}
    {Tprep Tprep' : Text → ℝ} {Tquery Tquery' : Text → Query → ℝ}
    (h : HasMultiQueryIndex Pred encT encQ Tprep Tquery)
    (hP : ∀ T, Tprep T ≤ Tprep' T)
    (hQ : ∀ T q, Tquery T q ≤ Tquery' T q)
    (hP' : ∀ T, 0 ≤ Tprep' T)
    (hQ' : ∀ T q, 0 ≤ Tquery' T q) :
    HasMultiQueryIndex Pred encT encQ Tprep' Tquery' := by
  refine DecidableInTimeO.mono h 1 (fun p ↦ ?_) (fun p ↦ ?_)
  · have hsum' : (p.2.map fun q ↦ Tquery p.1 q).sum ≤ (p.2.map fun q ↦ Tquery' p.1 q).sum := by
      induction p.2 with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons]; linarith [hQ p.1 q]
    simp only [Nat.cast_one, one_mul]
    linarith [hP p.1]
  · have hsum0 : 0 ≤ (p.2.map fun q ↦ Tquery' p.1 q).sum := by
      induction p.2 with
      | nil => simp
      | cons q qs ih => simp only [List.map_cons, List.sum_cons]; linarith [hQ' p.1 q]
    linarith [hP' p.1, (Nat.cast_nonneg (encPair encT (encList encQ) p).length : (0 : ℝ) ≤ _)]

/-- For every natural `n` and real exponent `r`, `(n : ℝ) ^ r ≤ ((n : ℝ) + 1) ^ max r 0`. -/
theorem natCast_rpow_le_add_one_rpow_max (n : ℕ) (r : ℝ) :
    (n : ℝ) ^ r ≤ ((n : ℝ) + 1) ^ (max r 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    by_cases hr : r = 0
    · simp [hr]
    · simp [Real.zero_rpow hr]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (n : ℝ) ^ r ≤ (n : ℝ) ^ (max r 0) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left r 0)
      _ ≤ ((n : ℝ) + 1) ^ (max r 0) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right r 0)

/-- Distributivity of `listMax` over list append. -/
theorem listMax_append_eq {α : Type*} (f : α → ℕ) (l₁ l₂ : List α) :
    listMax f (l₁ ++ l₂) = max (listMax f l₁) (listMax f l₂) := by
  induction l₁ with
  | nil => simp [listMax]
  | cons a rest ih =>
    simp only [List.cons_append, listMax, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

end MultiQueryIndex

section StreamingHelpers

/-! ### Single-pass streaming measurement and dyadic chunking of OV instances -/

private abbrev ScanState := (Bool × ℕ) × (ℕ × ℕ)

private def encScanState : ScanState ↪ List Bool :=
  encPair (encPair encBool encNat) (encPair encUnary encUnary)

private def scanStep (s : ScanState) (bit : Bool) : ScanState :=
  if s.1.1 then
    ((false, s.1.2), (s.2.1 + 1, s.2.2))
  else if bit then
    ((true, s.1.2), (s.2.1, s.2.2))
  else
    ((false, s.1.2 + 1), (0, max s.2.1 s.2.2))

private def scanInit : ScanState := ((false, 0), (0, 0))

private lemma frame_cons_eq (b : Bool) (rest : List Bool) :
    frame (b :: rest) = true :: b :: frame rest := by
  simp [frame]

private lemma foldl_scanStep_frame (v : List Bool) (c k m : ℕ) :
    (frame v).foldl scanStep ((false, c), (k, m)) =
      ((false, c + 1), (0, max (k + v.length) m)) := by
  induction v generalizing k with
  | nil => simp [frame, scanStep]
  | cons b rest ih =>
    rw [frame_cons_eq, List.foldl_cons, List.foldl_cons]
    have hstep : scanStep (scanStep ((false, c), (k, m)) true) b = ((false, c), (k + 1, m)) := by
      simp [scanStep]
    rw [hstep, ih (k + 1), List.length_cons]
    congr 2; omega

private lemma foldl_scanStep_encList (l : List (List Bool)) (c m : ℕ) :
    (encList encBits l).foldl scanStep ((false, c), (0, m)) =
      ((false, c + l.length), (0, max (listMax List.length l) m)) := by
  induction l generalizing c m with
  | nil => rw [encList_nil]; simp [listMax]
  | cons v rest ih =>
    rw [encList_cons, List.foldl_append, encBits_apply, foldl_scanStep_frame, Nat.zero_add, ih]
    simp only [listMax, List.length_cons, List.map_cons, List.foldr_cons]
    congr 2
    · omega
    · omega

private lemma scanStep_count_le (s : ScanState) (b : Bool) :
    (scanStep s b).1.2 ≤ s.1.2 + 1 := by
  unfold scanStep; split_ifs <;> simp

private lemma scanStep_max_mono (s : ScanState) (b : Bool) :
    max s.2.1 s.2.2 ≤ max (scanStep s b).2.1 (scanStep s b).2.2 := by
  unfold scanStep; split_ifs <;> simp; omega

private lemma foldl_scanStep_count_le (bits : List Bool) (s : ScanState) :
    (bits.foldl scanStep s).1.2 ≤ s.1.2 + bits.length := by
  induction bits generalizing s with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (scanStep s b)
    have h2 := scanStep_count_le s b
    omega

private lemma foldl_scanStep_max_mono (bits : List Bool) (s : ScanState) :
    max s.2.1 s.2.2 ≤ max (bits.foldl scanStep s).2.1 (bits.foldl scanStep s).2.2 := by
  induction bits generalizing s with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact (scanStep_max_mono s b).trans (ih (scanStep s b))

private lemma length_encScanState (s : ScanState) :
    (encScanState s).length =
      2 * (encNat s.1.2).length + 2 * s.2.1 + s.2.2 + 8 := by
  simp only [encScanState, length_encPair, encBool_apply, List.length_singleton,
    encUnary_apply, List.length_replicate]
  omega

private lemma computableInPolyTime_scanStep :
    ComputableInPolyTime (fun p : ScanState × Bool ↦ scanStep p.1 p.2)
      (encPair encScanState encBool) encScanState := by
  open ComputableInPolyTime in
  have h1 := fst encScanState encBool
  have h2 := snd encScanState encBool
  have hib := h1.fst'.fst'
  have hcnt := h1.fst'.snd'
  have hcur := h1.snd'.fst'
  have hmx := h1.snd'.snd'
  have hb1 : ComputableInPolyTime
      (fun p : ScanState × Bool ↦ ((false, p.1.1.2), (p.1.2.1 + 1, p.1.2.2)))
      (encPair encScanState encBool) encScanState :=
    ((const false).prod hcnt).prod ((unary_add' hcur (const 1)).prod hmx)
  have hb2 : ComputableInPolyTime
      (fun p : ScanState × Bool ↦ ((true, p.1.1.2), (p.1.2.1, p.1.2.2)))
      (encPair encScanState encBool) encScanState :=
    ((const true).prod hcnt).prod (hcur.prod hmx)
  have hb3 : ComputableInPolyTime
      (fun p : ScanState × Bool ↦ ((false, p.1.1.2 + 1), (0, max p.1.2.1 p.1.2.2)))
      (encPair encScanState encBool) encScanState :=
    ((const false).prod (binary_add' hcnt (const 1))).prod
      ((const 0).prod (unary_max.comp (hcur.prod hmx)))
  exact hib.ite' hb1 (h2.ite' hb2 hb3)

private lemma exists_computableInO_scanList :
    ∃ D : ℕ, ComputableInO (fun l : List (List Bool) ↦ (l.length, listMax List.length l))
      (encList encBits) (encPair encNat encUnary)
      (fun l ↦ ((encList encBits l).length + 1) *
        (Nat.size (encList encBits l).length + listMax List.length l + 1) ^ D)
      (fun l ↦ ((encList encBits l).length + 1) *
        (Nat.size (encList encBits l).length + listMax List.length l + 1) ^ D) := by
  obtain ⟨dS, _, hdeg⟩ := computableInPolyTime_scanStep.exists_degree
  obtain ⟨cs, hts, _⟩ := hdeg.inO
  let B : List Bool → ℕ := fun bits ↦
    2 * Nat.size bits.length +
      3 * max (bits.foldl scanStep scanInit).2.1 (bits.foldl scanStep scanInit).2.2 + 8
  have hstate : ∀ bits i, i ≤ bits.length →
      (encScanState ((bits.take i).foldl scanStep scanInit)).length ≤ B bits := by
    intro bits i hi
    rw [length_encScanState]
    have hcnt : ((bits.take i).foldl scanStep scanInit).1.2 ≤ bits.length := by
      have h1 := foldl_scanStep_count_le (bits.take i) scanInit
      simp only [List.length_take] at h1
      have hinit0 : scanInit.1.2 = 0 := rfl
      omega
    have hsz : (encNat ((bits.take i).foldl scanStep scanInit).1.2).length ≤
        Nat.size bits.length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hcnt
    have hsplit : bits = bits.take i ++ bits.drop i := (List.take_append_drop i bits).symm
    have hmono : max ((bits.take i).foldl scanStep scanInit).2.1
          ((bits.take i).foldl scanStep scanInit).2.2 ≤
        max (bits.foldl scanStep scanInit).2.1 (bits.foldl scanStep scanInit).2.2 := by
      conv_rhs => rw [hsplit, List.foldl_append]
      exact foldl_scanStep_max_mono (bits.drop i) _
    dsimp only [B]; omega
  let R : List Bool → ℕ := fun bits ↦ cs * ((2 * B bits + 3) ^ dS + 1)
  have hstep_bd : ∀ bits i (hi : i < bits.length),
      cs * (((encPair encScanState encBool
        ((bits.take i).foldl scanStep scanInit, bits[i])).length + 1) ^ dS + 1) ≤ R bits := by
    intro bits i hi
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    apply Nat.pow_le_pow_left
    have hs := hstate bits i hi.le
    simp only [length_encPair, encBool_apply, List.length_singleton]
    omega
  obtain ⟨c, hstream⟩ := hts.foldl_bits_stream scanInit hstep_bd hstep_bd hstate
  have hfold_inO : ComputableInO (fun bits : List Bool ↦ bits.foldl scanStep scanInit)
      encBits encScanState
      (fun bits ↦ (bits.length + 1) * (B bits + 1) ^ (dS + 1))
      (fun bits ↦ (bits.length + 1) * (B bits + 1) ^ (dS + 1)) := by
    refine ComputableInO.of_bounds hstream (c * (cs * (3 ^ dS + 1) + 3) + 1)
      (fun bits ↦ ?_) (fun bits ↦ ?_) (fun bits ↦ ?_)
    · have h1 : (2 * B bits + 3) ^ dS ≤ 3 ^ dS * (B bits + 1) ^ (dS + 1) := by
        calc (2 * B bits + 3) ^ dS
            ≤ (3 * (B bits + 1)) ^ dS := Nat.pow_le_pow_left (by omega) dS
          _ = 3 ^ dS * (B bits + 1) ^ dS := Nat.mul_pow _ _ _
          _ ≤ 3 ^ dS * (B bits + 1) ^ (dS + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      have hB : B bits + 1 ≤ (B bits + 1) ^ (dS + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero _) _
      have h1pow : 1 ≤ (B bits + 1) ^ (dS + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hR : R bits + B bits + 1 ≤ (cs * (3 ^ dS + 1) + 1) * (B bits + 1) ^ (dS + 1) := by
        dsimp only [R]
        have hcs1 : cs * ((2 * B bits + 3) ^ dS + 1) ≤
            cs * (3 ^ dS + 1) * (B bits + 1) ^ (dS + 1) := by
          calc cs * ((2 * B bits + 3) ^ dS + 1)
              ≤ cs * (3 ^ dS * (B bits + 1) ^ (dS + 1) + (B bits + 1) ^ (dS + 1)) :=
                Nat.mul_le_mul_left cs (by omega)
            _ = _ := by ring
        have hstep1 : (cs * (3 ^ dS + 1) + 1) * (B bits + 1) ^ (dS + 1) =
            cs * (3 ^ dS + 1) * (B bits + 1) ^ (dS + 1) + (B bits + 1) ^ (dS + 1) := by ring
        omega
      have hinner : bits.length * (R bits + B bits + 1) + B bits + 1 ≤
          (cs * (3 ^ dS + 1) + 3) * ((bits.length + 1) * (B bits + 1) ^ (dS + 1) + 1) := by
        have hmul := Nat.mul_le_mul_left bits.length hR
        have heq1 : bits.length * ((cs * (3 ^ dS + 1) + 1) * (B bits + 1) ^ (dS + 1)) =
            (cs * (3 ^ dS + 1) + 1) * (bits.length * (B bits + 1) ^ (dS + 1)) := by ring
        have hle1 : bits.length * (B bits + 1) ^ (dS + 1) ≤
            (bits.length + 1) * (B bits + 1) ^ (dS + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        have hle2 : (B bits + 1) ^ (dS + 1) ≤ (bits.length + 1) * (B bits + 1) ^ (dS + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        set X := (bits.length + 1) * (B bits + 1) ^ (dS + 1)
        have hmul2 := Nat.mul_le_mul_left (cs * (3 ^ dS + 1) + 1) hle1
        have hexp : (cs * (3 ^ dS + 1) + 3) * (X + 1) =
            (cs * (3 ^ dS + 1) + 1) * X + 2 * X + (cs * (3 ^ dS + 1) + 3) := by ring
        omega
      calc c * (bits.length * (R bits + B bits + 1) + B bits + 1)
          ≤ c * ((cs * (3 ^ dS + 1) + 3) *
              ((bits.length + 1) * (B bits + 1) ^ (dS + 1) + 1)) :=
            Nat.mul_le_mul_left c hinner
        _ = (c * (cs * (3 ^ dS + 1) + 3)) *
              ((bits.length + 1) * (B bits + 1) ^ (dS + 1) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have h1 : (2 * B bits + 3) ^ dS ≤ 3 ^ dS * (B bits + 1) ^ (dS + 1) := by
        calc (2 * B bits + 3) ^ dS
            ≤ (3 * (B bits + 1)) ^ dS := Nat.pow_le_pow_left (by omega) dS
          _ = 3 ^ dS * (B bits + 1) ^ dS := Nat.mul_pow _ _ _
          _ ≤ 3 ^ dS * (B bits + 1) ^ (dS + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      have hB : B bits + 1 ≤ (B bits + 1) ^ (dS + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero _) _
      have h1pow : 1 ≤ (B bits + 1) ^ (dS + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hge : (B bits + 1) ^ (dS + 1) ≤ (bits.length + 1) * (B bits + 1) ^ (dS + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hinner : R bits + B bits + 1 ≤
          (cs * (3 ^ dS + 1) + 3) * ((bits.length + 1) * (B bits + 1) ^ (dS + 1) + 1) := by
        dsimp only [R]
        have hcs1 : cs * ((2 * B bits + 3) ^ dS + 1) ≤
            cs * (3 ^ dS + 1) * (B bits + 1) ^ (dS + 1) := by
          calc cs * ((2 * B bits + 3) ^ dS + 1)
              ≤ cs * (3 ^ dS * (B bits + 1) ^ (dS + 1) + (B bits + 1) ^ (dS + 1)) :=
                Nat.mul_le_mul_left cs (by omega)
            _ = _ := by ring
        have hcs2 := Nat.mul_le_mul_left (cs * (3 ^ dS + 1)) hge
        set X := (bits.length + 1) * (B bits + 1) ^ (dS + 1)
        have hexp : (cs * (3 ^ dS + 1) + 3) * (X + 1) =
            cs * (3 ^ dS + 1) * X + 3 * X + (cs * (3 ^ dS + 1) + 3) := by ring
        omega
      calc c * (R bits + B bits + 1)
          ≤ c * ((cs * (3 ^ dS + 1) + 3) *
              ((bits.length + 1) * (B bits + 1) ^ (dS + 1) + 1)) :=
            Nat.mul_le_mul_left c hinner
        _ = (c * (cs * (3 ^ dS + 1) + 3)) *
              ((bits.length + 1) * (B bits + 1) ^ (dS + 1) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hf := hstate bits bits.length le_rfl
      rw [List.take_length] at hf
      have hB : B bits ≤ (B bits + 1) ^ (dS + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
      have hge : (B bits + 1) ^ (dS + 1) ≤ (bits.length + 1) * (B bits + 1) ^ (dS + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact hf.trans (hB.trans (hge.trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
  have hproj : ComputableInO (fun s : ScanState ↦ (s.1.2, s.2.2))
      encScanState (encPair encNat encUnary)
      (fun s ↦ (encScanState s).length) (fun s ↦ (encScanState s).length) := by
    have hp := ((ComputableInO.fst (encPair encBool encNat) (encPair encUnary encUnary)).snd').prod
      ((ComputableInO.snd (encPair encBool encNat) (encPair encUnary encUnary)).snd')
    exact hp.mono 2 (fun _ ↦ by dsimp only [encScanState]; omega)
      (fun _ ↦ by dsimp only [encScanState]; omega)
  have hcomp := (hproj.comp_linear hfold_inO).of_encIn_eq
    (encD := encList encBits) (fun l : List (List Bool) ↦ encList encBits l) (fun _ ↦ rfl)
  have hspec : ∀ l : List (List Bool),
      ((encList encBits l).foldl scanStep scanInit).1.2 = l.length ∧
      ((encList encBits l).foldl scanStep scanInit).2.2 = listMax List.length l ∧
      ((encList encBits l).foldl scanStep scanInit).2.1 = 0 := by
    intro l
    have h := foldl_scanStep_encList l 0 0
    simp only [Nat.zero_add, Nat.max_zero] at h
    simp [scanInit, h]
  have hfin : ComputableInO (fun l : List (List Bool) ↦ (l.length, listMax List.length l))
      (encList encBits) (encPair encNat encUnary)
      (fun l ↦ ((encList encBits l).length + 1) * (B (encList encBits l) + 1) ^ (dS + 1))
      (fun l ↦ ((encList encBits l).length + 1) * (B (encList encBits l) + 1) ^ (dS + 1)) :=
    hcomp.of_enc_eq fun l ↦ by
      simp only [Function.comp_apply, (hspec l).1, (hspec l).2.1]
  refine ⟨dS + 1, hfin.mono (9 ^ (dS + 1)) (fun l ↦ ?_) (fun l ↦ ?_)⟩ <;>
  · have hB : B (encList encBits l) + 1 ≤
        9 * (Nat.size (encList encBits l).length + listMax List.length l + 1) := by
      dsimp only [B]
      rw [(hspec l).2.2, (hspec l).2.1, Nat.zero_max]
      omega
    calc ((encList encBits l).length + 1) * (B (encList encBits l) + 1) ^ (dS + 1)
        ≤ ((encList encBits l).length + 1) *
          (9 * (Nat.size (encList encBits l).length + listMax List.length l + 1)) ^ (dS + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
      _ = 9 ^ (dS + 1) * (((encList encBits l).length + 1) *
          (Nat.size (encList encBits l).length + listMax List.length l + 1) ^ (dS + 1)) := by
          rw [Nat.mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Dyadic chunk size `g = 2 ^ (⌊log₂(|X| + |Y| + 1)⌋ / q)` for OV chunking. -/
def ovChunkSize (q : ℕ) (p : List (List Bool) × List (List Bool)) : ℕ :=
  2 ^ (Nat.log 2 (p.1.length + p.2.length + 1) / q)

/-- `ovChunkSize q p` is always at least `1`. -/
theorem ovChunkSize_pos (q : ℕ) (p : List (List Bool) × List (List Bool)) :
    1 ≤ ovChunkSize q p :=
  Nat.one_le_two_pow

/-- Upper bound `g ≤ (|X| + |Y| + 1) ^ (1 / q)`. -/
theorem ovChunkSize_rpow_le {q : ℕ} (hq : 1 ≤ q)
    (p : List (List Bool) × List (List Bool)) :
    (ovChunkSize q p : ℝ) ≤ ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / q) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpow : (ovChunkSize q p) ^ q ≤ p.1.length + p.2.length + 1 := by
    unfold ovChunkSize
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hle : ((ovChunkSize q p : ℝ) ^ (q : ℝ)) ≤ ((p.1.length + p.2.length + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hpow
  calc (ovChunkSize q p : ℝ)
      = ((ovChunkSize q p : ℝ) ^ (q : ℝ)) ^ ((1 : ℝ) / q) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hqpos.ne', Real.rpow_one]
    _ ≤ ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / q) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)

/-- Lower bound `(|X| + |Y| + 1) ^ (1 / q) ≤ 2 * g`. -/
theorem rpow_le_two_mul_ovChunkSize {q : ℕ} (hq : 1 ≤ q)
    (p : List (List Bool) × List (List Bool)) :
    ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / q) ≤ 2 * (ovChunkSize q p : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpow : p.1.length + p.2.length + 1 ≤ (2 * ovChunkSize q p) ^ q := by
    unfold ovChunkSize
    have h1 : 2 * 2 ^ (Nat.log 2 (p.1.length + p.2.length + 1) / q) =
        2 ^ (Nat.log 2 (p.1.length + p.2.length + 1) / q + 1) := by
      rw [pow_succ, Nat.mul_comm]
    rw [h1, ← Nat.pow_mul]
    have hlt : p.1.length + p.2.length + 1 <
        2 ^ (Nat.log 2 (p.1.length + p.2.length + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have hexp : Nat.log 2 (p.1.length + p.2.length + 1) + 1 ≤
        (Nat.log 2 (p.1.length + p.2.length + 1) / q + 1) * q := by
      have hdiv := Nat.div_add_mod (Nat.log 2 (p.1.length + p.2.length + 1)) q
      have hmod := Nat.mod_lt (Nat.log 2 (p.1.length + p.2.length + 1)) (by omega : 0 < q)
      nlinarith
    exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hexp)
  have hle : ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ≤ (2 * (ovChunkSize q p : ℝ)) ^ (q : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hpow
  calc ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / q)
      ≤ ((2 * (ovChunkSize q p : ℝ)) ^ (q : ℝ)) ^ ((1 : ℝ) / q) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = 2 * (ovChunkSize q p : ℝ) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hqpos.ne', Real.rpow_one]

/-- Streaming metadata computation `((ovChunkSize q p, p.1.length), OV.dim p)` for an OV instance,
returning binary lengths and unary dimension. -/
theorem exists_computableInO_ovMeta (q : ℕ) :
    ∃ D : ℕ, ComputableInO
      (fun p : List (List Bool) × List (List Bool) ↦ ((ovChunkSize q p, p.1.length), OV.dim p))
      encOV (encPair (encPair encNat encNat) encUnary)
      (fun p ↦ ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ D)
      (fun p ↦ ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ D) := by
  obtain ⟨D₀, hscan⟩ := exists_computableInO_scanList
  have h1 := hscan.comp (ComputableInO.fst (encList encBits) (encList encBits))
  have h2 := hscan.comp (ComputableInO.snd (encList encBits) (encList encBits))
  have hpair := h1.prod h2
  have hpoly_post : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
        ((2 ^ (Nat.log 2 (r.1.1 + r.2.1 + 1) / q), r.1.1), max r.1.2 r.2.2))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary))
      (encPair (encPair encNat encNat) encUnary) := by
    open ComputableInPolyTime in
    have hL1 := (fst (encPair encNat encUnary) (encPair encNat encUnary)).fst'
    have hD1 := (fst (encPair encNat encUnary) (encPair encNat encUnary)).snd'
    have hL2 := (snd (encPair encNat encUnary) (encPair encNat encUnary)).fst'
    have hD2 := (snd (encPair encNat encUnary) (encPair encNat encUnary)).snd'
    have hsum := binary_add' (binary_add' hL1 hL2) (const 1)
    have hlog := (unary_div_const q).comp (binary_log_two.comp hsum)
    have hpow := binary_pow.comp ((const 2).prod hlog)
    exact (hpow.prod hL1).prod (unary_max.comp (hD1.prod hD2))
  obtain ⟨dp, _, hdeg_p⟩ := hpoly_post.exists_degree
  have hcomp := hdeg_p.inO.comp hpair
  have hdim_eq : ∀ p : List (List Bool) × List (List Bool),
      max (listMax List.length p.1) (listMax List.length p.2) = OV.dim p := by
    intro p; simp only [OV.dim, listMax_append_eq]
  have hfn : ComputableInO
      (fun p : List (List Bool) × List (List Bool) ↦ ((ovChunkSize q p, p.1.length), OV.dim p))
      encOV (encPair (encPair encNat encNat) encUnary)
      (fun p ↦
        (((encOV p).length + ((encList encBits p.1).length + 1) *
            (Nat.size (encList encBits p.1).length + listMax List.length p.1 + 1) ^ D₀) +
          ((encOV p).length + ((encList encBits p.2).length + 1) *
            (Nat.size (encList encBits p.2).length + listMax List.length p.2 + 1) ^ D₀)) +
        ((encPair (encPair encNat encUnary) (encPair encNat encUnary)
          ((p.1.length, listMax List.length p.1), (p.2.length, listMax List.length p.2))).length +
          1) ^ dp)
      (fun p ↦
        (((encOV p).length + ((encList encBits p.1).length + 1) *
            (Nat.size (encList encBits p.1).length + listMax List.length p.1 + 1) ^ D₀) +
          ((encOV p).length + ((encList encBits p.2).length + 1) *
            (Nat.size (encList encBits p.2).length + listMax List.length p.2 + 1) ^ D₀)) +
        ((encPair (encPair encNat encUnary) (encPair encNat encUnary)
          ((p.1.length, listMax List.length p.1), (p.2.length, listMax List.length p.2))).length +
          1) ^ dp) :=
    hcomp.of_enc_eq fun p ↦ by simp only [Function.comp_apply, ovChunkSize, hdim_eq]
  refine ⟨max D₀ dp, hfn.mono (4 + 10 ^ dp) (fun p ↦ ?_) (fun p ↦ ?_)⟩ <;>
  · have hL1 : (encList encBits p.1).length ≤ (encOV p).length :=
      length_le_encPair_left (encList encBits) (encList encBits) p
    have hL2 : (encList encBits p.2).length ≤ (encOV p).length :=
      length_le_encPair_right (encList encBits) (encList encBits) p
    have hd1 : listMax List.length p.1 ≤ OV.dim p := by rw [← hdim_eq]; exact le_max_left _ _
    have hd2 : listMax List.length p.2 ≤ OV.dim p := by rw [← hdim_eq]; exact le_max_right _ _
    have hsz1 : Nat.size (encList encBits p.1).length ≤ Nat.size (encOV p).length :=
      Nat.size_le_size hL1
    have hsz2 : Nat.size (encList encBits p.2).length ≤ Nat.size (encOV p).length :=
      Nat.size_le_size hL2
    have hlen1 : p.1.length ≤ (encOV p).length :=
      (length_le_length_encList encBits p.1).trans hL1
    have hlen2 : p.2.length ≤ (encOV p).length :=
      (length_le_length_encList encBits p.2).trans hL2
    have hpair_len : (encPair (encPair encNat encUnary) (encPair encNat encUnary)
          ((p.1.length, listMax List.length p.1), (p.2.length, listMax List.length p.2))).length +
          1 ≤ 10 * (Nat.size (encOV p).length + OV.dim p + 1) := by
      simp only [length_encPair, encNat_apply, encUnary_apply, List.length_replicate,
        Nat.size_eq_bits_len]
      have hs1 := Nat.size_le_size hlen1
      have hs2 := Nat.size_le_size hlen2
      omega
    set S := Nat.size (encOV p).length + OV.dim p + 1
    have hS1 : 1 ≤ S := by omega
    have hS_pow : 1 ≤ S ^ max D₀ dp := Nat.one_le_pow _ _ hS1
    have hL_le : (encOV p).length ≤ ((encOV p).length + 1) * S ^ max D₀ dp :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hS_pow)
    have hterm1 : ((encList encBits p.1).length + 1) *
        (Nat.size (encList encBits p.1).length + listMax List.length p.1 + 1) ^ D₀ ≤
        ((encOV p).length + 1) * S ^ max D₀ dp :=
      Nat.mul_le_mul (by omega)
        ((Nat.pow_le_pow_left (by omega) D₀).trans (Nat.pow_le_pow_right hS1 (le_max_left _ _)))
    have hterm2 : ((encList encBits p.2).length + 1) *
        (Nat.size (encList encBits p.2).length + listMax List.length p.2 + 1) ^ D₀ ≤
        ((encOV p).length + 1) * S ^ max D₀ dp :=
      Nat.mul_le_mul (by omega)
        ((Nat.pow_le_pow_left (by omega) D₀).trans (Nat.pow_le_pow_right hS1 (le_max_left _ _)))
    have hterm3 : ((encPair (encPair encNat encUnary) (encPair encNat encUnary)
          ((p.1.length, listMax List.length p.1), (p.2.length, listMax List.length p.2))).length +
          1) ^ dp ≤ 10 ^ dp * (((encOV p).length + 1) * S ^ max D₀ dp) := by
      calc _ ≤ (10 * S) ^ dp := Nat.pow_le_pow_left hpair_len dp
        _ = 10 ^ dp * S ^ dp := Nat.mul_pow _ _ _
        _ ≤ 10 ^ dp * S ^ max D₀ dp :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_right _ _))
        _ ≤ 10 ^ dp * (((encOV p).length + 1) * S ^ max D₀ dp) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    set W := ((encOV p).length + 1) * S ^ max D₀ dp
    have hsum : (((encOV p).length + ((encList encBits p.1).length + 1) *
          (Nat.size (encList encBits p.1).length + listMax List.length p.1 + 1) ^ D₀) +
        ((encOV p).length + ((encList encBits p.2).length + 1) *
          (Nat.size (encList encBits p.2).length + listMax List.length p.2 + 1) ^ D₀)) +
        ((encPair (encPair encNat encUnary) (encPair encNat encUnary)
          ((p.1.length, listMax List.length p.1), (p.2.length, listMax List.length p.2))).length +
          1) ^ dp ≤ 4 * W + 10 ^ dp * W := by
      have h1 : (encOV p).length + ((encList encBits p.1).length + 1) *
          (Nat.size (encList encBits p.1).length + listMax List.length p.1 + 1) ^ D₀ ≤ W + W :=
        Nat.add_le_add hL_le hterm1
      have h2 : (encOV p).length + ((encList encBits p.2).length + 1) *
          (Nat.size (encList encBits p.2).length + listMax List.length p.2 + 1) ^ D₀ ≤ W + W :=
        Nat.add_le_add hL_le hterm2
      have h3 := Nat.add_le_add (Nat.add_le_add h1 h2) hterm3
      linarith only [h3]
    calc _ ≤ 4 * W + 10 ^ dp * W := hsum
      _ = (4 + 10 ^ dp) * W := by ring
      _ ≤ (4 + 10 ^ dp) * (W + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-! ### Streaming partition of `X` into chunks of size at most `g` -/

private abbrev ChunkState := (ℕ × ℕ) × (ℕ × List (List Bool))

private def encChunkState : ChunkState ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat (encList encBits))

private def chunkNext (p : ChunkState × List Bool) : ChunkState :=
  if decide (p.1.1.1 ≤ p.1.2.1 + 1) || decide (p.1.1.2 ≤ 1) then
    ((p.1.1.1, p.1.1.2 - 1), (0, []))
  else
    ((p.1.1.1, p.1.1.2 - 1), (p.1.2.1 + 1, p.1.2.2 ++ [p.2]))

private def chunkEmit (p : ChunkState × List Bool) : List (List (List Bool)) :=
  if decide (p.1.1.1 ≤ p.1.2.1 + 1) || decide (p.1.1.2 ≤ 1) then
    [p.1.2.2 ++ [p.2]]
  else
    []

private def chunkListAux (g : ℕ) :
    ℕ → ℕ → List (List Bool) → List (List Bool) → List (List (List Bool))
  | _, _, _, [] => []
  | rem, cnt, acc, a :: rest =>
    if decide (g ≤ cnt + 1) || decide (rem ≤ 1) then
      (acc ++ [a]) :: chunkListAux g (rem - 1) 0 [] rest
    else
      chunkListAux g (rem - 1) (cnt + 1) (acc ++ [a]) rest

/-- Partition `X` into contiguous nonempty chunks of size at most `g`. -/
def ovChunkList (g : ℕ) (X : List (List Bool)) : List (List (List Bool)) :=
  chunkListAux g X.length 0 [] X

private lemma encList_chunkListAux (g rem cnt : ℕ) (acc xs : List (List Bool)) :
    encList (encList encBits) (chunkListAux g rem cnt acc xs) =
      streamEmit chunkNext (fun p ↦ encList (encList encBits) (chunkEmit p))
        ((g, rem), (cnt, acc)) xs := by
  induction xs generalizing rem cnt acc with
  | nil => rw [chunkListAux, encList_nil, streamEmit]
  | cons a rest ih =>
    rw [chunkListAux, streamEmit]
    by_cases hcond : (decide (g ≤ cnt + 1) || decide (rem ≤ 1)) = true
    · have hN : chunkNext (((g, rem), (cnt, acc)), a) = ((g, rem - 1), (0, [])) := by
        simp [chunkNext, hcond]
      have hE : chunkEmit (((g, rem), (cnt, acc)), a) = [acc ++ [a]] := by
        simp [chunkEmit, hcond]
      simp only [hcond, ↓reduceIte, hN, hE, encList_cons, encList_nil, List.append_nil, ih]
    · have hN : chunkNext (((g, rem), (cnt, acc)), a) = ((g, rem - 1), (cnt + 1, acc ++ [a])) := by
        simp [chunkNext, hcond]
      have hE : chunkEmit (((g, rem), (cnt, acc)), a) = [] := by
        simp [chunkEmit, hcond]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hN, hE, encList_nil, List.nil_append, ih]

private lemma chunkListAux_flatten (g : ℕ) (acc xs : List (List Bool))
    (hcnt : acc.length < g) (hg : 1 ≤ g) :
    (chunkListAux g xs.length acc.length acc xs).flatten =
      if xs = [] then [] else acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp [chunkListAux]
  | cons a rest ih =>
    simp only [chunkListAux, List.length_cons, List.cons_ne_nil, ↓reduceIte]
    by_cases hcond : decide (g ≤ acc.length + 1) || decide (rest.length + 1 ≤ 1)
    · simp only [hcond, ↓reduceIte, List.flatten_cons, Nat.add_sub_cancel]
      have hsub := ih [] (by simp; omega)
      cases rest with
      | nil => simp [chunkListAux]
      | cons b rest' =>
        simp only [List.cons_ne_nil, ↓reduceIte, List.nil_append, List.length_nil] at hsub
        rw [hsub, List.append_assoc, List.singleton_append]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hrest_ne : rest ≠ [] := by intro hnil; subst hnil; simp at hcond
      have hlt : (acc ++ [a]).length < g := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond; simp; omega
      have hsub := ih (acc ++ [a]) hlt
      simp only [hrest_ne, ↓reduceIte, List.length_append, List.length_singleton] at hsub
      rw [hsub, List.append_assoc, List.singleton_append]

/-- Flattening `ovChunkList g X` recovers `X` whenever `1 ≤ g`. -/
theorem ovChunkList_flatten {g : ℕ} (hg : 1 ≤ g) (X : List (List Bool)) :
    (ovChunkList g X).flatten = X := by
  unfold ovChunkList
  have h := chunkListAux_flatten g [] X (by simp; omega) hg
  cases X <;> simpa using h

private lemma chunkListAux_mem_props (g : ℕ) (acc xs : List (List Bool))
    (hcnt : acc.length < g) (hg : 1 ≤ g) :
    ∀ c ∈ chunkListAux g xs.length acc.length acc xs, 1 ≤ c.length ∧ c.length ≤ g := by
  induction xs generalizing acc with
  | nil => simp [chunkListAux]
  | cons a rest ih =>
    simp only [chunkListAux, List.length_cons]
    by_cases hcond : decide (g ≤ acc.length + 1) || decide (rest.length + 1 ≤ 1)
    · simp only [hcond, ↓reduceIte, List.mem_cons, Nat.add_sub_cancel]
      rintro c (rfl | hc)
      · simp; omega
      · exact ih [] (by simp; omega) c hc
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hlt : (acc ++ [a]).length < g := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond; simp; omega
      simpa [List.length_append] using ih (acc ++ [a]) hlt

/-- Every chunk in `ovChunkList g X` has length in `[1, g]`. -/
theorem ovChunkList_mem_length_le {g : ℕ} (hg : 1 ≤ g) (X : List (List Bool))
    {c : List (List Bool)} (hc : c ∈ ovChunkList g X) :
    1 ≤ c.length ∧ c.length ≤ g :=
  chunkListAux_mem_props g [] X (by simp; omega) hg c hc

private lemma chunkListAux_length_le (g : ℕ) (acc xs : List (List Bool))
    (hcnt : acc.length < g) (hg : 1 ≤ g) :
    (chunkListAux g xs.length acc.length acc xs).length * g ≤
      acc.length + xs.length + g := by
  induction xs generalizing acc with
  | nil => simp [chunkListAux]
  | cons a rest ih =>
    simp only [chunkListAux, List.length_cons]
    by_cases hcond : decide (g ≤ acc.length + 1) || decide (rest.length + 1 ≤ 1)
    · simp only [hcond, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
      by_cases hfull : g ≤ acc.length + 1
      · have hsub := ih [] (by simp; omega)
        simp only [List.length_nil, Nat.zero_add] at hsub
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hrem : rest.length = 0 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond; omega
        cases rest with
        | nil => simp [chunkListAux]
        | cons _ _ => simp at hrem
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      have hlt : (acc ++ [a]).length < g := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond; simp; omega
      have hsub := ih (acc ++ [a]) hlt
      simp only [List.length_append, List.length_singleton] at hsub
      omega

/-- The number of chunks in `ovChunkList g X` is at most `X.length / g + 1`. -/
theorem ovChunkList_length_le {g : ℕ} (hg : 1 ≤ g) (X : List (List Bool)) :
    (ovChunkList g X).length ≤ X.length / g + 1 := by
  have h : (ovChunkList g X).length * g ≤ X.length + g := by
    have h0 := chunkListAux_length_le g [] X (by simp; omega) hg
    simpa only [ovChunkList, List.length_nil, Nat.zero_add] using h0
  have h1 : (ovChunkList g X).length * g ≤ (X.length / g + 1) * g + (g - 1) := by
    have hdiv := Nat.div_add_mod X.length g
    have hmod := Nat.mod_lt X.length (by omega : 0 < g)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X.length / g)]
    omega
  by_contra hgt
  push Not at hgt
  have hge : ((X.length / g + 1) + 1) * g ≤ (ovChunkList g X).length * g :=
    Nat.mul_le_mul_right g (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hge
  omega

private lemma streamState_chunkNext_props {g : ℕ} (hg : 1 ≤ g) (X : List (List Bool))
    (j : ℕ) (hj : j ≤ X.length) :
    let st := streamState ((g, X.length), (0, [])) chunkNext X j
    st.1.1 = g ∧ st.1.2 = X.length - j ∧ st.2.1 = st.2.2.length ∧ st.2.2.length < g ∧
      ∀ v ∈ st.2.2, v ∈ X := by
  induction j with
  | zero => simp only [streamState, List.take_zero, List.foldl_nil, Nat.sub_zero,
      List.length_nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and]; omega
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    rw [streamState_succ _ _ _ (by omega : j < X.length)]
    simp only [chunkNext]
    split_ifs with hcond
    · refine ⟨h1, ?_, by simp, by simp; omega, by simp⟩
      dsimp only; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
      refine ⟨h1, ?_, by simp [h3], by simp; omega, ?_⟩
      · dsimp only; omega
      · intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact h5 v hv
        · exact List.getElem_mem (by omega)

private lemma computableInPolyTime_chunkNext :
    ComputableInPolyTime chunkNext (encPair encChunkState encBits) encChunkState := by
  open ComputableInPolyTime in
  have hs := fst encChunkState encBits
  have ha := snd encChunkState encBits
  have hg := hs.fst'.fst'
  have hrem := hs.fst'.snd'
  have hcnt := hs.snd'.fst'
  have hacc := hs.snd'.snd'
  have hcond : ComputableInPolyTime
      (fun p : ChunkState × List Bool ↦
        decide (p.1.1.1 ≤ p.1.2.1 + 1) || decide (p.1.1.2 ≤ 1))
      (encPair encChunkState encBits) encBool :=
    (of_finite (encOut := encBool) (fun b : Bool × Bool ↦ b.1 || b.2)).comp
      ((binary_le' hg (binary_add' hcnt (const 1))).prod (binary_le' hrem (const 1)))
  have hrem' := binary_sub' hrem (const 1)
  have hacc' := (listAppend encBits).comp (hacc.prod ((cons encBits).comp (ha.prod (const []))))
  exact hcond.ite' ((hg.prod hrem').prod ((const 0).prod (const [])))
    ((hg.prod hrem').prod ((binary_add' hcnt (const 1)).prod hacc'))

private lemma computableInPolyTime_chunkEmit :
    ComputableInPolyTime chunkEmit (encPair encChunkState encBits) (encList (encList encBits)) := by
  open ComputableInPolyTime in
  have hs := fst encChunkState encBits
  have ha := snd encChunkState encBits
  have hg := hs.fst'.fst'
  have hrem := hs.fst'.snd'
  have hcnt := hs.snd'.fst'
  have hacc := hs.snd'.snd'
  have hcond : ComputableInPolyTime
      (fun p : ChunkState × List Bool ↦
        decide (p.1.1.1 ≤ p.1.2.1 + 1) || decide (p.1.1.2 ≤ 1))
      (encPair encChunkState encBits) encBool :=
    (of_finite (encOut := encBool) (fun b : Bool × Bool ↦ b.1 || b.2)).comp
      ((binary_le' hg (binary_add' hcnt (const 1))).prod (binary_le' hrem (const 1)))
  have hacc' := (listAppend encBits).comp (hacc.prod ((cons encBits).comp (ha.prod (const []))))
  exact hcond.ite' ((cons (encList encBits)).comp (hacc'.prod (const []))) (const [])

/-- Encoded length of a chunked vector list is at most `3 * |encList encBits X|`. -/
theorem length_encList_ovChunkList_le {g : ℕ} (hg : 1 ≤ g) (X : List (List Bool)) :
    (encList (encList encBits) (ovChunkList g X)).length ≤ 3 * (encList encBits X).length := by
  have hflat : ∀ cs : List (List (List Bool)),
      (encList (encList encBits) cs).length =
        2 * (encList encBits cs.flatten).length + cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      rw [encList_cons, List.length_append, length_frame, List.flatten_cons, encList_append,
        List.length_append, List.length_cons, ih]
      omega
  rw [hflat, ovChunkList_flatten hg]
  have hlen : (ovChunkList g X).length ≤ X.length := by
    have hsum : (ovChunkList g X).length ≤ ((ovChunkList g X).map List.length).sum := by
      have : ∀ cs : List (List (List Bool)), (∀ c ∈ cs, 1 ≤ c.length) →
          cs.length ≤ (cs.map List.length).sum := by
        intro cs hcs
        induction cs with
        | nil => simp
        | cons c rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hcs c (by simp)
          have h2 := ih fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')
          omega
      exact this _ fun c hc ↦ (ovChunkList_mem_length_le hg X hc).1
    rw [← List.length_flatten, ovChunkList_flatten hg] at hsum
    exact hsum
  have := length_le_length_encList encBits X
  omega

/-- Encoded length bound for a list of bit-vectors whose entries all have length `≤ d`. -/
theorem length_encList_bits_le_of_forall_le {l : List (List Bool)} {d : ℕ}
    (hd : ∀ v ∈ l, v.length ≤ d) :
    (encList encBits l).length ≤ l.length * (2 * d + 1) := by
  rw [length_encList]
  calc (l.map fun a ↦ 2 * (encBits a).length + 1).sum
      ≤ (l.map fun _ ↦ 2 * d + 1).sum :=
        List.sum_le_sum fun a ha ↦ by have := hd a ha; rw [encBits_apply]; omega
    _ = l.length * (2 * d + 1) := by simp

private def encChunkInput : ℕ+ × List (List Bool) ↪ List Bool where
  toFun z := encPair encChunkState (encList encBits) (((z.1.val, z.2.length), (0, [])), z.2)
  inj' _ _ h := by
    have h' := (encPair encChunkState (encList encBits)).injective h
    exact Prod.ext
      (Subtype.ext (congrArg (fun p : ChunkState × List (List Bool) ↦ p.1.1.1) h'))
      (congrArg (fun p : ChunkState × List (List Bool) ↦ p.2) h')

/-- Streaming partition of `p.1` into chunks of size at most `ovChunkSize q p`, with chunker
degree `D` independent of `q`. -/
theorem exists_computableInO_ovChunkList :
    ∃ D : ℕ, ∀ q : ℕ, 1 ≤ q →
      ∃ D' : ℕ, ComputableInO (fun p : List (List Bool) × List (List Bool) ↦
          ovChunkList (ovChunkSize q p) p.1)
        encOV (encList (encList encBits))
        (fun p ↦ ((encOV p).length + 1) *
          (Nat.size (encOV p).length + OV.dim p + 1) ^ D' +
          (p.1.length + 1) * (ovChunkSize q p * (OV.dim p + 1) +
            Nat.size (encOV p).length + 1) ^ D)
        (fun p ↦ ((encOV p).length + 1) *
          (Nat.size (encOV p).length + OV.dim p + 1) ^ D' +
          (p.1.length + 1) * (ovChunkSize q p * (OV.dim p + 1) +
            Nat.size (encOV p).length + 1) ^ D) := by
  let lMax : ℕ+ × List (List Bool) → ℕ := fun z ↦
    20 + 6 * Nat.size z.1.val + 6 * Nat.size z.2.length +
      z.1.val * (2 * listMax List.length z.2 + 1) + listMax List.length z.2
  obtain ⟨cC, dC, hstream⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encBits) (encS := encChunkState) (encB := encList encBits)
    (encIn := encChunkInput)
    (init := fun z : ℕ+ × List (List Bool) ↦ ((z.1.val, z.2.length), (0, [])))
    (elems := fun z : ℕ+ × List (List Bool) ↦ z.2)
    (fun _ ↦ rfl)
    computableInPolyTime_chunkNext computableInPolyTime_chunkEmit
    (g := fun z : ℕ+ × List (List Bool) ↦ ovChunkList z.1.val z.2)
    (fun z ↦ encList_chunkListAux z.1.val z.2.length 0 [] z.2)
    (lMax := lMax)
    (fun z j hj ↦ by
      have hg : 1 ≤ z.1.val := z.1.pos
      obtain ⟨h1, h2, h3, h4, h5⟩ := streamState_chunkNext_props hg z.2 j hj
      set st := streamState ((z.1.val, z.2.length), (0, [])) chunkNext z.2 j
      have hacc : (encList encBits st.2.2).length ≤
          z.1.val * (2 * listMax List.length z.2 + 1) := by
        refine (length_encList_bits_le_of_forall_le fun v hv ↦
          le_listMax (f := List.length) (h5 v hv)).trans ?_
        exact Nat.mul_le_mul_right _ (le_of_lt h4)
      have hs1 : (encNat st.1.1).length ≤ Nat.size z.1.val := by
        rw [h1, encNat_apply, Nat.size_eq_bits_len]
      have hs2 : (encNat st.1.2).length ≤ Nat.size z.2.length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      have hs3 : (encNat st.2.1).length ≤ Nat.size z.1.val := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      simp only [encChunkState, length_encPair, lMax]; omega)
    (fun z j hj ↦ by
      have hmem : z.2[j] ∈ z.2 := List.getElem_mem hj
      have hle : (encBits z.2[j]).length ≤ listMax List.length z.2 := by
        rw [encBits_apply]; exact le_listMax (f := List.length) hmem
      dsimp only [lMax]; omega)
  have hchunk_inO : ComputableInO (fun z : ℕ+ × List (List Bool) ↦ ovChunkList z.1.val z.2)
      encChunkInput (encList (encList encBits))
      (fun z ↦ (encChunkInput z).length + (z.2.length + 1) * (lMax z + 1) ^ dC)
      (fun z ↦ (encChunkInput z).length + (z.2.length + 1) * (lMax z + 1) ^ dC) := by
    refine ComputableInO.of_bounds hstream (cC + 3) (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
    · exact Nat.mul_le_mul_right _ (Nat.le_add_right cC 3)
    · have h1 : (lMax z + 1) ^ dC ≤ (z.2.length + 1) * (lMax z + 1) ^ dC :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact Nat.mul_le_mul (Nat.le_add_right cC 3) (by omega)
    · have hle := length_encList_ovChunkList_le z.1.pos z.2
      have hR : (encList encBits z.2).length ≤ (encChunkInput z).length :=
        length_le_encPair_right encChunkState (encList encBits)
          (((z.1.val, z.2.length), (0, [])), z.2)
      exact hle.trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨dC, fun q hq ↦ ?_⟩
  obtain ⟨Dm, hmeta⟩ := exists_computableInO_ovMeta q
  have hprep : ComputableInO
      (fun p : List (List Bool) × List (List Bool) ↦
        (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1) :
          List (List Bool) × List (List Bool) → ℕ+ × List (List Bool))
      encOV encChunkInput
      (fun p ↦ ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm)
      (fun p ↦ ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm) := by
    have hst : ComputableInO
        (fun p : List (List Bool) × List (List Bool) ↦
          (((ovChunkSize q p, p.1.length), (0, ([] : List (List Bool)))), p.1))
        encOV (encPair encChunkState (encList encBits))
        (fun p ↦ (((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm +
            (encOV p).length) + (encOV p).length)
        (fun p ↦ (((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm +
            (encOV p).length) + (encOV p).length) :=
      ((hmeta.fst').prod (ComputableInO.const (0, ([] : List (List Bool))))).prod
        (ComputableInO.fst (encList encBits) (encList encBits))
    refine (hst.mono 3 (fun p ↦ ?_) (fun p ↦ ?_)).of_enc_eq fun _ ↦ rfl <;>
    · have h1 : 1 ≤ (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hL : (encOV p).length ≤
          ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ h1)
      omega
  have hcomp := hchunk_inO.comp hprep
  refine ⟨Dm, hcomp.mono (36 ^ dC + 45) (fun p ↦ ?_) (fun p ↦ ?_)⟩ <;>
  · have hg_le : ovChunkSize q p ≤ (encOV p).length + 1 := by
      have hpow : ovChunkSize q p ≤ (ovChunkSize q p) ^ q := Nat.le_self_pow (by omega) _
      have hpow2 : (ovChunkSize q p) ^ q ≤ p.1.length + p.2.length + 1 := by
        unfold ovChunkSize; rw [← Nat.pow_mul]
        exact (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)).trans
          (Nat.pow_log_le_self 2 (by omega))
      have hlen_enc : p.1.length + p.2.length ≤ (encOV p).length := by
        rw [encOV, length_encPair]
        have := length_le_length_encList encBits p.1
        have := length_le_length_encList encBits p.2
        omega
      omega
    have hXlen : p.1.length ≤ (encOV p).length :=
      (length_le_length_encList encBits p.1).trans
        (length_le_encPair_left (encList encBits) (encList encBits) p)
    have hd1 : listMax List.length p.1 ≤ OV.dim p := by
      simp only [OV.dim, listMax_append_eq]; exact le_max_left _ _
    have hsz_g : Nat.size (ovChunkSize q p) ≤ Nat.size (encOV p).length + 2 := by
      have h1 := Nat.size_le_size hg_le
      have h2 := Nat.size_add_le (encOV p).length 1
      have h3 : Nat.size 1 = 1 := by decide
      omega
    have hsz_x : Nat.size p.1.length ≤ Nat.size (encOV p).length := Nat.size_le_size hXlen
    have hlMax_le : lMax (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1) + 1 ≤
        36 * (ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1) := by
      dsimp only [lMax]
      have hmul1 : ovChunkSize q p * (2 * listMax List.length p.1 + 1) ≤
          2 * (ovChunkSize q p * (OV.dim p + 1)) := by
        calc ovChunkSize q p * (2 * listMax List.length p.1 + 1)
            ≤ ovChunkSize q p * (2 * (OV.dim p + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (ovChunkSize q p * (OV.dim p + 1)) := by ring
      have hmul2 : listMax List.length p.1 ≤ ovChunkSize q p * (OV.dim p + 1) := by
        have := ovChunkSize_pos q p; nlinarith
      change 20 + 6 * Nat.size (ovChunkSize q p) + 6 * Nat.size p.1.length +
        ovChunkSize q p * (2 * listMax List.length p.1 + 1) + listMax List.length p.1 + 1 ≤ _
      omega
    have hpow_lMax : (lMax (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1) + 1) ^ dC ≤
        36 ^ dC * (ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1) ^ dC := by
      calc _ ≤ (36 * (ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1)) ^ dC :=
            Nat.pow_le_pow_left hlMax_le dC
        _ = _ := Nat.mul_pow _ _ _
    have henc_in : (encChunkInput (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1)).length ≤
        40 * (((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm) := by
      have h1 : (encChunkInput (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1)).length ≤
          40 * ((encOV p).length + 1) := by
        change (encPair encChunkState (encList encBits)
          (((ovChunkSize q p, p.1.length), (0, [])), p.1)).length ≤ 40 * ((encOV p).length + 1)
        simp only [encChunkState, length_encPair, encNat_apply, encList_nil,
          List.length_nil, Nat.size_eq_bits_len]
        have hXenc : (encList encBits p.1).length ≤ (encOV p).length :=
          length_le_encPair_left (encList encBits) (encList encBits) p
        have hsz_le : Nat.size (encOV p).length ≤ (encOV p).length := Nat.size_le_self _
        have hsz0 : Nat.size 0 = 0 := by decide
        omega
      have hpow1 : 1 ≤ (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      exact h1.trans (Nat.mul_le_mul_left 40 (Nat.le_mul_of_pos_right _ hpow1))
    set A := ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm
    set B := (p.1.length + 1) *
      (ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1) ^ dC
    have hmul_p : (p.1.length + 1) * (lMax (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1) + 1) ^ dC ≤
        36 ^ dC * B := by
      calc _ ≤ (p.1.length + 1) *
            (36 ^ dC * (ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1) ^ dC) :=
            Nat.mul_le_mul_left _ hpow_lMax
        _ = 36 ^ dC * B := by dsimp only [B]; ring
    have hsum : A + ((encChunkInput (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1)).length +
        (p.1.length + 1) * (lMax (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1) + 1) ^ dC) ≤
        45 * A + 36 ^ dC * B := by
      have h1 : A + (encChunkInput (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1)).length ≤
          45 * A := by
        have hA : (encChunkInput (⟨ovChunkSize q p, ovChunkSize_pos q p⟩, p.1)).length ≤ 40 * A :=
          henc_in
        omega
      have h2 := Nat.add_le_add h1 hmul_p
      linarith only [h2]
    have hle : 45 * A + 36 ^ dC * B ≤ (36 ^ dC + 45) * (A + B + 1) := by
      have h1 : 45 * A ≤ (36 ^ dC + 45) * A := Nat.mul_le_mul_right A (Nat.le_add_left _ _)
      have h2 : 36 ^ dC * B ≤ (36 ^ dC + 45) * B := Nat.mul_le_mul_right B (Nat.le_add_right _ _)
      calc 45 * A + 36 ^ dC * B
          ≤ (36 ^ dC + 45) * A + (36 ^ dC + 45) * B := Nat.add_le_add h1 h2
        _ = (36 ^ dC + 45) * (A + B) := by ring
        _ ≤ (36 ^ dC + 45) * (A + B + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact hsum.trans hle

/-- Generic fold calling an index decider `gIdx` over a list of texts `ts x` with shared query
batch `qs x`. -/
theorem computableInO_foldl_index {Text Query : Type}
    {encT : Text ↪ List Bool} {encQ : Query ↪ List Bool}
    {gIdx : Text × List Query → Bool} {tIdx : Text × List Query → ℕ}
    (hgIdx : ComputableInO gIdx (encPair encT (encList encQ)) encBool tIdx tIdx)
    {γ : Type} {encIn : γ ↪ List Bool}
    {qs : γ → List Query} {ts : γ → List Text} {Tq Tt tMax : γ → ℕ}
    (hqs : ComputableInO qs encIn (encList encQ) Tq Tq)
    (hts : ComputableInO ts encIn (encList encT) Tt Tt)
    (htMax : ∀ x T, T ∈ ts x → tIdx (T, qs x) ≤ tMax x) :
    ComputableInO (fun x ↦ (ts x).any fun T ↦ gIdx (T, qs x)) encIn encBool
      (fun x ↦ Tq x + Tt x + (encIn x).length + ((ts x).length + 1) *
        (tMax x + (encList encQ (qs x)).length + (encList encT (ts x)).length + 1))
      (fun x ↦ Tq x + Tt x + (encIn x).length + ((ts x).length + 1) *
        (tMax x + (encList encQ (qs x)).length + (encList encT (ts x)).length + 1)) := by
  let encP := encList encQ
  let encS := encPair (encPair encP encBool) encT
  have harg : ComputableInO (fun p : (List Query × Bool) × Text ↦ (p.2, p.1.1))
      encS (encPair encT encP)
      (fun p ↦ (encS p).length + (encS p).length)
      (fun p ↦ (encS p).length + (encS p).length) :=
    (ComputableInO.snd (encPair encP encBool) encT).prod
      ((ComputableInO.fst (encPair encP encBool) encT).fst')
  have hcall : ComputableInO (fun p : (List Query × Bool) × Text ↦ gIdx (p.2, p.1.1))
      encS encBool
      (fun p ↦ ((encS p).length + (encS p).length) + tIdx (p.2, p.1.1))
      (fun p ↦ ((encS p).length + (encS p).length) + tIdx (p.2, p.1.1)) :=
    hgIdx.comp harg
  have hpair : ComputableInO (fun p : (List Query × Bool) × Text ↦ (p.1.2, gIdx (p.2, p.1.1)))
      encS (encPair encBool encBool)
      (fun p ↦ (encS p).length + (((encS p).length + (encS p).length) + tIdx (p.2, p.1.1)))
      (fun p ↦ (encS p).length + (((encS p).length + (encS p).length) + tIdx (p.2, p.1.1))) :=
    ((ComputableInO.fst (encPair encP encBool) encT).snd').prod hcall
  obtain ⟨dor, _, hdeg_or⟩ :=
    (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      (fun b : Bool × Bool ↦ b.1 || b.2)).exists_degree
  have hstep_raw := hdeg_or.inO.comp hpair
  have hstep : ComputableInO (fun p : (List Query × Bool) × Text ↦ p.1.2 || gIdx (p.2, p.1.1))
      encS encBool
      (fun p ↦ (encS p).length + tIdx (p.2, p.1.1) + 1)
      (fun p ↦ (encS p).length + tIdx (p.2, p.1.1) + 1) := by
    refine hstep_raw.mono (5 ^ dor + 4) (fun p ↦ ?_) (fun p ↦ ?_) <;>
    · have hlen_bb : (encPair encBool encBool (p.1.2, gIdx (p.2, p.1.1))).length + 1 = 5 := by
        simp [encBool_apply]
      simp only [hlen_bb]
      set W := (encS p).length + tIdx (p.2, p.1.1)
      have hexp : (5 ^ dor + 4) * (W + 1 + 1) =
          5 ^ dor * W + 4 * W + 2 * 5 ^ dor + 8 := by ring
      omega
  have hfold := ComputableInO.foldlWith (encA := encT) (encL := encList encT)
    (encB := encBool) (encP := encP)
    (par := qs) (list := ts) (init := fun _ ↦ false)
    (step := fun q acc T ↦ acc || gIdx (T, q))
    hqs hts (ComputableInO.constZero false) hstep
    (R := fun x ↦ 4 * (encP (qs x)).length + (encList encT (ts x)).length + tMax x + 8)
    (Q := fun x ↦ 4 * (encP (qs x)).length + (encList encT (ts x)).length + tMax x + 8)
    (B := fun _ ↦ 1)
    (fun x i hi ↦ by
      have hmem : (ts x)[i] ∈ ts x := List.getElem_mem hi
      have hte := length_le_encList_of_mem encT hmem
      have hti := htMax x (ts x)[i] hmem
      simp only [encS, length_encPair, encBool_apply, List.length_singleton]; omega)
    (fun x i hi ↦ by
      have hmem : (ts x)[i] ∈ ts x := List.getElem_mem hi
      have hte := length_le_encList_of_mem encT hmem
      have hti := htMax x (ts x)[i] hmem
      simp only [encS, length_encPair, encBool_apply, List.length_singleton]; omega)
    (fun _ _ _ ↦ by simp [encBool_apply])
  have heq : ∀ (q : List Query) (l : List Text) (b : Bool),
      l.foldl (fun acc T ↦ acc || gIdx (T, q)) b = (b || l.any fun T ↦ gIdx (T, q)) := by
    intro q l b
    induction l generalizing b with
    | nil => simp
    | cons T rest ih => simp [ih, Bool.or_assoc]
  have hres := hfold.of_enc_eq (encC := encBool)
    (g := fun x ↦ (ts x).any fun T ↦ gIdx (T, qs x)) fun x ↦ by
      simp only [heq, Bool.false_or]
  refine hres.mono 12 (fun x ↦ ?_) (fun x ↦ ?_)
  · set K := ((ts x).length + 1)
    have hmul : K * (4 * (encP (qs x)).length + (encList encT (ts x)).length + tMax x + 8 + 1 +
        (encP (qs x)).length + (encList encT (ts x)).length) ≤
        9 * (K * (tMax x + (encP (qs x)).length + (encList encT (ts x)).length + 1)) := by
      calc K * (4 * (encP (qs x)).length + (encList encT (ts x)).length + tMax x + 8 + 1 +
              (encP (qs x)).length + (encList encT (ts x)).length)
          ≤ K * (9 * (tMax x + (encP (qs x)).length + (encList encT (ts x)).length + 1)) :=
            Nat.mul_le_mul_left K (by omega)
        _ = _ := by ring
    dsimp only [encP] at hmul ⊢
    omega
  · have h1 : tMax x + (encP (qs x)).length + (encList encT (ts x)).length + 1 ≤
        ((ts x).length + 1) *
          (tMax x + (encP (qs x)).length + (encList encT (ts x)).length + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [encP] at h1 ⊢
    omega

/-- Convert a time bound in terms of `(|X| + |Y| + 1) ^ (2 - ε) * (d + 1) ^ e` into a
`DecidableInTimeO OV encOV` bound in terms of `(|X| + |Y|) ^ (2 - ε) * (d + 1) ^ e`. -/
theorem decidableInTimeO_OV_of_shifted_bound
    {g : List (List Bool) × List (List Bool) → Bool}
    {t S : List (List Bool) × List (List Bool) → ℕ}
    (hg : ComputableInO g encOV encBool t S)
    (hOV : ∀ p, p ∈ OV ↔ g p = true)
    {ε C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C) {e : ℕ}
    (ht : ∀ p, (t p : ℝ) ≤
      C * (((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε) * ((OV.dim p : ℝ) + 1) ^ e) + C) :
    DecidableInTimeO OV encOV
      (fun p ↦ ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) * ((OV.dim p : ℝ) + 1) ^ e) := by
  refine (DecidableInTimeO.of_computableInO hg hOV ht).mono (⌈4 * C + 2 * C⌉₊ + 1)
    (fun p ↦ ?_) (fun p ↦ by positivity)
  have hC_ceil : 4 * C + 2 * C ≤ ((⌈4 * C + 2 * C⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (4 * C + 2 * C); push_cast; linarith
  rcases Nat.eq_zero_or_pos (p.1.length + p.2.length) with hN | hN
  · have h1 : p.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : p.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hdim : OV.dim p = 0 := by simp [OV.dim, h1, h2, listMax]
    have h0pow : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp only [hN, hdim, Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow, one_pow, mul_one,
      h0pow, mul_zero]
    linarith
  · have hle : ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ≤
        2 * ((p.1.length + p.2.length : ℕ) : ℝ) := by
      have : p.1.length + p.2.length + 1 ≤ 2 * (p.1.length + p.2.length) := by omega
      exact_mod_cast this
    have hrpow : ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε) ≤
        4 * ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) := by
      have h2le : (2 : ℝ) ^ (2 - ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε)
          ≤ (2 * ((p.1.length + p.2.length : ℕ) : ℝ)) ^ (2 - ε) :=
            Real.rpow_le_rpow (by positivity) hle (by linarith)
        _ = (2 : ℝ) ^ (2 - ε) * ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = 4 * ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) := by norm_num
    have hY0 : (0 : ℝ) ≤ ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) *
        ((OV.dim p : ℝ) + 1) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hrpow
      (by positivity : (0 : ℝ) ≤ ((OV.dim p : ℝ) + 1) ^ e)
    nlinarith only [hC, hC_ceil, hY0, hmul]

/-- Helper bounding `((L + 1) : ℝ)` by `6 * M * (d + 1)`. -/
theorem length_encOV_add_one_rle (p : List (List Bool) × List (List Bool)) :
    (((encOV p).length + 1 : ℕ) : ℝ) ≤
      6 * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) * ((OV.dim p : ℝ) + 1) := by
  have h := OV.length_encOV_le p
  have h' : (encOV p).length + 1 ≤ 6 * (p.1.length + p.2.length + 1) * (OV.dim p + 1) := by
    nlinarith
  have hcast : (((encOV p).length + 1 : ℕ) : ℝ) ≤
      ((6 * (p.1.length + p.2.length + 1) * (OV.dim p + 1) : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at hcast ⊢
  linarith

/-- Helper bounding `((ts.length + 1 : ℕ) : ℝ)` for `ts = ovChunkList (ovChunkSize q p) p.1`. -/
theorem ovChunkList_length_add_one_rle {q : ℕ} (hq : 1 ≤ q)
    (p : List (List Bool) × List (List Bool)) :
    (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) ≤
      4 * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (1 - (1 : ℝ) / q) := by
  set M : ℝ := ((p.1.length + p.2.length + 1 : ℕ) : ℝ)
  have hM1 : (1 : ℝ) ≤ M := by
    dsimp only [M]; exact_mod_cast (by omega : 1 ≤ p.1.length + p.2.length + 1)
  have hM0 : (0 : ℝ) < M := by linarith
  have hgpos : (0 : ℝ) < (ovChunkSize q p : ℝ) := by exact_mod_cast ovChunkSize_pos q p
  have hlen := ovChunkList_length_le (ovChunkSize_pos q p) p.1
  have hdiv : ((p.1.length / ovChunkSize q p : ℕ) : ℝ) ≤ M / (ovChunkSize q p : ℝ) := by
    rw [le_div_iff₀ hgpos]
    have hnat : p.1.length / ovChunkSize q p * ovChunkSize q p ≤ p.1.length + p.2.length + 1 :=
      (Nat.div_mul_le_self _ _).trans (by omega)
    dsimp only [M]; exact_mod_cast hnat
  have hinv : M / (ovChunkSize q p : ℝ) ≤ 2 * M ^ (1 - (1 : ℝ) / q) := by
    rw [div_le_iff₀ hgpos]
    have hlow := rpow_le_two_mul_ovChunkSize hq p
    calc M = M ^ ((1 - (1 : ℝ) / q) + (1 : ℝ) / q) := by rw [sub_add_cancel, Real.rpow_one]
      _ = M ^ (1 - (1 : ℝ) / q) * M ^ ((1 : ℝ) / q) := Real.rpow_add hM0 _ _
      _ ≤ M ^ (1 - (1 : ℝ) / q) * (2 * (ovChunkSize q p : ℝ)) := by gcongr
      _ = 2 * M ^ (1 - (1 : ℝ) / q) * (ovChunkSize q p : ℝ) := by ring
  have h1le : (1 : ℝ) ≤ M ^ (1 - (1 : ℝ) / q) := by
    apply Real.one_le_rpow hM1
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hq1
  have hcast : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) ≤
      ((p.1.length / ovChunkSize q p : ℕ) : ℝ) + 2 := by
    have : (ovChunkList (ovChunkSize q p) p.1).length + 1 ≤
        p.1.length / ovChunkSize q p + 2 := by omega
    exact_mod_cast this
  linarith

/-- Helper bounding `(Nat.size (encOV p).length + 1 : ℝ) ^ D` by `K * M ^ δ * (d + 1)`
for any `0 < δ ≤ 1`. -/
theorem exists_size_encOV_pow_le_rpow (D : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : List (List Bool) × List (List Bool),
      ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) ^ D ≤
        K * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ δ * ((OV.dim p : ℝ) + 1) := by
  obtain ⟨K₀, hK₀, hbd⟩ := Nat.exists_size_add_one_pow_le_mul_rpow D hδ
  refine ⟨6 * K₀, by linarith, fun p ↦ ?_⟩
  have hL := length_encOV_add_one_rle p
  have hd1 : (1 : ℝ) ≤ (OV.dim p : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
  have h6 : (6 : ℝ) ^ δ ≤ 6 := by
    calc (6 : ℝ) ^ δ ≤ (6 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 6 := Real.rpow_one 6
  have hd_rpow : ((OV.dim p : ℝ) + 1) ^ δ ≤ (OV.dim p : ℝ) + 1 := by
    calc ((OV.dim p : ℝ) + 1) ^ δ ≤ ((OV.dim p : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 hδ1
      _ = (OV.dim p : ℝ) + 1 := Real.rpow_one _
  calc ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) ^ D
      ≤ K₀ * (((encOV p).length : ℝ) + 1) ^ δ := hbd (encOV p).length
    _ ≤ K₀ * (6 * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) * ((OV.dim p : ℝ) + 1)) ^ δ := by
        gcongr; simpa [Nat.cast_add, Nat.cast_one] using hL
    _ = K₀ * ((6 : ℝ) ^ δ * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ δ *
        ((OV.dim p : ℝ) + 1) ^ δ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ K₀ * (6 * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ δ * ((OV.dim p : ℝ) + 1)) := by
        gcongr
    _ = 6 * K₀ * ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ δ * ((OV.dim p : ℝ) + 1) := by ring

/-- Uniform real envelope for the two chunker time terms (`ovMeta` + `ovChunkList`) whenever
`4 * Dc ≤ q` and `ε₁ ≤ 1 / 4`. -/
theorem ovChunkList_time_rle {q D' Dc E : ℕ} (hq1 : 1 ≤ q) (hDcq : 4 * Dc ≤ q)
    (hED' : D' + 2 ≤ E) (hEDc : Dc + 1 ≤ E) {ε₁ : ℝ} (hε₁ : ε₁ ≤ 1 / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : List (List Bool) × List (List Bool),
      ((((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ D' +
        (p.1.length + 1) * (ovChunkSize q p * (OV.dim p + 1) +
          Nat.size (encOV p).length + 1) ^ Dc : ℕ) : ℝ) ≤
      K * (((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε₁) * ((OV.dim p : ℝ) + 1) ^ E) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨K₁, hK₁, hsz₁⟩ :=
    exists_size_encOV_pow_le_rpow D' (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨K₂, hK₂, hsz₂⟩ :=
    exists_size_encOV_pow_le_rpow Dc (δ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨6 * 2 ^ D' * K₁ + 2 ^ Dc * K₂, by positivity, fun p ↦ ?_⟩
  set M : ℝ := ((p.1.length + p.2.length + 1 : ℕ) : ℝ)
  set dR : ℝ := (OV.dim p : ℝ) + 1
  set gR : ℝ := (ovChunkSize q p : ℝ)
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 1 ≤ p.1.length + p.2.length + 1)
  have hM0 : 0 < M := by linarith
  have hd1 : 1 ≤ dR := by linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
  have hg1 : 1 ≤ gR := by dsimp only [gR]; exact_mod_cast ovChunkSize_pos q p
  have hL : (((encOV p).length + 1 : ℕ) : ℝ) ≤ 6 * M * dR := length_encOV_add_one_rle p
  have hg_ub : gR ≤ M ^ ((1 : ℝ) / q) := ovChunkSize_rpow_le hq1 p
  have hM_mono : ∀ r : ℝ, r ≤ 2 - ε₁ → M ^ r ≤ M ^ (2 - ε₁) :=
    fun r hr ↦ Real.rpow_le_rpow_of_exponent_le hM1 hr
  have hd_mono : ∀ k : ℕ, k ≤ E → dR ^ k ≤ dR ^ E := fun k hk ↦ pow_le_pow_right₀ hd1 hk
  have hXlen_le : ((p.1.length + 1 : ℕ) : ℝ) ≤ M := by
    dsimp only [M]; exact_mod_cast (by omega : p.1.length + 1 ≤ p.1.length + p.2.length + 1)
  have hT2a : ((((encOV p).length + 1) *
      (Nat.size (encOV p).length + OV.dim p + 1) ^ D' : ℕ) : ℝ) ≤
      6 * 2 ^ D' * K₁ * (M ^ (2 - ε₁) * dR ^ E) := by
    have hbase : ((Nat.size (encOV p).length + OV.dim p + 1 : ℕ) : ℝ) ≤
        2 * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) * dR := by
      have h1 : (1 : ℝ) ≤ ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Nat.size (encOV p).length + 1)
      push_cast; nlinarith only [h1, hd1]
    have hpow : ((Nat.size (encOV p).length + OV.dim p + 1 : ℕ) : ℝ) ^ D' ≤
        2 ^ D' * (K₁ * M ^ ((1 : ℝ) / 4) * dR) * dR ^ D' := by
      calc _ ≤ (2 * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) * dR) ^ D' :=
            pow_le_pow_left₀ (by positivity) hbase D'
        _ = 2 ^ D' * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) ^ D' * dR ^ D' := by
            rw [mul_pow, mul_pow]
        _ ≤ 2 ^ D' * (K₁ * M ^ ((1 : ℝ) / 4) * dR) * dR ^ D' := by gcongr; exact hsz₁ p
    have hM_54 : M * M ^ ((1 : ℝ) / 4) ≤ M ^ (2 - ε₁) := by
      rw [← Real.rpow_one_add' (by positivity) (by norm_num)]
      exact hM_mono (1 + 1 / 4) (by linarith)
    have hd_D' : dR * dR * dR ^ D' ≤ dR ^ E := by
      have : dR * dR * dR ^ D' = dR ^ (D' + 2) := by ring
      rw [this]; exact hd_mono (D' + 2) hED'
    push_cast
    have hL' : ((encOV p).length : ℝ) + 1 ≤ 6 * M * dR := by simpa using hL
    calc (((encOV p).length : ℝ) + 1) * ((Nat.size (encOV p).length : ℝ) + (OV.dim p : ℝ) + 1) ^ D'
        ≤ (6 * M * dR) * (2 ^ D' * (K₁ * M ^ ((1 : ℝ) / 4) * dR) * dR ^ D') := by
          refine mul_le_mul hL' ?_ (by positivity) (by positivity)
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hpow
      _ = 6 * 2 ^ D' * K₁ * ((M * M ^ ((1 : ℝ) / 4)) * (dR * dR * dR ^ D')) := by ring
      _ ≤ 6 * 2 ^ D' * K₁ * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
  have hT2b : (((p.1.length + 1) * (ovChunkSize q p * (OV.dim p + 1) +
      Nat.size (encOV p).length + 1) ^ Dc : ℕ) : ℝ) ≤
      2 ^ Dc * K₂ * (M ^ (2 - ε₁) * dR ^ E) := by
    have hbase : ((ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1 : ℕ) : ℝ) ≤
        2 * (gR * dR) * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Nat.size (encOV p).length + 1)
      have hgd : 1 ≤ gR * dR := one_le_mul_of_one_le_of_one_le hg1 hd1
      push_cast; nlinarith only [h1, hgd]
    have hpow : ((ovChunkSize q p * (OV.dim p + 1) + Nat.size (encOV p).length + 1 : ℕ) : ℝ) ^ Dc ≤
        2 ^ Dc * (M ^ ((Dc : ℝ) / q) * dR ^ Dc) * (K₂ * M ^ ((1 : ℝ) / 4) * dR) := by
      have hg_pow : gR ^ Dc ≤ M ^ ((Dc : ℝ) / q) := by
        calc gR ^ Dc ≤ (M ^ ((1 : ℝ) / q)) ^ Dc := pow_le_pow_left₀ (by positivity) hg_ub Dc
          _ = M ^ ((1 : ℝ) / q * (Dc : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          _ = M ^ ((Dc : ℝ) / q) := by congr 1; ring
      calc _ ≤ (2 * (gR * dR) * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ)) ^ Dc :=
            pow_le_pow_left₀ (by positivity) hbase Dc
        _ = 2 ^ Dc * (gR ^ Dc * dR ^ Dc) * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) ^ Dc := by
            rw [mul_pow, mul_pow, mul_pow]
        _ ≤ 2 ^ Dc * (M ^ ((Dc : ℝ) / q) * dR ^ Dc) * (K₂ * M ^ ((1 : ℝ) / 4) * dR) := by
            gcongr; exact hsz₂ p
    have hDc_q : (Dc : ℝ) / q ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]
      have hnat : Dc * 4 ≤ 1 * q := by omega
      exact_mod_cast hnat
    have hM_exp : M * M ^ ((Dc : ℝ) / q) * M ^ ((1 : ℝ) / 4) ≤ M ^ (2 - ε₁) := by
      calc M * M ^ ((Dc : ℝ) / q) * M ^ ((1 : ℝ) / 4)
          = M ^ (1 : ℝ) * M ^ ((Dc : ℝ) / q) * M ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = M ^ (1 + (Dc : ℝ) / q + 1 / 4) := by
            rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
        _ ≤ M ^ (2 - ε₁) := hM_mono _ (by linarith)
    have hd_Dc : dR ^ Dc * dR ≤ dR ^ E := by
      have : dR ^ Dc * dR = dR ^ (Dc + 1) := by ring
      rw [this]; exact hd_mono (Dc + 1) hEDc
    push_cast
    calc ((p.1.length : ℝ) + 1) *
          ((ovChunkSize q p : ℝ) * ((OV.dim p : ℝ) + 1) + (Nat.size (encOV p).length : ℝ) + 1) ^ Dc
        ≤ M * (2 ^ Dc * (M ^ ((Dc : ℝ) / q) * dR ^ Dc) * (K₂ * M ^ ((1 : ℝ) / 4) * dR)) := by
          refine mul_le_mul (by simpa using hXlen_le) ?_ (by positivity) (by positivity)
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_assoc] using hpow
      _ = 2 ^ Dc * K₂ * ((M * M ^ ((Dc : ℝ) / q) * M ^ ((1 : ℝ) / 4)) * (dR ^ Dc * dR)) := by ring
      _ ≤ 2 ^ Dc * K₂ * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
  push_cast
  push_cast at hT2a hT2b
  linarith

end StreamingHelpers

end Papers.arxiv_2607_08566
