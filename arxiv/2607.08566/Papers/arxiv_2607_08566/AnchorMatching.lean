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

public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2607_08566.Defs
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Light Anchor Matching via Overlap-Save FFT (`Lemma 2`)

Formalization of Lemma 2 (`lem:anchor`, `main.tex:248-264`) of Estéban Gabory, *Algorithms and
Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`), under standard Lean
axioms.

## Main definitions

* `matchedWidthCount`: number of width-`k` segments of `T` fully covered by `[p, p + |P|)` whose
  slice matches some string in that segment (`main.tex:249`).
* `occPositions`, `occCount`, `heavyVocab`, `lightVocab`: occurrence counts in `P` and the
  heavy-light partition of `𝒱_k` (`main.tex:253`).
* `AnchorOp`, `heavyConvAlgo`, `anchorAlgo`: executable `Cslib.FreeM` algorithm for Lemma 2
  (`lem:anchor`), computing heavy-string cross-correlations via overlap-save chunking over
  `Cslib.Query.fftMul` and light-string matches via suffix-tree occurrence reporting.
* `tauOpt`: optimal heavy-light threshold `τ_k = max(1, ⌊√(L m (log₂ m + 6) / B_k)⌋)`.

## Main results

* `card_heavyVocab_mul_le`: at most `m / τ` heavy strings of width `k` (`main.tex:259`).
* `heavyConvAlgo_eval`, `heavyConvAlgo_cost_le`: exactness and `O(L log m)` arithmetic-query
  cost of overlap-save `Cslib.Query.fftMul` convolution (`main.tex:255-259`).
* `lemma_anchor_correct`, `lemma_anchor_cost_natLog`, `lemma_anchor_cost`: Lemma 2
  (`lem:anchor`, `main.tex:248-264`), computing width-`k` anchor contributions in
  `O(N_k + √(L m B_k log m))` operations.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.FreeM
open Cslib.Query (ArithQuery fftMul)

section HeavyLightFFT

variable {α : Type*}

/-- Number of width-`k` segments of `T` fully covered by `[p, p + |P|)` whose slice matches
some string in that segment (`main.tex:249`). -/
@[expose] def matchedWidthCount [DecidableEq α] (T : GDString α) (P : List α) (k p : ℕ) : ℕ :=
  ((List.finRange T.length).filter fun i ↦
    decide (T.segments[i.val].width = k ∧ p ≤ T.leftPos i.val ∧
      T.rightPos i.val ≤ p + P.length ∧
      (P.drop (T.leftPos i.val - p)).take k ∈ T.segments[i.val].strings)).length

/-- Characterization of `matchedWidthCount` as the length of the filtered `List.finRange`. -/
theorem matchedWidthCount_eq_filter_length [DecidableEq α] (T : GDString α) (P : List α)
    (k p : ℕ) :
    matchedWidthCount T P k p =
      ((List.finRange T.length).filter fun i ↦
        decide (T.segments[i.val].width = k ∧ p ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p + P.length ∧
          (P.drop (T.leftPos i.val - p)).take k ∈ T.segments[i.val].strings)).length := rfl

/-- Sorted list of `0`-indexed starting positions where `s` occurs as a substring of `P`. -/
def occPositions [DecidableEq α] (P s : List α) : List ℕ :=
  (List.range (P.length - s.length + 1)).filter fun j ↦ decide (s <+: P.drop j)

/-- Number of occurrences of `s` as a substring of `P`. -/
def occCount [DecidableEq α] (P s : List α) : ℕ :=
  (occPositions P s).length

/-- Membership in `occPositions P s`. -/
theorem mem_occPositions_iff [DecidableEq α] {P s : List α} {j : ℕ} :
    j ∈ occPositions P s ↔ j + s.length ≤ P.length ∧ s <+: P.drop j := by
  unfold occPositions
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, hpref⟩
    have hle := List.IsPrefix.length_le hpref
    rw [List.length_drop] at hle
    exact ⟨by omega, hpref⟩
  · rintro ⟨hle, hpref⟩
    exact ⟨by omega, hpref⟩

/-- `occPositions P s` has no duplicate positions. -/
theorem nodup_occPositions [DecidableEq α] (P s : List α) :
    (occPositions P s).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Heavy vocabulary of width `k` at threshold `τ`: strings in `𝒱_k` occurring at least `τ`
times in `P` (`main.tex:253`). -/
def heavyVocab [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ) : Finset (List α) :=
  (T.vocabOfWidth k).filter fun s ↦ τ ≤ occCount P s

/-- Light vocabulary of width `k` at threshold `τ`: strings in `𝒱_k` occurring fewer than `τ`
times in `P` (`main.tex:253`). -/
def lightVocab [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ) : Finset (List α) :=
  (T.vocabOfWidth k).filter fun s ↦ occCount P s < τ

/-- Total occurrences across any finite set of length-`k` strings (`k ≥ 1`) is at most `|P|`. -/
theorem sum_occCount_le_length [DecidableEq α] {P : List α} {k : ℕ} (hk : 0 < k)
    {S : Finset (List α)} (hlen : ∀ s ∈ S, s.length = k) :
    ∑ s ∈ S, occCount P s ≤ P.length := by
  have h1 : ∑ s ∈ S, occCount P s =
      ∑ s ∈ S, ((occPositions P s).toFinset).card := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [occCount, List.toFinset_card_of_nodup (nodup_occPositions P s)]
  rw [h1, ← Finset.card_sigma]
  have hinj : Set.InjOn (fun x : (s : List α) × ℕ ↦ x.2)
      (S.sigma fun s ↦ (occPositions P s).toFinset : Set ((s : List α) × ℕ)) := by
    rintro ⟨s₁, j₁⟩ h₁ ⟨s₂, j₂⟩ h₂ hj
    dsimp only at hj
    subst hj
    simp only [Finset.mem_coe, Finset.mem_sigma, List.mem_toFinset, mem_occPositions_iff] at h₁ h₂
    have hs₁ : (P.drop j₁).take k = s₁ := by
      obtain ⟨v, hv⟩ := h₁.2.2
      rw [← hv, ← hlen s₁ h₁.1, List.take_left]
    have hs₂ : (P.drop j₁).take k = s₂ := by
      obtain ⟨v, hv⟩ := h₂.2.2
      rw [← hv, ← hlen s₂ h₂.1, List.take_left]
    exact Sigma.ext (hs₁.symm.trans hs₂) (heq_of_eq rfl)
  have himg : (S.sigma fun s ↦ (occPositions P s).toFinset).image (fun x ↦ x.2) ⊆
      Finset.range P.length := by
    intro j hj
    obtain ⟨⟨s, j'⟩, hmem, rfl⟩ := Finset.mem_image.mp hj
    dsimp only
    simp only [Finset.mem_sigma, List.mem_toFinset, mem_occPositions_iff] at hmem
    have hs := hlen s hmem.1
    rw [Finset.mem_range]
    omega
  calc (S.sigma fun s ↦ (occPositions P s).toFinset).card
      = ((S.sigma fun s ↦ (occPositions P s).toFinset).image fun x ↦ x.2).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range P.length).card := Finset.card_le_card himg
    _ = P.length := Finset.card_range P.length

/-- There are at most `m / τ` heavy strings of width `k` (`main.tex:259`). -/
theorem card_heavyVocab_mul_le [DecidableEq α] {T : GDString α} {P : List α} {k τ : ℕ}
    (hk : 0 < k) :
    (heavyVocab T P k τ).card * τ ≤ P.length := by
  calc (heavyVocab T P k τ).card * τ
      = ∑ _s ∈ heavyVocab T P k τ, τ := by simp
    _ ≤ ∑ s ∈ heavyVocab T P k τ, occCount P s :=
        Finset.sum_le_sum fun s hs ↦ (Finset.mem_filter.mp hs).2
    _ ≤ P.length := sum_occCount_le_length hk fun s hs ↦
        T.length_eq_of_mem_vocabOfWidth (Finset.mem_filter.mp hs).1

/-- Binary text indicator `T_s[q]` (`main.tex:255`): `1` iff `q = L_i` for some width-`k`
segment `T_i` containing `s`. -/
def textIndicator [DecidableEq α] (T : GDString α) (k : ℕ) (s : List α) (q : ℕ) : ℕ :=
  if ∃ (i : Fin T.length),
    T.segments[i.val].width = k ∧ T.leftPos i.val = q ∧ s ∈ T.segments[i.val].strings
  then 1 else 0

/-- Binary pattern indicator `P_s[j]` (`main.tex:255`): `1` iff `s` occurs at `j` in `P`. -/
def patIndicator [DecidableEq α] (P s : List α) (j : ℕ) : ℕ :=
  if j + s.length ≤ P.length ∧ s <+: P.drop j then 1 else 0

/-- Convolution contribution `H_s[p] = ∑_{j=0}^{m-k} P_s[j] · T_s[p + j]` (`main.tex:257`). -/
def heavyConvVal [DecidableEq α] (T : GDString α) (P : List α) (k : ℕ) (s : List α) (p : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (P.length - k + 1), patIndicator P s j * textIndicator T k s (p + j)

/-- Exact count of width-`k` segments matching a fixed string `s` at alignment `p`. -/
private lemma heavyConvVal_eq_filter_card [DecidableEq α] {T : GDString α} {P : List α}
    {k : ℕ} {s : List α} (hs : s.length = k) (hk : k ≤ P.length) (p : ℕ) :
    heavyConvVal T P k s p =
      ((List.finRange T.length).filter fun i ↦
        decide (T.segments[i.val].width = k ∧ p ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p + P.length ∧
          (P.drop (T.leftPos i.val - p)).take k = s ∧
          s ∈ T.segments[i.val].strings)).length := by
  unfold heavyConvVal
  have h1 :
      ∑ j ∈ Finset.range (P.length - k + 1), patIndicator P s j * textIndicator T k s (p + j) =
      ((Finset.range (P.length - k + 1)).filter fun j ↦
        (j + s.length ≤ P.length ∧ s <+: P.drop j) ∧
        ∃ i : Fin T.length, T.segments[i.val].width = k ∧ T.leftPos i.val = p + j ∧
          s ∈ T.segments[i.val].strings).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold patIndicator textIndicator
    split_ifs <;> simp_all; omega
  rw [h1]
  set S₁ := (Finset.range (P.length - k + 1)).filter fun j ↦
    (j + s.length ≤ P.length ∧ s <+: P.drop j) ∧
    ∃ i : Fin T.length, T.segments[i.val].width = k ∧ T.leftPos i.val = p + j ∧
      s ∈ T.segments[i.val].strings
  set L₂ := (List.finRange T.length).filter fun i ↦
    decide (T.segments[i.val].width = k ∧ p ≤ T.leftPos i.val ∧
      T.rightPos i.val ≤ p + P.length ∧
      (P.drop (T.leftPos i.val - p)).take k = s ∧
      s ∈ T.segments[i.val].strings)
  have hnodup : L₂.Nodup := List.Nodup.filter _ (List.nodup_finRange T.length)
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij' (fun j hj ↦ (Finset.mem_filter.mp hj).2.2.choose)
    (fun i _ ↦ T.leftPos i.val - p) ?_ ?_ ?_ ?_
  · intro j hj
    have hspec := (Finset.mem_filter.mp hj).2.2.choose_spec
    set i := (Finset.mem_filter.mp hj).2.2.choose
    have hjm := (Finset.mem_filter.mp hj).1
    have hjp := (Finset.mem_filter.mp hj).2.1
    rw [Finset.mem_range] at hjm
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_finRange i, decide_eq_true ⟨hspec.1, by omega, ?_, ?_, hspec.2.2⟩⟩
    · have hRi := T.rightPos_eq_leftPos_add_width i.isLt
      have hw := hspec.1
      have hL := hspec.2.1
      omega
    · rw [hspec.2.1, Nat.add_sub_cancel_left]
      obtain ⟨v, hv⟩ := hjp.2
      rw [← hv, ← hs, List.take_left]
  · intro i hi
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨hw, hlo, hhi, htake, hmem⟩ := hi.2
    have hRi := T.rightPos_eq_leftPos_add_width i.isLt
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨by omega, ?_⟩, ⟨i, hw, by omega, hmem⟩⟩
    rw [← htake]
    exact List.take_prefix k (P.drop (T.leftPos i.val - p))
  · intro j hj
    have hspec := (Finset.mem_filter.mp hj).2.2.choose_spec
    omega
  · intro i hi
    have hmem_S₁ : T.leftPos i.val - p ∈ S₁ := by
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
      obtain ⟨hw, hlo, hhi, htake, hmem⟩ := hi.2
      have hRi := T.rightPos_eq_leftPos_add_width i.isLt
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨by omega, ?_⟩, ⟨i, hw, by omega, hmem⟩⟩
      rw [← htake]
      exact List.take_prefix k (P.drop (T.leftPos i.val - p))
    set i' : Fin T.length := (Finset.mem_filter.mp hmem_S₁).2.2.choose
    have hspec : T.segments[i'.val].width = k ∧
        T.leftPos i'.val = p + (T.leftPos i.val - p) ∧
        s ∈ T.segments[i'.val].strings :=
      (Finset.mem_filter.mp hmem_S₁).2.2.choose_spec
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
    have heq : T.leftPos i'.val = T.leftPos i.val := by omega
    apply Fin.ext
    rcases lt_trichotomy i'.val i.val with hlt | he | hgt
    · exact absurd heq (ne_of_lt (T.leftPos_strictMono hlt (Nat.le_of_lt i.isLt)))
    · exact he
    · exact absurd heq (ne_of_gt (T.leftPos_strictMono hgt (Nat.le_of_lt i'.isLt)))

/-! ### Overlap-Save FFT Convolution via `Cslib.Query.fftMul` -/

/-- Primitive `2 ^ (e + 1)`-th root of unity `ω = exp(i π / 2 ^ e)` in `ℂ`. -/
noncomputable def fftOmega (e : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / (2 ^ e : ℂ))

/-- Scaling inverse `(2 ^ (e + 1))⁻¹` in `ℂ`. -/
noncomputable def fftNInv (e : ℕ) : ℂ :=
  ((2 ^ (e + 1) : ℂ))⁻¹

/-- `fftOmega e ^ (2 ^ e) = -1`. -/
theorem fftOmega_pow (e : ℕ) : fftOmega e ^ (2 ^ e) = -1 := by
  unfold fftOmega
  rw [← Complex.exp_nat_mul]
  have hne : ((2 : ℂ) ^ e) ≠ 0 := pow_ne_zero e (by norm_num)
  have harg : ((2 ^ e : ℕ) : ℂ) * (Complex.I * Real.pi / (2 ^ e : ℂ)) = Real.pi * Complex.I := by
    push_cast
    rw [mul_div_cancel₀ _ hne, mul_comm]
  rw [harg, Complex.exp_pi_mul_I]

/-- `fftNInv e * 2 ^ (e + 1) = 1`. -/
theorem fftNInv_mul (e : ℕ) : fftNInv e * (2 ^ (e + 1) : ℂ) = 1 := by
  unfold fftNInv
  have hne : (2 ^ (e + 1) : ℂ) ≠ 0 := pow_ne_zero (e + 1) (by norm_num)
  exact inv_mul_cancel₀ hne

/-- FFT exponent `e` chosen so that `3 * m < 2 ^ (e + 1) ≤ 24 * m` for `m ≥ 1`. -/
def chunkFFTExp (m : ℕ) : ℕ :=
  Nat.clog 2 (3 * m) + 1

private lemma clog_two_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)

private lemma lt_two_pow_chunkFFTExp (m : ℕ) (hm : 1 ≤ m) :
    3 * m < 2 ^ (chunkFFTExp m + 1) := by
  unfold chunkFFTExp
  have h1 : 3 * m ≤ 2 ^ Nat.clog 2 (3 * m) := Nat.le_pow_clog one_lt_two (3 * m)
  have h2 : 2 ^ (Nat.clog 2 (3 * m) + 1 + 1) = 4 * 2 ^ Nat.clog 2 (3 * m) := by ring
  omega

private lemma two_pow_chunkFFTExp_le (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (chunkFFTExp m + 1) ≤ 24 * m := by
  unfold chunkFFTExp
  have h1 : Nat.clog 2 (3 * m) ≤ Nat.log 2 (3 * m) + 1 := clog_two_le_log_add_one (3 * m)
  have h2 : 2 ^ Nat.log 2 (3 * m) ≤ 3 * m := Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 ^ (Nat.clog 2 (3 * m) + 1 + 1) ≤ 2 ^ (Nat.log 2 (3 * m) + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (Nat.log 2 (3 * m) + 3) = 8 * 2 ^ Nat.log 2 (3 * m) := by ring
  omega

private lemma chunkFFTExp_le_log (m : ℕ) :
    chunkFFTExp m + 1 ≤ Nat.log 2 m + 6 := by
  unfold chunkFFTExp
  have h1 : Nat.clog 2 (3 * m) ≤ Nat.log 2 (3 * m) + 1 := clog_two_le_log_add_one (3 * m)
  have h2 : Nat.log 2 (3 * m) ≤ Nat.log 2 (4 * m) := Nat.log_mono_right (by omega)
  by_cases hm : m = 0
  · subst hm; decide
  · have hlog4 : Nat.log 2 (4 * m) = Nat.log 2 m + 2 := by
      have h4' : 4 * m = (m * 2) * 2 := by ring
      rw [h4', Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two hm]
    omega

/-- Query operations for Lemma 2 (`lem:anchor`): suffix-tree count and occurrence queries on
`𝒯_P`, complex arithmetic operations for `Cslib.Query.fftMul`, and unit-cost array steps. -/
inductive AnchorOp (α : Type*) : Type → Type _ where
  /-- Query `𝒯_P` for the number of occurrences of `s` in `P`. -/
  | stCount (s : List α) : AnchorOp α ℕ
  /-- Query `𝒯_P` for the list of starting positions of `s` in `P`. -/
  | stReport (s : List α) : AnchorOp α (List ℕ)
  /-- Execute one arithmetic operation from `Cslib.Query.fftMul`. -/
  | arith {ι : Type} (q : ArithQuery ℂ ι) : AnchorOp α ι
  /-- Execute one unit-cost array/index step. -/
  | step : AnchorOp α PUnit

/-- Honest oracle for `AnchorOp`, answering suffix-tree queries from `P` and arithmetic queries
honestly in `ℂ`. -/
def anchorOracle [DecidableEq α] (P : List α) : {ι : Type} → AnchorOp α ι → ι
  | _, .stCount s => occCount P s
  | _, .stReport s => occPositions P s
  | _, .arith q => ArithQuery.honest q
  | _, .step => PUnit.unit

/-- Cost model for `AnchorOp`: reading a string `s` in `𝒯_P` costs `|s| + 1` (plus `occ` for
reporting), each FFT arithmetic operation costs `1`, and each array step costs `1`. -/
def anchorWeight [DecidableEq α] (P : List α) : {ι : Type} → AnchorOp α ι → ℕ
  | _, .stCount s => s.length + 1
  | _, .stReport s => s.length + occCount P s + 1
  | _, .arith _ => 1
  | _, .step => 1

/-- Lift an arithmetic `FreeM (ArithQuery ℂ)` program into `FreeM (AnchorOp α)`. -/
def liftArith {α : Type*} {β : Type} (p : Cslib.FreeM (ArithQuery ℂ) β) :
    Cslib.FreeM (AnchorOp α) β :=
  p.liftM fun q ↦ Cslib.FreeM.lift (AnchorOp.arith q)

private lemma eval_liftArith [DecidableEq α] {β : Type} (P : List α)
    (p : Cslib.FreeM (ArithQuery ℂ) β) :
    (liftArith (α := α) p).eval (anchorOracle P) = p.eval ArithQuery.honest := by
  induction p with
  | pure a => rfl
  | lift_bind q k ih =>
    change (liftArith (α := α) (k (ArithQuery.honest q))).eval (anchorOracle P) =
      (k (ArithQuery.honest q)).eval ArithQuery.honest
    exact ih (ArithQuery.honest q)

private lemma cost_liftArith [DecidableEq α] {β : Type} (P : List α)
    (p : Cslib.FreeM (ArithQuery ℂ) β) :
    (liftArith (α := α) p).cost (anchorOracle P) (anchorWeight P) =
      p.countQueries ArithQuery.honest := by
  induction p with
  | pure a => rfl
  | lift_bind q k ih =>
    change 1 + (liftArith (α := α) (k (ArithQuery.honest q))).cost
        (anchorOracle P) (anchorWeight P) =
      1 + (k (ArithQuery.honest q)).countQueries ArithQuery.honest
    rw [ih (ArithQuery.honest q)]

/-- Execute `n` unit-cost array steps. -/
def arraySteps {α : Type*} : ℕ → Cslib.FreeM (AnchorOp α) PUnit
  | 0 => pure PUnit.unit
  | n + 1 => do
    let _ ← Cslib.FreeM.lift AnchorOp.step
    arraySteps n

/-- Cost of `arraySteps n` is exactly `n`. -/
theorem cost_arraySteps [DecidableEq α] (P : List α) (n : ℕ) :
    (arraySteps (α := α) n).cost (anchorOracle P) (anchorWeight P) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [arraySteps, cost_bind, cost_lift, anchorWeight, ih]
    omega

/-- Compute the cross-correlation of one block `b` of `T_s` (length `2 m`) against reversed `P_s`
using `Cslib.Query.fftMul`. -/
noncomputable def heavyConvBlock [DecidableEq α] (T : GDString α) (P : List α) (k : ℕ)
    (s : List α) (b : ℕ) : Cslib.FreeM (AnchorOp α) (Fin (2 ^ (chunkFFTExp P.length + 1)) → ℂ) :=
  let m := P.length
  let e := chunkFFTExp m
  let tVec : Fin (2 ^ (e + 1)) → ℂ := fun u ↦
    if u.val < 2 * m then (textIndicator T k s (b * m + u.val) : ℂ) else 0
  let pRev : Fin (2 ^ (e + 1)) → ℂ := fun r ↦
    if r.val ≤ m - k then (patIndicator P s (m - k - r.val) : ℂ) else 0
  do
    let _ ← arraySteps (2 * m + m)
    liftArith (fftMul e (fftOmega e) (fftNInv e) tVec pRev)

/-- Exactness of `heavyConvBlock`: at offset `δ + (m - k)` (`δ < m`), the FFT output equals
`(heavyConvVal T P k s (b * m + δ) : ℂ)`. -/
theorem heavyConvBlock_eval [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    {s : List α} (hm : 1 ≤ P.length) (hk : k ≤ P.length) (b δ : ℕ) (hδ : δ < P.length) :
    (heavyConvBlock T P k s b).eval (anchorOracle P)
        ⟨δ + (P.length - k), by
          have := lt_two_pow_chunkFFTExp P.length hm; omega⟩ =
      (heavyConvVal T P k s (b * P.length + δ) : ℂ) := by
  set m := P.length
  set e := chunkFFTExp m
  have h2e : 3 * m < 2 ^ (e + 1) := lt_two_pow_chunkFFTExp m hm
  let pPoly : Polynomial ℂ :=
    ∑ u ∈ Finset.range (2 * m), Polynomial.monomial u (textIndicator T k s (b * m + u) : ℂ)
  let qPoly : Polynomial ℂ :=
    ∑ r ∈ Finset.range (m - k + 1), Polynomial.monomial r (patIndicator P s (m - k - r) : ℂ)
  have hsum_monomial_coeff : ∀ (S : Finset ℕ) (f : ℕ → ℂ) (i : ℕ),
      (∑ u ∈ S, Polynomial.monomial u (f u)).coeff i = if i ∈ S then f i else 0 := by
    intro S f i
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
      by_cases h : a = i
      · subst h; simp [ha]
      · simp [Ne.symm h]
  have hp_coeff : ∀ i : ℕ, pPoly.coeff i =
      if i < 2 * m then (textIndicator T k s (b * m + i) : ℂ) else 0 := by
    intro i
    simpa [pPoly, Finset.mem_range] using
      hsum_monomial_coeff (Finset.range (2 * m)) (fun u ↦ (textIndicator T k s (b * m + u) : ℂ)) i
  have hq_coeff : ∀ i : ℕ, qPoly.coeff i =
      if i ≤ m - k then (patIndicator P s (m - k - i) : ℂ) else 0 := by
    intro i
    have h := hsum_monomial_coeff (Finset.range (m - k + 1))
      (fun r ↦ (patIndicator P s (m - k - r) : ℂ)) i
    simp only [Finset.mem_range] at h
    rw [h]
    by_cases hi : i ≤ m - k
    · have hi' : i < m - k + 1 := by omega
      simp [hi, hi']
    · have hi' : ¬i < m - k + 1 := by omega
      simp [hi, hi']
  have hp_deg : pPoly.natDegree < 2 * m := by
    by_cases hp0 : pPoly = 0
    · rw [hp0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_lt_iff_degree_lt hp0]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * m))).mpr fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      exact (Polynomial.degree_monomial_le u _).trans_lt (WithBot.coe_lt_coe.mpr hu)
  have hq_deg : qPoly.natDegree ≤ m - k := by
    rw [Polynomial.natDegree_le_iff_degree_le]
    refine (Polynomial.degree_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    exact (Polynomial.degree_monomial_le r _).trans (Nat.cast_le.mpr (by omega))
  have hpq : pPoly.natDegree + qPoly.natDegree < 2 ^ (e + 1) := by omega
  have hstep : (heavyConvBlock T P k s b).eval (anchorOracle P) =
      (fftMul e (fftOmega e) (fftNInv e)
        (fun i : Fin (2 ^ (e + 1)) ↦ pPoly.coeff i)
        (fun i : Fin (2 ^ (e + 1)) ↦ qPoly.coeff i)).eval ArithQuery.honest := by
    unfold heavyConvBlock
    simp only [eval_bind, eval_liftArith]
    congr 2 <;> funext i
    · exact (hp_coeff i.val).symm
    · exact (hq_coeff i.val).symm
  rw [hstep, Cslib.Query.eval_fftMul_coeff (fftOmega_pow e) (fftNInv_mul e) hpq]
  dsimp only
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a c ↦ pPoly.coeff a * qPoly.coeff c)]
  have hzero_low :
      ∑ a ∈ Finset.range (δ + (m - k) + 1), pPoly.coeff a * qPoly.coeff (δ + (m - k) - a) =
      ∑ a ∈ (Finset.range (δ + (m - k) + 1)).filter (fun a ↦ δ ≤ a),
        pPoly.coeff a * qPoly.coeff (δ + (m - k) - a) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    rw [Finset.mem_range] at ha
    have hlt : a < δ := by
      by_contra hge
      exact hnot ⟨Finset.mem_range.mpr ha, Nat.le_of_not_lt hge⟩
    rw [hq_coeff]
    have hbig : ¬(δ + (m - k) - a ≤ m - k) := by omega
    simp [hbig]
  rw [hzero_low]
  unfold heavyConvVal
  push_cast
  symm
  refine Finset.sum_bij (fun j _ ↦ δ + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    exact ⟨a - δ, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [hp_coeff, hq_coeff]
    have h1 : δ + j < 2 * m := by omega
    have h2 : δ + (m - k) - (δ + j) ≤ m - k := by omega
    have h3 : m - k - (δ + (m - k) - (δ + j)) = j := by omega
    have h4 : b * m + (δ + j) = b * m + δ + j := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    ring

/-- Number of overlap-save blocks of width `m` needed to cover `[0, L - m]`. -/
def numConvBlocks (L m : ℕ) : ℕ :=
  (L - m) / m + 1

/-- Accumulate `heavyConvBlock` across blocks `0, ..., n - 1` into an output array. -/
noncomputable def heavyConvLoop [DecidableEq α] (T : GDString α) (P : List α) (k : ℕ)
    (s : List α) : ℕ → (Fin (T.span - P.length + 1) → ℕ) →
    Cslib.FreeM (AnchorOp α) (Fin (T.span - P.length + 1) → ℕ)
  | 0, acc => pure acc
  | b + 1, acc => do
    let acc' ← heavyConvLoop T P k s b acc
    let blk ← heavyConvBlock T P k s b
    let _ ← arraySteps P.length
    let e := chunkFFTExp P.length
    let m := P.length
    return fun p ↦
      if _ : b * m ≤ p.val ∧ p.val < (b + 1) * m then
        let idx := (p.val - b * m) + (m - k)
        if hidx : idx < 2 ^ (e + 1) then
          acc' p + ⌊(blk ⟨idx, hidx⟩).re⌋₊
        else acc' p
      else acc' p

/-- Overlap-save FFT convolution algorithm for one heavy string `s` (`main.tex:255-259`). -/
noncomputable def heavyConvAlgo [DecidableEq α] (T : GDString α) (P : List α) (k : ℕ)
    (s : List α) (acc : Fin (T.span - P.length + 1) → ℕ) :
    Cslib.FreeM (AnchorOp α) (Fin (T.span - P.length + 1) → ℕ) :=
  heavyConvLoop T P k s (numConvBlocks T.span P.length) acc

private lemma heavyConvLoop_eval [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    {s : List α} (hm : 1 ≤ P.length) (hk : k ≤ P.length)
    (n : ℕ) (acc : Fin (T.span - P.length + 1) → ℕ) (p : Fin (T.span - P.length + 1)) :
    (heavyConvLoop T P k s n acc).eval (anchorOracle P) p =
      if p.val < n * P.length then acc p + heavyConvVal T P k s p.val else acc p := by
  induction n with
  | zero => simp [heavyConvLoop]
  | succ b ih =>
    simp only [heavyConvLoop, eval_bind, eval_pure, ih]
    by_cases hlt : p.val < b * P.length
    · have hlt2 : p.val < (b + 1) * P.length := by nlinarith
      have hnot : ¬(b * P.length ≤ p.val ∧ p.val < (b + 1) * P.length) := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      simp only [hlt, hlt2, ↓reduceIte]
    · by_cases hlt2 : p.val < (b + 1) * P.length
      · have hrange : b * P.length ≤ p.val ∧ p.val < (b + 1) * P.length := ⟨by omega, hlt2⟩
        have hδ : p.val - b * P.length < P.length := by
          have hbm : (b + 1) * P.length = b * P.length + P.length := by ring
          omega
        have hidx : (p.val - b * P.length) + (P.length - k) < 2 ^ (chunkFFTExp P.length + 1) := by
          have := lt_two_pow_chunkFFTExp P.length hm; omega
        rw [dite_eq_left_of_eq_true (eq_true hrange), dite_eq_left_of_eq_true (eq_true hidx)]
        simp only [hlt, hlt2, ↓reduceIte]
        have hev := heavyConvBlock_eval (T := T) (P := P) (k := k) (s := s) hm hk b
          (p.val - b * P.length) hδ
        have hadd : b * P.length + (p.val - b * P.length) = p.val := by omega
        rw [hev, hadd, Complex.natCast_re, Nat.floor_natCast]
      · have hnot : ¬(b * P.length ≤ p.val ∧ p.val < (b + 1) * P.length) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        simp only [hlt, hlt2, ↓reduceIte]

/-- Exactness of `heavyConvAlgo`: adds `H_s[p]` to every entry `acc[p]` (`main.tex:257`). -/
theorem heavyConvAlgo_eval [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    {s : List α} (hm : 1 ≤ P.length) (hk : k ≤ P.length)
    (acc : Fin (T.span - P.length + 1) → ℕ) (p : Fin (T.span - P.length + 1)) :
    (heavyConvAlgo T P k s acc).eval (anchorOracle P) p =
      acc p + heavyConvVal T P k s p.val := by
  unfold heavyConvAlgo
  rw [heavyConvLoop_eval hm hk]
  have hcov : p.val < numConvBlocks T.span P.length * P.length := by
    unfold numConvBlocks
    have h1 := Nat.lt_div_mul_add (a := T.span - P.length) hm
    have h2 : ((T.span - P.length) / P.length + 1) * P.length =
        (T.span - P.length) / P.length * P.length + P.length := by ring
    omega
  simp [hcov]

/-- Cost of one `heavyConvBlock`: at most `172 * m * (log₂ m + 6)` operations. -/
private lemma heavyConvBlock_cost_le [DecidableEq α] (T : GDString α) (P : List α) (k : ℕ)
    (s : List α) (hm : 1 ≤ P.length) (b : ℕ) :
    (heavyConvBlock T P k s b).cost (anchorOracle P) (anchorWeight P) ≤
      172 * P.length * (Nat.log 2 P.length + 6) := by
  unfold heavyConvBlock
  simp only [cost_bind, cost_arraySteps, cost_liftArith]
  have hfft := Cslib.Query.countQueries_fftMul_le ArithQuery.honest (chunkFFTExp P.length)
    (fftOmega (chunkFFTExp P.length)) (fftNInv (chunkFFTExp P.length))
    (fun u ↦ if u.val < 2 * P.length then (textIndicator T k s (b * P.length + u.val) : ℂ) else 0)
    (fun r ↦ if r.val ≤ P.length - k then (patIndicator P s (P.length - k - r.val) : ℂ) else 0)
  rw [Nat.log_pow one_lt_two] at hfft
  have h2e := two_pow_chunkFFTExp_le P.length hm
  have hlog := chunkFFTExp_le_log P.length
  have h1 : 7 * 2 ^ (chunkFFTExp P.length + 1) * (chunkFFTExp P.length + 1) ≤
      7 * (24 * P.length) * (Nat.log 2 P.length + 6) := by
    gcongr
  nlinarith

/-- Total cost of `heavyConvAlgo`: `O(L log m)` operations per heavy string (`main.tex:259`). -/
theorem heavyConvAlgo_cost_le [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    {s : List α} (hm : 1 ≤ P.length) (hmL : P.length ≤ T.span)
    (acc : Fin (T.span - P.length + 1) → ℕ) :
    (heavyConvAlgo T P k s acc).cost (anchorOracle P) (anchorWeight P) ≤
      346 * T.span * (Nat.log 2 P.length + 6) := by
  unfold heavyConvAlgo
  have hloop : ∀ n a,
      (heavyConvLoop T P k s n a).cost (anchorOracle P) (anchorWeight P) ≤
        n * (173 * P.length * (Nat.log 2 P.length + 6)) := by
    intro n
    induction n with
    | zero => intro _; simp [heavyConvLoop]
    | succ b ih =>
      intro a
      simp only [heavyConvLoop, cost_bind, cost_pure, cost_arraySteps]
      have h1 := ih a
      have h2 := heavyConvBlock_cost_le T P k s hm b
      nlinarith
  have hblk : numConvBlocks T.span P.length * P.length ≤ 2 * T.span := by
    unfold numConvBlocks
    have hdiv := Nat.div_mul_le_self (T.span - P.length) P.length
    have hmul : ((T.span - P.length) / P.length + 1) * P.length =
        (T.span - P.length) / P.length * P.length + P.length := by ring
    omega
  have hmain := hloop (numConvBlocks T.span P.length) acc
  calc (heavyConvLoop T P k s (numConvBlocks T.span P.length) acc).cost
          (anchorOracle P) (anchorWeight P)
      ≤ numConvBlocks T.span P.length * (173 * P.length * (Nat.log 2 P.length + 6)) := hmain
    _ = 173 * (numConvBlocks T.span P.length * P.length) * (Nat.log 2 P.length + 6) := by ring
    _ ≤ 173 * (2 * T.span) * (Nat.log 2 P.length + 6) := by gcongr
    _ = 346 * T.span * (Nat.log 2 P.length + 6) := by ring

/-! ### Complete Algorithm & Cost Proof for Lemma 2 (`lem:anchor`, `main.tex:248-264`) -/

/-- Filter a list `l` by a parallel boolean mask (keeping `AnchorOp` return types in `Type 0` so
`anchorAlgo` remains fully universe-polymorphic in `α`). -/
def maskFilter {β : Type*} : List β → List Bool → List β
  | [], _ => []
  | _, [] => []
  | x :: xs, b :: bs => if b then x :: maskFilter xs bs else maskFilter xs bs

private lemma maskFilter_map {β : Type*} (p : β → Bool) (l : List β) :
    maskFilter l (l.map p) = l.filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, maskFilter, List.filter_cons, ih]

/-- Phase 1 of Lemma 2: classify all strings in a list as heavy (`≥ τ`) or light (`< τ`) via
`𝒯_P` count queries, returning a boolean mask (`main.tex:253`). -/
def classifyVocab [DecidableEq α] (τ : ℕ) :
    List (List α) → Cslib.FreeM (AnchorOp α) (List Bool)
  | [] => pure []
  | s :: rest => do
    let c ← Cslib.FreeM.lift (AnchorOp.stCount s)
    let maskRest ← classifyVocab τ rest
    return decide (τ ≤ c) :: maskRest

private lemma eval_classifyVocab [DecidableEq α] (P : List α) (τ : ℕ) (l : List (List α)) :
    (classifyVocab τ l).eval (anchorOracle P) = l.map fun s ↦ decide (τ ≤ occCount P s) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [classifyVocab, eval_bind, eval_lift, eval_pure, anchorOracle, ih, List.map_cons]
    rfl

private lemma cost_classifyVocab [DecidableEq α] (P : List α) (τ : ℕ) (l : List (List α)) :
    (classifyVocab τ l).cost (anchorOracle P) (anchorWeight P) =
      (l.map fun s ↦ s.length + 1).sum := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [classifyVocab, cost_bind, cost_lift, cost_pure, anchorWeight, ih,
      List.map_cons, List.sum_cons]
    omega

/-- Phase 2 of Lemma 2: run `heavyConvAlgo` on every heavy string (`main.tex:255-259`). -/
noncomputable def runHeavyList [DecidableEq α] (T : GDString α) (P : List α) (k : ℕ) :
    List (List α) → (Fin (T.span - P.length + 1) → ℕ) →
    Cslib.FreeM (AnchorOp α) (Fin (T.span - P.length + 1) → ℕ)
  | [], acc => pure acc
  | s :: rest, acc => do
    let acc' ← heavyConvAlgo T P k s acc
    runHeavyList T P k rest acc'

private lemma eval_runHeavyList [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    (hm : 1 ≤ P.length) (hk : k ≤ P.length) (l : List (List α))
    (acc : Fin (T.span - P.length + 1) → ℕ) (p : Fin (T.span - P.length + 1)) :
    (runHeavyList T P k l acc).eval (anchorOracle P) p =
      acc p + (l.map fun s ↦ heavyConvVal T P k s p.val).sum := by
  induction l generalizing acc with
  | nil => simp [runHeavyList]
  | cons s rest ih =>
    simp only [runHeavyList, eval_bind, ih, heavyConvAlgo_eval hm hk, List.map_cons, List.sum_cons]
    omega

private lemma cost_runHeavyList_le [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    (hm : 1 ≤ P.length) (hmL : P.length ≤ T.span) (l : List (List α))
    (acc : Fin (T.span - P.length + 1) → ℕ) :
    (runHeavyList T P k l acc).cost (anchorOracle P) (anchorWeight P) ≤
      l.length * (346 * T.span * (Nat.log 2 P.length + 6)) := by
  induction l generalizing acc with
  | nil => simp [runHeavyList]
  | cons s rest ih =>
    simp only [runHeavyList, cost_bind, List.length_cons]
    have h1 := heavyConvAlgo_cost_le (T := T) (P := P) (k := k) (s := s) hm hmL acc
    have h2 := ih ((heavyConvAlgo T P k s acc).eval (anchorOracle P))
    nlinarith

/-- Apply increments `A[L_i - j] += 1` for a list of occurrence starting positions `j` of a
light string in segment `i` (`main.tex:261`). -/
def applyLightOccs [DecidableEq α] (L m Li : ℕ) :
    List ℕ → (Fin (L - m + 1) → ℕ) → Cslib.FreeM (AnchorOp α) (Fin (L - m + 1) → ℕ)
  | [], acc => pure acc
  | j :: rest, acc => do
    let _ ← Cslib.FreeM.lift AnchorOp.step
    let acc' : Fin (L - m + 1) → ℕ := fun p ↦
      if j ≤ Li ∧ Li - j = p.val then acc p + 1 else acc p
    applyLightOccs L m Li rest acc'

private lemma eval_applyLightOccs [DecidableEq α] (P : List α) (L m Li : ℕ) (js : List ℕ)
    (acc : Fin (L - m + 1) → ℕ) (p : Fin (L - m + 1)) :
    (applyLightOccs (α := α) L m Li js acc).eval (anchorOracle P) p =
      acc p + (js.filter fun j ↦ decide (j ≤ Li ∧ Li - j = p.val)).length := by
  induction js generalizing acc with
  | nil => simp [applyLightOccs]
  | cons j rest ih =>
    simp only [applyLightOccs, eval_bind, ih, List.filter_cons]
    by_cases h : j ≤ Li ∧ Li - j = p.val
    · simp [h]; omega
    · simp [h]

private lemma cost_applyLightOccs [DecidableEq α] (P : List α) (L m Li : ℕ) (js : List ℕ)
    (acc : Fin (L - m + 1) → ℕ) :
    (applyLightOccs (α := α) L m Li js acc).cost (anchorOracle P) (anchorWeight P) = js.length := by
  induction js generalizing acc with
  | nil => simp [applyLightOccs]
  | cons j rest ih =>
    simp only [applyLightOccs, cost_bind, cost_lift, anchorWeight, ih, List.length_cons]
    omega

/-- Phase 3 of Lemma 2 on one width-`k` segment: report occurrences for each light string in the
segment (`main.tex:261`). -/
def runLightStrings [DecidableEq α] (L m Li τ : ℕ) :
    List (List α) → (Fin (L - m + 1) → ℕ) → Cslib.FreeM (AnchorOp α) (Fin (L - m + 1) → ℕ)
  | [], acc => pure acc
  | t :: rest, acc => do
    let c ← Cslib.FreeM.lift (AnchorOp.stCount t)
    if c < τ then
      let occs ← Cslib.FreeM.lift (AnchorOp.stReport t)
      let acc' ← applyLightOccs L m Li occs acc
      runLightStrings L m Li τ rest acc'
    else
      runLightStrings L m Li τ rest acc

private lemma eval_runLightStrings [DecidableEq α] (P : List α) (L m Li τ : ℕ)
    (ts : List (List α)) (acc : Fin (L - m + 1) → ℕ) (p : Fin (L - m + 1)) :
    (runLightStrings L m Li τ ts acc).eval (anchorOracle P) p =
      acc p +
        (ts.map fun t ↦
          if occCount P t < τ then
            ((occPositions P t).filter fun j ↦ decide (j ≤ Li ∧ Li - j = p.val)).length
          else 0).sum := by
  induction ts generalizing acc with
  | nil => simp [runLightStrings]
  | cons t rest ih =>
    simp only [runLightStrings, eval_bind, eval_lift, anchorOracle, List.map_cons, List.sum_cons]
    by_cases h : occCount P t < τ
    · simp only [h, ↓reduceIte, eval_bind, eval_lift, anchorOracle, ih, eval_applyLightOccs]
      omega
    · simp only [h, ↓reduceIte, ih]
      omega

private lemma cost_runLightStrings_le [DecidableEq α] (P : List α) (L m Li τ k : ℕ)
    (ts : List (List α)) (hlen : ∀ t ∈ ts, t.length = k) (acc : Fin (L - m + 1) → ℕ) :
    (runLightStrings L m Li τ ts acc).cost (anchorOracle P) (anchorWeight P) ≤
      ts.length * (2 * k + 2 * τ + 2) := by
  induction ts generalizing acc with
  | nil => simp [runLightStrings]
  | cons t rest ih =>
    have ht : t.length = k := hlen t (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u.length = k := fun u hu ↦ hlen u (List.mem_cons_of_mem _ hu)
    simp only [runLightStrings, cost_bind, cost_lift, eval_lift, anchorWeight, anchorOracle,
      List.length_cons]
    by_cases h : occCount P t < τ
    · simp only [h, ↓reduceIte, cost_bind, cost_lift, eval_lift, anchorWeight, anchorOracle,
        cost_applyLightOccs]
      have hih := ih hrest
        ((applyLightOccs L m Li (occPositions P t) acc).eval (anchorOracle P))
      have hocc : (occPositions P t).length = occCount P t := rfl
      nlinarith
    · simp only [h, ↓reduceIte]
      have hih := ih hrest acc
      nlinarith

/-- Phase 3 of Lemma 2 across a list of segment indices. -/
noncomputable def runLightSegments [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ) :
    List (Fin T.length) → (Fin (T.span - P.length + 1) → ℕ) →
    Cslib.FreeM (AnchorOp α) (Fin (T.span - P.length + 1) → ℕ)
  | [], acc => pure acc
  | i :: rest, acc => do
    let acc' ←
      if T.segments[i.val].width = k then
        runLightStrings T.span P.length (T.leftPos i.val) τ
          T.segments[i.val].strings.toList acc
      else pure acc
    runLightSegments T P k τ rest acc'

private lemma eval_runLightSegments [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ)
    (is : List (Fin T.length)) (acc : Fin (T.span - P.length + 1) → ℕ)
    (p : Fin (T.span - P.length + 1)) :
    (runLightSegments T P k τ is acc).eval (anchorOracle P) p =
      acc p +
        (is.map fun i ↦
          if T.segments[i.val].width = k then
            (T.segments[i.val].strings.toList.map fun t ↦
              if occCount P t < τ then
                ((occPositions P t).filter fun j ↦
                  decide (j ≤ T.leftPos i.val ∧ T.leftPos i.val - j = p.val)).length
              else 0).sum
          else 0).sum := by
  induction is generalizing acc with
  | nil => simp [runLightSegments]
  | cons i rest ih =>
    simp only [runLightSegments, List.map_cons, List.sum_cons]
    by_cases hw : T.segments[i.val].width = k
    · simp only [hw, ↓reduceIte, eval_bind, ih, eval_runLightStrings]
      omega
    · simp only [hw, ↓reduceIte, eval_bind, eval_pure, ih]
      omega

private lemma cost_runLightSegments_le [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ)
    (is : List (Fin T.length)) (acc : Fin (T.span - P.length + 1) → ℕ) :
    (runLightSegments T P k τ is acc).cost (anchorOracle P) (anchorWeight P) ≤
      ((is.filter fun i ↦ T.segments[i.val].width == k).map
        fun i ↦ T.segments[i.val].card).sum * (2 * k + 2 * τ + 2) := by
  induction is generalizing acc with
  | nil => simp [runLightSegments]
  | cons i rest ih =>
    simp only [runLightSegments]
    by_cases hw : T.segments[i.val].width = k
    · simp only [hw, ↓reduceIte, cost_bind, List.filter_cons, beq_iff_eq, List.map_cons,
        List.sum_cons]
      have h1 := cost_runLightStrings_le P T.span P.length (T.leftPos i.val) τ k
        T.segments[i.val].strings.toList
        (fun t ht ↦ by
          rw [Finset.mem_toList] at ht
          rw [T.segments[i.val].length_eq t ht, hw]) acc
      have hlen : T.segments[i.val].strings.toList.length = T.segments[i.val].card := by
        rw [GDSegment.card_eq_strings_card, Finset.length_toList]
      have h2 := ih ((runLightStrings T.span P.length (T.leftPos i.val) τ
        T.segments[i.val].strings.toList acc).eval (anchorOracle P))
      rw [hlen] at h1
      nlinarith
    · simp only [hw, ↓reduceIte, cost_bind, cost_pure, eval_pure, List.filter_cons, beq_iff_eq]
      have h2 := ih acc
      omega

/-- Complete executable `FreeM (AnchorOp α)` algorithm for Lemma 2 (`lem:anchor`,
`main.tex:248-264`): adds to every entry of `A₀` the number of fully covered width-`k` segments
matched at alignment `p`. -/
noncomputable def anchorAlgo [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ)
    (A₀ : Fin (T.span - P.length + 1) → ℕ) :
    Cslib.FreeM (AnchorOp α) (Fin (T.span - P.length + 1) → ℕ) :=
  if k ≤ P.length then do
    let vocab := (T.vocabOfWidth k).toList
    let mask ← classifyVocab τ vocab
    let heavy := maskFilter vocab mask
    let A₁ ← runHeavyList T P k heavy A₀
    runLightSegments T P k τ (List.finRange T.length) A₁
  else
    pure A₀

/-- Optimal heavy-light threshold `τ_k = max(1, ⌊√(L m (log₂ m + 6) / B_k)⌋)` (`main.tex:263`). -/
noncomputable def tauOpt (L m B_k : ℕ) : ℕ :=
  max 1 ⌊Real.sqrt (((L : ℝ) * m * (Nat.log 2 m + 6)) / B_k)⌋₊

/-- Helper: counting occurrences of light strings in one width-`k` segment at alignment `p`. -/
private lemma light_seg_contrib_eq [DecidableEq α] {T : GDString α} {P : List α} {k τ : ℕ}
    {i : Fin T.length} (hw : T.segments[i.val].width = k) (p : Fin (T.span - P.length + 1)) :
    (T.segments[i.val].strings.toList.map fun t ↦
      if occCount P t < τ then
        ((occPositions P t).filter fun j ↦
          decide (j ≤ T.leftPos i.val ∧ T.leftPos i.val - j = p.val)).length
      else 0).sum =
    if p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
        (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
        occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ
    then 1 else 0 := by
  have hRi := T.rightPos_eq_leftPos_add_width i.isLt
  have hterm : ∀ t ∈ T.segments[i.val].strings.toList,
      (if occCount P t < τ then
        ((occPositions P t).filter fun j ↦
          decide (j ≤ T.leftPos i.val ∧ T.leftPos i.val - j = p.val)).length
      else 0) =
      if p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
          t = (P.drop (T.leftPos i.val - p.val)).take k ∧ occCount P t < τ
      then 1 else 0 := by
    intro t ht
    rw [Finset.mem_toList] at ht
    have htl : t.length = k := by rw [T.segments[i.val].length_eq t ht, hw]
    by_cases hlt : occCount P t < τ
    · simp only [hlt, ↓reduceIte, and_true]
      set filt := (occPositions P t).filter fun j ↦
        decide (j ≤ T.leftPos i.val ∧ T.leftPos i.val - j = p.val)
      have hnodup : filt.Nodup := (nodup_occPositions P t).filter _
      by_cases hmatch : p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
          t = (P.drop (T.leftPos i.val - p.val)).take k
      · simp only [hmatch.1, hmatch.2.1, hmatch.2.2, and_self, ↓reduceIte]
        have hmem_filt : ∀ j, j ∈ filt ↔ j = T.leftPos i.val - p.val := by
          intro j
          simp only [filt, List.mem_filter, mem_occPositions_iff, decide_eq_true_eq]
          constructor
          · rintro ⟨_, _, _⟩; omega
          · rintro rfl
            refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
            rw [hmatch.2.2]
            exact List.take_prefix k _
        have hlen1 : filt.toFinset = {T.leftPos i.val - p.val} := by
          ext j
          simp [hmem_filt]
        rw [← List.toFinset_card_of_nodup hnodup, hlen1, Finset.card_singleton]
      · simp only [hmatch, ↓reduceIte]
        have hempty : filt = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro j hj
          simp only [filt, List.mem_filter, mem_occPositions_iff, decide_eq_true_eq] at hj
          obtain ⟨⟨hjle, hpref⟩, h1, h2⟩ := hj
          have hj_eq : j = T.leftPos i.val - p.val := by omega
          subst hj_eq
          have htake : (P.drop (T.leftPos i.val - p.val)).take k = t := by
            obtain ⟨v, hv⟩ := hpref
            rw [← hv, ← htl, List.take_left]
          exact hmatch ⟨by omega, by omega, htake.symm⟩
        simp [hempty]
    · simp [hlt]
  rw [List.map_congr_left hterm, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  by_cases hc : p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length
  · have hsum : ∑ t ∈ T.segments[i.val].strings,
        (if p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
            t = (P.drop (T.leftPos i.val - p.val)).take k ∧ occCount P t < τ
        then 1 else 0) =
        ∑ t ∈ T.segments[i.val].strings,
          if t = (P.drop (T.leftPos i.val - p.val)).take k then
            (if occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ then 1 else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t = (P.drop (T.leftPos i.val - p.val)).take k <;>
        by_cases hlt : occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ <;>
        simp [hc, ht, hlt]
    rw [hsum, Finset.sum_ite_eq']
    by_cases hmem : (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings <;>
      by_cases hlt : occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ <;>
      simp [hc, hmem, hlt]
  · have hzero : ∑ t ∈ T.segments[i.val].strings,
        (if p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
            t = (P.drop (T.leftPos i.val - p.val)).take k ∧ occCount P t < τ
        then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ¬(p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
          t = (P.drop (T.leftPos i.val - p.val)).take k ∧ occCount P t < τ) :=
        fun h ↦ hc ⟨h.1, h.2.1⟩
      simp [hnot]
    rw [hzero]
    have hnot : ¬(p.val ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p.val + P.length ∧
        (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
        occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ) :=
      fun h ↦ hc ⟨h.1, h.2.1⟩
    simp [hnot]

/-- Helper: heavy-string FFT sum counts all matched width-`k` segments with heavy pattern slice. -/
private lemma heavy_sum_eq_filter_card [DecidableEq α] {T : GDString α} {P : List α} {k τ : ℕ}
    (hk : k ≤ P.length) (p : Fin (T.span - P.length + 1)) :
    ∑ s ∈ heavyVocab T P k τ, heavyConvVal T P k s p.val =
      ((List.finRange T.length).filter fun i ↦
        decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧
          (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
          τ ≤ occCount P ((P.drop (T.leftPos i.val - p.val)).take k))).length := by
  have hconv : ∀ s ∈ heavyVocab T P k τ,
      heavyConvVal T P k s p.val =
      ((List.finRange T.length).filter fun i ↦
        decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧
          (P.drop (T.leftPos i.val - p.val)).take k = s ∧
          s ∈ T.segments[i.val].strings)).length := fun s hs ↦
    heavyConvVal_eq_filter_card
      (T.length_eq_of_mem_vocabOfWidth (Finset.mem_filter.mp hs).1) hk p.val
  rw [Finset.sum_congr rfl hconv]
  have hgen : ∀ l : List (Fin T.length),
      ∑ s ∈ heavyVocab T P k τ,
        (l.filter fun i ↦
          decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p.val + P.length ∧
            (P.drop (T.leftPos i.val - p.val)).take k = s ∧
            s ∈ T.segments[i.val].strings)).length =
      (l.filter fun i ↦
        decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧
          (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
          τ ≤ occCount P ((P.drop (T.leftPos i.val - p.val)).take k))).length := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      set slice := (P.drop (T.leftPos i.val - p.val)).take k
      have hstep : ∀ s ∈ heavyVocab T P k τ,
          ((i :: rest).filter fun j ↦
            decide (T.segments[j.val].width = k ∧ p.val ≤ T.leftPos j.val ∧
              T.rightPos j.val ≤ p.val + P.length ∧
              (P.drop (T.leftPos j.val - p.val)).take k = s ∧
              s ∈ T.segments[j.val].strings)).length =
          (if s = slice then
            (if T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧ slice ∈ T.segments[i.val].strings
             then 1 else 0)
           else 0) +
          (rest.filter fun j ↦
            decide (T.segments[j.val].width = k ∧ p.val ≤ T.leftPos j.val ∧
              T.rightPos j.val ≤ p.val + P.length ∧
              (P.drop (T.leftPos j.val - p.val)).take k = s ∧
              s ∈ T.segments[j.val].strings)).length := by
        intro s _
        rw [List.filter_cons]
        by_cases hs : s = slice
        · subst hs
          by_cases hc : T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ slice ∈ T.segments[i.val].strings
          · have hd : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧
                (P.drop (T.leftPos i.val - p.val)).take k = slice ∧
                slice ∈ T.segments[i.val].strings) = true :=
              decide_eq_true ⟨hc.1, hc.2.1, hc.2.2.1, rfl, hc.2.2.2⟩
            rw [hd]
            simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte, List.length_cons]
            omega
          · have hd : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧
                (P.drop (T.leftPos i.val - p.val)).take k = slice ∧
                slice ∈ T.segments[i.val].strings) = false :=
              decide_eq_false fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
            rw [hd]
            simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add]
        · have hd : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧
              (P.drop (T.leftPos i.val - p.val)).take k = s ∧
              s ∈ T.segments[i.val].strings) = false :=
            decide_eq_false fun h ↦ hs h.2.2.2.1.symm
          rw [hd]
          simp only [hs, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', ih,
        List.filter_cons]
      by_cases hc : T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧ slice ∈ T.segments[i.val].strings
      · by_cases hτ : τ ≤ occCount P slice
        · have hmemH : slice ∈ heavyVocab T P k τ := by
            rw [heavyVocab, Finset.mem_filter, GDString.mem_vocabOfWidth_iff]
            exact ⟨⟨T.segments[i.val], List.getElem_mem i.isLt, hc.1, hc.2.2.2⟩, hτ⟩
          have hd : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ slice ∈ T.segments[i.val].strings ∧
              τ ≤ occCount P slice) = true :=
            decide_eq_true ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hτ⟩
          rw [hd]
          simp only [hmemH, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte,
            List.length_cons]
          omega
        · have hnotH : slice ∉ heavyVocab T P k τ := by
            simp [heavyVocab, hτ]
          have hd : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ slice ∈ T.segments[i.val].strings ∧
              τ ≤ occCount P slice) = false :=
            decide_eq_false fun h ↦ hτ h.2.2.2.2
          rw [hd]
          simp only [hnotH, Bool.false_eq_true, ↓reduceIte, zero_add]
      · have hd : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p.val + P.length ∧ slice ∈ T.segments[i.val].strings ∧
            τ ≤ occCount P slice) = false :=
          decide_eq_false fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        rw [hd]
        simp only [hc, Bool.false_eq_true, ↓reduceIte, ite_self, zero_add]
  exact hgen (List.finRange T.length)

/-- Helper: light-string scan counts all matched width-`k` segments with light pattern slice. -/
private lemma light_sum_eq_filter_card [DecidableEq α] (T : GDString α) (P : List α) (k τ : ℕ)
    (p : Fin (T.span - P.length + 1)) :
    ((List.finRange T.length).map fun i ↦
      if T.segments[i.val].width = k then
        (T.segments[i.val].strings.toList.map fun t ↦
          if occCount P t < τ then
            ((occPositions P t).filter fun j ↦
              decide (j ≤ T.leftPos i.val ∧ T.leftPos i.val - j = p.val)).length
          else 0).sum
      else 0).sum =
    ((List.finRange T.length).filter fun i ↦
      decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
        T.rightPos i.val ≤ p.val + P.length ∧
        (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
        occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ)).length := by
  have hmap : ∀ i : Fin T.length,
      (if T.segments[i.val].width = k then
        (T.segments[i.val].strings.toList.map fun t ↦
          if occCount P t < τ then
            ((occPositions P t).filter fun j ↦
              decide (j ≤ T.leftPos i.val ∧ T.leftPos i.val - j = p.val)).length
          else 0).sum
      else 0) =
      if T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
        T.rightPos i.val ≤ p.val + P.length ∧
        (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
        occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ
      then 1 else 0 := by
    intro i
    by_cases hw : T.segments[i.val].width = k
    · simp only [hw, ↓reduceIte, light_seg_contrib_eq hw p, true_and]
    · simp [hw]
  have hgen : ∀ l : List (Fin T.length),
      (l.map fun i ↦
        if T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧
          (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
          occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ
        then 1 else 0).sum =
      (l.filter fun i ↦
        decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧
          (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
          occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ)).length := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
      by_cases hc : T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
          T.rightPos i.val ≤ p.val + P.length ∧
          (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
          occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ
      · rw [decide_eq_true hc]
        simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, and_self, ↓reduceIte,
          List.length_cons]
        omega
      · rw [decide_eq_false hc]
        simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [List.map_congr_left (fun i _ ↦ hmap i), hgen]

/-- **Lemma 2 (`lem:anchor`, correctness, `main.tex:248-264`)**: for any GD string `T`, nonempty
solid string `P`, width `k`, and threshold `τ`, `anchorAlgo T P k τ A₀` adds `matchedWidthCount
T P k p` to every entry `A₀[p]`. -/
theorem lemma_anchor_correct [DecidableEq α] {T : GDString α} {P : List α} {k τ : ℕ}
    (hm : 1 ≤ P.length) (A₀ : Fin (T.span - P.length + 1) → ℕ)
    (p : Fin (T.span - P.length + 1)) :
    (anchorAlgo T P k τ A₀).eval (anchorOracle P) p = A₀ p + matchedWidthCount T P k p.val := by
  unfold anchorAlgo
  by_cases hk : k ≤ P.length
  · simp only [hk, ↓reduceIte, eval_bind, eval_classifyVocab, maskFilter_map, eval_runLightSegments,
      eval_runHeavyList hm hk]
    have hheavy_list :
        ((T.vocabOfWidth k).toList.filter fun s ↦ decide (τ ≤ occCount P s)).Nodup :=
      (Finset.nodup_toList _).filter _
    have hheavy_toFinset :
        ((T.vocabOfWidth k).toList.filter fun s ↦ decide (τ ≤ occCount P s)).toFinset =
          heavyVocab T P k τ := by
      ext s
      simp [heavyVocab]
    have hheavy_sum :
        (((T.vocabOfWidth k).toList.filter fun s ↦ decide (τ ≤ occCount P s)).map
          fun s ↦ heavyConvVal T P k s p.val).sum =
        ∑ s ∈ heavyVocab T P k τ, heavyConvVal T P k s p.val := by
      rw [← hheavy_toFinset, ← List.sum_toFinset _ hheavy_list]
    rw [hheavy_sum, heavy_sum_eq_filter_card hk p, light_sum_eq_filter_card T P k τ p,
      Nat.add_assoc]
    congr 1
    unfold matchedWidthCount
    have hpart : ∀ l : List (Fin T.length),
        (l.filter fun i ↦
          decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p.val + P.length ∧
            (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
            τ ≤ occCount P ((P.drop (T.leftPos i.val - p.val)).take k))).length +
        (l.filter fun i ↦
          decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p.val + P.length ∧
            (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings ∧
            occCount P ((P.drop (T.leftPos i.val - p.val)).take k) < τ)).length =
        (l.filter fun i ↦
          decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p.val + P.length ∧
            (P.drop (T.leftPos i.val - p.val)).take k ∈ T.segments[i.val].strings)).length := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        set sl := (P.drop (T.leftPos i.val - p.val)).take k
        by_cases hc : T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings
        · have hd0 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings) = true :=
            decide_eq_true hc
          by_cases hτ : τ ≤ occCount P sl
          · have hd1 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings ∧
                τ ≤ occCount P sl) = true := decide_eq_true ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hτ⟩
            have hd2 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings ∧
                occCount P sl < τ) = false := decide_eq_false fun h ↦ by have := h.2.2.2.2; omega
            rw [hd0, hd1, hd2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have hd1 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings ∧
                τ ≤ occCount P sl) = false := decide_eq_false fun h ↦ hτ h.2.2.2.2
            have hd2 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
                T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings ∧
                occCount P sl < τ) = true :=
              decide_eq_true ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, by omega⟩
            rw [hd0, hd1, hd2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have hd0 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings) = false :=
            decide_eq_false hc
          have hd1 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings ∧
              τ ≤ occCount P sl) = false :=
            decide_eq_false fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          have hd2 : decide (T.segments[i.val].width = k ∧ p.val ≤ T.leftPos i.val ∧
              T.rightPos i.val ≤ p.val + P.length ∧ sl ∈ T.segments[i.val].strings ∧
              occCount P sl < τ) = false :=
            decide_eq_false fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          rw [hd0, hd1, hd2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hpart (List.finRange T.length)
  · simp only [hk, ↓reduceIte, eval_pure]
    have hzero : matchedWidthCount T P k p.val = 0 := by
      unfold matchedWidthCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i _ hdec
      rw [decide_eq_true_eq] at hdec
      have hRi := T.rightPos_eq_leftPos_add_width i.isLt
      omega
    omega

/-- Helper: relating the `finRange` filter sum to `T.cardOfWidth k`. -/
private lemma finRange_filter_card_eq_cardOfWidth (T : GDString α) (k : ℕ) :
    (((List.finRange T.length).filter fun i ↦ T.segments[i.val].width == k).map
      fun i ↦ T.segments[i.val].card).sum = T.cardOfWidth k := by
  rw [GDString.cardOfWidth_eq_sum_filter]
  have hgen : ∀ (l : List (GDSegment α)),
      (((List.finRange l.length).filter fun i ↦ l[i.val].width == k).map
        fun i ↦ l[i.val].card).sum =
      ((l.filter fun seg ↦ seg.width == k).map GDSegment.card).sum := by
    intro l
    induction l with
    | nil => simp
    | cons seg rest ih =>
      have hfin : List.finRange (seg :: rest).length =
          0 :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
      rw [hfin, List.filter_cons, List.filter_map]
      by_cases hw : seg.width = k
      · simp only [Fin.val_zero, List.getElem_cons_zero, beq_iff_eq, hw, ↓reduceIte,
          List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Fin.val_succ,
          List.getElem_cons_succ, List.filter_cons]
        exact congrArg (seg.card + ·) ih
      · simp only [Fin.val_zero, List.getElem_cons_zero, beq_iff_eq, hw, ↓reduceIte,
          List.map_map, Function.comp_def, Fin.val_succ, List.getElem_cons_succ,
          List.filter_cons]
        exact ih
  exact hgen T.segments

/-- Elementary logarithm comparison: `Nat.log 2 m + 6 ≤ 14 * Real.log m` for `m ≥ 2`. -/
theorem natLog_add_six_le_realLog {m : ℕ} (hm : 2 ≤ m) :
    ((Nat.log 2 m + 6 : ℕ) : ℝ) ≤ 14 * Real.log m := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have hpow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
    calc (Nat.log 2 m : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ Nat.log 2 m) := by rw [Real.log_pow]
      _ ≤ Real.log m := Real.log_le_log (by positivity) (by simpa using hpow)
  have hlog_m : (1 : ℝ) / 2 ≤ Real.log m :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  push_cast
  nlinarith

/-- **Lemma 2 (`lem:anchor`, cost bound, `main.tex:248-264`)**: with threshold `tauOpt L m B_k`,
`anchorAlgo` runs in `O(N_k + √(L m B_k (log₂ m + 6)))` operations (unconditional for all
`1 ≤ m ≤ L`). -/
theorem lemma_anchor_cost_natLog [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    (hk : k ∈ T.widths) (hm : 1 ≤ P.length) (hmL : P.length ≤ T.span)
    (A₀ : Fin (T.span - P.length + 1) → ℕ) :
    (((anchorAlgo T P k (tauOpt T.span P.length (T.cardOfWidth k)) A₀).cost
        (anchorOracle P) (anchorWeight P) : ℕ) : ℝ) ≤
      698 * ((T.sizeOfWidth k : ℝ) +
        Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * (Nat.log 2 P.length + 6))) := by
  unfold anchorAlgo
  by_cases hkm : k ≤ P.length
  · simp only [hkm, ↓reduceIte, cost_bind, cost_classifyVocab, eval_classifyVocab, maskFilter_map]
    let L := T.span
    let m := P.length
    let Bk := T.cardOfWidth k
    let Nk := T.sizeOfWidth k
    let τ := tauOpt L m Bk
    have hk_pos : 0 < k := T.pos_of_mem_widths hk
    have hBk_pos : 0 < Bk := T.cardOfWidth_pos_of_mem_widths hk
    have hNk_eq : Nk = k * Bk := T.sizeOfWidth_eq_mul_cardOfWidth k
    have hBk_le_Nk : Bk ≤ Nk := by rw [hNk_eq]; exact Nat.le_mul_of_pos_left _ hk_pos
    have hphase1 : (((T.vocabOfWidth k).toList.map fun s ↦ s.length + 1).sum : ℕ) ≤ 2 * Nk := by
      have hlen : ∀ s ∈ (T.vocabOfWidth k).toList, s.length + 1 = k + 1 := by
        intro s hs
        rw [Finset.mem_toList] at hs
        rw [T.length_eq_of_mem_vocabOfWidth hs]
      rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul,
        Finset.length_toList]
      have hcard := T.card_vocabOfWidth_le k
      nlinarith
    let heavyList := (T.vocabOfWidth k).toList.filter fun s ↦ decide (τ ≤ occCount P s)
    have hheavy_len : heavyList.length = (heavyVocab T P k τ).card := by
      have hnd : heavyList.Nodup := (Finset.nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext s
      simp [heavyList, heavyVocab]
    have hphase2 := cost_runHeavyList_le (T := T) (P := P) (k := k) hm hmL heavyList A₀
    rw [hheavy_len] at hphase2
    have hphase3 := cost_runLightSegments_le T P k τ (List.finRange T.length)
      ((runHeavyList T P k heavyList A₀).eval (anchorOracle P))
    rw [finRange_filter_card_eq_cardOfWidth] at hphase3
    have htot_nat :
        (((T.vocabOfWidth k).toList.map fun s ↦ s.length + 1).sum +
          ((runHeavyList T P k heavyList A₀).cost (anchorOracle P) (anchorWeight P) +
            (runLightSegments T P k τ (List.finRange T.length)
              ((runHeavyList T P k heavyList A₀).eval (anchorOracle P))).cost
              (anchorOracle P) (anchorWeight P)) : ℕ) ≤
        6 * Nk + (heavyVocab T P k τ).card * (346 * L * (Nat.log 2 m + 6)) + 2 * Bk * τ := by
      nlinarith
    have htot_real :
        ((((T.vocabOfWidth k).toList.map fun s ↦ s.length + 1).sum +
          ((runHeavyList T P k heavyList A₀).cost (anchorOracle P) (anchorWeight P) +
            (runLightSegments T P k τ (List.finRange T.length)
              ((runHeavyList T P k heavyList A₀).eval (anchorOracle P))).cost
              (anchorOracle P) (anchorWeight P)) : ℕ) : ℝ) ≤
        6 * (Nk : ℝ) + ((heavyVocab T P k τ).card : ℝ) * (346 * L * (Nat.log 2 m + 6)) +
          2 * (Bk : ℝ) * τ := by
      exact_mod_cast htot_nat
    have hcard_τ : ((heavyVocab T P k τ).card : ℝ) * (τ : ℝ) ≤ m := by
      exact_mod_cast card_heavyVocab_mul_le (T := T) (P := P) (k := k) (τ := τ) hk_pos
    have hτ_pos : (0 : ℝ) < τ := by
      have : 1 ≤ τ := le_max_left 1 _
      positivity
    have hheavy_div : ((heavyVocab T P k τ).card : ℝ) ≤ (m : ℝ) / (τ : ℝ) := by
      rw [le_div_iff₀ hτ_pos]
      exact hcard_τ
    set X : ℝ := Real.sqrt (((L : ℝ) * m * (Nat.log 2 m + 6)) / Bk)
    have hBk_rpos : (0 : ℝ) < Bk := by positivity
    have hprod_pos : (0 : ℝ) ≤ (L : ℝ) * m * (Nat.log 2 m + 6) := by positivity
    have hBkX : (Bk : ℝ) * X = Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) := by
      have h1 : (Bk : ℝ) * X = Real.sqrt ((Bk : ℝ) ^ 2) *
          Real.sqrt (((L : ℝ) * m * (Nat.log 2 m + 6)) / Bk) := by
        rw [Real.sqrt_sq hBk_rpos.le]
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have hheavy_and_light :
        ((heavyVocab T P k τ).card : ℝ) * (346 * L * (Nat.log 2 m + 6)) + 2 * (Bk : ℝ) * τ ≤
          692 * (Nk : ℝ) + 694 * Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) := by
      by_cases hX : X < 1
      · have hτ1 : τ = 1 := by
          dsimp only [τ, tauOpt]
          rw [Nat.floor_eq_zero.mpr hX]
          simp
        have hXsq : ((L : ℝ) * m * (Nat.log 2 m + 6)) / Bk < 1 := by
          have h0 : 0 ≤ X := Real.sqrt_nonneg _
          have hlt : X ^ 2 < 1 ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (by positivity), one_pow] at hlt
        have hLm_le_Bk : (L : ℝ) * m * (Nat.log 2 m + 6) ≤ Bk := by
          rw [div_lt_one hBk_rpos] at hXsq
          exact hXsq.le
        have hBk_le_NkR : (Bk : ℝ) ≤ Nk := by exact_mod_cast hBk_le_Nk
        have hH1 : ((heavyVocab T P k τ).card : ℝ) * (346 * L * (Nat.log 2 m + 6)) ≤
            346 * (Bk : ℝ) := by
          calc ((heavyVocab T P k τ).card : ℝ) * (346 * L * (Nat.log 2 m + 6))
              ≤ ((m : ℝ) / (τ : ℝ)) * (346 * L * (Nat.log 2 m + 6)) := by gcongr
            _ = 346 * ((L : ℝ) * m * (Nat.log 2 m + 6)) := by simp [hτ1]; ring
            _ ≤ 346 * (Bk : ℝ) := by gcongr
        have hsqrt_nn : 0 ≤ Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) :=
          Real.sqrt_nonneg _
        have hτ1R : (τ : ℝ) = 1 := by exact_mod_cast hτ1
        rw [hτ1R]
        nlinarith
      · push Not at hX
        have hfl_ge1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
        have hτ_eq : τ = ⌊X⌋₊ := max_eq_right hfl_ge1
        have hτ_le_X : (τ : ℝ) ≤ X := by rw [hτ_eq]; exact Nat.floor_le (by linarith)
        have hX_le_2τ : X ≤ 2 * (τ : ℝ) := by
          have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
          have h2 : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
          rw [hτ_eq]
          linarith
        have hX_pos : 0 < X := by linarith
        have hdiv_le : ((m : ℝ) / (τ : ℝ)) * (346 * L * (Nat.log 2 m + 6)) ≤
            692 * Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) := by
          have h1 : (1 : ℝ) / (τ : ℝ) ≤ 2 / X := by
            rw [div_le_div_iff₀ hτ_pos hX_pos]
            linarith
          have h2 : ((m : ℝ) / (τ : ℝ)) * (346 * L * (Nat.log 2 m + 6)) =
              (346 * ((L : ℝ) * m * (Nat.log 2 m + 6))) * (1 / (τ : ℝ)) := by ring
          rw [h2]
          calc (346 * ((L : ℝ) * m * (Nat.log 2 m + 6))) * (1 / (τ : ℝ))
              ≤ (346 * ((L : ℝ) * m * (Nat.log 2 m + 6))) * (2 / X) := by gcongr
            _ = 692 * ((Bk : ℝ) * X) := by
                have hXsq : X ^ 2 * (Bk : ℝ) = (L : ℝ) * m * (Nat.log 2 m + 6) := by
                  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hBk_rpos.ne']
                field_simp
                linarith
            _ = 692 * Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) := by rw [hBkX]
        have hH1 : ((heavyVocab T P k τ).card : ℝ) * (346 * L * (Nat.log 2 m + 6)) ≤
            692 * Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) :=
          (mul_le_mul_of_nonneg_right hheavy_div (by positivity)).trans hdiv_le
        have hL1 : 2 * (Bk : ℝ) * τ ≤ 2 * Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) := by
          calc 2 * (Bk : ℝ) * τ ≤ 2 * ((Bk : ℝ) * X) := by nlinarith
            _ = 2 * Real.sqrt ((L : ℝ) * m * Bk * (Nat.log 2 m + 6)) := by rw [hBkX]
        have hNk_nn : (0 : ℝ) ≤ Nk := by positivity
        linarith
    exact htot_real.trans (by
      dsimp only [L, m, Bk, Nk] at hheavy_and_light ⊢
      have hsqrt_nn : 0 ≤ Real.sqrt
          ((T.span : ℝ) * P.length * T.cardOfWidth k * (Nat.log 2 P.length + 6)) :=
        Real.sqrt_nonneg _
      linarith)
  · simp only [hkm, ↓reduceIte, cost_pure, Nat.cast_zero]
    positivity

/-- **Lemma 2 (`lem:anchor`, `main.tex:248-264`)**: for `2 ≤ m ≤ L` and any width `k ∈ T.widths`,
`anchorAlgo` runs in `O(N_k + √(L m B_k log m))` operations. -/
theorem lemma_anchor_cost [DecidableEq α] {T : GDString α} {P : List α} {k : ℕ}
    (hk : k ∈ T.widths) (hm : 2 ≤ P.length) (hmL : P.length ≤ T.span)
    (A₀ : Fin (T.span - P.length + 1) → ℕ) :
    (((anchorAlgo T P k (tauOpt T.span P.length (T.cardOfWidth k)) A₀).cost
        (anchorOracle P) (anchorWeight P) : ℕ) : ℝ) ≤
      2792 * ((T.sizeOfWidth k : ℝ) +
        Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length)) := by
  have h1 := lemma_anchor_cost_natLog hk (by omega) hmL A₀
  have hlog := natLog_add_six_le_realLog hm
  have hsqrt : Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * (Nat.log 2 P.length + 6)) ≤
      4 * Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length) := by
    have hmul : (T.span : ℝ) * P.length * T.cardOfWidth k * (Nat.log 2 P.length + 6) ≤
        16 * ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length) := by
      have hlog_nn : (0 : ℝ) ≤ Real.log P.length :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P.length))
      have hcoef : (Nat.log 2 P.length + 6 : ℝ) ≤ 16 * Real.log P.length := by
        have h' : ((Nat.log 2 P.length + 6 : ℕ) : ℝ) ≤ 14 * Real.log P.length := hlog
        push_cast at h'
        nlinarith
      calc (T.span : ℝ) * P.length * T.cardOfWidth k * (Nat.log 2 P.length + 6)
          ≤ (T.span : ℝ) * P.length * T.cardOfWidth k * (16 * Real.log P.length) := by gcongr
        _ = 16 * ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length) := by ring
    calc Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * (Nat.log 2 P.length + 6))
        ≤ Real.sqrt (16 * ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt 16 *
            Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length) :=
          Real.sqrt_mul (by norm_num) _
      _ = 4 * Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k * Real.log P.length) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hNk_nn : (0 : ℝ) ≤ T.sizeOfWidth k := by positivity
  linarith

end HeavyLightFFT

end Papers.arxiv_2607_08566
