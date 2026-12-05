module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy S. Shlyk, "CAFS: A Cache-Aware
   Frequency Sort for Low-Cardinality Integer Data on x86-64", arXiv:2605.25040v1,
   https://arxiv.org/abs/2605.25040v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25040.BucketHash
public import Papers.arxiv_2605_25040.ProblemSetting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strided Sampling, Open-Addressing `FreqSet`, and Chao1 Estimator (arXiv:2605.25040, §2.5 & §4.3)

This module formalizes Section 2.5 (`main.tex:137-143`), Section 4.3 (`main.tex:260-298`),
Algorithm 2 (`\label{alg:chao1}`), and Equation (`\label{eq:chao1}`) of Vasiliy S. Shlyk,
"CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64"
(`arXiv:2605.25040`).

## Main definitions

* `Papers.arxiv_2605_25040.sampleStride` and `stridedSample`: strided sampler taking
  $\min(N, s)$ samples at stride $\max(1, \lfloor N / s \rfloor)$ ($s = 1024$).
* `Papers.arxiv_2605_25040.FreqSet`: 4096-slot open-addressing linear-probing frequency table
  (`main.tex:262, 269-276`).
* `Papers.arxiv_2605_25040.chao1SmoothedReal`, `chao1BiasCorrectedReal`, `chao1SmoothedNat`:
  smoothed Chao1 formula $\hat{K}_{\mathrm{Chao1}} = u + f_1^2 / (2(f_2 + 1))$
  (`\label{eq:chao1}`) and its canonical bias-corrected counterpart.
* `Papers.arxiv_2605_25040.chao1Estimate`: Algorithm 2 (`\label{alg:chao1}`) with saturation
  branch $u = s \implies \hat{K} = N$.

## Main results

* `Papers.arxiv_2605_25040.FreqSet.build_spec`: exact linear-probing soundness — whenever
  `sample.length ≤ slots` (in particular $1024 < 4096$, load factor $\le 1/4$), `FreqSet` never
  overflows and records exact sample frequencies `fs.freq k = sample.count k`.
* `Papers.arxiv_2605_25040.chao1_smoothed_sub_biasCorrected`: exact difference
  $f_1 / (2(f_2 + 1)) \le f_1 / 2$ between smoothed and bias-corrected Chao1 (`main.tex:143`).
* `Papers.arxiv_2605_25040.chao1Estimate_u_le_cardinality`, `chao1Estimate_u_le_kHat`,
  `chao1Estimate_saturated_fallback`, `chao1Estimate_sampleKeys_nodup`,
  `chao1Estimate_spectrum_bounds`: core mathematical invariants of Algorithm 2.
-/

public section

namespace Papers.arxiv_2605_25040

/-! ### Strided sampling (`\label{alg:chao1}`, lines 3–5, `main.tex:270-273`) -/

/-- Default sample budget $s = 1024$ (`main.tex:262, 268`). -/
@[expose] def chao1SampleSize : ℕ := 1024

/-- Logarithm of the `FreqSet` capacity: $2^{12} = 4096$ slots (`main.tex:262, 269`). -/
@[expose] def freqSetLogSlots : ℕ := 12

/-- Capacity of the heap-allocated open-addressing `FreqSet`: $4096$ slots (`main.tex:262`). -/
@[expose] def freqSetSlots : ℕ := 4096

/-- `FreqSet` memory footprint for 64-bit keys: 32 KB key array plus 8 KB 16-bit counter array =
40 KB (`main.tex:262`). -/
theorem freqSet_memory_bytes : freqSetSlots * 8 + freqSetSlots * 2 = 40960 := by
  decide

/-- Sampling stride $\max(1, \lfloor N / s \rfloor)$ (Algorithm 2 line 3, `main.tex:270`). -/
def sampleStride (N s : ℕ) : ℕ :=
  max 1 (N / s)

/-- When $0 < s \le N$, the sampling stride equals $\lfloor N / s \rfloor$. -/
theorem sampleStride_of_le {N s : ℕ} (hs : 0 < s) (h : s ≤ N) :
    sampleStride N s = N / s := by
  unfold sampleStride
  have h1 : 1 ≤ N / s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using h)
  exact max_eq_right h1

/-- Every sample index `k * stride` for `k < min N s` lies strictly inside `[0, min(N, s * stride))`
and hence strictly below `N`. -/
theorem stridedIndex_lt {N s k : ℕ} (hs : 0 < s) (hk : k < min N s) :
    k * sampleStride N s < min N (s * sampleStride N s) := by
  unfold sampleStride
  have hkN : k < N := lt_of_lt_of_le hk (min_le_left _ _)
  have hks : k < s := lt_of_lt_of_le hk (min_le_right _ _)
  by_cases hNs : N < s
  · have hdiv : N / s = 0 := Nat.div_eq_of_lt hNs
    rw [hdiv, max_eq_left (Nat.zero_le 1), mul_one, mul_one]
    exact lt_min hkN hks
  · have hge : s ≤ N := Nat.le_of_not_lt hNs
    have hdiv_pos : 1 ≤ N / s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using hge)
    rw [max_eq_right hdiv_pos]
    have hmul_le : s * (N / s) ≤ N := Nat.mul_div_le N s
    have hlt : k * (N / s) < s * (N / s) := Nat.mul_lt_mul_of_pos_right hks (by omega)
    exact lt_min (lt_of_lt_of_le hlt hmul_le) hlt

/-- Strided sample extracted from `xs` at positions `0, stride, 2 * stride, ...` up to
`min(N, s * stride)` (Algorithm 2 lines 3–5, `main.tex:270-273`). -/
def stridedSample (xs : List UInt64) (s : ℕ) : List UInt64 :=
  if hs : 0 < s then
    (List.finRange (min xs.length s)).map fun k =>
      xs[k.val * sampleStride xs.length s]'(lt_of_lt_of_le (stridedIndex_lt hs k.isLt)
        (min_le_left _ _))
  else []

/-- Exact length of the strided sample: `min xs.length s` for any `s > 0`. -/
theorem stridedSample_length (xs : List UInt64) {s : ℕ} (hs : 0 < s) :
    (stridedSample xs s).length = min xs.length s := by
  unfold stridedSample
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  simp

/-- Exact indexing of `stridedSample xs s`: the `k`-th sample is `xs[k * sampleStride N s]`. -/
theorem stridedSample_getElem (xs : List UInt64) {s : ℕ} (hs : 0 < s) {k : ℕ}
    (hk : k < (stridedSample xs s).length) :
    (stridedSample xs s)[k]'hk =
      xs[k * sampleStride xs.length s]'(lt_of_lt_of_le
        (stridedIndex_lt hs (by rwa [stridedSample_length xs hs] at hk)) (min_le_left _ _)) := by
  have hk' : k < min xs.length s := by rwa [stridedSample_length xs hs] at hk
  have hdef : stridedSample xs s =
      (List.finRange (min xs.length s)).map fun j =>
        xs[j.val * sampleStride xs.length s]'(lt_of_lt_of_le (stridedIndex_lt hs j.isLt)
          (min_le_left _ _)) := by
    unfold stridedSample
    rw [dite_eq_left_of_eq_true (eq_true hs)]
  simp only [hdef, List.getElem_map, List.getElem_finRange, Fin.val_cast]

/-- The strided sample length never exceeds `s`. -/
theorem stridedSample_length_le (xs : List UInt64) (s : ℕ) :
    (stridedSample xs s).length ≤ s := by
  by_cases hs : 0 < s
  · rw [stridedSample_length xs hs]
    exact min_le_right _ _
  · unfold stridedSample
    rw [dite_eq_right_of_eq_false (eq_false hs)]
    simp

/-- Every element in `stridedSample xs s` appears in `xs`. -/
theorem mem_of_mem_stridedSample {xs : List UInt64} {s : ℕ} {x : UInt64}
    (hx : x ∈ stridedSample xs s) : x ∈ xs := by
  unfold stridedSample at hx
  by_cases hs : 0 < s
  · rw [dite_eq_left_of_eq_true (eq_true hs)] at hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact List.getElem_mem _
  · rw [dite_eq_right_of_eq_false (eq_false hs)] at hx
    simp at hx

/-! ### Open-addressing linear-probing `FreqSet` (`main.tex:262, 269-276`) -/

/-- Open-addressing linear-probing frequency set with `slots` slots (Algorithm 2 uses
`slots = 4096`). Empty slots are marked by `counts j = 0`. -/
@[ext]
structure FreqSet (slots : ℕ) where
  /-- Key stored in each slot. -/
  keys : Fin slots → UInt64
  /-- Occurrence count stored in each slot (`0` denotes an empty slot). -/
  counts : Fin slots → ℕ

/-- Empty `FreqSet` with all `slots` entries initialized to zero. -/
def FreqSet.empty (slots : ℕ) : FreqSet slots where
  keys := fun _ => 0
  counts := fun _ => 0

/-- Starting slot of linear probing for key `x` in a table of `slots` entries (`0 < slots`). -/
def FreqSet.startSlot {slots : ℕ} (hslots : 0 < slots) (x : UInt64) : Fin slots :=
  ⟨fastHash freqSetLogSlots x % slots, Nat.mod_lt _ hslots⟩

/-- Probe slot at offset `step` from `startSlot hslots x`, wrapping modulo `slots`. -/
def FreqSet.probeSlot {slots : ℕ} (hslots : 0 < slots) (x : UInt64) (step : ℕ) : Fin slots :=
  ⟨((FreqSet.startSlot hslots x).val + step) % slots, Nat.mod_lt _ hslots⟩

/-- Cyclic distance from `startSlot hslots k` to slot `j`. -/
def FreqSet.probeDist {slots : ℕ} (hslots : 0 < slots) (k : UInt64) (j : Fin slots) : ℕ :=
  (j.val + slots - (FreqSet.startSlot hslots k).val) % slots

private theorem FreqSet.probeSlot_probeDist {slots : ℕ} (hslots : 0 < slots) (k : UInt64)
    (j : Fin slots) :
    FreqSet.probeSlot hslots k (FreqSet.probeDist hslots k j) = j := by
  apply Fin.ext
  unfold FreqSet.probeSlot FreqSet.probeDist
  dsimp only
  set s := (FreqSet.startSlot hslots k).val
  have hs : s < slots := (FreqSet.startSlot hslots k).isLt
  have hj : j.val < slots := j.isLt
  have h1 : (s + (j.val + slots - s) % slots) % slots = (s + (j.val + slots - s)) % slots := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : s + (j.val + slots - s) = j.val + slots := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem FreqSet.probeDist_lt {slots : ℕ} (hslots : 0 < slots) (k : UInt64)
    (j : Fin slots) : FreqSet.probeDist hslots k j < slots :=
  Nat.mod_lt _ hslots

private theorem FreqSet.probeSlot_inj {slots : ℕ} (hslots : 0 < slots) (k : UInt64)
    {t₁ t₂ : ℕ} (h1 : t₁ < slots) (h2 : t₂ < slots)
    (heq : FreqSet.probeSlot hslots k t₁ = FreqSet.probeSlot hslots k t₂) : t₁ = t₂ := by
  have hval : ((FreqSet.startSlot hslots k).val + t₁) % slots =
      ((FreqSet.startSlot hslots k).val + t₂) % slots := congrArg Fin.val heq
  set s := (FreqSet.startSlot hslots k).val
  have hs : s < slots := (FreqSet.startSlot hslots k).isLt
  by_cases c1 : s + t₁ < slots <;> by_cases c2 : s + t₂ < slots
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
  · have hm2 : (s + t₂) % slots = s + t₂ - slots := by
      have : s + t₂ < 2 * slots := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt c1, hm2] at hval; omega
  · have hm1 : (s + t₁) % slots = s + t₁ - slots := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, Nat.mod_eq_of_lt c2] at hval; omega
  · have hm1 : (s + t₁) % slots = s + t₁ - slots := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hm2 : (s + t₂) % slots = s + t₂ - slots := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2] at hval; omega

/-- Open-addressing linear-probing invariant (no deletions): occupied slots hold distinct keys,
and no empty slot lies strictly before any occupied key along its probe sequence. -/
structure FreqSet.WellFormed {slots : ℕ} (hslots : 0 < slots) (fs : FreqSet slots) : Prop where
  /-- Distinct occupied slots carry distinct keys. -/
  inj_occupied : ∀ i j : Fin slots, fs.counts i ≠ 0 → fs.counts j ≠ 0 →
    fs.keys i = fs.keys j → i = j
  /-- Probe-chain density: every slot strictly between `startSlot (keys j)` and `j` is occupied. -/
  probe_dense : ∀ j : Fin slots, fs.counts j ≠ 0 →
    ∀ t < FreqSet.probeDist hslots (fs.keys j) j,
      fs.counts (FreqSet.probeSlot hslots (fs.keys j) t) ≠ 0

/-- Frequency of key `k` stored in `fs`. -/
def FreqSet.freq {slots : ℕ} (fs : FreqSet slots) (k : UInt64) : ℕ :=
  ∑ j : Fin slots, if fs.keys j = k then fs.counts j else 0

/-- Number of occupied slots $u$ in `fs` (Algorithm 2 line 7, `main.tex:274`). -/
def FreqSet.occupiedCount {slots : ℕ} (fs : FreqSet slots) : ℕ :=
  (Finset.univ.filter fun j : Fin slots => fs.counts j ≠ 0).card

/-- Number of singleton slots $f_1$ (`counter = 1`, Algorithm 2 line 8, `main.tex:275`). -/
def FreqSet.singletonCount {slots : ℕ} (fs : FreqSet slots) : ℕ :=
  (Finset.univ.filter fun j : Fin slots => fs.counts j = 1).card

/-- Number of doubleton slots $f_2$ (`counter = 2`, Algorithm 2 line 9, `main.tex:276`). -/
def FreqSet.doubletonCount {slots : ℕ} (fs : FreqSet slots) : ℕ :=
  (Finset.univ.filter fun j : Fin slots => fs.counts j = 2).card

/-- Distinct occupied keys extracted from `fs` (passed to `TinyCount` when $\hat{K} \le 8$). -/
def FreqSet.distinctKeys {slots : ℕ} (fs : FreqSet slots) : List UInt64 :=
  (List.finRange slots).filterMap fun j =>
    if fs.counts j = 0 then none else some (fs.keys j)

/-- Linear-probing search for the target slot of `x`: first offset `t < slots` where slot
`probeSlot x t` is either empty or already holds `x`. -/
def FreqSet.findSlot {slots : ℕ} (hslots : 0 < slots) (fs : FreqSet slots) (x : UInt64) :
    Option (Fin slots) :=
  ((List.range slots).find? fun t =>
    let j := FreqSet.probeSlot hslots x t
    decide (fs.counts j = 0 ∨ fs.keys j = x)).map (FreqSet.probeSlot hslots x)

/-- Linear-probe insertion of `x` into `fs`, incrementing its counter (Algorithm 2 line 5,
`main.tex:272`). -/
def FreqSet.insert {slots : ℕ} (hslots : 0 < slots) (fs : FreqSet slots) (x : UInt64) :
    FreqSet slots :=
  match fs.findSlot hslots x with
  | none => fs
  | some j =>
    if fs.counts j = 0 then
      { keys := Function.update fs.keys j x, counts := Function.update fs.counts j 1 }
    else
      { keys := fs.keys, counts := Function.update fs.counts j (fs.counts j + 1) }

/-- Build a `FreqSet` by inserting every element of a sample list in order. -/
def FreqSet.build {slots : ℕ} (hslots : 0 < slots) (sample : List UInt64) : FreqSet slots :=
  sample.foldl (FreqSet.insert hslots) (FreqSet.empty slots)

/-- The empty `FreqSet` is well-formed. -/
theorem FreqSet.empty_wellFormed {slots : ℕ} (hslots : 0 < slots) :
    (FreqSet.empty slots).WellFormed hslots :=
  ⟨fun _ _ hi => absurd rfl hi, fun _ hj => absurd rfl hj⟩

/-- The empty `FreqSet` has zero frequency for every key. -/
@[simp]
theorem FreqSet.empty_freq (slots : ℕ) (k : UInt64) : (FreqSet.empty slots).freq k = 0 := by
  by_cases h : (0 : UInt64) = k <;> simp [FreqSet.empty, FreqSet.freq, h]

/-- The empty `FreqSet` has zero occupied slots. -/
@[simp]
theorem FreqSet.empty_occupiedCount (slots : ℕ) : (FreqSet.empty slots).occupiedCount = 0 := by
  simp [FreqSet.empty, FreqSet.occupiedCount]

private theorem FreqSet.exists_empty_of_occupied_lt {slots : ℕ} {fs : FreqSet slots}
    (hlt : fs.occupiedCount < slots) : ∃ j : Fin slots, fs.counts j = 0 := by
  by_contra hall
  push Not at hall
  have hfull : Finset.univ.filter (fun j : Fin slots => fs.counts j ≠ 0) = Finset.univ := by
    ext j
    simp [hall j]
  unfold FreqSet.occupiedCount at hlt
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hlt
  omega

private theorem FreqSet.findSlot_isSome_of_occupied_lt {slots : ℕ} (hslots : 0 < slots)
    {fs : FreqSet slots} (hlt : fs.occupiedCount < slots) (x : UInt64) :
    ∃ t < slots,
      fs.findSlot hslots x = some (FreqSet.probeSlot hslots x t) ∧
      (fs.counts (FreqSet.probeSlot hslots x t) = 0 ∨
        fs.keys (FreqSet.probeSlot hslots x t) = x) ∧
      ∀ t' < t, fs.counts (FreqSet.probeSlot hslots x t') ≠ 0 ∧
        fs.keys (FreqSet.probeSlot hslots x t') ≠ x := by
  obtain ⟨j₀, hj₀⟩ := FreqSet.exists_empty_of_occupied_lt hlt
  have hex : ∃ t ∈ List.range slots,
      decide (fs.counts (FreqSet.probeSlot hslots x t) = 0 ∨
        fs.keys (FreqSet.probeSlot hslots x t) = x) = true := by
    refine ⟨FreqSet.probeDist hslots x j₀,
      List.mem_range.mpr (FreqSet.probeDist_lt hslots x j₀), ?_⟩
    rw [FreqSet.probeSlot_probeDist, hj₀]
    simp
  cases hfind : (List.range slots).find? (fun t =>
      decide (fs.counts (FreqSet.probeSlot hslots x t) = 0 ∨
        fs.keys (FreqSet.probeSlot hslots x t) = x)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    rcases hex with ⟨t, ht, htrue⟩
    exact absurd htrue (hfind t ht)
  | some t =>
    rw [List.find?_eq_some_iff_getElem] at hfind
    rcases hfind with ⟨hpred, idx, hidx_lt, hget, hprev⟩
    have ht_eq : t = idx := by
      have : (List.range slots)[idx]'hidx_lt = idx := by simp
      rw [← hget, this]
    subst ht_eq
    have ht_lt : t < slots := by simpa using hidx_lt
    have hdisj : fs.counts (FreqSet.probeSlot hslots x t) = 0 ∨
        fs.keys (FreqSet.probeSlot hslots x t) = x := of_decide_eq_true hpred
    have hfs : fs.findSlot hslots x = some (FreqSet.probeSlot hslots x t) := by
      unfold FreqSet.findSlot
      have hfind' : (List.range slots).find? (fun t =>
          decide (fs.counts (FreqSet.probeSlot hslots x t) = 0 ∨
            fs.keys (FreqSet.probeSlot hslots x t) = x)) = some t := by
        rw [List.find?_eq_some_iff_getElem]
        exact ⟨hpred, t, hidx_lt, hget, hprev⟩
      change ((List.range slots).find? (fun t =>
        decide (fs.counts (FreqSet.probeSlot hslots x t) = 0 ∨
          fs.keys (FreqSet.probeSlot hslots x t) = x))).map (FreqSet.probeSlot hslots x) = _
      rw [hfind']
      rfl
    refine ⟨t, ht_lt, hfs, hdisj, fun t' ht' => ?_⟩
    have hnot := hprev t' ht'
    have hget' : (List.range slots)[t']'(lt_trans ht' hidx_lt) = t' := by simp
    rw [hget'] at hnot
    have hneg : ¬ (fs.counts (FreqSet.probeSlot hslots x t') = 0 ∨
        fs.keys (FreqSet.probeSlot hslots x t') = x) := by
      simpa using hnot
    push Not at hneg
    exact hneg

/-- Single-step linear-probing soundness: when `fs.occupiedCount < slots`, inserting `x`
preserves `WellFormed`, increments `fs.freq x` by `1`, leaves all other frequencies unchanged,
and increases `occupiedCount` by at most `1`. -/
theorem FreqSet.insert_spec {slots : ℕ} (hslots : 0 < slots) {fs : FreqSet slots}
    (hwf : fs.WellFormed hslots) (hlt : fs.occupiedCount < slots) (x : UInt64) :
    let fs' := fs.insert hslots x
    fs'.WellFormed hslots ∧
    (∀ k : UInt64, fs'.freq k = fs.freq k + if k = x then 1 else 0) ∧
    fs'.occupiedCount ≤ fs.occupiedCount + 1 := by
  dsimp only
  obtain ⟨t, ht_lt, hfind, hdisj, hprev⟩ := FreqSet.findSlot_isSome_of_occupied_lt hslots hlt x
  set j : Fin slots := FreqSet.probeSlot hslots x t
  unfold FreqSet.insert
  rw [hfind]
  dsimp only
  by_cases hcj : fs.counts j = 0
  · simp only [hcj, ↓reduceIte]
    have hno_x : ∀ i : Fin slots, fs.counts i ≠ 0 → fs.keys i ≠ x := by
      intro i hi hki
      have hdist_lt : FreqSet.probeDist hslots x i < slots := FreqSet.probeDist_lt hslots x i
      have hslot : FreqSet.probeSlot hslots x (FreqSet.probeDist hslots x i) = i :=
        FreqSet.probeSlot_probeDist hslots x i
      by_cases hlt_t : FreqSet.probeDist hslots x i < t
      · exact (hprev _ hlt_t).2 (by rw [hslot]; exact hki)
      · by_cases heq_t : FreqSet.probeDist hslots x i = t
        · have hij : i = j := by
            rw [← hslot, heq_t]
          subst hij
          exact hi hcj
        · have hgt_t : t < FreqSet.probeDist hslots x i := by omega
          have hocc_t := hwf.probe_dense i hi t (by rw [hki]; exact hgt_t)
          rw [hki] at hocc_t
          exact hocc_t hcj
    have hwf' : (FreqSet.mk (Function.update fs.keys j x)
        (Function.update fs.counts j 1)).WellFormed hslots := by
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ h1 h2 hkeq
        by_cases h1j : i₁ = j <;> by_cases h2j : i₂ = j
        · exact h1j.trans h2j.symm
        · subst h1j
          simp only [Function.update_of_ne h2j] at h2 hkeq
          simp only [Function.update_self] at hkeq
          exact absurd hkeq.symm (hno_x i₂ h2)
        · subst h2j
          simp only [Function.update_of_ne h1j] at h1 hkeq
          simp only [Function.update_self] at hkeq
          exact absurd hkeq (hno_x i₁ h1)
        · simp only [Function.update_of_ne h1j] at h1 hkeq
          simp only [Function.update_of_ne h2j] at h2 hkeq
          exact hwf.inj_occupied i₁ i₂ h1 h2 hkeq
      · intro i hi t' ht'
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self] at ht' ⊢
          have hdist_eq : FreqSet.probeDist hslots x j = t := by
            apply FreqSet.probeSlot_inj hslots x (FreqSet.probeDist_lt hslots x j) ht_lt
            exact FreqSet.probeSlot_probeDist hslots x j
          rw [hdist_eq] at ht'
          have hne_j : FreqSet.probeSlot hslots x t' ≠ j := by
            intro heq
            have := FreqSet.probeSlot_inj hslots x (lt_trans ht' ht_lt) ht_lt heq
            omega
          simp only [Function.update_of_ne hne_j]
          exact (hprev t' ht').1
        · simp only [Function.update_of_ne hij] at hi ht' ⊢
          by_cases hslot_j : FreqSet.probeSlot hslots (fs.keys i) t' = j
          · rw [hslot_j, Function.update_self]; decide
          · rw [Function.update_of_ne hslot_j]
            exact hwf.probe_dense i hi t' ht'
    refine ⟨hwf', ?_, ?_⟩
    · intro k
      unfold FreqSet.freq
      have hterm : ∀ i : Fin slots,
          (if Function.update fs.keys j x i = k then Function.update fs.counts j 1 i else 0) =
          (if fs.keys i = k then fs.counts i else 0) +
            (if i = j then (if k = x then 1 else 0) else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, hcj, ite_self, zero_add, ite_true]
          by_cases hkx : k = x
          · subst hkx; simp
          · have hxk : x ≠ k := Ne.symm hkx
            simp [hkx, hxk]
        · simp only [Function.update_of_ne hij, hij, ite_false, add_zero]
      change (∑ i : Fin slots,
        if Function.update fs.keys j x i = k then Function.update fs.counts j 1 i else 0) = _
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · unfold FreqSet.occupiedCount
      have hsub : (Finset.univ.filter fun i : Fin slots => Function.update fs.counts j 1 i ≠ 0) ⊆
          Insert.insert j (Finset.univ.filter fun i : Fin slots => fs.counts i ≠ 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hij : i = j
        · left; exact hij
        · right; simpa [Function.update_of_ne hij] using hi
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · simp only [hcj, ↓reduceIte]
    have hkj : fs.keys j = x := hdisj.resolve_left hcj
    have hwf' : (FreqSet.mk fs.keys
        (Function.update fs.counts j (fs.counts j + 1))).WellFormed hslots := by
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ h1 h2 hkeq
        have h1' : fs.counts i₁ ≠ 0 := by
          by_cases h1j : i₁ = j
          · subst h1j; exact hcj
          · simpa [Function.update_of_ne h1j] using h1
        have h2' : fs.counts i₂ ≠ 0 := by
          by_cases h2j : i₂ = j
          · subst h2j; exact hcj
          · simpa [Function.update_of_ne h2j] using h2
        exact hwf.inj_occupied i₁ i₂ h1' h2' hkeq
      · intro i hi t' ht'
        have hi' : fs.counts i ≠ 0 := by
          by_cases hij : i = j
          · subst hij; exact hcj
          · simpa [Function.update_of_ne hij] using hi
        dsimp only at ht' ⊢
        by_cases hslot_j : FreqSet.probeSlot hslots (fs.keys i) t' = j
        · rw [hslot_j, Function.update_self]; omega
        · rw [Function.update_of_ne hslot_j]
          exact hwf.probe_dense i hi' t' ht'
    refine ⟨hwf', ?_, ?_⟩
    · intro k
      unfold FreqSet.freq
      have hterm : ∀ i : Fin slots,
          (if fs.keys i = k then Function.update fs.counts j (fs.counts j + 1) i else 0) =
          (if fs.keys i = k then fs.counts i else 0) +
            (if i = j then (if k = x then 1 else 0) else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, hkj, ite_true]
          by_cases hkx : k = x
          · subst hkx; simp
          · have hxk : x ≠ k := Ne.symm hkx
            simp [hkx, hxk]
        · simp only [Function.update_of_ne hij, hij, ite_false, add_zero]
      change (∑ i : Fin slots,
        if fs.keys i = k then Function.update fs.counts j (fs.counts j + 1) i else 0) = _
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · unfold FreqSet.occupiedCount
      have heq : (Finset.univ.filter fun i : Fin slots =>
          Function.update fs.counts j (fs.counts j + 1) i ≠ 0) =
          Finset.univ.filter fun i : Fin slots => fs.counts i ≠ 0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hij : i = j
        · subst hij; simp [hcj]
        · simp [Function.update_of_ne hij]
      rw [heq]
      omega

private theorem FreqSet.foldl_spec {slots : ℕ} (hslots : 0 < slots)
    (sample : List UInt64) (fs₀ : FreqSet slots) (hwf₀ : fs₀.WellFormed hslots)
    (hcap : fs₀.occupiedCount + sample.length ≤ slots) :
    let fs := sample.foldl (FreqSet.insert hslots) fs₀
    fs.WellFormed hslots ∧
    (∀ k : UInt64, fs.freq k = fs₀.freq k + sample.count k) ∧
    fs.occupiedCount ≤ fs₀.occupiedCount + sample.length := by
  induction sample generalizing fs₀ with
  | nil =>
    simp [hwf₀]
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons] at hcap ⊢
    have hlt : fs₀.occupiedCount < slots := by omega
    obtain ⟨hwf1, hfreq1, hocc1⟩ := FreqSet.insert_spec hslots hwf₀ hlt a
    obtain ⟨hwf2, hfreq2, hocc2⟩ := ih (fs₀.insert hslots a) hwf1 (by omega)
    refine ⟨hwf2, fun k => ?_, by omega⟩
    rw [hfreq2 k, hfreq1 k, List.count_cons]
    by_cases hka : k = a
    · subst hka; simp; omega
    · have hak : a ≠ k := Ne.symm hka
      simp [hka, hak]

/-- Complete soundness of `FreqSet.build`: whenever `sample.length ≤ slots` (in Algorithm 2,
`sample.length ≤ 1024 < 4096`), linear-probing construction produces a well-formed table whose
frequencies equal `sample.count` for every key `k : UInt64`. -/
theorem FreqSet.build_spec {slots : ℕ} (hslots : 0 < slots) (sample : List UInt64)
    (hlen : sample.length ≤ slots) :
    let fs := FreqSet.build hslots sample
    fs.WellFormed hslots ∧
    (∀ k : UInt64, fs.freq k = sample.count k) ∧
    fs.occupiedCount ≤ sample.length := by
  unfold FreqSet.build
  have h := FreqSet.foldl_spec hslots sample (FreqSet.empty slots)
    (FreqSet.empty_wellFormed hslots) (by simpa using hlen)
  simpa using h

/-- For a well-formed `FreqSet`, `fs.distinctKeys` has no duplicates. -/
theorem FreqSet.distinctKeys_nodup {slots : ℕ} {hslots : 0 < slots} {fs : FreqSet slots}
    (hwf : fs.WellFormed hslots) : fs.distinctKeys.Nodup := by
  unfold FreqSet.distinctKeys
  refine List.Nodup.filterMap (fun j₁ j₂ k h1 h2 => ?_) (List.nodup_finRange slots)
  by_cases hc1 : fs.counts j₁ = 0
  · simp [hc1] at h1
  · by_cases hc2 : fs.counts j₂ = 0
    · simp [hc2] at h2
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      exact hwf.inj_occupied j₁ j₂ hc1 hc2 ((Option.some.inj h1).trans (Option.some.inj h2).symm)

/-- A key belongs to `fs.distinctKeys` iff `fs.freq k > 0`. -/
theorem FreqSet.mem_distinctKeys_iff {slots : ℕ} {fs : FreqSet slots} (k : UInt64) :
    k ∈ fs.distinctKeys ↔ 0 < fs.freq k := by
  unfold FreqSet.distinctKeys FreqSet.freq
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hc : fs.counts j = 0
    · simp [hc] at hj
    · simp only [hc, ↓reduceIte] at hj
      have hkj : fs.keys j = k := Option.some.inj hj
      have hle : (if fs.keys j = k then fs.counts j else 0) ≤
          ∑ i : Fin slots, if fs.keys i = k then fs.counts i else 0 :=
        Finset.single_le_sum (f := fun i : Fin slots => if fs.keys i = k then fs.counts i else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [hkj, ↓reduceIte] at hle
      omega
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : (∑ j : Fin slots, if fs.keys j = k then fs.counts j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hk : fs.keys j = k
      · simp only [hk, ↓reduceIte]
        by_contra hc
        have h := hnone j
        simp only [hc, ↓reduceIte, hk] at h
        exact h rfl
      · simp [hk]
    omega

/-- The length of `fs.distinctKeys` equals `fs.occupiedCount`. -/
theorem FreqSet.distinctKeys_length {slots : ℕ} {hslots : 0 < slots} {fs : FreqSet slots}
    (hwf : fs.WellFormed hslots) :
    fs.distinctKeys.length = fs.occupiedCount := by
  unfold FreqSet.occupiedCount
  rw [← List.toFinset_card_of_nodup (FreqSet.distinctKeys_nodup hwf)]
  have hbij : fs.distinctKeys.toFinset =
      (Finset.univ.filter fun j : Fin slots => fs.counts j ≠ 0).image fs.keys := by
    ext k
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold FreqSet.distinctKeys
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hc : fs.counts j = 0
      · simp [hc] at hj
      · simp only [hc, ↓reduceIte] at hj
        exact ⟨j, hc, Option.some.inj hj⟩
    · rintro ⟨j, hc, hk⟩
      exact ⟨j, by simp [hc, hk]⟩
  rw [hbij, Finset.card_image_of_injOn]
  intro j₁ hj₁ j₂ hj₂ hkeq
  exact hwf.inj_occupied j₁ j₂ (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 hkeq

/-- Total count across all slots of `FreqSet.build` equals `sample.length`. -/
theorem FreqSet.sum_counts_eq_length {slots : ℕ} (hslots : 0 < slots) (sample : List UInt64)
    (hlen : sample.length ≤ slots) :
    ∑ j : Fin slots, (FreqSet.build hslots sample).counts j = sample.length := by
  obtain ⟨hwf, hfreq, _⟩ := FreqSet.build_spec hslots sample hlen
  set fs := FreqSet.build hslots sample
  have h1 : ∑ j : Fin slots, fs.counts j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin slots => fs.counts j ≠ 0), fs.counts j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin slots => fs.counts j ≠ 0), fs.counts j =
      ∑ k ∈ sample.toFinset, sample.count k := by
    refine Finset.sum_bij (fun j _ => fs.keys j) ?_ ?_ ?_ ?_
    · intro j hj
      have hc : fs.counts j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hpos : 0 < fs.freq (fs.keys j) :=
        (FreqSet.mem_distinctKeys_iff (fs.keys j)).mp (by
          unfold FreqSet.distinctKeys
          exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hc]⟩)
      rw [hfreq] at hpos
      exact List.mem_toFinset.mpr (List.count_pos_iff.mp hpos)
    · intro j₁ hj₁ j₂ hj₂ hkeq
      exact hwf.inj_occupied j₁ j₂ (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 hkeq
    · intro k hk
      have hpos : 0 < fs.freq k := by
        rw [hfreq]
        exact List.count_pos_iff.mpr (List.mem_toFinset.mp hk)
      have hmem := (FreqSet.mem_distinctKeys_iff k).mpr hpos
      unfold FreqSet.distinctKeys at hmem
      rcases List.mem_filterMap.mp hmem with ⟨j, _, hj⟩
      by_cases hc : fs.counts j = 0
      · simp [hc] at hj
      · simp only [hc, ↓reduceIte] at hj
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩, Option.some.inj hj⟩
    · intro j hj
      have hc : fs.counts j ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [← hfreq (fs.keys j)]
      unfold FreqSet.freq
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        by_cases hk : fs.keys i = fs.keys j
        · simp only [hk, ↓reduceIte]
          by_contra hci
          exact hij (hwf.inj_occupied i j hci hc hk)
        · simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
  rw [h1, h2, List.sum_toFinset_count_eq_length]

/-- Frequency-spectrum inequalities: $f_1 + f_2 \le u$ and
$f_1 + 2 f_2 \le \sum_j \mathrm{counts}[j]$. -/
theorem FreqSet.spectrum_bounds {slots : ℕ} (fs : FreqSet slots) :
    fs.singletonCount + fs.doubletonCount ≤ fs.occupiedCount ∧
    fs.singletonCount + 2 * fs.doubletonCount ≤ ∑ j : Fin slots, fs.counts j := by
  let s1 := Finset.univ.filter fun j : Fin slots => fs.counts j = 1
  let s2 := Finset.univ.filter fun j : Fin slots => fs.counts j = 2
  let socc := Finset.univ.filter fun j : Fin slots => fs.counts j ≠ 0
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : fs.counts j = 1 := (Finset.mem_filter.mp hj1).2
    have h2 : fs.counts j = 2 := (Finset.mem_filter.mp hj2).2
    omega
  have hsub : s1 ∪ s2 ⊆ socc := by
    intro j hj
    rcases Finset.mem_union.mp hj with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        have := (Finset.mem_filter.mp h1).2; omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        have := (Finset.mem_filter.mp h2).2; omega⟩
  constructor
  · change s1.card + s2.card ≤ socc.card
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  · change s1.card + 2 * s2.card ≤ ∑ j : Fin slots, fs.counts j
    have hsum1 : ∑ j ∈ s1, fs.counts j = s1.card := by
      have : ∀ j ∈ s1, fs.counts j = 1 := fun j hj => (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum2 : ∑ j ∈ s2, fs.counts j = 2 * s2.card := by
      have : ∀ j ∈ s2, fs.counts j = 2 := fun j hj => (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    calc
      s1.card + 2 * s2.card = (∑ j ∈ s1, fs.counts j) + ∑ j ∈ s2, fs.counts j := by
        rw [hsum1, hsum2]
      _ = ∑ j ∈ s1 ∪ s2, fs.counts j := (Finset.sum_union hdisj).symm
      _ ≤ ∑ j : Fin slots, fs.counts j :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-! ### Smoothed Chao1 estimator and Algorithm 2 (`\label{eq:chao1}`, `\label{alg:chao1}`) -/

/-- Real-valued smoothed Chao1 estimator $\hat{K}_{\mathrm{Chao1}} = u + f_1^2 / (2(f_2 + 1))$
(`\label{eq:chao1}`, `main.tex:141, 287`). -/
@[expose] noncomputable def chao1SmoothedReal (u f1 f2 : ℕ) : ℝ :=
  (u : ℝ) + (f1 : ℝ) ^ 2 / (2 * ((f2 : ℝ) + 1))

/-- Definitional equation for `chao1SmoothedReal`. -/
theorem chao1SmoothedReal_eq (u f1 f2 : ℕ) :
    chao1SmoothedReal u f1 f2 = (u : ℝ) + (f1 : ℝ) ^ 2 / (2 * ((f2 : ℝ) + 1)) := rfl

/-- Canonical bias-corrected Chao1 estimator $u + f_1(f_1 - 1) / (2(f_2 + 1))$
(`main.tex:139`). -/
@[expose] noncomputable def chao1BiasCorrectedReal (u f1 f2 : ℕ) : ℝ :=
  (u : ℝ) + (f1 : ℝ) * ((f1 : ℝ) - 1) / (2 * ((f2 : ℝ) + 1))

/-- Definitional equation for `chao1BiasCorrectedReal`. -/
theorem chao1BiasCorrectedReal_eq (u f1 f2 : ℕ) :
    chao1BiasCorrectedReal u f1 f2 = (u : ℝ) + (f1 : ℝ) * ((f1 : ℝ) - 1) / (2 * ((f2 : ℝ) + 1)) :=
  rfl

/-- Exact discrepancy between the smoothed and canonical bias-corrected Chao1 formulas
(`main.tex:143`): $\hat{K}_{\mathrm{smoothed}} - \hat{K}_{\mathrm{bias\text{-}corr}} =
f_1 / (2(f_2 + 1)) \le f_1 / 2$. -/
theorem chao1_smoothed_sub_biasCorrected (u f1 f2 : ℕ) :
    chao1SmoothedReal u f1 f2 - chao1BiasCorrectedReal u f1 f2 =
      (f1 : ℝ) / (2 * ((f2 : ℝ) + 1)) ∧
    chao1SmoothedReal u f1 f2 - chao1BiasCorrectedReal u f1 f2 ≤ (f1 : ℝ) / 2 := by
  unfold chao1SmoothedReal chao1BiasCorrectedReal
  have hden : (0 : ℝ) < 2 * ((f2 : ℝ) + 1) := by positivity
  have heq :
      ((u : ℝ) + (f1 : ℝ) ^ 2 / (2 * ((f2 : ℝ) + 1))) -
        ((u : ℝ) + (f1 : ℝ) * ((f1 : ℝ) - 1) / (2 * ((f2 : ℝ) + 1))) =
        (f1 : ℝ) / (2 * ((f2 : ℝ) + 1)) := by
    field_simp [ne_of_gt hden]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hle : (2 : ℝ) ≤ 2 * ((f2 : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (f2 : ℝ) := Nat.cast_nonneg f2
    linarith
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg f1) (by norm_num) hle

/-- Integer smoothed Chao1 estimate $u + \lfloor f_1^2 / (2(f_2 + 1)) \rfloor$ used by the
integer dispatcher (`\label{alg:chao1}`, line 13, `main.tex:280`). -/
@[expose] def chao1SmoothedNat (u f1 f2 : ℕ) : ℕ :=
  u + f1 ^ 2 / (2 * (f2 + 1))

/-- Definitional equation for `chao1SmoothedNat`. -/
theorem chao1SmoothedNat_eq (u f1 f2 : ℕ) :
    chao1SmoothedNat u f1 f2 = u + f1 ^ 2 / (2 * (f2 + 1)) := rfl

/-- Output of Algorithm 2 (`\label{alg:chao1}`): estimated cardinality $\hat{K}$, sample spectrum
$(u, f_1, f_2)$, and the list of distinct sampled keys (used by `TinyCount`). -/
@[ext]
structure Chao1Result where
  /-- Estimated cardinality $\hat{K}$. -/
  kHat : ℕ
  /-- Distinct count $u$ seen in the sample. -/
  u : ℕ
  /-- Singleton count $f_1$ in the sample. -/
  f1 : ℕ
  /-- Doubleton count $f_2$ in the sample. -/
  f2 : ℕ
  /-- Distinct keys observed in the sample (extracted from `FreqSet`). -/
  sampleKeys : List UInt64

/-- Algorithm 2 (`\label{alg:chao1}`, `main.tex:264-283`): strided sampling ($s = 1024$) into a
4096-slot linear-probing `FreqSet`, extracting $(u, f_1, f_2)$ and returning $N$ on saturation
($u = s$) or $u + \lfloor f_1^2 / (2(f_2 + 1)) \rfloor$ otherwise. -/
def chao1Estimate (xs : List UInt64) : Chao1Result :=
  let sample := stridedSample xs chao1SampleSize
  let fs := FreqSet.build (slots := freqSetSlots) (by decide) sample
  let u := fs.occupiedCount
  let f1 := fs.singletonCount
  let f2 := fs.doubletonCount
  let kHat := if u = chao1SampleSize then xs.length else chao1SmoothedNat u f1 f2
  { kHat, u, f1, f2, sampleKeys := fs.distinctKeys }

/-- The distinct sampled keys extracted by `chao1Estimate` have no duplicates. -/
theorem chao1Estimate_sampleKeys_nodup (xs : List UInt64) :
    (chao1Estimate xs).sampleKeys.Nodup := by
  unfold chao1Estimate
  dsimp only
  have hlen : (stridedSample xs chao1SampleSize).length ≤ freqSetSlots :=
    (stridedSample_length_le xs chao1SampleSize).trans (by decide)
  exact FreqSet.distinctKeys_nodup (FreqSet.build_spec (by decide) _ hlen).1

/-- The number of distinct sampled keys equals `u`. -/
theorem chao1Estimate_sampleKeys_length (xs : List UInt64) :
    (chao1Estimate xs).sampleKeys.length = (chao1Estimate xs).u := by
  unfold chao1Estimate
  dsimp only
  have hlen : (stridedSample xs chao1SampleSize).length ≤ freqSetSlots :=
    (stridedSample_length_le xs chao1SampleSize).trans (by decide)
  exact FreqSet.distinctKeys_length (FreqSet.build_spec (by decide) _ hlen).1

/-- The observed sample cardinality $u$ never exceeds the true array cardinality $K$. -/
theorem chao1Estimate_u_le_cardinality (xs : List UInt64) :
    (chao1Estimate xs).u ≤ cardinality xs := by
  rw [← chao1Estimate_sampleKeys_length,
    ← cardinality_eq_length_of_nodup (chao1Estimate_sampleKeys_nodup xs)]
  refine cardinality_le_of_subset fun k hk => ?_
  unfold chao1Estimate at hk
  dsimp only at hk
  have hlen : (stridedSample xs chao1SampleSize).length ≤ freqSetSlots :=
    (stridedSample_length_le xs chao1SampleSize).trans (by decide)
  obtain ⟨_, hfreq, _⟩ := FreqSet.build_spec (slots := freqSetSlots) (by decide)
    (stridedSample xs chao1SampleSize) hlen
  have hpos : 0 < (FreqSet.build (slots := freqSetSlots) (by decide)
      (stridedSample xs chao1SampleSize)).freq k :=
    (FreqSet.mem_distinctKeys_iff k).mp hk
  rw [hfreq] at hpos
  exact mem_of_mem_stridedSample (List.count_pos_iff.mp hpos)

/-- Whenever $N \ge 1024$ (in particular for all inputs reaching Chao1 in Algorithm 3, where
$N \ge 2048$), the Chao1 estimate satisfies $u \le \hat{K}$. -/
theorem chao1Estimate_u_le_kHat {xs : List UInt64} (hN : chao1SampleSize ≤ xs.length) :
    (chao1Estimate xs).u ≤ (chao1Estimate xs).kHat := by
  unfold chao1Estimate
  dsimp only
  split_ifs with hsat
  · omega
  · exact Nat.le_add_right _ _

/-- Saturation property (Algorithm 2 lines 10–11, `main.tex:277-279, 290`): when $u = 1024$,
$\hat{K} = N$, and for $N \ge 2048$ this forces $\hat{K} \cdot 2 > N$ (high-entropy fallback). -/
theorem chao1Estimate_saturated_fallback {xs : List UInt64} (hN : 2048 ≤ xs.length)
    (hsat : (chao1Estimate xs).u = chao1SampleSize) :
    (chao1Estimate xs).kHat = xs.length ∧ (chao1Estimate xs).kHat * 2 > xs.length := by
  have hk : (chao1Estimate xs).kHat = xs.length := by
    unfold chao1Estimate at hsat ⊢
    dsimp only at hsat ⊢
    simp only [hsat, ↓reduceIte]
  exact ⟨hk, by omega⟩

/-- Exact characterization of `u`: `(chao1Estimate xs).u` equals the distinct-value cardinality
of the strided sample. -/
theorem chao1Estimate_u_eq_cardinality_sample (xs : List UInt64) :
    (chao1Estimate xs).u = cardinality (stridedSample xs chao1SampleSize) := by
  rw [← chao1Estimate_sampleKeys_length,
    ← cardinality_eq_length_of_nodup (chao1Estimate_sampleKeys_nodup xs)]
  refine cardinality_eq_of_mem_iff fun k => ?_
  unfold chao1Estimate
  dsimp only
  have hlen : (stridedSample xs chao1SampleSize).length ≤ freqSetSlots :=
    (stridedSample_length_le xs chao1SampleSize).trans (by decide)
  obtain ⟨_, hfreq, _⟩ := FreqSet.build_spec (slots := freqSetSlots) (by decide)
    (stridedSample xs chao1SampleSize) hlen
  rw [FreqSet.mem_distinctKeys_iff, hfreq, List.count_pos_iff]

/-- If no value occurs exactly once in the strided sample, then `f1 = 0`. -/
theorem chao1Estimate_f1_eq_zero_of_count_ne_one {xs : List UInt64}
    (h : ∀ x : UInt64, (stridedSample xs chao1SampleSize).count x ≠ 1) :
    (chao1Estimate xs).f1 = 0 := by
  unfold chao1Estimate FreqSet.singletonCount
  dsimp only
  have hlen : (stridedSample xs chao1SampleSize).length ≤ freqSetSlots :=
    (stridedSample_length_le xs chao1SampleSize).trans (by decide)
  obtain ⟨hwf, hfreq, _⟩ := FreqSet.build_spec (slots := freqSetSlots) (by decide)
    (stridedSample xs chao1SampleSize) hlen
  set fs := FreqSet.build (slots := freqSetSlots) (by decide) (stridedSample xs chao1SampleSize)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hc1
  have hfreq_eq : fs.freq (fs.keys j) = fs.counts j := by
    unfold FreqSet.freq
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      by_cases hk : fs.keys i = fs.keys j
      · simp only [hk, ↓reduceIte]
        by_contra hci
        exact hij (hwf.inj_occupied i j hci (by omega) hk)
      · simp [hk]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [hfreq, hc1] at hfreq_eq
  exact h (fs.keys j) hfreq_eq

/-- When the sample does not saturate ($u \ne 1024$), `kHat` equals the smoothed Chao1 formula
$u + \lfloor f_1^2 / (2(f_2 + 1)) \rfloor$. -/
theorem chao1Estimate_kHat_of_ne_sat {xs : List UInt64}
    (hnsat : (chao1Estimate xs).u ≠ chao1SampleSize) :
    (chao1Estimate xs).kHat =
      (chao1Estimate xs).u + (chao1Estimate xs).f1 ^ 2 / (2 * ((chao1Estimate xs).f2 + 1)) := by
  unfold chao1Estimate at hnsat ⊢
  dsimp only at hnsat ⊢
  simp only [hnsat, ↓reduceIte, chao1SmoothedNat]

/-- Sample frequency-spectrum invariants for `chao1Estimate`:
$f_1 + f_2 \le u$ and $f_1 + 2 f_2 \le \min(N, 1024)$. -/
theorem chao1Estimate_spectrum_bounds (xs : List UInt64) :
    (chao1Estimate xs).f1 + (chao1Estimate xs).f2 ≤ (chao1Estimate xs).u ∧
    (chao1Estimate xs).f1 + 2 * (chao1Estimate xs).f2 ≤ min xs.length chao1SampleSize := by
  unfold chao1Estimate
  dsimp only
  have hlen : (stridedSample xs chao1SampleSize).length ≤ freqSetSlots :=
    (stridedSample_length_le xs chao1SampleSize).trans (by decide)
  obtain ⟨h1, h2⟩ := FreqSet.spectrum_bounds
    (FreqSet.build (slots := freqSetSlots) (by decide) (stridedSample xs chao1SampleSize))
  rw [FreqSet.sum_counts_eq_length (by decide) _ hlen,
    stridedSample_length xs (by decide)] at h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2605_25040
