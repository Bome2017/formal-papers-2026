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

public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Problem Setting for CAFS (arXiv:2605.25040, Section 3)

This module formalizes Section 3 (`\label{sec:problem}`) of Vasiliy S. Shlyk,
"CAFS: A Cache-Aware Frequency Sort for Low-Cardinality Integer Data on x86-64"
(`arXiv:2605.25040`).

## Main definitions

* `Papers.arxiv_2605_25040.cardinality`: number of distinct values $K = |\{x_i\}|$ in an input
  list (`sec:problem`).
* `Papers.arxiv_2605_25040.IsSortedPerm`: permutation-based sorting specification of Section 3.1.
* `Papers.arxiv_2605_25040.uniformKeyEntropy`: Shannon entropy $H = \log_2 K$ of a uniform
  distribution over a finite palette of cardinality $K$, via `Cslib.Probability.PMF.entropy`.
* `Papers.arxiv_2605_25040.unusedBitGap`: unused 64-bit information capacity $\Delta = 64 - H$.
* `Papers.arxiv_2605_25040.entropyBin`: entropy bin index $H_{\mathrm{bin}} = \lfloor \log_2 K
  \rfloor$ (`\label{eq:hbin}`).
* `Papers.arxiv_2605_25040.speedup`: speedup ratio $t_X / t_{\mathrm{CAFS}}$
  (`\label{eq:speedup}`).

## Main results

* `Papers.arxiv_2605_25040.exists_sortedPerm_of_perm_pairwise`: equivalence between the
  list-permutation sorting specification and the Section 3.1 index-permutation specification.
* `Papers.arxiv_2605_25040.uniformKeyEntropy_eq_logb`: $H = \log_2 K$ for a uniform palette.
* `Papers.arxiv_2605_25040.unusedBitGap_nonneg`: $\Delta \ge 0$ for all $1 \le K \le 2^{64}$.
* `Papers.arxiv_2605_25040.comparisonSort_lowerBound`: $\lceil \log_2(N!) \rceil$ comparison
  lower bound on unbounded integer keys (recalled from `Cslib.Query.IsSort.lowerBound_infinite`).
* `Papers.arxiv_2605_25040.entropyBin_eq_iff`: exact interval characterization
  $H_{\mathrm{bin}}(K) = b \iff 2^b \le K < 2^{b+1}$ for $K \ge 1$.
* `Papers.arxiv_2605_25040.entropyBin_pow23_counterexample`: clarifies the off-by-one prose
  remark at `main.tex:175` showing that $[2^{23}, 2^{24})$ maps to bin $23$ rather than bin $24$.
-/

public section

namespace Papers.arxiv_2605_25040

/-- Cardinality $K = |\{x_i : 1 \le i \le N\}|$ of distinct elements in an input list
(Section 3.1, `main.tex:153`). -/
def cardinality {α : Type*} [DecidableEq α] (xs : List α) : ℕ :=
  xs.toFinset.card

/-- Cardinality is at most the array length: $K \le N$. -/
theorem cardinality_le_length {α : Type*} [DecidableEq α] (xs : List α) :
    cardinality xs ≤ xs.length := by
  simpa [cardinality] using List.toFinset_card_le xs

/-- The empty list has cardinality zero. -/
@[simp]
theorem cardinality_nil {α : Type*} [DecidableEq α] : cardinality ([] : List α) = 0 := by
  simp [cardinality]

/-- A list has cardinality zero if and only if it is empty. -/
theorem cardinality_eq_zero_iff {α : Type*} [DecidableEq α] (xs : List α) :
    cardinality xs = 0 ↔ xs = [] := by
  simp [cardinality]

/-- Every non-empty list has positive cardinality ($1 \le K$). -/
theorem one_le_cardinality_of_ne_nil {α : Type*} [DecidableEq α] {xs : List α} (h : xs ≠ []) :
    1 ≤ cardinality xs := by
  have hne : cardinality xs ≠ 0 := mt (cardinality_eq_zero_iff xs).mp h
  omega

/-- Permuting a list preserves its distinct-value cardinality. -/
theorem cardinality_eq_of_perm {α : Type*} [DecidableEq α] {xs ys : List α} (h : xs.Perm ys) :
    cardinality xs = cardinality ys := by
  simp [cardinality, List.toFinset_eq_of_perm xs ys h]

/-- If every element of `xs` appears in `ys`, then `cardinality xs ≤ cardinality ys`. -/
theorem cardinality_le_of_subset {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : ∀ x ∈ xs, x ∈ ys) : cardinality xs ≤ cardinality ys := by
  unfold cardinality
  refine Finset.card_le_card fun x hx => ?_
  rw [List.mem_toFinset] at hx ⊢
  exact h x hx

/-- A duplicate-free list has cardinality equal to its length. -/
theorem cardinality_eq_length_of_nodup {α : Type*} [DecidableEq α] {xs : List α} (h : xs.Nodup) :
    cardinality xs = xs.length := by
  simpa [cardinality] using List.toFinset_card_of_nodup h

/-- Two lists with the exact same membership have equal distinct-value cardinality. -/
theorem cardinality_eq_of_mem_iff {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : cardinality xs = cardinality ys :=
  le_antisymm (cardinality_le_of_subset fun x hx => (h x).mp hx)
    (cardinality_le_of_subset fun x hx => (h x).mpr hx)

/-- Section 3.1 sorting specification (`main.tex:153`): a permutation `π` of `Fin n` sorts an
indexed array `x : Fin n → α` if `x (π i) ≤ x (π j)` whenever `i ≤ j`. -/
@[expose] def IsSortedPerm {α : Type*} [LE α] {n : ℕ} (x : Fin n → α)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j → x (π i) ≤ x (π j)

/-- Definitional characterization of `IsSortedPerm`. -/
theorem isSortedPerm_iff {α : Type*} [LE α] {n : ℕ} (x : Fin n → α)
    (π : Equiv.Perm (Fin n)) :
    IsSortedPerm x π ↔ ∀ i j : Fin n, i ≤ j → x (π i) ≤ x (π j) :=
  Iff.rfl

/-- Any sorted list permutation `ys` of `xs` induces an index permutation `π : Equiv.Perm (Fin N)`
satisfying the Section 3.1 sorting specification `x (π i) ≤ x (π j)` for `i ≤ j`, with
`ys[i] = xs[π i]`. -/
theorem exists_sortedPerm_of_perm_pairwise {α : Type*} [LinearOrder α] {xs ys : List α}
    (hsorted : ys.Pairwise (· ≤ ·)) (hperm : ys.Perm xs) :
    ∃ π : Equiv.Perm (Fin xs.length),
      IsSortedPerm (fun i => xs.get i) π ∧
        ∀ i : Fin ys.length, ys.get i = xs.get (π (i.cast hperm.length_eq)) := by
  let x : Fin xs.length → α := fun i => xs.get i
  let π : Equiv.Perm (Fin xs.length) := Tuple.sort x
  have hmono : Monotone (x ∘ π) := Tuple.monotone_sort x
  refine ⟨π, fun i j hij => hmono hij, ?_⟩
  have hlist_sorted : (List.ofFn (x ∘ π)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact hmono (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  have hlist_perm : (List.ofFn (x ∘ π)).Perm xs := by
    have h1 : (List.ofFn (x ∘ π)).Perm (List.ofFn x) := by
      have hmap : List.ofFn (x ∘ π) = (List.finRange xs.length).map (x ∘ π) :=
        List.ofFn_eq_map
      have hmap2 : List.ofFn x = (List.finRange xs.length).map x := List.ofFn_eq_map
      rw [hmap, hmap2, ← List.map_map]
      exact (Equiv.Perm.map_finRange_perm π).map x
    have h2 : List.ofFn x = xs := List.ofFn_get xs
    simpa [h2] using h1
  have heq : ys = List.ofFn (x ∘ π) :=
    (hperm.trans hlist_perm.symm).eq_of_pairwise' hsorted hlist_sorted
  intro i
  have hi : i.val < (List.ofFn (x ∘ π)).length := by
    simpa [List.length_ofFn] using i.isLt.trans_eq hperm.length_eq
  calc
    ys.get i = ys[i.val] := rfl
    _ = (List.ofFn (x ∘ π))[i.val]'hi := by simp [heq]
    _ = x (π (i.cast hperm.length_eq)) := by
      simp [List.getElem_ofFn, Fin.cast]

/-- Specialization of `exists_sortedPerm_of_perm_pairwise` to `UInt64` arrays (Section 3.1,
`main.tex:153`). -/
theorem exists_sortedPerm_uint64 {xs ys : List UInt64}
    (hsorted : ys.Pairwise (· ≤ ·)) (hperm : ys.Perm xs) :
    ∃ π : Equiv.Perm (Fin xs.length),
      IsSortedPerm (fun i => xs.get i) π ∧
        ∀ i : Fin ys.length, ys.get i = xs.get (π (i.cast hperm.length_eq)) := by
  have hsorted' : (ys.map UInt64.toNat).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hsorted.imp fun h => UInt64.le_iff_toNat_le.mp h)
  have hperm' : (ys.map UInt64.toNat).Perm (xs.map UInt64.toNat) := hperm.map UInt64.toNat
  obtain ⟨π₀, hmono₀, hget₀⟩ := exists_sortedPerm_of_perm_pairwise hsorted' hperm'
  let e : Fin xs.length ≃ Fin (xs.map UInt64.toNat).length :=
    finCongr (List.length_map UInt64.toNat).symm
  let π : Equiv.Perm (Fin xs.length) := (e.trans π₀).trans e.symm
  refine ⟨π, fun i j hij => ?_, fun i => ?_⟩
  · rw [UInt64.le_iff_toNat_le]
    have hle := hmono₀ (e i) (e j) (by simpa [e] using hij)
    simpa [π, e, List.get_eq_getElem] using hle
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (ys.get i).toNat = (xs.get (π (i.cast hperm.length_eq))).toNat
    have hi := hget₀ (i.cast (List.length_map UInt64.toNat).symm)
    simpa [π, e, List.get_eq_getElem] using hi

/-- Shannon entropy (in bits) of a uniform distribution over a finite key palette of size `K`
(Section 3.2, `main.tex:157`), defined via `Cslib.Probability.PMF.entropy`. -/
noncomputable def uniformKeyEntropy (K : ℕ) [NeZero K] : ℝ :=
  Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype (Fin K))

/-- For any positive cardinality `K`, the uniform key entropy equals $\log_2 K$ bits
(`main.tex:157`). -/
theorem uniformKeyEntropy_eq_logb (K : ℕ) [NeZero K] :
    uniformKeyEntropy K = Real.logb 2 K := by
  simp [uniformKeyEntropy]

/-- Uniform key entropy is nonnegative. -/
theorem uniformKeyEntropy_nonneg (K : ℕ) [NeZero K] :
    0 ≤ uniformKeyEntropy K :=
  Cslib.Probability.PMF.entropy_nonneg _

/-- Unused information capacity $\Delta = 64 - \log_2 K$ bits per 64-bit unsigned integer key
(Section 3.2, `main.tex:157`). -/
@[expose] noncomputable def unusedBitGap (K : ℕ) : ℝ :=
  64 - Real.logb 2 K

/-- Definitional equation for `unusedBitGap`. -/
theorem unusedBitGap_eq (K : ℕ) : unusedBitGap K = 64 - Real.logb 2 K := rfl

/-- For any 64-bit key palette ($1 \le K \le 2^{64}$), the unused bit gap $\Delta = 64 - H$
is nonnegative (`main.tex:157`). -/
theorem unusedBitGap_nonneg {K : ℕ} (h1 : 1 ≤ K) (h2 : K ≤ 2 ^ 64) :
    0 ≤ unusedBitGap K := by
  unfold unusedBitGap
  have hKpos : (0 : ℝ) < K := by positivity
  have hle : (K : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast h2
  have hlog : Real.logb 2 K ≤ 64 := by
    calc
      Real.logb 2 K ≤ Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) hKpos hle
      _ = 64 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        norm_num
  linarith

/-- Increasing key cardinality strictly decreases the unused bit gap $\Delta$. -/
theorem unusedBitGap_strictAnti {K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (hlt : K₁ < K₂) :
    unusedBitGap K₂ < unusedBitGap K₁ := by
  unfold unusedBitGap
  have hK1 : (0 : ℝ) < K₁ := by positivity
  have hKlt : (K₁ : ℝ) < K₂ := by exact_mod_cast hlt
  have hlog : Real.logb 2 K₁ < Real.logb 2 K₂ :=
    Real.logb_lt_logb (by norm_num) hK1 hKlt
  linarith

/-- Information-theoretic comparison-sort lower bound (Sections 1, 2.1, 3.2, `main.tex:82,102,157`):
any comparison-based sorting algorithm over $\mathbb{Z}_{\ge 0}$ pays at least
$\lceil \log_2(N!) \rceil$ comparisons in the worst case, recalled directly from
`Cslib.Query.IsSort.lowerBound_infinite`. -/
theorem comparisonSort_lowerBound {sort : List ℕ → Cslib.FreeM (Cslib.Query.LEQuery ℕ) (List ℕ)}
    (hs : Cslib.Query.IsSort sort) :
    Cslib.Query.LowerBound sort List.length (fun n => Nat.clog 2 (Nat.factorial n)) :=
  hs.lowerBound_infinite

/-- Entropy bin index $H_{\mathrm{bin}}(K) = \lfloor \log_2 K \rfloor$
(Section 3.4, `\label{eq:hbin}`, `main.tex:172`). -/
def entropyBin (K : ℕ) : ℕ :=
  Nat.log 2 K

/-- Exact interval characterization of entropy bins: for $K \ge 1$,
$H_{\mathrm{bin}}(K) = b \iff 2^b \le K < 2^{b+1}$. -/
theorem entropyBin_eq_iff {K b : ℕ} (hK : 1 ≤ K) :
    entropyBin K = b ↔ 2 ^ b ≤ K ∧ K < 2 ^ (b + 1) := by
  unfold entropyBin
  constructor
  · intro h
    subst h
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) K⟩
  · rintro ⟨hle, hlt⟩
    have h1 : b ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by omega) hle
    have h2 : Nat.log 2 K < b + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- Entropy bin index is monotone in $K$. -/
@[gcongr]
theorem entropyBin_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) : entropyBin K₁ ≤ entropyBin K₂ :=
  Nat.log_mono_right h

/-- Formalization note for `main.tex:175`: every cardinality $K \in [2^{23}, 2^{24})$ belongs to
entropy bin $23$ (whereas bin $24$ covers $[2^{24}, 2^{25})$). -/
theorem entropyBin_of_pow23_interval {K : ℕ} (hlo : 2 ^ 23 ≤ K) (hhi : K < 2 ^ 24) :
    entropyBin K = 23 :=
  (entropyBin_eq_iff (by omega)).mpr ⟨hlo, hhi⟩

/-- Concrete witness refuting the prose boundary remark "`bin 24 for [2^23, 2^24)`" at
`main.tex:175`: $K = 2^{23}$ satisfies $2^{23} \le K < 2^{24}$ and
$H_{\mathrm{bin}}(K) = 23 \ne 24$. -/
theorem entropyBin_pow23_counterexample :
    2 ^ 23 ≤ (2 ^ 23 : ℕ) ∧ (2 ^ 23 : ℕ) < 2 ^ 24 ∧ entropyBin (2 ^ 23) ≠ 24 := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  rw [entropyBin_of_pow23_interval le_rfl (by norm_num)]
  omega

/-- Speedup of CAFS over a baseline $X$ at a benchmark point (`\label{eq:speedup}`,
`main.tex:181`): $\mathrm{speedup}_X = t_X / t_{\mathrm{CAFS}}$. -/
@[expose] noncomputable def speedup (tBaseline tCafs : ℝ) : ℝ :=
  tBaseline / tCafs

/-- Definitional equation for `speedup`. -/
theorem speedup_eq (tBaseline tCafs : ℝ) : speedup tBaseline tCafs = tBaseline / tCafs := rfl

/-- For positive CAFS runtime, $\mathrm{speedup} > 1$ holds if and only if CAFS is strictly faster
than the baseline (`main.tex:184`). -/
theorem one_lt_speedup_iff {tBaseline tCafs : ℝ} (hpos : 0 < tCafs) :
    1 < speedup tBaseline tCafs ↔ tCafs < tBaseline := by
  unfold speedup
  rw [one_lt_div hpos]

end Papers.arxiv_2605_25040
