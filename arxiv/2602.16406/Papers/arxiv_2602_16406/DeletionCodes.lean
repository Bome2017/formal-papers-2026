module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.VandermondeSchur

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Composite-Deletion Correcting Codes

Formalization of Section 5.1 of *Bounds and Constructions of Codes for Ordered Composite DNA
Sequences* (`arXiv:2602.16406v1`):
1. **Binary VT single-deletion recovery modulo `N > n`** (`Lemma 5.1`): uniqueness
   `vt_single_deletion_unique_mod` and computable decoder `vtDecodeMod`.
2. **Binary `1`-CDCC** (`Theorem 5.1`): code `codeOneCDCC`, proof of `IsTotalDelCDCC 1` and
   `IsTChannelDelCDCC (fun _ ↦ 1)`, and pigeonhole redundancy bound `≤ log_{k+1}(n + 1)`.
3. **Systematic encoder and decoder for `C_1^D`** (`Algorithm 1` and `Proposition 5.1`):
   `encOneCDCC`, `decOneCDCC`, systematicity, membership in `codeOneCDCC`, recovery under one
   deletion, and exact redundancy `⌈log_{k+1}(n + 1)⌉`.
4. **Binary `t-(1,...,1)`-CDCC** (`Theorem 5.2`): code `codeTwoT1CDCC` modulo prime
   `p > max{k - 1, n}`, Vandermonde inversion over `ZMod p` for `IsTChannelDelCDCC`, and
   pigeonhole redundancy bound `≤ t * log_{k+1}(p)`.

## Main declarations

* `finVT`, `zeroLetter`, `oneLetter`, `listToFinSeq`, `expanSeq`, `expanDecode`,
  `natCeil_logb_eq_clog`, `exists_codeRedundancy_le_of_partition`,
  `vandermonde_eq_of_first_powers`, `vandermonde_eq_of_subvan`: shared VT, marker-letter,
  sublist, radix-expansion, pigeonhole, and Vandermonde linear-system infrastructure.
* `vt_single_deletion_unique_mod`, `insertAt`, `vtDecodeMod`, `vtDecodeMod_eq`: Lemma 5.1.
* `codeOneCDCC`, `isTotalDelCDCC_codeOneCDCC`, `isTChannelDelCDCC_codeOneCDCC`,
  `exists_codeOneCDCC_redundancy_le`: Theorem 5.1.
* `oneCDCCRedundancyLen`, `oneCDCCParityPos`, `oneCDCCInfoPos`, `encOneCDCC`,
  `encOneCDCC_mem_codeOneCDCC`, `encOneCDCC_infoPos`, `encOneCDCC_injective`, `decOneCDCC`,
  `decOneCDCC_encOneCDCC`, `codeRedundancy_image_encOneCDCC`: Algorithm 1 and Proposition 5.1.
* `codeTwoT1CDCC`, `isTChannelDelCDCC_codeTwoT1CDCC`, `exists_codeTwoT1CDCC_redundancy_le`:
  Theorem 5.2.

## Source correspondence

* `main.tex`, Section 5.1 (`\label{lem_vtcode}`,
  `\label{thm_1cdcc}`, `\label{alg_1cdcc}`, `\label{thm_t1cdcc}`, lines 877–973).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Shared VT syndrome, sublist bridges, radix expansion, Vandermonde, and pigeonhole -/

section SharedHelpers

/-- The first-order Varshamov–Tenengolts weight $\mathrm{vt}(\mathbf{x}) = \sum_{i=0}^{n-1}
(i + 1) x_i$ for a sequence `x : Fin n → Fin q`. -/
def finVT {q n : ℕ} (x : Fin n → Fin q) : ℕ :=
  ∑ i : Fin n, (i.val + 1) * (x i).val

theorem finVT_def {q n : ℕ} (x : Fin n → Fin q) :
    finVT x = ∑ i : Fin n, (i.val + 1) * (x i).val :=
  rfl

/-- All-zeros ordered composite letter $[0, \dots, 0]^\top \in \Phi_{q,k}$. -/
def zeroLetter (q k : ℕ) (hq : 1 ≤ q) : OrderedLetter q k where
  vec := fun _ ↦ ⟨0, hq⟩
  mono := fun _ _ _ ↦ le_rfl

@[simp]
theorem zeroLetter_vec {q k : ℕ} (hq : 1 ≤ q) (i : Fin k) :
    (zeroLetter q k hq).vec i = ⟨0, hq⟩ :=
  rfl

/-- All-ones ordered composite letter $[1, \dots, 1]^\top \in \Phi_{q,k}$ for $q \ge 2$. -/
def oneLetter (q k : ℕ) (hq : 2 ≤ q) : OrderedLetter q k where
  vec := fun _ ↦ ⟨1, by omega⟩
  mono := fun _ _ _ ↦ le_rfl

@[simp]
theorem oneLetter_vec {q k : ℕ} (hq : 2 ≤ q) (i : Fin k) :
    (oneLetter q k hq).vec i = ⟨1, by omega⟩ :=
  rfl

/-- Convert a list `y : List α` of known length `m` into a function `Fin m → α`. -/
def listToFinSeq {α : Type*} {m : ℕ} (y : List α) (hy : y.length = m) : Fin m → α :=
  fun i ↦ y[i.val]'(by omega)

@[simp]
theorem listOfFn_listToFinSeq {α : Type*} {m : ℕ} (y : List α) (hy : y.length = m) :
    List.ofFn (listToFinSeq y hy) = y := by
  refine List.ext_getElem (by simp [hy]) fun i hi1 hi2 ↦ ?_
  simp [listToFinSeq]

/-- A length-`(n - 1)` sublist of `List.ofFn x` arises from deleting one coordinate of `x`. -/
theorem sublist_ofFn_length_sub_one {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → α} {y : List α} (hsub : List.Sublist y (List.ofFn x))
    (hlen : y.length = n - 1) :
    ∃ d : Fin n, y = List.ofFn (TauCeti.deleteAt x d) := by
  have hseq : IsSubseqOf x (listToFinSeq y hlen) := by
    rw [isSubseqOf_iff_sublist, listOfFn_listToFinSeq]
    exact hsub
  obtain ⟨d, hd⟩ := (isSubseqOf_one_iff_deleteAt hn x (listToFinSeq y hlen)).mp hseq
  exact ⟨d, by rw [← hd, listOfFn_listToFinSeq]⟩

/-- Equality of `List.ofFn` implies pointwise equality of `Fin n → α`. -/
theorem eq_of_listOfFn_eq {α : Type*} {n : ℕ} {x y : Fin n → α}
    (h : List.ofFn x = List.ofFn y) : x = y := by
  ext i
  simpa using congrArg (fun l : List α ↦ l[i.val]?) h

/-- Rows with no deletions agree across two codewords sharing a channel output `y`. -/
theorem undeleted_rows_eq_of_sublist {q k n : ℕ} {c₁ c₂ : OrderedSeq q k n}
    {y : Fin k → List (Fin q)}
    (hy₁ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₁ i)))
    (hy₂ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₂ i)))
    {i : Fin k} (hi : n ≤ (y i).length) :
    seqRow c₁ i = seqRow c₂ i :=
  eq_of_listOfFn_eq
    ((hy₁ i).eq_of_length_le (by rw [List.length_ofFn]; exact hi) |>.symm.trans
      ((hy₂ i).eq_of_length_le (by rw [List.length_ofFn]; exact hi)))

/-- Little-endian base-`Q` expansion $\mathrm{Expan}_Q(v)$ of length `Δ`. -/
def expanSeq (Q Δ : ℕ) (hQ : 1 ≤ Q) (v : ℕ) : Fin Δ → Fin Q :=
  fun r ↦ ⟨(v / Q ^ r.val) % Q, Nat.mod_lt _ hQ⟩

@[simp]
theorem expanSeq_apply (Q Δ : ℕ) (hQ : 1 ≤ Q) (v : ℕ) (r : Fin Δ) :
    (expanSeq Q Δ hQ v r).val = (v / Q ^ r.val) % Q :=
  rfl

/-- Reconstruction of an integer from its length-`Δ` little-endian base-`Q` expansion. -/
def expanDecode (Q Δ : ℕ) (d : Fin Δ → Fin Q) : ℕ :=
  ∑ r : Fin Δ, (d r).val * Q ^ r.val

theorem expanDecode_def (Q Δ : ℕ) (d : Fin Δ → Fin Q) :
    expanDecode Q Δ d = ∑ r : Fin Δ, (d r).val * Q ^ r.val :=
  rfl

theorem expanDecode_expanSeq {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ (Δ v : ℕ), v < Q ^ Δ → expanDecode Q Δ (expanSeq Q Δ hQ v) = v
  | 0, v, hv => by
    simp only [pow_zero, Nat.lt_one_iff] at hv; subst hv; simp [expanDecode]
  | Δ + 1, v, hv => by
    have hv_div : v / Q < Q ^ Δ := by rw [pow_succ'] at hv; exact Nat.div_lt_of_lt_mul hv
    have ih := expanDecode_expanSeq hQ Δ (v / Q) hv_div
    rw [expanDecode_def, Fin.sum_univ_succ]
    have htail :
        ∑ r : Fin Δ, (expanSeq Q (Δ + 1) hQ v r.succ).val * Q ^ r.succ.val =
          Q * expanDecode Q Δ (expanSeq Q Δ hQ (v / Q)) := by
      rw [expanDecode_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [expanSeq_apply, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih]
    simp only [expanSeq_apply, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
    exact Nat.mod_add_div v Q

theorem expanSeq_injOn {Q Δ : ℕ} (hQ : 1 ≤ Q) {v₁ v₂ : ℕ}
    (hv₁ : v₁ < Q ^ Δ) (hv₂ : v₂ < Q ^ Δ)
    (heq : expanSeq Q Δ hQ v₁ = expanSeq Q Δ hQ v₂) : v₁ = v₂ := by
  have h1 := expanDecode_expanSeq hQ Δ v₁ hv₁
  have h2 := expanDecode_expanSeq hQ Δ v₂ hv₂
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Base-`b` ceiling logarithm identity $\lceil \log_b m \rceil = \mathrm{Nat.clog}\, b\, m$ for
$b \ge 2$ and $m \ge 1$. -/
theorem natCeil_logb_eq_clog {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    Nat.ceil (Real.logb (b : ℝ) (m : ℝ)) = Nat.clog b m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · set c := Nat.clog b m
    have hc_pos : 0 < c := Nat.clog_pos (by omega) hm2
    have hlow_nat : b ^ (c - 1) < m := by
      by_contra hle
      have h2 : c ≤ c - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr (not_lt.mp hle)
      omega
    have hhigh_nat : m ≤ b ^ c := Nat.le_pow_clog (by omega) m
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hlow : ((c : ℝ) - 1) < Real.logb (b : ℝ) (m : ℝ) := by
      have hpow_pos : (0 : ℝ) < (b : ℝ) ^ (c - 1) := by positivity
      have hlog_pow : Real.logb (b : ℝ) ((b : ℝ) ^ (c - 1)) = (c : ℝ) - 1 := by
        rw [Real.logb_pow, Real.logb_self_eq_one hb1, mul_one, Nat.cast_sub hc_pos, Nat.cast_one]
      rw [← hlog_pow]
      exact Real.logb_lt_logb hb1 hpow_pos (by exact_mod_cast hlow_nat)
    have hhigh : Real.logb (b : ℝ) (m : ℝ) ≤ (c : ℝ) := by
      have hlog_pow : Real.logb (b : ℝ) ((b : ℝ) ^ c) = (c : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
      rw [← hlog_pow]
      exact Real.logb_le_logb_of_le hb1 (by exact_mod_cast hm) (by exact_mod_cast hhigh_nat)
    refine (Nat.ceil_eq_iff hc_pos.ne').mpr ⟨?_, hhigh⟩
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
    exact hlow

/-- Pigeonhole existence of a fiber of a map `f : OrderedSeq q k n → α` with redundancy at most
$\log_{Q_{q,k}}(|\alpha|)$. -/
theorem exists_codeRedundancy_le_of_partition {q k n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ q) (hk : 1 ≤ k) [Nonempty α] (f : OrderedSeq q k n → α) :
    ∃ a : α, let C := Finset.univ.filter fun c ↦ f c = a
      0 < C.card ∧
      codeRedundancy q k n C ≤ Real.logb (alphabetSize q k : ℝ) (Fintype.card α : ℝ) := by
  classical
  have hsum :
      ∑ a : α, (Finset.univ.filter fun c : OrderedSeq q k n ↦ f c = a).card =
        (alphabetSize q k) ^ n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (OrderedSeq q k n))) (t := (Finset.univ : Finset α))
      (f := f) (fun c _ ↦ Finset.mem_univ (f c))
    rw [← hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      card_orderedLetter q k (by omega)]
  have hnot :
      ¬ ∀ a ∈ (Finset.univ : Finset α),
        ((Finset.univ.filter fun c : OrderedSeq q k n ↦ f c = a).card : ℝ) <
          (alphabetSize q k : ℝ) ^ n / (Fintype.card α : ℝ) := by
    intro hlt
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a ha ↦ hlt a ha)
    have hleft :
        (∑ a : α, ((Finset.univ.filter fun c : OrderedSeq q k n ↦ f c = a).card : ℝ)) =
          (alphabetSize q k : ℝ) ^ n := by exact_mod_cast hsum
    have hright :
        (∑ _a : α, (alphabetSize q k : ℝ) ^ n / (Fintype.card α : ℝ)) =
          (alphabetSize q k : ℝ) ^ n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    linarith
  push Not at hnot
  obtain ⟨a, _, ha⟩ := hnot
  have hQ_pos : 0 < alphabetSize q k := alphabetSize_pos (by omega)
  have hdiv_pos : (0 : ℝ) < (alphabetSize q k : ℝ) ^ n / (Fintype.card α : ℝ) := by positivity
  have hpos : 0 < (Finset.univ.filter fun c : OrderedSeq q k n ↦ f c = a).card := by
    exact_mod_cast lt_of_lt_of_le hdiv_pos ha
  exact ⟨a, hpos, codeRedundancy_le_logb hq hk hpos (by positivity) ha⟩

theorem natCast_add_one_zmod_injective {k p : ℕ} (hpk : k ≤ p) :
    Function.Injective (fun i : Fin k ↦ ((i.val + 1 : ℕ) : ZMod p)) := by
  suffices h : ∀ i₁ i₂ : Fin k, i₁ ≤ i₂ →
      ((i₁.val + 1 : ℕ) : ZMod p) = ((i₂.val + 1 : ℕ) : ZMod p) → i₁ = i₂ by
    intro i₁ i₂ heq
    rcases le_total i₁ i₂ with hle | hle
    · exact h i₁ i₂ hle heq
    · exact (h i₂ i₁ hle heq.symm).symm
  intro i₁ i₂ hle heq
  have hcast : ((i₂.val + 1 : ℕ) : ZMod p) - ((i₁.val + 1 : ℕ) : ZMod p) =
      ((i₂.val - i₁.val : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hdvd : p ∣ i₂.val - i₁.val :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by rw [← hcast, heq, sub_self])
  have hzero : i₂.val - i₁.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd (by have := i₂.isLt; omega)
  exact Fin.ext (by omega)

private lemma image_orderEmbOfFin_eq {α : Type*} [LinearOrder α] (S : Finset α) {r : ℕ}
    (hr : S.card = r) : Finset.univ.image (S.orderEmbOfFin hr) = S := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩; exact Finset.orderEmbOfFin_mem S hr u
  · intro hi
    exact ⟨(S.orderIsoOfFin hr).symm ⟨i, hi⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hr).apply_symm_apply ⟨i, hi⟩)⟩

/-- Vandermonde linear-system recovery over `ZMod p` using the first `s ≤ t` power moments. -/
theorem vandermonde_eq_of_first_powers {k t p : ℕ} (hp : p.Prime) (hpk : k ≤ p)
    {S : Finset (Fin k)} (hSt : S.card ≤ t) {f₁ f₂ : Fin k → ZMod p}
    (hout : ∀ i ∉ S, f₁ i = f₂ i)
    (hmom : ∀ j : Fin t,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * f₁ i =
        ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * f₂ i) :
    ∀ i : Fin k, f₁ i = f₂ i := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hS0 : S.card = 0
  · exact fun i ↦ hout i (by rw [Finset.card_eq_zero.mp hS0]; exact Finset.notMem_empty i)
  · set r := S.card
    let iOrd : Fin r ↪o Fin k := S.orderEmbOfFin rfl
    let M : Matrix (Fin r) (Fin r) (ZMod p) :=
      Matrix.transpose (Matrix.vandermonde fun u : Fin r ↦ (((iOrd u).val + 1 : ℕ) : ZMod p))
    have hdet : M.det ≠ 0 := by
      dsimp only [M]; rw [Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr
        ((natCast_add_one_zmod_injective hpk).comp iOrd.injective)
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit
    let v : Fin r → ZMod p := fun u ↦ f₁ (iOrd u) - f₂ (iOrd u)
    have hMv : Matrix.mulVec M v = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      let j' : Fin t := ⟨j.val, lt_of_lt_of_le j.isLt hSt⟩
      have hdiff :
          (∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j'.val * (f₁ i - f₂ i)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hmom j', sub_self]
      rw [← Finset.sum_sdiff (Finset.subset_univ S)] at hdiff
      have hzero : ∑ i ∈ Finset.univ \ S, ((i.val + 1 : ℕ) : ZMod p) ^ j'.val *
          (f₁ i - f₂ i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hout i (Finset.mem_sdiff.mp hi).2, sub_self, mul_zero]
      rw [hzero, zero_add, ← image_orderEmbOfFin_eq S rfl,
        Finset.sum_image (fun u₁ _ u₂ _ h ↦ iOrd.injective h)] at hdiff
      exact hdiff
    have hv0 : v = 0 := Matrix.mulVec_injective_of_isUnit hunit (by simpa using hMv)
    intro i
    by_cases hi : i ∈ S
    · let u : Fin r := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
      have hu_eq : iOrd u = i :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      have hvu := congrFun hv0 u
      dsimp only [v, Pi.zero_apply] at hvu
      rw [hu_eq] at hvu
      exact sub_eq_zero.mp hvu
    · exact hout i hi

/-- Vandermonde submatrix linear-system recovery over `ZMod p` (`subVandermondeMatrix`). -/
theorem vandermonde_eq_of_subvan {k t p s : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hp : p.Prime)
    (hpf : subvanBound k t < p) (hs1 : 1 ≤ s) (hst : s ≤ t)
    {I : Finset (Fin k)} (hIc : I.card = s) {J : Finset (Fin t)} (hJc : J.card = s)
    {f₁ f₂ : Fin k → ZMod p} (hout : ∀ i ∉ I, f₁ i = f₂ i)
    (hmom : ∀ j ∈ J,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * f₁ i =
        ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * f₂ i) :
    ∀ i ∈ I, f₁ i = f₂ i := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let iOrd : Fin s ↪o Fin k := I.orderEmbOfFin hIc
  let jOrd : Fin s ↪o Fin t := J.orderEmbOfFin hJc
  let M := subVandermondeMatrix (ZMod p) jOrd iOrd
  have hunit : IsUnit M := isUnit_subVandermondeMatrix ht htk hp hpf hs1 hst jOrd iOrd
  let v : Fin s → ZMod p := fun u ↦ f₁ (iOrd u) - f₂ (iOrd u)
  have hMv : Matrix.mulVec M v = 0 := by
    ext l
    simp only [Matrix.mulVec, dotProduct, M, subVandermondeMatrix_apply, Pi.zero_apply]
    have hj_mem : jOrd l ∈ J := Finset.orderEmbOfFin_mem J hJc l
    have hdiff :
        (∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ (jOrd l).val * (f₁ i - f₂ i)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hmom (jOrd l) hj_mem, sub_self]
    rw [← Finset.sum_sdiff (Finset.subset_univ I)] at hdiff
    have hzero : ∑ i ∈ Finset.univ \ I, ((i.val + 1 : ℕ) : ZMod p) ^ (jOrd l).val *
        (f₁ i - f₂ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hout i (Finset.mem_sdiff.mp hi).2, sub_self, mul_zero]
    rw [hzero, zero_add, ← image_orderEmbOfFin_eq I hIc,
      Finset.sum_image (fun u₁ _ u₂ _ h ↦ iOrd.injective h)] at hdiff
    exact hdiff
  have hv0 : v = 0 := Matrix.mulVec_injective_of_isUnit hunit (by simpa using hMv)
  intro i hi
  let u : Fin s := (I.orderIsoOfFin hIc).symm ⟨i, hi⟩
  have hu_eq : iOrd u = i := congrArg Subtype.val ((I.orderIsoOfFin hIc).apply_symm_apply ⟨i, hi⟩)
  have hvu := congrFun hv0 u
  dsimp only [v, Pi.zero_apply] at hvu
  rw [hu_eq] at hvu
  exact sub_eq_zero.mp hvu

end SharedHelpers

/-! ### 2. Binary VT single-deletion recovery modulo `N > n` (Lemma 5.1) -/

section Lemma51

private def bitToZMod2 (b : Fin 2) : ZMod 2 := (b.val : ZMod 2)

private lemma bitToZMod2_val (b : Fin 2) : (bitToZMod2 b).val = b.val := by
  fin_cases b <;> decide

private lemma bitToZMod2_injective : Function.Injective bitToZMod2 := by
  intro a b h
  exact Fin.ext (by rw [← bitToZMod2_val a, ← bitToZMod2_val b, h])

private lemma vtSyndrome_one_bitToZMod2 {n : ℕ} (x : Fin n → Fin 2) :
    TauCeti.vtSyndrome 1 (fun i ↦ bitToZMod2 (x i)) = finVT x := by
  rw [TauCeti.vtSyndrome_one_eq, finVT_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bitToZMod2_val]

private lemma sum_ite_le_deleteAt {m : ℕ} (z : Fin (m + 1) → ZMod 2) (d i : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) =
      (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((TauCeti.deleteAt z d j).val : ℤ) else 0) +
      (if i ≤ d then ((z d).val : ℤ) else 0) := by
  rw [Fin.sum_univ_succAbove (fun k : Fin (m + 1) ↦ if i ≤ k then ((z k).val : ℤ) else 0) d,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
  have hiff : i ≤ d.succAbove j ↔ if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1 := by
    split_ifs with hid
    · constructor
      · intro h; by_contra hlt; rw [not_le] at hlt
        have h1 : j.castSucc < d := (Fin.lt_def.mpr hlt).trans_le hid
        rw [Fin.succAbove_of_castSucc_lt _ _ h1] at h
        exact absurd h (not_le_of_gt (Fin.lt_def.mpr hlt))
      · intro h; by_cases hjd : j.castSucc < d
        · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]; exact Fin.le_def.mpr h
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hjd)]
          exact Fin.le_def.mpr (by simp; omega)
    · rw [not_le] at hid; constructor
      · intro h
        have hle : d.succAbove j ≤ j.succ := by
          by_cases hjd : j.castSucc < d
          · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]; exact (Fin.castSucc_lt_succ (i := j)).le
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hjd)]
        exact Fin.le_def.mp (h.trans hle)
      · intro h
        have hle : d ≤ j.castSucc := Fin.le_castSucc_iff.mpr (hid.trans_le (Fin.le_def.mpr h))
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; exact Fin.le_def.mpr h
  simp only [hiff]

private lemma zmod2_tailWeightDiff_cases {m : ℕ} {z z' : Fin (m + 1) → ZMod 2}
    {d₁ d₂ : Fin (m + 1)} (hd : d₁ ≤ d₂)
    (hdel : TauCeti.deleteAt z d₁ = TauCeti.deleteAt z' d₂) :
    (∀ i : Fin (m + 1), i ≤ d₁ →
      TauCeti.tailWeightDiff z z' i = ((z d₁).val : ℤ) - ((z' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      TauCeti.tailWeightDiff z z' i = ((z i).val : ℤ) - ((z' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₂ < i → TauCeti.tailWeightDiff z z' i = 0) := by
  have hy : ∀ j : Fin m,
      ((TauCeti.deleteAt z d₁ j).val : ℤ) = ((TauCeti.deleteAt z' d₂ j).val : ℤ) :=
    fun j ↦ by rw [hdel]
  have htail_sub : ∀ i : Fin (m + 1),
      TauCeti.tailWeightDiff z z' i =
        (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) -
        (∑ k : Fin (m + 1), if i ≤ k then ((z' k).val : ℤ) else 0) := fun i ↦ by
    rw [TauCeti.tailWeightDiff_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  refine ⟨fun i hi1 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi2 ↦ ?_⟩
  · rw [htail_sub, sum_ite_le_deleteAt z d₁ i, sum_ite_le_deleteAt z' d₂ i]
    simp only [hi1, ↓reduceIte, hi1.trans hd]
    have hsum_eq :
        (∑ j : Fin m, if i.val ≤ j.val then ((TauCeti.deleteAt z d₁ j).val : ℤ) else 0) =
        ∑ j : Fin m, if i.val ≤ j.val then ((TauCeti.deleteAt z' d₂ j).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
    omega
  · rw [htail_sub, sum_ite_le_deleteAt z d₁ i, sum_ite_le_deleteAt z' d₂ i]
    simp only [not_le_of_gt hi1, ↓reduceIte, hi2]
    have hd1_lt_val : d₁.val < i.val := Fin.lt_def.mp hi1
    let j₀ : Fin m := ⟨i.val - 1, by have := hi2; omega⟩
    have hj₀_d1 : TauCeti.deleteAt z d₁ j₀ = z i := by
      have hle : d₁ ≤ j₀.castSucc := Fin.le_def.mpr (by simp [j₀]; omega)
      rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, Fin.succAbove_of_le_castSucc _ _ hle]
      exact congrArg z (Fin.ext (by simp [j₀]; omega))
    have hdiff_sum :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((TauCeti.deleteAt z d₁ j).val : ℤ) else 0) -
        (∑ j : Fin m, if i.val ≤ j.val then ((TauCeti.deleteAt z' d₂ j).val : ℤ) else 0) =
          ((z i).val : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · have hj0_val : j₀.val = i.val - 1 := rfl
        have h1 : i.val ≤ j₀.val + 1 := by rw [hj0_val]; omega
        have h2 : ¬ i.val ≤ j₀.val := by rw [hj0_val]; omega
        rw [ite_eq_left h1, ite_eq_right h2, hj₀_d1, sub_zero]
      · intro j _ hjj₀
        have hne_val : j.val ≠ j₀.val := Fin.val_ne_of_ne hjj₀
        have hj0_val : j₀.val = i.val - 1 := rfl
        have hiff : i.val ≤ j.val + 1 ↔ i.val ≤ j.val := by rw [hj0_val] at hne_val; omega
        rw [hy j]
        by_cases hle : i.val ≤ j.val
        · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle, sub_self]
        · rw [ite_eq_right (fun h ↦ hle (hiff.mp h)), ite_eq_right hle, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    omega
  · rw [htail_sub, sum_ite_le_deleteAt z d₁ i, sum_ite_le_deleteAt z' d₂ i]
    simp only [not_le_of_gt (hd.trans_lt hi2), ↓reduceIte, not_le_of_gt hi2]
    have hsum_eq :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((TauCeti.deleteAt z d₁ j).val : ℤ) else 0) =
        ∑ j : Fin m, if i.val ≤ j.val + 1 then ((TauCeti.deleteAt z' d₂ j).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hy j]
    omega

private lemma vt_single_deletion_unique_mod_le {n N : ℕ} (hn : 1 ≤ n) (hN : n < N)
    {x x' : Fin n → Fin 2} (hvt : (finVT x : ZMod N) = (finVT x' : ZMod N))
    {d₁ d₂ : Fin n} (hd : d₁ ≤ d₂) (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x = x' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let z : Fin (m + 1) → ZMod 2 := fun i ↦ bitToZMod2 (x i)
  let z' : Fin (m + 1) → ZMod 2 := fun i ↦ bitToZMod2 (x' i)
  have hdel_z : TauCeti.deleteAt z d₁ = TauCeti.deleteAt z' d₂ := by
    ext i; exact congrArg bitToZMod2 (congrFun hdel i)
  obtain ⟨h1, h2, h3⟩ := zmod2_tailWeightDiff_cases hd hdel_z
  have hbound : ∀ i : Fin (m + 1), |TauCeti.tailWeightDiff z z' i| ≤ 1 := by
    intro i
    have := ZMod.val_lt (z d₁); have := ZMod.val_lt (z' d₂); have := ZMod.val_lt (z i)
    rcases le_or_gt i d₁ with hid1 | hd1i
    · rw [h1 i hid1, abs_le]; omega
    · rcases le_or_gt i d₂ with hid2 | hd2i
      · rw [h2 i hd1i hid2, abs_le]; omega
      · rw [h3 i hd2i]; norm_num
  have hsign : (∀ i : Fin (m + 1), 0 ≤ TauCeti.tailWeightDiff z z' i) ∨
      (∀ i : Fin (m + 1), TauCeti.tailWeightDiff z z' i ≤ 0) := by
    by_cases hzd2 : z' d₂ = 0
    · left; intro i
      have hv : ((z' d₂).val : ℤ) = 0 := by simp [hzd2]
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hv, sub_zero]; exact Int.natCast_nonneg _
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hv, sub_zero]; exact Int.natCast_nonneg _
        · rw [h3 i hd2i]
    · right; intro i
      have hv : ((z' d₂).val : ℤ) = 1 :=
        (by decide : ∀ w : ZMod 2, w ≠ 0 → (w.val : ℤ) = 1) (z' d₂) hzd2
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hv]; have := ZMod.val_lt (z d₁); omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hv]; have := ZMod.val_lt (z i); omega
        · rw [h3 i hd2i]
  have hsum_abs : |∑ i : Fin (m + 1), TauCeti.tailWeightDiff z z' i| ≤ (m + 1 : ℤ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hbound i).trans (by simp))
  have hdvd : (N : ℤ) ∣ ∑ i : Fin (m + 1), TauCeti.tailWeightDiff z z' i := by
    have hdiff := TauCeti.vtSyndrome_sub_vtSyndrome_eq 1 z z'
    simp only [Nat.sub_self, pow_zero, mul_one] at hdiff
    dsimp only [z, z'] at hdiff
    rw [vtSyndrome_one_bitToZMod2, vtSyndrome_one_bitToZMod2] at hdiff
    rw [← hdiff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [hvt, sub_self])
  have hsum_zero : (∑ i : Fin (m + 1), TauCeti.tailWeightDiff z z' i) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)] at hsum_abs
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hmul : (N : ℤ) * 1 ≤ (N : ℤ) * |k| :=
        Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hk_ne) (by omega)
      omega
    simp [hk, hk0]
  have hu_zero : ∀ i : Fin (m + 1), TauCeti.tailWeightDiff z z' i = 0 := by
    rcases hsign with hpos | hneg
    · exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hpos j)).mp hsum_zero i
        (Finset.mem_univ i)
    · have hsum_neg : (∑ i : Fin (m + 1), -TauCeti.tailWeightDiff z z' i) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hneg j))).mp
        hsum_neg i (Finset.mem_univ i)
      omega
  exact funext fun i ↦
    bitToZMod2_injective (congrFun (TauCeti.eq_of_tailWeightDiff_eq_zero hu_zero) i)

/-- **Lemma 5.1** (`lem_vtcode`, uniqueness): for $n \ge 1$ and $N > n$, if two binary words of
length $n$ have congruent VT syndromes modulo $N$ and share a single-deletion subsequence, they are
equal. -/
theorem vt_single_deletion_unique_mod {n N : ℕ} (hn : 1 ≤ n) (hN : n < N)
    {x x' : Fin n → Fin 2} (hvt : (finVT x : ZMod N) = (finVT x' : ZMod N))
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x = x' := by
  rcases le_total d₁ d₂ with hd | hd
  · exact vt_single_deletion_unique_mod_le hn hN hvt hd hdel
  · exact (vt_single_deletion_unique_mod_le hn hN hvt.symm hd hdel.symm).symm

/-- Insert symbol `b` at position `d` into a length-`(n - 1)` sequence `y`. -/
def insertAt {n : ℕ} {α : Type*} (y : Fin (n - 1) → α) (d : Fin n) (b : α) : Fin n → α :=
  fun i ↦
    if hi : i.val = d.val then b
    else if hlt : i.val < d.val then y ⟨i.val, by have := d.isLt; omega⟩
    else y ⟨i.val - 1, by have := i.isLt; omega⟩

theorem deleteAt_insertAt {n : ℕ} {α : Type*} (y : Fin (n - 1) → α) (d : Fin n) (b : α) :
    TauCeti.deleteAt (insertAt y d b) d = y := by
  ext j
  rw [TauCeti.deleteAt_apply]
  rcases lt_or_ge j.val d.val with hj | hj
  · have hval := Fin.deleteIdx_of_lt hj
    simp only [insertAt, show (Fin.deleteIdx d j).val ≠ d.val by omega, ↓reduceDIte,
      show (Fin.deleteIdx d j).val < d.val by omega]
    exact congrArg y (Fin.ext (by dsimp only; omega))
  · have hval := Fin.deleteIdx_of_ge hj
    simp only [insertAt, show (Fin.deleteIdx d j).val ≠ d.val by omega, ↓reduceDIte,
      show ¬ (Fin.deleteIdx d j).val < d.val by omega]
    exact congrArg y (Fin.ext (by dsimp only; omega))

theorem insertAt_deleteAt {n : ℕ} {α : Type*} (x : Fin n → α) (d : Fin n) :
    insertAt (TauCeti.deleteAt x d) d (x d) = x := by
  ext i
  by_cases heq : i.val = d.val
  · simp only [insertAt, heq, ↓reduceDIte]; exact congrArg x (Fin.ext heq.symm)
  · by_cases hlt : i.val < d.val
    · simp only [insertAt, heq, ↓reduceDIte, hlt, TauCeti.deleteAt_apply]
      exact congrArg x (Fin.ext (Fin.deleteIdx_of_lt hlt))
    · simp only [insertAt, heq, ↓reduceDIte, hlt, TauCeti.deleteAt_apply]
      have hge := Fin.deleteIdx_of_ge (d := d) (i := ⟨i.val - 1, by have := i.isLt; omega⟩)
        (by dsimp; omega)
      exact congrArg x (Fin.ext (by rw [hge]; dsimp; omega))

/-- Computable single-deletion VT decoder modulo `N > n` (`Lemma 5.1`): searches all `(d, b)`
single-symbol insertions for one matching syndrome `a : ZMod N`. -/
def vtDecodeMod (N n : ℕ) (a : ZMod N) (y : Fin (n - 1) → Fin 2) : Fin n → Fin 2 :=
  if hn : 0 < n then
    let p : Fin (n * 2) → Prop := fun idx ↦
      let d : Fin n := ⟨idx.val / 2, by have := idx.isLt; omega⟩
      let b : Fin 2 := ⟨idx.val % 2, Nat.mod_lt _ (by decide)⟩
      (finVT (insertAt y d b) : ZMod N) = a
    if h : ∃ idx : Fin (n * 2), p idx then
      let idx := Fin.find p h
      let d : Fin n := ⟨idx.val / 2, by have := idx.isLt; omega⟩
      let b : Fin 2 := ⟨idx.val % 2, Nat.mod_lt _ (by decide)⟩
      insertAt y d b
    else fun _ ↦ 0
  else
    fun i ↦ Fin.elim0 ((Nat.eq_zero_of_not_pos hn) ▸ i)

/-- **Lemma 5.1** (`lem_vtcode`, decoding): for $n \ge 1$ and $N > n$, `vtDecodeMod` recovers
$\mathbf{x}$ from its VT syndrome $\mathrm{vt}(\mathbf{x}) \pmod{N}$ and any single-deletion
descendant $\mathbf{y} = \mathrm{deleteAt}\, \mathbf{x}\, d$. -/
theorem vtDecodeMod_eq {n N : ℕ} (hn : 1 ≤ n) (hN : n < N)
    {x : Fin n → Fin 2} {a : ZMod N} (ha : (finVT x : ZMod N) = a)
    {d : Fin n} {y : Fin (n - 1) → Fin 2} (hy : TauCeti.deleteAt x d = y) :
    vtDecodeMod N n a y = x := by
  have hn0 : 0 < n := by omega
  let idx₀ : Fin (n * 2) := ⟨d.val * 2 + (x d).val, by have := d.isLt; have := (x d).isLt; omega⟩
  have hmatch₀ :
      (finVT (insertAt y ⟨idx₀.val / 2, by have := idx₀.isLt; omega⟩
        ⟨idx₀.val % 2, Nat.mod_lt _ (by decide)⟩) : ZMod N) = a := by
    have hd_eq : (⟨idx₀.val / 2, by have := idx₀.isLt; omega⟩ : Fin n) = d :=
      Fin.ext (by dsimp only [idx₀]; omega)
    have hb_eq : (⟨idx₀.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x d :=
      Fin.ext (by dsimp only [idx₀]; have := (x d).isLt; omega)
    rw [hd_eq, hb_eq, ← hy, insertAt_deleteAt, ha]
  dsimp only [vtDecodeMod]
  rw [dite_eq_left hn0, dite_eq_left ⟨idx₀, hmatch₀⟩]
  have hspec := Fin.find_spec (p := fun idx : Fin (n * 2) ↦
    let d' : Fin n := ⟨idx.val / 2, by have := idx.isLt; omega⟩
    let b' : Fin 2 := ⟨idx.val % 2, Nat.mod_lt _ (by decide)⟩
    (finVT (insertAt y d' b') : ZMod N) = a) ⟨idx₀, hmatch₀⟩
  dsimp only at hspec
  exact vt_single_deletion_unique_mod hn hN (hspec.trans ha.symm)
    ((deleteAt_insertAt y _ _).trans hy.symm)

end Lemma51

/-! ### 3. Binary `1`-CDCC (Theorem 5.1) -/

section Theorem51

/-- Binary $1$-CDCC $\mathcal{C}_1^D(a) = \{\mathbf{c} \in \Phi_{2,k}^n :
\sum_{i=0}^{k-1} \mathrm{vt}(\mathbf{c}_i) \equiv a \pmod{n+1}\}$. -/
def codeOneCDCC (k n a : ℕ) : Finset (OrderedSeq 2 k n) :=
  Finset.univ.filter fun c ↦ (((∑ i : Fin k, finVT (seqRow c i) : ℕ) : ZMod (n + 1))) = a

@[simp]
theorem mem_codeOneCDCC_iff {k n a : ℕ} {c : OrderedSeq 2 k n} :
    c ∈ codeOneCDCC k n a ↔
      (((∑ i : Fin k, finVT (seqRow c i) : ℕ) : ZMod (n + 1))) = (a : ZMod (n + 1)) := by
  simp only [codeOneCDCC, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma eq_of_codeOneCDCC_common_output {k n a : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : OrderedSeq 2 k n} (hc₁ : c₁ ∈ codeOneCDCC k n a) (hc₂ : c₂ ∈ codeOneCDCC k n a)
    {y : Fin k → List (Fin 2)}
    (hy₁ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₁ i)) ∧
      ((y i).length = n ∨ (y i).length = n - 1))
    (hy₂ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₂ i)) ∧
      ((y i).length = n ∨ (y i).length = n - 1))
    (hcard : (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ 1) :
    c₁ = c₂ := by
  classical
  let S := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have h_undel : ∀ i : Fin k, i ∉ S → seqRow c₁ i = seqRow c₂ i := fun i hi ↦
    undeleted_rows_eq_of_sublist (fun j ↦ (hy₁ j).1) (fun j ↦ (hy₂ j).1)
      (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    exact OrderedSeq.ext_rows fun i ↦
      h_undel i (by rw [hS0]; exact Finset.notMem_empty i)
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_S : i₀ ∈ S := by dsimp only [S]; rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hlen : (y i₀).length = n - 1 := by
      have hlt : (y i₀).length < n := (Finset.mem_filter.mp hi₀_S).2
      rcases (hy₁ i₀).2 with h_eq | h_sub <;> [omega; exact h_sub]
    obtain ⟨d₁, hd₁⟩ := sublist_ofFn_length_sub_one hn (hy₁ i₀).1 hlen
    obtain ⟨d₂, hd₂⟩ := sublist_ofFn_length_sub_one hn (hy₂ i₀).1 hlen
    have hsum_eq :
        (((∑ i : Fin k, finVT (seqRow c₁ i) : ℕ) : ZMod (n + 1))) =
          (((∑ i : Fin k, finVT (seqRow c₂ i) : ℕ) : ZMod (n + 1))) :=
      (mem_codeOneCDCC_iff.mp hc₁).trans (mem_codeOneCDCC_iff.mp hc₂).symm
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, (finVT (seqRow c₁ i) : ZMod (n + 1)) =
          ∑ i ∈ Finset.univ.erase i₀, (finVT (seqRow c₂ i) : ZMod (n + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [h_undel i (by dsimp only [S]; rw [hi₀, Finset.mem_singleton]
                          exact Finset.ne_of_mem_erase hi)]
    have hvt_i0 : (finVT (seqRow c₁ i₀) : ZMod (n + 1)) =
        (finVT (seqRow c₂ i₀) : ZMod (n + 1)) := by
      push_cast at hsum_eq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrest] at hsum_eq
      exact add_right_cancel hsum_eq
    have hrow_i0 := vt_single_deletion_unique_mod hn (Nat.lt_succ_self n) hvt_i0
      (eq_of_listOfFn_eq (hd₁.symm.trans hd₂))
    refine OrderedSeq.ext_rows fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi; exact hrow_i0
    · exact h_undel i (by dsimp only [S]; rw [hi₀, Finset.mem_singleton]; exact hi)

/-- **Theorem 5.1** (`thm_1cdcc`, total-deletion characterization): $\mathcal{C}_1^D(a)$ is a
$1$-CDCC for all $n \ge 1$ and $a$. -/
theorem isTotalDelCDCC_codeOneCDCC {k n a : ℕ} (hn : 1 ≤ n) :
    IsTotalDelCDCC 1 (codeOneCDCC k n a) := by
  classical
  intro c₁ hc₁ c₂ hc₂ d₁ d₂ hd₁ hd₂ hn₁ hn₂ y hy₁ hy₂
  have hle1 : ∀ i : Fin k, d₁ i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d₁ j)) (Finset.mem_univ i)).trans hd₁.le
  have h_y_len : ∀ i : Fin k, (y i).length = n ∨ (y i).length = n - 1 := fun i ↦ by
    have h1 := (hy₁ i).1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 i) with h0 | h1' <;> [left; right] <;> omega
  have hcard : (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ 1 := by
    have hsum_le :
        (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ ∑ i : Fin k, d₁ i := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hlt
      · have := (hy₁ i).1; omega
      · exact Nat.zero_le _
    omega
  exact eq_of_codeOneCDCC_common_output hn hc₁ hc₂
    (fun i ↦ ⟨(hy₁ i).2, h_y_len i⟩) (fun i ↦ ⟨(hy₂ i).2, h_y_len i⟩) hcard

/-- **Theorem 5.1** (`thm_1cdcc`, $t$-channel characterization): $\mathcal{C}_1^D(a)$ is also a
$1$-$(1)$-CDCC (`IsTChannelDelCDCC (fun _ ↦ 1)`). -/
theorem isTChannelDelCDCC_codeOneCDCC {k n a : ℕ} (hn : 1 ≤ n) :
    IsTChannelDelCDCC (fun _ : Fin 1 ↦ 1) (codeOneCDCC k n a) := by
  rw [isTChannelDelCDCC_ones_iff hn]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard, hy₁⟩ ⟨_, hy₂⟩
  exact eq_of_codeOneCDCC_common_output hn hc₁ hc₂ hy₁ hy₂ hcard

/-- **Theorem 5.1** (`thm_1cdcc`, redundancy bound): for $k \ge 1$ and $n \ge 3$
(in fact $n \ge 1$), there exists $0 \le a \le n$ such that $\mathcal{C}_1^D(a)$ has redundancy at
most $\log_{k+1}(n + 1)$. -/
theorem exists_codeOneCDCC_redundancy_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ a : ℕ, a ≤ n ∧ IsTotalDelCDCC 1 (codeOneCDCC k n a) ∧
      0 < (codeOneCDCC k n a).card ∧
      codeRedundancy 2 k n (codeOneCDCC k n a) ≤ Real.logb (k + 1 : ℝ) (n + 1 : ℝ) := by
  let f : OrderedSeq 2 k n → ZMod (n + 1) :=
    fun c ↦ (((∑ i : Fin k, finVT (seqRow c i) : ℕ) : ZMod (n + 1)))
  obtain ⟨aZ, hpos, hred⟩ :=
    exists_codeRedundancy_le_of_partition (q := 2) (k := k) (n := n) (by decide) hk f
  have hCeq : codeOneCDCC k n aZ.val =
      Finset.univ.filter fun c : OrderedSeq 2 k n ↦ f c = aZ := by
    ext c; simp [mem_codeOneCDCC_iff, f]
  refine ⟨aZ.val, Nat.lt_succ_iff.mp (ZMod.val_lt aZ), isTotalDelCDCC_codeOneCDCC hn, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]; simpa [alphabetSize_two, ZMod.card] using hred

end Theorem51

/-! ### 4. Systematic encoder and decoder for `C_1^D` (Algorithm 1 & Proposition 5.1) -/

section Algorithm1

/-- Redundancy length $m = \lceil \log_{k+1}(n+1) \rceil$ of `encOneCDCC`. -/
def oneCDCCRedundancyLen (k n : ℕ) : ℕ :=
  Nat.clog (k + 1) (n + 1)

theorem oneCDCCRedundancyLen_def (k n : ℕ) :
    oneCDCCRedundancyLen k n = Nat.clog (k + 1) (n + 1) :=
  rfl

theorem pow_lt_succ_of_lt_clog {k n r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hr : r < oneCDCCRedundancyLen k n) : (k + 1) ^ r < n + 1 := by
  have hk2 : 1 < k + 1 := by omega
  have hpow_mono := Nat.pow_le_pow_right (by omega : 1 ≤ k + 1) (Nat.le_pred_of_lt hr)
  have hlt : (k + 1) ^ (Nat.clog (k + 1) (n + 1) - 1) < n + 1 := by
    by_contra hcon
    have h2 := (Nat.clog_le_iff_le_pow hk2).mpr (not_lt.mp hcon)
    have hpos := Nat.clog_pos hk2 (by omega : 1 < n + 1)
    omega
  exact lt_of_le_of_lt hpow_mono hlt

/-- Ordered parity positions $S = \{(k + 1)^r - 1 : 0 \le r < m\} \subseteq \mathrm{Fin}\, n$
(corresponding 1-based to $\{(k + 1)^r\}$). -/
def oneCDCCParityPos (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fin (oneCDCCRedundancyLen k n) ↪o Fin n where
  toFun r := ⟨(k + 1) ^ r.val - 1, by
    have hlt := pow_lt_succ_of_lt_clog hk hn r.isLt
    have hpos : 1 ≤ (k + 1) ^ r.val := Nat.one_le_pow _ _ (by omega)
    omega⟩
  inj' r₁ r₂ heq := by
    have h1 := Nat.one_le_pow r₁.val (k + 1) (by omega)
    have h2 := Nat.one_le_pow r₂.val (k + 1) (by omega)
    have hv := congrArg Fin.val heq
    change (k + 1) ^ r₁.val - 1 = (k + 1) ^ r₂.val - 1 at hv
    have hpow : (k + 1) ^ r₁.val = (k + 1) ^ r₂.val := by omega
    exact Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ k + 1) hpow)
  map_rel_iff' {r₁ r₂} := by
    have h1 := Nat.one_le_pow r₁.val (k + 1) (by omega)
    have h2 := Nat.one_le_pow r₂.val (k + 1) (by omega)
    change (k + 1) ^ r₁.val - 1 ≤ (k + 1) ^ r₂.val - 1 ↔ r₁.val ≤ r₂.val
    constructor
    · intro h; exact (Nat.pow_le_pow_iff_right (by omega : 1 < k + 1)).mp (by omega)
    · intro h; have := Nat.pow_le_pow_right (by omega : 1 ≤ k + 1) h; omega

@[simp]
theorem oneCDCCParityPos_val {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (r : Fin (oneCDCCRedundancyLen k n)) :
    (oneCDCCParityPos k n hk hn r).val + 1 = (k + 1) ^ r.val := by
  change (k + 1) ^ r.val - 1 + 1 = (k + 1) ^ r.val
  have := Nat.one_le_pow r.val (k + 1) (by omega); omega

theorem oneCDCCRedundancyLen_le (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    oneCDCCRedundancyLen k n ≤ n := by
  simpa using Fintype.card_le_of_injective _ (oneCDCCParityPos k n hk hn).injective

theorem card_oneCDCCInfoFinset (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Finset.univ \ Finset.univ.image (oneCDCCParityPos k n hk hn)).card =
      n - oneCDCCRedundancyLen k n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ (oneCDCCParityPos k n hk hn).injective, Finset.card_univ,
    Fintype.card_fin]

/-- Ordered information positions $[n] \setminus S$ for `encOneCDCC`. -/
def oneCDCCInfoPos (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fin (n - oneCDCCRedundancyLen k n) ↪o Fin n :=
  (Finset.univ \ Finset.univ.image (oneCDCCParityPos k n hk hn)).orderEmbOfFin
    (card_oneCDCCInfoFinset k n hk hn)

theorem oneCDCCInfoPos_not_mem_parity {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (u : Fin (n - oneCDCCRedundancyLen k n)) (r : Fin (oneCDCCRedundancyLen k n)) :
    oneCDCCInfoPos k n hk hn u ≠ oneCDCCParityPos k n hk hn r := by
  have hmem := Finset.orderEmbOfFin_mem
    (Finset.univ \ Finset.univ.image (oneCDCCParityPos k n hk hn))
    (card_oneCDCCInfoFinset k n hk hn) u
  intro h
  exact (Finset.mem_sdiff.mp hmem).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))

/-- Map an integer `a : Fin (k + 1)` to its binary ordered composite letter in $\Phi_{2,k}$. -/
noncomputable def wordToBinaryLetter (k : ℕ) (a : Fin (k + 1)) : OrderedLetter 2 k :=
  (orderedLetterEquivFin 2 k (by decide)).symm (a.cast (alphabetSize_two k).symm)

/-- Map a binary ordered composite letter $\sigma \in \Phi_{2,k}$ to its weight in `Fin (k + 1)`. -/
noncomputable def binaryLetterToWord (k : ℕ) (σ : OrderedLetter 2 k) : Fin (k + 1) :=
  (orderedLetterEquivFin 2 k (by decide) σ).cast (alphabetSize_two k)

private lemma binaryLetterToWord_val (k : ℕ) (σ : OrderedLetter 2 k) :
    (binaryLetterToWord k σ).val = ∑ i : Fin k, (σ.vec i).val := by
  change (orderedLetterEquivFin 2 k (by decide) σ).val = ∑ i : Fin k, (σ.vec i).val
  rw [orderedLetterEquivFin_two, letterWeight_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦
    (by decide : ∀ b : Fin 2, (if b = 1 then 1 else 0) = b.val) _

@[simp]
private lemma binaryLetterToWord_wordToBinaryLetter (k : ℕ) (a : Fin (k + 1)) :
    binaryLetterToWord k (wordToBinaryLetter k a) = a := by
  ext; simp [binaryLetterToWord, wordToBinaryLetter]

@[simp]
private lemma wordToBinaryLetter_zero (k : ℕ) :
    wordToBinaryLetter k 0 = zeroLetter 2 k (by decide) := by
  apply (orderedLetterEquivFin 2 k (by decide)).injective
  ext
  have h1 : (orderedLetterEquivFin 2 k (by decide) (wordToBinaryLetter k 0)).val = 0 := by
    have h0 := congrArg Fin.val (binaryLetterToWord_wordToBinaryLetter k 0)
    simpa [binaryLetterToWord] using h0
  have hwt : letterWeight (1 : Fin 2) (zeroLetter 2 k (by decide)).vec = 0 := by
    rw [letterWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [zeroLetter_vec]
    decide
  rw [h1, orderedLetterEquivFin_two, hwt]

private theorem sum_finVT_seqRow_two {k n : ℕ} (c : OrderedSeq 2 k n) :
    ∑ i : Fin k, finVT (seqRow c i) =
      ∑ j : Fin n, (j.val + 1) * (binaryLetterToWord k (c j)).val := by
  simp only [finVT_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binaryLetterToWord_val, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [seqRow_apply]

/-- Systematic encoder `enc_1cdcc` (`Algorithm 1`) mapping `x : OrderedSeq 2 k (n - m)` into
`codeOneCDCC k n a`, where $m = \lceil \log_{k+1}(n+1) \rceil$. -/
noncomputable def encOneCDCC (k n a : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (x : OrderedSeq 2 k (n - oneCDCCRedundancyLen k n)) : OrderedSeq 2 k n :=
  let m := oneCDCCRedundancyLen k n
  let S := Finset.univ.image (oneCDCCParityPos k n hk hn)
  let infoIso := (Finset.univ \ S).orderIsoOfFin (card_oneCDCCInfoFinset k n hk hn)
  let parityIso := S.orderIsoOfFin (by
    rw [Finset.card_image_of_injective Finset.univ (oneCDCCParityPos k n hk hn).injective,
      Finset.card_univ, Fintype.card_fin])
  let c₀ : OrderedSeq 2 k n := fun j ↦
    if hj : j ∈ S then zeroLetter 2 k (by decide)
    else x (infoIso.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  let syn0 : ZMod (n + 1) :=
    ∑ j : Fin n, ((j.val + 1 : ℕ) : ZMod (n + 1)) * (binaryLetterToWord k (c₀ j)).val
  let d : ℕ := ((a : ZMod (n + 1)) - syn0).val
  fun j ↦
    if hj : j ∈ S then
      wordToBinaryLetter k (expanSeq (k + 1) m (Nat.succ_pos k) d (parityIso.symm ⟨j, hj⟩))
    else c₀ j

private lemma parityIso_symm_parityPos (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (r : Fin (oneCDCCRedundancyLen k n)) :
    let S := Finset.univ.image (oneCDCCParityPos k n hk hn)
    (S.orderIsoOfFin (by
      rw [Finset.card_image_of_injective Finset.univ (oneCDCCParityPos k n hk hn).injective,
        Finset.card_univ, Fintype.card_fin])).symm
      ⟨oneCDCCParityPos k n hk hn r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ = r := by
  let S := Finset.univ.image (oneCDCCParityPos k n hk hn)
  have hcard : S.card = oneCDCCRedundancyLen k n := by
    rw [Finset.card_image_of_injective Finset.univ (oneCDCCParityPos k n hk hn).injective,
      Finset.card_univ, Fintype.card_fin]
  apply (S.orderIsoOfFin hcard).injective
  rw [(S.orderIsoOfFin hcard).apply_symm_apply]
  have heq := Finset.orderEmbOfFin_unique hcard
    (fun r' ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r'))
    (oneCDCCParityPos k n hk hn).strictMono
  exact Subtype.ext ((congrFun heq r).trans (Finset.coe_orderIsoOfFin_apply S hcard r).symm)

/-- Systematicity of `Algorithm 1`: `encOneCDCC` equals `x` at all non-parity positions
`oneCDCCInfoPos`. -/
theorem encOneCDCC_infoPos {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (x : OrderedSeq 2 k (n - oneCDCCRedundancyLen k n))
    (u : Fin (n - oneCDCCRedundancyLen k n)) :
    encOneCDCC k n a hk hn x (oneCDCCInfoPos k n hk hn u) = x u := by
  have hnot : oneCDCCInfoPos k n hk hn u ∉ Finset.univ.image (oneCDCCParityPos k n hk hn) := by
    rw [Finset.mem_image]
    rintro ⟨r, _, hr⟩
    exact oneCDCCInfoPos_not_mem_parity hk hn u r hr.symm
  dsimp only [encOneCDCC]
  rw [dite_eq_right hnot, dite_eq_right hnot]
  let S := Finset.univ.image (oneCDCCParityPos k n hk hn)
  let infoIso := (Finset.univ \ S).orderIsoOfFin (card_oneCDCCInfoFinset k n hk hn)
  have hsymm : infoIso.symm ⟨oneCDCCInfoPos k n hk hn u,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ = u := by
    apply infoIso.injective; rw [infoIso.apply_symm_apply]; rfl
  rw [hsymm]

/-- Injectivity of the systematic encoder `encOneCDCC`. -/
theorem encOneCDCC_injective {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Function.Injective (encOneCDCC k n a hk hn) := by
  intro x₁ x₂ h
  ext u i
  have hu := congrFun h (oneCDCCInfoPos k n hk hn u)
  rw [encOneCDCC_infoPos, encOneCDCC_infoPos] at hu
  exact congrArg Fin.val (congrArg (fun σ : OrderedLetter 2 k ↦ σ.vec i) hu)

/-- **Proposition 5.1** (`alg_1cdcc`, membership): every codeword produced by `encOneCDCC`
belongs to `codeOneCDCC k n a`. -/
theorem encOneCDCC_mem_codeOneCDCC {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (x : OrderedSeq 2 k (n - oneCDCCRedundancyLen k n)) :
    encOneCDCC k n a hk hn x ∈ codeOneCDCC k n a := by
  rw [mem_codeOneCDCC_iff, sum_finVT_seqRow_two]
  let m := oneCDCCRedundancyLen k n
  let S := Finset.univ.image (oneCDCCParityPos k n hk hn)
  let infoIso := (Finset.univ \ S).orderIsoOfFin (card_oneCDCCInfoFinset k n hk hn)
  let c₀ : OrderedSeq 2 k n := fun j ↦
    if hj : j ∈ S then zeroLetter 2 k (by decide)
    else x (infoIso.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  let syn0 : ZMod (n + 1) :=
    ∑ j : Fin n, ((j.val + 1 : ℕ) : ZMod (n + 1)) * (binaryLetterToWord k (c₀ j)).val
  let d : ℕ := ((a : ZMod (n + 1)) - syn0).val
  let c := encOneCDCC k n a hk hn x
  have hsyn0_split :
      syn0 = ∑ j ∈ Finset.univ \ S,
        ((j.val + 1 : ℕ) : ZMod (n + 1)) * ((binaryLetterToWord k (c₀ j)).val : ZMod (n + 1)) := by
    dsimp only [syn0]
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS0 : ∑ j ∈ S, ((j.val + 1 : ℕ) : ZMod (n + 1)) *
        ((binaryLetterToWord k (c₀ j)).val : ZMod (n + 1)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hcz : c₀ j = zeroLetter 2 k (by decide) := dite_eq_left hj
        rw [hcz, ← wordToBinaryLetter_zero, binaryLetterToWord_wordToBinaryLetter]; simp
    rw [hS0, add_zero]
  have hc_parity : ∀ r : Fin m,
      (binaryLetterToWord k (c (oneCDCCParityPos k n hk hn r))).val =
        (expanSeq (k + 1) m (Nat.succ_pos k) d r).val := fun r ↦ by
    have hmem : oneCDCCParityPos k n hk hn r ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hc_eq : c (oneCDCCParityPos k n hk hn r) =
        wordToBinaryLetter k (expanSeq (k + 1) m (Nat.succ_pos k) d r) := by
      dsimp only [c, encOneCDCC]
      rw [dite_eq_left hmem, parityIso_symm_parityPos]
    rw [hc_eq, binaryLetterToWord_wordToBinaryLetter]
  have hd_lt : d < (k + 1) ^ m :=
    lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_pow_clog (by omega) (n + 1))
  have hsum_S : (∑ j ∈ S, (j.val + 1) * (binaryLetterToWord k (c j)).val) = d := by
    rw [Finset.sum_image (f := fun j ↦ (j.val + 1) * (binaryLetterToWord k (c j)).val)
      (g := oneCDCCParityPos k n hk hn)
      (fun r₁ _ r₂ _ h ↦ (oneCDCCParityPos k n hk hn).injective h)]
    have h2 :
        (∑ r : Fin m, ((oneCDCCParityPos k n hk hn r).val + 1) *
          (binaryLetterToWord k (c (oneCDCCParityPos k n hk hn r))).val) =
          expanDecode (k + 1) m (expanSeq (k + 1) m (Nat.succ_pos k) d) := by
      rw [expanDecode_def]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [oneCDCCParityPos_val, hc_parity r, mul_comm]
    rw [h2, expanDecode_expanSeq (Nat.succ_pos k) m d hd_lt]
  change (((∑ j : Fin n, (j.val + 1) * (binaryLetterToWord k (c j)).val : ℕ) : ZMod (n + 1))) = a
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hsum_S, Nat.cast_add, Nat.cast_sum]
  have hinfo_sum :
      (∑ j ∈ Finset.univ \ S,
        (((j.val + 1) * (binaryLetterToWord k (c j)).val : ℕ) : ZMod (n + 1))) = syn0 := by
    rw [hsyn0_split]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hceq : c j = c₀ j := by
      dsimp only [c, c₀, encOneCDCC]
      rw [dite_eq_right hnot, dite_eq_right hnot]
    rw [hceq, Nat.cast_mul]
  rw [hinfo_sum, ZMod.natCast_zmod_val]
  ring

/-- Computable decoder `dec_1cdcc` for `encOneCDCC` recovering the information word `x` from a
received `k`-tuple of channel outputs `y : Fin k → List (Fin 2)` after up to one deletion. -/
noncomputable def decOneCDCC (k n a : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (y : Fin k → List (Fin 2)) : Option (OrderedSeq 2 k (n - oneCDCCRedundancyLen k n)) :=
  let deletedRows := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  if deletedRows.card = 0 then
    if hlen : ∀ i : Fin k, (y i).length = n then
      let cols : Fin (n - oneCDCCRedundancyLen k n) → Fin k → Fin 2 :=
        fun u i ↦ listToFinSeq (y i) (hlen i) (oneCDCCInfoPos k n hk hn u)
      if hmono : ∀ u, Monotone (cols u) then some (fun u ↦ ⟨cols u, hmono u⟩) else none
    else none
  else if h1 : deletedRows.card = 1 then
    let i₀ := Classical.choose (Finset.card_eq_one.mp h1)
    if hlen0 : (y i₀).length = n - 1 then
      if hlen_other : ∀ i : Fin k, i ≠ i₀ → (y i).length = n then
        let otherRow (i : Fin k) (hi : i ≠ i₀) : Fin n → Fin 2 :=
          listToFinSeq (y i) (hlen_other i hi)
        let synRest : ZMod (n + 1) :=
          ∑ i ∈ Finset.univ.attach,
            if hne : i.1 ≠ i₀ then (finVT (otherRow i.1 hne) : ZMod (n + 1)) else 0
        let row₀ : Fin n → Fin 2 :=
          vtDecodeMod (n + 1) n ((a : ZMod (n + 1)) - synRest) (listToFinSeq (y i₀) hlen0)
        let rows : Fin k → Fin n → Fin 2 := fun i ↦
          if hne : i = i₀ then row₀ else otherRow i hne
        let cols : Fin (n - oneCDCCRedundancyLen k n) → Fin k → Fin 2 :=
          fun u i ↦ rows i (oneCDCCInfoPos k n hk hn u)
        if hmono : ∀ u, Monotone (cols u) then some (fun u ↦ ⟨cols u, hmono u⟩) else none
      else none
    else none
  else none

/-- **Proposition 5.1** (`alg_1cdcc`, decoding correctness): `decOneCDCC` recovers `some x` from
any `y` obtained by a total of one deletion (or zero deletions) from `encOneCDCC k n a hk hn x`. -/
theorem decOneCDCC_encOneCDCC {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (x : OrderedSeq 2 k (n - oneCDCCRedundancyLen k n)) (y : Fin k → List (Fin 2))
    (hcard : (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ 1)
    (hy : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow (encOneCDCC k n a hk hn x) i)) ∧
      ((y i).length = n ∨ (y i).length = n - 1)) :
    decOneCDCC k n a hk hn y = some x := by
  classical
  let c := encOneCDCC k n a hk hn x
  let deletedRows := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have hc_mem : c ∈ codeOneCDCC k n a := encOneCDCC_mem_codeOneCDCC hk hn x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hlen : ∀ i : Fin k, (y i).length = n := fun i ↦ by
      have hge : n ≤ (y i).length := not_lt.mp fun hlt ↦
        (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact le_antisymm ((hy i).1.length_le.trans (by rw [List.length_ofFn])) hge
    have hcols : ∀ u i, listToFinSeq (y i) (hlen i) (oneCDCCInfoPos k n hk hn u) =
        (x u).vec i := fun u i ↦ by
      have hrow : listToFinSeq (y i) (hlen i) = seqRow c i := eq_of_listOfFn_eq (by
        rw [listOfFn_listToFinSeq]
        exact (hy i).1.eq_of_length_le (by rw [List.length_ofFn, hlen i]))
      rw [hrow, seqRow_apply]
      dsimp only [c]
      rw [encOneCDCC_infoPos]
    have hmono : ∀ u, Monotone (fun i ↦ listToFinSeq (y i) (hlen i)
        (oneCDCCInfoPos k n hk hn u)) := fun u i₁ i₂ hii ↦ by
      dsimp only; rw [hcols u i₁, hcols u i₂]; exact (x u).mono hii
    dsimp only [decOneCDCC]
    rw [ite_eq_left h0, dite_eq_left hlen, dite_eq_left hmono]
    exact congrArg some (funext fun u ↦ OrderedLetter.ext (funext fun i ↦ hcols u i))
  · have hne0 : deletedRows.card ≠ 0 := by dsimp only [deletedRows]; omega
    have hi₀_spec := Classical.choose_spec (Finset.card_eq_one.mp h1)
    set i₀ := Classical.choose (Finset.card_eq_one.mp h1)
    have hlen0 : (y i₀).length = n - 1 := by
      have hi₀_mem : i₀ ∈ deletedRows := by
        dsimp only [deletedRows]; rw [hi₀_spec]; exact Finset.mem_singleton_self i₀
      have hlt : (y i₀).length < n := (Finset.mem_filter.mp hi₀_mem).2
      rcases (hy i₀).2 with heq | hsub <;> [omega; exact hsub]
    have hlen_other : ∀ i : Fin k, i ≠ i₀ → (y i).length = n := fun i hne ↦ by
      have hge : n ≤ (y i).length := not_lt.mp fun hlt ↦ by
        have him : i ∈ deletedRows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        dsimp only [deletedRows] at him
        rw [hi₀_spec, Finset.mem_singleton] at him
        exact hne him
      exact le_antisymm ((hy i).1.length_le.trans (by rw [List.length_ofFn])) hge
    have hother_eq : ∀ (i : Fin k) (hi : i ≠ i₀),
        listToFinSeq (y i) (hlen_other i hi) = seqRow c i := fun i hi ↦
      eq_of_listOfFn_eq (by
        rw [listOfFn_listToFinSeq]
        exact (hy i).1.eq_of_length_le (by rw [List.length_ofFn, hlen_other i hi]))
    let synRest : ZMod (n + 1) := ∑ i ∈ (Finset.univ : Finset (Fin k)).attach,
      if hne : i.1 ≠ i₀ then (finVT (listToFinSeq (y i.1) (hlen_other i.1 hne)) : ZMod (n + 1))
      else 0
    have hsynRest : synRest = ∑ i ∈ Finset.univ.erase i₀, (finVT (seqRow c i) : ZMod (n + 1)) := by
      have hsub1 : synRest =
          ∑ i : Fin k, if i ≠ i₀ then (finVT (seqRow c i) : ZMod (n + 1)) else 0 := by
        rw [← Finset.sum_attach (Finset.univ : Finset (Fin k))
          (fun i ↦ if i ≠ i₀ then (finVT (seqRow c i) : ZMod (n + 1)) else 0)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hne : i.1 ≠ i₀
        · simp [hne, hother_eq i.1 hne]
        · simp [hne]
      rw [hsub1, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp [Finset.mem_erase, Finset.mem_filter]) fun _ _ ↦ rfl
    have ha_target : (finVT (seqRow c i₀) : ZMod (n + 1)) =
        (a : ZMod (n + 1)) -
          ∑ i ∈ Finset.univ.erase i₀, (finVT (seqRow c i) : ZMod (n + 1)) := by
      have hmem := mem_codeOneCDCC_iff.mp hc_mem
      push_cast at hmem
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmem
      exact eq_sub_of_add_eq hmem
    obtain ⟨d, hd⟩ := sublist_ofFn_length_sub_one hn (hy i₀).1 hlen0
    have hdel0 : TauCeti.deleteAt (seqRow c i₀) d = listToFinSeq (y i₀) hlen0 :=
      eq_of_listOfFn_eq (by rw [listOfFn_listToFinSeq, hd])
    have hrow0 : vtDecodeMod (n + 1) n ((a : ZMod (n + 1)) - synRest)
        (listToFinSeq (y i₀) hlen0) = seqRow c i₀ := by
      rw [hsynRest]; exact vtDecodeMod_eq hn (Nat.lt_succ_self n) ha_target hdel0
    let rows : Fin k → Fin n → Fin 2 := fun i ↦
      if hne : i = i₀ then vtDecodeMod (n + 1) n ((a : ZMod (n + 1)) - synRest)
        (listToFinSeq (y i₀) hlen0)
      else listToFinSeq (y i) (hlen_other i hne)
    have hcols : ∀ u i, rows i (oneCDCCInfoPos k n hk hn u) = (x u).vec i := fun u i ↦ by
      have hrows : rows i = seqRow c i := by
        by_cases heq : i = i₀
        · subst heq; simp [rows, hrow0]
        · simp [rows, heq, hother_eq i heq]
      rw [hrows, seqRow_apply]
      dsimp only [c]
      rw [encOneCDCC_infoPos]
    have hmono : ∀ u, Monotone (fun i ↦ rows i (oneCDCCInfoPos k n hk hn u)) :=
      fun u i₁ i₂ hii ↦ by dsimp only; rw [hcols u i₁, hcols u i₂]; exact (x u).mono hii
    dsimp only [decOneCDCC]
    rw [ite_eq_right hne0, dite_eq_left h1, dite_eq_left hlen0, dite_eq_left hlen_other,
      dite_eq_left hmono]
    exact congrArg some (funext fun u ↦ OrderedLetter.ext (funext fun i ↦ hcols u i))

/-- **Proposition 5.1** (`alg_1cdcc`, redundancy): the image of `encOneCDCC` has exact redundancy
$\lceil \log_{k+1}(n + 1) \rceil$. -/
theorem codeRedundancy_image_encOneCDCC {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    codeRedundancy 2 k n (Finset.univ.image (encOneCDCC k n a hk hn)) =
      (Nat.ceil (Real.logb (k + 1 : ℝ) (n + 1 : ℝ)) : ℝ) := by
  have hcard : (Finset.univ.image (encOneCDCC k n a hk hn)).card =
      (k + 1) ^ (n - oneCDCCRedundancyLen k n) := by
    rw [Finset.card_image_of_injective _ (encOneCDCC_injective hk hn), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, card_orderedLetter 2 k (by decide), alphabetSize_two]
  have hm_le : oneCDCCRedundancyLen k n ≤ n := oneCDCCRedundancyLen_le k n hk hn
  have hk1 : (1 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  rw [codeRedundancy_def, alphabetSize_two, hcard]
  have hsplit : (k + 1 : ℝ) ^ n / ((k + 1 : ℝ) ^ (n - oneCDCCRedundancyLen k n)) =
      (k + 1 : ℝ) ^ oneCDCCRedundancyLen k n := by
    have hne : (k + 1 : ℝ) ^ (n - oneCDCCRedundancyLen k n) ≠ 0 := by positivity
    rw [div_eq_iff hne, ← pow_add, Nat.add_sub_cancel' hm_le]
  push_cast
  rw [hsplit, Real.logb_pow, Real.logb_self_eq_one hk1, mul_one,
    oneCDCCRedundancyLen_def, ← natCeil_logb_eq_clog (by omega) (by omega)]
  push_cast
  rfl

end Algorithm1

/-! ### 5. Binary `t-(1,...,1)`-CDCC (Theorem 5.2) -/

section Theorem52

/-- Binary $t$-$(1,\dots,1)$-CDCC modulo prime $p > \max\{k - 1, n\}$:
$\{\mathbf{c} \in \Phi_{2,k}^n : \sum_{i=1}^k i^j \mathrm{vt}(\mathbf{c}_i) \equiv a_j \pmod{p},\
0 \le j < t\}$. -/
def codeTwoT1CDCC (k n t p : ℕ) (a : Fin t → ZMod p) : Finset (OrderedSeq 2 k n) :=
  Finset.univ.filter fun c ↦
    ∀ j : Fin t,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (finVT (seqRow c i) : ZMod p) = a j

@[simp]
theorem mem_codeTwoT1CDCC_iff {k n t p : ℕ} {a : Fin t → ZMod p} {c : OrderedSeq 2 k n} :
    c ∈ codeTwoT1CDCC k n t p a ↔
      ∀ j : Fin t,
        ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (finVT (seqRow c i) : ZMod p) = a j := by
  simp only [codeTwoT1CDCC, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Theorem 5.2** (`thm_t1cdcc`, error correction): for $n \ge 1$ and prime
$p > \max\{k - 1, n\}$ (in particular $2 \le t \le k$ and $n \ge 3$), `codeTwoT1CDCC k n t p a` is
a $t$-$(1, \dots, 1)$-CDCC. -/
theorem isTChannelDelCDCC_codeTwoT1CDCC {k n t p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hpm : max (k - 1) n < p) (a : Fin t → ZMod p) :
    IsTChannelDelCDCC (fun _ : Fin t ↦ 1) (codeTwoT1CDCC k n t p a) := by
  classical
  have hpk : k ≤ p := by omega
  have hpn : n < p := lt_of_le_of_lt (le_max_right _ _) hpm
  rw [isTChannelDelCDCC_ones_iff hn]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard, hy₁⟩ ⟨_, hy₂⟩
  rw [mem_codeTwoT1CDCC_iff] at hc₁ hc₂
  let S := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have h_undel : ∀ i ∉ S, seqRow c₁ i = seqRow c₂ i := fun i hi ↦
    undeleted_rows_eq_of_sublist (fun j ↦ (hy₁ j).1) (fun j ↦ (hy₂ j).1)
      (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have hvt_all := vandermonde_eq_of_first_powers hp hpk hcard
    (fun i hi ↦ by rw [h_undel i hi])
    (fun j ↦ (hc₁ j).trans (hc₂ j).symm)
  refine OrderedSeq.ext_rows fun i ↦ ?_
  by_cases hi : i ∈ S
  · have hlt : (y i).length < n := (Finset.mem_filter.mp hi).2
    have hlen : (y i).length = n - 1 := by rcases (hy₁ i).2 with heq | hsub <;> [omega; exact hsub]
    obtain ⟨d₁, hd₁⟩ := sublist_ofFn_length_sub_one hn (hy₁ i).1 hlen
    obtain ⟨d₂, hd₂⟩ := sublist_ofFn_length_sub_one hn (hy₂ i).1 hlen
    exact vt_single_deletion_unique_mod hn hpn (hvt_all i)
      (eq_of_listOfFn_eq (hd₁.symm.trans hd₂))
  · exact h_undel i hi

/-- **Theorem 5.2** (`thm_t1cdcc`, redundancy bound): there exists $0 \le a_0, \dots, a_{t-1} < p$
such that `codeTwoT1CDCC k n t p a` has redundancy at most $t \log_{k+1}(p)$. -/
theorem exists_codeTwoT1CDCC_redundancy_le {k n t p : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp : p.Prime) (hpm : max (k - 1) n < p) :
    ∃ a : Fin t → Fin p,
      IsTChannelDelCDCC (fun _ : Fin t ↦ 1) (codeTwoT1CDCC k n t p (fun j ↦ (a j).val)) ∧
      0 < (codeTwoT1CDCC k n t p (fun j ↦ (a j).val)).card ∧
      codeRedundancy 2 k n (codeTwoT1CDCC k n t p (fun j ↦ (a j).val)) ≤
        (t : ℝ) * Real.logb (k + 1 : ℝ) (p : ℝ) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  let f : OrderedSeq 2 k n → Fin t → ZMod p := fun c j ↦
    ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (finVT (seqRow c i) : ZMod p)
  obtain ⟨aZ, hpos, hred⟩ :=
    exists_codeRedundancy_le_of_partition (q := 2) (k := k) (n := n) (by decide) hk f
  let a : Fin t → Fin p := fun j ↦ ⟨(aZ j).val, ZMod.val_lt (aZ j)⟩
  have ha_eq : (fun j : Fin t ↦ ((a j).val : ZMod p)) = aZ := funext fun j ↦ by simp [a]
  have hCeq : codeTwoT1CDCC k n t p (fun j ↦ (a j).val) =
      Finset.univ.filter fun c : OrderedSeq 2 k n ↦ f c = aZ := by
    ext c; simp [mem_codeTwoT1CDCC_iff, f, funext_iff, ← ha_eq]
  refine ⟨a, isTChannelDelCDCC_codeTwoT1CDCC hn hp hpm _, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]
    have hcard : Fintype.card (Fin t → ZMod p) = p ^ t := by simp [ZMod.card]
    rw [hcard, alphabetSize_two] at hred
    push_cast at hred
    have hlog : Real.logb (k + 1 : ℝ) ((p : ℝ) ^ t) =
        (t : ℝ) * Real.logb (k + 1 : ℝ) (p : ℝ) := Real.logb_pow _ _ _
    linarith [hred, hlog]

end Theorem52

end Papers.arxiv_2602_16406
