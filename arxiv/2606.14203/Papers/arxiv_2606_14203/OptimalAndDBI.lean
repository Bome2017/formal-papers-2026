module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "Practical
   Low-Weight Codes for Energy-Efficient Bus Encoding", arXiv:2606.14203 (v1),
   https://arxiv.org/abs/2606.14203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14203.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal Write-Efficient Memory Bound and Data Bus Inversion

Formalization of the general differential bus-encoding framework, the information-theoretic optimal
$(k, b)$ minimum-weight codebook bound, the Data Bus Inversion (DBI) single-bit scheme, and exact
special-parameter evaluations.

## Main declarations

- `dUnc`, `expectedDist`, `bitFlipSaving`: uncoded baseline $k / 2$, uniform average bit-flip
  distance, and normalized bit-flip savings.
- `dMax`, `pOpt`, `dOpt`: sphere-packing weight threshold, optimal transition-weight PMF, and
  optimal expected Hamming distance $D_{\mathrm{opt}}(k, b)$.
- `OptCodebook`, `exists_optCodebook`, `optEncode`, `optDecode`: existence, invertibility, and
  expectation evaluation of an optimal $2^k$-codebook.
- `dOpt_le_expectedDist_codebook`: information-theoretic optimality lower bound over all injective
  differential codebooks.
- `dbiEncode`, `dbiDecode`, `dDBI`, `dMax_one_eq_ceil_half`, `expectedDist_dbiEncode_eq_dDBI`:
  Data Bus Inversion ($b = 1$) invertibility and proof that
  $D_{\mathrm{DBI}}(k) = D_{\mathrm{opt}}(k, 1)$.
- `dOpt_zero`, `dOpt_maxRedundancy`, `dOpt_golay_point`: exact evaluations for uncoded ($b = 0$),
  maximum-redundancy PPM ($b = 2^k - 1 - k$), and the $(23, 12)$ Golay point ($k = 11, b = 12$).

## Source correspondence

- General framework and uncoded baseline: `submittedICC2026Final.tex`, `subsec:GenFrame`.
- Optimal $(k, b)$ bound: `submittedICC2026Final.tex`, `subsec:Bound`.
- Data Bus Inversion ($b = 1$): `submittedICC2026Final.tex`, `subsec:Singleinv`.
- Special-parameter evaluations: `submittedICC2026Final.tex`, `sec:NumericalResults`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14203

/-! ### Uncoded Baseline and Bit-Flip Savings -/

/-- Uncoded expected Hamming distance $k / 2$ for $k$-bit uniform i.i.d. data words. -/
noncomputable def dUnc (k : ℕ) : ℝ := (k : ℝ) / 2

theorem dUnc_def (k : ℕ) : dUnc k = (k : ℝ) / 2 := by
  unfold dUnc
  rfl

/-- Uniform expected Hamming distance between consecutive encoded messages over `(x, u)`. -/
noncomputable def expectedDist {k b : ℕ} (enc : Word (k + b) → Word k → Word (k + b)) : ℝ :=
  (∑ x : Word (k + b), ∑ u : Word k, (hammingDist (enc x u) x : ℝ)) /
    ((2 : ℝ) ^ (k + b) * (2 : ℝ) ^ k)

theorem expectedDist_def {k b : ℕ} (enc : Word (k + b) → Word k → Word (k + b)) :
    expectedDist enc =
      (∑ x : Word (k + b), ∑ u : Word k, (hammingDist (enc x u) x : ℝ)) /
        ((2 : ℝ) ^ (k + b) * (2 : ℝ) ^ k) := by
  unfold expectedDist
  rfl

/-- Normalized bit-flip savings $1 - D / (k / 2)$ relative to the uncoded baseline. -/
noncomputable def bitFlipSaving (d k : ℝ) : ℝ := 1 - d / (k / 2)

theorem bitFlipSaving_def (d k : ℝ) : bitFlipSaving d k = 1 - d / (k / 2) := by
  unfold bitFlipSaving
  rfl

theorem bitFlipSaving_eq (d : ℝ) (k : ℕ) : bitFlipSaving d k = 1 - d / dUnc k := by
  unfold bitFlipSaving dUnc
  rfl

private lemma two_mul_sum_range_choose_mul (k : ℕ) :
    2 * ∑ d ∈ Finset.range (k + 1), k.choose d * d = k * 2 ^ k := by
  have hrefl :
      ∑ d ∈ Finset.range (k + 1), k.choose d * d =
        ∑ d ∈ Finset.range (k + 1), k.choose (k - d) * (k - d) := by
    rw [← Finset.sum_range_reflect (fun d ↦ k.choose d * d) (k + 1)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    simp
  calc
    2 * ∑ d ∈ Finset.range (k + 1), k.choose d * d
      = ∑ d ∈ Finset.range (k + 1), k.choose d * d +
          ∑ d ∈ Finset.range (k + 1), k.choose (k - d) * (k - d) := by
        rw [two_mul, hrefl]
    _ = ∑ d ∈ Finset.range (k + 1), (k.choose d * d + k.choose (k - d) * (k - d)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ d ∈ Finset.range (k + 1), k.choose d * k := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [Nat.choose_symm hdk, ← Nat.mul_add, Nat.add_sub_of_le hdk]
    _ = (∑ d ∈ Finset.range (k + 1), k.choose d) * k := by
        rw [Finset.sum_mul]
    _ = k * 2 ^ k := by
        rw [Nat.sum_range_choose, Nat.mul_comm]

private lemma sum_word_hammingDist (n : ℕ) (x : Word n) :
    (∑ y : Word n, (hammingDist y x : ℝ)) = (n : ℝ) * (2 : ℝ) ^ n / 2 := by
  have hpart :
      ∑ y : Word n, hammingDist y x =
        ∑ d ∈ Finset.range (n + 1),
          ∑ y ∈ Finset.univ.filter (fun y : Word n ↦ hammingDist y x = d), hammingDist y x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext y
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      refine ⟨hammingDist y x, ?_, rfl⟩
      have hle : hammingDist y x ≤ n := by
        simpa using @hammingDist_le_card_fintype (Fin n) (fun _ ↦ ZMod 2) _ _ y x
      exact Nat.lt_succ_of_le hle
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
  have hnat : ∑ y : Word n, hammingDist y x = ∑ d ∈ Finset.range (n + 1), n.choose d * d := by
    rw [hpart]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hinner :
        ∑ y ∈ Finset.univ.filter (fun y : Word n ↦ hammingDist y x = d), hammingDist y x =
          ∑ _y ∈ Finset.univ.filter (fun y : Word n ↦ hammingDist y x = d), d := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      exact (Finset.mem_filter.mp hy).2
    rw [hinner, Finset.sum_const, smul_eq_mul, card_hammingDist_eq]
  have h2 : 2 * (∑ y : Word n, (hammingDist y x : ℝ)) = (n : ℝ) * (2 : ℝ) ^ n := by
    have h2nat : 2 * ∑ y : Word n, hammingDist y x = n * 2 ^ n := by
      rw [hnat]
      exact two_mul_sum_range_choose_mul n
    exact_mod_cast h2nat
  linarith

/-- For uncoded transmission ($b = 0$), the expected Hamming distance equals $k / 2$. -/
theorem expectedDist_uncoded (k : ℕ) :
    expectedDist
      (fun (_ : Word (k + 0)) (u : Word k) ↦ appendWord u (fun i ↦ Fin.elim0 i)) =
    dUnc k := by
  rw [expectedDist_def, dUnc_def]
  have hinner : ∀ x : Word (k + 0),
      (∑ u : Word k,
        (hammingDist (appendWord u (fun i ↦ Fin.elim0 i)) x : ℝ)) =
      ∑ y : Word (k + 0), (hammingDist y x : ℝ) := by
    intro x
    refine Finset.sum_bij (fun (u : Word k) _ ↦ appendWord u (fun i ↦ Fin.elim0 i))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro u₁ _ u₂ _ hEq
      have hL := congrArg splitLeft hEq
      simpa using hL
    · intro y _
      refine ⟨splitLeft y, Finset.mem_univ _, ?_⟩
      have hR : splitRight y = fun i ↦ Fin.elim0 i := by
        ext i
        exact Fin.elim0 i
      rw [← hR, appendWord_split]
  simp_rw [hinner, sum_word_hammingDist (k + 0)]
  rw [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul]
  push_cast
  have hpow0 : (2 : ℝ) ^ (k + 0) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpowk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow0, hpowk]
  ring

/-! ### Optimal $(k, b)$ Sphere-Packing Bound -/

private lemma exists_le_sum_range_choose (k b : ℕ) :
    ∃ d : ℕ, 2 ^ k ≤ ∑ i ∈ Finset.range (d + 1), (k + b).choose i := by
  refine ⟨k + b, ?_⟩
  rw [Nat.sum_range_choose (k + b)]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b)

/-- Minimum maximum-weight threshold $d_{\max}(k, b)$ such that
$\sum_{i=0}^{d_{\max}} \binom{k+b}{i} \ge 2^k$. -/
def dMax (k b : ℕ) : ℕ :=
  Nat.find (exists_le_sum_range_choose k b)

theorem dMax_spec (k b : ℕ) :
    2 ^ k ≤ ∑ i ∈ Finset.range (dMax k b + 1), (k + b).choose i :=
  Nat.find_spec (exists_le_sum_range_choose k b)

theorem dMax_min {k b d : ℕ}
    (hd : 2 ^ k ≤ ∑ i ∈ Finset.range (d + 1), (k + b).choose i) :
    dMax k b ≤ d :=
  Nat.find_min' (exists_le_sum_range_choose k b) hd

theorem sum_range_dMax_lt (k b : ℕ) :
    ∑ i ∈ Finset.range (dMax k b), (k + b).choose i < 2 ^ k := by
  cases h : dMax k b with
  | zero =>
    simp
  | succ m =>
    have hnot : ¬ (2 ^ k ≤ ∑ i ∈ Finset.range (m + 1), (k + b).choose i) := by
      have hlt : m < dMax k b := by omega
      exact Nat.find_min (exists_le_sum_range_choose k b) hlt
    omega

theorem dMax_eq_of_bounds {k b d : ℕ}
    (hlo : ∑ i ∈ Finset.range d, (k + b).choose i < 2 ^ k)
    (hhi : 2 ^ k ≤ ∑ i ∈ Finset.range (d + 1), (k + b).choose i) :
    dMax k b = d := by
  apply le_antisymm (dMax_min hhi)
  by_contra hlt
  push Not at hlt
  have hsub : ∑ i ∈ Finset.range (dMax k b + 1), (k + b).choose i ≤
      ∑ i ∈ Finset.range d, (k + b).choose i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hlt))
      (fun _ _ _ ↦ Nat.zero_le _)
  have hspec := dMax_spec k b
  omega

/-- Optimal Hamming-weight probability mass function $p_{\mathrm{opt}}(d)$ for parameters $(k, b)$.
-/
noncomputable def pOpt (k b d : ℕ) : ℝ :=
  if d < dMax k b then ((k + b).choose d : ℝ) / (2 : ℝ) ^ k
  else if d = dMax k b then
    1 - (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) / (2 : ℝ) ^ k
  else 0

theorem pOpt_def (k b d : ℕ) :
    pOpt k b d =
      if d < dMax k b then ((k + b).choose d : ℝ) / (2 : ℝ) ^ k
      else if d = dMax k b then
        1 - (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) / (2 : ℝ) ^ k
      else 0 := by
  unfold pOpt
  rfl

theorem pOpt_of_lt {k b d : ℕ} (hd : d < dMax k b) :
    pOpt k b d = ((k + b).choose d : ℝ) / (2 : ℝ) ^ k := by
  rw [pOpt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]

theorem pOpt_of_eq (k b : ℕ) :
    pOpt k b (dMax k b) =
      1 - (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) / (2 : ℝ) ^ k := by
  rw [pOpt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem pOpt_of_gt {k b d : ℕ} (hd : dMax k b < d) :
    pOpt k b d = 0 := by
  rw [pOpt_def]
  split_ifs with hlt heq
  · omega
  · omega
  · rfl

/-- Nonnegativity of the optimal transition-weight PMF $p_{\mathrm{opt}}(d)$. -/
theorem pOpt_nonneg (k b d : ℕ) : 0 ≤ pOpt k b d := by
  rw [pOpt_def]
  split_ifs with hlt heq
  · positivity
  · have hnat : ∑ i ∈ Finset.range (dMax k b), (k + b).choose i ≤ 2 ^ k :=
      Nat.le_of_lt (sum_range_dMax_lt k b)
    have hreal : (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    rw [sub_nonneg, div_le_one hpos]
    exact hreal
  · exact le_rfl

/-- The optimal transition-weight PMF sums to $1$ over $\{0, \dots, d_{\max}\}$. -/
theorem sum_pOpt_eq_one (k b : ℕ) :
    ∑ d ∈ Finset.range (dMax k b + 1), pOpt k b d = 1 := by
  rw [Finset.sum_range_succ, pOpt_of_eq]
  have hsum :
      ∑ d ∈ Finset.range (dMax k b), pOpt k b d =
        (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) / (2 : ℝ) ^ k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact pOpt_of_lt (Finset.mem_range.mp hd)
  rw [hsum, add_sub_cancel]

/-- Information-theoretic lower bound $D_{\mathrm{opt}}(k, b)$ on expected bit-flips. -/
noncomputable def dOpt (k b : ℕ) : ℝ :=
  (dMax k b : ℝ) -
    ∑ i ∈ Finset.range (dMax k b),
      ((dMax k b - i : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ)

theorem dOpt_def (k b : ℕ) :
    dOpt k b =
      (dMax k b : ℝ) -
        ∑ i ∈ Finset.range (dMax k b),
          ((dMax k b - i : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ) := by
  unfold dOpt
  rfl

/-- Expectation of the optimal PMF $p_{\mathrm{opt}}$ equals $D_{\mathrm{opt}}(k, b)$. -/
theorem sum_mul_pOpt_eq_dOpt (k b : ℕ) :
    ∑ d ∈ Finset.range (dMax k b + 1), (d : ℝ) * pOpt k b d = dOpt k b := by
  rw [Finset.sum_range_succ, pOpt_of_eq, dOpt_def]
  have hsum :
      ∑ d ∈ Finset.range (dMax k b), (d : ℝ) * pOpt k b d =
        ∑ i ∈ Finset.range (dMax k b),
          ((i : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [pOpt_of_lt (Finset.mem_range.mp hi)]
    ring
  have htop :
      (dMax k b : ℝ) *
          (1 - (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) / (2 : ℝ) ^ k) =
        (dMax k b : ℝ) -
          ∑ i ∈ Finset.range (dMax k b),
            ((dMax k b : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ) := by
    rw [mul_sub, mul_one, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, htop]
  have hsub :
      (∑ i ∈ Finset.range (dMax k b),
          ((i : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ)) +
        ((dMax k b : ℝ) -
          ∑ i ∈ Finset.range (dMax k b),
            ((dMax k b : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ)) =
      (dMax k b : ℝ) -
        ∑ i ∈ Finset.range (dMax k b),
          (((dMax k b : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ) -
            ((i : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Optimal $2^k$-codebook in $\mathbb{F}_2^{k+b}$ achieving minimum Hamming-weight distribution. -/
structure OptCodebook (k b : ℕ) where
  /-- Set of $2^k$ minimum-weight $(k + b)$-bit codewords. -/
  codewords : Finset (Word (k + b))
  /-- Codebook cardinality is $2^k$. -/
  card_eq : codewords.card = 2 ^ k
  /-- Every weight strictly below $d_{\max}(k, b)$ is saturated with all $\binom{k+b}{d}$ words. -/
  card_weight_lt : ∀ d < dMax k b,
    (codewords.filter (fun w ↦ hammingNorm w = d)).card = (k + b).choose d
  /-- Every codeword has Hamming weight at most $d_{\max}(k, b)$. -/
  weight_le : ∀ w ∈ codewords, hammingNorm w ≤ dMax k b

/-- Existence of an optimal $2^k$-codebook for every $(k, b)$. -/
theorem exists_optCodebook (k b : ℕ) : Nonempty (OptCodebook k b) := by
  let Slt : Finset (Word (k + b)) :=
    Finset.univ.filter (fun w : Word (k + b) ↦ hammingNorm w < dMax k b)
  let Seq : Finset (Word (k + b)) :=
    Finset.univ.filter (fun w : Word (k + b) ↦ hammingNorm w = dMax k b)
  have hSlt_card : Slt.card = ∑ d ∈ Finset.range (dMax k b), (k + b).choose d := by
    have hpart :
        Slt = (Finset.range (dMax k b)).biUnion
          (fun d ↦ Finset.univ.filter (fun w : Word (k + b) ↦ hammingNorm w = d)) := by
      ext w
      simp [Slt]
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ ↦ card_hammingNorm_eq (k + b) d
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hne (hw₁.symm.trans hw₂)
  have hSlt_lt : Slt.card < 2 ^ k := by
    rw [hSlt_card]
    exact sum_range_dMax_lt k b
  have hSeq_card : Seq.card = (k + b).choose (dMax k b) :=
    card_hammingNorm_eq (k + b) (dMax k b)
  have hrem_le : 2 ^ k - Slt.card ≤ Seq.card := by
    have hspec := dMax_spec k b
    rw [Finset.sum_range_succ] at hspec
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem_le
  have hdisj : Disjoint Slt T := by
    rw [Finset.disjoint_left]
    intro w hwS hwT
    have hwSeq := hTsub hwT
    simp only [Slt, Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hwS hwSeq
    omega
  refine ⟨⟨Slt ∪ T, ?_, ?_, ?_⟩⟩
  · rw [Finset.card_union_of_disjoint hdisj, hSlt_card, hTcard]
    omega
  · intro d hd
    have hflt :
        (Slt ∪ T).filter (fun w ↦ hammingNorm w = d) =
          Finset.univ.filter (fun w : Word (k + b) ↦ hammingNorm w = d) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Slt]
      constructor
      · exact fun h ↦ h.2
      · intro hwd
        exact ⟨Or.inl (hwd.symm ▸ hd), hwd⟩
    rw [hflt, card_hammingNorm_eq]
  · intro w hw
    rcases Finset.mem_union.mp hw with hwS | hwT
    · simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
      exact Nat.le_of_lt hwS
    · have hwSeq := hTsub hwT
      simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hwSeq
      exact Nat.le_of_eq hwSeq

private lemma optCodebook_sum_weight {k b : ℕ} (C : OptCodebook k b) :
    (∑ w ∈ C.codewords, (hammingNorm w : ℝ)) = (2 : ℝ) ^ k * dOpt k b := by
  have hpart :
      ∑ w ∈ C.codewords, hammingNorm w =
        ∑ d ∈ Finset.range (dMax k b + 1),
          ∑ w ∈ C.codewords.filter (fun w ↦ hammingNorm w = d), hammingNorm w := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hw
        exact ⟨hammingNorm w, Nat.lt_succ_of_le (C.weight_le w hw), hw, rfl⟩
      · rintro ⟨_, _, hw, _⟩
        exact hw
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      exact hne (hw₁.2.symm.trans hw₂.2)
  have htop_card :
      (C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)).card +
        ∑ i ∈ Finset.range (dMax k b), (k + b).choose i = 2 ^ k := by
    have hu :
        C.codewords.filter (fun w ↦ hammingNorm w < dMax k b) ∪
          C.codewords.filter (fun w ↦ hammingNorm w = dMax k b) = C.codewords := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hw
        have hle := C.weight_le w hw
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hw, hlt⟩
        · exact Or.inr ⟨hw, heq⟩
    have hdisj_lt_eq :
        Disjoint (C.codewords.filter (fun w ↦ hammingNorm w < dMax k b))
          (C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)) := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      omega
    have hsplit :
        (C.codewords.filter (fun w ↦ hammingNorm w < dMax k b)).card +
          (C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)).card = 2 ^ k := by
      rw [← Finset.card_union_of_disjoint hdisj_lt_eq, hu, C.card_eq]
    have hlt_card :
        (C.codewords.filter (fun w ↦ hammingNorm w < dMax k b)).card =
          ∑ i ∈ Finset.range (dMax k b), (k + b).choose i := by
      have hb :
          C.codewords.filter (fun w ↦ hammingNorm w < dMax k b) =
            (Finset.range (dMax k b)).biUnion
              (fun d ↦ C.codewords.filter (fun w ↦ hammingNorm w = d)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hw, hlt⟩
          exact ⟨hammingNorm w, hlt, hw, rfl⟩
        · rintro ⟨d, hd, hw, rfl⟩
          exact ⟨hw, hd⟩
      rw [hb, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        exact C.card_weight_lt d (Finset.mem_range.mp hd)
      · intro d₁ _ d₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_filter] at hw₁ hw₂
        exact hne (hw₁.2.symm.trans hw₂.2)
    omega
  have hnat :
      ∑ w ∈ C.codewords, hammingNorm w =
        (∑ d ∈ Finset.range (dMax k b), (k + b).choose d * d) +
          (C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)).card * dMax k b := by
    rw [hpart, Finset.sum_range_succ]
    have hcongr_d : ∀ d ∈ Finset.range (dMax k b + 1),
        ∑ w ∈ C.codewords.filter (fun w ↦ hammingNorm w = d), hammingNorm w =
          (C.codewords.filter (fun w ↦ hammingNorm w = d)).card * d := by
      intro d _
      have hinner :
          ∑ w ∈ C.codewords.filter (fun w ↦ hammingNorm w = d), hammingNorm w =
            ∑ _w ∈ C.codewords.filter (fun w ↦ hammingNorm w = d), d := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        exact (Finset.mem_filter.mp hw).2
      rw [hinner, Finset.sum_const, smul_eq_mul]
    rw [hcongr_d (dMax k b) (Finset.self_mem_range_succ _)]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hcongr_d d (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hd))),
      C.card_weight_lt d (Finset.mem_range.mp hd)]
  have htop_real :
      ((C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)).card : ℝ) =
        (2 : ℝ) ^ k - ∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ) := by
    have hcast :
        ((C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)).card : ℝ) +
          ∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast htop_card
    linarith
  have hsum_real :
      (∑ w ∈ C.codewords, (hammingNorm w : ℝ)) =
        (∑ d ∈ Finset.range (dMax k b), ((k + b).choose d : ℝ) * (d : ℝ)) +
          ((C.codewords.filter (fun w ↦ hammingNorm w = dMax k b)).card : ℝ) * (dMax k b : ℝ) := by
    exact_mod_cast hnat
  rw [hsum_real, htop_real, dOpt_def]
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrew :
      (∑ d ∈ Finset.range (dMax k b), ((k + b).choose d : ℝ) * (d : ℝ)) +
        ((2 : ℝ) ^ k - ∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) * (dMax k b : ℝ) =
      (2 : ℝ) ^ k * (dMax k b : ℝ) -
        ∑ i ∈ Finset.range (dMax k b),
          (((k + b).choose i : ℝ) * (dMax k b : ℝ) - ((k + b).choose i : ℝ) * (i : ℝ)) := by
    rw [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  rw [hrew, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hpow]

/-- Differential encoder induced by an optimal codebook equivalence
$\varphi : \mathbb{F}_2^k \simeq \mathcal{D}$. -/
def optEncode {k b : ℕ} {C : OptCodebook k b} (φ : Word k ≃ C.codewords)
    (xPrev : Word (k + b)) (u : Word k) : Word (k + b) :=
  (φ u).1 + xPrev

theorem optEncode_def {k b : ℕ} {C : OptCodebook k b} (φ : Word k ≃ C.codewords)
    (xPrev : Word (k + b)) (u : Word k) :
    optEncode φ xPrev u = (φ u).1 + xPrev := by
  unfold optEncode
  rfl

/-- Differential decoder corresponding to `optEncode`. -/
noncomputable def optDecode {k b : ℕ} {C : OptCodebook k b} (φ : Word k ≃ C.codewords)
    (xPrev xCurr : Word (k + b)) : Word k := by
  classical
  exact if h : xCurr + xPrev ∈ C.codewords then φ.symm ⟨xCurr + xPrev, h⟩ else fun _ ↦ 0

/-- Exact invertibility of `optDecode` after `optEncode`. -/
theorem optDecode_optEncode {k b : ℕ} {C : OptCodebook k b} (φ : Word k ≃ C.codewords)
    (xPrev : Word (k + b)) (u : Word k) :
    optDecode φ xPrev (optEncode φ xPrev u) = u := by
  classical
  have hdiff : optEncode φ xPrev u + xPrev = (φ u).1 := by
    rw [optEncode_def, add_assoc]
    have hself : xPrev + xPrev = 0 := by
      ext i
      exact CharTwo.add_self_eq_zero (xPrev i)
    rw [hself, add_zero]
  simp only [optDecode, hdiff, (φ u).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]

/-- An optimal codebook encoder achieves the exact expected distance $D_{\mathrm{opt}}(k, b)$. -/
theorem expectedDist_optEncode_eq_dOpt {k b : ℕ} {C : OptCodebook k b}
    (φ : Word k ≃ C.codewords) :
    expectedDist (optEncode φ) = dOpt k b := by
  rw [expectedDist_def]
  have hdist : ∀ (x : Word (k + b)) (u : Word k),
      hammingDist (optEncode φ x u) x = hammingNorm (φ u).1 := by
    intro x u
    rw [optEncode_def, hammingDist_eq_hammingNorm_add, add_assoc]
    have hself : x + x = 0 := by
      ext i
      exact CharTwo.add_self_eq_zero (x i)
    rw [hself, add_zero]
  simp_rw [hdist]
  have hinner :
      ∑ u : Word k, (hammingNorm (φ u).1 : ℝ) = ∑ w ∈ C.codewords, (hammingNorm w : ℝ) := by
    refine Finset.sum_bij (fun (u : Word k) _ ↦ (φ u).1) (fun u _ ↦ (φ u).2) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro u₁ _ u₂ _ hEq
      exact φ.injective (Subtype.ext hEq)
    · intro w hw
      refine ⟨φ.symm ⟨w, hw⟩, Finset.mem_univ _, ?_⟩
      simp
  rw [hinner, optCodebook_sum_weight C, Finset.sum_const, Finset.card_univ, card_word,
    nsmul_eq_mul]
  push_cast
  have hpow1 : (2 : ℝ) ^ (k + b) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow1, hpow2]

/-- Information-theoretic optimality: no injective differential codebook of size $2^k$ can achieve
expected Hamming distance strictly smaller than $D_{\mathrm{opt}}(k, b)$. -/
theorem dOpt_le_expectedDist_codebook {k b : ℕ} {f : Word k → Word (k + b)}
    (hf : Function.Injective f) :
    dOpt k b ≤ expectedDist (fun xPrev u ↦ f u + xPrev) := by
  rw [expectedDist_def]
  have hdist : ∀ (x : Word (k + b)) (u : Word k),
      hammingDist (f u + x) x = hammingNorm (f u) := by
    intro x u
    rw [hammingDist_eq_hammingNorm_add, add_assoc]
    have hself : x + x = 0 := by
      ext i
      exact CharTwo.add_self_eq_zero (x i)
    rw [hself, add_zero]
  simp_rw [hdist]
  let S : Finset (Word (k + b)) := Finset.univ.image f
  have hScard : S.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, card_word]
  have hinner : ∑ u : Word k, (hammingNorm (f u) : ℝ) = ∑ w ∈ S, (hammingNorm w : ℝ) := by
    rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hf h)]
  rw [hinner, Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul]
  push_cast
  have hpt : ∀ w : Word (k + b),
      (dMax k b : ℝ) -
        ∑ i ∈ Finset.range (dMax k b),
          (if hammingNorm w = i then (dMax k b - i : ℝ) else 0) ≤
      (hammingNorm w : ℝ) := by
    intro w
    by_cases hw : hammingNorm w < dMax k b
    · have hmem : hammingNorm w ∈ Finset.range (dMax k b) := Finset.mem_range.mpr hw
      rw [Finset.sum_eq_single (hammingNorm w)]
      · simp
      · intro i _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd hmem hnot
    · have hge : dMax k b ≤ hammingNorm w := Nat.not_lt.mp hw
      have hzero :
          ∑ i ∈ Finset.range (dMax k b),
            (if hammingNorm w = i then (dMax k b - i : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hilt : i < dMax k b := Finset.mem_range.mp hi
        have hne : hammingNorm w ≠ i := by omega
        simp [hne]
      rw [hzero, sub_zero]
      exact_mod_cast hge
  have hsum_pt := Finset.sum_le_sum (fun w (_ : w ∈ S) ↦ hpt w)
  rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul] at hsum_pt
  push_cast at hsum_pt
  have hswap :
      ∑ w ∈ S, ∑ i ∈ Finset.range (dMax k b),
          (if hammingNorm w = i then (dMax k b - i : ℝ) else 0) =
        ∑ i ∈ Finset.range (dMax k b),
          (dMax k b - i : ℝ) * ((S.filter (fun w ↦ hammingNorm w = i)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap] at hsum_pt
  have hcard_bound :
      ∑ i ∈ Finset.range (dMax k b),
          (dMax k b - i : ℝ) * ((S.filter (fun w ↦ hammingNorm w = i)).card : ℝ) ≤
        ∑ i ∈ Finset.range (dMax k b),
          (dMax k b - i : ℝ) * ((k + b).choose i : ℝ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hilt : i < dMax k b := Finset.mem_range.mp hi
    have hdiff_nonneg : (0 : ℝ) ≤ (dMax k b - i : ℝ) := by
      have : (i : ℝ) ≤ (dMax k b : ℝ) := by exact_mod_cast Nat.le_of_lt hilt
      linarith
    have hsub_le :
        (S.filter (fun w ↦ hammingNorm w = i)).card ≤
          (Finset.univ.filter (fun w : Word (k + b) ↦ hammingNorm w = i)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    rw [card_hammingNorm_eq] at hsub_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsub_le) hdiff_nonneg
  have hlow :
      (2 : ℝ) ^ k * dOpt k b ≤ ∑ w ∈ S, (hammingNorm w : ℝ) := by
    rw [dOpt_def, mul_sub, Finset.mul_sum]
    have hrew :
        ∑ i ∈ Finset.range (dMax k b),
            (2 : ℝ) ^ k * (((dMax k b - i : ℝ) / (2 : ℝ) ^ k) * ((k + b).choose i : ℝ)) =
          ∑ i ∈ Finset.range (dMax k b),
            (dMax k b - i : ℝ) * ((k + b).choose i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hpow]
    rw [hrew]
    linarith
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k + b) := pow_pos (by norm_num) _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + b) * (2 : ℝ) ^ k := mul_pos hpos1 hpos2
  rw [le_div_iff₀ hpos]
  calc
    dOpt k b * ((2 : ℝ) ^ (k + b) * (2 : ℝ) ^ k)
      = (2 : ℝ) ^ (k + b) * ((2 : ℝ) ^ k * dOpt k b) := by ring
    _ ≤ (2 : ℝ) ^ (k + b) * ∑ w ∈ S, (hammingNorm w : ℝ) :=
        mul_le_mul_of_nonneg_left hlow (le_of_lt hpos1)

/-! ### Data Bus Inversion ($b = 1$) -/

/-- Data Bus Inversion (DBI) encoder adding $1$ inversion-indicator bit to $k$ data bits. -/
def dbiEncode {k : ℕ} (xPrev : Word (k + 1)) (u : Word k) : Word (k + 1) :=
  let cand0 : Word (k + 1) := appendWord u (fun _ ↦ 0)
  if 2 * hammingDist cand0 xPrev ≤ k + 1 then cand0
  else appendWord (bitNot u) (fun _ ↦ 1)

theorem dbiEncode_def {k : ℕ} (xPrev : Word (k + 1)) (u : Word k) :
    dbiEncode xPrev u =
      if 2 * hammingDist (appendWord u (fun _ ↦ 0)) xPrev ≤ k + 1 then
        appendWord u (fun _ ↦ 0)
      else appendWord (bitNot u) (fun _ ↦ 1) := by
  unfold dbiEncode
  rfl

/-- Data Bus Inversion (DBI) decoder recovering $k$ data bits from a $(k + 1)$-bit bus word. -/
def dbiDecode {k : ℕ} (x : Word (k + 1)) : Word k :=
  if splitRight x 0 = 0 then splitLeft x else bitNot (splitLeft x)

theorem dbiDecode_def {k : ℕ} (x : Word (k + 1)) :
    dbiDecode x = if splitRight x 0 = 0 then splitLeft x else bitNot (splitLeft x) := by
  unfold dbiDecode
  rfl

/-- Exact invertibility of `dbiDecode` after `dbiEncode`. -/
theorem dbiDecode_dbiEncode {k : ℕ} (xPrev : Word (k + 1)) (u : Word k) :
    dbiDecode (dbiEncode xPrev u) = u := by
  rw [dbiEncode_def, dbiDecode_def]
  by_cases h : 2 * hammingDist (appendWord u (fun _ ↦ 0)) xPrev ≤ k + 1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    simp
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    have h1 : splitRight (appendWord (bitNot u) (fun _ : Fin 1 ↦ (1 : ZMod 2))) 0 = 1 := by simp
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd (h1.symm.trans h0) (by decide))]
    simp

/-- Average bit-flip distance $D_{\mathrm{DBI}}(k) \triangleq D_{\mathrm{opt}}(k, 1)$ of DBI. -/
noncomputable def dDBI (k : ℕ) : ℝ := dOpt k 1

theorem dDBI_def (k : ℕ) : dDBI k = dOpt k 1 := by
  unfold dDBI
  rfl

private lemma sum_choose_even_half (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose i = 2 ^ (2 * m) := by
  have hsymm :
      ∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose i =
        ∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose (2 * m + 1 - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (Nat.choose_symm (by have := Finset.mem_range.mp hi; omega)).symm
  have hsplit :
      ∑ i ∈ Finset.range (2 * m + 2), (2 * m + 1).choose i =
        (∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose i) +
          ∑ i ∈ Finset.range (m + 1), (2 * m + 1).choose (2 * m + 1 - i) := by
    have hcat : 2 * m + 2 = (m + 1) + (m + 1) := by omega
    rw [hcat, Finset.sum_range_add]
    congr 1
    rw [← Finset.sum_range_reflect (fun j ↦ (2 * m + 1).choose (m + 1 + j)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m + 1 := Finset.mem_range.mp hi
    congr 1
    omega
  have htot := Nat.sum_range_choose (2 * m + 1)
  rw [hsplit, ← hsymm, ← two_mul, pow_succ', two_mul (2 ^ (2 * m))] at htot
  omega

private lemma sum_choose_odd_half (m : ℕ) :
    2 * (∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i) + (2 * m + 2).choose (m + 1) =
      2 * 2 ^ (2 * m + 1) := by
  have hsymm :
      ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i =
        ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose (2 * m + 2 - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (Nat.choose_symm (by have := Finset.mem_range.mp hi; omega)).symm
  have hsplit :
      ∑ i ∈ Finset.range (2 * m + 3), (2 * m + 2).choose i =
        (∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i) +
          (2 * m + 2).choose (m + 1) +
          ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose (2 * m + 2 - i) := by
    have hcat1 : 2 * m + 3 = (m + 2) + (m + 1) := by omega
    rw [hcat1, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    rw [← Finset.sum_range_reflect (fun j ↦ (2 * m + 2).choose (m + 2 + j)) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m + 1 := Finset.mem_range.mp hi
    congr 1
    omega
  have htot := Nat.sum_range_choose (2 * m + 2)
  rw [hsplit, ← hsymm, pow_succ'] at htot
  omega

/-- For $b = 1$, $d_{\max}(k, 1) = \lceil k / 2 \rceil = \lfloor (k + 1) / 2 \rfloor$. -/
theorem dMax_one_eq_ceil_half (k : ℕ) : dMax k 1 = (k + 1) / 2 := by
  apply dMax_eq_of_bounds
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv : (m + m + 1) / 2 = m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [hdiv, h2m]
      have hev := sum_choose_even_half m
      rw [Finset.sum_range_succ] at hev
      have hpos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
      omega
    · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2m : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [hdiv, h2m]
      have hodd := sum_choose_odd_half m
      have hpos : 0 < (2 * m + 2).choose (m + 1) := Nat.choose_pos (by omega)
      have h2pow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ', two_mul]
      rw [h2pow] at hodd ⊢
      omega
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv : (m + m + 1) / 2 = m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [hdiv, h2m]
      have hev := sum_choose_even_half m
      omega
    · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2m : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [hdiv, h2m, Finset.sum_range_succ]
      have hodd := sum_choose_odd_half m
      have h2pow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ', two_mul]
      rw [h2pow] at hodd ⊢
      omega

private lemma dbi_nat_sum_eq (k : ℕ) :
    ∑ r ∈ Finset.range (k + 2), (k + 1).choose r * min r (k + 1 - r) =
      2 * ((k + 1) / 2) * 2 ^ k -
        2 * ∑ i ∈ Finset.range ((k + 1) / 2), ((k + 1) / 2 - i) * (k + 1).choose i := by
  let dm := (k + 1) / 2
  have hsplit :
      ∑ r ∈ Finset.range (k + 2), (k + 1).choose r * min r (k + 1 - r) =
        (∑ r ∈ Finset.range (dm + 1), (k + 1).choose r * r) +
          ∑ j ∈ Finset.range (k + 1 - dm),
            (k + 1).choose (dm + 1 + j) * (k + 1 - (dm + 1 + j)) := by
    have hcat : k + 2 = (dm + 1) + (k + 1 - dm) := by
      have : dm ≤ k := by omega
      omega
    rw [hcat, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrdm : r ≤ dm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hmin : min r (k + 1 - r) = r := min_eq_left (by omega)
      rw [hmin]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmin : min (dm + 1 + j) (k + 1 - (dm + 1 + j)) = k + 1 - (dm + 1 + j) :=
        min_eq_right (by omega)
      rw [hmin]
  have hupper :
      ∑ j ∈ Finset.range (k + 1 - dm),
          (k + 1).choose (dm + 1 + j) * (k + 1 - (dm + 1 + j)) =
        ∑ i ∈ Finset.range (k + 1 - dm), (k + 1).choose i * i := by
    rw [← Finset.sum_range_reflect
      (fun j ↦ (k + 1).choose (dm + 1 + j) * (k + 1 - (dm + 1 + j))) (k + 1 - dm)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < k + 1 - dm := Finset.mem_range.mp hi
    have hidx : dm + 1 + (k + 1 - dm - 1 - i) = k + 1 - i := by omega
    rw [hidx, Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [hsplit, hupper]
  have hmul2 :
      2 * ∑ i ∈ Finset.range dm, (dm - i) * (k + 1).choose i +
          2 * ∑ i ∈ Finset.range dm, (k + 1).choose i * i =
        2 * dm * ∑ i ∈ Finset.range dm, (k + 1).choose i := by
    have hmul :
        ∑ i ∈ Finset.range dm, (dm - i) * (k + 1).choose i +
            ∑ i ∈ Finset.range dm, (k + 1).choose i * i =
          dm * ∑ i ∈ Finset.range dm, (k + 1).choose i := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < dm := Finset.mem_range.mp hi
      calc
        (dm - i) * (k + 1).choose i + (k + 1).choose i * i
          = ((dm - i) + i) * (k + 1).choose i := by ring
        _ = dm * (k + 1).choose i := by rw [Nat.sub_add_cancel (Nat.le_of_lt hilt)]
    calc
      2 * ∑ i ∈ Finset.range dm, (dm - i) * (k + 1).choose i +
          2 * ∑ i ∈ Finset.range dm, (k + 1).choose i * i
        = 2 * (∑ i ∈ Finset.range dm, (dm - i) * (k + 1).choose i +
            ∑ i ∈ Finset.range dm, (k + 1).choose i * i) := by ring
      _ = 2 * (dm * ∑ i ∈ Finset.range dm, (k + 1).choose i) := by rw [hmul]
      _ = 2 * dm * ∑ i ∈ Finset.range dm, (k + 1).choose i := by ring
  have hadd_eq :
      ((∑ r ∈ Finset.range (dm + 1), (k + 1).choose r * r) +
          ∑ i ∈ Finset.range (k + 1 - dm), (k + 1).choose i * i) +
        2 * ∑ i ∈ Finset.range dm, (dm - i) * (k + 1).choose i =
      2 * dm * 2 ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdm : dm = m := by dsimp [dm]; omega
      have h2m : m + m = 2 * m := by omega
      rw [hdm, h2m] at hmul2 ⊢
      have hlen : 2 * m + 1 - m = m + 1 := by omega
      rw [hlen, Finset.sum_range_succ]
      have hev := sum_choose_even_half m
      rw [Finset.sum_range_succ] at hev
      calc
        ((∑ r ∈ Finset.range m, (2 * m + 1).choose r * r) + (2 * m + 1).choose m * m +
            ((∑ i ∈ Finset.range m, (2 * m + 1).choose i * i) + (2 * m + 1).choose m * m)) +
          2 * ∑ i ∈ Finset.range m, (m - i) * (2 * m + 1).choose i
          = (2 * ∑ i ∈ Finset.range m, (m - i) * (2 * m + 1).choose i +
              2 * ∑ i ∈ Finset.range m, (2 * m + 1).choose i * i) +
            2 * ((2 * m + 1).choose m * m) := by ring
        _ = 2 * m * ∑ i ∈ Finset.range m, (2 * m + 1).choose i +
              2 * ((2 * m + 1).choose m * m) := by rw [hmul2]
        _ = 2 * m * (∑ i ∈ Finset.range m, (2 * m + 1).choose i + (2 * m + 1).choose m) := by
              ring
        _ = 2 * m * 2 ^ (2 * m) := by rw [hev]
    · have hdm : dm = m + 1 := by dsimp [dm]; omega
      have h2m : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [hdm, h2m] at hmul2 ⊢
      have hlen : 2 * m + 2 - (m + 1) = m + 1 := by omega
      rw [hlen, Finset.sum_range_succ]
      have hodd := sum_choose_odd_half m
      calc
        ((∑ r ∈ Finset.range (m + 1), (2 * m + 2).choose r * r) +
              (2 * m + 2).choose (m + 1) * (m + 1) +
            ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i * i) +
          2 * ∑ i ∈ Finset.range (m + 1), (m + 1 - i) * (2 * m + 2).choose i
          = (2 * ∑ i ∈ Finset.range (m + 1), (m + 1 - i) * (2 * m + 2).choose i +
              2 * ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i * i) +
            (2 * m + 2).choose (m + 1) * (m + 1) := by ring
        _ = 2 * (m + 1) * ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i +
              (2 * m + 2).choose (m + 1) * (m + 1) := by rw [hmul2]
        _ = (m + 1) * (2 * ∑ i ∈ Finset.range (m + 1), (2 * m + 2).choose i +
              (2 * m + 2).choose (m + 1)) := by ring
        _ = (m + 1) * (2 * 2 ^ (2 * m + 1)) := by rw [hodd]
        _ = 2 * (m + 1) * 2 ^ (2 * m + 1) := by ring
  dsimp [dm] at hadd_eq ⊢
  omega

/-- Data Bus Inversion achieves the exact optimal expected bit-flip distance
$D_{\mathrm{opt}}(k, 1)$. -/
theorem expectedDist_dbiEncode_eq_dDBI (k : ℕ) :
    expectedDist (@dbiEncode k) = dDBI k := by
  rw [expectedDist_def, dDBI_def]
  have hdist : ∀ (x : Word (k + 1)) (u : Word k),
      hammingDist (dbiEncode x u) x =
        min (hammingDist (appendWord u (fun _ ↦ 0)) x)
          ((k + 1) - hammingDist (appendWord u (fun _ ↦ 0)) x) := by
    intro x u
    rw [dbiEncode_def]
    have hcomp :
        appendWord (bitNot u) (fun _ : Fin 1 ↦ (1 : ZMod 2)) =
          bitNot (appendWord u (fun _ : Fin 1 ↦ 0)) := by
      rw [bitNot_appendWord]
      congr 1
      ext i
      simp
    split_ifs with hle
    · exact (min_eq_left (by omega)).symm
    · rw [hcomp, hammingDist_bitNot_left]
      exact (min_eq_right (by omega)).symm
  simp_rw [hdist]
  rw [Finset.sum_comm]
  let g : ℕ → ℕ := fun r ↦ min r (k + 1 - r)
  have hinner : ∀ u : Word k,
      (∑ x : Word (k + 1), (g (hammingDist (appendWord u (fun _ ↦ 0)) x) : ℝ)) =
      ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * (g r : ℝ) := by
    intro u
    let c := appendWord u (fun _ : Fin 1 ↦ 0)
    have hpart :
        ∑ x : Word (k + 1), g (hammingDist c x) =
          ∑ r ∈ Finset.range (k + 2),
            ∑ x ∈ Finset.univ.filter (fun x : Word (k + 1) ↦ hammingDist x c = r),
              g (hammingDist c x) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          true_and, true_iff]
        refine ⟨hammingDist x c, ?_, rfl⟩
        have hle : hammingDist x c ≤ k + 1 := by
          simpa using @hammingDist_le_card_fintype (Fin (k + 1)) (fun _ ↦ ZMod 2) _ _ x c
        exact Nat.lt_succ_of_le hle
      · intro r₁ _ r₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
    have hnat :
        ∑ x : Word (k + 1), g (hammingDist c x) =
          ∑ r ∈ Finset.range (k + 2), (k + 1).choose r * g r := by
      rw [hpart]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x : Word (k + 1) ↦ hammingDist x c = r),
              g (hammingDist c x) =
            ∑ _x ∈ Finset.univ.filter (fun x : Word (k + 1) ↦ hammingDist x c = r), g r := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hammingDist_comm c x, (Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, card_hammingDist_eq]
    exact_mod_cast hnat
  have hsum_u :
      (∑ u : Word k, ∑ x : Word (k + 1),
        (g (hammingDist (appendWord u (fun _ ↦ 0)) x) : ℝ)) =
      ∑ _u : Word k, ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * (g r : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ hinner u
  change (∑ u : Word k, ∑ x : Word (k + 1),
    (g (hammingDist (appendWord u (fun _ ↦ 0)) x) : ℝ)) / _ = _
  rw [hsum_u, Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul]
  push_cast
  have hnat_main := dbi_nat_sum_eq k
  have hsub_le :
      2 * ∑ i ∈ Finset.range ((k + 1) / 2), ((k + 1) / 2 - i) * (k + 1).choose i ≤
        2 * ((k + 1) / 2) * 2 ^ k := by
    have h1 :
        ∑ i ∈ Finset.range ((k + 1) / 2), ((k + 1) / 2 - i) * (k + 1).choose i ≤
          ((k + 1) / 2) * ∑ i ∈ Finset.range ((k + 1) / 2), (k + 1).choose i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : ∑ i ∈ Finset.range ((k + 1) / 2), (k + 1).choose i ≤ 2 ^ k := by
      rw [← dMax_one_eq_ceil_half k]
      exact Nat.le_of_lt (sum_range_dMax_lt k 1)
    calc
      2 * ∑ i ∈ Finset.range ((k + 1) / 2), ((k + 1) / 2 - i) * (k + 1).choose i
        ≤ 2 * (((k + 1) / 2) * ∑ i ∈ Finset.range ((k + 1) / 2), (k + 1).choose i) :=
          Nat.mul_le_mul_left 2 h1
      _ = 2 * ((k + 1) / 2) * ∑ i ∈ Finset.range ((k + 1) / 2), (k + 1).choose i := by ring
      _ ≤ 2 * ((k + 1) / 2) * 2 ^ k := Nat.mul_le_mul_left _ h2
  have hreal_main :
      (∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * (g r : ℝ)) =
        2 * (((k + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ k -
          2 * ∑ i ∈ Finset.range ((k + 1) / 2),
            (((k + 1) / 2 : ℕ) - (i : ℝ)) * ((k + 1).choose i : ℝ) := by
    have hcast :
        (∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * (g r : ℝ)) +
          2 * ∑ i ∈ Finset.range ((k + 1) / 2),
            ((((k + 1) / 2 - i : ℕ) : ℝ) * ((k + 1).choose i : ℝ)) =
        2 * (((k + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      have hnat_add :
          (∑ r ∈ Finset.range (k + 2), (k + 1).choose r * g r) +
            2 * ∑ i ∈ Finset.range ((k + 1) / 2), ((k + 1) / 2 - i) * (k + 1).choose i =
          2 * ((k + 1) / 2) * 2 ^ k := by
        dsimp [g]
        omega
      exact_mod_cast hnat_add
    have hsub_cast :
        ∑ i ∈ Finset.range ((k + 1) / 2),
            ((((k + 1) / 2 - i : ℕ) : ℝ) * ((k + 1).choose i : ℝ)) =
          ∑ i ∈ Finset.range ((k + 1) / 2),
            (((k + 1) / 2 : ℕ) - (i : ℝ)) * ((k + 1).choose i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i ≤ (k + 1) / 2 := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [Nat.cast_sub hilt]
    linarith
  rw [hreal_main, dOpt_def, dMax_one_eq_ceil_half k]
  have hpowk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ', two_mul]
  rw [hpow_succ, mul_sub, sub_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  field_simp [hpowk]

/-! ### Special-Parameter Exact Identities -/

/-- With zero redundancy ($b = 0$), $d_{\max}(k, 0) = k$. -/
theorem dMax_zero (k : ℕ) : dMax k 0 = k := by
  apply dMax_eq_of_bounds
  · simp only [Nat.add_zero]
    have htot := Nat.sum_range_choose k
    rw [Finset.sum_range_succ, Nat.choose_self] at htot
    omega
  · simp only [Nat.add_zero, Nat.sum_range_choose, le_rfl]

/-- With zero redundancy ($b = 0$), the optimal bound equals the uncoded distance $k / 2$. -/
theorem dOpt_zero (k : ℕ) : dOpt k 0 = dUnc k := by
  rw [dOpt_def, dUnc_def, dMax_zero k]
  simp only [Nat.add_zero]
  have hsum :
      ∑ i ∈ Finset.range k, ((k - i : ℝ) / (2 : ℝ) ^ k) * (k.choose i : ℝ) =
        ∑ i ∈ Finset.range (k + 1), ((k - i : ℝ) / (2 : ℝ) ^ k) * (k.choose i : ℝ) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsum]
  have hsplit :
      ∑ i ∈ Finset.range (k + 1), ((k - i : ℝ) / (2 : ℝ) ^ k) * (k.choose i : ℝ) =
        ((k : ℝ) * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) -
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i : ℝ)) / (2 : ℝ) ^ k := by
    rw [sub_div, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hchoose_sum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have hchoose_mul :
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i : ℝ) = (k : ℝ) * (2 : ℝ) ^ k / 2 := by
    have h2 : 2 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i : ℝ) =
        (k : ℝ) * (2 : ℝ) ^ k := by
      exact_mod_cast two_mul_sum_range_choose_mul k
    linarith
  rw [hsplit, hchoose_sum, hchoose_mul]
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow]
  ring

/-- At maximum useful redundancy $b = 2^k - 1 - k$ (PPM plus the all-zero word),
$D_{\mathrm{opt}}(k, 2^k - 1 - k) = 1 - 2^{-k}$. -/
theorem dOpt_maxRedundancy (k : ℕ) (hk : 1 ≤ k) :
    dOpt k (2 ^ k - 1 - k) = 1 - 1 / (2 : ℝ) ^ k := by
  have hlt_pow : k < 2 ^ k := @Nat.lt_two_pow_self k
  have hpow_ge : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hn : k + (2 ^ k - 1 - k) = 2 ^ k - 1 := by omega
  have hdmax : dMax k (2 ^ k - 1 - k) = 1 := by
    apply dMax_eq_of_bounds
    · rw [hn, Finset.sum_range_one, Nat.choose_zero_right (2 ^ k - 1)]
      exact lt_of_lt_of_le (by decide : 1 < 2) hpow_ge
    · rw [hn, Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right (2 ^ k - 1),
        Nat.choose_one_right]
      omega
  rw [dOpt_def, hdmax, hn, Finset.sum_range_one]
  norm_num

/-- Exact evaluation at the $(23, 12)$ binary Golay sphere-packing point ($k = 11, b = 12$). -/
theorem dOpt_golay_point : dOpt 11 12 = 2921 / 1024 := by
  have hdmax : dMax 11 12 = 3 := by
    apply dMax_eq_of_bounds
    · decide
    · decide
  rw [dOpt_def, hdmax]
  have h11 : (11 + 12 : ℕ) = 23 := rfl
  rw [h11]
  have hsum :
      (∑ i ∈ Finset.range 3, (((3 : ℕ) : ℝ) - (i : ℝ)) / (2 : ℝ) ^ 11 * ((23 : ℕ).choose i : ℝ)) =
        (∑ i ∈ Finset.range 3, ((3 - i) * ((23 : ℕ).choose i) : ℕ) : ℝ) / (2 : ℝ) ^ 11 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i ≤ 3 := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, Nat.cast_sub hilt]
    ring
  have hnat : ∑ i ∈ Finset.range 3, (3 - i) * ((23 : ℕ).choose i) = 302 := by decide
  rw [hsum, ← Nat.cast_sum, hnat]
  norm_num

end Papers.arxiv_2606_14203
