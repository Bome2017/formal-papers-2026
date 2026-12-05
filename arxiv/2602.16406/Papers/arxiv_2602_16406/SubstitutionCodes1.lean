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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.DeletionCodes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary $1$-Composite-Error Correcting Codes

Formalization of the binary $1$-CECC portion of Section 6.2 of *Bounds and Constructions of Codes
for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`; nonbinary `1`-CECCs follow in
`SubstitutionCodes1Q`):
1. **Shared word-space and syndrome helpers**: `constLetter`, `orderedSeqTwoEquivWord`, `finSum`,
   `codeRedundancyBase`, `seqFromRows`, `sum_coord_sub_eq`, and `intCast_zmod_ne_zero`.
2. **Reduction from $1$-LME without wrap-around (`Lemma 6.1`)**: `IsOneLME`, `IsOneLMECode`, and
   `isTotalSubCECC_of_isOneLMECode`.
3. **Binary/general-alphabet $1$-LME code and systematic encoder (`Algorithm 5`, `Theorem 6.1`)**:
   `codeOneLME`, computable decoder `oneLMEDecode`, pigeonhole redundancy bound
   `exists_codeOneLME_redundancy_le`, systematic encoder `algLeecoder1`, decoder `decLeecoder1`,
   and exact redundancy `⌈log_Q(n)⌉ + 1`.
4. **Binary $1$-CECC corollary (`Corollary 6.1`)**: existential size/redundancy bound
   `exists_binaryOneCECC_redundancy_le` and systematic construction `sysBinaryOneCECC`.

## Main declarations

* `constLetter`, `orderedSeqTwoEquivWord`, `finSum`, `codeRedundancyBase`, `seqFromRows`:
  shared composite-letter, matrix-reconstruction, and word-redundancy utilities.
* `IsOneLME`, `IsOneLMECode`, `isTotalSubCECC_of_isOneLMECode`: Lemma 6.1 (`lem_reduce1`).
* `codeOneLME`, `oneLMEDecode`, `oneLMEDecode_eq`, `isOneLMECode_codeOneLME`,
  `exists_codeOneLME_redundancy_le`, `algLeecoder1`, `algLeecoder1_infoPos`,
  `algLeecoder1_mem_codeOneLME`, `decLeecoder1`, `decLeecoder1_algLeecoder1`,
  `codeRedundancyBase_algLeecoder1`: Algorithm 5 and Theorem 6.1.
* `exists_binaryOneCECC_redundancy_le`, `sysBinaryOneCECC`, `sysBinaryOneCECC_infoPos`,
  `isTotalSubCECC_image_sysBinaryOneCECC`, `codeRedundancy_image_sysBinaryOneCECC`: Corollary 6.1.

## Source correspondence

* `main.tex`, Section 6.2 (`\label{sec_1CECC}`, lines 1475–1566).

## Formalization notes

* The prose of `Theorem 6.1` (lines 1545, 1551) clarifies that the `else` branch of `Algorithm 5`
  (lines 1508–1510) updates `c[n] ← 2` only when `d = 2n` and leaves `c[n] = 0` when `d = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Shared word-space, constant-letter, and Hamming helpers -/

section SharedSubstitutionHelpers

/-- Constant ordered composite letter `[a, ..., a]^T ∈ Φ_{q,k}`. -/
def constLetter (q k : ℕ) (a : Fin q) : OrderedLetter q k where
  vec := fun _ ↦ a
  mono := fun _ _ _ ↦ le_rfl

@[simp]
theorem constLetter_vec (q k : ℕ) (a : Fin q) (i : Fin k) :
    (constLetter q k a).vec i = a :=
  rfl

/-- Canonical bijection `OrderedSeq 2 k n ≃ (Fin n → Fin (k + 1))` via
`orderedLetterEquivFin_two`. -/
noncomputable def orderedSeqTwoEquivWord (k n : ℕ) : OrderedSeq 2 k n ≃ (Fin n → Fin (k + 1)) :=
  (orderedSeqEquivWord 2 k n (by decide)).trans
    (Equiv.piCongrRight fun _ ↦ finCongr (alphabetSize_two k))

@[simp]
theorem orderedSeqTwoEquivWord_apply (k n : ℕ) (s : OrderedSeq 2 k n) (j : Fin n) :
    (orderedSeqTwoEquivWord k n s j).val = letterWeight 1 (s j).vec := by
  simp [orderedSeqTwoEquivWord, orderedLetterEquivFin_two]

theorem orderedSeqTwoEquivWord_symm_weight (k n : ℕ) (w : Fin n → Fin (k + 1)) (j : Fin n) :
    letterWeight 1 (((orderedSeqTwoEquivWord k n).symm w) j).vec = (w j).val := by
  have h := orderedSeqTwoEquivWord_apply k n ((orderedSeqTwoEquivWord k n).symm w) j
  simpa using h.symm

theorem letterWeight_one_eq_sum {k : ℕ} (v : Fin k → Fin 2) :
    letterWeight 1 v = ∑ i : Fin k, (v i).val := by
  rw [letterWeight_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ (by decide : ∀ b : Fin 2, (if b = 1 then 1 else 0) = b.val) _

theorem sum_finVT_orderedSeq_two {k n : ℕ} (s : OrderedSeq 2 k n) :
    ∑ i : Fin k, finVT (seqRow s i) = finVT (orderedSeqTwoEquivWord k n s) := by
  simp only [finVT_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orderedSeqTwoEquivWord_apply, letterWeight_one_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [seqRow_apply]

/-- Coordinate sum $\mathrm{Sum}(\mathbf{x}) = \sum_i x_i \in \mathbb{N}$ of a finite word. -/
def finSum {q n : ℕ} (x : Fin n → Fin q) : ℕ :=
  ∑ i : Fin n, (x i).val

theorem finSum_def {q n : ℕ} (x : Fin n → Fin q) :
    finSum x = ∑ i : Fin n, (x i).val :=
  rfl

theorem sum_sq_eq_sum_sq_mul_letterWeight {q k : ℕ} (v : Fin k → Fin q) :
    ∑ i : Fin k, (v i).val ^ 2 = ∑ l : Fin q, l.val ^ 2 * letterWeight l v := by
  simp only [letterWeight_def, Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (v i)]
  · simp
  · intro l _ hne; simp [hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem hammingDist_ne_one_of_finSum_zmod_eq {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → Fin q}
    (hsum : have : NeZero q := ⟨by omega⟩; (finSum x : ZMod q) = (finSum y : ZMod q)) :
    hammingDist x y ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  intro hd1
  rw [hammingDist] at hd1
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hd1
  have hj_mem : j ∈ Finset.univ.filter fun u : Fin n ↦ x u ≠ y u := by
    rw [hj]; exact Finset.mem_singleton_self j
  have hdiff_ne : x j ≠ y j := (Finset.mem_filter.mp hj_mem).2
  have hother : ∀ i : Fin n, i ≠ j → x i = y i := fun i hne ↦ by
    by_contra h
    have hi : i ∈ Finset.univ.filter fun u : Fin n ↦ x u ≠ y u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hj, Finset.mem_singleton] at hi
    exact hne hi
  have hdvd : (q : ℤ) ∣ ((x j).val : ℤ) - ((y j).val : ℤ) := by
    have hsub : (finSum x : ℤ) - (finSum y : ℤ) = ((x j).val : ℤ) - ((y j).val : ℤ) := by
      simp only [finSum_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · intro i _ hne; rw [hother i hne, sub_self]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← hsub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hsum, sub_self])
  obtain ⟨m, hm⟩ := hdvd
  have hlt1 := (x j).isLt
  have hlt2 := (y j).isLt
  have hm0 : m = 0 := by
    by_contra hm_ne
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    have h2 : (q : ℤ) ≤ |(q : ℤ) * m| := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ q)]
      nlinarith
    have h3 : (q : ℤ) ≤ |((x j).val : ℤ) - ((y j).val : ℤ)| := hm ▸ h2
    rcases abs_cases (((x j).val : ℤ) - ((y j).val : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rw [hm0, mul_zero] at hm
  exact hdiff_ne (Fin.ext (by omega))

/-- Redundancy $\log_Q(Q^n / |\mathcal{C}|)$ of a `Q`-ary code `C ⊆ Σ_Q^n`. -/
noncomputable def codeRedundancyBase (Q n : ℕ) {α : Type*} (C : Finset α) : ℝ :=
  Real.logb (Q : ℝ) ((Q : ℝ) ^ n / (C.card : ℝ))

theorem codeRedundancyBase_def (Q n : ℕ) {α : Type*} (C : Finset α) :
    codeRedundancyBase Q n C = Real.logb (Q : ℝ) ((Q : ℝ) ^ n / (C.card : ℝ)) :=
  rfl

theorem codeRedundancyBase_le_logb {Q n : ℕ} {α : Type*} {C : Finset α} {M : ℝ}
    (hQ : 2 ≤ Q) (hC : 0 < C.card) (hM : 0 < M) (hbound : (Q : ℝ) ^ n / M ≤ (C.card : ℝ)) :
    codeRedundancyBase Q n C ≤ Real.logb (Q : ℝ) M := by
  have hbase : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
  rw [codeRedundancyBase_def]
  refine Real.logb_le_logb_of_le hbase
    (div_pos (pow_pos (by linarith) _) (Nat.cast_pos.mpr hC)) ?_
  exact (div_le_iff₀ (Nat.cast_pos.mpr hC)).mpr
    (by simpa [mul_comm] using (div_le_iff₀ hM).mp hbound)

theorem exists_word_codeRedundancyBase_le_of_partition {Q n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (hQ : 2 ≤ Q) (f : (Fin n → Fin Q) → α) :
    ∃ a : α, let C := Finset.univ.filter fun c ↦ f c = a
      0 < C.card ∧ ((Q : ℝ) ^ n / (Fintype.card α : ℝ) ≤ (C.card : ℝ)) ∧
      codeRedundancyBase Q n C ≤ Real.logb (Q : ℝ) (Fintype.card α : ℝ) := by
  classical
  have hsum : ∑ a : α, (Finset.univ.filter fun c : Fin n → Fin Q ↦ f c = a).card = Q ^ n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n → Fin Q))) (t := (Finset.univ : Finset α))
      (f := f) (fun c _ ↦ Finset.mem_univ (f c))
    rw [← hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hnot :
      ¬ ∀ a ∈ (Finset.univ : Finset α),
        ((Finset.univ.filter fun c : Fin n → Fin Q ↦ f c = a).card : ℝ) <
          (Q : ℝ) ^ n / (Fintype.card α : ℝ) := by
    intro hlt
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a ha ↦ hlt a ha)
    have hleft :
        (∑ a : α, ((Finset.univ.filter fun c : Fin n → Fin Q ↦ f c = a).card : ℝ)) =
          (Q : ℝ) ^ n := by exact_mod_cast hsum
    have hright : (∑ _a : α, (Q : ℝ) ^ n / (Fintype.card α : ℝ)) = (Q : ℝ) ^ n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    linarith
  push Not at hnot
  obtain ⟨a, _, ha⟩ := hnot
  have hdiv_pos : (0 : ℝ) < (Q : ℝ) ^ n / (Fintype.card α : ℝ) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    positivity
  have hpos : 0 < (Finset.univ.filter fun c : Fin n → Fin Q ↦ f c = a).card := by
    exact_mod_cast lt_of_lt_of_le hdiv_pos ha
  exact ⟨a, hpos, ha, codeRedundancyBase_le_logb hQ hpos (by positivity) ha⟩

theorem sum_hammingDist_seqRow_eq_cols {q k n : ℕ} (c : OrderedSeq q k n)
    (y : Fin k → Fin n → Fin q) :
    ∑ i : Fin k, hammingDist (seqRow c i) (y i) =
      ∑ j : Fin n, hammingDist (c j).vec (fun i ↦ y i j) := by
  simp only [hammingDist, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (c j).vec i = y i j <;> simp [seqRow_apply, h]

theorem sum_hammingDist_le_one_iff {q k n : ℕ} (c : OrderedSeq q k n)
    (y : Fin k → Fin n → Fin q) :
    (∑ i : Fin k, hammingDist (seqRow c i) (y i) ≤ 1) ↔
      (∀ i j, y i j = (c j).vec i) ∨
      ∃ (i₀ : Fin k) (j₀ : Fin n),
        y i₀ j₀ ≠ (c j₀).vec i₀ ∧ ∀ i j, (i, j) ≠ (i₀, j₀) → y i j = (c j).vec i := by
  classical
  let E : Finset (Fin k × Fin n) :=
    Finset.univ.filter fun p : Fin k × Fin n ↦ (c p.2).vec p.1 ≠ y p.1 p.2
  have hcard : E.card = ∑ i : Fin k, hammingDist (seqRow c i) (y i) := by
    simp only [E, hammingDist, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : (c j).vec i = y i j <;> simp [seqRow_apply, h]
  constructor
  · intro hle
    rw [← hcard] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · left
      intro i j
      by_contra hne
      exact Finset.notMem_empty (i, j) (Finset.card_eq_zero.mp h0 ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩)
    · right
      obtain ⟨⟨i₀, j₀⟩, hE⟩ := Finset.card_eq_one.mp h1
      have hmem : (i₀, j₀) ∈ E := by rw [hE]; exact Finset.mem_singleton_self _
      refine ⟨i₀, j₀, Ne.symm (Finset.mem_filter.mp hmem).2, ?_⟩
      intro i j hij
      by_contra hne
      have him : (i, j) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      rw [hE, Finset.mem_singleton] at him
      exact hij him
  · rintro (heq | ⟨i₀, j₀, _, hout⟩)
    · rw [← hcard]
      have h0 : E = ∅ := Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
        simp [heq p.1 p.2]
      simp [h0]
    · rw [← hcard]
      have hsub : E ⊆ {(i₀, j₀)} := fun p hp ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        exact (Finset.mem_filter.mp hp).2 (hout p.1 p.2 hne).symm
      exact (Finset.card_le_card hsub).trans (by simp)

theorem two_le_alphabetSize_of_ge {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    2 ≤ alphabetSize q k := by
  rw [← card_orderedLetter q k (by omega)]
  let x0 := constLetter q k ⟨0, by omega⟩
  let x1 := constLetter q k ⟨1, by omega⟩
  have hne : x0 ≠ x1 := by
    intro h
    have hv := congrArg (fun σ : OrderedLetter q k ↦ (σ.vec ⟨0, hk⟩).val) h
    simp [x0, x1] at hv
  exact Fintype.one_lt_card_iff.mpr ⟨x0, x1, hne⟩

/-- Reconstruct an `OrderedSeq q k n` from an ambient `k × n` array, falling back to `0` on
non-monotone columns. -/
def seqFromRows {q k n : ℕ} (hq : 0 < q) (rows : Fin k → Fin n → Fin q) :
    OrderedSeq q k n :=
  fun j ↦ if h : Monotone (fun i ↦ rows i j) then ⟨fun i ↦ rows i j, h⟩
    else constLetter q k ⟨0, hq⟩

theorem seqFromRows_seqRow {q k n : ℕ} (hq : 0 < q) (c : OrderedSeq q k n) :
    seqFromRows hq (seqRow c) = c := by
  ext j i
  simp [seqFromRows, (c j).mono]

theorem sum_coord_sub_eq {q k n : ℕ} {c : OrderedSeq q k n} {y : Fin k → Fin n → Fin q}
    {i₀ : Fin k} {j₀ : Fin n} (hout : ∀ i j, (i, j) ≠ (i₀, j₀) → y i j = (c j).vec i)
    (f : Fin k → Fin n → Fin q → ℤ) :
    (∑ i : Fin k, ∑ j : Fin n, f i j (y i j)) -
      (∑ i : Fin k, ∑ j : Fin n, f i j ((c j).vec i)) =
      f i₀ j₀ (y i₀ j₀) - f i₀ j₀ ((c j₀).vec i₀) := by
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i₀]
  · exact Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [hout i₀ j (fun h ↦ hj (congrArg Prod.snd h)), sub_self])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hout i j (fun h ↦ hi (congrArg Prod.fst h)), sub_self]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem intCast_zmod_ne_zero {p : ℕ} {x : ℤ}
    (hx0 : x ≠ 0) (hxp : x.natAbs < p) : (x : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz
  have hnat : p ∣ x.natAbs := Int.natCast_dvd.mp hdvd
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hx0) hxp hnat

end SharedSubstitutionHelpers

/-! ### 2. Reduction from $1$-LME without wrap-around (`Lemma 6.1`) -/

section Lemma61

/-- A `1`-limited-magnitude error (`1`-LME) without wrap-around: `y` differs from `x` in at most
one coordinate, by `±1` in `ℕ` without wrap-around on `Fin Q`. -/
def IsOneLME {n Q : ℕ} (x y : Fin n → Fin Q) : Prop :=
  hammingDist x y ≤ 1 ∧ ∀ j : Fin n, ((y j).val : ℤ) - ((x j).val : ℤ) ∈ ({-1, 0, 1} : Set ℤ)

theorem isOneLME_def {n Q : ℕ} (x y : Fin n → Fin Q) :
    IsOneLME x y ↔
      hammingDist x y ≤ 1 ∧ ∀ j : Fin n, ((y j).val : ℤ) - ((x j).val : ℤ) ∈ ({-1, 0, 1} : Set ℤ) :=
  Iff.rfl

@[simp]
theorem isOneLME_self {n Q : ℕ} (x : Fin n → Fin Q) : IsOneLME x x :=
  ⟨by simp, fun _ ↦ by simp⟩

theorem isOneLME_symm {n Q : ℕ} {x y : Fin n → Fin Q} (h : IsOneLME x y) : IsOneLME y x := by
  refine ⟨hammingDist_comm x y ▸ h.1, fun j ↦ ?_⟩
  have hj := h.2 j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢
  omega

/-- A code `C ⊆ Σ_Q^n` corrects a `1`-LME without wrap-around. -/
def IsOneLMECode {n Q : ℕ} (C : Finset (Fin n → Fin Q)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin n → Fin Q, IsOneLME c₁ y → IsOneLME c₂ y → c₁ = c₂

theorem isOneLMECode_def {n Q : ℕ} (C : Finset (Fin n → Fin Q)) :
    IsOneLMECode C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin n → Fin Q, IsOneLME c₁ y → IsOneLME c₂ y → c₁ = c₂ :=
  Iff.rfl

private lemma monotone_finTwo_pair_diff_eq {k : ℕ} {v₁ v₂ : Fin k → Fin 2}
    (hm₁ : Monotone v₁) (hm₂ : Monotone v₂) {i₁ i₂ : Fin k} (hlt : i₁ < i₂)
    (h1 : v₁ i₁ ≠ v₂ i₁) (h2 : v₁ i₂ ≠ v₂ i₂) :
    ((v₁ i₁).val = 0 ∧ (v₁ i₂).val = 0 ∧ (v₂ i₁).val = 1 ∧ (v₂ i₂).val = 1) ∨
    ((v₁ i₁).val = 1 ∧ (v₁ i₂).val = 1 ∧ (v₂ i₁).val = 0 ∧ (v₂ i₂).val = 0) := by
  have hv₁ : (v₁ i₁).val ≤ (v₁ i₂).val := hm₁ hlt.le
  have hv₂ : (v₂ i₁).val ≤ (v₂ i₂).val := hm₂ hlt.le
  have h1' : (v₁ i₁).val ≠ (v₂ i₁).val := fun h ↦ h1 (Fin.ext h)
  have h2' : (v₁ i₂).val ≠ (v₂ i₂).val := fun h ↦ h2 (Fin.ext h)
  have ha := (v₁ i₁).isLt
  have hb := (v₁ i₂).isLt
  have hc := (v₂ i₁).isLt
  have hd := (v₂ i₂).isLt
  omega

private lemma isOneLME_of_eq_or_diff_one {n Q : ℕ} (x z : Fin n → Fin Q) (j₀ : Fin n)
    (hout : ∀ j : Fin n, j ≠ j₀ → z j = x j)
    (hat : ((z j₀).val : ℤ) - ((x j₀).val : ℤ) ∈ ({-1, 0, 1} : Set ℤ)) :
    IsOneLME x z := by
  refine ⟨?_, fun j ↦ ?_⟩
  · have hsub : Finset.univ.filter (fun j : Fin n ↦ x j ≠ z j) ⊆ {j₀} := fun j hj ↦ by
      rw [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hj).2 (hout j hne).symm
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hj : j = j₀
    · subst hj; exact hat
    · rw [hout j hj, sub_self]; simp

private lemma weight_diff_one_of_hammingDist_one {k : ℕ} {v₁ v₂ : Fin k → Fin 2}
    (hd : hammingDist v₁ v₂ = 1) :
    ((letterWeight 1 v₁ : ℤ) - (letterWeight 1 v₂ : ℤ) = 1 ∨
     (letterWeight 1 v₁ : ℤ) - (letterWeight 1 v₂ : ℤ) = -1) := by
  rw [hammingDist] at hd
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hd
  have hother : ∀ i : Fin k, i ≠ i₀ → v₁ i = v₂ i := fun i hne ↦ by
    by_contra h
    have hi : i ∈ Finset.univ.filter fun u : Fin k ↦ v₁ u ≠ v₂ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hi₀, Finset.mem_singleton] at hi
    exact hne hi
  have hi₀_mem : i₀ ∈ Finset.univ.filter fun u : Fin k ↦ v₁ u ≠ v₂ u := by
    rw [hi₀]; exact Finset.mem_singleton_self i₀
  have hne0 : v₁ i₀ ≠ v₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  rw [letterWeight_one_eq_sum, letterWeight_one_eq_sum]
  have hsub : (∑ i : Fin k, ((v₁ i).val : ℤ)) - ∑ i : Fin k, ((v₂ i).val : ℤ) =
      ((v₁ i₀).val : ℤ) - ((v₂ i₀).val : ℤ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · intro i _ hne; rw [hother i hne, sub_self]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  push_cast
  rw [hsub]
  have hlt1 := (v₁ i₀).isLt
  have hlt2 := (v₂ i₀).isLt
  have hne' : (v₁ i₀).val ≠ (v₂ i₀).val := fun h ↦ hne0 (Fin.ext h)
  omega

private lemma weight_diff_two_of_hammingDist_two {k : ℕ} {v₁ v₂ : Fin k → Fin 2}
    (hm₁ : Monotone v₁) (hm₂ : Monotone v₂) (hd : hammingDist v₁ v₂ = 2) :
    ((letterWeight 1 v₁ : ℤ) - (letterWeight 1 v₂ : ℤ) = 2 ∨
     (letterWeight 1 v₁ : ℤ) - (letterWeight 1 v₂ : ℤ) = -2) := by
  rw [hammingDist] at hd
  obtain ⟨i₁, i₂, hne12, hi12⟩ := Finset.card_eq_two.mp hd
  have hother : ∀ i : Fin k, i ≠ i₁ → i ≠ i₂ → v₁ i = v₂ i := fun i h1 h2 ↦ by
    by_contra h
    have hi : i ∈ Finset.univ.filter fun u : Fin k ↦ v₁ u ≠ v₂ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hi12, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> contradiction
  have hi1_mem : i₁ ∈ Finset.univ.filter fun u : Fin k ↦ v₁ u ≠ v₂ u := by
    rw [hi12]; exact Finset.mem_insert_self i₁ _
  have hi2_mem' : i₂ ∈ Finset.univ.filter fun u : Fin k ↦ v₁ u ≠ v₂ u := by
    rw [hi12]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
  have hdiff1 : v₁ i₁ ≠ v₂ i₁ := (Finset.mem_filter.mp hi1_mem).2
  have hdiff2 : v₁ i₂ ≠ v₂ i₂ := (Finset.mem_filter.mp hi2_mem').2
  rw [letterWeight_one_eq_sum, letterWeight_one_eq_sum]
  have hsub : (∑ i : Fin k, ((v₁ i).val : ℤ)) - ∑ i : Fin k, ((v₂ i).val : ℤ) =
      (((v₁ i₁).val : ℤ) - ((v₂ i₁).val : ℤ)) + (((v₁ i₂).val : ℤ) - ((v₂ i₂).val : ℤ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    have hi2_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi2_mem]
    have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, (((v₁ i).val : ℤ) - ((v₂ i).val : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi' := Finset.mem_erase.mp hi
        have hi'' := Finset.mem_erase.mp hi'.2
        rw [hother i hi''.1 hi'.1, sub_self]
    rw [hzero, add_zero]
  push_cast
  rw [hsub]
  rcases lt_or_gt_of_ne hne12 with hlt | hlt
  · rcases monotone_finTwo_pair_diff_eq hm₁ hm₂ hlt hdiff1 hdiff2 with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> [right; left] <;> omega
  · rcases monotone_finTwo_pair_diff_eq hm₁ hm₂ hlt hdiff2 hdiff1 with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> [right; left] <;> omega

/-- **Lemma 6.1** (`lem_reduce1`): if a code `C ⊆ Σ_{k+1}^n` can correct a `1`-LME without
wrap-around, then its image under `(orderedSeqTwoEquivWord k n).symm` is a binary `k`-resolution
`1`-CECC (`IsTotalSubCECC 1`). -/
theorem isTotalSubCECC_of_isOneLMECode {k n : ℕ} {C : Finset (Fin n → Fin (k + 1))}
    (hC : IsOneLMECode C) :
    IsTotalSubCECC 1 (C.image (orderedSeqTwoEquivWord k n).symm) := by
  classical
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
  rcases Finset.mem_image.mp hc₁ with ⟨w₁, hw₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨w₂, hw₂, rfl⟩
  set c₁ := (orderedSeqTwoEquivWord k n).symm w₁
  set c₂ := (orderedSeqTwoEquivWord k n).symm w₂
  have htri : ∑ j : Fin n, hammingDist (c₁ j).vec (c₂ j).vec ≤ 2 := by
    have hcols := sum_hammingDist_seqRow_eq_cols c₁ (seqRow c₂)
    simp only [seqRow_apply] at hcols
    rw [← hcols]
    have hsum : ∑ i : Fin k, hammingDist (seqRow c₁ i) (seqRow c₂ i) ≤
        ∑ i : Fin k, (hammingDist (seqRow c₁ i) (y i) + hammingDist (seqRow c₂ i) (y i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hammingDist_comm (seqRow c₂ i) (y i)]
      exact hammingDist_triangle (seqRow c₁ i) (y i) (seqRow c₂ i)
    rw [Finset.sum_add_distrib] at hsum
    omega
  set diffCols := Finset.univ.filter fun j : Fin n ↦ c₁ j ≠ c₂ j
  have hcol_pos : ∀ j : Fin n, j ∈ diffCols → 1 ≤ hammingDist (c₁ j).vec (c₂ j).vec := by
    intro j hj
    have hne : (c₁ j).vec ≠ (c₂ j).vec := fun h ↦ (Finset.mem_filter.mp hj).2 (OrderedLetter.ext h)
    exact Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hne)
  have hdiff_card : diffCols.card ≤ 2 := by
    calc diffCols.card
        = ∑ _j ∈ diffCols, 1 := by simp
      _ ≤ ∑ j ∈ diffCols, hammingDist (c₁ j).vec (c₂ j).vec := Finset.sum_le_sum hcol_pos
      _ ≤ ∑ j : Fin n, hammingDist (c₁ j).vec (c₂ j).vec :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ 2 := htri
  have hout_eq : ∀ j : Fin n, j ∉ diffCols → w₁ j = w₂ j := fun j hj ↦ by
    apply Fin.ext
    rw [← orderedSeqTwoEquivWord_symm_weight k n w₁ j,
      ← orderedSeqTwoEquivWord_symm_weight k n w₂ j]
    have hceq : c₁ j = c₂ j := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [show ((orderedSeqTwoEquivWord k n).symm w₁) j =
      ((orderedSeqTwoEquivWord k n).symm w₂) j from hceq]
  have h_eq_w : w₁ = w₂ := by
    rcases Nat.lt_or_eq_of_le hdiff_card with hlt2 | h2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
      · funext j
        exact hout_eq j (by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty j)
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hout_w : ∀ j : Fin n, j ≠ j₀ → w₁ j = w₂ j := fun j hne ↦
          hout_eq j (by rw [hj₀, Finset.mem_singleton]; exact hne)
        have hd_le2 : hammingDist (c₁ j₀).vec (c₂ j₀).vec ≤ 2 :=
          (Finset.single_le_sum (f := fun j : Fin n ↦ hammingDist (c₁ j).vec (c₂ j).vec)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans htri
        have hd_pos : 1 ≤ hammingDist (c₁ j₀).vec (c₂ j₀).vec :=
          hcol_pos j₀ (by rw [hj₀]; exact Finset.mem_singleton_self j₀)
        rcases Nat.lt_or_eq_of_le hd_le2 with hd_lt | hd_eq2
        · have hd1 : hammingDist (c₁ j₀).vec (c₂ j₀).vec = 1 := by omega
          have hwd := weight_diff_one_of_hammingDist_one hd1
          rw [orderedSeqTwoEquivWord_symm_weight k n w₁ j₀,
            orderedSeqTwoEquivWord_symm_weight k n w₂ j₀] at hwd
          refine hC w₁ hw₁ w₂ hw₂ w₂ ?_ (isOneLME_self w₂)
          exact isOneLME_of_eq_or_diff_one w₁ w₂ j₀ (fun j hne ↦ (hout_w j hne).symm)
            (by rcases hwd with h | h <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
              omega)
        · have hwd := weight_diff_two_of_hammingDist_two (c₁ j₀).mono (c₂ j₀).mono hd_eq2
          rw [orderedSeqTwoEquivWord_symm_weight k n w₁ j₀,
            orderedSeqTwoEquivWord_symm_weight k n w₂ j₀] at hwd
          let mid : Fin (k + 1) := ⟨((w₁ j₀).val + (w₂ j₀).val) / 2, by
            have := (w₁ j₀).isLt; have := (w₂ j₀).isLt; omega⟩
          let z : Fin n → Fin (k + 1) := Function.update w₁ j₀ mid
          refine hC w₁ hw₁ w₂ hw₂ z ?_ ?_
          · exact isOneLME_of_eq_or_diff_one w₁ z j₀ (fun j hne ↦ Function.update_of_ne hne _ _)
              (by simp only [z, Function.update_self, mid]; rcases hwd with h | h <;>
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega)
          · exact isOneLME_of_eq_or_diff_one w₂ z j₀
              (fun j hne ↦ (Function.update_of_ne hne _ _).trans (hout_w j hne))
              (by simp only [z, Function.update_self, mid]; rcases hwd with h | h <;>
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega)
    · obtain ⟨j₁, j₂, hne12, hj12⟩ := Finset.card_eq_two.mp h2
      have hd1_pos : 1 ≤ hammingDist (c₁ j₁).vec (c₂ j₁).vec :=
        hcol_pos j₁ (by rw [hj12]; exact Finset.mem_insert_self j₁ _)
      have hd2_pos : 1 ≤ hammingDist (c₁ j₂).vec (c₂ j₂).vec :=
        hcol_pos j₂ (by rw [hj12]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
      have hpair_sum :
          hammingDist (c₁ j₁).vec (c₂ j₁).vec + hammingDist (c₁ j₂).vec (c₂ j₂).vec ≤ 2 := by
        calc hammingDist (c₁ j₁).vec (c₂ j₁).vec + hammingDist (c₁ j₂).vec (c₂ j₂).vec
            = ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), hammingDist (c₁ j).vec (c₂ j).vec := by
                rw [Finset.sum_pair hne12]
          _ ≤ ∑ j : Fin n, hammingDist (c₁ j).vec (c₂ j).vec :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ ≤ 2 := htri
      have hd1_eq : hammingDist (c₁ j₁).vec (c₂ j₁).vec = 1 := by omega
      have hd2_eq : hammingDist (c₁ j₂).vec (c₂ j₂).vec = 1 := by omega
      have hwd1 := weight_diff_one_of_hammingDist_one hd1_eq
      have hwd2 := weight_diff_one_of_hammingDist_one hd2_eq
      rw [orderedSeqTwoEquivWord_symm_weight k n w₁ j₁,
        orderedSeqTwoEquivWord_symm_weight k n w₂ j₁] at hwd1
      rw [orderedSeqTwoEquivWord_symm_weight k n w₁ j₂,
        orderedSeqTwoEquivWord_symm_weight k n w₂ j₂] at hwd2
      let z : Fin n → Fin (k + 1) := Function.update w₁ j₁ (w₂ j₁)
      refine hC w₁ hw₁ w₂ hw₂ z ?_ ?_
      · exact isOneLME_of_eq_or_diff_one w₁ z j₁ (fun j hne ↦ Function.update_of_ne hne _ _)
          (by simp only [z, Function.update_self]; rcases hwd1 with h | h <;>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega)
      · exact isOneLME_of_eq_or_diff_one w₂ z j₂
          (fun j hne ↦ by
            by_cases hj1 : j = j₁
            · subst hj1; simp [z]
            · have hz : z j = w₁ j := Function.update_of_ne hj1 _ _
              rw [hz]
              exact hout_eq j (by rw [hj12, Finset.mem_insert, Finset.mem_singleton]; tauto))
          (by simp only [z, Function.update_of_ne hne12.symm]; rcases hwd2 with h | h <;>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> omega)
  dsimp only [c₁, c₂]
  rw [h_eq_w]

/-- **Lemma 6.1** (`lem_reduce1`, code-space form): if `C : Finset (OrderedSeq 2 k n)` has
`IsOneLMECode (C.image (orderedSeqTwoEquivWord k n))`, then `IsTotalSubCECC 1 C`. -/
theorem isTotalSubCECC_of_isOneLMECode_seq {k n : ℕ} {C : Finset (OrderedSeq 2 k n)}
    (hC : IsOneLMECode (C.image (orderedSeqTwoEquivWord k n))) :
    IsTotalSubCECC 1 C := by
  have himg := isTotalSubCECC_of_isOneLMECode hC
  have hceq :
      (C.image (orderedSeqTwoEquivWord k n)).image (orderedSeqTwoEquivWord k n).symm = C := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨c', hc', rfl⟩, rfl⟩
      simpa using hc'
    · intro hc
      exact ⟨orderedSeqTwoEquivWord k n c, ⟨c, hc, rfl⟩,
        (orderedSeqTwoEquivWord k n).symm_apply_apply c⟩
  rwa [hceq] at himg

end Lemma61

/-! ### 3. Algorithm 5 and Theorem 6.1 (`alg_leecoder1`, `thm_leecoder1`) -/

section Theorem61

/-- The `1`-LME parity-check code $\mathcal{C}(n; Q, a) = \{\mathbf{c} \in \Sigma_Q^n :
\mathrm{VT}(\mathbf{c}) \equiv a \pmod{2n + 1}\}$. -/
def codeOneLME (n Q a : ℕ) : Finset (Fin n → Fin Q) :=
  Finset.univ.filter fun c ↦ (finVT c : ZMod (2 * n + 1)) = a

@[simp]
theorem mem_codeOneLME_iff {n Q a : ℕ} {c : Fin n → Fin Q} :
    c ∈ codeOneLME n Q a ↔ (finVT c : ZMod (2 * n + 1)) = (a : ZMod (2 * n + 1)) := by
  simp only [codeOneLME, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Computable `1`-LME decoder for `codeOneLME n Q a`. -/
def oneLMEDecode (n Q a : ℕ) (y : Fin n → Fin Q) : Fin n → Fin Q :=
  if hQ : 0 < Q then
    let Δ : ZMod (2 * n + 1) := (finVT y : ZMod (2 * n + 1)) - a
    if h0 : Δ.val = 0 then y
    else if hle : Δ.val ≤ n then
      let j : Fin n := ⟨Δ.val - 1, by omega⟩
      Function.update y j ⟨(y j).val - 1, by have := (y j).isLt; omega⟩
    else
      let j : Fin n := ⟨2 * n - Δ.val, by have := ZMod.val_lt Δ; omega⟩
      if hlt : (y j).val + 1 < Q then
        Function.update y j ⟨(y j).val + 1, hlt⟩
      else y
  else y

/-- **Theorem 6.1** (`thm_leecoder1`, decoding): `oneLMEDecode` exactly recovers `c ∈ codeOneLME`
from any `y` with `IsOneLME c y`. -/
theorem oneLMEDecode_eq {n Q a : ℕ} {c y : Fin n → Fin Q} (hc : c ∈ codeOneLME n Q a)
    (hy : IsOneLME c y) : oneLMEDecode n Q a y = c := by
  by_cases hQ : 0 < Q
  · rcases hy with ⟨hdist, hdiff⟩
    rw [mem_codeOneLME_iff] at hc
    set Δ : ZMod (2 * n + 1) := (finVT y : ZMod (2 * n + 1)) - a
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdist with h0 | h1
    · have hyc : y = c := funext fun j ↦ by
        by_contra hne
        exact Finset.notMem_empty j (Finset.card_eq_zero.mp h0 ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩)
      have hΔ0 : ((finVT c : ZMod (2 * n + 1)) - a).val = 0 := by
        rw [hc, sub_self, ZMod.val_zero]
      dsimp only [oneLMEDecode]
      rw [dite_eq_left hQ, hyc, dite_eq_left hΔ0]
    · obtain ⟨j₀, hj₀⟩ :=
        Finset.card_eq_one.mp (h1 : (Finset.univ.filter fun j : Fin n ↦ c j ≠ y j).card = 1)
      have hj₀_mem : j₀ ∈ Finset.univ.filter fun j : Fin n ↦ c j ≠ y j := by
        rw [hj₀]; exact Finset.mem_singleton_self j₀
      have hne0 : c j₀ ≠ y j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hother : ∀ j : Fin n, j ≠ j₀ → c j = y j := fun j hne ↦ by
        by_contra h
        have hj : j ∈ Finset.univ.filter fun u : Fin n ↦ c u ≠ y u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hj₀, Finset.mem_singleton] at hj
        exact hne hj
      have hvt_diff : (finVT y : ℤ) - (finVT c : ℤ) =
          (j₀.val + 1 : ℤ) * (((y j₀).val : ℤ) - ((c j₀).val : ℤ)) := by
        simp only [finVT_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j₀]
        · push_cast; ring
        · intro j _ hne; rw [← hother j hne]; ring
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hΔ_eq : Δ = (((finVT y : ℤ) - (finVT c : ℤ) : ℤ) : ZMod (2 * n + 1)) := by
        dsimp only [Δ]; push_cast; rw [hc, sub_eq_add_neg]
      have hδ_ne : ((y j₀).val : ℤ) - ((c j₀).val : ℤ) ≠ 0 := fun h ↦
        hne0 (Fin.ext (by omega))
      rcases hdiff j₀ with hm1 | h0' | hp1
      · have hΔ_cast : Δ = ((2 * n + 1 - (j₀.val + 1) : ℕ) : ZMod (2 * n + 1)) := by
          rw [hΔ_eq, hvt_diff, hm1]
          have hlt_n := j₀.isLt
          have hsub : ((2 * n + 1 - (j₀.val + 1) : ℕ) : ℤ) =
              2 * n + 1 - (j₀.val + 1 : ℤ) := by omega
          have hmod : (((j₀.val + 1 : ℤ) * -1 : ℤ) : ZMod (2 * n + 1)) =
              (((2 * n + 1 - (j₀.val + 1) : ℕ) : ℤ) : ZMod (2 * n + 1)) := by
            rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
            exact ⟨1, by omega⟩
          simpa using hmod
        have hlt_mod : 2 * n + 1 - (j₀.val + 1) < 2 * n + 1 := by have := j₀.isLt; omega
        have hΔ_val : Δ.val = 2 * n + 1 - (j₀.val + 1) := by
          rw [hΔ_cast, ZMod.val_natCast_of_lt hlt_mod]
        have hΔ_nz : Δ.val ≠ 0 := by have := j₀.isLt; omega
        have hΔ_nle : ¬ Δ.val ≤ n := by have := j₀.isLt; omega
        have hj_eq : (⟨2 * n - Δ.val, by have := ZMod.val_lt Δ; omega⟩ : Fin n) = j₀ := by
          apply Fin.ext; dsimp only; rw [hΔ_val]; have := j₀.isLt; omega
        have hlt_Q : (y j₀).val + 1 < Q := by have := (c j₀).isLt; omega
        have hlt_Q' : (y ⟨2 * n - Δ.val, by have := ZMod.val_lt Δ; omega⟩).val + 1 < Q := by
          rw [hj_eq]; exact hlt_Q
        dsimp only [oneLMEDecode]
        rw [dite_eq_left hQ, dite_eq_right hΔ_nz, dite_eq_right hΔ_nle, dite_eq_left hlt_Q']
        ext j
        simp only [Function.update_apply]
        split_ifs with hj
        · dsimp only
          rw [hj, hj_eq]
          omega
        · rw [← hother j (by rw [← hj_eq]; exact hj)]
      · exact False.elim (hδ_ne h0')
      · have hp1' : ((y j₀).val : ℤ) - ((c j₀).val : ℤ) = 1 := hp1
        have hΔ_cast : Δ = ((j₀.val + 1 : ℕ) : ZMod (2 * n + 1)) := by
          rw [hΔ_eq, hvt_diff, hp1']
          push_cast; ring
        have hlt_mod : j₀.val + 1 < 2 * n + 1 := by have := j₀.isLt; omega
        have hΔ_val : Δ.val = j₀.val + 1 := by
          rw [hΔ_cast, ZMod.val_natCast_of_lt hlt_mod]
        have hΔ_nz : Δ.val ≠ 0 := by omega
        have hΔ_le : Δ.val ≤ n := by have := j₀.isLt; omega
        have hj_eq : (⟨Δ.val - 1, by omega⟩ : Fin n) = j₀ := by
          apply Fin.ext; dsimp only; rw [hΔ_val]; simp
        dsimp only [oneLMEDecode]
        rw [dite_eq_left hQ, dite_eq_right hΔ_nz, dite_eq_left hΔ_le]
        ext j
        simp only [Function.update_apply]
        split_ifs with hj
        · have hyval : (y ⟨((finVT y : ZMod (2 * n + 1)) - a).val - 1,
              by change Δ.val - 1 < n; omega⟩).val = (y j₀).val :=
            congrArg (fun idx ↦ (y idx).val) hj_eq
          have hjj0 : j = j₀ := hj.trans hj_eq
          dsimp only
          rw [hjj0, hyval]
          omega
        · rw [← hother j (by rw [← hj_eq]; exact hj)]
  · ext j
    exact absurd (c j).isLt (by omega)

/-- **Theorem 6.1** (`thm_leecoder1`, `1`-LME correction): `codeOneLME n Q a` corrects a `1`-LME
without wrap-around. -/
theorem isOneLMECode_codeOneLME (n Q a : ℕ) : IsOneLMECode (codeOneLME n Q a) :=
  fun _ hc₁ _ hc₂ _ hy₁ hy₂ ↦
    (oneLMEDecode_eq hc₁ hy₁).symm.trans (oneLMEDecode_eq hc₂ hy₂)

/-- **Theorem 6.1** (`thm_leecoder1`, existential redundancy): for `Q ≥ 2`, there exists
`0 ≤ a ≤ 2n` such that `codeOneLME n Q a` has redundancy at most `log_Q(2n + 1)`. -/
theorem exists_codeOneLME_redundancy_le {n Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ a : ℕ, a ≤ 2 * n ∧ IsOneLMECode (codeOneLME n Q a) ∧ 0 < (codeOneLME n Q a).card ∧
      ((Q : ℝ) ^ n / (2 * n + 1 : ℝ) ≤ ((codeOneLME n Q a).card : ℝ)) ∧
      codeRedundancyBase Q n (codeOneLME n Q a) ≤ Real.logb (Q : ℝ) ((2 * n + 1 : ℕ) : ℝ) := by
  let f : (Fin n → Fin Q) → ZMod (2 * n + 1) := fun c ↦ (finVT c : ZMod (2 * n + 1))
  obtain ⟨aZ, hpos, hcard, hred⟩ := exists_word_codeRedundancyBase_le_of_partition hQ f
  have hCeq : codeOneLME n Q aZ.val = Finset.univ.filter fun c ↦ f c = aZ := by
    ext c; simp [mem_codeOneLME_iff, f]
  refine ⟨aZ.val, Nat.lt_succ_iff.mp (ZMod.val_lt aZ),
    isOneLMECode_codeOneLME n Q aZ.val, ?_, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]; simpa [ZMod.card] using hcard
  · rw [hCeq]; simpa [ZMod.card] using hred

/-- Redundancy length `⌈log_Q(n)⌉ + 1` of `Algorithm 5`. -/
def leecoder1RedundancyLen (Q n : ℕ) : ℕ :=
  Nat.clog Q n + 1

theorem leecoder1RedundancyLen_def (Q n : ℕ) :
    leecoder1RedundancyLen Q n = Nat.clog Q n + 1 :=
  rfl

theorem pow_lt_of_lt_clog {Q n r : ℕ} (hQ : 2 ≤ Q) (hn : 2 ≤ n) (hr : r < Nat.clog Q n) :
    Q ^ r < n := by
  have hpow_mono := Nat.pow_le_pow_right (by omega : 1 ≤ Q) (Nat.le_pred_of_lt hr)
  have hlt : Q ^ (Nat.clog Q n - 1) < n := by
    by_contra hcon
    have h2 := (Nat.clog_le_iff_le_pow (by omega : 1 < Q)).mpr (not_lt.mp hcon)
    have hpos := Nat.clog_pos (by omega : 1 < Q) (by omega : 1 < n)
    omega
  exact lt_of_le_of_lt hpow_mono hlt

/-- Parity positions $S = \{Q^r - 1 : 0 \le r < \lceil \log_Q(n) \rceil\} \subseteq \mathrm{Fin}\,n$
(corresponding 1-based to $\{Q^r\}$). -/
def leecoder1ParityPos (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n) :
    Fin (Nat.clog Q n) ↪o Fin n where
  toFun r := ⟨Q ^ r.val - 1, by
    have hlt := pow_lt_of_lt_clog hQ hn r.isLt
    have hpos : 1 ≤ Q ^ r.val := Nat.one_le_pow _ _ (by omega)
    omega⟩
  inj' r₁ r₂ heq := by
    have h1 := Nat.one_le_pow r₁.val Q (by omega)
    have h2 := Nat.one_le_pow r₂.val Q (by omega)
    have hv := congrArg Fin.val heq
    change Q ^ r₁.val - 1 = Q ^ r₂.val - 1 at hv
    have hpow : Q ^ r₁.val = Q ^ r₂.val := by omega
    exact Fin.ext (Nat.pow_right_injective hQ hpow)
  map_rel_iff' {r₁ r₂} := by
    have h1 := Nat.one_le_pow r₁.val Q (by omega)
    have h2 := Nat.one_le_pow r₂.val Q (by omega)
    change Q ^ r₁.val - 1 ≤ Q ^ r₂.val - 1 ↔ r₁.val ≤ r₂.val
    exact ⟨fun h ↦ (Nat.pow_le_pow_iff_right hQ).mp (by omega),
      fun h ↦ Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1⟩

@[simp]
theorem leecoder1ParityPos_val {Q n : ℕ} (hQ : 2 ≤ Q) (hn : 2 ≤ n) (r : Fin (Nat.clog Q n)) :
    (leecoder1ParityPos Q n hQ hn r).val + 1 = Q ^ r.val := by
  change Q ^ r.val - 1 + 1 = Q ^ r.val
  have := Nat.one_le_pow r.val Q (by omega); omega

theorem leecoder1ParityPos_lt_last {Q n : ℕ} (hQ : 2 ≤ Q) (hn : 2 ≤ n)
    (r : Fin (Nat.clog Q n)) :
    (leecoder1ParityPos Q n hQ hn r).val < n - 1 := by
  have hlt := pow_lt_of_lt_clog hQ hn r.isLt
  have h1 := Nat.one_le_pow r.val Q (by omega)
  change Q ^ r.val - 1 < n - 1
  omega

/-- Combined parity index set $T = S \cup \{n - 1\} \subseteq \mathrm{Fin}\, n$ of size
`⌈log_Q(n)⌉ + 1`. -/
def leecoder1ParitySet (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n) : Finset (Fin n) :=
  insert ⟨n - 1, by omega⟩ (Finset.univ.image (leecoder1ParityPos Q n hQ hn))

theorem card_leecoder1ParitySet (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n) :
    (leecoder1ParitySet Q n hQ hn).card = leecoder1RedundancyLen Q n := by
  have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉ Finset.univ.image (leecoder1ParityPos Q n hQ hn) := by
    rw [Finset.mem_image]
    rintro ⟨r, _, hr⟩
    have hlt := leecoder1ParityPos_lt_last hQ hn r
    have hv := congrArg Fin.val hr
    dsimp at hv
    omega
  rw [leecoder1ParitySet, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (leecoder1ParityPos Q n hQ hn).injective,
    Finset.card_univ, Fintype.card_fin, leecoder1RedundancyLen_def, add_comm]

theorem leecoder1RedundancyLen_le (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n) :
    leecoder1RedundancyLen Q n ≤ n := by
  rw [← card_leecoder1ParitySet Q n hQ hn]
  simpa using Finset.card_le_univ (leecoder1ParitySet Q n hQ hn)

theorem card_leecoder1InfoFinset (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n) :
    (Finset.univ \ leecoder1ParitySet Q n hQ hn).card = n - leecoder1RedundancyLen Q n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_leecoder1ParitySet]

/-- Ordered information positions $[n] \setminus T$ for `algLeecoder1`. -/
def leecoder1InfoPos (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n) :
    Fin (n - leecoder1RedundancyLen Q n) ↪o Fin n :=
  (Finset.univ \ leecoder1ParitySet Q n hQ hn).orderEmbOfFin
    (card_leecoder1InfoFinset Q n hQ hn)

theorem leecoder1InfoPos_not_mem_paritySet {Q n : ℕ} (hQ : 2 ≤ Q) (hn : 2 ≤ n)
    (u : Fin (n - leecoder1RedundancyLen Q n)) :
    leecoder1InfoPos Q n hQ hn u ∉ leecoder1ParitySet Q n hQ hn :=
  (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem
    (Finset.univ \ leecoder1ParitySet Q n hQ hn)
    (card_leecoder1InfoFinset Q n hQ hn) u)).2

/-- **Algorithm 5** (`alg_leecoder1`): systematic encoder mapping
$\mathbf{x} \in \Sigma_Q^{n - \lceil \log_Q(n) \rceil - 1}$ into $\mathcal{C}(n; Q, a)$ for
$Q \ge 3$ and $n \ge 2$ (leaving `c[n - 1] = 0` when `d = 0`, matching `ll. 1545, 1551`). -/
def algLeecoder1 (Q n a : ℕ) (hQ : 3 ≤ Q) (hn : 2 ≤ n)
    (x : Fin (n - leecoder1RedundancyLen Q n) → Fin Q) : Fin n → Fin Q :=
  let m := Nat.clog Q n
  let S := Finset.univ.image (leecoder1ParityPos Q n (by omega) hn)
  let T := leecoder1ParitySet Q n (by omega) hn
  let infoIso := (Finset.univ \ T).orderIsoOfFin (card_leecoder1InfoFinset Q n (by omega) hn)
  let parityIso := S.orderIsoOfFin (by
    rw [Finset.card_image_of_injective Finset.univ (leecoder1ParityPos Q n (by omega) hn).injective,
      Finset.card_univ, Fintype.card_fin])
  let c₀ : Fin n → Fin Q := fun j ↦
    if hj : j ∈ T then ⟨0, by omega⟩
    else x (infoIso.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  let d : ℕ := ((a : ZMod (2 * n + 1)) - (finVT c₀ : ZMod (2 * n + 1))).val
  fun j ↦
    if hjS : j ∈ S then
      let r := parityIso.symm ⟨j, hjS⟩
      if d < n then expanSeq Q m (by omega) d r
      else if d < 2 * n then expanSeq Q m (by omega) (d - n) r
      else ⟨0, by omega⟩
    else if j = ⟨n - 1, by omega⟩ then
      if d < n then ⟨0, by omega⟩
      else if d < 2 * n then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    else c₀ j

private lemma parityIso_symm_leecoder1ParityPos (Q n : ℕ) (hQ : 2 ≤ Q) (hn : 2 ≤ n)
    (r : Fin (Nat.clog Q n)) :
    let S := Finset.univ.image (leecoder1ParityPos Q n hQ hn)
    (S.orderIsoOfFin (by
      rw [Finset.card_image_of_injective Finset.univ (leecoder1ParityPos Q n hQ hn).injective,
        Finset.card_univ, Fintype.card_fin])).symm
      ⟨leecoder1ParityPos Q n hQ hn r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩ = r := by
  let S := Finset.univ.image (leecoder1ParityPos Q n hQ hn)
  have hcard : S.card = Nat.clog Q n := by
    rw [Finset.card_image_of_injective Finset.univ (leecoder1ParityPos Q n hQ hn).injective,
      Finset.card_univ, Fintype.card_fin]
  apply (S.orderIsoOfFin hcard).injective
  rw [(S.orderIsoOfFin hcard).apply_symm_apply]
  have heq := Finset.orderEmbOfFin_unique hcard
    (fun r' ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r'))
    (leecoder1ParityPos Q n hQ hn).strictMono
  exact Subtype.ext ((congrFun heq r).trans (Finset.coe_orderIsoOfFin_apply S hcard r).symm)

/-- Systematicity of `Algorithm 5`: `algLeecoder1` agrees with `x` on `leecoder1InfoPos`. -/
theorem algLeecoder1_infoPos {Q n a : ℕ} (hQ : 3 ≤ Q) (hn : 2 ≤ n)
    (x : Fin (n - leecoder1RedundancyLen Q n) → Fin Q)
    (u : Fin (n - leecoder1RedundancyLen Q n)) :
    algLeecoder1 Q n a hQ hn x (leecoder1InfoPos Q n (by omega) hn u) = x u := by
  have hnotT := leecoder1InfoPos_not_mem_paritySet (by omega) hn u
  have hnotS : leecoder1InfoPos Q n (by omega) hn u ∉
      Finset.univ.image (leecoder1ParityPos Q n (by omega) hn) :=
    fun h ↦ hnotT (Finset.mem_insert_of_mem h)
  have hneN : leecoder1InfoPos Q n (by omega) hn u ≠ ⟨n - 1, by omega⟩ :=
    fun h ↦ hnotT (h ▸ Finset.mem_insert_self _ _)
  dsimp only [algLeecoder1]
  rw [dite_eq_right hnotS, ite_eq_right hneN, dite_eq_right hnotT]
  let T := leecoder1ParitySet Q n (by omega) hn
  let infoIso := (Finset.univ \ T).orderIsoOfFin (card_leecoder1InfoFinset Q n (by omega) hn)
  have hsymm : infoIso.symm ⟨leecoder1InfoPos Q n (by omega) hn u,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT⟩⟩ = u := by
    apply infoIso.injective; rw [infoIso.apply_symm_apply]; rfl
  rw [hsymm]

theorem algLeecoder1_injective {Q n a : ℕ} (hQ : 3 ≤ Q) (hn : 2 ≤ n) :
    Function.Injective (algLeecoder1 Q n a hQ hn) := by
  intro x₁ x₂ h
  ext u
  have hu := congrFun h (leecoder1InfoPos Q n (by omega) hn u)
  rw [algLeecoder1_infoPos, algLeecoder1_infoPos] at hu
  exact congrArg Fin.val hu

/-- **Theorem 6.1** (`thm_leecoder1`, membership): `algLeecoder1` outputs codewords in
`codeOneLME n Q a`. -/
theorem algLeecoder1_mem_codeOneLME {Q n a : ℕ} (hQ : 3 ≤ Q) (hn : 2 ≤ n)
    (x : Fin (n - leecoder1RedundancyLen Q n) → Fin Q) :
    algLeecoder1 Q n a hQ hn x ∈ codeOneLME n Q a := by
  rw [mem_codeOneLME_iff]
  let m := Nat.clog Q n
  let S := Finset.univ.image (leecoder1ParityPos Q n (by omega) hn)
  let T := leecoder1ParitySet Q n (by omega) hn
  let infoIso := (Finset.univ \ T).orderIsoOfFin (card_leecoder1InfoFinset Q n (by omega) hn)
  let c₀ : Fin n → Fin Q := fun j ↦
    if hj : j ∈ T then ⟨0, by omega⟩
    else x (infoIso.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  let d : ℕ := ((a : ZMod (2 * n + 1)) - (finVT c₀ : ZMod (2 * n + 1))).val
  let c := algLeecoder1 Q n a hQ hn x
  have hlast_notS : (⟨n - 1, by omega⟩ : Fin n) ∉ S := by
    rw [Finset.mem_image]
    rintro ⟨r, _, hr⟩
    have hlt := leecoder1ParityPos_lt_last (by omega) hn r
    have hv := congrArg Fin.val hr
    dsimp at hv
    omega
  have hc_info : ∑ j ∈ Finset.univ \ T, (j.val + 1) * (c j).val = finVT c₀ := by
    have hsplit : finVT c₀ = ∑ j ∈ Finset.univ \ T, (j.val + 1) * (c₀ j).val := by
      rw [finVT_def, ← Finset.sum_sdiff (Finset.subset_univ T)]
      have hT0 : ∑ j ∈ T, (j.val + 1) * (c₀ j).val = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [c₀, hj]
      rw [hT0, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnotT : j ∉ T := (Finset.mem_sdiff.mp hj).2
    have hnotS : j ∉ S := fun h ↦ hnotT (Finset.mem_insert_of_mem h)
    have hneN : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ hnotT (h ▸ Finset.mem_insert_self _ _)
    have hceq : c j = c₀ j := by
      dsimp only [c, algLeecoder1]
      rw [dite_eq_right hnotS, ite_eq_right hneN]
    rw [hceq]
  have hn_le_pow : n ≤ Q ^ m := Nat.le_pow_clog (by omega : 1 < Q) n
  have hd_lt_mod : d < 2 * n + 1 := ZMod.val_lt _
  have hc_S : ∀ v : ℕ, v < Q ^ m →
      (∀ r : Fin m, c (leecoder1ParityPos Q n (by omega) hn r) = expanSeq Q m (by omega) v r) →
      ∑ j ∈ S, (j.val + 1) * (c j).val = v := by
    intro v hv hcr
    rw [Finset.sum_image (f := fun j ↦ (j.val + 1) * (c j).val)
      (g := leecoder1ParityPos Q n (by omega) hn)
      (fun r₁ _ r₂ _ h ↦ (leecoder1ParityPos Q n (by omega) hn).injective h)]
    have hexp :
        ∑ r : Fin m, ((leecoder1ParityPos Q n (by omega) hn r).val + 1) *
            (c (leecoder1ParityPos Q n (by omega) hn r)).val =
          expanDecode Q m (expanSeq Q m (by omega) v) := by
      rw [expanDecode_def]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [leecoder1ParityPos_val, hcr r, mul_comm]
    rw [hexp, expanDecode_expanSeq (by omega) m v hv]
  have hc_T : ∑ j ∈ T, (j.val + 1) * (c j).val = d := by
    rw [show T = insert ⟨n - 1, by omega⟩ S from rfl, Finset.sum_insert hlast_notS]
    by_cases h1 : d < n
    · have hS_eq := hc_S d (lt_of_lt_of_le h1 hn_le_pow) fun r ↦ by
        have hm : leecoder1ParityPos Q n (by omega) hn r ∈ S :=
          Finset.mem_image_of_mem _ (Finset.mem_univ r)
        dsimp only [c, algLeecoder1]
        rw [dite_eq_left hm, parityIso_symm_leecoder1ParityPos, ite_eq_left h1]
      have hlast_eq : (c ⟨n - 1, by omega⟩).val = 0 := by
        dsimp only [c, algLeecoder1]
        rw [dite_eq_right hlast_notS, ite_eq_left rfl, ite_eq_left h1]
      rw [hS_eq, hlast_eq, mul_zero, zero_add]
    · by_cases h2 : d < 2 * n
      · have hS_eq := hc_S (d - n) (by omega) fun r ↦ by
          have hm : leecoder1ParityPos Q n (by omega) hn r ∈ S :=
            Finset.mem_image_of_mem _ (Finset.mem_univ r)
          dsimp only [c, algLeecoder1]
          rw [dite_eq_left hm, parityIso_symm_leecoder1ParityPos, ite_eq_right h1, ite_eq_left h2]
        have hlast_eq : (c ⟨n - 1, by omega⟩).val = 1 := by
          dsimp only [c, algLeecoder1]
          rw [dite_eq_right hlast_notS, ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2]
        rw [hS_eq, hlast_eq]
        change (n - 1 + 1) * 1 + (d - n) = d
        omega
      · have hd2n : d = 2 * n := by omega
        have hS_eq : ∑ j ∈ S, (j.val + 1) * (c j).val = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hcj : c j = ⟨0, by omega⟩ := by
              dsimp only [c, algLeecoder1]
              rw [dite_eq_left hj, ite_eq_right h1, ite_eq_right h2]
            rw [hcj]; simp
        have hlast_eq : (c ⟨n - 1, by omega⟩).val = 2 := by
          dsimp only [c, algLeecoder1]
          rw [dite_eq_right hlast_notS, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]
        rw [hS_eq, hlast_eq]
        change (n - 1 + 1) * 2 + 0 = d
        omega
  rw [finVT_def, ← Finset.sum_sdiff (Finset.subset_univ T), hc_info, hc_T, Nat.cast_add,
    ZMod.natCast_zmod_val]
  ring

/-- Explicit systematic decoder for `algLeecoder1` recovering `x` under any `1`-LME. -/
def decLeecoder1 (Q n a : ℕ) (hQ : 3 ≤ Q) (hn : 2 ≤ n) (y : Fin n → Fin Q) :
    Fin (n - leecoder1RedundancyLen Q n) → Fin Q :=
  fun u ↦ oneLMEDecode n Q a y (leecoder1InfoPos Q n (by omega) hn u)

theorem decLeecoder1_algLeecoder1 {Q n a : ℕ} (hQ : 3 ≤ Q) (hn : 2 ≤ n)
    (x : Fin (n - leecoder1RedundancyLen Q n) → Fin Q) {y : Fin n → Fin Q}
    (hy : IsOneLME (algLeecoder1 Q n a hQ hn x) y) :
    decLeecoder1 Q n a hQ hn y = x := by
  ext u
  rw [decLeecoder1, oneLMEDecode_eq (algLeecoder1_mem_codeOneLME hQ hn x) hy,
    algLeecoder1_infoPos]

/-- **Theorem 6.1** (`thm_leecoder1`, systematic redundancy): the image of `algLeecoder1` has
exact redundancy `⌈log_Q(n)⌉ + 1`. -/
theorem codeRedundancyBase_algLeecoder1 {Q n a : ℕ} (hQ : 3 ≤ Q) (hn : 2 ≤ n) :
    codeRedundancyBase Q n (Finset.univ.image (algLeecoder1 Q n a hQ hn)) =
      (Nat.ceil (Real.logb (Q : ℝ) (n : ℝ)) : ℝ) + 1 := by
  have hcard : (Finset.univ.image (algLeecoder1 Q n a hQ hn)).card =
      Q ^ (n - leecoder1RedundancyLen Q n) := by
    rw [Finset.card_image_of_injective _ (algLeecoder1_injective hQ hn), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hm_le : leecoder1RedundancyLen Q n ≤ n := leecoder1RedundancyLen_le Q n (by omega) hn
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
  rw [codeRedundancyBase_def, hcard]
  have hsplit : (Q : ℝ) ^ n / ((Q : ℝ) ^ (n - leecoder1RedundancyLen Q n)) =
      (Q : ℝ) ^ leecoder1RedundancyLen Q n := by
    have hne : (Q : ℝ) ^ (n - leecoder1RedundancyLen Q n) ≠ 0 := by positivity
    rw [div_eq_iff hne, ← pow_add, Nat.add_sub_cancel' hm_le]
  push_cast
  rw [hsplit, Real.logb_pow, Real.logb_self_eq_one hQ1, mul_one,
    leecoder1RedundancyLen_def, ← natCeil_logb_eq_clog (by omega) (by omega)]
  push_cast
  rfl

end Theorem61

/-! ### 4. Binary $1$-CECC corollary (`Corollary 6.1`) -/

section Corollary61

/-- **Corollary 6.1** (`ll. 1557-1559`, existential bound): for all `k, n ≥ 2`, there exists a
binary `k`-resolution `1`-CECC of redundancy at most `log_{k+1}(2n + 1)` and size at least
`(k + 1)^n / (2n + 1)`. -/
theorem exists_binaryOneCECC_redundancy_le {k n : ℕ} (hk : 2 ≤ k) (_hn : 2 ≤ n) :
    ∃ C : Finset (OrderedSeq 2 k n),
      IsTotalSubCECC 1 C ∧ 0 < C.card ∧
      (((k + 1 : ℝ) ^ n / (2 * n + 1 : ℝ)) ≤ (C.card : ℝ)) ∧
      codeRedundancy 2 k n C ≤ Real.logb (k + 1 : ℝ) ((2 * n + 1 : ℕ) : ℝ) := by
  obtain ⟨a, _, hLME, hpos, hcard, hred⟩ := exists_codeOneLME_redundancy_le (n := n) (Q := k + 1)
    (by omega)
  let C := (codeOneLME n (k + 1) a).image (orderedSeqTwoEquivWord k n).symm
  have hC_card : C.card = (codeOneLME n (k + 1) a).card :=
    Finset.card_image_of_injective _ (orderedSeqTwoEquivWord k n).symm.injective
  have hred_eq :
      codeRedundancy 2 k n C = codeRedundancyBase (k + 1) n (codeOneLME n (k + 1) a) := by
    simp only [codeRedundancy_def, codeRedundancyBase_def, alphabetSize_two, hC_card]
  refine ⟨C, isTotalSubCECC_of_isOneLMECode hLME, ?_, ?_, ?_⟩
  · simpa [hC_card] using hpos
  · simpa [hC_card] using hcard
  · simpa [hred_eq] using hred

/-- Systematic binary `k`-resolution `1`-CECC encoder lifted from `Algorithm 5`. -/
noncomputable def sysBinaryOneCECC (k n a : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (x : OrderedSeq 2 k (n - leecoder1RedundancyLen (k + 1) n)) : OrderedSeq 2 k n :=
  (orderedSeqTwoEquivWord k n).symm
    (algLeecoder1 (k + 1) n a (by omega) hn (orderedSeqTwoEquivWord k _ x))

theorem sysBinaryOneCECC_infoPos {k n a : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (x : OrderedSeq 2 k (n - leecoder1RedundancyLen (k + 1) n))
    (u : Fin (n - leecoder1RedundancyLen (k + 1) n)) :
    sysBinaryOneCECC k n a hk hn x (leecoder1InfoPos (k + 1) n (by omega) hn u) = x u := by
  apply (orderedLetterEquivFin 2 k (by decide)).injective
  apply Fin.ext
  rw [orderedLetterEquivFin_two, orderedLetterEquivFin_two, ← orderedSeqTwoEquivWord_apply k n,
    ← orderedSeqTwoEquivWord_apply k _ x u]
  dsimp only [sysBinaryOneCECC]
  rw [Equiv.apply_symm_apply, algLeecoder1_infoPos]

theorem sysBinaryOneCECC_injective {k n a : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    Function.Injective (sysBinaryOneCECC k n a hk hn) := by
  intro x₁ x₂ h
  ext u i
  have hu := congrFun h (leecoder1InfoPos (k + 1) n (by omega) hn u)
  rw [sysBinaryOneCECC_infoPos, sysBinaryOneCECC_infoPos] at hu
  exact congrArg Fin.val (congrArg (fun σ : OrderedLetter 2 k ↦ σ.vec i) hu)

/-- **Corollary 6.1** (`ll. 1557-1559`, error correction): the systematic image of
`sysBinaryOneCECC` is a binary `k`-resolution `1`-CECC. -/
theorem isTotalSubCECC_image_sysBinaryOneCECC {k n a : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    IsTotalSubCECC 1 (Finset.univ.image (sysBinaryOneCECC k n a hk hn)) := by
  refine isTotalSubCECC_of_isOneLMECode_seq ?_
  intro w₁ hw₁ w₂ hw₂ y hy₁ hy₂
  have hmem : ∀ w ∈ (Finset.univ.image (sysBinaryOneCECC k n a hk hn)).image
      (orderedSeqTwoEquivWord k n), w ∈ codeOneLME n (k + 1) a := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    dsimp only [sysBinaryOneCECC]
    rw [Equiv.apply_symm_apply]
    exact algLeecoder1_mem_codeOneLME (by omega) hn _
  exact isOneLMECode_codeOneLME n (k + 1) a w₁ (hmem w₁ hw₁) w₂ (hmem w₂ hw₂) y hy₁ hy₂

/-- **Corollary 6.1** (`ll. 1557-1559`, systematic redundancy): the systematic code has exact
redundancy `⌈log_{k+1}(n)⌉ + 1`. -/
theorem codeRedundancy_image_sysBinaryOneCECC {k n a : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    codeRedundancy 2 k n (Finset.univ.image (sysBinaryOneCECC k n a hk hn)) =
      (Nat.ceil (Real.logb (k + 1 : ℝ) (n : ℝ)) : ℝ) + 1 := by
  have hcard : (Finset.univ.image (sysBinaryOneCECC k n a hk hn)).card =
      (k + 1) ^ (n - leecoder1RedundancyLen (k + 1) n) := by
    rw [Finset.card_image_of_injective _ (sysBinaryOneCECC_injective hk hn), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, card_orderedLetter 2 k (by decide), alphabetSize_two]
  have hm_le := leecoder1RedundancyLen_le (k + 1) n (by omega) hn
  have hk1 : (1 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  rw [codeRedundancy_def, alphabetSize_two, hcard]
  have hsplit : (k + 1 : ℝ) ^ n / ((k + 1 : ℝ) ^ (n - leecoder1RedundancyLen (k + 1) n)) =
      (k + 1 : ℝ) ^ leecoder1RedundancyLen (k + 1) n := by
    have hne : (k + 1 : ℝ) ^ (n - leecoder1RedundancyLen (k + 1) n) ≠ 0 := by positivity
    rw [div_eq_iff hne, ← pow_add, Nat.add_sub_cancel' hm_le]
  push_cast
  rw [hsplit, Real.logb_pow, Real.logb_self_eq_one hk1, mul_one,
    leecoder1RedundancyLen_def, ← natCeil_logb_eq_clog (by omega) (by omega)]
  push_cast
  rfl

end Corollary61

end Papers.arxiv_2602_16406
