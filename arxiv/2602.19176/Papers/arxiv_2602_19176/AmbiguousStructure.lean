module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19176.HyperbolicTrace
public import Papers.arxiv_2602_19176.WordNormalForm

/-!
# Combinatorial Structure and Exact Enumeration of Ambiguous Conjugacy Classes

Dihedral reflection symmetries of `(AB)`-words in `PSL(2, ℤ)`, Type I (`𝒰_{2t}`) and Type II
(`𝒱_{2t}`) palindromic binary exponent sequences and word sets, conjugacy-class representatives of
ambiguous hyperbolic classes, cyclic-shift multiplicity inside `𝒰_{2t}` by minimal period parity,
and the exact cardinality of `𝒜_{2t}` for all `t ≥ 1` (together with genuine-carrier
counterexamples to the unadjusted statements) for `arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.palinSeqsI`, `Papers.arxiv_2602_19176.ambigWordSetI`,
  `Papers.arxiv_2602_19176.card_palinSeqsI`, `Papers.arxiv_2602_19176.card_ambigWordSetI`:
  Type I palindromic sign sequences (`revSeq α = α`) and `(AB)`-word set `𝒰_{2t}` of cardinality
  `2 ^ ((t + 1) / 2)` for `1 ≤ t`.
* `Papers.arxiv_2602_19176.palinSeqsII`, `Papers.arxiv_2602_19176.ambigWordSetII`,
  `Papers.arxiv_2602_19176.card_palinSeqsII`, `Papers.arxiv_2602_19176.card_ambigWordSetII`:
  Type II palindromic sign sequences (`∀ i, α (-i) = α i`) and `(AB)`-word set `𝒱_{2t}` of
  cardinality `2 ^ (t / 2 + 1)` for `1 ≤ t` with `Even t`.
* `Papers.arxiv_2602_19176.ambiguousClassesExact_odd`,
  `Papers.arxiv_2602_19176.ambiguousClassesExact_zero`,
  `Papers.arxiv_2602_19176.ambiguousClassesExact_two`: vanishing of `𝒜_k` at odd lengths and at
  `k = 0, 2`.
* `Papers.arxiv_2602_19176.lemma_3_1_odd`, `Papers.arxiv_2602_19176.lemma_3_1_even`,
  `Papers.arxiv_2602_19176.lemma_3_1_counterexample_t3`,
  `Papers.arxiv_2602_19176.lemma_3_1_counterexample_t2`: palindromic `(AB)`-word representatives
  of `𝒜_{2t}` (`𝒰_{2t}` for odd `t`, `𝒰_{2t} ∪ 𝒱_{2t}` in general) and explicit `t = 3` and
  `t = 2` counterexamples.
* `Papers.arxiv_2602_19176.lemma_3_2_odd`,
  `Papers.arxiv_2602_19176.ambigWordSetI_isConj_of_odd_minPeriod`,
  `Papers.arxiv_2602_19176.ambigWordSetI_isConj_of_even_minPeriod`,
  `Papers.arxiv_2602_19176.lemma_3_2_even_primitive`,
  `Papers.arxiv_2602_19176.lemma_3_2_counterexample_t6`,
  `Papers.arxiv_2602_19176.lemma_3_2_counterexample_t8`: conjugacy-class intersections with
  `𝒰_{2t}` for odd `t`, even `t` classified by `minPeriod α`, primitive even-`t` classes, and
  explicit `t = 6` and `t = 8` counterexamples.
* `Papers.arxiv_2602_19176.lemma_3_3_1_card_ambiguousClassesExact`,
  `Papers.arxiv_2602_19176.card_ambiguousClassesExact_odd`,
  `Papers.arxiv_2602_19176.card_ambiguousClassesExact_even`,
  `Papers.arxiv_2602_19176.lemma_3_3_1_counterexample_t1`,
  `Papers.arxiv_2602_19176.lemma_3_3_1_counterexample_t3`,
  `Papers.arxiv_2602_19176.lemma_3_3_1_counterexample_t4`: exact cardinality of `𝒜_{2t}` for all
  `1 ≤ t` and explicit `t = 1, 3, 4` counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`, Section 3, lines 837–997):
  - Lemma 3.1 (`\label{3.1}`, lines 839–941) and set `𝒰_{2t}` (line 944).
  - Lemma 3.2 (`\label{3.2}`, lines 945–964).
  - Lemma 3.3(1) (`\label{3.3}`, lines 970–975, 982–997).

## Formalization notes

* Lemma 3.1 (`\label{3.1}`, lines 839–857): an `(AB)`-word representative in `𝒜_{2t}` need only be
  palindromic after a cyclic shift (`t = 3`, `AB AB AB⁻¹`), and for even `t` reflections on
  `ℤ/tℤ` split into Type I (`𝒰_{2t}`) and Type II (`𝒱_{2t}`, witnessed at `t = 2` by `AB AB⁻¹`).
* Lemma 3.2(1) (`\label{3.2}`, line 948): for even `t` and `p = abWord t α ∈ 𝒰_{2t}`,
  `[p] ∩ 𝒰_{2t}` has cardinality `1` when `minPeriod α` is odd (`t = 6`, `(AB AB⁻¹ AB)^2`) and is
  `{p, δ^(d/2) p}` when `d = minPeriod α` is even (whereas `δ^(t/2) p = p` when `t / d` is even,
  witnessed at `t = 8` by `(AB AB⁻¹ AB⁻¹ AB)^2`); holds verbatim for primitive hyperbolic words.
* Lemma 3.3(1) (`\label{3.3}`, lines 970–975): the exact count of hyperbolic ambiguous classes for
  `t ≥ 1` is `2 ^ ((t + 1) / 2) - 2` when `t` is odd and `3 * 2 ^ (t / 2 - 1) - 2` when `t` is
  even (witnessed at `t = 1, 3, 4`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

/-! ### Type I (`𝒰_{2t}`) and Type II (`𝒱_{2t}`) palindromic sequences and words -/

/-- Type I palindromic `±1` sequences on `ZMod t`, satisfying `revSeq α = α`
(`α (-1 - i) = α i` for all `i : ZMod t`). -/
def palinSeqsI (t : ℕ) : Set (ZMod t → ℤ) :=
  {α ∈ signSeqs t | revSeq α = α}

/-- Membership in `palinSeqsI t`. -/
@[simp, grind =]
theorem mem_palinSeqsI_iff {t : ℕ} {α : ZMod t → ℤ} :
    α ∈ palinSeqsI t ↔ α ∈ signSeqs t ∧ revSeq α = α := by rfl

/-- Pointwise characterization of `palinSeqsI t`. -/
theorem mem_palinSeqsI_iff_forall {t : ℕ} {α : ZMod t → ℤ} :
    α ∈ palinSeqsI t ↔ α ∈ signSeqs t ∧ ∀ i : ZMod t, α (-1 - i) = α i := by
  simp only [mem_palinSeqsI_iff, funext_iff, revSeq_apply]

/-- The set `𝒰_{2t}` of Type I palindromic `(AB)`-words in `PSL(2, ℤ)`. -/
def ambigWordSetI (t : ℕ) : Set PSL(2, ℤ) :=
  abWord t '' palinSeqsI t

/-- Membership in `ambigWordSetI t`. -/
@[simp, grind =]
theorem mem_ambigWordSetI_iff {t : ℕ} {p : PSL(2, ℤ)} :
    p ∈ ambigWordSetI t ↔ ∃ α ∈ palinSeqsI t, abWord t α = p := by rfl

/-- Every word in `ambigWordSetI t` is fixed pointwise by `phiAmb`. -/
theorem phiAmb_eq_self_of_mem_ambigWordSetI {t : ℕ} {p : PSL(2, ℤ)} (hp : p ∈ ambigWordSetI t) :
    phiAmb p = p := by
  obtain ⟨α, hα, rfl⟩ := hp
  rw [phiAmb_abWord, (mem_palinSeqsI_iff.mp hα).2]

/-- Bijection between `ambigWordSetI t` and `palinSeqsI t` for `1 ≤ t`. -/
noncomputable def ambigWordSetIEquivSeq {t : ℕ} (ht : 1 ≤ t) :
    ambigWordSetI t ≃ palinSeqsI t :=
  (Equiv.Set.imageOfInjOn (abWord t) (palinSeqsI t)
    ((abWord_injOn_signSeqs ht).mono fun _ h ↦ (mem_palinSeqsI_iff.mp h).1)).symm

private lemma val_neg_one_sub {t : ℕ} [NeZero t] (i : ZMod t) :
    (-1 - i : ZMod t).val = t - 1 - i.val := by
  have hi : i.val < t := ZMod.val_lt i
  have hlt : t - 1 - i.val < t := by omega
  have hsum : ((t - 1 - i.val + 1 + i.val : ℕ) : ZMod t) = 0 := by
    rw [show t - 1 - i.val + 1 + i.val = t by omega]
    exact ZMod.natCast_self t
  have hcast : ((t - 1 - i.val : ℕ) : ZMod t) = -1 - i := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hsum
    linear_combination hsum
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

/-- Equivalence `(Fin ((t + 1) / 2) → Bool) ≃ palinSeqsI t` for `1 ≤ t`. -/
def boolToPalinSeqsIEquiv {t : ℕ} (ht : 1 ≤ t) :
    (Fin ((t + 1) / 2) → Bool) ≃ palinSeqsI t := by
  have : NeZero t := ⟨by omega⟩
  refine
    { toFun := fun b ↦
        ⟨fun i ↦
          if b ⟨min i.val (t - 1 - i.val), by have := ZMod.val_lt i; omega⟩ then 1 else -1,
          mem_palinSeqsI_iff.mpr ⟨mem_signSeqs_iff.mpr fun i ↦ by split_ifs <;> simp, ?_⟩⟩
      invFun := fun α j ↦ decide (α.1 (j.val : ZMod t) = 1)
      left_inv := fun b ↦ ?_
      right_inv := fun α ↦ ?_ }
  · ext i
    simp only [revSeq_apply]
    have hv := val_neg_one_sub i
    have hi : i.val < t := ZMod.val_lt i
    have hmin : min (-1 - i).val (t - 1 - (-1 - i).val) = min i.val (t - 1 - i.val) := by
      rw [hv]; omega
    simp only [hmin]
  · ext j
    have hj : j.val < (t + 1) / 2 := j.isLt
    have hj_lt : j.val < t := by omega
    have hval : ((j.val : ℕ) : ZMod t).val = j.val := ZMod.val_natCast_of_lt hj_lt
    have hmin : min j.val (t - 1 - j.val) = j.val := by omega
    simp only [hval, hmin, Fin.eta]
    cases hb : b j <;> simp
  · ext i
    have hi : i.val < t := ZMod.val_lt i
    have hα' := mem_palinSeqsI_iff.mp α.2
    by_cases hle : i.val ≤ t - 1 - i.val
    · have hmin : min i.val (t - 1 - i.val) = i.val := Nat.min_eq_left hle
      simp only [hmin, ZMod.natCast_zmod_val]
      rcases mem_signSeqs_iff.mp hα'.1 i with h | h <;> simp [h]
    · have hmin : min i.val (t - 1 - i.val) = t - 1 - i.val := Nat.min_eq_right (by omega)
      have hcast : ((t - 1 - i.val : ℕ) : ZMod t) = -1 - i := by
        rw [← val_neg_one_sub i, ZMod.natCast_zmod_val]
      have hsymm : α.1 (-1 - i) = α.1 i := by
        simpa [revSeq_apply] using congr_fun hα'.2 i
      simp only [hmin, hcast, hsymm]
      rcases mem_signSeqs_iff.mp hα'.1 i with h | h <;> simp [h]

/-- Exact cardinality `2 ^ ((t + 1) / 2)` of `palinSeqsI t` for `1 ≤ t`. -/
theorem card_palinSeqsI {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (palinSeqsI t) = 2 ^ ((t + 1) / 2) := by
  rw [← Nat.card_congr (boolToPalinSeqsIEquiv ht)]
  simp

/-- Exact cardinality `2 ^ ((t + 1) / 2)` of `ambigWordSetI t` for `1 ≤ t`. -/
theorem card_ambigWordSetI {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (ambigWordSetI t) = 2 ^ ((t + 1) / 2) := by
  rw [Nat.card_congr (ambigWordSetIEquivSeq ht), card_palinSeqsI ht]

/-- For `1 ≤ t` with `Even t`, `ambigWordSetI t` has cardinality `2 ^ (t / 2)`. -/
theorem card_ambigWordSetI_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    Nat.card (ambigWordSetI t) = 2 ^ (t / 2) := by
  obtain ⟨u, rfl⟩ := heven
  rw [card_ambigWordSetI ht]
  congr 1
  omega

/-- Type II palindromic `±1` sequences on `ZMod t`, satisfying `α (-i) = α i` for all
`i : ZMod t`. -/
def palinSeqsII (t : ℕ) : Set (ZMod t → ℤ) :=
  {α ∈ signSeqs t | ∀ i : ZMod t, α (-i) = α i}

/-- Membership in `palinSeqsII t`. -/
@[simp, grind =]
theorem mem_palinSeqsII_iff {t : ℕ} {α : ZMod t → ℤ} :
    α ∈ palinSeqsII t ↔ α ∈ signSeqs t ∧ ∀ i : ZMod t, α (-i) = α i := by rfl

/-- Characterization of `palinSeqsII t` via `revSeq α = deltaShift (-1) α`. -/
theorem mem_palinSeqsII_iff_revSeq {t : ℕ} {α : ZMod t → ℤ} :
    α ∈ palinSeqsII t ↔ α ∈ signSeqs t ∧ revSeq α = deltaShift (-1) α := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hrev⟩ ↦ mem_palinSeqsII_iff.mpr ⟨hα, fun i ↦ ?_⟩⟩
  · have h' := mem_palinSeqsII_iff.mp h
    refine ⟨h'.1, ?_⟩
    ext i
    simp only [revSeq_apply, deltaShift_apply, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
    rw [← h'.2 (i + 1)]
    congr 1
    ring
  · have hi := congr_fun hrev (i - 1)
    simp only [revSeq_apply, deltaShift_apply, Int.cast_neg, Int.cast_one, sub_neg_eq_add] at hi
    convert hi using 2 <;> ring

/-- The set `𝒱_{2t}` of Type II palindromic `(AB)`-words in `PSL(2, ℤ)`. -/
def ambigWordSetII (t : ℕ) : Set PSL(2, ℤ) :=
  abWord t '' palinSeqsII t

/-- Membership in `ambigWordSetII t`. -/
@[simp, grind =]
theorem mem_ambigWordSetII_iff {t : ℕ} {p : PSL(2, ℤ)} :
    p ∈ ambigWordSetII t ↔ ∃ α ∈ palinSeqsII t, abWord t α = p := by rfl

/-- Bijection between `ambigWordSetII t` and `palinSeqsII t` for `1 ≤ t`. -/
noncomputable def ambigWordSetIIEquivSeq {t : ℕ} (ht : 1 ≤ t) :
    ambigWordSetII t ≃ palinSeqsII t :=
  (Equiv.Set.imageOfInjOn (abWord t) (palinSeqsII t)
    ((abWord_injOn_signSeqs ht).mono fun _ h ↦ (mem_palinSeqsII_iff.mp h).1)).symm

private lemma val_neg_zmod {t : ℕ} [NeZero t] (i : ZMod t) :
    (-i : ZMod t).val = (t - i.val) % t := by
  have hi : i.val < t := ZMod.val_lt i
  by_cases h0 : i.val = 0
  · have hi0 : i = 0 := by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero]
    subst hi0
    simp
  · have hlt : t - i.val < t := by omega
    have hsum : ((t - i.val + i.val : ℕ) : ZMod t) = 0 := by
      rw [show t - i.val + i.val = t by omega]
      exact ZMod.natCast_self t
    have hcast : ((t - i.val : ℕ) : ZMod t) = -i := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val] at hsum
      linear_combination hsum
    rw [← hcast, ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt hlt]

private lemma min_val_neg_lt_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) {r : ℕ} (hr : r < t) :
    min r ((t - r) % t) < t / 2 + 1 := by
  obtain ⟨u, rfl⟩ := heven
  by_cases h0 : r = 0
  · subst h0; simp
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Equivalence `(Fin (t / 2 + 1) → Bool) ≃ palinSeqsII t` for `1 ≤ t` with `Even t`. -/
def boolToPalinSeqsIIEquiv {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    (Fin (t / 2 + 1) → Bool) ≃ palinSeqsII t := by
  have : NeZero t := ⟨by omega⟩
  refine
    { toFun := fun b ↦
        ⟨fun i ↦
          if b ⟨min i.val ((t - i.val) % t),
            min_val_neg_lt_even ht heven (ZMod.val_lt i)⟩ then 1 else -1,
          mem_palinSeqsII_iff.mpr
            ⟨mem_signSeqs_iff.mpr fun i ↦ by split_ifs <;> simp, fun i ↦ ?_⟩⟩
      invFun := fun α j ↦ decide (α.1 (j.val : ZMod t) = 1)
      left_inv := fun b ↦ ?_
      right_inv := fun α ↦ ?_ }
  · have hv := val_neg_zmod i
    have hi : i.val < t := ZMod.val_lt i
    have hinv : (t - (t - i.val) % t) % t = i.val := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · have hlt_sub : t - i.val < t := by omega
        rw [Nat.mod_eq_of_lt hlt_sub, show t - (t - i.val) = i.val by omega,
          Nat.mod_eq_of_lt hi]
    have hmin : min (-i).val ((t - (-i).val) % t) = min i.val ((t - i.val) % t) := by
      rw [hv, hinv, Nat.min_comm]
    simp only [hmin]
  · ext j
    obtain ⟨u, rfl⟩ := heven
    have hj : j.val < (u + u) / 2 + 1 := j.isLt
    have hj_lt : j.val < u + u := by omega
    have hval : ((j.val : ℕ) : ZMod (u + u)).val = j.val := ZMod.val_natCast_of_lt hj_lt
    have hmin : min j.val ((u + u - j.val) % (u + u)) = j.val := by
      by_cases h0 : j.val = 0
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hval, hmin, Fin.eta]
    cases hb : b j <;> simp
  · ext i
    have hi : i.val < t := ZMod.val_lt i
    have hα' := mem_palinSeqsII_iff.mp α.2
    by_cases hle : i.val ≤ (t - i.val) % t
    · have hmin : min i.val ((t - i.val) % t) = i.val := Nat.min_eq_left hle
      simp only [hmin, ZMod.natCast_zmod_val]
      rcases mem_signSeqs_iff.mp hα'.1 i with h | h <;> simp [h]
    · have hmin : min i.val ((t - i.val) % t) = (t - i.val) % t :=
        Nat.min_eq_right (by omega)
      have hcast : (((t - i.val) % t : ℕ) : ZMod t) = -i := by
        rw [← val_neg_zmod i, ZMod.natCast_zmod_val]
      have hsymm : α.1 (-i) = α.1 i := hα'.2 i
      simp only [hmin, hcast, hsymm]
      rcases mem_signSeqs_iff.mp hα'.1 i with h | h <;> simp [h]

/-- Exact cardinality `2 ^ (t / 2 + 1)` of `palinSeqsII t` for `1 ≤ t` with `Even t`. -/
theorem card_palinSeqsII {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    Nat.card (palinSeqsII t) = 2 ^ (t / 2 + 1) := by
  rw [← Nat.card_congr (boolToPalinSeqsIIEquiv ht heven)]
  simp

/-- Exact cardinality `2 ^ (t / 2 + 1)` of `ambigWordSetII t` for `1 ≤ t` with `Even t`. -/
theorem card_ambigWordSetII {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    Nat.card (ambigWordSetII t) = 2 ^ (t / 2 + 1) := by
  rw [Nat.card_congr (ambigWordSetIIEquivSeq ht), card_palinSeqsII ht heven]

/-! ### Vanishing of `ambiguousClassesExact` at odd lengths and at `0, 2` -/

/-- Every ambiguous hyperbolic conjugacy class has even minimal word length at least `4`. -/
theorem four_le_and_even_conjWordLength_of_mem_ambiguousClasses {c : ConjClasses PSL(2, ℤ)}
    (hc : c ∈ ambiguousClasses) : 4 ≤ conjWordLength c ∧ Even (conjWordLength c) := by
  obtain ⟨N, _, α, hα, rfl⟩ := exists_abWord_of_isHyperbolicClass (mem_ambiguousClasses_iff.mp hc).1
  have hhyp : IsHyperbolicPSL (abWord N α) :=
    (isHyperbolicClass_mk _).mp (mem_ambiguousClasses_iff.mp hc).1
  have hN2 : 2 ≤ N := two_le_of_isHyperbolicPSL_abWord hα hhyp
  rw [conjWordLength_mk_abWord hα]
  exact ⟨by omega, ⟨N, by ring⟩⟩

/-- There are no ambiguous hyperbolic conjugacy classes of odd minimal word length `2 * k + 1`. -/
@[simp]
theorem ambiguousClassesExact_odd (k : ℕ) : ambiguousClassesExact (2 * k + 1) = ∅ := by
  ext c
  simp only [mem_ambiguousClassesExact_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hc, hlen⟩
  obtain ⟨_, m, hm⟩ := four_le_and_even_conjWordLength_of_mem_ambiguousClasses hc
  omega

/-- `ambiguousClassesExact 0 = ∅`. -/
@[simp]
theorem ambiguousClassesExact_zero : ambiguousClassesExact 0 = ∅ := by
  ext c
  simp only [mem_ambiguousClassesExact_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hc, hlen⟩
  have h4 := (four_le_and_even_conjWordLength_of_mem_ambiguousClasses hc).1
  omega

/-- `ambiguousClassesExact 2 = ∅`. -/
@[simp]
theorem ambiguousClassesExact_two : ambiguousClassesExact 2 = ∅ := by
  ext c
  simp only [mem_ambiguousClassesExact_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hc, hlen⟩
  have h4 := (four_le_and_even_conjWordLength_of_mem_ambiguousClasses hc).1
  omega

/-! ### Dihedral shift symmetries, palindromic representatives, and `t = 2, 3` counterexamples -/

private lemma deltaShift_congr_zmod {N : ℕ} {k₁ k₂ : ℤ}
    (h : (k₁ : ZMod N) = (k₂ : ZMod N)) (α : ZMod N → ℤ) :
    deltaShift k₁ α = deltaShift k₂ α := by
  ext i
  simp [h]

private lemma revSeq_deltaShift_of_revSeq_eq {N : ℕ} {k : ℤ} {α : ZMod N → ℤ}
    (hrev : revSeq α = deltaShift k α) (m : ℤ) :
    revSeq (deltaShift m α) = deltaShift (k - 2 * m) (deltaShift m α) := by
  rw [revSeq_deltaShift, hrev, ← deltaShift_add, ← deltaShift_add]
  congr 1
  ring

private lemma exists_shift_palinSeqsI_odd {t : ℕ} (hodd : Odd t) {α : ZMod t → ℤ}
    (hα : α ∈ signSeqs t) {k : ℤ} (hrev : revSeq α = deltaShift k α) :
    ∃ m : ℤ, deltaShift m α ∈ palinSeqsI t := by
  obtain ⟨u, rfl⟩ := hodd
  refine ⟨k * (u + 1 : ℤ), mem_palinSeqsI_iff.mpr ⟨(mem_signSeqs_deltaShift_iff _).mpr hα, ?_⟩⟩
  rw [revSeq_deltaShift_of_revSeq_eq hrev]
  have hz : ((k - 2 * (k * (u + 1 : ℤ)) : ℤ) : ZMod (2 * u + 1)) = (0 : ℤ) := by
    have hmul : k - 2 * (k * (u + 1 : ℤ)) = -k * ((2 * u + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, Int.cast_zero]
  rw [deltaShift_congr_zmod hz, deltaShift_zero]

private lemma exists_shift_palinSeqsI_or_II {t : ℕ} {α : ZMod t → ℤ}
    (hα : α ∈ signSeqs t) {k : ℤ} (hrev : revSeq α = deltaShift k α) :
    ∃ m : ℤ, deltaShift m α ∈ palinSeqsI t ∨ deltaShift m α ∈ palinSeqsII t := by
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · refine ⟨k / 2, Or.inl (mem_palinSeqsI_iff.mpr
      ⟨(mem_signSeqs_deltaShift_iff _).mpr hα, ?_⟩)⟩
    rw [revSeq_deltaShift_of_revSeq_eq hrev, show k - 2 * (k / 2) = 0 by omega, deltaShift_zero]
  · refine ⟨(k + 1) / 2, Or.inr (mem_palinSeqsII_iff_revSeq.mpr
      ⟨(mem_signSeqs_deltaShift_iff _).mpr hα, ?_⟩)⟩
    rw [revSeq_deltaShift_of_revSeq_eq hrev, show k - 2 * ((k + 1) / 2) = -1 by omega]

private lemma exists_abWord_of_mem_ambiguousClassesExact {t : ℕ} {c : ConjClasses PSL(2, ℤ)}
    (hc : c ∈ ambiguousClassesExact (2 * t)) :
    2 ≤ t ∧ ∃ α ∈ signSeqs t, c = ConjClasses.mk (abWord t α) ∧
      ∃ k : ℤ, revSeq α = deltaShift k α := by
  obtain ⟨hc_amb, hlen⟩ := mem_ambiguousClassesExact_iff.mp hc
  obtain ⟨hhyp_c, hfix⟩ := mem_ambiguousClasses_iff.mp hc_amb
  obtain ⟨N, _, α, hα, rfl⟩ := exists_abWord_of_isHyperbolicClass hhyp_c
  rw [conjWordLength_mk_abWord hα] at hlen
  have hNt : N = t := by omega
  subst hNt
  have h2 : 2 ≤ N := two_le_of_isHyperbolicPSL_abWord hα ((isHyperbolicClass_mk _).mp hhyp_c)
  rw [conjPhiAmb_mk_abWord, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_abWord_iff (by omega) hα (mem_signSeqs_revSeq_iff.mpr hα)] at hfix
  exact ⟨h2, α, hα, rfl, hfix⟩

/-- When `Odd t`, every ambiguous class in `ambiguousClassesExact (2 * t)` contains a Type I
palindromic `(AB)`-word representative in `ambigWordSetI t`. -/
theorem lemma_3_1_odd {t : ℕ} (hodd : Odd t) {c : ConjClasses PSL(2, ℤ)}
    (hc : c ∈ ambiguousClassesExact (2 * t)) :
    ∃ p ∈ ambigWordSetI t, c = ConjClasses.mk p ∧ IsHyperbolicPSL p := by
  obtain ⟨_, α, hα, rfl, k, hrev⟩ := exists_abWord_of_mem_ambiguousClassesExact hc
  obtain ⟨m, hm⟩ := exists_shift_palinSeqsI_odd hodd hα hrev
  have hconj : IsConj (abWord t α) (abWord t (deltaShift m α)) := isConj_abWord_deltaShift t m α
  have hhyp : IsHyperbolicPSL (abWord t α) := (isHyperbolicClass_mk _).mp
    (mem_ambiguousClasses_iff.mp (mem_ambiguousClassesExact_iff.mp hc).1).1
  exact ⟨abWord t (deltaShift m α), ⟨deltaShift m α, hm, rfl⟩,
    ConjClasses.mk_eq_mk_iff_isConj.mpr hconj, (isHyperbolicPSL_of_isConj hconj).mp hhyp⟩

/-- Every ambiguous class in `ambiguousClassesExact (2 * t)` (in particular for `Even t`) contains
a palindromic `(AB)`-word representative in `ambigWordSetI t ∪ ambigWordSetII t`. -/
theorem lemma_3_1_even {t : ℕ} {c : ConjClasses PSL(2, ℤ)}
    (hc : c ∈ ambiguousClassesExact (2 * t)) :
    ∃ p ∈ ambigWordSetI t ∪ ambigWordSetII t, c = ConjClasses.mk p ∧ IsHyperbolicPSL p := by
  obtain ⟨_, α, hα, rfl, k, hrev⟩ := exists_abWord_of_mem_ambiguousClassesExact hc
  obtain ⟨m, hm⟩ := exists_shift_palinSeqsI_or_II hα hrev
  have hconj : IsConj (abWord t α) (abWord t (deltaShift m α)) := isConj_abWord_deltaShift t m α
  have hhyp : IsHyperbolicPSL (abWord t α) := (isHyperbolicClass_mk _).mp
    (mem_ambiguousClasses_iff.mp (mem_ambiguousClassesExact_iff.mp hc).1).1
  refine ⟨abWord t (deltaShift m α), ?_,
    ConjClasses.mk_eq_mk_iff_isConj.mpr hconj, (isHyperbolicPSL_of_isConj hconj).mp hhyp⟩
  rcases hm with hmI | hmII
  · exact Or.inl ⟨deltaShift m α, hmI, rfl⟩
  · exact Or.inr ⟨deltaShift m α, hmII, rfl⟩

/-- Exponent sequence `(1, 1, -1)` at `t = 3`, whose `(AB)`-word `AB AB AB⁻¹` defines an ambiguous
class in `𝒜_6` without itself being palindromic before cyclic shifting. -/
def lemma31CounterexampleSeq3 : ZMod 3 → ℤ :=
  fun i ↦ if i = 0 ∨ i = 1 then 1 else -1

/-- The `(AB)`-word `AB AB AB⁻¹ = abWord 3 (1, 1, -1)` in `PSL(2, ℤ)`. -/
def lemma31CounterexampleWord3 : PSL(2, ℤ) :=
  abWord 3 lemma31CounterexampleSeq3

/-- Counterexample at `t = 3`: `ConjClasses.mk lemma31CounterexampleWord3 ∈ ambiguousClassesExact 6`
and `lemma31CounterexampleSeq3 ∈ signSeqs 3`, yet `lemma31CounterexampleSeq3 ∉ palinSeqsI 3` and
`lemma31CounterexampleWord3 ∉ ambigWordSetI 3`, while `deltaShift 2 lemma31CounterexampleSeq3` lies
in `palinSeqsI 3`. -/
theorem lemma_3_1_counterexample_t3 :
    lemma31CounterexampleSeq3 ∈ signSeqs 3 ∧
      ConjClasses.mk lemma31CounterexampleWord3 ∈ ambiguousClassesExact 6 ∧
      lemma31CounterexampleSeq3 ∉ palinSeqsI 3 ∧
      lemma31CounterexampleWord3 ∉ ambigWordSetI 3 ∧
      deltaShift 2 lemma31CounterexampleSeq3 ∈ palinSeqsI 3 := by
  have hseq : lemma31CounterexampleSeq3 ∈ signSeqs 3 := mem_signSeqs_iff.mpr fun i ↦ by
    simp only [lemma31CounterexampleSeq3]; split_ifs <;> simp
  have hshift : deltaShift 2 lemma31CounterexampleSeq3 ∈ palinSeqsI 3 := by
    refine mem_palinSeqsI_iff.mpr ⟨(mem_signSeqs_deltaShift_iff 2).mpr hseq, ?_⟩
    ext i
    simp only [revSeq_apply, deltaShift_apply, lemma31CounterexampleSeq3]
    fin_cases i <;> decide
  have hnot_pal : lemma31CounterexampleSeq3 ∉ palinSeqsI 3 := by
    intro hpal
    have h0 := congr_fun (mem_palinSeqsI_iff.mp hpal).2 0
    simp only [revSeq_apply, lemma31CounterexampleSeq3] at h0
    revert h0
    decide
  have hnot_word : lemma31CounterexampleWord3 ∉ ambigWordSetI 3 := by
    rintro ⟨β, hβ, heq⟩
    have hβ_eq : β = lemma31CounterexampleSeq3 :=
      abWord_injOn_signSeqs (by decide) (mem_palinSeqsI_iff.mp hβ).1 hseq heq
    exact hnot_pal (hβ_eq ▸ hβ)
  have hhyp : IsHyperbolicPSL lemma31CounterexampleWord3 :=
    (isHyperbolicPSL_abWord_iff (by decide) hseq).mpr ⟨0, 2, by decide⟩
  have hconj : ConjClasses.mk lemma31CounterexampleWord3 =
      ConjClasses.mk (abWord 3 (deltaShift 2 lemma31CounterexampleSeq3)) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_abWord_deltaShift 3 2 _)
  have hfix : conjPhiAmb (ConjClasses.mk lemma31CounterexampleWord3) =
      ConjClasses.mk lemma31CounterexampleWord3 := by
    rw [hconj, conjPhiAmb_mk_abWord, (mem_palinSeqsI_iff.mp hshift).2]
  exact ⟨hseq, mem_ambiguousClassesExact_iff.mpr
    ⟨mem_ambiguousClasses_iff.mpr ⟨(isHyperbolicClass_mk _).mpr hhyp, hfix⟩,
      conjWordLength_mk_abWord hseq⟩,
    hnot_pal, hnot_word, hshift⟩

/-- Exponent sequence `(1, -1)` at `t = 2`, whose `(AB)`-word `AB AB⁻¹` defines an ambiguous class
in `𝒜_4` having Type II symmetry and no representative in `ambigWordSetI 2`. -/
def lemma31CounterexampleSeq2 : ZMod 2 → ℤ :=
  fun i ↦ if i = 0 then 1 else -1

/-- The `(AB)`-word `AB AB⁻¹ = abWord 2 (1, -1)` in `PSL(2, ℤ)`. -/
def lemma31CounterexampleWord2 : PSL(2, ℤ) :=
  abWord 2 lemma31CounterexampleSeq2

/-- Counterexample at `t = 2`: `ConjClasses.mk lemma31CounterexampleWord2 ∈ ambiguousClassesExact 4`
and `lemma31CounterexampleWord2 ∈ ambigWordSetII 2`, whereas no element of `ambigWordSetI 2` is
hyperbolic or conjugate to `lemma31CounterexampleWord2`. -/
theorem lemma_3_1_counterexample_t2 :
    ConjClasses.mk lemma31CounterexampleWord2 ∈ ambiguousClassesExact 4 ∧
      lemma31CounterexampleWord2 ∈ ambigWordSetII 2 ∧
      (∀ q ∈ ambigWordSetI 2, ¬ IsHyperbolicPSL q) ∧
      (∀ q ∈ ambigWordSetI 2, ¬ IsConj lemma31CounterexampleWord2 q) := by
  have hseq : lemma31CounterexampleSeq2 ∈ signSeqs 2 := mem_signSeqs_iff.mpr fun i ↦ by
    simp only [lemma31CounterexampleSeq2]; split_ifs <;> simp
  have hpalII : lemma31CounterexampleSeq2 ∈ palinSeqsII 2 := by
    refine mem_palinSeqsII_iff.mpr ⟨hseq, fun i ↦ ?_⟩
    simp only [lemma31CounterexampleSeq2]
    fin_cases i <;> decide
  have hhyp : IsHyperbolicPSL lemma31CounterexampleWord2 :=
    (isHyperbolicPSL_abWord_iff (by decide) hseq).mpr ⟨0, 1, by decide⟩
  have hrev : revSeq lemma31CounterexampleSeq2 = deltaShift (-1) lemma31CounterexampleSeq2 :=
    (mem_palinSeqsII_iff_revSeq.mp hpalII).2
  have hfix : conjPhiAmb (ConjClasses.mk lemma31CounterexampleWord2) =
      ConjClasses.mk lemma31CounterexampleWord2 := by
    rw [lemma31CounterexampleWord2, conjPhiAmb_mk_abWord, hrev, eq_comm,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_abWord_deltaShift 2 (-1) _
  have hno_hyp : ∀ q ∈ ambigWordSetI 2, ¬ IsHyperbolicPSL q := by
    rintro _ ⟨β, hβ, rfl⟩ hq
    have hβ' := mem_palinSeqsI_iff.mp hβ
    obtain ⟨i, j, hij⟩ := (isHyperbolicPSL_abWord_iff (by decide) hβ'.1).mp hq
    have h01 : β 1 = β 0 := by
      have h := congr_fun hβ'.2 0
      simpa [revSeq_apply] using h
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hij h01.symm
    · exact hij h01
    · exact hij rfl
  refine ⟨mem_ambiguousClassesExact_iff.mpr
    ⟨mem_ambiguousClasses_iff.mpr ⟨(isHyperbolicClass_mk _).mpr hhyp, hfix⟩,
      conjWordLength_mk_abWord hseq⟩,
    ⟨lemma31CounterexampleSeq2, hpalII, rfl⟩, hno_hyp, fun q hq hconj ↦ ?_⟩
  exact hno_hyp q hq ((isHyperbolicPSL_of_isConj hconj).mp hhyp)

/-! ### Minimal-period shift algebra and conjugacy multiplicity inside `ambigWordSetI` -/

private lemma minPeriod_dvd_nat_iff {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ} (m : ℕ) :
    minPeriod α ∣ m ↔ IsPeriodicSeq m α := by
  refine ⟨fun ⟨q, hq⟩ ↦ isPeriodicSeq_iff.mpr fun i ↦ ?_, fun hper ↦ ?_⟩
  · subst hq
    simpa [mul_comm] using (isPeriodicSeq_minPeriod ht α).add_int_mul q i
  · set g := Nat.gcd m t
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right m ht
    have hg_dvd : g ∣ t := Nat.gcd_dvd_right m t
    have hg_per : IsPeriodicSeq g α := isPeriodicSeq_iff.mpr fun i ↦ by
      have hz : (g : ℤ) = m * m.gcdA t + t * m.gcdB t := Nat.gcd_eq_gcd_ab m t
      have hcast : (g : ZMod t) = m.gcdA t * (m : ZMod t) := by
        have hc := congr_arg (Int.cast : ℤ → ZMod t) hz
        simpa [ZMod.natCast_self, mul_comm] using hc
      rw [hcast, hper.add_int_mul]
    exact Nat.dvd_trans ((minPeriod_dvd_iff ht hg_pos hg_dvd).mpr hg_per) (Nat.gcd_dvd_left m t)

private lemma deltaShift_eq_self_iff {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ} (k : ℤ) :
    deltaShift k α = α ↔ (minPeriod α : ℤ) ∣ k := by
  refine ⟨fun heq ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · set m := k.natAbs
    have hper : IsPeriodicSeq m α := isPeriodicSeq_iff.mpr fun i ↦ by
      rcases Int.natAbs_eq k with hk | hk
      · have hi := congr_fun heq (i + m)
        rw [deltaShift_apply, hk] at hi
        simpa [m] using hi.symm
      · have hi := congr_fun heq i
        rw [deltaShift_apply, hk] at hi
        simpa [m, sub_eq_add_neg] using hi
    have hdvd : minPeriod α ∣ m := (minPeriod_dvd_nat_iff ht m).mpr hper
    exact Int.natCast_dvd.mpr hdvd
  · subst hb
    ext i
    have hi := (isPeriodicSeq_minPeriod ht α).add_int_mul (-b) i
    simpa [deltaShift_apply, sub_eq_add_neg, neg_mul, mul_comm] using hi

private lemma deltaShift_eq_deltaShift_iff {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ} (k₁ k₂ : ℤ) :
    deltaShift k₁ α = deltaShift k₂ α ↔ (minPeriod α : ℤ) ∣ (k₁ - k₂) := by
  rw [← deltaShift_eq_self_iff ht (k₁ - k₂)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc deltaShift (k₁ - k₂) α
        = deltaShift (-k₂) (deltaShift k₁ α) := by
            rw [← deltaShift_add]; congr 1; ring
      _ = deltaShift (-k₂) (deltaShift k₂ α) := by rw [h]
      _ = α := by rw [← deltaShift_add, neg_add_cancel, deltaShift_zero]
  · calc deltaShift k₁ α
        = deltaShift k₂ (deltaShift (k₁ - k₂) α) := by
            rw [← deltaShift_add]; congr 1; ring
      _ = deltaShift k₂ α := by rw [h]

private lemma deltaShift_mem_palinSeqsI_iff {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (hα : α ∈ palinSeqsI t) (k : ℤ) :
    deltaShift k α ∈ palinSeqsI t ↔ (minPeriod α : ℤ) ∣ (2 * k) := by
  have hα' := mem_palinSeqsI_iff.mp hα
  rw [mem_palinSeqsI_iff, mem_signSeqs_deltaShift_iff, and_iff_right hα'.1,
    revSeq_deltaShift, hα'.2, deltaShift_eq_deltaShift_iff ht,
    show -k - k = -(2 * k) by ring, dvd_neg]

private lemma deltaShift_mem_palinSeqsII_iff_of_II {t : ℕ} (ht : 1 ≤ t) {β : ZMod t → ℤ}
    (hβ : β ∈ palinSeqsII t) (k : ℤ) :
    deltaShift k β ∈ palinSeqsII t ↔ (minPeriod β : ℤ) ∣ (2 * k) := by
  have hβ' := mem_palinSeqsII_iff.mp hβ
  have hrev := (mem_palinSeqsII_iff_revSeq.mp hβ).2
  rw [mem_palinSeqsII_iff_revSeq, mem_signSeqs_deltaShift_iff, and_iff_right hβ'.1,
    revSeq_deltaShift, hrev, ← deltaShift_add, ← deltaShift_add,
    deltaShift_eq_deltaShift_iff ht, show -k + -1 - (-1 + k) = -(2 * k) by ring, dvd_neg]

private lemma deltaShift_mem_palinSeqsII_iff_of_I {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (hα : α ∈ palinSeqsI t) (k : ℤ) :
    deltaShift k α ∈ palinSeqsII t ↔ (minPeriod α : ℤ) ∣ (2 * k - 1) := by
  have hα' := mem_palinSeqsI_iff.mp hα
  rw [mem_palinSeqsII_iff_revSeq, mem_signSeqs_deltaShift_iff, and_iff_right hα'.1,
    revSeq_deltaShift, hα'.2, ← deltaShift_add, deltaShift_eq_deltaShift_iff ht,
    show -k - (-1 + k) = -(2 * k - 1) by ring, dvd_neg]

private lemma deltaShift_eq_of_odd_dvd_two_mul {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (hodd : Odd (minPeriod α)) {k : ℤ} (hdvd : (minPeriod α : ℤ) ∣ (2 * k)) :
    deltaShift k α = α := by
  rw [deltaShift_eq_self_iff ht]
  have hcop : IsCoprime (minPeriod α : ℤ) 2 := by
    obtain ⟨u, hu⟩ := hodd
    have hm_cast : (minPeriod α : ℤ) = 2 * (u : ℤ) + 1 := by push_cast [hu]; ring
    exact ⟨1, -(u : ℤ), by rw [hm_cast]; ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma deltaShift_eq_or_half_of_even_dvd_two_mul {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (heven : Even (minPeriod α)) {k : ℤ} (hdvd : (minPeriod α : ℤ) ∣ (2 * k)) :
    deltaShift k α = α ∨ deltaShift k α = deltaShift (minPeriod α / 2 : ℕ) α := by
  obtain ⟨u, hu⟩ := heven
  have hhalf : minPeriod α / 2 = u := by omega
  rw [hhalf]
  have hu_pos : 1 ≤ u := by have := minPeriod_pos ht α; omega
  have hu_dvd : (u : ℤ) ∣ k := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have : 2 * k = 2 * ((u : ℤ) * q) := by push_cast [hu] at hq; linarith
    omega
  obtain ⟨q, rfl⟩ := hu_dvd
  rcases Int.emod_two_eq_zero_or_one q with h0 | h1
  · left
    rw [deltaShift_eq_self_iff ht]
    refine ⟨q / 2, ?_⟩
    have hq2 : q = 2 * (q / 2) := by omega
    rw [show (minPeriod α : ℤ) = 2 * (u : ℤ) by push_cast [hu]; ring]
    nlinarith
  · right
    rw [deltaShift_eq_deltaShift_iff ht]
    refine ⟨(q - 1) / 2, ?_⟩
    have hq2 : q = 2 * ((q - 1) / 2) + 1 := by omega
    rw [show (minPeriod α : ℤ) = 2 * (u : ℤ) by push_cast [hu]; ring]
    nlinarith

private lemma ne_deltaShift_half_minPeriod {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (heven : Even (minPeriod α)) :
    α ≠ deltaShift (minPeriod α / 2 : ℕ) α := by
  intro heq
  have hdvd : (minPeriod α : ℤ) ∣ ((minPeriod α / 2 : ℕ) : ℤ) :=
    (deltaShift_eq_self_iff ht _).mp heq.symm
  have hdvd_nat : minPeriod α ∣ minPeriod α / 2 := Int.ofNat_dvd.mp hdvd
  obtain ⟨u, hu⟩ := heven
  have hd_pos : 1 ≤ minPeriod α := minPeriod_pos ht α
  have hle : minPeriod α ≤ minPeriod α / 2 := Nat.le_of_dvd (by omega) hdvd_nat
  omega

private lemma natCard_pair {α : Type*} {a b : α} (hab : a ≠ b) :
    Nat.card ({a, b} : Set α) = 2 := by
  let f : Bool → ({a, b} : Set α) := fun x ↦
    if x then ⟨a, Set.mem_insert a {b}⟩
    else ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · cases x <;> cases y
      · rfl
      · exfalso; exact hab (Subtype.mk.inj hxy).symm
      · exfalso; exact hab (Subtype.mk.inj hxy)
      · rfl
    · rcases Set.mem_insert_iff.mp hz with rfl | hzb
      · exact ⟨true, rfl⟩
      · obtain rfl : z = b := Set.mem_singleton_iff.mp hzb
        exact ⟨false, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp

/-- For `1 ≤ t` and `α ∈ palinSeqsI t` with `Odd (minPeriod α)`, the intersection of the conjugacy
class of `abWord t α` with `ambigWordSetI t` is the singleton `{abWord t α}`. -/
theorem ambigWordSetI_isConj_of_odd_minPeriod {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (hα : α ∈ palinSeqsI t) (hodd : Odd (minPeriod α)) :
    {q ∈ ambigWordSetI t | IsConj (abWord t α) q} = {abWord t α} ∧
      Nat.card {q ∈ ambigWordSetI t | IsConj (abWord t α) q} = 1 := by
  have hα' := mem_palinSeqsI_iff.mp hα
  have hset : {q ∈ ambigWordSetI t | IsConj (abWord t α) q} = {abWord t α} := by
    ext q
    simp only [mem_ambigWordSetI_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨β, hβ, hβq⟩, hconj⟩ ↦ ?_, fun hq ↦ ?_⟩
    · subst hβq
      obtain ⟨k, rfl⟩ := (isConj_abWord_iff ht hα'.1 (mem_palinSeqsI_iff.mp hβ).1).mp hconj
      have hdvd := (deltaShift_mem_palinSeqsI_iff ht hα k).mp hβ
      rw [deltaShift_eq_of_odd_dvd_two_mul ht hodd hdvd]
    · subst hq
      exact ⟨⟨α, hα, rfl⟩, IsConj.refl _⟩
  exact ⟨hset, by rw [hset]; simp⟩

/-- When `Odd t`, every element `p ∈ ambigWordSetI t` is the unique representative of its
conjugacy class inside `ambigWordSetI t`. -/
theorem lemma_3_2_odd {t : ℕ} (hodd : Odd t) {p : PSL(2, ℤ)} (hp : p ∈ ambigWordSetI t) :
    {q ∈ ambigWordSetI t | IsConj p q} = {p} := by
  obtain ⟨α, hα, rfl⟩ := mem_ambigWordSetI_iff.mp hp
  have ht : 1 ≤ t := hodd.pos
  have hodd_d : Odd (minPeriod α) := hodd.of_dvd_nat (minPeriod_dvd_len ht α)
  exact (ambigWordSetI_isConj_of_odd_minPeriod ht hα hodd_d).1

/-- Cardinality form for `Odd t`: `{q ∈ ambigWordSetI t | IsConj p q}` has size `1`. -/
theorem card_ambigWordSetI_isConj_odd {t : ℕ} (hodd : Odd t) {p : PSL(2, ℤ)}
    (hp : p ∈ ambigWordSetI t) :
    Nat.card {q ∈ ambigWordSetI t | IsConj p q} = 1 := by
  rw [lemma_3_2_odd hodd hp]
  simp

/-- For `1 ≤ t` and `α ∈ palinSeqsI t` with `Even (minPeriod α)`, the intersection of the conjugacy
class of `abWord t α` with `ambigWordSetI t` consists of the two distinct elements `abWord t α` and
`abWord t (deltaShift (minPeriod α / 2 : ℕ) α)`. -/
theorem ambigWordSetI_isConj_of_even_minPeriod {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (hα : α ∈ palinSeqsI t) (heven : Even (minPeriod α)) :
    {q ∈ ambigWordSetI t | IsConj (abWord t α) q} =
        {abWord t α, abWord t (deltaShift (minPeriod α / 2 : ℕ) α)} ∧
      abWord t α ≠ abWord t (deltaShift (minPeriod α / 2 : ℕ) α) ∧
      Nat.card {q ∈ ambigWordSetI t | IsConj (abWord t α) q} = 2 := by
  set u := minPeriod α / 2
  have hα' := mem_palinSeqsI_iff.mp hα
  have hu_pal : deltaShift (u : ℤ) α ∈ palinSeqsI t := by
    rw [deltaShift_mem_palinSeqsI_iff ht hα]
    obtain ⟨m, hm⟩ := heven
    have h2 : 2 * (u : ℤ) = (minPeriod α : ℤ) := by simp [u]; omega
    exact ⟨1, by rw [h2, mul_one]⟩
  have hne_seq : α ≠ deltaShift (u : ℤ) α := ne_deltaShift_half_minPeriod ht heven
  have hne_word : abWord t α ≠ abWord t (deltaShift (u : ℤ) α) := fun heq ↦
    hne_seq (abWord_injOn_signSeqs ht hα'.1 (mem_palinSeqsI_iff.mp hu_pal).1 heq)
  have hset : {q ∈ ambigWordSetI t | IsConj (abWord t α) q} =
      {abWord t α, abWord t (deltaShift (u : ℤ) α)} := by
    ext q
    simp only [mem_ambigWordSetI_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨β, hβ, hβq⟩, hconj⟩ ↦ ?_, fun hq ↦ ?_⟩
    · subst hβq
      obtain ⟨k, rfl⟩ := (isConj_abWord_iff ht hα'.1 (mem_palinSeqsI_iff.mp hβ).1).mp hconj
      have hdvd := (deltaShift_mem_palinSeqsI_iff ht hα k).mp hβ
      rcases deltaShift_eq_or_half_of_even_dvd_two_mul ht heven hdvd with h1 | h2
      · exact Or.inl (congr_arg (abWord t) h1)
      · exact Or.inr (congr_arg (abWord t) h2)
    · rcases hq with rfl | rfl
      · exact ⟨⟨α, hα, rfl⟩, IsConj.refl _⟩
      · exact ⟨⟨deltaShift (u : ℤ) α, hu_pal, rfl⟩, isConj_abWord_deltaShift t u α⟩
  exact ⟨hset, hne_word, hset ▸ natCard_pair hne_word⟩

private lemma minPeriod_eq_of_isPrimitiveHyperbolic {t : ℕ} (ht : 1 ≤ t) {α : ZMod t → ℤ}
    (hprim : IsPrimitiveHyperbolic (abWord t α)) :
    minPeriod α = t := by
  set d := minPeriod α
  have hd_pos : 1 ≤ d := minPeriod_pos ht α
  have hd_dvd : d ∣ t := minPeriod_dvd_len ht α
  have hd_per : IsPeriodicSeq d α := isPeriodicSeq_minPeriod ht α
  have : NeZero d := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  let β : ZMod d → ℤ := fun j ↦ α (j.val : ZMod t)
  have hpow : (abWord d β) ^ (t / d) = abWord t α := by
    have hmul : (t / d) * d = t := Nat.div_mul_cancel hd_dvd
    have : NeZero ((t / d) * d) := ⟨by omega⟩
    rw [abWord_pow, abWord_def, abWord_def]
    congr 1
    refine List.ext_getElem (by simp [hmul]) fun r hr₁ hr₂ ↦ ?_
    simp only [List.length_ofFn] at hr₂
    simp only [List.getElem_ofFn, repeatSeq_natCast]
    congr 2
    dsimp [β]
    rw [ZMod.val_natCast]
    have hdiv : (r : ZMod t) =
        ((r % d : ℕ) : ZMod t) + ((r / d : ℕ) : ℤ) * (d : ZMod t) := by
      have hnat : r = r % d + (r / d) * d := (Nat.mod_add_div' r d).symm
      have hc := congr_arg (Nat.cast : ℕ → ZMod t) hnat
      simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using hc
    have hper_r := hd_per.add_int_mul (r / d : ℕ) ((r % d : ℕ) : ZMod t)
    rw [← hdiv] at hper_r
    exact hper_r.symm
  by_contra hne
  have hle : d ≤ t := Nat.le_of_dvd ht hd_dvd
  have hlt : d < t := lt_of_le_of_ne hle hne
  have hq2 : 2 ≤ t / d := by
    obtain ⟨q, hq⟩ := hd_dvd
    have hdq : t / d = q := by rw [hq, Nat.mul_div_cancel_left q hd_pos]
    rw [hdq]
    rcases q with _ | _ | q' <;> omega
  exact (isPrimitiveHyperbolic_iff.mp hprim).2 (abWord d β) (t / d) hq2 hpow

/-- For `Even t` and any primitive hyperbolic Type I word `abWord t α` (`α ∈ palinSeqsI t`), the
intersection of its conjugacy class with `ambigWordSetI t` consists of the two distinct words
`abWord t α` and `abWord t (deltaShift (t / 2 : ℕ) α)`. -/
theorem lemma_3_2_even_primitive {t : ℕ} (heven : Even t) {α : ZMod t → ℤ}
    (hα : α ∈ palinSeqsI t) (hprim : IsPrimitiveHyperbolic (abWord t α)) :
    {q ∈ ambigWordSetI t | IsConj (abWord t α) q} =
        {abWord t α, abWord t (deltaShift (t / 2 : ℕ) α)} ∧
      abWord t α ≠ abWord t (deltaShift (t / 2 : ℕ) α) ∧
      Nat.card {q ∈ ambigWordSetI t | IsConj (abWord t α) q} = 2 := by
  have hα' := mem_palinSeqsI_iff.mp hα
  have ht2 : 2 ≤ t := two_le_of_isHyperbolicPSL_abWord hα'.1 (isPrimitiveHyperbolic_iff.mp hprim).1
  have ht : 1 ≤ t := by omega
  have hd : minPeriod α = t := minPeriod_eq_of_isPrimitiveHyperbolic ht hprim
  have heven_d : Even (minPeriod α) := by rw [hd]; exact heven
  simpa [hd] using ambigWordSetI_isConj_of_even_minPeriod ht hα heven_d

/-- Exponent sequence `repeatSeq 2 3 (1, -1, 1)` at `t = 6`, giving a palindromic ambiguous word
in `𝒰_{12}` of odd minimal period `3`. -/
def lemma32CounterexampleSeq6 : ZMod 6 → ℤ :=
  repeatSeq 2 3 fun i ↦ if i = 1 then -1 else 1

/-- The `(AB)`-word `(AB AB⁻¹ AB)^2 = abWord 6 lemma32CounterexampleSeq6` in `PSL(2, ℤ)`. -/
def lemma32CounterexampleWord6 : PSL(2, ℤ) :=
  abWord 6 lemma32CounterexampleSeq6

/-- Counterexample at `t = 6`: `lemma32CounterexampleWord6 ∈ ambigWordSetI 6` defines an ambiguous
class in `ambiguousClassesExact 12`, yet `{q ∈ ambigWordSetI 6 | IsConj p q}` has cardinality `1`
(not `2`). -/
theorem lemma_3_2_counterexample_t6 :
    lemma32CounterexampleWord6 ∈ ambigWordSetI 6 ∧
      ConjClasses.mk lemma32CounterexampleWord6 ∈ ambiguousClassesExact 12 ∧
      {q ∈ ambigWordSetI 6 | IsConj lemma32CounterexampleWord6 q} =
        {lemma32CounterexampleWord6} ∧
      Nat.card {q ∈ ambigWordSetI 6 | IsConj lemma32CounterexampleWord6 q} = 1 := by
  let α₀ : ZMod 3 → ℤ := fun i ↦ if i = 1 then -1 else 1
  have hα₀_sign : α₀ ∈ signSeqs 3 := mem_signSeqs_iff.mpr fun i ↦ by
    simp only [α₀]; split_ifs <;> simp
  have hα₀_rev : revSeq α₀ = α₀ := by
    ext i
    simp only [revSeq_apply, α₀]
    fin_cases i <;> decide
  have hpal : lemma32CounterexampleSeq6 ∈ palinSeqsI 6 := by
    refine mem_palinSeqsI_iff.mpr ⟨repeatSeq_mem_signSeqs (k := 2) hα₀_sign, ?_⟩
    change revSeq (repeatSeq 2 3 α₀) = repeatSeq 2 3 α₀
    rw [revSeq_repeatSeq, hα₀_rev]
  have hpal' := mem_palinSeqsI_iff.mp hpal
  have hhyp : IsHyperbolicPSL lemma32CounterexampleWord6 :=
    (isHyperbolicPSL_abWord_iff (by decide) hpal'.1).mpr ⟨0, 1, by
      have h0 : lemma32CounterexampleSeq6 (0 : ℕ) = α₀ (0 : ℕ) := repeatSeq_natCast 2 3 0 α₀
      have h1 : lemma32CounterexampleSeq6 (1 : ℕ) = α₀ (1 : ℕ) := repeatSeq_natCast 2 3 1 α₀
      simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
      rw [h0, h1]
      decide⟩
  have hfix : conjPhiAmb (ConjClasses.mk lemma32CounterexampleWord6) =
      ConjClasses.mk lemma32CounterexampleWord6 := by
    rw [lemma32CounterexampleWord6, conjPhiAmb_mk_abWord, hpal'.2]
  have hdvd3 : minPeriod lemma32CounterexampleSeq6 ∣ 3 :=
    (minPeriod_dvd_iff (by decide) (by decide) (by decide)).mpr (isPeriodicSeq_repeatSeq 2 3 α₀)
  have hodd_d : Odd (minPeriod lemma32CounterexampleSeq6) := (by decide : Odd 3).of_dvd_nat hdvd3
  obtain ⟨hset, hcard⟩ := ambigWordSetI_isConj_of_odd_minPeriod (by decide) hpal hodd_d
  exact ⟨⟨lemma32CounterexampleSeq6, hpal, rfl⟩,
    mem_ambiguousClassesExact_iff.mpr
      ⟨mem_ambiguousClasses_iff.mpr ⟨(isHyperbolicClass_mk _).mpr hhyp, hfix⟩,
        conjWordLength_mk_abWord hpal'.1⟩,
    hset, hcard⟩

/-- Exponent sequence `repeatSeq 2 4 (1, -1, -1, 1)` at `t = 8`, giving a palindromic ambiguous
word in `𝒰_{16}` of even minimal period `4`. -/
def lemma32CounterexampleSeq8 : ZMod 8 → ℤ :=
  repeatSeq 2 4 fun i ↦ if i = 0 ∨ i = 3 then 1 else -1

/-- The `(AB)`-word `(AB AB⁻¹ AB⁻¹ AB)^2 = abWord 8 lemma32CounterexampleSeq8` in `PSL(2, ℤ)`. -/
def lemma32CounterexampleWord8 : PSL(2, ℤ) :=
  abWord 8 lemma32CounterexampleSeq8

/-- Counterexample at `t = 8`: `lemma32CounterexampleWord8 ∈ ambigWordSetI 8` defines an ambiguous
class in `ambiguousClassesExact 16` whose intersection with `ambigWordSetI 8` has size `2` and is
`{p, abWord 8 (deltaShift 2 α)}`, whereas shifting by `t / 2 = 4` yields `p` itself. -/
theorem lemma_3_2_counterexample_t8 :
    lemma32CounterexampleWord8 ∈ ambigWordSetI 8 ∧
      ConjClasses.mk lemma32CounterexampleWord8 ∈ ambiguousClassesExact 16 ∧
      {q ∈ ambigWordSetI 8 | IsConj lemma32CounterexampleWord8 q} =
        {lemma32CounterexampleWord8, abWord 8 (deltaShift 2 lemma32CounterexampleSeq8)} ∧
      Nat.card {q ∈ ambigWordSetI 8 | IsConj lemma32CounterexampleWord8 q} = 2 ∧
      abWord 8 (deltaShift 4 lemma32CounterexampleSeq8) = lemma32CounterexampleWord8 := by
  let β₀ : ZMod 4 → ℤ := fun i ↦ if i = 0 ∨ i = 3 then 1 else -1
  have hβ₀_sign : β₀ ∈ signSeqs 4 := mem_signSeqs_iff.mpr fun i ↦ by
    simp only [β₀]; split_ifs <;> simp
  have hβ₀_rev : revSeq β₀ = β₀ := by
    ext i
    simp only [revSeq_apply, β₀]
    fin_cases i <;> decide
  have hpal : lemma32CounterexampleSeq8 ∈ palinSeqsI 8 := by
    refine mem_palinSeqsI_iff.mpr ⟨repeatSeq_mem_signSeqs (k := 2) hβ₀_sign, ?_⟩
    change revSeq (repeatSeq 2 4 β₀) = repeatSeq 2 4 β₀
    rw [revSeq_repeatSeq, hβ₀_rev]
  have hpal' := mem_palinSeqsI_iff.mp hpal
  have h0 : lemma32CounterexampleSeq8 0 = 1 := by
    change repeatSeq 2 4 β₀ (0 : ℕ) = 1
    rw [repeatSeq_natCast]
    decide
  have h1 : lemma32CounterexampleSeq8 1 = -1 := by
    change repeatSeq 2 4 β₀ (1 : ℕ) = -1
    rw [repeatSeq_natCast]
    decide
  have h2 : lemma32CounterexampleSeq8 2 = -1 := by
    change repeatSeq 2 4 β₀ (2 : ℕ) = -1
    rw [repeatSeq_natCast]
    decide
  have hhyp : IsHyperbolicPSL lemma32CounterexampleWord8 :=
    (isHyperbolicPSL_abWord_iff (by decide) hpal'.1).mpr ⟨0, 1, by rw [h0, h1]; decide⟩
  have hfix : conjPhiAmb (ConjClasses.mk lemma32CounterexampleWord8) =
      ConjClasses.mk lemma32CounterexampleWord8 := by
    rw [lemma32CounterexampleWord8, conjPhiAmb_mk_abWord, hpal'.2]
  have hdvd4 : minPeriod lemma32CounterexampleSeq8 ∣ 4 :=
    (minPeriod_dvd_iff (by decide) (by decide) (by decide)).mpr (isPeriodicSeq_repeatSeq 2 4 β₀)
  have hnot_dvd2 : ¬ (minPeriod lemma32CounterexampleSeq8 ∣ 2) := by
    rw [minPeriod_dvd_iff (by decide) (by decide) (by decide)]
    intro hper2
    have heq := isPeriodicSeq_iff.mp hper2 0
    simp only [zero_add, Nat.cast_ofNat] at heq
    rw [h2, h0] at heq
    omega
  have hd4 : minPeriod lemma32CounterexampleSeq8 = 4 := by
    have hle : minPeriod lemma32CounterexampleSeq8 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    have hpos : 1 ≤ minPeriod lemma32CounterexampleSeq8 := minPeriod_pos (by decide) _
    interval_cases minPeriod lemma32CounterexampleSeq8
    · exact absurd (by decide) hnot_dvd2
    · exact absurd (by decide) hnot_dvd2
    · exact absurd hdvd4 (by decide)
    · rfl
  obtain ⟨hset, _, hcard⟩ :=
    ambigWordSetI_isConj_of_even_minPeriod (by decide) hpal (hd4 ▸ (by decide : Even 4))
  rw [hd4] at hset
  have hshift4 : deltaShift 4 lemma32CounterexampleSeq8 = lemma32CounterexampleSeq8 := by
    change deltaShift (4 : ℕ) (repeatSeq 2 4 β₀) = repeatSeq 2 4 β₀
    rw [deltaShift_repeatSeq, deltaShift_natCast_self]
  exact ⟨⟨lemma32CounterexampleSeq8, hpal, rfl⟩,
    mem_ambiguousClassesExact_iff.mpr
      ⟨mem_ambiguousClasses_iff.mpr ⟨(isHyperbolicClass_mk _).mpr hhyp, hfix⟩,
        conjWordLength_mk_abWord hpal'.1⟩,
    hset, hcard, congr_arg (abWord 8) hshift4⟩

/-! ### Exact enumeration of `ambiguousClassesExact (2 * t)` and `t = 1, 3, 4` counterexamples -/

/-- All `conjPhiAmb`-invariant `(AB)`-word conjugacy classes of block count `t`, consisting of
`ambiguousClassesExact (2 * t)` together with the two constant parabolic classes. -/
def ambigOrbitsAll (t : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c | (∃ α ∈ signSeqs t, c = ConjClasses.mk (abWord t α)) ∧ conjPhiAmb c = c}

/-- Membership in `ambigOrbitsAll t`. -/
@[simp, grind =]
theorem mem_ambigOrbitsAll_iff {t : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ ambigOrbitsAll t ↔
      (∃ α ∈ signSeqs t, c = ConjClasses.mk (abWord t α)) ∧ conjPhiAmb c = c := by rfl

private lemma finite_ambigOrbitsAll {t : ℕ} (ht : 1 ≤ t) : (ambigOrbitsAll t).Finite := by
  have : NeZero t := ⟨by omega⟩
  have : Finite (signSeqs t) := Finite.of_equiv _ (boolToSignSeqEquiv t)
  refine (Set.finite_range fun α : signSeqs t ↦ ConjClasses.mk (abWord t α.1)).subset ?_
  intro c hc
  obtain ⟨⟨α, hα, rfl⟩, _⟩ := mem_ambigOrbitsAll_iff.mp hc
  exact ⟨⟨α, hα⟩, rfl⟩

private lemma revSeq_const (t : ℕ) (e : ℤ) : revSeq (fun _ : ZMod t ↦ e) = fun _ ↦ e := by
  ext i; simp

private lemma card_ambigOrbitsAll_eq_add_two {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (ambigOrbitsAll t) = Nat.card (ambiguousClassesExact (2 * t)) + 2 := by
  classical
  set cPos : ConjClasses PSL(2, ℤ) := ConjClasses.mk (abWord t fun _ ↦ 1)
  set cNeg : ConjClasses PSL(2, ℤ) := ConjClasses.mk (abWord t fun _ ↦ -1)
  have h1_mem : (fun _ : ZMod t ↦ (1 : ℤ)) ∈ signSeqs t :=
    mem_signSeqs_iff.mpr fun _ ↦ Or.inl rfl
  have hneg1_mem : (fun _ : ZMod t ↦ (-1 : ℤ)) ∈ signSeqs t :=
    mem_signSeqs_iff.mpr fun _ ↦ Or.inr rfl
  have hcPos_mem : cPos ∈ ambigOrbitsAll t :=
    mem_ambigOrbitsAll_iff.mpr ⟨⟨fun _ ↦ 1, h1_mem, rfl⟩,
      by rw [conjPhiAmb_mk_abWord, revSeq_const]⟩
  have hcNeg_mem : cNeg ∈ ambigOrbitsAll t :=
    mem_ambigOrbitsAll_iff.mpr ⟨⟨fun _ ↦ -1, hneg1_mem, rfl⟩,
      by rw [conjPhiAmb_mk_abWord, revSeq_const]⟩
  have hc_ne : cPos ≠ cNeg := by
    intro heq
    have hconj := ConjClasses.mk_eq_mk_iff_isConj.mp heq
    obtain ⟨k, hk⟩ := (isConj_abWord_iff ht h1_mem hneg1_mem).mp hconj
    have h0 := congr_fun hk 0
    simp only [deltaShift_apply] at h0
    omega
  have hsub : ambiguousClassesExact (2 * t) ⊆ ambigOrbitsAll t := fun c hc ↦ by
    obtain ⟨_, α, hα, rfl, _⟩ := exists_abWord_of_mem_ambiguousClassesExact hc
    exact mem_ambigOrbitsAll_iff.mpr ⟨⟨α, hα, rfl⟩, (mem_ambiguousClasses_iff.mp
      (mem_ambiguousClassesExact_iff.mp hc).1).2⟩
  let f : ambiguousClassesExact (2 * t) ⊕ Bool → ambigOrbitsAll t := fun s ↦
    match s with
    | Sum.inl x => ⟨x.1, hsub x.2⟩
    | Sum.inr true => ⟨cPos, hcPos_mem⟩
    | Sum.inr false => ⟨cNeg, hcNeg_mem⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rcases x with ⟨c₁, hc₁⟩ | b₁ <;> rcases y with ⟨c₂, hc₂⟩ | b₂
      · exact congr_arg Sum.inl (Subtype.ext (Subtype.mk.inj hxy))
      · exfalso
        have hc₁_hyp : IsHyperbolicClass c₁ :=
          (mem_ambiguousClasses_iff.mp (mem_ambiguousClassesExact_iff.mp hc₁).1).1
        cases b₂
        · have heq : c₁ = cNeg := Subtype.mk.inj hxy
          rw [heq] at hc₁_hyp
          exact not_isHyperbolicPSL_abWord_const_neg_one t ((isHyperbolicClass_mk _).mp hc₁_hyp)
        · have heq : c₁ = cPos := Subtype.mk.inj hxy
          rw [heq] at hc₁_hyp
          exact not_isHyperbolicPSL_abWord_const_one t ((isHyperbolicClass_mk _).mp hc₁_hyp)
      · exfalso
        have hc₂_hyp : IsHyperbolicClass c₂ :=
          (mem_ambiguousClasses_iff.mp (mem_ambiguousClassesExact_iff.mp hc₂).1).1
        cases b₁
        · have heq : cNeg = c₂ := Subtype.mk.inj hxy
          rw [← heq] at hc₂_hyp
          exact not_isHyperbolicPSL_abWord_const_neg_one t ((isHyperbolicClass_mk _).mp hc₂_hyp)
        · have heq : cPos = c₂ := Subtype.mk.inj hxy
          rw [← heq] at hc₂_hyp
          exact not_isHyperbolicPSL_abWord_const_one t ((isHyperbolicClass_mk _).mp hc₂_hyp)
      · cases b₁ <;> cases b₂
        · rfl
        · exfalso; exact hc_ne (Subtype.mk.inj hxy).symm
        · exfalso; exact hc_ne (Subtype.mk.inj hxy)
        · rfl
    · obtain ⟨⟨α, hα, rfl⟩, hfix⟩ := mem_ambigOrbitsAll_iff.mp hc
      by_cases hne : ∃ i j : ZMod t, α i ≠ α j
      · have hhyp : IsHyperbolicPSL (abWord t α) := (isHyperbolicPSL_abWord_iff ht hα).mpr hne
        exact ⟨Sum.inl ⟨ConjClasses.mk (abWord t α),
          mem_ambiguousClassesExact_iff.mpr
            ⟨mem_ambiguousClasses_iff.mpr ⟨(isHyperbolicClass_mk _).mpr hhyp, hfix⟩,
              conjWordLength_mk_abWord hα⟩⟩, rfl⟩
      · push Not at hne
        rcases mem_signSeqs_iff.mp hα 0 with h0 | h0
        · have heq : α = fun _ ↦ 1 := funext fun i ↦ (hne i 0).trans h0
          subst heq
          exact ⟨Sum.inr true, rfl⟩
        · have heq : α = fun _ ↦ -1 := funext fun i ↦ (hne i 0).trans h0
          subst heq
          exact ⟨Sum.inr false, rfl⟩
  have hfin_all : (ambigOrbitsAll t).Finite := finite_ambigOrbitsAll ht
  have : Finite (ambigOrbitsAll t) := hfin_all.to_subtype
  have eqv := Equiv.ofBijective f hbij
  have hfin_amb : (ambiguousClassesExact (2 * t)).Finite := hfin_all.subset hsub
  have : Finite (ambiguousClassesExact (2 * t)) := hfin_amb.to_subtype
  have : Finite (ambiguousClassesExact (2 * t) ⊕ Bool) := inferInstance
  cases nonempty_fintype (ambiguousClassesExact (2 * t))
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool,
    ← Nat.card_eq_fintype_card]

private lemma card_ambigOrbitsAll_odd {t : ℕ} (hodd : Odd t) :
    Nat.card (ambigOrbitsAll t) = 2 ^ ((t + 1) / 2) := by
  have ht : 1 ≤ t := hodd.pos
  let f : palinSeqsI t → ambigOrbitsAll t := fun α ↦
    ⟨ConjClasses.mk (abWord t α.1), mem_ambigOrbitsAll_iff.mpr
      ⟨⟨α.1, (mem_palinSeqsI_iff.mp α.2).1, rfl⟩,
        by rw [conjPhiAmb_mk_abWord, (mem_palinSeqsI_iff.mp α.2).2]⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun α β hαβ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hconj : IsConj (abWord t α.1) (abWord t β.1) :=
        ConjClasses.mk_eq_mk_iff_isConj.mp (Subtype.mk.inj hαβ)
      obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsI_iff.mp α.2).1
        (mem_palinSeqsI_iff.mp β.2).1).mp hconj
      have hdvd : (minPeriod α.1 : ℤ) ∣ (2 * k) :=
        (deltaShift_mem_palinSeqsI_iff ht α.2 k).mp (hk ▸ β.2)
      have hodd_d : Odd (minPeriod α.1) := hodd.of_dvd_nat (minPeriod_dvd_len ht α.1)
      exact Subtype.ext (hk.trans (deltaShift_eq_of_odd_dvd_two_mul ht hodd_d hdvd)).symm
    · obtain ⟨⟨α₀, hα₀, rfl⟩, hfix⟩ := mem_ambigOrbitsAll_iff.mp hc
      rw [conjPhiAmb_mk_abWord, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_abWord_iff ht hα₀ (mem_signSeqs_revSeq_iff.mpr hα₀)] at hfix
      obtain ⟨k, hrev⟩ := hfix
      obtain ⟨m, hm⟩ := exists_shift_palinSeqsI_odd hodd hα₀ hrev
      exact ⟨⟨deltaShift m α₀, hm⟩, Subtype.ext
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_abWord_deltaShift t m α₀)).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), card_palinSeqsI ht]

private lemma card_eq_two_mul_of_two_to_one {X Y : Type*} (π : X → Y)
    (hfib : ∀ y : Y, ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∀ x : X, π x = y ↔ x = x₁ ∨ x = x₂) :
    Nat.card X = 2 * Nat.card Y := by
  classical
  choose x₁ x₂ hne hiff using hfib
  let g : Y × Bool → X := fun yb ↦ if yb.2 then x₁ yb.1 else x₂ yb.1
  have hπg : ∀ yb : Y × Bool, π (g yb) = yb.1 := fun ⟨y, b⟩ ↦ by
    cases b
    · exact (hiff y (x₂ y)).mpr (Or.inr rfl)
    · exact (hiff y (x₁ y)).mpr (Or.inl rfl)
  have hbij : Function.Bijective g := by
    refine ⟨fun ⟨y, b⟩ ⟨y', b'⟩ h ↦ ?_, fun x ↦ ?_⟩
    · have hy : y = y' := by
        have h1 : π (g (y, b)) = y := hπg (y, b)
        have h2 : π (g (y', b')) = y' := hπg (y', b')
        rw [← h1, h, h2]
      subst hy
      cases b <;> cases b'
      · rfl
      · exfalso; exact hne y h.symm
      · exfalso; exact hne y h
      · rfl
    · rcases (hiff (π x) x).mp rfl with h1 | h2
      · exact ⟨(π x, true), h1.symm⟩
      · exact ⟨(π x, false), h2.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_prod]
  simp [mul_comm]

private lemma card_ambigOrbitsAll_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    Nat.card (ambigOrbitsAll t) = 3 * 2 ^ (t / 2 - 1) := by
  let π : palinSeqsI t ⊕ palinSeqsII t → ambigOrbitsAll t := fun s ↦
    match s with
    | Sum.inl α => ⟨ConjClasses.mk (abWord t α.1), mem_ambigOrbitsAll_iff.mpr
        ⟨⟨α.1, (mem_palinSeqsI_iff.mp α.2).1, rfl⟩,
          by rw [conjPhiAmb_mk_abWord, (mem_palinSeqsI_iff.mp α.2).2]⟩⟩
    | Sum.inr β => ⟨ConjClasses.mk (abWord t β.1), mem_ambigOrbitsAll_iff.mpr
        ⟨⟨β.1, (mem_palinSeqsII_iff.mp β.2).1, rfl⟩, by
          rw [conjPhiAmb_mk_abWord, (mem_palinSeqsII_iff_revSeq.mp β.2).2, eq_comm,
            ConjClasses.mk_eq_mk_iff_isConj]
          exact isConj_abWord_deltaShift t (-1) β.1⟩⟩
  have hfib : ∀ y : ambigOrbitsAll t, ∃ x₁ x₂ : palinSeqsI t ⊕ palinSeqsII t,
      x₁ ≠ x₂ ∧ ∀ x, π x = y ↔ x = x₁ ∨ x = x₂ := by
    rintro ⟨c, hc⟩
    obtain ⟨⟨α₀, hα₀, rfl⟩, hfix⟩ := mem_ambigOrbitsAll_iff.mp hc
    rw [conjPhiAmb_mk_abWord, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_abWord_iff ht hα₀ (mem_signSeqs_revSeq_iff.mpr hα₀)] at hfix
    obtain ⟨k₀, hrev₀⟩ := hfix
    obtain ⟨m₀, hm₀⟩ := exists_shift_palinSeqsI_or_II hα₀ hrev₀
    set γ := deltaShift m₀ α₀
    have hγ_mk : ConjClasses.mk (abWord t γ) = ConjClasses.mk (abWord t α₀) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_abWord_deltaShift t m₀ α₀).symm
    rcases Nat.even_or_odd (minPeriod γ) with heven_d | hodd_d
    · rcases hm₀ with hγI | hγII
      · set u := minPeriod γ / 2
        have hu_pal : deltaShift (u : ℤ) γ ∈ palinSeqsI t := by
          rw [deltaShift_mem_palinSeqsI_iff ht hγI]
          obtain ⟨q, hq⟩ := heven_d
          exact ⟨1, by simp [u]; omega⟩
        have hne : (Sum.inl ⟨γ, hγI⟩ : palinSeqsI t ⊕ palinSeqsII t) ≠
            Sum.inl ⟨deltaShift (u : ℤ) γ, hu_pal⟩ := fun h ↦
          ne_deltaShift_half_minPeriod ht heven_d (Subtype.mk.inj (Sum.inl.inj h))
        refine ⟨Sum.inl ⟨γ, hγI⟩, Sum.inl ⟨deltaShift (u : ℤ) γ, hu_pal⟩, hne, fun x ↦ ?_⟩
        rcases x with α | β
        · simp only [π, Subtype.ext_iff, Sum.inl.injEq, ← hγ_mk, ConjClasses.mk_eq_mk_iff_isConj]
          refine ⟨fun hconj ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsI_iff.mp hγI).1
              (mem_palinSeqsI_iff.mp α.2).1).mp hconj.symm
            have hdvd := (deltaShift_mem_palinSeqsI_iff ht hγI k).mp (hk ▸ α.2)
            rcases deltaShift_eq_or_half_of_even_dvd_two_mul ht heven_d hdvd with h1 | h2
            · exact Or.inl (hk.trans h1)
            · exact Or.inr (hk.trans h2)
          · rcases h with h | h
            · rw [h]
            · rw [h]; exact (isConj_abWord_deltaShift t u γ).symm
        · simp only [π, Subtype.ext_iff, reduceCtorEq, or_self, iff_false, ← hγ_mk,
            ConjClasses.mk_eq_mk_iff_isConj]
          intro hconj
          obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsI_iff.mp hγI).1
            (mem_palinSeqsII_iff.mp β.2).1).mp hconj.symm
          have hdvd := (deltaShift_mem_palinSeqsII_iff_of_I ht hγI k).mp (hk ▸ β.2)
          obtain ⟨q₁, hq₁⟩ := heven_d
          obtain ⟨q₂, hq₂⟩ := hdvd
          have : 2 * k - 1 = 2 * ((q₁ : ℤ) * q₂) := by push_cast [hq₁] at hq₂; linarith
          omega
      · set u := minPeriod γ / 2
        have hu_pal : deltaShift (u : ℤ) γ ∈ palinSeqsII t := by
          rw [deltaShift_mem_palinSeqsII_iff_of_II ht hγII]
          obtain ⟨q, hq⟩ := heven_d
          exact ⟨1, by simp [u]; omega⟩
        have hne : (Sum.inr ⟨γ, hγII⟩ : palinSeqsI t ⊕ palinSeqsII t) ≠
            Sum.inr ⟨deltaShift (u : ℤ) γ, hu_pal⟩ := fun h ↦
          ne_deltaShift_half_minPeriod ht heven_d (Subtype.mk.inj (Sum.inr.inj h))
        refine ⟨Sum.inr ⟨γ, hγII⟩, Sum.inr ⟨deltaShift (u : ℤ) γ, hu_pal⟩, hne, fun x ↦ ?_⟩
        rcases x with α | β
        · simp only [π, Subtype.ext_iff, reduceCtorEq, or_self, iff_false, ← hγ_mk,
            ConjClasses.mk_eq_mk_iff_isConj]
          intro hconj
          obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsI_iff.mp α.2).1
            (mem_palinSeqsII_iff.mp hγII).1).mp hconj
          have hdvd := (deltaShift_mem_palinSeqsII_iff_of_I ht α.2 k).mp (hk ▸ hγII)
          have hd_eq : minPeriod α.1 = minPeriod γ := by rw [hk, minPeriod_deltaShift]
          obtain ⟨q₁, hq₁⟩ := hd_eq ▸ heven_d
          obtain ⟨q₂, hq₂⟩ := hdvd
          have : 2 * k - 1 = 2 * ((q₁ : ℤ) * q₂) := by push_cast [hq₁] at hq₂; linarith
          omega
        · simp only [π, Subtype.ext_iff, Sum.inr.injEq, ← hγ_mk, ConjClasses.mk_eq_mk_iff_isConj]
          refine ⟨fun hconj ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsII_iff.mp hγII).1
              (mem_palinSeqsII_iff.mp β.2).1).mp hconj.symm
            have hdvd := (deltaShift_mem_palinSeqsII_iff_of_II ht hγII k).mp (hk ▸ β.2)
            rcases deltaShift_eq_or_half_of_even_dvd_two_mul ht heven_d hdvd with h1 | h2
            · exact Or.inl (hk.trans h1)
            · exact Or.inr (hk.trans h2)
          · rcases h with h | h
            · rw [h]
            · rw [h]; exact (isConj_abWord_deltaShift t u γ).symm
    · have hexI : ∃ α₁ ∈ palinSeqsI t,
          ConjClasses.mk (abWord t α₁) = ConjClasses.mk (abWord t γ) ∧ Odd (minPeriod α₁) := by
        rcases hm₀ with hγI | hγII
        · exact ⟨γ, hγI, rfl, hodd_d⟩
        · have hpalI : deltaShift ((minPeriod γ / 2 : ℕ) : ℤ) γ ∈ palinSeqsI t := by
            refine mem_palinSeqsI_iff.mpr
              ⟨(mem_signSeqs_deltaShift_iff _).mpr (mem_palinSeqsII_iff.mp hγII).1, ?_⟩
            rw [revSeq_deltaShift, (mem_palinSeqsII_iff_revSeq.mp hγII).2, ← deltaShift_add,
              deltaShift_eq_deltaShift_iff ht]
            obtain ⟨u, hu⟩ := hodd_d
            refine ⟨-1, ?_⟩
            have hhalf : minPeriod γ / 2 = u := by omega
            rw [hhalf]
            push_cast [hu]
            ring
          exact ⟨deltaShift ((minPeriod γ / 2 : ℕ) : ℤ) γ, hpalI,
            ConjClasses.mk_eq_mk_iff_isConj.mpr
              (isConj_abWord_deltaShift t (minPeriod γ / 2 : ℕ) γ).symm,
            by simpa using hodd_d⟩
      obtain ⟨α₁, hα₁, hα₁_mk, hodd_α₁⟩ := hexI
      let β₁ := deltaShift ((minPeriod α₁ / 2 + 1 : ℕ) : ℤ) α₁
      have hβ₁ : β₁ ∈ palinSeqsII t := by
        rw [deltaShift_mem_palinSeqsII_iff_of_I ht hα₁]
        obtain ⟨u, hu⟩ := hodd_α₁
        have hhalf : minPeriod α₁ / 2 = u := by omega
        rw [hhalf]
        exact ⟨1, by push_cast [hu]; ring⟩
      have hodd_β₁ : Odd (minPeriod β₁) := by simpa [β₁] using hodd_α₁
      have hβ₁_mk : ConjClasses.mk (abWord t β₁) = ConjClasses.mk (abWord t α₁) :=
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_abWord_deltaShift t (minPeriod α₁ / 2 + 1 : ℕ) α₁).symm
      refine ⟨Sum.inl ⟨α₁, hα₁⟩, Sum.inr ⟨β₁, hβ₁⟩, by simp, fun x ↦ ?_⟩
      rcases x with α | β
      · simp only [π, Subtype.ext_iff, Sum.inl.injEq, reduceCtorEq, or_false, ← hγ_mk, ← hα₁_mk,
          ConjClasses.mk_eq_mk_iff_isConj]
        refine ⟨fun hconj ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
        obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsI_iff.mp hα₁).1
          (mem_palinSeqsI_iff.mp α.2).1).mp hconj.symm
        have hdvd := (deltaShift_mem_palinSeqsI_iff ht hα₁ k).mp (hk ▸ α.2)
        exact hk.trans (deltaShift_eq_of_odd_dvd_two_mul ht hodd_α₁ hdvd)
      · simp only [π, Subtype.ext_iff, reduceCtorEq, Sum.inr.injEq, false_or, ← hγ_mk, ← hα₁_mk,
          ← hβ₁_mk, ConjClasses.mk_eq_mk_iff_isConj]
        refine ⟨fun hconj ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
        obtain ⟨k, hk⟩ := (isConj_abWord_iff ht (mem_palinSeqsII_iff.mp hβ₁).1
          (mem_palinSeqsII_iff.mp β.2).1).mp hconj.symm
        have hdvd := (deltaShift_mem_palinSeqsII_iff_of_II ht hβ₁ k).mp (hk ▸ β.2)
        exact hk.trans (deltaShift_eq_of_odd_dvd_two_mul ht hodd_β₁ hdvd)
  have htwo := card_eq_two_mul_of_two_to_one π hfib
  have : Finite (palinSeqsI t) := Finite.of_equiv _ (boolToPalinSeqsIEquiv ht)
  have : Finite (palinSeqsII t) := Finite.of_equiv _ (boolToPalinSeqsIIEquiv ht heven)
  classical
  cases nonempty_fintype (palinSeqsI t)
  cases nonempty_fintype (palinSeqsII t)
  have hsum : Nat.card (palinSeqsI t ⊕ palinSeqsII t) =
      Nat.card (palinSeqsI t) + Nat.card (palinSeqsII t) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
  rw [hsum, card_palinSeqsI ht, card_palinSeqsII ht heven] at htwo
  obtain ⟨m, rfl⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hdiv1 : (m + m + 1) / 2 = m := by omega
  have hdiv2 : (m + m) / 2 = m := by omega
  rw [hdiv1] at htwo
  rw [hdiv2] at htwo ⊢
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have hpow : 2 ^ (r + 1) + 2 ^ (r + 1 + 1) = 2 * (3 * 2 ^ r) := by ring
  rw [hpow] at htwo
  rw [show r + 1 - 1 = r by omega]
  omega

/-- Exact cardinality of `ambiguousClassesExact (2 * t)` for every `1 ≤ t`:
`3 * 2 ^ (t / 2 - 1) - 2` when `Even t`, and `2 ^ ((t + 1) / 2) - 2` when `Odd t`. -/
theorem lemma_3_3_1_card_ambiguousClassesExact {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (ambiguousClassesExact (2 * t)) =
      if Even t then 3 * 2 ^ (t / 2 - 1) - 2 else 2 ^ ((t + 1) / 2) - 2 := by
  have hadd := card_ambigOrbitsAll_eq_add_two ht
  by_cases heven : Even t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    have hcard := card_ambigOrbitsAll_even ht heven
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
    have hodd : Odd t := Nat.not_even_iff_odd.mp heven
    have hcard := card_ambigOrbitsAll_odd hodd
    omega

/-- Exact cardinality `2 ^ ((t + 1) / 2) - 2` of `ambiguousClassesExact (2 * t)` for `Odd t`. -/
theorem card_ambiguousClassesExact_odd {t : ℕ} (hodd : Odd t) :
    Nat.card (ambiguousClassesExact (2 * t)) = 2 ^ ((t + 1) / 2) - 2 := by
  rw [lemma_3_3_1_card_ambiguousClassesExact hodd.pos,
    ite_eq_right_iff.mpr fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr hodd)]

/-- Exact cardinality `3 * 2 ^ (t / 2 - 1) - 2` of `ambiguousClassesExact (2 * t)` for `1 ≤ t`
with `Even t`. -/
theorem card_ambiguousClassesExact_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    Nat.card (ambiguousClassesExact (2 * t)) = 3 * 2 ^ (t / 2 - 1) - 2 := by
  rw [lemma_3_3_1_card_ambiguousClassesExact ht, ite_eq_left_iff.mpr fun hne ↦ absurd heven hne]

/-- Counterexample at `t = 1` (odd): `Nat.card (ambiguousClassesExact 2) = 0 ≠ 2 ^ 1`. -/
theorem lemma_3_3_1_counterexample_t1 :
    Nat.card (ambiguousClassesExact (2 * 1)) = 0 ∧
      Nat.card (ambiguousClassesExact (2 * 1)) ≠ 2 ^ ((1 + 1) / 2) := by
  have h0 : Nat.card (ambiguousClassesExact (2 * 1)) = 0 := by simp
  exact ⟨h0, by rw [h0]; decide⟩

/-- Counterexample at `t = 3` (odd): `Nat.card (ambiguousClassesExact 6) = 2 ≠ 2 ^ 2`. -/
theorem lemma_3_3_1_counterexample_t3 :
    Nat.card (ambiguousClassesExact (2 * 3)) = 2 ∧
      Nat.card (ambiguousClassesExact (2 * 3)) ≠ 2 ^ ((3 + 1) / 2) := by
  have h2 : Nat.card (ambiguousClassesExact (2 * 3)) = 2 := by
    simpa using card_ambiguousClassesExact_odd (by decide : Odd 3)
  exact ⟨h2, by rw [h2]; decide⟩

/-- Counterexample at `t = 4` (even): `Nat.card (ambiguousClassesExact 8) = 4 ≠ 2 ^ (4 / 2 - 1)`. -/
theorem lemma_3_3_1_counterexample_t4 :
    Nat.card (ambiguousClassesExact (2 * 4)) = 4 ∧
      Nat.card (ambiguousClassesExact (2 * 4)) ≠ 2 ^ (4 / 2 - 1) := by
  have h4 : Nat.card (ambiguousClassesExact (2 * 4)) = 4 := by
    simpa using card_ambiguousClassesExact_even (by decide) (by decide : Even 4)
  exact ⟨h4, by rw [h4]; decide⟩

end Papers.arxiv_2602_19176
