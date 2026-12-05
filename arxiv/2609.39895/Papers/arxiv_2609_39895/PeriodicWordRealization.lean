module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.PeriodicCertificate
public import «Papers».arxiv_2609_39895.SpectralDesign

/-!
# Deterministic Periodic Word Realization

Formalizes the deterministic periodic binary word construction from the Appendix
(`\label{sec:appendix}`, "A deterministic periodic realization") of Peregudin and Dinh
(`arXiv:2609.39895v1`), concatenating integer-rounded counts of binary `m`-words with exact
sign-reversal symmetry to produce a zero-mean `{-1, 1}`-valued periodic sequence whose periodic
autocorrelations approximate `mixCorr r j` to arbitrary accuracy.

## Main declarations

* `Papers.«arxiv-2609.39895».perCorr`: periodic autocorrelation at lag `j`.
* `Papers.«arxiv-2609.39895».wordPeriod`, `Papers.«arxiv-2609.39895».wordSeq`: deterministic
  periodic binary sequence built from integer-rounded `m`-word frequencies.
* `Papers.«arxiv-2609.39895».exists_wordSeq_corr_approx`: uniform finite-lag approximation of
  `mixCorr r j` by zero-mean `{-1, 1}`-valued periodic sequences.

## Source correspondence

* Appendix (`\label{sec:appendix}`, "A deterministic periodic realization"): `perCorr`,
  `wordPeriod`, `wordSeq`, `wordSeq_isPeriodicSeq`, `wordSeq_eq_one_or_neg_one`,
  `wordSeq_zero_mean`, `exists_wordSeq_corr_approx`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Deterministic Periodic Word Concatenation (`\label{sec:appendix}`) -/

private def notWord {m : ℕ} (w : Fin m → Bool) : Fin m → Bool :=
  fun k ↦ !w k

private theorem notWord_involutive {m : ℕ} (w : Fin m → Bool) :
    notWord (notWord w) = w := by
  ext k
  simp [notWord]

private noncomputable def wordCount (r : ℝ) (m Q : ℕ) (w : Fin m → Bool) : ℕ :=
  if ∃ w₀ : Fin m → Bool, 1 ≤ Nat.floor ((Q : ℝ) * mixWordProb r m w₀) then
    Nat.floor ((Q : ℝ) * mixWordProb r m w)
  else if w = (fun _ ↦ true) ∨ w = (fun _ ↦ false) then 1 else 0

private theorem wordCount_not (r : ℝ) (m Q : ℕ) (w : Fin m → Bool) :
    wordCount r m Q (notWord w) = wordCount r m Q w := by
  have hprob : mixWordProb r m (notWord w) = mixWordProb r m w := by
    unfold notWord
    exact mixWordProb_not r m w
  have hiff : (notWord w = (fun _ ↦ true) ∨ notWord w = (fun _ ↦ false)) ↔
      (w = (fun _ ↦ true) ∨ w = (fun _ ↦ false)) := by
    constructor
    · rintro (h | h)
      · right
        ext k
        have := congrFun h k
        simp only [notWord, Bool.not_eq_true'] at this
        exact this
      · left
        ext k
        have := congrFun h k
        simp only [notWord, Bool.not_eq_false'] at this
        exact this
    · rintro (h | h)
      · right; ext k; simp [notWord, h]
      · left; ext k; simp [notWord, h]
  simp only [wordCount, hprob, hiff]

private theorem two_le_sum_wordCount (r : ℝ) {m : ℕ} (hm : 1 ≤ m) (Q : ℕ) :
    2 ≤ ∑ w : Fin m → Bool, wordCount r m Q w := by
  have hne : ∀ w : Fin m → Bool, notWord w ≠ w := by
    intro w heq
    have hk := congrFun heq ⟨0, by omega⟩
    simp only [notWord] at hk
    cases h0 : w ⟨0, by omega⟩ <;> simp [h0] at hk
  have hpair : ∀ w : Fin m → Bool, 1 ≤ wordCount r m Q w →
      2 ≤ ∑ u : Fin m → Bool, wordCount r m Q u := by
    intro w hw
    have hsub : ({w, notWord w} : Finset (Fin m → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le : ∑ u ∈ ({w, notWord w} : Finset (Fin m → Bool)), wordCount r m Q u ≤
        ∑ u : Fin m → Bool, wordCount r m Q u :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (hne w).symm, wordCount_not] at hsum_le
    omega
  by_cases hex : ∃ w₀ : Fin m → Bool, 1 ≤ Nat.floor ((Q : ℝ) * mixWordProb r m w₀)
  · rcases hex with ⟨w₀, hw₀⟩
    have hex' : ∃ w, 1 ≤ Nat.floor ((Q : ℝ) * mixWordProb r m w) := ⟨w₀, hw₀⟩
    refine hpair w₀ ?_
    simp only [wordCount, hex', ↓reduceIte]
    exact hw₀
  · refine hpair (fun _ ↦ true) ?_
    simp only [wordCount, hex, ↓reduceIte, true_or, le_rfl]

private theorem exists_one_le_floor {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m Q : ℕ}
    (hQ : (2 : ℝ) ^ m < (Q : ℝ)) :
    ∃ w₀ : Fin m → Bool, 1 ≤ Nat.floor ((Q : ℝ) * mixWordProb r m w₀) := by
  by_contra hall
  push Not at hall
  have hlt1 : ∀ w : Fin m → Bool, (Q : ℝ) * mixWordProb r m w < 1 := by
    intro w
    have h0 : Nat.floor ((Q : ℝ) * mixWordProb r m w) = 0 := Nat.lt_one_iff.mp (hall w)
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ Nat.floor ((Q : ℝ) * mixWordProb r m w) := Nat.le_floor (by exact_mod_cast hge)
    omega
  have hsum_lt : ∑ w : Fin m → Bool, (Q : ℝ) * mixWordProb r m w < (2 : ℝ) ^ m := by
    calc
      ∑ w : Fin m → Bool, (Q : ℝ) * mixWordProb r m w < ∑ _w : Fin m → Bool, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ ↦ hlt1 w
      _ = (2 : ℝ) ^ m := by
        simp [Fintype.card_bool, Fintype.card_fin]
  rw [← Finset.mul_sum, sum_mixWordProb_eq_one hr0 hr1 m, mul_one] at hsum_lt
  linarith

private theorem sum_abs_wordCount_div_sub_mixWordProb {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {m Q : ℕ} (hQ : (2 : ℝ) ^ m < (Q : ℝ)) :
    ∑ w : Fin m → Bool,
      |(wordCount r m Q w : ℝ) / ((∑ u : Fin m → Bool, wordCount r m Q u : ℕ) : ℝ) -
        mixWordProb r m w| ≤
      (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := by
  have hex := exists_one_le_floor hr0 hr1 hQ
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hQm2_pos : (0 : ℝ) < (Q : ℝ) - (2 : ℝ) ^ m := by linarith
  have hcw : ∀ w : Fin m → Bool,
      (Q : ℝ) * mixWordProb r m w - 1 ≤ (wordCount r m Q w : ℝ) ∧
        (wordCount r m Q w : ℝ) ≤ (Q : ℝ) * mixWordProb r m w := by
    intro w
    simp only [wordCount, hex, ↓reduceIte]
    have hp0 : 0 ≤ (Q : ℝ) * mixWordProb r m w := mul_nonneg hQ0 (mixWordProb_nonneg hr0 hr1 m w)
    exact ⟨by linarith [Nat.sub_one_lt_floor ((Q : ℝ) * mixWordProb r m w)], Nat.floor_le hp0⟩
  set W : ℕ := ∑ u : Fin m → Bool, wordCount r m Q u
  have hW_cast : (W : ℝ) = ∑ u : Fin m → Bool, (wordCount r m Q u : ℝ) := by
    simp [W]
  have hW_bounds : (Q : ℝ) - (2 : ℝ) ^ m ≤ (W : ℝ) ∧ (W : ℝ) ≤ (Q : ℝ) := by
    rw [hW_cast]
    constructor
    · calc
        (Q : ℝ) - (2 : ℝ) ^ m =
            ∑ w : Fin m → Bool, ((Q : ℝ) * mixWordProb r m w - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mixWordProb_eq_one hr0 hr1 m,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ w : Fin m → Bool, (wordCount r m Q w : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ (hcw w).1
    · calc
        ∑ w : Fin m → Bool, (wordCount r m Q w : ℝ) ≤
            ∑ w : Fin m → Bool, (Q : ℝ) * mixWordProb r m w :=
          Finset.sum_le_sum fun w _ ↦ (hcw w).2
        _ = (Q : ℝ) := by
          rw [← Finset.mul_sum, sum_mixWordProb_eq_one hr0 hr1 m, mul_one]
  have hW_pos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le hQm2_pos hW_bounds.1
  have hterm : ∀ w : Fin m → Bool,
      |(wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w| ≤
        (2 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := by
    intro w
    have hp0 : 0 ≤ mixWordProb r m w := mixWordProb_nonneg hr0 hr1 m w
    have hp1 : mixWordProb r m w ≤ 1 := by
      calc
        mixWordProb r m w ≤ ∑ u : Fin m → Bool, mixWordProb r m u :=
          Finset.single_le_sum (fun u _ ↦ mixWordProb_nonneg hr0 hr1 m u) (Finset.mem_univ w)
        _ = 1 := sum_mixWordProb_eq_one hr0 hr1 m
    have h1m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hnum_abs : |(wordCount r m Q w : ℝ) - (W : ℝ) * mixWordProb r m w| ≤ (2 : ℝ) ^ m := by
      rw [abs_le]
      constructor
      · nlinarith [(hcw w).1, hW_bounds.2]
      · nlinarith [(hcw w).2, hW_bounds.1]
    have heq : (wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w =
        ((wordCount r m Q w : ℝ) - (W : ℝ) * mixWordProb r m w) / (W : ℝ) := by
      field_simp [hW_pos.ne']
    rw [heq, abs_div, abs_of_pos hW_pos]
    exact div_le_div₀ (by positivity) hnum_abs hQm2_pos hW_bounds.1
  calc
    ∑ w : Fin m → Bool, |(wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w| ≤
        ∑ _w : Fin m → Bool, (2 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) :=
      Finset.sum_le_sum fun w _ ↦ hterm w
    _ = (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
        rw [← mul_pow]
        norm_num
      rw [mul_div_assoc', h4]

private theorem list_flatMap_replicate_length {α : Type*} (xs : List α) (c : α → ℕ) :
    (xs.flatMap (fun w ↦ List.replicate (c w) w)).length = (xs.map c).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp [List.flatMap_cons, ih]

private theorem list_flatMap_replicate_map_sum {α : Type*} (xs : List α) (c : α → ℕ) (f : α → ℝ) :
    ((xs.flatMap (fun w ↦ List.replicate (c w) w)).map f).sum =
      (xs.map (fun w ↦ (c w : ℝ) * f w)).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_range_getD_eq_map_sum {α : Type*} (L : List α) (d : α) (f : α → ℝ) :
    ∑ b ∈ Finset.range L.length, f (L.getD b d) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

private theorem sum_range_mul_blocks (m W : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m * W), g k =
      ∑ b ∈ Finset.range W, ∑ r₀ ∈ Finset.range m, g (b * m + r₀) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    congr 1
    ring

private noncomputable def wordList (r : ℝ) (m Q : ℕ) : List (Fin m → Bool) :=
  (Finset.univ : Finset (Fin m → Bool)).toList.flatMap
    (fun w ↦ List.replicate (wordCount r m Q w) w)

private theorem wordList_length (r : ℝ) (m Q : ℕ) :
    (wordList r m Q).length = ∑ w : Fin m → Bool, wordCount r m Q w := by
  rw [wordList, list_flatMap_replicate_length, Finset.sum_map_toList]

private theorem wordList_map_sum (r : ℝ) (m Q : ℕ) (f : (Fin m → Bool) → ℝ) :
    ((wordList r m Q).map f).sum = ∑ w : Fin m → Bool, (wordCount r m Q w : ℝ) * f w := by
  rw [wordList, list_flatMap_replicate_map_sum, Finset.sum_map_toList]

/-- Period `m * (wordList r m Q).length` of the deterministic concatenated word sequence. -/
noncomputable def wordPeriod (r : ℝ) (m Q : ℕ) : ℕ :=
  m * (wordList r m Q).length

private theorem wordPeriod_def (r : ℝ) (m Q : ℕ) :
    wordPeriod r m Q = m * (wordList r m Q).length := by
  unfold wordPeriod; rfl

/-- Deterministic periodic binary sequence obtained by concatenating `wordCount r m Q w`
copies of each `m`-bit word `w`. -/
noncomputable def wordSeq (r : ℝ) (m Q k : ℕ) : ℝ :=
  let L := wordList r m Q
  let P := m * L.length
  if hm : 0 < m then
    signVal ((L.getD ((k % P) / m) (fun _ ↦ false)) ⟨(k % P) % m, Nat.mod_lt _ hm⟩)
  else 1

/-- For `m ≥ 1`, `wordSeq r m Q` is periodic with period `wordPeriod r m Q`. -/
theorem wordSeq_isPeriodicSeq (r : ℝ) {m : ℕ} (hm : 1 ≤ m) (Q : ℕ) :
    IsPeriodicSeq (wordPeriod r m Q) (wordSeq r m Q) := by
  have hW : 2 ≤ (wordList r m Q).length := by
    rw [wordList_length]
    exact two_le_sum_wordCount r hm Q
  rw [isPeriodicSeq_def]
  refine ⟨by rw [wordPeriod_def]; nlinarith, fun k ↦ ?_⟩
  simp only [wordSeq, wordPeriod_def, Nat.add_mod_right]

/-- Every entry of `wordSeq r m Q` belongs to `{-1, 1}`. -/
theorem wordSeq_eq_one_or_neg_one (r : ℝ) (m Q k : ℕ) :
    wordSeq r m Q k = 1 ∨ wordSeq r m Q k = -1 := by
  simp only [wordSeq]
  split_ifs
  · exact signVal_eq_one_or_neg_one _
  · exact Or.inl rfl

private theorem wordSeq_block_eval (r : ℝ) {m : ℕ} (hm : 1 ≤ m) (Q : ℕ)
    {b r₀ : ℕ} (hb : b < (wordList r m Q).length) (hr₀ : r₀ < m) :
    wordSeq r m Q (b * m + r₀) =
      signVal (((wordList r m Q).getD b (fun _ ↦ false)) ⟨r₀, hr₀⟩) := by
  have hm0 : 0 < m := by omega
  have hltP : b * m + r₀ < m * (wordList r m Q).length := by nlinarith
  have hmodP : (b * m + r₀) % (m * (wordList r m Q).length) = b * m + r₀ :=
    Nat.mod_eq_of_lt hltP
  have hdivm : (b * m + r₀) / m = b := by
    rw [add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hr₀, zero_add]
  have hmodm : (b * m + r₀) % m = r₀ := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
  simp only [wordSeq, hm0, ↓reduceDIte, hmodP, hdivm, hmodm]

/-- Because opposite binary words appear with equal counts, `wordSeq r m Q` has exact zero mean
over one period `wordPeriod r m Q`. -/
theorem wordSeq_zero_mean (r : ℝ) {m : ℕ} (hm : 1 ≤ m) (Q : ℕ) :
    ∑ k ∈ Finset.range (wordPeriod r m Q), wordSeq r m Q k = 0 := by
  rw [wordPeriod_def, sum_range_mul_blocks]
  have hblock : ∀ b ∈ Finset.range (wordList r m Q).length,
      (∑ r₀ ∈ Finset.range m, wordSeq r m Q (b * m + r₀)) =
      ∑ r₀ : Fin m, signVal (((wordList r m Q).getD b (fun _ ↦ false)) r₀) := by
    intro b hb
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    exact wordSeq_block_eval r hm Q (Finset.mem_range.mp hb) r₀.2
  rw [Finset.sum_congr rfl hblock,
    sum_range_getD_eq_map_sum (wordList r m Q) (fun _ ↦ false)
      (fun w ↦ ∑ r₀ : Fin m, signVal (w r₀)),
    wordList_map_sum]
  set S : ℝ := ∑ w : Fin m → Bool, (wordCount r m Q w : ℝ) * ∑ r₀ : Fin m, signVal (w r₀)
  have hsym : ∑ w : Fin m → Bool, (wordCount r m Q (notWord w) : ℝ) *
      ∑ r₀ : Fin m, signVal (notWord w r₀) = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [wordCount_not]
    simp only [notWord, signVal_not, Finset.sum_neg_distrib, mul_neg]
  have hbij : ∑ w : Fin m → Bool, (wordCount r m Q (notWord w) : ℝ) *
      ∑ r₀ : Fin m, signVal (notWord w r₀) = S := by
    refine Finset.sum_bij (fun w _ ↦ notWord w) (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ _ w₂ _ h ↦ by simpa [notWord_involutive] using congrArg notWord h)
      (fun w _ ↦ ⟨notWord w, Finset.mem_univ _, notWord_involutive w⟩)
      (fun _ _ ↦ rfl)
  linarith

/-- Periodic autocorrelation `p⁻¹ ∑_{k=0}^{p-1} q_k q_{k+j}` at lag `j`. -/
noncomputable def perCorr (p : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∑ k ∈ Finset.range p, q k * q (k + j)

theorem perCorr_def (p : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    perCorr p q j = (1 / (p : ℝ)) * ∑ k ∈ Finset.range p, q k * q (k + j) := by
  unfold perCorr; rfl

/-- At lag `0`, any `{-1, 1}`-valued sequence of period `p ≥ 1` has periodic autocorrelation
`perCorr p q 0 = 1`. -/
theorem perCorr_zero {p : ℕ} (hp : 1 ≤ p) {q : ℕ → ℝ}
    (hq : ∀ k : ℕ, q k = 1 ∨ q k = -1) :
    perCorr p q 0 = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ∀ k : ℕ, q k * q k = 1 := by
    intro k
    rcases hq k with h1 | h1 <;> simp [h1]
  simp [perCorr_def, hsq, hp0]

/-- Any `{-1, 1}`-valued sequence of period `p ≥ 1` satisfies `|perCorr p q j| ≤ 1` at every lag
`j`. -/
theorem abs_perCorr_le_one {p : ℕ} (hp : 1 ≤ p) {q : ℕ → ℝ}
    (hq : ∀ k : ℕ, q k = 1 ∨ q k = -1) (j : ℕ) :
    |perCorr p q j| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k : ℕ, |q k * q (k + j)| ≤ 1 := by
    intro k
    rw [abs_mul]
    rcases hq k with h1 | h1 <;> rcases hq (k + j) with h2 | h2 <;> simp [h1, h2]
  rw [perCorr_def, abs_mul, abs_of_pos (one_div_pos.mpr hp_pos), one_div_mul_eq_div,
    div_le_one hp_pos]
  calc
    |∑ k ∈ Finset.range p, q k * q (k + j)| ≤
        ∑ k ∈ Finset.range p, |q k * q (k + j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range p, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (p : ℝ) := by simp

private theorem abs_perCorr_wordSeq_sub_mixCorr {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {m Q j : ℕ} (hjm : j < m) (hQ : (2 : ℝ) ^ m < (Q : ℝ)) :
    |perCorr (wordPeriod r m Q) (wordSeq r m Q) j - mixCorr r j| ≤
      (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) + 2 * (j : ℝ) / (m : ℝ) := by
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set W : ℕ := (wordList r m Q).length
  have hW_ge2 : 2 ≤ W := by
    dsimp [W]
    rw [wordList_length]
    exact two_le_sum_wordCount r hm Q
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < ((m * W : ℕ) : ℝ) := by positivity
  have hmix_abs : |mixCorr r j| ≤ 1 := abs_mixCorr_le_one hr0 hr1 j
  have hq_abs : ∀ k : ℕ, |wordSeq r m Q k| = 1 := by
    intro k
    rcases wordSeq_eq_one_or_neg_one r m Q k with h1 | h1 <;> simp [h1]
  have hsplit_inner : ∀ b ∈ Finset.range W,
      (∑ r₀ ∈ Finset.range m, wordSeq r m Q (b * m + r₀) * wordSeq r m Q (b * m + r₀ + j) -
        (m : ℝ) * mixCorr r j) =
      (∑ r₀ ∈ Finset.range (m - j),
        (wordSeq r m Q (b * m + r₀) * wordSeq r m Q (b * m + r₀ + j) - mixCorr r j)) +
      (∑ t ∈ Finset.range j,
        (wordSeq r m Q (b * m + (m - j + t)) * wordSeq r m Q (b * m + (m - j + t) + j) -
          mixCorr r j)) := by
    intro b _
    have hm_eq : m = (m - j) + j := by omega
    conv_lhs => arg 1; arg 1; rw [hm_eq]
    rw [Finset.sum_range_add]
    have hconst : ((m : ℝ) * mixCorr r j) =
        (∑ _r₀ ∈ Finset.range (m - j), mixCorr r j) + (∑ _t ∈ Finset.range j, mixCorr r j) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hjm.le]
      ring
    rw [hconst, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have hdiff_eq : perCorr (m * W) (wordSeq r m Q) j - mixCorr r j =
      (1 / ((m * W : ℕ) : ℝ)) *
        ∑ b ∈ Finset.range W,
          (∑ r₀ ∈ Finset.range m, wordSeq r m Q (b * m + r₀) * wordSeq r m Q (b * m + r₀ + j) -
            (m : ℝ) * mixCorr r j) := by
    rw [perCorr_def, sum_range_mul_blocks]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul]
    field_simp [hm_pos.ne', hW_pos.ne']
  rw [wordPeriod_def, hdiff_eq, Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  have hint_sum :
      (1 / ((m * W : ℕ) : ℝ)) *
        ∑ b ∈ Finset.range W, ∑ r₀ ∈ Finset.range (m - j),
          (wordSeq r m Q (b * m + r₀) * wordSeq r m Q (b * m + r₀ + j) - mixCorr r j) =
      (1 / (m : ℝ)) * ∑ r₀ ∈ (Finset.range (m - j)).attach,
        (∑ w : Fin m → Bool,
          ((wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w) *
            (signVal (w ⟨r₀.1, by have := Finset.mem_range.mp r₀.2; omega⟩) *
              signVal (w ⟨r₀.1 + j, by have := Finset.mem_range.mp r₀.2; omega⟩))) := by
    rw [Finset.sum_comm, ← Finset.sum_attach (Finset.range (m - j))]
    have hrow : ∀ r₀ ∈ (Finset.range (m - j)).attach,
        (1 / (W : ℝ)) * ∑ b ∈ Finset.range W,
          (wordSeq r m Q (b * m + r₀.1) * wordSeq r m Q (b * m + r₀.1 + j) - mixCorr r j) =
        ∑ w : Fin m → Bool,
          ((wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w) *
            (signVal (w ⟨r₀.1, by have := Finset.mem_range.mp r₀.2; omega⟩) *
              signVal (w ⟨r₀.1 + j, by have := Finset.mem_range.mp r₀.2; omega⟩)) := by
      intro r₀ _
      have hr₀_lt : r₀.1 < m - j := Finset.mem_range.mp r₀.2
      have hterm_b : ∀ b ∈ Finset.range W,
          wordSeq r m Q (b * m + r₀.1) * wordSeq r m Q (b * m + r₀.1 + j) =
          signVal (((wordList r m Q).getD b (fun _ ↦ false)) ⟨r₀.1, by omega⟩) *
            signVal (((wordList r m Q).getD b (fun _ ↦ false)) ⟨r₀.1 + j, by omega⟩) := by
        intro b hb
        have hb' : b < (wordList r m Q).length := Finset.mem_range.mp hb
        rw [wordSeq_block_eval r hm Q hb' (by omega), add_assoc,
          wordSeq_block_eval r hm Q hb' (by omega)]
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hterm_b]
      have hsum_w : ∑ b ∈ Finset.range W,
          signVal (((wordList r m Q).getD b (fun _ ↦ false)) ⟨r₀.1, by omega⟩) *
            signVal (((wordList r m Q).getD b (fun _ ↦ false)) ⟨r₀.1 + j, by omega⟩) =
          ∑ w : Fin m → Bool, (wordCount r m Q w : ℝ) *
            (signVal (w ⟨r₀.1, by omega⟩) * signVal (w ⟨r₀.1 + j, by omega⟩)) := by
        dsimp [W]
        rw [sum_range_getD_eq_map_sum (wordList r m Q) (fun _ ↦ false)
          (fun w ↦ signVal (w ⟨r₀.1, by omega⟩) * signVal (w ⟨r₀.1 + j, by omega⟩)),
          wordList_map_sum]
      rw [hsum_w, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← sum_mixWordProb_corr hr0 hr1 (show r₀.1 + j < m by omega)]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (fun a b : ℝ ↦ a - b) (Finset.sum_congr rfl fun w _ ↦ ?_)
        (Finset.sum_congr rfl fun w _ ↦ ?_)
      · field_simp [hW_pos.ne']
      · field_simp [hW_pos.ne']
    rw [Nat.cast_mul, one_div_mul_eq_div, div_mul_eq_div_div, Finset.mul_sum,
      Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun r₀ hr₀ ↦ ?_
    rw [← hrow r₀ hr₀]
    ring
  have hint_bound :
      |(1 / ((m * W : ℕ) : ℝ)) *
        ∑ b ∈ Finset.range W, ∑ r₀ ∈ Finset.range (m - j),
          (wordSeq r m Q (b * m + r₀) * wordSeq r m Q (b * m + r₀ + j) - mixCorr r j)| ≤
      (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := by
    rw [hint_sum, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    have hrow_abs : ∀ r₀ ∈ (Finset.range (m - j)).attach,
        |∑ w : Fin m → Bool,
          ((wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w) *
            (signVal (w ⟨r₀.1, by have := Finset.mem_range.mp r₀.2; omega⟩) *
              signVal (w ⟨r₀.1 + j, by have := Finset.mem_range.mp r₀.2; omega⟩))| ≤
        (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := by
      intro r₀ _
      calc
        _ ≤ ∑ w : Fin m → Bool,
              |((wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w) *
                (signVal (w ⟨r₀.1, by have := Finset.mem_range.mp r₀.2; omega⟩) *
                  signVal (w ⟨r₀.1 + j, by have := Finset.mem_range.mp r₀.2; omega⟩))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w : Fin m → Bool,
              |(wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w| := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [abs_mul, abs_mul, abs_signVal, abs_signVal, mul_one, mul_one]
        _ ≤ (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := by
          have hW_eq : (W : ℝ) = ((∑ u : Fin m → Bool, wordCount r m Q u : ℕ) : ℝ) := by
            dsimp [W]
            rw [wordList_length]
          rw [hW_eq]
          exact sum_abs_wordCount_div_sub_mixWordProb hr0 hr1 hQ
    have hmj_le : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    calc
      1 / (m : ℝ) * |∑ r₀ ∈ (Finset.range (m - j)).attach, _| ≤
          1 / (m : ℝ) * ∑ r₀ ∈ (Finset.range (m - j)).attach,
            |∑ w : Fin m → Bool,
              ((wordCount r m Q w : ℝ) / (W : ℝ) - mixWordProb r m w) *
                (signVal (w ⟨r₀.1, by have := Finset.mem_range.mp r₀.2; omega⟩) *
                  signVal (w ⟨r₀.1 + j, by have := Finset.mem_range.mp r₀.2; omega⟩))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ 1 / (m : ℝ) * ∑ _r₀ ∈ (Finset.range (m - j)).attach,
            ((4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow_abs) (by positivity)
      _ = (((m - j : ℕ) : ℝ) / (m : ℝ)) * ((4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m)) := by
        simp only [Finset.sum_const, Finset.card_attach, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ 1 * ((4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_right ((div_le_one hm_pos).mpr hmj_le) (by positivity)
      _ = (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) := one_mul _
  have hbnd_bound :
      |(1 / ((m * W : ℕ) : ℝ)) *
        ∑ b ∈ Finset.range W, ∑ t ∈ Finset.range j,
          (wordSeq r m Q (b * m + (m - j + t)) * wordSeq r m Q (b * m + (m - j + t) + j) -
            mixCorr r j)| ≤
      2 * (j : ℝ) / (m : ℝ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hP_pos)]
    have hterm_le2 : ∀ (b t : ℕ),
        |wordSeq r m Q (b * m + (m - j + t)) * wordSeq r m Q (b * m + (m - j + t) + j) -
          mixCorr r j| ≤ 2 := by
      intro b t
      calc
        _ ≤ |wordSeq r m Q (b * m + (m - j + t)) * wordSeq r m Q (b * m + (m - j + t) + j)| +
              |mixCorr r j| := abs_sub _ _
        _ = 1 + |mixCorr r j| := by rw [abs_mul, hq_abs, hq_abs, one_mul]
        _ ≤ 2 := by linarith
    calc
      1 / ((m * W : ℕ) : ℝ) * |∑ b ∈ Finset.range W, ∑ t ∈ Finset.range j, _| ≤
          1 / ((m * W : ℕ) : ℝ) * ∑ b ∈ Finset.range W, ∑ t ∈ Finset.range j,
            |wordSeq r m Q (b * m + (m - j + t)) * wordSeq r m Q (b * m + (m - j + t) + j) -
              mixCorr r j| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 / ((m * W : ℕ) : ℝ) * ∑ _b ∈ Finset.range W, ∑ _t ∈ Finset.range j, (2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun t _ ↦ hterm_le2 b t
      _ = 2 * (j : ℝ) / (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
        field_simp [hm_pos.ne', hW_pos.ne']
  calc
    |(1 / ((m * W : ℕ) : ℝ)) * (_ + _)| =
        |(1 / ((m * W : ℕ) : ℝ)) * _ + (1 / ((m * W : ℕ) : ℝ)) * _| := by rw [mul_add]
    _ ≤ |(1 / ((m * W : ℕ) : ℝ)) * _| + |(1 / ((m * W : ℕ) : ℝ)) * _| := abs_add_le _ _
    _ ≤ (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) + 2 * (j : ℝ) / (m : ℝ) :=
      add_le_add hint_bound hbnd_bound

/-- Uniform finite-lag approximation of `mixCorr r j` by zero-mean `{-1, 1}`-valued
periodic sequences. -/
theorem exists_wordSeq_corr_approx {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (m₀ : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ (m Q : ℕ), 1 ≤ m ∧ m₀ < m ∧ (2 : ℝ) ^ m < (Q : ℝ) ∧
      ∀ j ∈ Finset.Icc 1 m₀,
        |perCorr (wordPeriod r m Q) (wordSeq r m Q) j - mixCorr r j| ≤ eps := by
  let m : ℕ := max (m₀ + 1) (Nat.ceil (4 * (m₀ : ℝ) / eps) + 1)
  have hm1 : 1 ≤ m := le_trans (by omega : 1 ≤ m₀ + 1) (le_max_left _ _)
  have hmm₀ : m₀ < m := lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_left _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge_ceil : 4 * (m₀ : ℝ) / eps < (m : ℝ) := by
    have h1 : ((Nat.ceil (4 * (m₀ : ℝ) / eps) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h1
    linarith [Nat.le_ceil (4 * (m₀ : ℝ) / eps)]
  let Q : ℕ := 2 ^ m + Nat.ceil (2 * (4 : ℝ) ^ m / eps) + 1
  have hQ_gt : (2 : ℝ) ^ m < (Q : ℝ) := by
    have h1 : (2 : ℝ) ^ m + (Nat.ceil (2 * (4 : ℝ) ^ m / eps) : ℝ) + 1 = (Q : ℝ) := by
      simp [Q]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * (4 : ℝ) ^ m / eps))]
  have hQ_sub : 2 * (4 : ℝ) ^ m / eps < (Q : ℝ) - (2 : ℝ) ^ m := by
    have h1 : (2 : ℝ) ^ m + (Nat.ceil (2 * (4 : ℝ) ^ m / eps) : ℝ) + 1 = (Q : ℝ) := by
      simp [Q]
    linarith [Nat.le_ceil (2 * (4 : ℝ) ^ m / eps)]
  refine ⟨m, Q, hm1, hmm₀, hQ_gt, fun j hj ↦ ?_⟩
  have hj_le : j ≤ m₀ := (Finset.mem_Icc.mp hj).2
  have hterm1 : (4 : ℝ) ^ m / ((Q : ℝ) - (2 : ℝ) ^ m) ≤ eps / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h4m : 0 ≤ (4 : ℝ) ^ m := by positivity
    have hmul := (div_lt_iff₀ heps).mp hQ_sub
    linarith
  have hterm2 : 2 * (j : ℝ) / (m : ℝ) ≤ eps / 2 := by
    rw [div_le_iff₀ hm_pos]
    have hj_real : (j : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr hj_le
    have hmul := (div_lt_iff₀ heps).mp hm_ge_ceil
    nlinarith
  exact le_trans (abs_perCorr_wordSeq_sub_mixCorr hr0 hr1 (by omega) hQ_gt) (by linarith)

end Papers.arxiv_2609_39895
