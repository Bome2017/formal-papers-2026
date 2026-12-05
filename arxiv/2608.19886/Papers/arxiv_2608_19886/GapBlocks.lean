module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.ReturnMap

/-!
# Target Gap Spectra and Consecutive Gap Blocks

Target gap spectra `\Gamma_1, \dots, \Gamma_4`, consecutive gap blocks `\mathbf b_A, \mathbf b_B,
\mathbf b_C`, and the lower spectral inclusions `\Gamma_\ell \subseteq D_\ell \cap U_\ell` for
`1 ≤ \ell ≤ 4` (`lem:gap-blocks`) from Section 3 of Yaping Mao and Qinghong Zhao, *Gap spectra and
densities of slow Fibonacci walks* (`Manuscript.tex`,
`arXiv:2608.19886`).

## Main declarations

* **Target spectra**: `Gamma1`, `Gamma2`, `Gamma3`, `Gamma4` and their `_def`/`mem_*_iff` lemmas.
* **Consecutive gap blocks (`lem:gap-blocks`)**: `blockA`, `blockB`, `blockC`,
  `OccursAsConsecutiveGaps`, `occursAsConsecutiveGaps_iff`,
  `occursAsConsecutiveGaps_downSet_iff`, `occursAsConsecutiveGaps_upSet_iff`,
  `blockA_occurs_down_up`, `blockB_occurs_down_up`, `blockC_occurs_down_up`.
* **Lower inclusions**: `gamma1_subset_inter`, `gamma2_subset_inter`, `gamma3_subset_inter`,
  `gamma4_subset_inter`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 3, `\Gamma_1, \dots, \Gamma_4`: `Gamma1`, `Gamma2`, `Gamma3`, `Gamma4`.
  * Section 3, Lemma `\label{lem:gap-blocks}`: `blockA`, `blockB`, `blockC`,
    `OccursAsConsecutiveGaps`, `blockA_occurs_down_up`, `blockB_occurs_down_up`,
    `blockC_occurs_down_up`, `gamma1_subset_inter`, `gamma2_subset_inter`, `gamma3_subset_inter`,
    `gamma4_subset_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Set
open scoped goldenRatio

/-! ### Target spectra `\Gamma_1, \dots, \Gamma_4` and gap blocks (`lem:gap-blocks`) -/
section GapBlocks

/-- Target 1st gap spectrum `\Gamma_1 = {1, 2, 3, 5}`. -/
def Gamma1 : Set ℕ := {1, 2, 3, 5}
theorem Gamma1_def : Gamma1 = {1, 2, 3, 5} := by rfl
@[simp] theorem mem_Gamma1_iff {m : ℕ} : m ∈ Gamma1 ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 := by rfl

/-- Target 2nd gap spectrum `\Gamma_2 = {2, 3, 4, 5, 6, 8, 10}`. -/
def Gamma2 : Set ℕ := {2, 3, 4, 5, 6, 8, 10}
theorem Gamma2_def : Gamma2 = {2, 3, 4, 5, 6, 8, 10} := by rfl
@[simp] theorem mem_Gamma2_iff {m : ℕ} :
    m ∈ Gamma2 ↔ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10 := by rfl

/-- Target 3rd gap spectrum `\Gamma_3 = {3, 4, 5, 6, 7, 8, 10, 11, 13}`. -/
def Gamma3 : Set ℕ := {3, 4, 5, 6, 7, 8, 10, 11, 13}
theorem Gamma3_def : Gamma3 = {3, 4, 5, 6, 7, 8, 10, 11, 13} := by rfl
@[simp] theorem mem_Gamma3_iff {m : ℕ} :
    m ∈ Gamma3 ↔ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 11 ∨ m = 13 := by
  rfl

/-- Target 4th gap spectrum `\Gamma_4 = {5, 6, 7, 8, 10, 11, 13, 16, 18}`. -/
def Gamma4 : Set ℕ := {5, 6, 7, 8, 10, 11, 13, 16, 18}
theorem Gamma4_def : Gamma4 = {5, 6, 7, 8, 10, 11, 13, 16, 18} := by rfl
@[simp] theorem mem_Gamma4_iff {m : ℕ} :
    m ∈ Gamma4 ↔ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 11 ∨ m = 13 ∨ m = 16 ∨ m = 18 := by
  rfl

/-- Consecutive gap block `\mathbf b_A = (1, 1, 1, 2, 1, 2, 2)`. -/
def blockA : List ℕ := [1, 1, 1, 2, 1, 2, 2]
theorem blockA_def : blockA = [1, 1, 1, 2, 1, 2, 2] := by rfl

/-- Consecutive gap block `\mathbf b_B = (1, 2, 3, 2, 3, 3)`. -/
def blockB : List ℕ := [1, 2, 3, 2, 3, 3]
theorem blockB_def : blockB = [1, 2, 3, 2, 3, 3] := by rfl

/-- Consecutive gap block `\mathbf b_C = (2, 3, 5, 3, 5, 5)`. -/
def blockC : List ℕ := [2, 3, 5, 3, 5, 5]
theorem blockC_def : blockC = [2, 3, 5, 3, 5, 5] := by rfl

/-- Predicate expressing that `b` occurs as a block of consecutive 1st gaps of `E ⊆ ℕ`. -/
def OccursAsConsecutiveGaps (E : Set ℕ) (b : List ℕ) : Prop :=
  ∃ k : ℕ, ∀ (i : ℕ) (hi : i < b.length),
    Nat.nth (· ∈ E) (k + i + 1) - Nat.nth (· ∈ E) (k + i) = b[i]

theorem occursAsConsecutiveGaps_iff (E : Set ℕ) (b : List ℕ) :
    OccursAsConsecutiveGaps E b ↔
      ∃ k : ℕ, ∀ (i : ℕ) (hi : i < b.length),
        Nat.nth (· ∈ E) (k + i + 1) - Nat.nth (· ∈ E) (k + i) = b[i] := by rfl

private lemma occurs_seq_iff {E : Set ℕ} {seq : ℕ → ℕ}
    (hseq : ∀ {k : ℕ}, 1 ≤ k → seq k = Nat.nth (· ∈ E) (k - 1)) (b : List ℕ) :
    OccursAsConsecutiveGaps E b ↔
      ∃ k ≥ 1, ∀ (i : ℕ) (hi : i < b.length), seq (k + i + 1) - seq (k + i) = b[i] := by
  rw [occursAsConsecutiveGaps_iff]; constructor
  · rintro ⟨k, hk⟩; refine ⟨k + 1, by omega, fun i hi ↦ ?_⟩
    rw [hseq (by omega), hseq (by omega)]; simpa [Nat.add_right_comm] using hk i hi
  · rintro ⟨k, hk1, hk⟩; refine ⟨k - 1, fun i hi ↦ ?_⟩
    have h := hk i hi; rw [hseq (by omega), hseq (by omega)] at h
    rwa [show k + i + 1 - 1 = k - 1 + i + 1 by omega, show k + i - 1 = k - 1 + i by omega] at h

/-- Characterization of `OccursAsConsecutiveGaps downSet b` via `downSeq`. -/
theorem occursAsConsecutiveGaps_downSet_iff (b : List ℕ) :
    OccursAsConsecutiveGaps downSet b ↔
      ∃ k ≥ 1, ∀ (i : ℕ) (hi : i < b.length), downSeq (k + i + 1) - downSeq (k + i) = b[i] :=
  occurs_seq_iff (fun hk ↦ downSeq_eq_nth hk) b

/-- Characterization of `OccursAsConsecutiveGaps upSet b` via `upSeq`. -/
theorem occursAsConsecutiveGaps_upSet_iff (b : List ℕ) :
    OccursAsConsecutiveGaps upSet b ↔
      ∃ k ≥ 1, ∀ (i : ℕ) (hi : i < b.length), upSeq (k + i + 1) - upSeq (k + i) = b[i] :=
  occurs_seq_iff (fun hk ↦ upSeq_eq_nth hk) b

private def partialSum (b : List ℕ) (i : ℕ) : ℕ := (b.take i).sum

private lemma partialSum_zero (b : List ℕ) : partialSum b 0 = 0 := by simp [partialSum]

private lemma partialSum_succ {b : List ℕ} {i : ℕ} (hi : i < b.length) :
    partialSum b (i + 1) = partialSum b i + b[i] := by
  rw [partialSum, partialSum, List.take_succ_eq_append_getElem hi, List.sum_append,
    List.sum_singleton]

private lemma partialSum_length (b : List ℕ) : partialSum b b.length = b.sum := by
  simp [partialSum]

private lemma partialSum_lt_of_lt {b : List ℕ} (hpos : ∀ i (hi : i < b.length), 0 < b[i])
    {i j : ℕ} (hj : j ≤ b.length) (hij : i < j) : partialSum b i < partialSum b j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => rw [partialSum_succ (by omega)]; have := hpos i (by omega); omega
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega, partialSum_succ (by omega)]
    have := hpos (i + d + 1) (by omega); omega

private lemma partialSum_le_of_le {b : List ℕ} (hpos : ∀ i (hi : i < b.length), 0 < b[i])
    {i j : ℕ} (hj : j ≤ b.length) (hij : i ≤ j) : partialSum b i ≤ partialSum b j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (partialSum_lt_of_lt hpos hj hlt).le

private lemma occurs_of_partialSum_pattern {E : Set ℕ} (hE : E.Infinite) {b : List ℕ}
    (hpos : ∀ i (hi : i < b.length), 0 < b[i]) {n : ℕ}
    (hpat : ∀ j ≤ b.sum, n + j ∈ E ↔ ∃ m ≤ b.length, j = partialSum b m) :
    OccursAsConsecutiveGaps E b := by
  have hnE : n ∈ E := by
    simpa using (hpat 0 (Nat.zero_le _)).mpr ⟨0, Nat.zero_le _, (partialSum_zero b).symm⟩
  have hr : Set.range (Nat.nth (· ∈ E)) = E := Nat.range_nth_of_infinite hE
  obtain ⟨k, hk⟩ := hr.symm ▸ hnE
  have hnth_mono : StrictMono (Nat.nth (· ∈ E)) := Nat.nth_strictMono hE
  have hnth_eq : ∀ i ≤ b.length, Nat.nth (· ∈ E) (k + i) = n + partialSum b i := by
    intro i hi
    induction i with
    | zero => simpa [partialSum_zero] using hk
    | succ i ih =>
      have hprev := ih (by omega)
      have hps_le : partialSum b (i + 1) ≤ b.sum :=
        partialSum_length b ▸ partialSum_le_of_le hpos le_rfl hi
      obtain ⟨k', hk'⟩ := hr.symm ▸ (hpat _ hps_le).mpr ⟨i + 1, hi, rfl⟩
      have hlt_ps := partialSum_lt_of_lt hpos hi (Nat.lt_succ_self i)
      have hk_lt : k + i < k' := hnth_mono.lt_iff_lt.mp (by rw [hprev, hk']; omega)
      have h1 : n + partialSum b i < Nat.nth (· ∈ E) (k + i + 1) := by
        rw [← hprev]; exact hnth_mono (by omega)
      have h2 : Nat.nth (· ∈ E) (k + i + 1) ≤ n + partialSum b (i + 1) := by
        rw [← hk']; exact hnth_mono.monotone (by omega)
      set j : ℕ := Nat.nth (· ∈ E) (k + i + 1) - n
      have hj_E : n + j ∈ E := (show n + j = Nat.nth (· ∈ E) (k + i + 1) by omega) ▸
        Nat.nth_mem_of_infinite hE (k + i + 1)
      obtain ⟨m, hm_le, hm_eq⟩ := (hpat j (by omega)).mp hj_E
      have hm_gt : i < m := by_contra fun hle ↦ by
        have := partialSum_le_of_le hpos (by omega) (le_of_not_gt hle); omega
      have hm_le' : m ≤ i + 1 := by_contra fun hgt ↦ by
        have := partialSum_lt_of_lt hpos hm_le (lt_of_not_ge hgt); omega
      rw [show m = i + 1 by omega] at hm_eq
      rw [show k + (i + 1) = k + i + 1 by omega]; omega
  refine ⟨k, fun i hi ↦ ?_⟩
  rw [show k + i + 1 = k + (i + 1) by omega, hnth_eq (i + 1) (by omega), hnth_eq i (by omega),
    partialSum_succ hi]; omega

private lemma fract_rat_avoid {p q : ℚ} (hp0 : 0 < (p : ℝ)) (hpq : (p : ℝ) < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (N : ℕ) :
    ∀ j ≤ N, Int.fract ((p : ℝ) + (j : ℝ) * φ⁻¹) ≠ 0 ∧
      Int.fract ((p : ℝ) + (j : ℝ) * φ⁻¹) ≠ (q : ℝ) := by
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr ⟨hp0.le, hpq.trans hq1⟩]
    exact ⟨hp0.ne', hpq.ne⟩
  · have hirr : Irrational (Int.fract ((p : ℝ) + (j : ℝ) * φ⁻¹)) := by
      rintro ⟨r, hr⟩; apply Real.goldenRatio_irrational
      have hfl : (p : ℝ) + (j : ℝ) * φ⁻¹ = (⌊(p : ℝ) + (j : ℝ) * φ⁻¹⌋ : ℝ) + (r : ℝ) := by
        rw [hr, Int.fract]; ring
      have hinv : φ⁻¹ = (((⌊(p : ℝ) + (j : ℝ) * φ⁻¹⌋ : ℚ) + r - p) / j : ℚ) := by
        push_cast; rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith
      refine ⟨(((⌊(p : ℝ) + (j : ℝ) * φ⁻¹⌋ : ℚ) + r - p) / j)⁻¹, ?_⟩
      rw [Rat.cast_inv, ← hinv, inv_inv]
    exact ⟨fun h ↦ hirr ⟨0, by simpa using h.symm⟩, fun h ↦ hirr ⟨q, h.symm⟩⟩

private lemma occurs_of_return_chain {p q : ℚ} {b : List ℕ}
    (hθ1 : alphaConst < (q : ℝ)) (hθ2 : (q : ℝ) < betaConst)
    (hz0 : 0 < (p : ℝ)) (hzθ : (p : ℝ) < (q : ℝ))
    (hpos : ∀ i (hi : i < b.length), 0 < b[i])
    (hchain : ∀ i (hi : i < b.length),
      firstReturnTime (q : ℝ) (rotPhi^[partialSum b i] (p : ℝ)) = b[i]) :
    OccursAsConsecutiveGaps downSet b ∧ OccursAsConsecutiveGaps upSet b := by
  have hθ1' : (q : ℝ) < 1 := hθ2.trans betaConst_lt_one
  have hz1 : (p : ℝ) < 1 := hzθ.trans hθ1'
  have hind : ∀ i ≤ b.length,
      (0 ≤ rotPhi^[partialSum b i] (p : ℝ) ∧ rotPhi^[partialSum b i] (p : ℝ) < (q : ℝ)) ∧
        ∀ j ≤ partialSum b i, rotPhi^[j] (p : ℝ) < (q : ℝ) ↔ ∃ m ≤ i, j = partialSum b m := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨by simp only [partialSum_zero, Function.iterate_zero_apply]; exact ⟨hz0.le, hzθ⟩,
        fun j hj ↦ ?_⟩
      rw [partialSum_zero] at hj; have hj0 : j = 0 := by omega
      subst hj0; simp only [partialSum_zero, Function.iterate_zero_apply, Nat.le_zero,
        exists_eq_left]; exact ⟨fun _ ↦ trivial, fun _ ↦ hzθ⟩
    | succ i ih =>
      have hi' : i < b.length := by omega
      obtain ⟨⟨hx0, hxθ⟩, hprev⟩ := ih (by omega)
      have hspec := firstReturnTime_spec hθ1 hθ2 hx0 hxθ; rw [hchain i hi'] at hspec
      have hcomp : ∀ d : ℕ, rotPhi^[d] (rotPhi^[partialSum b i] (p : ℝ)) =
          rotPhi^[partialSum b i + d] (p : ℝ) := fun d ↦ by
        rw [← Function.iterate_add_apply, add_comm]
      have hnext_lt : rotPhi^[partialSum b (i + 1)] (p : ℝ) < (q : ℝ) := by
        rw [partialSum_succ hi', ← hcomp]; exact hspec.2.1
      have hnext_nn : 0 ≤ rotPhi^[partialSum b (i + 1)] (p : ℝ) := by
        rw [rotPhi_iterate hz0.le hz1]; exact Int.fract_nonneg _
      refine ⟨⟨hnext_nn, hnext_lt⟩, fun j hj ↦ ?_⟩
      rw [partialSum_succ hi'] at hj
      rcases le_or_gt j (partialSum b i) with hjle | hjgt
      · rw [hprev j hjle]; constructor
        · rintro ⟨m, hm, rfl⟩; exact ⟨m, by omega, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          refine ⟨m, by_contra fun hgt ↦ ?_, rfl⟩
          rw [show m = i + 1 by omega, partialSum_succ hi'] at hjle; have := hpos i hi'; omega
      · rcases eq_or_lt_of_le hj with rfl | hjlt
        · rw [← partialSum_succ hi']; exact ⟨fun _ ↦ ⟨i + 1, le_rfl, rfl⟩, fun _ ↦ hnext_lt⟩
        · have hge := hspec.2.2 (j - partialSum b i) (by omega) (by omega)
          rw [hcomp, show partialSum b i + (j - partialSum b i) = j by omega] at hge
          refine ⟨fun hlt ↦ absurd hlt (not_lt.mpr hge), ?_⟩
          rintro ⟨m, hm, rfl⟩
          rcases lt_or_eq_of_le hm with hmlt | rfl
          · have := partialSum_le_of_le hpos (by omega) (show m ≤ i by omega); omega
          · rw [partialSum_succ hi'] at hjlt; omega
  have hpat := (hind b.length le_rfl).2; rw [partialSum_length] at hpat
  obtain ⟨nD, nU, _, _, hD, hU⟩ :=
    exists_finite_realization hθ1 hθ2 hz0 hzθ (fract_rat_avoid hz0 hzθ hθ1' b.sum) 0
  have hpat_fr : ∀ j ≤ b.sum,
      Int.fract ((p : ℝ) + (j : ℝ) * φ⁻¹) < (q : ℝ) ↔ ∃ m ≤ b.length, j = partialSum b m :=
    fun j hj ↦ by rw [← rotPhi_iterate hz0.le hz1 j]; exact hpat j hj
  exact ⟨occurs_of_partialSum_pattern downSet_infinite hpos
      fun j hj ↦ (hD j hj).trans (hpat_fr j hj),
    occurs_of_partialSum_pattern upSet_infinite hpos
      fun j hj ↦ (hU j hj).trans (hpat_fr j hj)⟩

private lemma sqrt5_bounds : (223606 / 100000 : ℝ) < √5 ∧ √5 < (223607 / 100000 : ℝ) :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma golden_sqrt5_table :
    φ⁻¹ = (√5 - 1) / 2 ∧ φ⁻¹ ^ 2 = (3 - √5) / 2 ∧ φ⁻¹ ^ 3 = √5 - 2 ∧
      φ⁻¹ ^ 4 = (7 - 3 * √5) / 2 ∧ φ⁻¹ ^ 5 = (5 * √5 - 11) / 2 ∧
      alphaConst = (5 - √5) / 10 ∧ betaConst = (5 + √5) / 10 := by
  have h1 : φ⁻¹ = (√5 - 1) / 2 := by
    have := goldenRatio_eq_one_add_inv; rw [Real.goldenRatio] at this; linarith
  have h2 : φ⁻¹ ^ 2 = (3 - √5) / 2 := by linarith [inv_goldenRatio_sq]
  have h3 : φ⁻¹ ^ 3 = √5 - 2 := by linarith [two_mul_inv_goldenRatio]
  have h4 : φ⁻¹ ^ 4 = (7 - 3 * √5) / 2 := by linarith [three_mul_inv_goldenRatio]
  have h5 : φ⁻¹ ^ 5 = (5 * √5 - 11) / 2 := by linarith [five_mul_inv_goldenRatio]
  have hsq : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hα : alphaConst = (5 - √5) / 10 := by
    rw [alphaConst_def, h1, div_eq_div_iff (by positivity) (by norm_num)]; linarith
  have hβ : betaConst = (5 + √5) / 10 := by
    rw [betaConst_def, Real.goldenRatio, div_eq_div_iff (by positivity) (by norm_num)]; linarith
  exact ⟨h1, h2, h3, h4, h5, hα, hβ⟩

/-- Block `\mathbf b_A = (1, 1, 1, 2, 1, 2, 2)` occurs among consecutive gaps of `D` and `U`. -/
theorem blockA_occurs_down_up :
    OccursAsConsecutiveGaps downSet blockA ∧ OccursAsConsecutiveGaps upSet blockA := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt5_bounds
  obtain ⟨h1, h2, h3, h4, h5, hα, hβ⟩ := golden_sqrt5_table
  have hθ1 : φ⁻¹ < (2 / 3 : ℝ) := by linarith
  have hθ2 : (2 / 3 : ℝ) < betaConst := by linarith
  refine occurs_of_return_chain (p := 2 / 5) (q := 2 / 3) (by push_cast; linarith)
    (by push_cast; exact hθ2) (by push_cast; norm_num) (by push_cast; norm_num)
    (fun i hi ↦ by
      simp only [blockA_def, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [blockA_def]) ?_
  have hx0 : rotPhi^[0] (2 / 5 : ℝ) = 2 / 5 := rfl
  have hx1 : rotPhi^[1] (2 / 5 : ℝ) = 2 / 5 - φ⁻¹ ^ 2 :=
    rotPhi_one_of_ge (by linarith) (by norm_num)
  have hx2 : rotPhi^[2] (2 / 5 : ℝ) = 2 / 5 + φ⁻¹ ^ 3 :=
    rotPhi_two (by norm_num) (by linarith)
  have hx3 : rotPhi^[3] (2 / 5 : ℝ) = 2 / 5 - φ⁻¹ ^ 4 :=
    rotPhi_three_of_ge (by linarith) (by norm_num)
  have hx5 : rotPhi^[5] (2 / 5 : ℝ) = 2 / 5 + φ⁻¹ ^ 5 := by
    rw [rotPhi_iterate_of_pos (by decide), Nat.cast_ofNat, five_mul_inv_goldenRatio]
    have h := fract_eq_sub_int (x := (2 / 5 : ℝ) + (3 + φ⁻¹ ^ 5)) (k := 3)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h; linarith
  have hx6 : rotPhi^[6] (2 / 5 : ℝ) = 2 / 5 + φ⁻¹ ^ 5 - φ⁻¹ ^ 2 := by
    rw [show (6 : ℕ) = 1 + 5 from rfl, Function.iterate_add_apply, hx5,
      rotPhi_one_of_ge (by linarith) (by linarith)]
  have hx8 : rotPhi^[8] (2 / 5 : ℝ) = 2 / 5 + φ⁻¹ ^ 5 - φ⁻¹ ^ 2 + φ⁻¹ ^ 3 := by
    rw [show (8 : ℕ) = 2 + 6 from rfl, Function.iterate_add_apply, hx6,
      rotPhi_two (by linarith) (by linarith)]
  intro i hi
  simp only [blockA_def, List.length_cons, List.length_nil] at hi
  interval_cases i <;> (
    simp only [partialSum, blockA_def, List.take_succ_cons, List.take_zero, List.sum_cons,
      List.sum_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
      Rat.cast_div, Rat.cast_ofNat]
    first | rw [hx0] | rw [hx1] | rw [hx2] | rw [hx3] | rw [hx5] | rw [hx6] | rw [hx8]
    rw [firstReturnTime_case3 hθ1 hθ2 (by linarith) (by linarith)]
    split_ifs with hc <;>
      first | rfl | (exfalso; rcases hc with hc | hc <;> linarith) |
        (exfalso; push Not at hc; linarith))

/-- Block `\mathbf b_B = (1, 2, 3, 2, 3, 3)` occurs among consecutive gaps of `D` and `U`. -/
theorem blockB_occurs_down_up :
    OccursAsConsecutiveGaps downSet blockB ∧ OccursAsConsecutiveGaps upSet blockB := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt5_bounds
  obtain ⟨h1, h2, h3, h4, h5, hα, hβ⟩ := golden_sqrt5_table
  have hθ1 : φ⁻¹ ^ 2 < (3 / 7 : ℝ) := by linarith
  have hθ2 : (3 / 7 : ℝ) ≤ φ⁻¹ := by linarith
  refine occurs_of_return_chain (p := 2 / 5) (q := 3 / 7) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; norm_num) (by push_cast; norm_num)
    (fun i hi ↦ by
      simp only [blockB_def, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [blockB_def]) ?_
  have hx0 : rotPhi^[0] (2 / 5 : ℝ) = 2 / 5 := rfl
  have hx1 : rotPhi^[1] (2 / 5 : ℝ) = 2 / 5 - φ⁻¹ ^ 2 :=
    rotPhi_one_of_ge (by linarith) (by norm_num)
  have hx3 : rotPhi^[3] (2 / 5 : ℝ) = 2 / 5 - φ⁻¹ ^ 4 :=
    rotPhi_three_of_ge (by linarith) (by norm_num)
  have hx6 : rotPhi^[6] (2 / 5 : ℝ) = 2 / 5 - 2 * φ⁻¹ ^ 4 := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, Function.iterate_add_apply, hx3,
      rotPhi_three_of_ge (by linarith) (by linarith)]; ring
  have hx8 : rotPhi^[8] (2 / 5 : ℝ) = 2 / 5 - 2 * φ⁻¹ ^ 4 + φ⁻¹ ^ 3 := by
    rw [show (8 : ℕ) = 2 + 6 from rfl, Function.iterate_add_apply, hx6,
      rotPhi_two (by linarith) (by linarith)]
  have hx11 : rotPhi^[11] (2 / 5 : ℝ) = 2 / 5 - 3 * φ⁻¹ ^ 4 + φ⁻¹ ^ 3 := by
    rw [show (11 : ℕ) = 3 + 8 from rfl, Function.iterate_add_apply, hx8,
      rotPhi_three_of_ge (by linarith) (by linarith)]; ring
  intro i hi
  simp only [blockB_def, List.length_cons, List.length_nil] at hi
  interval_cases i <;> (
    simp only [partialSum, blockB_def, List.take_succ_cons, List.take_zero, List.sum_cons,
      List.sum_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
      Rat.cast_div, Rat.cast_ofNat]
    first | rw [hx0] | rw [hx1] | rw [hx3] | rw [hx6] | rw [hx8] | rw [hx11]
    rw [firstReturnTime_case2 hθ1 hθ2 (by linarith) (by linarith)]
    split_ifs <;> first | rfl | linarith)

/-- Block `\mathbf b_C = (2, 3, 5, 3, 5, 5)` occurs among consecutive gaps of `D` and `U`. -/
theorem blockC_occurs_down_up :
    OccursAsConsecutiveGaps downSet blockC ∧ OccursAsConsecutiveGaps upSet blockC := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt5_bounds
  obtain ⟨h1, h2, h3, h4, h5, hα, hβ⟩ := golden_sqrt5_table
  have hθ1 : alphaConst < (2 / 7 : ℝ) := by linarith
  have hθ2 : (2 / 7 : ℝ) ≤ φ⁻¹ ^ 2 := by linarith
  refine occurs_of_return_chain (p := 1 / 50) (q := 2 / 7) (by push_cast; exact hθ1)
    (by push_cast; linarith) (by push_cast; norm_num) (by push_cast; norm_num)
    (fun i hi ↦ by
      simp only [blockC_def, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [blockC_def]) ?_
  have hx0 : rotPhi^[0] (1 / 50 : ℝ) = 1 / 50 := rfl
  have hx2 : rotPhi^[2] (1 / 50 : ℝ) = 1 / 50 + φ⁻¹ ^ 3 :=
    rotPhi_two (by norm_num) (by linarith)
  have hx5 : rotPhi^[5] (1 / 50 : ℝ) = 1 / 50 + φ⁻¹ ^ 3 - φ⁻¹ ^ 4 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, Function.iterate_add_apply, hx2,
      rotPhi_three_of_ge (by linarith) (by linarith)]
  have hx10 : rotPhi^[10] (1 / 50 : ℝ) = 1 / 50 + φ⁻¹ ^ 3 - φ⁻¹ ^ 4 + φ⁻¹ ^ 5 := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hx5,
      rotPhi_five_of_lt (by linarith) (by linarith)]
  have hx13 : rotPhi^[13] (1 / 50 : ℝ) = 1 / 50 + φ⁻¹ ^ 3 - 2 * φ⁻¹ ^ 4 + φ⁻¹ ^ 5 := by
    rw [show (13 : ℕ) = 3 + 10 from rfl, Function.iterate_add_apply, hx10,
      rotPhi_three_of_ge (by linarith) (by linarith)]; ring
  have hx18 : rotPhi^[18] (1 / 50 : ℝ) = 1 / 50 + φ⁻¹ ^ 3 - 2 * φ⁻¹ ^ 4 + 2 * φ⁻¹ ^ 5 := by
    rw [show (18 : ℕ) = 5 + 13 from rfl, Function.iterate_add_apply, hx13,
      rotPhi_five_of_lt (by linarith) (by linarith)]; ring
  intro i hi
  simp only [blockC_def, List.length_cons, List.length_nil] at hi
  interval_cases i <;> (
    simp only [partialSum, blockC_def, List.take_succ_cons, List.take_zero, List.sum_cons,
      List.sum_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
    first | rw [hx0] | rw [hx2] | rw [hx5] | rw [hx10] | rw [hx13] | rw [hx18]
    rw [firstReturnTime_case1 hθ1 hθ2 (by linarith) (by linarith)]
    split_ifs <;> first | rfl | linarith)

private lemma mem_gapSpectrum_of_occurs {E : Set ℕ} (hE : E.Infinite) {b : List ℕ}
    (hocc : OccursAsConsecutiveGaps E b) {i ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hi : i + ℓ ≤ b.length) :
    ((b.drop i).take ℓ).sum ∈ gapSpectrum E ℓ := by
  obtain ⟨k, hk⟩ := hocc
  have hmono : StrictMono (Nat.nth (· ∈ E)) := Nat.nth_strictMono hE
  have htel : ∀ m ≤ ℓ,
      Nat.nth (· ∈ E) (k + i + m) = Nat.nth (· ∈ E) (k + i) + ((b.drop i).take m).sum := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hk (i + m) (by omega)
      have hle : Nat.nth (· ∈ E) (k + (i + m)) ≤ Nat.nth (· ∈ E) (k + (i + m) + 1) :=
        hmono.monotone (by omega)
      rw [show k + (i + m) = k + i + m by omega,
        show k + i + m + 1 = k + i + (m + 1) by omega] at hstep hle
      have htake : (b.drop i).take (m + 1) = (b.drop i).take m ++ [b[i + m]] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      have hprev := ih (by omega)
      rw [htake, List.sum_append, List.sum_singleton]; omega
  rw [gapSpectrum_def]
  refine ⟨hℓ, k + i, fun hf ↦ absurd hf hE, ?_⟩
  rw [htel ℓ le_rfl]; omega

private lemma mem_inter_of_block {b : List ℕ}
    (hocc : OccursAsConsecutiveGaps downSet b ∧ OccursAsConsecutiveGaps upSet b)
    (i ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hi : i + ℓ ≤ b.length) {m : ℕ} (hm : ((b.drop i).take ℓ).sum = m) :
    m ∈ downSpectrum ℓ ∩ upSpectrum ℓ := by
  subst hm
  exact ⟨by rw [downSpectrum_def]; exact mem_gapSpectrum_of_occurs downSet_infinite hocc.1 hℓ hi,
    by rw [upSpectrum_def]; exact mem_gapSpectrum_of_occurs upSet_infinite hocc.2 hℓ hi⟩

private lemma mem_A (i ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hi : i + ℓ ≤ blockA.length)
    (hm : ((blockA.drop i).take ℓ).sum = m) : m ∈ downSpectrum ℓ ∩ upSpectrum ℓ :=
  mem_inter_of_block blockA_occurs_down_up i ℓ hℓ hi hm

private lemma mem_B (i ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hi : i + ℓ ≤ blockB.length)
    (hm : ((blockB.drop i).take ℓ).sum = m) : m ∈ downSpectrum ℓ ∩ upSpectrum ℓ :=
  mem_inter_of_block blockB_occurs_down_up i ℓ hℓ hi hm

private lemma mem_C (i ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hi : i + ℓ ≤ blockC.length)
    (hm : ((blockC.drop i).take ℓ).sum = m) : m ∈ downSpectrum ℓ ∩ upSpectrum ℓ :=
  mem_inter_of_block blockC_occurs_down_up i ℓ hℓ hi hm

/-- Lower inclusion `\Gamma_1 ⊆ D_1 ∩ U_1`. -/
theorem gamma1_subset_inter : Gamma1 ⊆ downSpectrum 1 ∩ upSpectrum 1 := by
  intro m hm; rw [mem_Gamma1_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact mem_A 0 1 1 le_rfl (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 3 1 2 le_rfl (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_B 2 1 3 le_rfl (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_C 2 1 5 le_rfl (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)

/-- Lower inclusion `\Gamma_2 ⊆ D_2 ∩ U_2`. -/
theorem gamma2_subset_inter : Gamma2 ⊆ downSpectrum 2 ∩ upSpectrum 2 := by
  intro m hm; rw [mem_Gamma2_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_A 0 2 2 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 2 2 3 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 5 2 4 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_B 1 2 5 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_B 4 2 6 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_C 1 2 8 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)
  · exact mem_C 4 2 10 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)

/-- Lower inclusion `\Gamma_3 ⊆ D_3 ∩ U_3` (`lem:gap-blocks`). -/
theorem gamma3_subset_inter : Gamma3 ⊆ downSpectrum 3 ∩ upSpectrum 3 := by
  intro m hm; rw [mem_Gamma3_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_A 0 3 3 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 1 3 4 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 4 3 5 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_B 0 3 6 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_B 1 3 7 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_B 3 3 8 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_C 0 3 10 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)
  · exact mem_C 1 3 11 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)
  · exact mem_C 3 3 13 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)

/-- Lower inclusion `\Gamma_4 ⊆ D_4 ∩ U_4` (`lem:gap-blocks`). -/
theorem gamma4_subset_inter : Gamma4 ⊆ downSpectrum 4 ∩ upSpectrum 4 := by
  intro m hm; rw [mem_Gamma4_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_A 0 4 5 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 2 4 6 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_A 3 4 7 (by decide) (by rw [blockA_def]; decide) (by rw [blockA_def]; rfl)
  · exact mem_B 0 4 8 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_B 1 4 10 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_B 2 4 11 (by decide) (by rw [blockB_def]; decide) (by rw [blockB_def]; rfl)
  · exact mem_C 0 4 13 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)
  · exact mem_C 1 4 16 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)
  · exact mem_C 2 4 18 (by decide) (by rw [blockC_def]; decide) (by rw [blockC_def]; rfl)

end GapBlocks

end Papers.arxiv_2608_19886
