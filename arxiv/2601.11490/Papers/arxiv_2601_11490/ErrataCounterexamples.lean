module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sumset size races for
   measurable sets", arXiv:2601.11490 (v1), https://arxiv.org/abs/2601.11490. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11490.RealIntervalLemmas

import Mathlib.MeasureTheory.Measure.Real

/-!
# Source Discrepancy Counterexamples (arXiv:2601.11490v1)

This module provides formal counterexamples disproving three literal statements and proof steps in
Section 3 of Melvyn B. Nathanson, *Sumset size races for measurable sets* (`arXiv:2601.11490v1`),
using `Papers.arxiv_2601_11490.middleGapSet` from
`Papers.arxiv_2601_11490.RealIntervalLemmas` under standard Lean axioms:

1. **Literal Minkowski-sum typo in Lemma 4
   (`Papers.arxiv_2601_11490.lemma4_literal_add_counterexample`)**:
   Disproves the literal definition `A_i = [0, δ] ∪ (c + (X + Y_i))` in
   `Sumset_size_races_for_measurable_sets_.tex` (Section 3, Lemma 4, line 798), where `+`
   appears in place of `∪`.
2. **1-indexed open-interval placement in Lemma 3
   (`Papers.arxiv_2601_11490.lemma3_proof_index_counterexample`)**:
   Disproves the 1-indexed open-interval placement `I_j = (u_j, u_j + r * δ)` for
   `u_j = 1 + ε + 2 * H * j * δ` in `Sumset_size_races_for_measurable_sets_.tex` (Section 3,
   proof of Lemma 3, line 677), showing `I_{L_H} ⊈ [1 + ε, 2 - 2 * ε]`.
3. **Truncated maximum index range in Lemma 5
   (`Papers.arxiv_2601_11490.lemma5_proof_max_counterexample`)**:
   Disproves taking the maximum only over `i = 1, ..., n - 1` in
   `Sumset_size_races_for_measurable_sets_.tex` (Section 3, proof of Lemma 5, lines 882 and 887),
   which omits the `i = n` partial sum and can yield `ℓ_{n, r} < 0`.

## Main declarations

* `Papers.arxiv_2601_11490.lemma4_literal_add_counterexample`: counterexample to the literal
  `X + Y_i` definition in Section 3, Lemma 4 (line 798).
* `Papers.arxiv_2601_11490.lemma3_proof_index_counterexample`: counterexample to the 1-indexed
  interval placement `I_j = (u_j, u_j + r * δ)` in Section 3, proof of Lemma 3 (line 677).
* `Papers.arxiv_2601_11490.lemma5_proof_max_counterexample`: counterexample to the
  `i = 1, ..., n - 1` maximum bound in Section 3, proof of Lemma 5 (lines 882 and 887).

## Source correspondence

* `Sumset_size_races_for_measurable_sets_.tex` (`arXiv:2601.11490v1`,
  Section 3):
  - Proof of Lemma 3 (line 677): `Papers.arxiv_2601_11490.lemma3_proof_index_counterexample`.
  - Statement of Lemma 4 (`\label{races:lemma:4}`, line 798):
    `Papers.arxiv_2601_11490.lemma4_literal_add_counterexample`.
  - Proof of Lemma 5 (lines 882 and 887):
    `Papers.arxiv_2601_11490.lemma5_proof_max_counterexample`.
-/

public section

namespace Papers.arxiv_2601_11490

open scoped Pointwise

private lemma Ioo_subset_Icc_add_of_diam_le {L : ℝ} {S : Set ℝ}
    (hSne : S.Nonempty) (hBddB : BddBelow S) (hBddA : BddAbove S)
    (hdiam : sSup S - sInf S ≤ L) :
    Set.Ioo (sInf S) (sSup S + L) ⊆ Set.Icc 0 L + S := by
  intro x hx
  obtain ⟨hx_lo, hx_hi⟩ := Set.mem_Ioo.mp hx
  rcases le_or_gt x (sInf S + L) with hx_left | hx_right
  · obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hSne hx_lo
    have hinf_le : sInf S ≤ y := csInf_le hBddB hyS
    exact ⟨x - y, ⟨by linarith, by linarith⟩, y, hyS, by ring⟩
  · obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hSne (by linarith : x - L < sSup S)
    have hle_sup : y ≤ sSup S := le_csSup hBddA hyS
    exact ⟨x - y, ⟨by linarith, by linarith⟩, y, hyS, by ring⟩

private lemma Icc_add_subset_Icc_sInf_sSup {L : ℝ} {S : Set ℝ}
    (hBddB : BddBelow S) (hBddA : BddAbove S) :
    Set.Icc 0 L + S ⊆ Set.Icc (sInf S) (sSup S + L) := by
  rintro _ ⟨t, ⟨ht0, htL⟩, y, hyS, rfl⟩
  have h1 : sInf S ≤ y := csInf_le hBddB hyS
  have h2 : y ≤ sSup S := le_csSup hBddA hyS
  exact ⟨by linarith, by linarith⟩

private lemma nullMeasurableSet_and_volumeReal_of_sandwich {l r : ℝ} (hlr : l ≤ r)
    {E : Set ℝ} (hlo : Set.Ioo l r ⊆ E) (hhi : E ⊆ Set.Icc l r) :
    MeasureTheory.NullMeasurableSet E MeasureTheory.volume ∧
      MeasureTheory.volume E ≠ ⊤ ∧
      MeasureTheory.volume.real E = r - l := by
  have h_ae : E =ᵐ[MeasureTheory.volume] Set.Ioo l r := by
    rw [← MeasureTheory.measure_symmDiff_eq_zero_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_)
      (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton l)
        (MeasureTheory.measure_singleton r))
    rcases hx with ⟨hxE, hxn⟩ | ⟨hxIoo, hxn⟩
    · obtain ⟨hxl, hxr⟩ := hhi hxE
      by_contra hnot
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
      exact hxn ⟨lt_of_le_of_ne hxl (Ne.symm hnot.1), lt_of_le_of_ne hxr hnot.2⟩
    · exact False.elim (hxn (hlo hxIoo))
  refine ⟨measurableSet_Ioo.nullMeasurableSet.congr h_ae.symm, ?_, ?_⟩
  · rw [MeasureTheory.measure_congr h_ae, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  · rw [MeasureTheory.measureReal_congr h_ae, Real.volume_real_Ioo_of_le hlr]

private lemma sInf_add_self_real {S : Set ℝ} (hSne : S.Nonempty) (hBddB : BddBelow S) :
    sInf (S + S) = 2 * sInf S := by
  have hBdd2 : BddBelow (S + S) :=
    ⟨2 * sInf S, by rintro _ ⟨x, hx, y, hy, rfl⟩; linarith [csInf_le hBddB hx, csInf_le hBddB hy]⟩
  refine le_antisymm ?_ (le_csInf (hSne.add hSne) ?_)
  · by_contra hgt
    push Not at hgt
    obtain ⟨y, hyS, hy_lt⟩ :=
      exists_lt_of_csInf_lt hSne (by linarith : sInf S < sInf S + (sInf (S + S) - 2 * sInf S) / 2)
    have hle := csInf_le hBdd2 (Set.add_mem_add hyS hyS)
    linarith
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    linarith [csInf_le hBddB hx, csInf_le hBddB hy]

private lemma sSup_add_self_real {S : Set ℝ} (hSne : S.Nonempty) (hBddA : BddAbove S) :
    sSup (S + S) = 2 * sSup S := by
  have hBdd2 : BddAbove (S + S) :=
    ⟨2 * sSup S, by rintro _ ⟨x, hx, y, hy, rfl⟩; linarith [le_csSup hBddA hx, le_csSup hBddA hy]⟩
  refine le_antisymm (csSup_le (hSne.add hSne) ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    linarith [le_csSup hBddA hx, le_csSup hBddA hy]
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hyS, hy_gt⟩ :=
      exists_lt_of_lt_csSup hSne (by linarith : sSup S - (2 * sSup S - sSup (S + S)) / 2 < sSup S)
    have hle := le_csSup hBdd2 (Set.add_mem_add hyS hyS)
    linarith

private lemma measureReal_vadd_eq (c : ℝ) (S : Set ℝ) :
    MeasureTheory.volume.real (c +ᵥ S) = MeasureTheory.volume.real S := by
  simp [MeasureTheory.measureReal_def, MeasureTheory.measure_vadd]

private lemma aedisjoint_of_le_bound {S T : Set ℝ} {M : ℝ}
    (hS : ∀ x ∈ S, x ≤ M) (hT : ∀ x ∈ T, M ≤ x) :
    MeasureTheory.AEDisjoint MeasureTheory.volume S T := by
  refine MeasureTheory.measure_mono_null (fun x ⟨hxS, hxT⟩ ↦ ?_)
    (MeasureTheory.measure_singleton M)
  exact le_antisymm (hS x hxS) (hT x hxT)

private lemma disjoint_of_lt_real {S T : Set ℝ} {M : ℝ}
    (hS : ∀ x ∈ S, x < M) (hT : ∀ x ∈ T, M ≤ x) : Disjoint S T :=
  Set.disjoint_left.mpr fun x hxS hxT ↦ not_lt_of_ge (hT x hxT) (hS x hxS)

private lemma sumsetNsmul_two (S : Set ℝ) : Set.sumsetNsmul 2 S = S + S := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Set.sumsetNsmul_succ, Set.sumsetNsmul_one]

private lemma sumsetNsmul_two_add_comm (S T : Set ℝ) :
    Set.sumsetNsmul 2 (S + T) = Set.sumsetNsmul 2 S + Set.sumsetNsmul 2 T := by
  rw [sumsetNsmul_two, sumsetNsmul_two, sumsetNsmul_two]
  ext z
  simp only [Set.mem_add]
  constructor
  · rintro ⟨a, ⟨s₁, hs₁, t₁, ht₁, rfl⟩, b, ⟨s₂, hs₂, t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨s₁ + s₂, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, t₁ + t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, by ring⟩
  · rintro ⟨u, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, v, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
    exact ⟨s₁ + t₁, ⟨s₁, hs₁, t₁, ht₁, rfl⟩, s₂ + t₂, ⟨s₂, hs₂, t₂, ht₂, rfl⟩, by ring⟩

/-- Disproof of the literal `A_i = [0, δ] ∪ (c + (X + Y_i))` definition (with `+` instead of `∪`)
in Section 3, Lemma 4, line 798 of `Sumset_size_races_for_measurable_sets_.tex`: at `H = 2`,
`n = 2`, `ℓ 0 = (1, 0)`, `ℓ 1 = (0, 1)`, `ε = 1 / 4`, `δ = 1 / 32`, `c = 10`, all standing
hypotheses hold, yet no nonempty Lebesgue-measurable (`NullMeasurableSet`) sets
`Y i ⊆ [1 + ε, 2 - 2 * ε]` can realize the target difference formula at both `h = 1` and `h = 2`. -/
theorem lemma4_literal_add_counterexample :
    ∃ (H n : ℕ) (ℓ : Fin n → ℕ → ℕ) (ε δ c : ℝ),
      2 ≤ H ∧ 2 ≤ n ∧ (∀ i : Fin n, 0 < ∑ j ∈ Finset.Icc 1 H, ℓ i j) ∧
      0 < ε ∧ ε < 1 / 3 ∧ 0 < δ ∧ δ < ε / ((H : ℝ) - 1) ∧
      (∀ i : Fin n,
        δ < (1 - 3 * ε) / (2 * (H : ℝ) * ((∑ j ∈ Finset.Icc 1 H, ℓ i j : ℕ) : ℝ))) ∧
      ((H : ℝ) - 1) * δ + 3 < c ∧
      ¬ ∃ Y : Fin n → Set ℝ,
        (∀ i, (Y i).Nonempty ∧ MeasureTheory.NullMeasurableSet (Y i) MeasureTheory.volume ∧
          Y i ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) ∧
        let A : Fin n → Set ℝ := fun i ↦ Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε + Y i))
        ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
          MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, Nat.lt_of_succ_lt hi⟩)) -
            MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i + 1, hi⟩)) =
          δ * ∑ r ∈ Finset.Icc h H,
            ((r - h + 1 : ℕ) : ℝ) *
              ((ℓ ⟨i + 1, hi⟩ r : ℝ) - (ℓ ⟨i, Nat.lt_of_succ_lt hi⟩ r : ℝ)) := by
  let ℓ : Fin 2 → ℕ → ℕ := fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0) else (if j = 2 then 1 else 0)
  have hsum_eq : ∀ i : Fin 2, ∑ j ∈ Finset.Icc 1 2, ℓ i j = 1 := fun i ↦ by
    fin_cases i <;> decide
  refine ⟨2, 2, ℓ, 1 / 4, 1 / 32, 10, le_rfl, le_rfl, fun i ↦ by rw [hsum_eq i]; decide,
    by norm_num, by norm_num, by norm_num, by norm_num, fun i ↦ by rw [hsum_eq i]; norm_num,
    by norm_num, ?_⟩
  rintro ⟨Y, hY, hformula⟩
  dsimp only at hformula
  have hdiff1 : MeasureTheory.volume.real (Set.sumsetNsmul 1 (Set.Icc 0 (1 / 32 : ℝ) ∪
        ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y 0)))) -
      MeasureTheory.volume.real (Set.sumsetNsmul 1 (Set.Icc 0 (1 / 32 : ℝ) ∪
        ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y 1)))) =
      (1 / 32 : ℝ) * ∑ r ∈ Finset.Icc 1 2, ((r - 1 + 1 : ℕ) : ℝ) * ((ℓ 1 r : ℝ) - (ℓ 0 r : ℝ)) :=
    hformula 0 (by decide) 1 (by decide) (by decide)
  have hdiff2 : MeasureTheory.volume.real (Set.sumsetNsmul 2 (Set.Icc 0 (1 / 32 : ℝ) ∪
        ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y 0)))) -
      MeasureTheory.volume.real (Set.sumsetNsmul 2 (Set.Icc 0 (1 / 32 : ℝ) ∪
        ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y 1)))) =
      (1 / 32 : ℝ) * ∑ r ∈ Finset.Icc 2 2, ((r - 2 + 1 : ℕ) : ℝ) * ((ℓ 1 r : ℝ) - (ℓ 0 r : ℝ)) :=
    hformula 0 (by decide) 2 (by decide) (by decide)
  have hrhs1 : (1 / 32 : ℝ) * ∑ r ∈ Finset.Icc 1 2,
      ((r - 1 + 1 : ℕ) : ℝ) * ((ℓ 1 r : ℝ) - (ℓ 0 r : ℝ)) = 1 / 32 := by
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
    simp [ℓ]; ring
  have hrhs2 : (1 / 32 : ℝ) * ∑ r ∈ Finset.Icc 2 2,
      ((r - 2 + 1 : ℕ) : ℝ) * ((ℓ 1 r : ℝ) - (ℓ 0 r : ℝ)) = 1 / 32 := by simp [ℓ]
  rw [hrhs1] at hdiff1; rw [hrhs2] at hdiff2
  have hY_sub : ∀ i : Fin 2, Y i ⊆ Set.Icc (5 / 4 : ℝ) (3 / 2) := fun i x hx ↦ by
    have hx' := (hY i).2.2 hx
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hY_bddB : ∀ i : Fin 2, BddBelow (Y i) := fun i ↦ ⟨5 / 4, fun _ hx ↦ (hY_sub i hx).1⟩
  have hY_bddA : ∀ i : Fin 2, BddAbove (Y i) := fun i ↦ ⟨3 / 2, fun _ hx ↦ (hY_sub i hx).2⟩
  let a : Fin 2 → ℝ := fun i ↦ sInf (Y i)
  let b : Fin 2 → ℝ := fun i ↦ sSup (Y i)
  have hab_bounds : ∀ i : Fin 2, 5 / 4 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 3 / 2 := fun i ↦
    ⟨le_csInf (hY i).1 fun _ hx ↦ (hY_sub i hx).1,
      csInf_le_csSup (hY i).1 (hY_bddB i) (hY_bddA i),
      csSup_le (hY i).1 fun _ hx ↦ (hY_sub i hx).2⟩
  have hdiam : ∀ i : Fin 2, b i - a i ≤ 1 / 4 := fun i ↦ by
    obtain ⟨h1, _, h3⟩ := hab_bounds i; linarith
  have hIcc_add_shift : ∀ (u v : ℝ) (S : Set ℝ), Set.Icc u v + S = u +ᵥ (Set.Icc 0 (v - u) + S) :=
    fun u v S ↦ by
      ext z
      simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨htu, htv⟩, y, hy, rfl⟩
        exact ⟨(t - u) + y, ⟨t - u, ⟨by linarith, by linarith⟩, y, hy, rfl⟩, by ring⟩
      · rintro ⟨w, ⟨s, ⟨hs0, hs⟩, y, hy, rfl⟩, rfl⟩
        exact ⟨u + s, ⟨by linarith, by linarith⟩, y, hy, by ring⟩
  have hX_eq : middleGapSet (1 / 4 : ℝ) = Set.Icc 0 (3 / 4) ∪ Set.Icc 2 (11 / 4) := by
    rw [middleGapSet_def]; norm_num
  have hA1_vol : ∀ i : Fin 2,
      MeasureTheory.volume.real (Set.sumsetNsmul 1
        (Set.Icc 0 (1 / 32 : ℝ) ∪ ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i)))) =
      1 / 32 + 2 * (b i - a i + 3 / 4) := fun i ↦ by
    rw [Set.sumsetNsmul_one]
    let P₁ : Set ℝ := Set.Icc 0 (3 / 4) + Y i
    let P₂ : Set ℝ := (2 : ℝ) +ᵥ P₁
    have hP₁_sand := nullMeasurableSet_and_volumeReal_of_sandwich
      (by linarith [(hab_bounds i).2.1] : a i ≤ b i + 3 / 4)
      (Ioo_subset_Icc_add_of_diam_le (hY i).1 (hY_bddB i) (hY_bddA i)
        (by linarith [hdiam i]))
      (Icc_add_subset_Icc_sInf_sSup (hY_bddB i) (hY_bddA i))
    have hP₂_null : MeasureTheory.NullMeasurableSet P₂ MeasureTheory.volume := hP₁_sand.1.vadd 2
    have hP₂_fin : MeasureTheory.volume P₂ ≠ ⊤ := by
      simpa [P₂, MeasureTheory.measure_vadd] using hP₁_sand.2.1
    have hP₁_lt : ∀ x ∈ P₁, x < 13 / 4 := by
      rintro _ ⟨t, ⟨_, ht1⟩, y, hy, rfl⟩; linarith [(hY_sub i hy).2]
    have hP₂_ge : ∀ x ∈ P₂, 13 / 4 ≤ x := by
      rintro _ ⟨_, ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩, rfl⟩
      simp only [vadd_eq_add]; linarith [(hY_sub i hy).1]
    have hXY_eq : middleGapSet (1 / 4 : ℝ) + Y i = P₁ ∪ P₂ := by
      rw [hX_eq, Set.union_add, hIcc_add_shift 2 (11 / 4) (Y i)]
      norm_num [P₁, P₂]
    have hXY_vol : MeasureTheory.volume.real ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i)) =
        2 * (b i - a i + 3 / 4) := by
      rw [measureReal_vadd_eq, hXY_eq,
        MeasureTheory.measureReal_union₀ hP₂_null (disjoint_of_lt_real hP₁_lt hP₂_ge).aedisjoint
          hP₁_sand.2.1 hP₂_fin,
        measureReal_vadd_eq, hP₁_sand.2.2]
      ring
    have h0_lt : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 32), x < 45 / 4 := fun _ hx ↦ by linarith [hx.2]
    have hc_ge : ∀ x ∈ (10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i), 45 / 4 ≤ x := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hXY_eq] at hw
      rcases hw with ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩ | ⟨_, ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩, rfl⟩ <;>
        · simp only [vadd_eq_add]; linarith [(hY_sub i hy).1]
    have hXY_null :
        MeasureTheory.NullMeasurableSet ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i))
          MeasureTheory.volume := by
      rw [hXY_eq]
      exact (hP₁_sand.1.union hP₂_null).vadd 10
    have hXY_fin :
        MeasureTheory.volume ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i)) ≠ ⊤ := by
      rw [MeasureTheory.measure_vadd, hXY_eq]
      exact MeasureTheory.measure_union_ne_top hP₁_sand.2.1 hP₂_fin
    rw [MeasureTheory.measureReal_union₀ hXY_null (disjoint_of_lt_real h0_lt hc_ge).aedisjoint
        (volume_ne_top_of_subset_Icc Set.Subset.rfl) hXY_fin,
      Real.volume_real_Icc_of_le (by norm_num), hXY_vol]
    ring
  have hA2_vol : ∀ i : Fin 2,
      MeasureTheory.volume.real (Set.sumsetNsmul 2
        (Set.Icc 0 (1 / 32 : ℝ) ∪ ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i)))) =
      1 / 16 + 2 * (b i - a i + 25 / 32) + 3 * (2 * (b i - a i) + 3 / 2) := fun i ↦ by
    let B₁ : Set ℝ := Set.Icc 0 (1 / 16)
    let Q₁ : Set ℝ := Set.Icc 0 (25 / 32) + Y i
    let Q₂ : Set ℝ := (2 : ℝ) +ᵥ Q₁
    let B₂ : Set ℝ := (10 : ℝ) +ᵥ (Q₁ ∪ Q₂)
    let R₁ : Set ℝ := Set.Icc 0 (3 / 2) + (Y i + Y i)
    let R₂ : Set ℝ := (2 : ℝ) +ᵥ R₁
    let R₃ : Set ℝ := (4 : ℝ) +ᵥ R₁
    let B₃ : Set ℝ := (20 : ℝ) +ᵥ (R₁ ∪ R₂ ∪ R₃)
    have hX_add_Icc : Set.Icc (0 : ℝ) (1 / 32) + middleGapSet (1 / 4 : ℝ) =
        Set.Icc 0 (25 / 32) ∪ Set.Icc 2 (89 / 32) := by
      rw [hX_eq, Set.add_union, Set.Icc_add_Icc (by norm_num) (by norm_num),
        Set.Icc_add_Icc (by norm_num) (by norm_num)]
      norm_num
    have hX2_eq : Set.sumsetNsmul 2 (middleGapSet (1 / 4 : ℝ)) =
        Set.Icc 0 (3 / 2) ∪ Set.Icc 2 (7 / 2) ∪ Set.Icc 4 (11 / 2) := by
      rw [hX_eq, Set.sumsetNsmul_union, show Finset.range 3 = {0, 1, 2} from by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
        Set.iUnion_iUnion_eq_left, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
        Set.sumsetNsmul_zero, Set.sumsetNsmul_one, Set.singleton_zero, add_zero, zero_add]
      have h2a : Set.sumsetNsmul 2 (Set.Icc (0 : ℝ) (3 / 4)) = Set.Icc 0 (3 / 2) := by
        rw [sumsetNsmul_two, Set.Icc_add_Icc (by norm_num) (by norm_num)]; norm_num
      have h2b : Set.sumsetNsmul 2 (Set.Icc (2 : ℝ) (11 / 4)) = Set.Icc 4 (11 / 2) := by
        rw [sumsetNsmul_two, Set.Icc_add_Icc (by norm_num) (by norm_num)]; norm_num
      rw [h2a, Set.Icc_add_Icc (by norm_num) (by norm_num), h2b]
      norm_num [Set.union_assoc]
    have hsum_eq : Set.sumsetNsmul 2
        (Set.Icc 0 (1 / 32 : ℝ) ∪ ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i))) =
        B₁ ∪ B₂ ∪ B₃ := by
      rw [Set.sumsetNsmul_union, show Finset.range 3 = {0, 1, 2} from by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
        Set.iUnion_iUnion_eq_left, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
        Set.sumsetNsmul_zero, Set.sumsetNsmul_one, Set.singleton_zero, add_zero, zero_add]
      have h0 : Set.sumsetNsmul 2 (Set.Icc (0 : ℝ) (1 / 32)) = B₁ := by
        rw [sumsetNsmul_two, Set.Icc_add_Icc (by norm_num) (by norm_num)]
        norm_num [B₁]
      have h1 : Set.Icc (0 : ℝ) (1 / 32) + ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i)) = B₂ := by
        have hv : ∀ S : Set ℝ,
            Set.Icc (0 : ℝ) (1 / 32) + ((10 : ℝ) +ᵥ S) = (10 : ℝ) +ᵥ (Set.Icc 0 (1 / 32) + S) :=
          fun S ↦ by
            ext z; simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]; constructor
            · rintro ⟨t, ht, _, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨t + w, ⟨t, ht, w, hw, rfl⟩, by ring⟩
            · rintro ⟨_, ⟨t, ht, w, hw, rfl⟩, rfl⟩; exact ⟨t, ht, 10 + w, ⟨w, hw, rfl⟩, by ring⟩
        rw [hv, ← add_assoc, hX_add_Icc, Set.union_add, hIcc_add_shift 2 (89 / 32) (Y i)]
        norm_num [B₂, Q₁, Q₂]
      have h2 : Set.sumsetNsmul 2 ((10 : ℝ) +ᵥ (middleGapSet (1 / 4 : ℝ) + Y i)) = B₃ := by
        rw [Set.sumsetNsmul_vadd, show (2 : ℕ) • (10 : ℝ) = 20 by norm_num,
          sumsetNsmul_two_add_comm, hX2_eq, sumsetNsmul_two,
          Set.union_add, Set.union_add, hIcc_add_shift 2 (7 / 2) (Y i + Y i),
          hIcc_add_shift 4 (11 / 2) (Y i + Y i)]
        norm_num [B₃, R₁, R₂, R₃]
      rw [h0, h1, h2, ← Set.union_assoc]
    have hQ₁_sand := nullMeasurableSet_and_volumeReal_of_sandwich
      (by linarith [(hab_bounds i).2.1] : a i ≤ b i + 25 / 32)
      (Ioo_subset_Icc_add_of_diam_le (hY i).1 (hY_bddB i) (hY_bddA i)
        (by linarith [hdiam i]))
      (Icc_add_subset_Icc_sInf_sSup (hY_bddB i) (hY_bddA i))
    have hQ₂_null : MeasureTheory.NullMeasurableSet Q₂ MeasureTheory.volume := hQ₁_sand.1.vadd 2
    have hQ₂_fin : MeasureTheory.volume Q₂ ≠ ⊤ := by
      simpa [Q₂, MeasureTheory.measure_vadd] using hQ₁_sand.2.1
    have hQ₁_lt : ∀ x ∈ Q₁, x < 13 / 4 := by
      rintro _ ⟨t, ⟨_, ht1⟩, y, hy, rfl⟩; linarith [(hY_sub i hy).2]
    have hQ₂_ge : ∀ x ∈ Q₂, 13 / 4 ≤ x := by
      rintro _ ⟨_, ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩, rfl⟩
      simp only [vadd_eq_add]; linarith [(hY_sub i hy).1]
    have hB₂_null : MeasureTheory.NullMeasurableSet B₂ MeasureTheory.volume :=
      (hQ₁_sand.1.union hQ₂_null).vadd 10
    have hB₂_fin : MeasureTheory.volume B₂ ≠ ⊤ := by
      rw [MeasureTheory.measure_vadd]; exact MeasureTheory.measure_union_ne_top hQ₁_sand.2.1 hQ₂_fin
    have hB₂_vol : MeasureTheory.volume.real B₂ = 2 * (b i - a i + 25 / 32) := by
      rw [measureReal_vadd_eq,
        MeasureTheory.measureReal_union₀ hQ₂_null (disjoint_of_lt_real hQ₁_lt hQ₂_ge).aedisjoint
          hQ₁_sand.2.1 hQ₂_fin,
        measureReal_vadd_eq, hQ₁_sand.2.2]
      ring
    have hYY_ne : (Y i + Y i).Nonempty := (hY i).1.add (hY i).1
    have hYY_bddB : BddBelow (Y i + Y i) :=
      ⟨5 / 2, by rintro _ ⟨x, hx, y, hy, rfl⟩; linarith [(hY_sub i hx).1, (hY_sub i hy).1]⟩
    have hYY_bddA : BddAbove (Y i + Y i) :=
      ⟨3, by rintro _ ⟨x, hx, y, hy, rfl⟩; linarith [(hY_sub i hx).2, (hY_sub i hy).2]⟩
    have hsInf2 : sInf (Y i + Y i) = 2 * a i := sInf_add_self_real (hY i).1 (hY_bddB i)
    have hsSup2 : sSup (Y i + Y i) = 2 * b i := sSup_add_self_real (hY i).1 (hY_bddA i)
    have hR₁_sand := nullMeasurableSet_and_volumeReal_of_sandwich
      (by linarith [(hab_bounds i).2.1] : sInf (Y i + Y i) ≤ sSup (Y i + Y i) + 3 / 2)
      (Ioo_subset_Icc_add_of_diam_le hYY_ne hYY_bddB hYY_bddA
        (by rw [hsInf2, hsSup2]; linarith [hdiam i]))
      (Icc_add_subset_Icc_sInf_sSup hYY_bddB hYY_bddA)
    have hR₂_null : MeasureTheory.NullMeasurableSet R₂ MeasureTheory.volume := hR₁_sand.1.vadd 2
    have hR₃_null : MeasureTheory.NullMeasurableSet R₃ MeasureTheory.volume := hR₁_sand.1.vadd 4
    have hR₂_fin : MeasureTheory.volume R₂ ≠ ⊤ := by
      simpa [R₂, MeasureTheory.measure_vadd] using hR₁_sand.2.1
    have hR₃_fin : MeasureTheory.volume R₃ ≠ ⊤ := by
      simpa [R₃, MeasureTheory.measure_vadd] using hR₁_sand.2.1
    have hR₁_bounds : ∀ x ∈ R₁, 5 / 2 ≤ x ∧ x ≤ 9 / 2 := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, _, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨by linarith [(hY_sub i hy₁).1, (hY_sub i hy₂).1],
        by linarith [(hY_sub i hy₁).2, (hY_sub i hy₂).2]⟩
    have hR₂_bounds : ∀ x ∈ R₂, 9 / 2 ≤ x ∧ x ≤ 13 / 2 := by
      rintro _ ⟨w, hw, rfl⟩; dsimp [vadd_eq_add]
      exact ⟨by linarith [(hR₁_bounds w hw).1], by linarith [(hR₁_bounds w hw).2]⟩
    have hR₃_bounds : ∀ x ∈ R₃, 13 / 2 ≤ x ∧ x ≤ 17 / 2 := by
      rintro _ ⟨w, hw, rfl⟩; dsimp [vadd_eq_add]
      exact ⟨by linarith [(hR₁_bounds w hw).1], by linarith [(hR₁_bounds w hw).2]⟩
    have hdR₁₂ : MeasureTheory.AEDisjoint MeasureTheory.volume R₁ R₂ :=
      aedisjoint_of_le_bound (fun x hx ↦ (hR₁_bounds x hx).2) (fun x hx ↦ (hR₂_bounds x hx).1)
    have hdR₁₂_₃ : MeasureTheory.AEDisjoint MeasureTheory.volume (R₁ ∪ R₂) R₃ :=
      aedisjoint_of_le_bound (fun x hx ↦ by
        rcases hx with hx | hx
        · linarith [(hR₁_bounds x hx).2]
        · exact (hR₂_bounds x hx).2) (fun x hx ↦ (hR₃_bounds x hx).1)
    have hB₃_null : MeasureTheory.NullMeasurableSet B₃ MeasureTheory.volume :=
      ((hR₁_sand.1.union hR₂_null).union hR₃_null).vadd 20
    have hB₃_fin : MeasureTheory.volume B₃ ≠ ⊤ := by
      rw [MeasureTheory.measure_vadd]
      exact MeasureTheory.measure_union_ne_top
        (MeasureTheory.measure_union_ne_top hR₁_sand.2.1 hR₂_fin) hR₃_fin
    have hB₃_vol : MeasureTheory.volume.real B₃ = 3 * (2 * (b i - a i) + 3 / 2) := by
      rw [measureReal_vadd_eq,
        MeasureTheory.measureReal_union₀ hR₃_null hdR₁₂_₃
          (MeasureTheory.measure_union_ne_top hR₁_sand.2.1 hR₂_fin) hR₃_fin,
        MeasureTheory.measureReal_union₀ hR₂_null hdR₁₂ hR₁_sand.2.1 hR₂_fin,
        measureReal_vadd_eq, measureReal_vadd_eq, hR₁_sand.2.2, hsInf2, hsSup2]
      ring
    have hB₁_lt : ∀ x ∈ B₁, x < 45 / 4 := fun _ hx ↦ by linarith [hx.2]
    have hB₂_ge : ∀ x ∈ B₂, 45 / 4 ≤ x := by
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩ | ⟨_, ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩, rfl⟩ <;>
        · simp only [vadd_eq_add]; linarith [(hY_sub i hy).1]
    have hB₂_lt : ∀ x ∈ B₂, x < 45 / 2 := by
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with ⟨t, ⟨_, ht1⟩, y, hy, rfl⟩ | ⟨_, ⟨t, ⟨_, ht1⟩, y, hy, rfl⟩, rfl⟩ <;>
        · simp only [vadd_eq_add]; linarith [(hY_sub i hy).2]
    have hB₃_ge : ∀ x ∈ B₃, 45 / 2 ≤ x := by
      rintro _ ⟨w, hw, rfl⟩; dsimp [vadd_eq_add]
      rcases hw with (hx | hx) | hx
      · linarith [(hR₁_bounds w hx).1]
      · linarith [(hR₂_bounds w hx).1]
      · linarith [(hR₃_bounds w hx).1]
    have hB₁_fin : MeasureTheory.volume B₁ ≠ ⊤ := volume_ne_top_of_subset_Icc Set.Subset.rfl
    have hd12 : MeasureTheory.AEDisjoint MeasureTheory.volume B₁ B₂ :=
      (disjoint_of_lt_real hB₁_lt hB₂_ge).aedisjoint
    have hd12_3 : MeasureTheory.AEDisjoint MeasureTheory.volume (B₁ ∪ B₂) B₃ :=
      (disjoint_of_lt_real (fun x hx ↦ by
        rcases hx with hx | hx
        · linarith [hB₁_lt x hx]
        · exact hB₂_lt x hx) hB₃_ge).aedisjoint
    rw [hsum_eq,
      MeasureTheory.measureReal_union₀ hB₃_null hd12_3
        (MeasureTheory.measure_union_ne_top hB₁_fin hB₂_fin) hB₃_fin,
      MeasureTheory.measureReal_union₀ hB₂_null hd12 hB₁_fin hB₂_fin,
      Real.volume_real_Icc_of_le (by norm_num), hB₂_vol, hB₃_vol]
    norm_num
  rw [hA1_vol 0, hA1_vol 1] at hdiff1; rw [hA2_vol 0, hA2_vol 1] at hdiff2; linarith

/-- Disproof of the 1-indexed open-interval placement `I_j = (u_j, u_j + r * δ)` for
`u_j = 1 + ε + 2 * H * j * δ` in Section 3, proof of Lemma 3, line 677 of
`Sumset_size_races_for_measurable_sets_.tex`: at `H = 2`, `L_H = 1`, `r = 1`, `ε = 1 / 6`, and
`δ = (1 - 3 * ε) / (2 * 2 * 1)`, the interval at `j = L_H = 1` equals
`Set.Ioo (5 / 3) (43 / 24)` and is not contained in
`Set.Icc (1 + ε) (2 - 2 * ε) = Set.Icc (7 / 6) (5 / 3)`. -/
theorem lemma3_proof_index_counterexample :
    let H : ℕ := 2
    let ℓ : ℕ → ℕ := fun r ↦ if r = 1 then 1 else 0
    let L_H : ℕ := ∑ r ∈ Finset.Icc 1 H, ℓ r
    let ε : ℝ := 1 / 6
    let δ : ℝ := (1 - 3 * ε) / (2 * (H : ℝ) * (L_H : ℝ))
    let u : ℕ → ℝ := fun j ↦ 1 + ε + 2 * (H : ℝ) * (j : ℝ) * δ
    2 ≤ H ∧ L_H = 1 ∧ 0 < ε ∧ ε < 1 / 3 ∧ 0 < δ ∧
      δ ≤ (1 - 3 * ε) / (2 * (H : ℝ) * (L_H : ℝ)) ∧
      Set.Ioo (u L_H) (u L_H + (1 : ℝ) * δ) = Set.Ioo (5 / 3) (43 / 24) ∧
      Set.Icc (1 + ε) (2 - 2 * ε) = Set.Icc (7 / 6) (5 / 3) ∧
      ¬ (Set.Ioo (u L_H) (u L_H + (1 : ℝ) * δ) ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) := by
  intro H ℓ L_H ε δ u
  have hLH : L_H = 1 := by decide
  refine ⟨by decide, hLH, by norm_num [ε], by norm_num [ε], ?_, le_rfl, ?_, ?_, ?_⟩
  · dsimp only [δ, ε, H]; rw [hLH]; norm_num
  · dsimp only [u, δ, ε, H]; rw [hLH]; norm_num
  · dsimp only [ε]; norm_num
  · intro hsub
    have hmem : (41 / 24 : ℝ) ∈ Set.Ioo (u L_H) (u L_H + (1 : ℝ) * δ) := by
      dsimp only [u, δ, ε, H]; rw [hLH]; norm_num
    have hIcc := hsub hmem
    dsimp only [ε] at hIcc
    norm_num at hIcc

/-- Disproof of the `i = 1, ..., n - 1` upper bound on the maximum in the integer back-substitution
formula in Section 3, proof of Lemma 5, lines 882 and 887 of
`Sumset_size_races_for_measurable_sets_.tex`: for `n = 2`, `H = 2`, `m 1 1 = 0`, `m 1 2 = -1`,
taking the maximum only over `i ∈ Finset.Icc 1 (n - 1)` yields `ℓ 1 2 = 0` and
`ℓ 2 2 = -1 < 0`. -/
theorem lemma5_proof_max_counterexample :
    let n : ℕ := 2
    let H : ℕ := 2
    let m : ℕ → ℕ → ℤ := fun i h ↦ if i = 1 ∧ h = 2 then -1 else 0
    let x : ℕ → ℕ → ℤ := fun i r ↦
      if r = H then m i H
      else if r = H - 1 then m i (H - 1) - 2 * m i H
      else m i r - 2 * m i (r + 1) + m i (r + 2)
    let ℓ₁ : ℕ → ℤ := fun r ↦
      (Finset.Icc 1 (n - 1)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun i ↦ max 0 (-∑ j ∈ Finset.Icc 1 (i - 1), x j r))
    let ℓ : ℕ → ℕ → ℤ := fun i r ↦ ℓ₁ r + ∑ j ∈ Finset.Icc 1 (i - 1), x j r
    2 ≤ n ∧ 2 ≤ H ∧
      (∀ i, 1 ≤ i → i ≤ n - 1 → ∀ h, 1 ≤ h → h ≤ H →
        ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℤ) * x i r = m i h) ∧
      ℓ 1 2 = 0 ∧ ℓ 2 2 = -1 ∧ ℓ 2 2 < 0 := by
  intro n H m x ℓ₁ ℓ
  refine ⟨le_rfl, le_rfl, fun i hi1 hi2 h hh1 hhH ↦ ?_, ?_, ?_, ?_⟩
  · have hi : i = 1 := by omega
    subst hi
    have hcases : h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl <;> decide
  · decide
  · decide
  · decide

end Papers.arxiv_2601_11490
