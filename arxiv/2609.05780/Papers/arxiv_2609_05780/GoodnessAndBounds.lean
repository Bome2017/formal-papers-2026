module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "An infinite walk in
   $\mathbb{N}^{16}$, using only unit steps, with no three collinear points", arXiv:2609.05780,
   https://arxiv.org/abs/2609.05780. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05780.Arithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goodness of the 16-Letter Sequence, Dimension Bounds, and Candidate Morphisms

This module formalizes Sections 4 and 5 of Jeffrey
Shallit's preprint
*"An infinite walk in $\mathbb{N}^{16}$, using only unit steps, with no three collinear points"*
(`arXiv:2609.05780`), inside `namespace Papers.arxiv_2609_05780`:

1. **Goodness of the construction (`thm:good`)**:
   - `thm_good_pairWord`: `pairWord` is weak-abelian-square-free (good).
   - `thm_good_word`: the `16`-letter sequence `goodWord` is weak-abelian-square-free (good).
   - `thm_good_walk` and `thm_good_walk_pi`: no three distinct vertices of the associated unit-step
     walk in $\mathbb{N}^{16} \subset \mathbb{R}^{16}$ are collinear.
   - `thm_good`: combined word and geometric collinearity-freeness theorem.
2. **Dimension bounds $4 \le k_{\min} \le 16$ (`sec:bounds`)**:
   - `HasGoodWord`, `minGoodAlphabetSize` ($k_{\min}$), `four_le_minGoodAlphabetSize`,
     `minGoodAlphabetSize_le_sixteen`, and `minGoodAlphabetSize_bounds`.
3. **Candidate cyclic morphisms for $k = 5, 6, 7, 8$ (`sec:bounds`)**:
   - `cyclicMorphism`, `isProlongable_cyclicMorphism_zero`, and the four prolongable cyclic
     morphisms `candidateMorphism5`, `candidateMorphism6`, `candidateMorphism7`, and
     `candidateMorphism8` listed in Section 5.

## Source correspondence

- `three2.tex` (`arXiv:2609.05780`):
  - Section 4, `\eqref{eq:scaled-counts}`--`\eqref{eq:impossible}`:
    `thm_good_pairWord`, `thm_good_word`, `thm_good_walk`, `thm_good_walk_pi`, `thm_good`.
  - Section 5: `HasGoodWord`, `hasGoodWord_sixteen`,
    `not_hasGoodWord_of_lt_four`, `minGoodAlphabetSize`, `hasGoodWord_minGoodAlphabetSize`,
    `minGoodAlphabetSize_le`, `minGoodAlphabetSize_le_sixteen`, `four_le_minGoodAlphabetSize`,
    `minGoodAlphabetSize_bounds`, `cyclicMorphism`, `isProlongable_cyclicMorphism_zero`,
    `candidateMorphism5`, `candidateMorphism6`, `candidateMorphism7`, `candidateMorphism8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_05780

/-! ### 1. Proof that the Sequence and Walk are Good (`thm:good`) -/

private lemma sum_count_gaussUnit_eq_gaussWalk_sub {i j : ℕ} (hij : i ≤ j) :
    ∑ a : Fin 4 × Fin 4,
        ((List.infSlice pairWord i (j - i)).count a : ℤ) • gaussUnit ^ (a.1 : ℕ) =
      gaussWalk j - gaussWalk i := by
  rw [sum_count_smul_eq_sum_Ico pairWord (fun a : Fin 4 × Fin 4 ↦ gaussUnit ^ (a.1 : ℕ)) hij,
    gaussWalk_sub_eq_sum_Ico hij]
  rfl

private lemma norm_intCast_gauss (m : ℤ) : (m : GaussianInt).norm = m * m := by
  simp [Zsqrtd.norm]

private lemma odd_quot_of_multiplicity_eq {n d : ℕ} (hn : n ≠ 0) (hd : multiplicity 2 n = d)
    {q : ℕ} (hq : n = 2 ^ d * q) : q % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
  have hdvd : 2 ^ (d + 1) ∣ n := by
    refine ⟨r, ?_⟩
    rw [hq, hr, pow_succ]
    ring
  rw [← hd] at hdvd
  exact pow_succ_multiplicity_not_dvd hn hdvd

/-- **Goodness of the pair sequence (`thm:good`)**: the infinite sequence
`pairWord n = (t_n, t_{n+1})` over `{0, 1, 2, 3}^2` is weak-abelian-square-free (good). -/
theorem thm_good_pairWord : InfiniteWord.IsWeakAbelianSquareFree pairWord := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro i j l hij hjl hweq
  obtain ⟨hij_st, hjl_st⟩ := lemma_balance hij hjl hweq
  have hil_st : stateSeq i = stateSeq l := hij_st.trans hjl_st
  rw [List.weakAbelianEquiv_iff_mul] at hweq
  obtain ⟨_, _, hcounts⟩ := hweq
  simp only [List.length_infSlice] at hcounts
  set p : ℤ := ((j - i : ℕ) : ℤ)
  set q : ℤ := ((l - j : ℕ) : ℤ)
  have hp_ne : p ≠ 0 := Int.natCast_ne_zero.2 (by omega)
  have hq_ne : q ≠ 0 := Int.natCast_ne_zero.2 (by omega)
  have hpq_eq : p + q = ((l - i : ℕ) : ℤ) := by
    dsimp only [p, q]
    omega
  have hpq_ne : p + q ≠ 0 := by omega
  set X : GaussianInt := gaussWalk j - gaussWalk i
  set Y : GaussianInt := gaussWalk l - gaussWalk j
  have hXY_eq : X + Y = gaussWalk l - gaussWalk i := by
    dsimp only [X, Y]
    ring
  have hqX : (q : GaussianInt) * X = (p : GaussianInt) * Y := by
    dsimp only [X, Y]
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, ← sum_count_gaussUnit_eq_gaussWalk_sub hij.le,
      ← sum_count_gaussUnit_eq_gaussWalk_sub hjl.le, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [p, q]
    exact_mod_cast hcounts a
  have hpqX : ((p + q : ℤ) : GaussianInt) * X = (p : GaussianInt) * (X + Y) := by
    push_cast
    rw [add_mul, hqX]
    ring
  obtain ⟨hX_ne, hX_val⟩ := lemma_valuation hij hij_st
  obtain ⟨hY_ne, hY_val⟩ := lemma_valuation hjl hjl_st
  obtain ⟨hXY_ne, hXY_val⟩ := lemma_valuation (hij.trans hjl) hil_st
  have hX_norm : X.norm ≠ 0 := GaussianInt.norm_eq_zero.not.2 hX_ne
  have hY_norm : Y.norm ≠ 0 := GaussianInt.norm_eq_zero.not.2 hY_ne
  have hXY_norm : (X + Y).norm ≠ 0 := GaussianInt.norm_eq_zero.not.2 (hXY_eq ▸ hXY_ne)
  have hnorm1 : q * q * X.norm = p * p * Y.norm := by
    have h := congrArg Zsqrtd.norm hqX
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_intCast_gauss, norm_intCast_gauss] at h
    exact h
  have hnorm2 : (p + q) * (p + q) * X.norm = p * p * (X + Y).norm := by
    have h := congrArg Zsqrtd.norm hpqX
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_intCast_gauss, norm_intCast_gauss] at h
    exact h
  have hv1 := congrArg (padicValInt 2) hnorm1
  rw [padicValInt.mul (mul_ne_zero hq_ne hq_ne) hX_norm, padicValInt.mul hq_ne hq_ne,
    padicValInt.mul (mul_ne_zero hp_ne hp_ne) hY_norm, padicValInt.mul hp_ne hp_ne,
    hX_val, hY_val] at hv1
  have hv2 := congrArg (padicValInt 2) hnorm2
  rw [padicValInt.mul (mul_ne_zero hpq_ne hpq_ne) hX_norm, padicValInt.mul hpq_ne hpq_ne,
    padicValInt.mul (mul_ne_zero hp_ne hp_ne) hXY_norm, padicValInt.mul hp_ne hp_ne,
    hX_val, hXY_eq, hXY_val] at hv2
  have hp_val : padicValInt 2 p = multiplicity 2 (j - i) := padicValInt.of_nat
  have hq_val : padicValInt 2 q = multiplicity 2 (l - j) := padicValInt.of_nat
  have hpq_val : padicValInt 2 (p + q) = multiplicity 2 (l - i) := by
    rw [hpq_eq]
    exact padicValInt.of_nat
  rw [hp_val, hq_val] at hv1
  rw [hp_val, hpq_val] at hv2
  have hm1 : multiplicity 2 (j - i) = multiplicity 2 (l - j) := by omega
  have hm2 : multiplicity 2 (l - i) = multiplicity 2 (j - i) := by omega
  set d := multiplicity 2 (j - i)
  obtain ⟨p₀, hp₀⟩ := pow_multiplicity_dvd 2 (j - i)
  obtain ⟨q₀, hq₀⟩ := hm1 ▸ pow_multiplicity_dvd 2 (l - j)
  have hp₀_odd : p₀ % 2 = 1 := odd_quot_of_multiplicity_eq (by omega) rfl hp₀
  have hq₀_odd : q₀ % 2 = 1 := odd_quot_of_multiplicity_eq (by omega) hm1.symm hq₀
  obtain ⟨r, hr⟩ : ∃ r, p₀ + q₀ = 2 * r := ⟨(p₀ + q₀) / 2, by omega⟩
  have hdvd_sum : 2 ^ (d + 1) ∣ (l - i) := by
    refine ⟨r, ?_⟩
    have hli : l - i = (j - i) + (l - j) := by omega
    dsimp only [d] at hq₀ ⊢
    rw [hli]
    nth_rw 1 [hp₀]
    rw [hq₀, ← mul_add, hr, pow_succ]
    ring
  have hle : d + 1 ≤ multiplicity 2 (l - i) :=
    (multiplicity_dvd_iff_le (p := 2) (by omega)).1 hdvd_sum
  omega

/-- **Goodness of the `16`-letter sequence (`thm:good`)**: `goodWord` is weak-abelian-square-free
(good). -/
theorem thm_good_word : IsGoodWord goodWord :=
  (InfiniteWord.isWeakAbelianSquareFree_comp_iff relabelEquiv.injective pairWord).2
    thm_good_pairWord

/-- **Geometric collinearity-freeness (`thm:good`)**: no three distinct vertices of the standard
unit-step walk `walkVertexReal goodWord` in `ℝ^16` are collinear. -/
theorem thm_good_walk :
    ∀ ⦃u v w : EuclideanSpace ℝ (Fin 16)⦄,
      u ∈ Set.range (walkVertexReal goodWord) →
      v ∈ Set.range (walkVertexReal goodWord) →
      w ∈ Set.range (walkVertexReal goodWord) →
      u ≠ v → u ≠ w → v ≠ w →
      ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 16))) :=
  (prop_walk goodWord).1 thm_good_word

/-- Coordinate-space (`Fin 16 → ℝ`) collinearity-freeness of the standard unit-step walk of
`goodWord`. -/
theorem thm_good_walk_pi :
    ∀ ⦃u v w : Fin 16 → ℝ⦄,
      u ∈ Set.range (fun n i ↦ (walkVertex goodWord n i : ℝ)) →
      v ∈ Set.range (fun n i ↦ (walkVertex goodWord n i : ℝ)) →
      w ∈ Set.range (fun n i ↦ (walkVertex goodWord n i : ℝ)) →
      u ≠ v → u ≠ w → v ≠ w →
      ¬ Collinear ℝ ({u, v, w} : Set (Fin 16 → ℝ)) :=
  (prop_walk_pi goodWord).1 thm_good_word

/-- **Main theorem (`thm:good`)**: the pair sequence `pairWord` and the `16`-letter sequence
`goodWord` are good (weak-abelian-square-free), and no three distinct vertices of the associated
unit-step walk `walkVertexReal goodWord` in `ℝ^16` are collinear. -/
theorem thm_good :
    InfiniteWord.IsWeakAbelianSquareFree pairWord ∧ IsGoodWord goodWord ∧
      ∀ ⦃u v w : EuclideanSpace ℝ (Fin 16)⦄,
        u ∈ Set.range (walkVertexReal goodWord) →
        v ∈ Set.range (walkVertexReal goodWord) →
        w ∈ Set.range (walkVertexReal goodWord) →
        u ≠ v → u ≠ w → v ≠ w →
        ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 16))) :=
  ⟨thm_good_pairWord, thm_good_word, thm_good_walk⟩

/-! ### 2. Dimension Bounds $4 \le k_{\min} \le 16$ (`sec:bounds`) -/

/-- Existence of a good (weak-abelian-square-free) infinite word over the `k`-letter alphabet
`Fin k`. -/
def HasGoodWord (k : ℕ) : Prop :=
  ∃ w : ℕ → Fin k, IsGoodWord w

/-- Definitional unfolding of `HasGoodWord`. -/
theorem hasGoodWord_def (k : ℕ) :
    HasGoodWord k = (∃ w : ℕ → Fin k, IsGoodWord w) :=
  rfl

/-- Dimension `k = 16` admits a good infinite word (`goodWord`). -/
theorem hasGoodWord_sixteen : HasGoodWord 16 :=
  ⟨goodWord, thm_good_word⟩

/-- No alphabet of size `k < 4` admits a good infinite word. -/
theorem not_hasGoodWord_of_lt_four {k : ℕ} (hk : k < 4) : ¬ HasGoodWord k :=
  fun ⟨w, hw⟩ ↦ InfiniteWord.not_isWeakAbelianSquareFree_of_lt_four hk w hw

/-- The least alphabet size `k_min` admitting a good infinite word (`sec:bounds`). -/
noncomputable def minGoodAlphabetSize : ℕ :=
  @Nat.find HasGoodWord (Classical.decPred HasGoodWord) ⟨16, hasGoodWord_sixteen⟩

/-- By definition, `minGoodAlphabetSize` admits a good infinite word. -/
theorem hasGoodWord_minGoodAlphabetSize : HasGoodWord minGoodAlphabetSize :=
  @Nat.find_spec HasGoodWord (Classical.decPred HasGoodWord) ⟨16, hasGoodWord_sixteen⟩

/-- Minimality of `minGoodAlphabetSize`: any `k` with `HasGoodWord k` satisfies `k_min ≤ k`. -/
theorem minGoodAlphabetSize_le {k : ℕ} (hk : HasGoodWord k) : minGoodAlphabetSize ≤ k :=
  @Nat.find_min' HasGoodWord (Classical.decPred HasGoodWord) ⟨16, hasGoodWord_sixteen⟩ k hk

/-- Upper bound `k_min ≤ 16` from `thm_good`. -/
theorem minGoodAlphabetSize_le_sixteen : minGoodAlphabetSize ≤ 16 :=
  minGoodAlphabetSize_le hasGoodWord_sixteen

/-- Lower bound `4 ≤ k_min` from impossibility on alphabets of size `k < 4`. -/
theorem four_le_minGoodAlphabetSize : 4 ≤ minGoodAlphabetSize := by
  by_contra! hlt
  exact not_hasGoodWord_of_lt_four hlt hasGoodWord_minGoodAlphabetSize

/-- Combined dimension bounds `4 ≤ k_min ≤ 16` (`sec:bounds`). -/
theorem minGoodAlphabetSize_bounds :
    4 ≤ minGoodAlphabetSize ∧ minGoodAlphabetSize ≤ 16 :=
  ⟨four_le_minGoodAlphabetSize, minGoodAlphabetSize_le_sixteen⟩

/-! ### 3. Candidate Cyclic Morphisms for $k = 5, 6, 7, 8$ (`sec:bounds`) -/

/-- Cyclic `L`-uniform morphism on `Fin k` generated by a base block `base : Fin L → Fin k`,
mapping letter `r : Fin k` and digit `d : Fin L` to `(r + base d) mod k`. -/
def cyclicMorphism {k L : ℕ} (base : Fin L → Fin k) : TauCeti.UniformMorphism L (Fin k) where
  block r d := r + base d

/-- Definitional unfolding of `cyclicMorphism`. -/
theorem cyclicMorphism_def {k L : ℕ} (base : Fin L → Fin k) :
    cyclicMorphism base = ⟨fun r d ↦ r + base d⟩ :=
  rfl

/-- Block-entry evaluation `(cyclicMorphism base).block r d = r + base d`. -/
@[simp, grind =]
theorem cyclicMorphism_block {k L : ℕ} (base : Fin L → Fin k) (r : Fin k) (d : Fin L) :
    (cyclicMorphism base).block r d = r + base d :=
  rfl

/-- Cyclic shift property: the image of letter `r : Fin k` under `cyclicMorphism base` is
obtained by adding `r` modulo `k` to every letter in the image of `0`. -/
theorem cyclicMorphism_wordBlock_eq_map {k L : ℕ} [NeZero k] (base : Fin L → Fin k) (r : Fin k) :
    (cyclicMorphism base).wordBlock r = ((cyclicMorphism base).wordBlock 0).map (r + ·) := by
  simp [TauCeti.UniformMorphism.wordBlock_def]

/-- A cyclic morphism with `base 0 = 0` is prolongable at `0`. -/
theorem isProlongable_cyclicMorphism_zero {k L : ℕ} [NeZero k] [NeZero L]
    (base : Fin L → Fin k) (h0 : base 0 = 0) :
    (cyclicMorphism base).IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  simp [h0]

/-- Proposed image `01213101314310` of letter `0` for `k = 5` (length `14`). -/
@[reducible] def candidateBase5 : Fin 14 → Fin 5 :=
  ![0, 1, 2, 1, 3, 1, 0, 1, 3, 1, 4, 3, 1, 0]

/-- Candidate `14`-uniform cyclic morphism on `Fin 5` (`sec:bounds`). -/
def candidateMorphism5 : TauCeti.UniformMorphism 14 (Fin 5) :=
  cyclicMorphism candidateBase5

/-- `candidateMorphism5` is prolongable at `0`. -/
theorem isProlongable_candidateMorphism5 : candidateMorphism5.IsProlongable 0 :=
  isProlongable_cyclicMorphism_zero candidateBase5 rfl

/-- Verification of the displayed image of `0` under `candidateMorphism5`. -/
theorem candidateMorphism5_zero_block :
    (candidateMorphism5.wordBlock 0).map Fin.val =
      [0, 1, 2, 1, 3, 1, 0, 1, 3, 1, 4, 3, 1, 0] := by
  simp only [candidateMorphism5, TauCeti.UniformMorphism.wordBlock_def, cyclicMorphism_block,
    zero_add, candidateBase5, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
  decide

/-- Proposed image `01210140` of letter `0` for `k = 6` (length `8`). -/
@[reducible] def candidateBase6 : Fin 8 → Fin 6 :=
  ![0, 1, 2, 1, 0, 1, 4, 0]

/-- Candidate `8`-uniform cyclic morphism on `Fin 6` (`sec:bounds`). -/
def candidateMorphism6 : TauCeti.UniformMorphism 8 (Fin 6) :=
  cyclicMorphism candidateBase6

/-- `candidateMorphism6` is prolongable at `0`. -/
theorem isProlongable_candidateMorphism6 : candidateMorphism6.IsProlongable 0 :=
  isProlongable_cyclicMorphism_zero candidateBase6 rfl

/-- Verification of the displayed image of `0` under `candidateMorphism6`. -/
theorem candidateMorphism6_zero_block :
    (candidateMorphism6.wordBlock 0).map Fin.val = [0, 1, 2, 1, 0, 1, 4, 0] := by
  simp only [candidateMorphism6, TauCeti.UniformMorphism.wordBlock_def, cyclicMorphism_block,
    zero_add, candidateBase6, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
  decide

/-- Proposed image `012520` of letter `0` for `k = 7` (length `6`). -/
@[reducible] def candidateBase7 : Fin 6 → Fin 7 :=
  ![0, 1, 2, 5, 2, 0]

/-- Candidate `6`-uniform cyclic morphism on `Fin 7` (`sec:bounds`). -/
def candidateMorphism7 : TauCeti.UniformMorphism 6 (Fin 7) :=
  cyclicMorphism candidateBase7

/-- `candidateMorphism7` is prolongable at `0`. -/
theorem isProlongable_candidateMorphism7 : candidateMorphism7.IsProlongable 0 :=
  isProlongable_cyclicMorphism_zero candidateBase7 rfl

/-- Verification of the displayed image of `0` under `candidateMorphism7`. -/
theorem candidateMorphism7_zero_block :
    (candidateMorphism7.wordBlock 0).map Fin.val = [0, 1, 2, 5, 2, 0] := by
  simp only [candidateMorphism7, TauCeti.UniformMorphism.wordBlock_def, cyclicMorphism_block,
    zero_add, candidateBase7, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
  decide

/-- Proposed image `012560` of letter `0` for `k = 8` (length `6`). -/
@[reducible] def candidateBase8 : Fin 6 → Fin 8 :=
  ![0, 1, 2, 5, 6, 0]

/-- Candidate `6`-uniform cyclic morphism on `Fin 8` (`sec:bounds`). -/
def candidateMorphism8 : TauCeti.UniformMorphism 6 (Fin 8) :=
  cyclicMorphism candidateBase8

/-- `candidateMorphism8` is prolongable at `0`. -/
theorem isProlongable_candidateMorphism8 : candidateMorphism8.IsProlongable 0 :=
  isProlongable_cyclicMorphism_zero candidateBase8 rfl

/-- Verification of the displayed image of `0` under `candidateMorphism8`. -/
theorem candidateMorphism8_zero_block :
    (candidateMorphism8.wordBlock 0).map Fin.val = [0, 1, 2, 5, 6, 0] := by
  simp only [candidateMorphism8, TauCeti.UniformMorphism.wordBlock_def, cyclicMorphism_block,
    zero_add, candidateBase8, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
  decide

end Papers.arxiv_2609_05780
