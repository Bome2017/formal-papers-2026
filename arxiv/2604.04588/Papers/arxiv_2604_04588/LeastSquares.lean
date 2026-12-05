module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_04588.Defs

/-!
# Additive Consistency, Ranking Compatibility, and Least-Squares Estimators

Formalizes the algebraic structure, ranking compatibility sufficient condition, and exact
least-squares optimality and uniqueness theorems for `arXiv:2604.04588v1`
(`main_19_.tex`, Sections 1--3).

## Main declarations

* `Papers.«arxiv-2604.04588».exists_centered_rankMatrix_of_diag_eq_zero`,
  `Papers.«arxiv-2604.04588».exists_rankMatrix_of_diag_eq_zero`,
  `Papers.«arxiv-2604.04588».isReciprocal_of_diag_eq_zero_of_isAdditivelyConsistent`,
  `Papers.«arxiv-2604.04588».isAdditivelyConsistent_iff_exists_rankMatrix`,
  `Papers.«arxiv-2604.04588».card_two_additivelyConsistent_counterexample`: repaired Section 1.2
  characterization of classical additive consistency for `Fintype.card ι ≠ 2` together with the
  `2 × 2` zero-diagonal counterexample at `Fintype.card ι = 2`.
* `Papers.«arxiv-2604.04588».rankingGap_pos_iff_injective`,
  `Papers.«arxiv-2604.04588».isRankingCompatible_scaleDeformedMatrix`,
  `Papers.«arxiv-2604.04588».isRankingCompatible_scaleDeformedMatrix_sharpness`: Section 1.4
  sufficient condition `2 ‖s‖_∞ < \mathrm{gap}(u)` for ranking compatibility and its boundary
  sharpness.
* `Papers.«arxiv-2604.04588».rankLSObjective_eq_add_sq`,
  `Papers.«arxiv-2604.04588».rankLSObjective_uHatOf_le`,
  `Papers.«arxiv-2604.04588».existsUnique_min_rankLSObjective`: exact Pythagoras decomposition and
  unique least-squares optimality of `\widehat u` (`\label{eq:uhat2}`, `\label{eq:uhat}`).
* `Papers.«arxiv-2604.04588».scaleLSObjective_eq_add_sq`,
  `Papers.«arxiv-2604.04588».scaleLSObjective_sHatOf_le`,
  `Papers.«arxiv-2604.04588».existsUnique_min_scaleLSObjective`: exact Pythagoras decomposition and
  unique least-squares optimality of `\widehat s` (`\label{eq:shat2}`, `\label{eq:shat}`).
* `Papers.«arxiv-2604.04588».frobeniusNorm_sq_rankMatrix`,
  `Papers.«arxiv-2604.04588».frobeniusNorm_sq_scaleMatrix`,
  `Papers.«arxiv-2604.04588».frobeniusNorm_sq_scaleDeformedMatrix`,
  `Papers.«arxiv-2604.04588».antisymmPart_residualMatrix`,
  `Papers.«arxiv-2604.04588».symmRowSum_symmPart_residualMatrix`,
  `Papers.«arxiv-2604.04588».sHat_scaleDeformedMatrix_add`,
  `Papers.«arxiv-2604.04588».residualMatrix_scaleDeformedMatrix_add`: orthogonal Frobenius
  decomposition and structural properties of fitted and residual matrices (`\label{eq:residual}`).

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 1.2--1.7, 2, 3.

## Formalization notes

* Section 1.2 Proposition (`main_19_.tex` lines 182--217) omits the `n ≠ 2` hypothesis; see
  `card_two_additivelyConsistent_counterexample` and `exists_rankMatrix_of_diag_eq_zero`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2604_04588

/-! ### Classical Additive Consistency and Reciprocity (Section 1.2) -/

section AdditiveConsistency

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma reciprocity_of_third_index {A : Matrix ι ι ℝ} (hcons : IsAdditivelyConsistent A)
    {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    A y x = -A x y := by
  have h1 : A z y = A z x + A x y := hcons hxz.symm hxy hyz.symm
  have h2 : A z x = A z y + A y x := hcons hyz.symm hxy.symm hxz.symm
  linarith

/-- Repaired Section 1.2 Proposition: if `Fintype.card ι ≠ 2`, every zero-diagonal real matrix
satisfying classical additive consistency on pairwise distinct triples has the form `u_i - u_j`
for some centered score vector `u`. -/
theorem exists_centered_rankMatrix_of_diag_eq_zero (hcard : Fintype.card ι ≠ 2)
    {A : Matrix ι ι ℝ} (hdiag : ∀ i : ι, A i i = 0) (hcons : IsAdditivelyConsistent A) :
    ∃ u : ι → ℝ, IsCentered u ∧ A = rankMatrix u := by
  classical
  rcases lt_trichotomy (Fintype.card ι) 2 with hlt | heq | hgt
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    refine ⟨0, ?_, ?_⟩
    · simp [isCentered_iff]
    · ext i j
      rw [Subsingleton.elim i j, hdiag j, rankMatrix_apply]
      simp
  · exact (hcard heq).elim
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r⟩ := hne
    have hrec : ∀ ⦃x y : ι⦄, x ≠ y → A y x = -A x y := by
      intro x y hxy
      have hcard2 : 2 < (Finset.univ : Finset ι).card := by simpa using hgt
      have hsub_ne : (Finset.univ \ ({x, y} : Finset ι)).Nonempty := by
        rw [← Finset.card_pos]
        have hs : ({x, y} : Finset ι).card ≤ 2 := Finset.card_le_two
        have hdiff : (Finset.univ \ ({x, y} : Finset ι)).card + ({x, y} : Finset ι).card =
            (Finset.univ : Finset ι).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
        omega
      obtain ⟨z, hz⟩ := hsub_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact reciprocity_of_third_index hcons hxy (Ne.symm hz.2.2) (Ne.symm hz.2.1)
    let v : ι → ℝ := fun i ↦ A i r
    let mean : ℝ := (∑ k : ι, v k) / (Fintype.card ι : ℝ)
    refine ⟨fun i ↦ v i - mean, ?_, ?_⟩
    · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [isCentered_iff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      dsimp only [mean]
      rw [mul_div_cancel₀ _ hn, sub_self]
    · ext i j
      rw [rankMatrix_apply]
      by_cases hij : i = j
      · subst hij
        rw [hdiag i, sub_self]
      · by_cases hir : i = r
        · subst hir
          have hjr : j ≠ i := Ne.symm hij
          have h1 : A i j = -A j i := hrec hjr
          have h2 : A i i = 0 := hdiag i
          dsimp only [v]
          linarith
        · by_cases hjr : j = r
          · subst hjr
            have h2 : A j j = 0 := hdiag j
            dsimp only [v]
            linarith
          · have htri : A i j = A i r + A r j := hcons hir (Ne.symm hjr) hij
            have hsym : A r j = -A j r := hrec hjr
            dsimp only [v]
            linarith

/-- Uncentered form of `exists_centered_rankMatrix_of_diag_eq_zero` matching Section 1.2. -/
theorem exists_rankMatrix_of_diag_eq_zero (hcard : Fintype.card ι ≠ 2)
    {A : Matrix ι ι ℝ} (hdiag : ∀ i : ι, A i i = 0) (hcons : IsAdditivelyConsistent A) :
    ∃ u : ι → ℝ, A = rankMatrix u := by
  obtain ⟨u, _, hu⟩ := exists_centered_rankMatrix_of_diag_eq_zero hcard hdiag hcons
  exact ⟨u, hu⟩

/-- For `Fintype.card ι ≠ 2`, every zero-diagonal additively consistent matrix is reciprocal. -/
theorem isReciprocal_of_diag_eq_zero_of_isAdditivelyConsistent (hcard : Fintype.card ι ≠ 2)
    {A : Matrix ι ι ℝ} (hdiag : ∀ i : ι, A i i = 0) (hcons : IsAdditivelyConsistent A) :
    IsReciprocal A := by
  obtain ⟨u, rfl⟩ := exists_rankMatrix_of_diag_eq_zero hcard hdiag hcons
  exact isReciprocal_rankMatrix u

/-- Full equivalence between zero-diagonal additive consistency and rank-difference matrices when
`Fintype.card ι ≠ 2`. -/
theorem isAdditivelyConsistent_iff_exists_rankMatrix (hcard : Fintype.card ι ≠ 2)
    (A : Matrix ι ι ℝ) :
    ((∀ i : ι, A i i = 0) ∧ IsAdditivelyConsistent A) ↔ ∃ u : ι → ℝ, A = rankMatrix u := by
  refine ⟨fun ⟨hdiag, hcons⟩ ↦ exists_rankMatrix_of_diag_eq_zero hcard hdiag hcons, ?_⟩
  rintro ⟨u, rfl⟩
  refine ⟨fun i ↦ ?_, isAdditivelyConsistent_rankMatrix u⟩
  simp [rankMatrix_apply]

omit [Fintype ι] in
/-- Erratum 1 counterexample at `n = 2`: the `2 × 2` zero-diagonal matrix with off-diagonal entries
`1` and `2` satisfies classical additive consistency on pairwise distinct triples vacuously, yet
is neither reciprocal nor representable as `u_i - u_j`. -/
theorem card_two_additivelyConsistent_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0
    (∀ i : Fin 2, A i i = 0) ∧
      IsAdditivelyConsistent A ∧
      ¬ IsReciprocal A ∧
      ¬ ∃ u : Fin 2 → ℝ, A = rankMatrix u := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [A]
  · intro i j k hij hjk hik
    omega
  · intro hrec
    have h := hrec 0 1
    simp [A] at h
    norm_num at h
  · rintro ⟨u, hu⟩
    have h01 := congrFun (congrFun hu 0) 1
    have h10 := congrFun (congrFun hu 1) 0
    simp [A, rankMatrix_apply] at h01 h10
    linarith

end AdditiveConsistency

/-! ### Ranking Compatibility and Scale-Deformed Decomposition (Sections 1.4 & 1.7) -/

section RankingCompatibility

variable {ι : Type*} [Fintype ι]

private lemma rankingGap_le_zero_of_eq_of_ne {u : ι → ℝ} {i j : ι} (hij : i ≠ j)
    (heq : u i = u j) : rankingGap u ≤ 0 := by
  have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  let e₀ := Fintype.equivFin ι
  let perm := Tuple.sortDesc (u ∘ e₀.symm)
  let a : Fin (Fintype.card ι) := perm.symm (e₀ i)
  let b : Fin (Fintype.card ι) := perm.symm (e₀ j)
  have ha : decreasingScores u a = u i := by simp [decreasingScores_def, e₀, perm, a]
  have hb : decreasingScores u b = u j := by simp [decreasingScores_def, e₀, perm, b]
  have hab_ne : a ≠ b := fun h ↦ hij (e₀.injective (perm.symm.injective h))
  rw [rankingGap_def, dite_eq_left hcard]
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · have ha_sub : a.val < Fintype.card ι - 1 :=
      Nat.lt_sub_of_add_lt (lt_of_le_of_lt hab b.isLt)
    let k : Fin (Fintype.card ι - 1) := ⟨a.val, ha_sub⟩
    have hle := Finset.inf'_le (s := Finset.univ)
      (f := fun m : Fin (Fintype.card ι - 1) ↦
        decreasingScores u ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          decreasingScores u ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
      (Finset.mem_univ k)
    have hsb : decreasingScores u b ≤
        decreasingScores u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ :=
      decreasingScores_antitone u (Fin.mk_le_mk.mpr hab)
    have ha_eq : (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin (Fintype.card ι)) = a := Fin.ext rfl
    rw [ha_eq, ha] at hle
    linarith
  · have hb_sub : b.val < Fintype.card ι - 1 :=
      Nat.lt_sub_of_add_lt (lt_of_le_of_lt hba a.isLt)
    let k : Fin (Fintype.card ι - 1) := ⟨b.val, hb_sub⟩
    have hle := Finset.inf'_le (s := Finset.univ)
      (f := fun m : Fin (Fintype.card ι - 1) ↦
        decreasingScores u ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          decreasingScores u ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
      (Finset.mem_univ k)
    have hsa : decreasingScores u a ≤
        decreasingScores u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ :=
      decreasingScores_antitone u (Fin.mk_le_mk.mpr hba)
    have hb_eq : (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin (Fintype.card ι)) = b := Fin.ext rfl
    rw [hb_eq, hb] at hle
    linarith

/-- Positive `rankingGap u` characterizes strict ordering (`1 < Fintype.card ι` and pairwise
distinct coordinates). -/
theorem rankingGap_pos_iff_injective (u : ι → ℝ) :
    0 < rankingGap u ↔ 1 < Fintype.card ι ∧ Function.Injective u := by
  refine ⟨fun hpos ↦ ⟨?_, fun i j hij ↦ ?_⟩, fun ⟨hcard, hinj⟩ ↦ ?_⟩
  · by_contra hcard
    have hle : rankingGap u ≤ 0 := by rw [rankingGap_def, dite_eq_right hcard]
    linarith
  · by_contra hij_ne
    exact (rankingGap_le_zero_of_eq_of_ne hij_ne hij).not_gt hpos
  · rw [rankingGap_def, dite_eq_left hcard]
    dsimp only
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
      ⟨⟨0, Nat.sub_pos_of_lt hcard⟩, Finset.mem_univ _⟩
      (fun m : Fin (Fintype.card ι - 1) ↦
        decreasingScores u ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          decreasingScores u ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
    rw [hk]
    let a : Fin (Fintype.card ι) := ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩
    let b : Fin (Fintype.card ι) := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
    have hanti : decreasingScores u b ≤ decreasingScores u a :=
      decreasingScores_antitone u (Fin.mk_le_mk.mpr (Nat.le_succ k.val))
    let e₀ := Fintype.equivFin ι
    let perm := Tuple.sortDesc (u ∘ e₀.symm)
    have ha : decreasingScores u a = u (e₀.symm (perm a)) := rfl
    have hb : decreasingScores u b = u (e₀.symm (perm b)) := rfl
    have hab : a ≠ b := Fin.ne_of_lt (Nat.lt_succ_self k.val)
    have hne : decreasingScores u a ≠ decreasingScores u b := by
      rw [ha, hb]
      exact fun h ↦ hab (perm.injective (e₀.symm.injective (hinj h)))
    exact sub_pos.mpr (lt_of_le_of_ne hanti hne.symm)

/-- Section 1.4 Proposition: if `2 ‖s‖_∞ < \mathrm{gap}(u)`, then `scaleDeformedMatrix u s`
is ranking-compatible with `u`. -/
theorem isRankingCompatible_scaleDeformedMatrix {u s : ι → ℝ}
    (hbound : 2 * ‖s‖ < rankingGap u) :
    IsRankingCompatible (scaleDeformedMatrix u s) u := by
  intro i j hij
  have hpos : 0 < rankingGap u := lt_of_le_of_lt (mul_nonneg zero_le_two (norm_nonneg s)) hbound
  have hinj : Function.Injective u := (rankingGap_pos_iff_injective u).mp hpos |>.2
  have hs_sum : |s i + s j| ≤ 2 * ‖s‖ := by
    have hi : |s i| ≤ ‖s‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm s i
    have hj : |s j| ≤ ‖s‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm s j
    linarith [abs_add_le (s i) (s j)]
  rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
  · have hgap : rankingGap u ≤ u j - u i := rankingGap_le_sub_of_lt hlt
    have hs_le : s i + s j ≤ |s i + s j| := le_abs_self _
    have hm_neg : scaleDeformedMatrix u s i j < 0 := by
      rw [scaleDeformedMatrix_apply]
      linarith
    have hu_neg : u i - u j < 0 := sub_neg.mpr hlt
    rw [Real.sign_of_neg hm_neg, Real.sign_of_neg hu_neg]
  · exact (hij (hinj heq)).elim
  · have hgap : rankingGap u ≤ u i - u j := rankingGap_le_sub_of_lt hgt
    have hs_ge : -(s i + s j) ≤ |s i + s j| := neg_le_abs _
    have hm_pos : 0 < scaleDeformedMatrix u s i j := by
      rw [scaleDeformedMatrix_apply]
      linarith
    have hu_pos : 0 < u i - u j := sub_pos.mpr hgt
    rw [Real.sign_of_pos hm_pos, Real.sign_of_pos hu_pos]

omit [Fintype ι] in
/-- Boundary sharpness of `isRankingCompatible_scaleDeformedMatrix`: when
`2 ‖s‖_∞ = \mathrm{gap}(u)`, strict preference can collapse to a tie so ranking compatibility
fails. -/
theorem isRankingCompatible_scaleDeformedMatrix_sharpness :
    ∃ u s : Fin 4 → ℝ,
      IsCentered u ∧ IsCentered s ∧
      2 * ‖s‖ = rankingGap u ∧
      ¬ IsRankingCompatible (scaleDeformedMatrix u s) u := by
  let u : Fin 4 → ℝ := ![0.3, 0.1, -0.1, -0.3]
  let s : Fin 4 → ℝ := ![-0.1, -0.1, 0.1, 0.1]
  refine ⟨u, s, ?_, ?_, ?_, ?_⟩
  · simp [isCentered_iff, u, Fin.sum_univ_four]
  · simp [isCentered_iff, s, Fin.sum_univ_four]
  · have hu_anti : Antitone u := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [u] <;> norm_num
    have hcard : 1 < Fintype.card (Fin 4) := by norm_num
    have hgap : rankingGap u = 0.2 := by
      rw [rankingGap_def, dite_eq_left hcard]
      dsimp only
      refine le_antisymm ?_ ?_
      · have hle := Finset.inf'_le (s := Finset.univ)
          (f := fun m : Fin (Fintype.card (Fin 4) - 1) ↦
            decreasingScores u ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
              decreasingScores u ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
          (Finset.mem_univ ⟨0, by decide⟩)
        rw [decreasingScores_of_antitone hu_anti, decreasingScores_of_antitone hu_anti] at hle
        have h0 : u (Fin.cast (Fintype.card_fin 4) ⟨0, by decide⟩) -
            u (Fin.cast (Fintype.card_fin 4) ⟨1, by decide⟩) = 0.2 := by
          norm_num [u]
        linarith
      · refine Finset.le_inf' _ _ fun k _ ↦ ?_
        rw [decreasingScores_of_antitone hu_anti, decreasingScores_of_antitone hu_anti]
        fin_cases k <;> norm_num [u]
    have hnorm : ‖s‖ = 0.1 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        fin_cases i <;> norm_num [s]
      · have h0 := norm_le_pi_norm s 0
        rw [Real.norm_eq_abs] at h0
        linarith [show s 0 = -0.1 from rfl, neg_abs_le (s 0)]
    rw [hgap, hnorm]
    norm_num
  · intro hcompat
    have h01 := hcompat (by decide : (0 : Fin 4) ≠ 1)
    have hm01 : scaleDeformedMatrix u s 0 1 = 0 := by
      rw [scaleDeformedMatrix_apply]
      norm_num [u, s]
    have hu01 : u 0 - u 1 = 0.2 := by norm_num [u]
    rw [hm01, hu01, Real.sign_zero, Real.sign_of_pos (by norm_num)] at h01
    norm_num at h01

end RankingCompatibility

/-! ### Antisymmetric/Symmetric Decomposition and Least-Squares Optimality (Sections 2 & 3) -/

section LeastSquaresOptimality

/-- The antisymmetric part of `u_i - u_j + s_i + s_j + E_{ij}` is
`rankMatrix u + antisymmPart E`. -/
theorem antisymmPart_scaleDeformedMatrix_add {ι : Type*} (u s : ι → ℝ) (E : Matrix ι ι ℝ) :
    antisymmPart (scaleDeformedMatrix u s + E) = rankMatrix u + antisymmPart E := by
  ext i j
  simp [antisymmPart_apply, scaleDeformedMatrix_apply, rankMatrix_apply]
  ring

/-- The symmetric part of `u_i - u_j + s_i + s_j + E_{ij}` is `scaleMatrix s + symmPart E`. -/
theorem symmPart_scaleDeformedMatrix_add {ι : Type*} (u s : ι → ℝ) (E : Matrix ι ι ℝ) :
    symmPart (scaleDeformedMatrix u s + E) = scaleMatrix s + symmPart E := by
  ext i j
  simp [symmPart_apply, scaleDeformedMatrix_apply, scaleMatrix_apply]
  ring

variable {ι : Type*} [Fintype ι]

/-- Under the additive scale-deformed model `X = M^{\mathrm{sd}}(u, s) + E` with centered `u`,
the latent ranking estimator recovers `u + \widehat u(E)`. -/
theorem uHat_scaleDeformedMatrix_add {u : ι → ℝ} (hu : IsCentered u) (s : ι → ℝ)
    (E : Matrix ι ι ℝ) :
    uHat (scaleDeformedMatrix u s + E) = u + uHat E := by
  by_cases hcard : Fintype.card ι = 0
  · rw [Fintype.card_eq_zero_iff] at hcard
    ext i
    exact (IsEmpty.false i).elim
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    ext i
    simp only [Pi.add_apply, uHat_apply, antisymmPart_scaleDeformedMatrix_add, Matrix.add_apply,
      rankMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, (isCentered_iff u).mp hu, sub_zero, add_div]
    rw [mul_div_cancel_left₀ _ hn]

omit [Fintype ι] in
private lemma sq_sum_sub_eq_two_mul_card {κ : Type*} [Fintype κ] {d : κ → ℝ}
    (hd : ∑ i : κ, d i = 0) :
    ∑ i : κ, ∑ j : κ, (d i - d j) ^ 2 = 2 * (Fintype.card κ : ℝ) * ∑ i : κ, d i ^ 2 := by
  have hexp : ∀ i j : κ, (d i - d j) ^ 2 = d i ^ 2 - 2 * (d i * d j) + d j ^ 2 := fun i j ↦ by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- Exact Pythagoras identity for the latent ranking least-squares objective (`\label{eq:uhat2}`,
`\label{eq:uhat}`): for any reciprocal matrix `K` and centered `u`,
`\Phi(u) = \Phi(\widehat u) + 2n \sum_i (u_i - \widehat u_i)^2`. -/
theorem rankLSObjective_eq_add_sq [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : IsReciprocal K)
    {u : ι → ℝ} (hu : IsCentered u) :
    rankLSObjective K u =
      rankLSObjective K (uHatOf K) +
        2 * (Fintype.card ι : ℝ) * ∑ i : ι, (u i - uHatOf K i) ^ 2 := by
  by_cases hcard : Fintype.card ι = 0
  · rw [Fintype.card_eq_zero_iff] at hcard
    simp [rankLSObjective_def]
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    let u0 := uHatOf K
    let d : ι → ℝ := fun i ↦ u i - u0 i
    have hu0 : ∑ i : ι, u0 i = 0 := sum_uHatOf_eq_zero hK
    have hd : ∑ i : ι, d i = 0 := by
      simp only [d, Finset.sum_sub_distrib, (isCentered_iff u).mp hu, hu0, sub_zero]
    have hrow : ∀ i : ι, ∑ j : ι, K i j = (Fintype.card ι : ℝ) * u0 i := by
      intro i
      simp only [u0, uHatOf_apply]
      rw [mul_div_cancel₀ _ hn]
    have hcol : ∀ j : ι, ∑ i : ι, K i j = -((Fintype.card ι : ℝ) * u0 j) := by
      intro j
      have hswap : ∑ i : ι, K i j = ∑ i : ι, -K j i := Finset.sum_congr rfl fun i _ ↦ by
        have h := hK j i
        linarith
      rw [hswap, Finset.sum_neg_distrib, hrow j]
    have hterm : ∀ i j : ι,
        (if i ≠ j then (K i j - (u i - u j)) ^ 2 else 0) =
          (if i ≠ j then (K i j - (u0 i - u0 j)) ^ 2 else 0) -
            2 * ((K i j - u0 i + u0 j) * (d i - d j)) + (d i - d j) ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [d]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, d]
        ring
    have hcross : ∑ i : ι, ∑ j : ι, (K i j - u0 i + u0 j) * (d i - d j) = 0 := by
      have hexp : ∀ i j : ι,
          (K i j - u0 i + u0 j) * (d i - d j) =
            (K i j * d i - K i j * d j) - (u0 i * d i + u0 j * d j) +
              (u0 i * d j + u0 j * d i) :=
        fun i j ↦ by ring
      have s1 : ∑ i : ι, ∑ j : ι, K i j * d i =
          (Fintype.card ι : ℝ) * ∑ i : ι, u0 i * d i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, hrow i]
        ring
      have s2 : ∑ i : ι, ∑ j : ι, K i j * d j =
          -((Fintype.card ι : ℝ) * ∑ j : ι, u0 j * d j) := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, hcol j]
        ring
      have s3 : ∑ i : ι, ∑ j : ι, u0 i * d i =
          (Fintype.card ι : ℝ) * ∑ i : ι, u0 i * d i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have s4 : ∑ i : ι, ∑ j : ι, u0 i * d j = 0 := by
        have h : ∀ i : ι, ∑ j : ι, u0 i * d j = 0 := fun i ↦ by
          rw [← Finset.mul_sum, hd, mul_zero]
        simp [h]
      have s5 : ∑ i : ι, ∑ j : ι, u0 j * d i = 0 := by
        have h : ∀ i : ι, ∑ j : ι, u0 j * d i = 0 := fun i ↦ by
          rw [← Finset.sum_mul, hu0, zero_mul]
        simp [h]
      have s6 : ∑ i : ι, ∑ j : ι, u0 j * d j =
          (Fintype.card ι : ℝ) * ∑ i : ι, u0 i * d i := by
        rw [Finset.sum_comm]
        exact s3
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        s1, s2, s3, s4, s5, s6]
      ring
    rw [rankLSObjective_def, rankLSObjective_def]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
      mul_zero, sub_zero, sq_sum_sub_eq_two_mul_card hd]
    rfl

/-- Optimality of `uHatOf K` among centered vectors for any reciprocal matrix `K`. -/
theorem rankLSObjective_uHatOf_le [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : IsReciprocal K)
    {u : ι → ℝ} (hu : IsCentered u) :
    rankLSObjective K (uHatOf K) ≤ rankLSObjective K u := by
  rw [rankLSObjective_eq_add_sq hK hu]
  have hnonneg : 0 ≤ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, (u i - uHatOf K i) ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Strict optimality of `uHatOf K` whenever `u ≠ uHatOf K`. -/
theorem rankLSObjective_uHatOf_lt_of_ne [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : IsReciprocal K)
    {u : ι → ℝ} (hu : IsCentered u) (hne : u ≠ uHatOf K) :
    rankLSObjective K (uHatOf K) < rankLSObjective K u := by
  have hex : ∃ i : ι, u i ≠ uHatOf K i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos_card : 0 < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hpos_sum : 0 < ∑ i : ι, (u i - uHatOf K i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
  rw [rankLSObjective_eq_add_sq hK hu]
  have hpos : 0 < 2 * (Fintype.card ι : ℝ) * ∑ i : ι, (u i - uHatOf K i) ^ 2 :=
    mul_pos (mul_pos two_pos hpos_card) hpos_sum
  linarith

/-- Sections 2.3 & 3.3 Proposition (`\label{eq:uhat2}`, `\label{eq:uhat}`): `uHat X` is the unique
centered least-squares estimator minimizing `\Phi(u)` on `K = \mathrm{antisymmPart}(X)`. -/
theorem existsUnique_min_rankLSObjective [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ∃! u : ι → ℝ, IsCentered u ∧
      ∀ v : ι → ℝ, IsCentered v →
        rankLSObjective (antisymmPart X) u ≤ rankLSObjective (antisymmPart X) v := by
  refine ⟨uHat X, ⟨sum_uHat_eq_zero X, fun v hv ↦ ?_⟩, fun u ⟨hu, hmin⟩ ↦ ?_⟩
  · exact rankLSObjective_uHatOf_le (isReciprocal_antisymmPart X) hv
  · by_contra hne
    have hlt := rankLSObjective_uHatOf_lt_of_ne (isReciprocal_antisymmPart X) hu hne
    have hle := hmin (uHat X) (sum_uHat_eq_zero X)
    exact hlt.not_ge hle

omit [Fintype ι] in
private lemma sum_offDiag_add_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℝ}
    (hd : ∑ i : κ, d i = 0) :
    ∑ i : κ, ∑ j : κ, (if i ≠ j then (d i + d j) ^ 2 else 0) =
      2 * ((Fintype.card κ : ℝ) - 2) * ∑ i : κ, d i ^ 2 := by
  have hsplit : ∀ i j : κ,
      (if i ≠ j then (d i + d j) ^ 2 else 0) =
        (d i + d j) ^ 2 - (if j = i then (d i + d j) ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hfull : ∑ i : κ, ∑ j : κ, (d i + d j) ^ 2 =
      2 * (Fintype.card κ : ℝ) * ∑ i : κ, d i ^ 2 := by
    have hexp : ∀ i j : κ, (d i + d j) ^ 2 = d i ^ 2 + 2 * (d i * d j) + d j ^ 2 :=
      fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have hdiag : ∑ i : κ, ∑ j : κ, (if j = i then (d i + d j) ^ 2 else 0) =
      4 * ∑ i : κ, d i ^ 2 := by
    have hrow : ∀ i : κ, ∑ j : κ, (if j = i then (d i + d j) ^ 2 else 0) = 4 * d i ^ 2 := by
      intro i
      rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ (d i + d j) ^ 2)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hrow, ← Finset.mul_sum]
  rw [hfull, hdiag]
  ring

/-- Exact Pythagoras identity for the scale-deformation least-squares objective (`\label{eq:shat2}`,
`\label{eq:shat}`): for `2 < Fintype.card ι`, any symmetric matrix `H`, and any centered `s`,
`\Psi(s) = \Psi(\widehat s) + 2(n - 2) \sum_i (s_i - \widehat s_i)^2`. -/
theorem scaleLSObjective_eq_add_sq [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {s : ι → ℝ} (hs : IsCentered s) :
    scaleLSObjective H s =
      scaleLSObjective H (sHatOf H) +
        2 * ((Fintype.card ι : ℝ) - 2) * ∑ i : ι, (s i - sHatOf H i) ^ 2 := by
  have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  let s0 := sHatOf H
  let d : ι → ℝ := fun i ↦ s i - s0 i
  have hs0 : ∑ i : ι, s0 i = 0 := sum_sHatOf_eq_zero H
  have hd : ∑ i : ι, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, (isCentered_iff s).mp hs, hs0, sub_zero]
  have hres_row : ∀ i : ι,
      ∑ j : ι, (if i ≠ j then H i j - (s0 i + s0 j) else 0) = symmRowSumMean H := by
    intro i
    have hsplit : ∀ j : ι,
        (if i ≠ j then H i j - (s0 i + s0 j) else 0) =
          (if j ≠ i then H i j else 0) -
            ((s0 i + s0 j) - (if j = i then s0 i + s0 j else 0)) := by
      intro j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ j : ι, (if j ≠ i then H i j else 0) = symmRowSum H i := rfl
    have h2 : ∑ j : ι, (s0 i + s0 j) = (Fintype.card ι : ℝ) * s0 i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs0, add_zero]
    have h3 : ∑ j : ι, (if j = i then s0 i + s0 j else 0) = 2 * s0 i := by
      rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ s0 i + s0 j)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    have hs0_mul : ((Fintype.card ι : ℝ) - 2) * s0 i = symmRowSum H i - symmRowSumMean H := by
      simp only [s0, sHatOf_apply]
      rw [mul_div_cancel₀ _ hn2]
    rw [h1, h2, h3]
    linarith
  have hres_col : ∀ j : ι,
      ∑ i : ι, (if i ≠ j then H i j - (s0 i + s0 j) else 0) = symmRowSumMean H := by
    intro j
    have hsym : ∀ i : ι,
        (if i ≠ j then H i j - (s0 i + s0 j) else 0) =
          (if j ≠ i then H j i - (s0 j + s0 i) else 0) := by
      intro i
      have hij : H i j = H j i := (hH.apply i j).symm
      by_cases hne : i = j
      · subst hne
        simp
      · simp [hne, Ne.symm hne, hij, add_comm]
    simp_rw [hsym]
    exact hres_row j
  have hcross : ∑ i : ι, ∑ j : ι,
      (if i ≠ j then (H i j - (s0 i + s0 j)) * (d i + d j) else 0) = 0 := by
    have hsplit : ∀ i j : ι,
        (if i ≠ j then (H i j - (s0 i + s0 j)) * (d i + d j) else 0) =
          (if i ≠ j then H i j - (s0 i + s0 j) else 0) * d i +
            (if i ≠ j then H i j - (s0 i + s0 j) else 0) * d j := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have p1 : ∑ i : ι, ∑ j : ι, (if i ≠ j then H i j - (s0 i + s0 j) else 0) * d i = 0 := by
      have hrow : ∀ i : ι,
          ∑ j : ι, (if i ≠ j then H i j - (s0 i + s0 j) else 0) * d i =
            symmRowSumMean H * d i := by
        intro i
        rw [← Finset.sum_mul, hres_row i]
      simp_rw [hrow, ← Finset.mul_sum, hd, mul_zero]
    have p2 : ∑ i : ι, ∑ j : ι, (if i ≠ j then H i j - (s0 i + s0 j) else 0) * d j = 0 := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : ι,
          ∑ i : ι, (if i ≠ j then H i j - (s0 i + s0 j) else 0) * d j =
            symmRowSumMean H * d j := by
        intro j
        rw [← Finset.sum_mul, hres_col j]
      simp_rw [hcol, ← Finset.mul_sum, hd, mul_zero]
    rw [p1, p2, add_zero]
  have hterm : ∀ i j : ι,
      (if i ≠ j then (H i j - (s i + s j)) ^ 2 else 0) =
        (if i ≠ j then (H i j - (s0 i + s0 j)) ^ 2 else 0) -
          2 * (if i ≠ j then (H i j - (s0 i + s0 j)) * (d i + d j) else 0) +
          (if i ≠ j then (d i + d j) ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, d]; ring
  rw [scaleLSObjective_def, scaleLSObjective_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
    mul_zero, sub_zero, sum_offDiag_add_sq hd]
  rfl

/-- Optimality of `sHatOf H` among centered vectors for any symmetric matrix `H` when
`2 < Fintype.card ι`. -/
theorem scaleLSObjective_sHatOf_le [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {s : ι → ℝ} (hs : IsCentered s) :
    scaleLSObjective H (sHatOf H) ≤ scaleLSObjective H s := by
  rw [scaleLSObjective_eq_add_sq hcard hH hs]
  have hn2 : 0 ≤ (Fintype.card ι : ℝ) - 2 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hnonneg : 0 ≤ 2 * ((Fintype.card ι : ℝ) - 2) * ∑ i : ι, (s i - sHatOf H i) ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two hn2) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Strict optimality of `sHatOf H` whenever `s ≠ sHatOf H` and `2 < Fintype.card ι`. -/
theorem scaleLSObjective_sHatOf_lt_of_ne [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {s : ι → ℝ} (hs : IsCentered s) (hne : s ≠ sHatOf H) :
    scaleLSObjective H (sHatOf H) < scaleLSObjective H s := by
  have hex : ∃ i : ι, s i ≠ sHatOf H i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hn2 : 0 < (Fintype.card ι : ℝ) - 2 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hpos_sum : 0 < ∑ i : ι, (s i - sHatOf H i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
  rw [scaleLSObjective_eq_add_sq hcard hH hs]
  have hpos : 0 < 2 * ((Fintype.card ι : ℝ) - 2) * ∑ i : ι, (s i - sHatOf H i) ^ 2 :=
    mul_pos (mul_pos two_pos hn2) hpos_sum
  linarith

/-- Sections 2.4 & 3.4 Proposition (`\label{eq:shat2}`, `\label{eq:shat}`): when
`2 < Fintype.card ι`, `sHat X` is the unique centered least-squares estimator minimizing `\Psi(s)`
on `H = \mathrm{symmPart}(X)`. -/
theorem existsUnique_min_scaleLSObjective [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    (X : Matrix ι ι ℝ) :
    ∃! s : ι → ℝ, IsCentered s ∧
      ∀ t : ι → ℝ, IsCentered t →
        scaleLSObjective (symmPart X) s ≤ scaleLSObjective (symmPart X) t := by
  refine ⟨sHat X, ⟨sum_sHat_eq_zero X, fun t ht ↦ ?_⟩, fun s ⟨hs, hmin⟩ ↦ ?_⟩
  · exact scaleLSObjective_sHatOf_le hcard (isSymm_symmPart X) ht
  · by_contra hne
    have hlt := scaleLSObjective_sHatOf_lt_of_ne hcard (isSymm_symmPart X) hs hne
    have hle := hmin (sHat X) (sum_sHat_eq_zero X)
    exact hlt.not_ge hle

end LeastSquaresOptimality

/-! ### Frobenius Norms and Residual Structure (Sections 2.5, 3.5 & 4.6) -/

section FrobeniusAndResiduals

variable {ι : Type*} [Fintype ι]

/-- Squared Frobenius norm of `rankMatrix u` for a centered score vector `u`:
`\|U\|_F^2 = 2n \sum_i u_i^2`. -/
theorem frobeniusNorm_sq_rankMatrix {u : ι → ℝ} (hu : IsCentered u) :
    frobeniusNorm (rankMatrix u) ^ 2 = 2 * (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 := by
  rw [frobeniusNorm_sq]
  simp only [rankMatrix_apply]
  exact sq_sum_sub_eq_two_mul_card ((isCentered_iff u).mp hu)

/-- Squared Frobenius norm of `scaleMatrix s` for a centered scale-deformation vector `s`:
`\|S\|_F^2 = 2n \sum_i s_i^2`. -/
theorem frobeniusNorm_sq_scaleMatrix {s : ι → ℝ} (hs : IsCentered s) :
    frobeniusNorm (scaleMatrix s) ^ 2 = 2 * (Fintype.card ι : ℝ) * ∑ i : ι, s i ^ 2 := by
  rw [frobeniusNorm_sq]
  simp only [scaleMatrix_apply]
  have hexp : ∀ i j : ι, (s i + s j) ^ 2 = s i ^ 2 + 2 * (s i * s j) + s j ^ 2 :=
    fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, (isCentered_iff s).mp hs]
  simp only [mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- Orthogonal Pythagoras decomposition of the scale-deformed matrix in Frobenius norm for
centered vectors `u` and `s`: `\|M^{\mathrm{sd}}(u, s)\|_F^2 = \|U\|_F^2 + \|S\|_F^2`. -/
theorem frobeniusNorm_sq_scaleDeformedMatrix {u s : ι → ℝ} (hu : IsCentered u)
    (hs : IsCentered s) :
    frobeniusNorm (scaleDeformedMatrix u s) ^ 2 =
      frobeniusNorm (rankMatrix u) ^ 2 + frobeniusNorm (scaleMatrix s) ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq_rankMatrix hu, frobeniusNorm_sq_scaleMatrix hs]
  simp only [scaleDeformedMatrix_apply]
  have hexp : ∀ i j : ι,
      (u i - u j + s i + s j) ^ 2 =
        (u i - u j) ^ 2 + 2 * ((u i - u j) * (s i + s j)) + (s i + s j) ^ 2 :=
    fun i j ↦ by ring
  have hcross : ∑ i : ι, ∑ j : ι, (u i - u j) * (s i + s j) = 0 := by
    have hneg : ∀ i j : ι, (u i - u j) * (s i + s j) = -((u j - u i) * (s j + s i)) :=
      fun i j ↦ by ring
    have hswap : ∑ i : ι, ∑ j : ι, (u i - u j) * (s i + s j) =
        -∑ i : ι, ∑ j : ι, (u i - u j) * (s i + s j) := by
      conv_lhs =>
        arg 2; ext i; arg 2; ext j
        rw [hneg i j]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
    linarith
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hu2 : ∑ i : ι, ∑ j : ι, (u i - u j) ^ 2 = 2 * (Fintype.card ι : ℝ) * ∑ i : ι, u i ^ 2 :=
    sq_sum_sub_eq_two_mul_card ((isCentered_iff u).mp hu)
  have hs2 : ∑ i : ι, ∑ j : ι, (s i + s j) ^ 2 = 2 * (Fintype.card ι : ℝ) * ∑ i : ι, s i ^ 2 := by
    simpa only [scaleMatrix_apply] using
      (frobeniusNorm_sq (scaleMatrix s)).symm.trans (frobeniusNorm_sq_scaleMatrix hs)
  rw [hu2, hs2]

/-- The antisymmetric part of `residualMatrix X` is `antisymmPart X - rankMatrix (uHat X)`. -/
theorem antisymmPart_residualMatrix [DecidableEq ι] (X : Matrix ι ι ℝ) :
    antisymmPart (residualMatrix X) = antisymmPart X - rankMatrix (uHat X) := by
  ext i j
  simp [antisymmPart_apply, residualMatrix_apply, rankMatrix_apply]
  ring

/-- The antisymmetric part of `residualMatrix X` has vanishing row sums
(`\widehat u(\widehat E) = 0`). -/
theorem uHatOf_antisymmPart_residualMatrix [DecidableEq ι] (X : Matrix ι ι ℝ) :
    uHatOf (antisymmPart (residualMatrix X)) = 0 := by
  by_cases hcard : Fintype.card ι = 0
  · rw [Fintype.card_eq_zero_iff] at hcard
    ext i
    exact (IsEmpty.false i).elim
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    ext i
    simp only [uHatOf_apply, antisymmPart_residualMatrix, Matrix.sub_apply, rankMatrix_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      (isCentered_iff (uHat X)).mp (sum_uHat_eq_zero X), sub_zero, Pi.zero_apply]
    have hrow : ∑ j : ι, antisymmPart X i j = (Fintype.card ι : ℝ) * uHat X i := by
      simp only [uHat_apply]
      rw [mul_div_cancel₀ _ hn]
    rw [hrow, sub_self, zero_div]

/-- For `2 < Fintype.card ι`, every row of `symmPart (residualMatrix X)` has constant off-diagonal
sum equal to `symmRowSumMean (symmPart X)`, so `sHat (residualMatrix X) = 0`. -/
theorem symmRowSum_symmPart_residualMatrix [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    (X : Matrix ι ι ℝ) (i : ι) :
    symmRowSum (symmPart (residualMatrix X)) i = symmRowSumMean (symmPart X) := by
  have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hentry : ∀ a b : ι,
      symmPart (residualMatrix X) a b = symmPart X a b - (sHat X a + sHat X b) := by
    intro a b
    simp [symmPart_apply, residualMatrix_apply]
    ring
  rw [symmRowSum_def]
  simp_rw [hentry]
  have hsplit : ∀ j : ι,
      (if j ≠ i then symmPart X i j - (sHat X i + sHat X j) else 0) =
        (if j ≠ i then symmPart X i j else 0) -
          ((sHat X i + sHat X j) - (if j = i then sHat X i + sHat X j else 0)) := by
    intro j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ j : ι, (if j ≠ i then symmPart X i j else 0) = symmRowSum (symmPart X) i := rfl
  have h2 : ∑ j : ι, (sHat X i + sHat X j) = (Fintype.card ι : ℝ) * sHat X i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sum_sHat_eq_zero X, add_zero]
  have h3 : ∑ j : ι, (if j = i then sHat X i + sHat X j else 0) = 2 * sHat X i := by
    rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ sHat X i + sHat X j)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hs_mul : ((Fintype.card ι : ℝ) - 2) * sHat X i =
      symmRowSum (symmPart X) i - symmRowSumMean (symmPart X) := by
    simp only [sHat_apply]
    rw [mul_div_cancel₀ _ hn2]
  rw [h1, h2, h3]
  linarith

/-- Applying the scale-deformation estimator to `residualMatrix X` yields `0` when
`2 < Fintype.card ι`. -/
theorem sHat_residualMatrix [DecidableEq ι] (hcard : 2 < Fintype.card ι) (X : Matrix ι ι ℝ) :
    sHat (residualMatrix X) = 0 := by
  ext i
  rw [sHat_apply]
  have hrow : ∀ j : ι,
      symmRowSum (symmPart (residualMatrix X)) j = symmRowSumMean (symmPart X) :=
    symmRowSum_symmPart_residualMatrix hcard X
  have hmean : symmRowSumMean (symmPart (residualMatrix X)) = symmRowSumMean (symmPart X) := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [symmRowSumMean_def, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
  rw [hrow i, hmean, sub_self, zero_div]
  rfl

/-- Under the additive scale-deformed model `X = M^{\mathrm{sd}}(u, s) + E` with centered
`s` and `2 < Fintype.card ι`, the scale-deformation estimator recovers `s + \widehat s(E)`. -/
theorem sHat_scaleDeformedMatrix_add [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    (u : ι → ℝ) {s : ι → ℝ} (hs : IsCentered s) (E : Matrix ι ι ℝ) :
    sHat (scaleDeformedMatrix u s + E) = s + sHat E := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hsymm : symmPart (scaleDeformedMatrix u s + E) = scaleMatrix s + symmPart E :=
    symmPart_scaleDeformedMatrix_add u s E
  have hrowS : ∀ i : ι, symmRowSum (scaleMatrix s) i = ((Fintype.card ι : ℝ) - 2) * s i := by
    intro i
    rw [symmRowSum_def]
    have hsplit : ∀ j : ι,
        (if j ≠ i then scaleMatrix s i j else 0) =
          (s i + s j) - (if j = i then s i + s j else 0) := by
      intro j
      by_cases hij : j = i <;> simp [scaleMatrix_apply, hij]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, (isCentered_iff s).mp hs, add_zero]
    rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ s i + s j)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hrow : ∀ i : ι,
      symmRowSum (symmPart (scaleDeformedMatrix u s + E)) i =
        ((Fintype.card ι : ℝ) - 2) * s i + symmRowSum (symmPart E) i := by
    intro i
    rw [hsymm, symmRowSum_def, symmRowSum_def, ← hrowS i, symmRowSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hmean :
      symmRowSumMean (symmPart (scaleDeformedMatrix u s + E)) = symmRowSumMean (symmPart E) := by
    rw [symmRowSumMean_def, symmRowSumMean_def]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, (isCentered_iff s).mp hs, mul_zero,
      zero_add]
  ext i
  simp only [Pi.add_apply, sHat_apply, hrow i, hmean]
  have hsub : ((Fintype.card ι : ℝ) - 2) * s i + symmRowSum (symmPart E) i -
      symmRowSumMean (symmPart E) =
      ((Fintype.card ι : ℝ) - 2) * s i +
        (symmRowSum (symmPart E) i - symmRowSumMean (symmPart E)) := by
    ring
  rw [hsub, add_div, mul_div_cancel_left₀ _ hn2]

/-- Invariance of `residualMatrix` under adding a centered scale-deformed matrix
`scaleDeformedMatrix u s` (`2 < Fintype.card ι`). -/
theorem residualMatrix_scaleDeformedMatrix_add [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    {u s : ι → ℝ} (hu : IsCentered u) (hs : IsCentered s) (E : Matrix ι ι ℝ) :
    residualMatrix (scaleDeformedMatrix u s + E) = residualMatrix E := by
  ext i j
  rw [residualMatrix_apply, residualMatrix_apply, Matrix.add_apply, scaleDeformedMatrix_apply,
    uHat_scaleDeformedMatrix_add hu s E, sHat_scaleDeformedMatrix_add hcard u hs E]
  simp only [Pi.add_apply]
  ring

end FrobeniusAndResiduals

end Papers.arxiv_2604_04588
