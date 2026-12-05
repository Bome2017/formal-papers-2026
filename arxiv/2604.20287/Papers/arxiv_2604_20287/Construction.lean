module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20287.Partition

/-!
# Piecewise Affine Deformation, Piecewise Constant Strain, and Rank-One Compatibility

This module formalizes Section 2.2 and the rank-one compatibility equations of Section 2.3 in
Scardia and Tolotti (`arXiv:2604.20287`):
- the piecewise affine deformation `deformSquare` and piecewise constant strain `strainSquare` on
  each translated dyadic square `Q_i^k`;
- the global piecewise affine deformation `globalDeformGen`, piecewise constant strain field
  `dislocationStrainGen` (and specialization `dislocationStrain`), and relatively closed singular
  set `singularSetGen` (`singularSet`) on `\Omega = [-L, L] \times [-2L, 0]`;
- the rank-one compatibility condition along `\Sigma_1 \cap \Sigma_2` (Eq. (13)) and the special
  case `e_1 \in \{b_1, b_2\}` (Remark 2).

## Main declarations

* `dyadicShellIndex`, `dyadicShellIndex_spec`: explicit closed-form dyadic shell index
  `n \in \{1, \dots, \bar n\}`.
* `deformSquare`, `strainSquare`: local piecewise affine deformation and constant gradient on
  `Q_i^k`.
* `rawSingularSetGen`, `singularSetGen`, `rawSingularSet`, `singularSet`: dislocation core
  boundary set `S` and closedness proofs.
* `dislocationStrainGen`, `dislocationStrain`, `globalDeformGen`: global piecewise constant strain
  and piecewise affine deformation.
* `rankOneCompatibility_at_rTarget`, `gradDeltaB_tangential_match_at_rTarget`: rank-one
  compatibility across `\Sigma_1 \cap \Sigma_2` (Eq. (13)).
* `remark3_twoStrip_compatibility`, `remark3_singleStrip_compatibility`,
  `remark3_literal_discrepancy`: analysis of Remark 2 (`e_1 \in \{b_1, b_2\}`).

## Source correspondence

* `main.tex`, Section 2.2 (Eq. (12)), Section 2.3 (Eqs. (13)--(14), Remark 2).
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set
open scoped Matrix

/-- Closed-form dyadic shell index `n \in \{1, \dots, \bar n\}` such that `r_{n-1} \le s \le r_n`
whenever `r_0 \le s \le 2^{\bar n} r_0`. -/
noncomputable def dyadicShellIndex (r₀ : ℝ) (nBar : ℕ) (s : ℝ) : ℕ :=
  max 1 (min (Nat.floor (Real.logb 2 (s / r₀)) + 1) nBar)

theorem dyadicShellIndex_spec {r₀ : ℝ} (hr₀ : 0 < r₀) {nBar : ℕ} (hnBar : 1 ≤ nBar)
    {s : ℝ} (hs0 : r₀ ≤ s) (hsn : s ≤ dyadicRadius r₀ nBar) :
    let n := dyadicShellIndex r₀ nBar s
    1 ≤ n ∧ n ≤ nBar ∧ dyadicRadius r₀ (n - 1) ≤ s ∧ s ≤ dyadicRadius r₀ n := by
  set m := Nat.floor (Real.logb 2 (s / r₀))
  have hq1 : 1 ≤ s / r₀ := (one_le_div hr₀).mpr hs0
  have hqpos : 0 < s / r₀ := lt_of_lt_of_le zero_lt_one hq1
  have hlog_nonneg : 0 ≤ Real.logb 2 (s / r₀) := Real.logb_nonneg one_lt_two hq1
  have hm_le : (m : ℝ) ≤ Real.logb 2 (s / r₀) := Nat.floor_le hlog_nonneg
  have hm_gt : Real.logb 2 (s / r₀) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2m_le : (2 : ℝ) ^ m ≤ s / r₀ := by
    calc
      (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 (s / r₀) := Real.rpow_le_rpow_of_exponent_le one_le_two hm_le
      _ = s / r₀ := Real.rpow_logb zero_lt_two (by norm_num) hqpos
  have hlt_2m1 : s / r₀ < (2 : ℝ) ^ (m + 1) := by
    calc
      s / r₀ = (2 : ℝ) ^ Real.logb 2 (s / r₀) :=
        (Real.rpow_logb zero_lt_two (by norm_num) hqpos).symm
      _ < (2 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm_gt
      _ = (2 : ℝ) ^ (m + 1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]
  have hrad_m : dyadicRadius r₀ m ≤ s := by
    have hmul : (2 : ℝ) ^ m * r₀ ≤ s := (le_div_iff₀ hr₀).mp h2m_le
    exact hmul
  have hrad_m1 : s < dyadicRadius r₀ (m + 1) := by
    have hmul : s < (2 : ℝ) ^ (m + 1) * r₀ := (div_lt_iff₀ hr₀).mp hlt_2m1
    exact hmul
  have hmin_ge : 1 ≤ min (m + 1) nBar := le_min (Nat.le_add_left 1 m) hnBar
  have hidx : dyadicShellIndex r₀ nBar s = min (m + 1) nBar := by
    unfold dyadicShellIndex
    exact max_eq_right hmin_ge
  dsimp only
  rw [hidx]
  rcases le_total (m + 1) nBar with hle | hge
  · rw [Nat.min_eq_left hle]
    exact ⟨Nat.le_add_left 1 m, hle, by simpa using hrad_m, le_of_lt hrad_m1⟩
  · rw [Nat.min_eq_right hge]
    have hprev : dyadicRadius r₀ (nBar - 1) ≤ dyadicRadius r₀ m :=
      dyadicRadius_mono (le_of_lt hr₀) (by omega)
    exact ⟨hnBar, le_rfl, le_trans hprev hrad_m, hsn⟩

/-- Local piecewise affine deformation on the translated square `Q_i^k = Q_i + t_{i,k}`. -/
noncomputable def deformSquare (i : Fin 2) (θ τ eps r₀ : ℝ) (nBar k : ℕ)
    (b x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ℓ := dyadicRadius r₀ nBar
  let t := transVec i ℓ k
  let y := x - t
  let R := rotMat (grainAngle i θ)
  if -r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀ then
    x
  else if 0 ≤ -sideSign i * y 0 then
    matMulVec R x
  else if sideSign i * y 0 ≤ y 1 then
    matMulVec R x + (sideSign i * (k : ℝ) * τ * eps) • b
  else if y 1 ≤ -sideSign i * y 0 then
    matMulVec R x + (sideSign i * ((k : ℝ) + 1) * τ * eps) • b
  else
    let n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
    let rPrev := dyadicRadius r₀ (n - 1)
    let rCurr := dyadicRadius r₀ n
    if 3 * sideSign i * y 0 - 4 * rPrev ≤ y 1 then
      defDeltaA i θ τ eps rPrev rCurr b t k x
    else
      defDeltaB i θ τ eps rPrev rCurr b t k x

/-- Local piecewise constant strain `\beta` on the translated square `Q_i^k = Q_i + t_{i,k}`. -/
noncomputable def strainSquare (i : Fin 2) (θ τ eps r₀ : ℝ) (nBar k : ℕ)
    (b x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ℓ := dyadicRadius r₀ nBar
  let t := transVec i ℓ k
  let y := x - t
  let R := rotMat (grainAngle i θ)
  if -r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀ then
    1
  else if 0 ≤ -sideSign i * y 0 then
    R
  else if sideSign i * y 0 ≤ y 1 then
    R
  else if y 1 ≤ -sideSign i * y 0 then
    R
  else
    let n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
    let rPrev := dyadicRadius r₀ (n - 1)
    let rCurr := dyadicRadius r₀ n
    if 3 * sideSign i * y 0 - 4 * rPrev ≤ y 1 then
      gradDeltaA i θ τ eps rPrev rCurr b t k
    else
      gradDeltaB i θ τ eps rPrev rCurr b t k

theorem strainSquare_on_core {i : Fin 2} {θ τ eps r₀ : ℝ} {nBar k : ℕ}
    {b x : EuclideanSpace ℝ (Fin 2)}
    (hx : x - transVec i (dyadicRadius r₀ nBar) k ∈ coreSquare r₀) :
    strainSquare i θ τ eps r₀ nBar k b x = 1 := by
  rw [mem_coreSquare_iff] at hx
  unfold strainSquare
  simp only [hx, and_self, ↓reduceIte]

theorem strainSquare_on_halfSquareComp {i : Fin 2} {θ τ eps r₀ : ℝ} {nBar k : ℕ}
    {b x : EuclideanSpace ℝ (Fin 2)}
    (hx : x - transVec i (dyadicRadius r₀ nBar) k ∈
      halfSquareComp i r₀ (dyadicRadius r₀ nBar)) :
    strainSquare i θ τ eps r₀ nBar k b x = rotMat (grainAngle i θ) := by
  rw [mem_halfSquareComp_iff, mem_coreSquare_iff] at hx
  rcases hx with ⟨⟨h0, _⟩, hnot⟩
  unfold strainSquare
  simp only [hnot, ↓reduceIte, h0]

theorem strainSquare_on_trapA {i : Fin 2} {θ τ eps r₀ : ℝ}
    {nBar k : ℕ} {b x : EuclideanSpace ℝ (Fin 2)}
    (hx : x - transVec i (dyadicRadius r₀ nBar) k ∈
      trapA i r₀ (dyadicRadius r₀ nBar) \ coreSquare r₀) :
    strainSquare i θ τ eps r₀ nBar k b x = rotMat (grainAngle i θ) := by
  rcases hx with ⟨ht, hnot⟩
  rw [mem_trapA_iff] at ht
  rw [mem_coreSquare_iff] at hnot
  unfold strainSquare
  simp only [hnot, ↓reduceIte, ht.2.1]
  split_ifs <;> rfl

theorem strainSquare_on_trapB {i : Fin 2} {θ τ eps r₀ : ℝ}
    {nBar k : ℕ} {b x : EuclideanSpace ℝ (Fin 2)}
    (hx : x - transVec i (dyadicRadius r₀ nBar) k ∈
      trapB i r₀ (dyadicRadius r₀ nBar) \ coreSquare r₀) :
    strainSquare i θ τ eps r₀ nBar k b x = rotMat (grainAngle i θ) := by
  rcases hx with ⟨ht, hnot⟩
  rw [mem_trapB_iff] at ht
  rw [mem_coreSquare_iff] at hnot
  have hbot : (x - transVec i (dyadicRadius r₀ nBar) k) 1 ≤
      -sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 := by linarith [ht.2.1]
  unfold strainSquare
  simp only [hnot, ↓reduceIte, hbot]
  split_ifs <;> rfl

/-- On the strict interior of `\Delta_{i,k}^{a,n} \cup \Delta_{i,k}^{b,n}` (where
`r_{n-1} < s y_0 < r_n` and `|y_1| < s y_0`), `strainSquare` equals `gradDeltaA` when
`3 s y_0 - 4 r_{n-1} \le y_1` and `gradDeltaB` otherwise. -/
theorem strainSquare_on_shell_interior {i : Fin 2} {θ τ eps r₀ : ℝ} (hr₀ : 0 < r₀)
    {nBar n k : ℕ} (hn1 : 1 ≤ n) (hnnBar : n ≤ nBar)
    {b x : EuclideanSpace ℝ (Fin 2)}
    (hlow : dyadicRadius r₀ (n - 1) < sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0)
    (hhigh : sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 < dyadicRadius r₀ n)
    (htop : (x - transVec i (dyadicRadius r₀ nBar) k) 1 <
      sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0)
    (hbot : -sideSign i * (x - transVec i (dyadicRadius r₀ nBar) k) 0 <
      (x - transVec i (dyadicRadius r₀ nBar) k) 1) :
    let y := x - transVec i (dyadicRadius r₀ nBar) k
    let rPrev := dyadicRadius r₀ (n - 1)
    let rCurr := dyadicRadius r₀ n
    strainSquare i θ τ eps r₀ nBar k b x =
      if 3 * sideSign i * y 0 - 4 * rPrev ≤ y 1 then
        gradDeltaA i θ τ eps rPrev rCurr b (transVec i (dyadicRadius r₀ nBar) k) k
      else
        gradDeltaB i θ τ eps rPrev rCurr b (transVec i (dyadicRadius r₀ nBar) k) k := by
  intro y rPrev rCurr
  have hrPrev_ge : r₀ ≤ rPrev := by
    simpa [rPrev] using dyadicRadius_mono (le_of_lt hr₀) (Nat.zero_le (n - 1))
  have hrCurr_le : rCurr ≤ dyadicRadius r₀ nBar := dyadicRadius_mono (le_of_lt hr₀) hnnBar
  have hnot_core : ¬ (-r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀) := by
    intro hc
    rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
      simp only [hs, one_mul, neg_one_mul] at hlow
    · linarith [hc.2.1]
    · linarith [hc.1]
  have hnot_neg : ¬ (0 ≤ -sideSign i * y 0) := by linarith
  have hnot_top : ¬ (sideSign i * y 0 ≤ y 1) := not_le.mpr htop
  have hnot_bot : ¬ (y 1 ≤ -sideSign i * y 0) := not_le.mpr hbot
  have hshell_eq : dyadicShellIndex r₀ nBar (sideSign i * y 0) = n := by
    have hnBar1 : 1 ≤ nBar := le_trans hn1 hnnBar
    have hspec := dyadicShellIndex_spec hr₀ hnBar1
      (le_trans hrPrev_ge (le_of_lt hlow)) (le_trans (le_of_lt hhigh) hrCurr_le)
    set m := dyadicShellIndex r₀ nBar (sideSign i * y 0)
    have hmn : m ≤ n := by
      by_contra hgt
      push Not at hgt
      have hle1 : n ≤ m - 1 := Nat.le_sub_one_of_lt hgt
      have hrad : dyadicRadius r₀ n ≤ dyadicRadius r₀ (m - 1) :=
        dyadicRadius_mono (le_of_lt hr₀) hle1
      linarith [hspec.2.2.1]
    have hnm : n ≤ m := by
      by_contra hgt
      push Not at hgt
      have hle1 : m ≤ n - 1 := Nat.le_sub_one_of_lt hgt
      have hrad : dyadicRadius r₀ m ≤ dyadicRadius r₀ (n - 1) :=
        dyadicRadius_mono (le_of_lt hr₀) hle1
      linarith [hspec.2.2.2]
    exact le_antisymm hmn hnm
  unfold strainSquare
  simp only [y, hnot_core, hnot_neg, hnot_top, hnot_bot, ↓reduceIte, hshell_eq, rPrev, rCurr]

/-- Global raw union of core square boundaries `\bigcup_{i=1}^2 \bigcup_{k=1}^{N_i}
(\partial D_{0,i} + t_{i,k})` for arbitrary positive strip half-widths `r₁, r₂`. -/
noncomputable def rawSingularSetGen (L lam eps r₁ r₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ k ∈ Finset.range (stripCount L r₁),
    (· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps)) ∪
  (⋃ k ∈ Finset.range (stripCount L r₂),
    (· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps))

/-- Relatively closed dislocation core boundary set `S = \Omega \cap \bigcup_{i,k}
(\partial D_{0,i} + t_{i,k})` for arbitrary strip half-widths `r₁, r₂`. -/
noncomputable def singularSetGen (L lam eps r₁ r₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  crystalDomain L ∩ rawSingularSetGen L lam eps r₁ r₂

/-- Global raw union of core square boundaries for the general Bravais target widths `rTarget`. -/
noncomputable def rawSingularSet (L τ lam eps θ φ η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  rawSingularSetGen L lam eps (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1)

/-- Relatively closed dislocation core boundary set `S = \Omega \cap \bigcup_{i,k}
(\partial D_{0,i} + t_{i,k})` for the general Bravais target widths `rTarget`. -/
noncomputable def singularSet (L τ lam eps θ φ η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  singularSetGen L lam eps (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1)

theorem rawSingularSet_def (L τ lam eps θ φ η : ℝ) :
    rawSingularSet L τ lam eps θ φ η =
      rawSingularSetGen L lam eps (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) := rfl

theorem singularSet_def (L τ lam eps θ φ η : ℝ) :
    singularSet L τ lam eps θ φ η =
      singularSetGen L lam eps (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) := rfl

theorem singularSetGen_subset_crystalDomain (L lam eps r₁ r₂ : ℝ) :
    singularSetGen L lam eps r₁ r₂ ⊆ crystalDomain L :=
  inter_subset_left

theorem singularSetGen_subset_rawSingularSetGen (L lam eps r₁ r₂ : ℝ) :
    singularSetGen L lam eps r₁ r₂ ⊆ rawSingularSetGen L lam eps r₁ r₂ :=
  inter_subset_right

theorem singularSet_subset_crystalDomain (L τ lam eps θ φ η : ℝ) :
    singularSet L τ lam eps θ φ η ⊆ crystalDomain L :=
  singularSetGen_subset_crystalDomain _ _ _ _ _

theorem singularSet_subset_rawSingularSet (L τ lam eps θ φ η : ℝ) :
    singularSet L τ lam eps θ φ η ⊆ rawSingularSet L τ lam eps θ φ η :=
  singularSetGen_subset_rawSingularSetGen _ _ _ _ _

theorem isClosed_rawSingularSetGen (L lam eps r₁ r₂ : ℝ) :
    IsClosed (rawSingularSetGen L lam eps r₁ r₂) := by
  refine IsClosed.union ?_ ?_ <;>
  · refine (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ ?_
    exact (Homeomorph.addRight _).isClosed_image.mpr (isClosed_coreBoundary _)

theorem isClosed_singularSetGen (L lam eps r₁ r₂ : ℝ) :
    IsClosed (singularSetGen L lam eps r₁ r₂) :=
  (isClosed_crystalDomain L).inter (isClosed_rawSingularSetGen L lam eps r₁ r₂)

theorem isClosed_rawSingularSet (L τ lam eps θ φ η : ℝ) :
    IsClosed (rawSingularSet L τ lam eps θ φ η) :=
  isClosed_rawSingularSetGen _ _ _ _ _

theorem isClosed_singularSet (L τ lam eps θ φ η : ℝ) :
    IsClosed (singularSet L τ lam eps θ φ η) :=
  isClosed_singularSetGen _ _ _ _ _

/-- Square index `k \in \{0, \dots, N_i - 1\}` covering `x` in strip `\Sigma_i`. -/
noncomputable def activeSquareIndex (L ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  min (Nat.floor (-x 1 / (2 * ℓ))) (stripCount L ℓ - 1)

theorem activeSquareIndex_lt {L ℓ : ℝ} (hL : 0 < L) (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    activeSquareIndex L ℓ x < stripCount L ℓ := by
  have hN : 1 ≤ stripCount L ℓ := Nat.ceil_pos.mpr (div_pos hL hℓ)
  exact lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)

private lemma activeSquareIndex_y1_bounds {L ℓ y₁ : ℝ} (hL : 0 < L) (hℓ : 0 < ℓ)
    (hy1a : -2 * L ≤ y₁) (hy1b : y₁ ≤ 0) :
    let k := min (Nat.floor (-y₁ / (2 * ℓ))) (stripCount L ℓ - 1);
    -ℓ ≤ y₁ - (-(2 * (k : ℝ) + 1) * ℓ) ∧ y₁ - (-(2 * (k : ℝ) + 1) * ℓ) ≤ ℓ := by
  intro k
  have hN_pos : 1 ≤ stripCount L ℓ := Nat.ceil_pos.mpr (div_pos hL hℓ)
  set k₀ := Nat.floor (-y₁ / (2 * ℓ))
  have hk₀_nonneg : 0 ≤ -y₁ / (2 * ℓ) := div_nonneg (by linarith) (by positivity)
  have hk₀_le : (k₀ : ℝ) ≤ -y₁ / (2 * ℓ) := Nat.floor_le hk₀_nonneg
  have hk₀_gt : -y₁ / (2 * ℓ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : L / ℓ ≤ (stripCount L ℓ : ℝ) := Nat.le_ceil _
  have h2N : L ≤ (stripCount L ℓ : ℝ) * ℓ := (div_le_iff₀ hℓ).mp hN
  have hk_le_k₀ : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr (Nat.min_le_left _ _)
  have h1_le : (k : ℝ) * (2 * ℓ) ≤ -y₁ := by
    calc
      (k : ℝ) * (2 * ℓ) ≤ (k₀ : ℝ) * (2 * ℓ) := by gcongr
      _ ≤ -y₁ := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ)).mp hk₀_le
  have h1_gt : -y₁ ≤ ((k : ℝ) + 1) * (2 * ℓ) := by
    rcases le_total k₀ (stripCount L ℓ - 1) with hle | hge
    · have hk_eq : (k : ℝ) = (k₀ : ℝ) := by exact_mod_cast Nat.min_eq_left hle
      have h1 : -y₁ < ((k₀ : ℝ) + 1) * (2 * ℓ) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ)).mp hk₀_gt
      rw [hk_eq]; exact le_of_lt h1
    · have hk_eq : k = stripCount L ℓ - 1 := Nat.min_eq_right hge
      have hk1 : ((k : ℝ) + 1) = (stripCount L ℓ : ℝ) := by
        rw [hk_eq, ← Nat.cast_add_one, Nat.sub_add_cancel hN_pos]
      rw [hk1]
      linarith [show (stripCount L ℓ : ℝ) * (2 * ℓ) = 2 * ((stripCount L ℓ : ℝ) * ℓ) by ring]
  exact ⟨by linarith, by linarith⟩

theorem mem_translatedSquare_activeSquareIndex_left {L ℓ₁ : ℝ} (hL : 0 < L) (hℓ₁ : 0 < ℓ₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ stripInnerLeft L ℓ₁) :
    x ∈ translatedSquare 0 ℓ₁ (activeSquareIndex L ℓ₁ x) := by
  rw [mem_stripInnerLeft_iff] at hx
  rcases hx with ⟨hx0a, hx0b, hx1a, hx1b⟩
  rw [mem_translatedSquare_iff, mem_centeredSquare_iff]
  simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_zero]
  have hy := activeSquareIndex_y1_bounds hL hℓ₁ hx1a hx1b
  exact ⟨by linarith, by linarith, hy.1, hy.2⟩

theorem mem_translatedSquare_activeSquareIndex_right {L ℓ₂ : ℝ} (hL : 0 < L) (hℓ₂ : 0 < ℓ₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ stripInnerRight L ℓ₂) :
    x ∈ translatedSquare 1 ℓ₂ (activeSquareIndex L ℓ₂ x) := by
  rw [mem_stripInnerRight_iff] at hx
  rcases hx with ⟨hx0a, hx0b, hx1a, hx1b⟩
  rw [mem_translatedSquare_iff, mem_centeredSquare_iff]
  simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_one]
  have hy := activeSquareIndex_y1_bounds hL hℓ₂ hx1a hx1b
  exact ⟨by linarith, by linarith, hy.1, hy.2⟩

/-- Global piecewise constant strain field `\beta : \Omega \to \mathbb{R}^{2 \times 2}`
for arbitrary positive strip half-widths `r₁, r₂` and Burgers vectors `b₁, b₂`. -/
noncomputable def dislocationStrainGen (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if x 0 < -2 * r₁ then
    rotMat (-θ)
  else if x 0 ≤ 0 then
    strainSquare 0 θ τ eps
      (adjCoreRadiusOf r₁ lam eps)
      (dyadicDepthOf r₁ lam eps)
      (activeSquareIndex L r₁ x) b₁ x
  else if x 0 ≤ 2 * r₂ then
    strainSquare 1 θ τ eps
      (adjCoreRadiusOf r₂ lam eps)
      (dyadicDepthOf r₂ lam eps)
      (activeSquareIndex L r₂ x) b₂ x
  else
    rotMat θ

/-- Global piecewise affine deformation `u : \Omega \to \mathbb{R}^2` whose constant gradient on
each partition polygon equals `dislocationStrainGen` and whose jumps occur solely across the
core boundaries `\partial D_{0,i} + t_{i,k}` and vertical half-square cuts `x_0 = -\ell_1`,
`x_0 = \ell_2` (with lattice-valued jumps in `\tau\varepsilon\mathcal{B}`). -/
noncomputable def globalDeformGen (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 0 < -2 * r₁ then
    matMulVec (rotMat (-θ)) x
  else if x 0 ≤ 0 then
    deformSquare 0 θ τ eps
      (adjCoreRadiusOf r₁ lam eps)
      (dyadicDepthOf r₁ lam eps)
      (activeSquareIndex L r₁ x) b₁ x
  else if x 0 ≤ 2 * r₂ then
    deformSquare 1 θ τ eps
      (adjCoreRadiusOf r₂ lam eps)
      (dyadicDepthOf r₂ lam eps)
      (activeSquareIndex L r₂ x) b₂ x
  else
    matMulVec (rotMat θ) x

/-- Global piecewise constant strain field `\beta : \Omega \to \mathbb{R}^{2 \times 2}`
constructed from the four vertical strips `\Sigma_{-\theta}, \Sigma_1, \Sigma_2, \Sigma_\theta`
(Eq. (12) of `arXiv:2604.20287`). -/
noncomputable def dislocationStrain (L τ lam eps θ φ η : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  dislocationStrainGen L τ lam eps θ (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) b₁ b₂ x

theorem dislocationStrain_def (L τ lam eps θ φ η : ℝ)
    (b₁ b₂ x : EuclideanSpace ℝ (Fin 2)) :
    dislocationStrain L τ lam eps θ φ η b₁ b₂ x =
      dislocationStrainGen L τ lam eps θ
        (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) b₁ b₂ x := rfl

/-- Rank-one compatibility equation (Eq. (13) of `arXiv:2604.20287`):
`(\tau\varepsilon / r_{\bar n_1}) b_1 + (\tau\varepsilon / r_{\bar n_2}) b_2 =
4 \sin\theta\, e_1`. -/
theorem rankOneCompatibility_at_rTarget {τ eps θ φ η : ℝ}
    (hτ : τ ≠ 0) (heps : eps ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) (hsin_diff : Real.sin (φ - η) ≠ 0)
    (hsinφ : Real.sin φ ≠ 0) (hsinη : Real.sin η ≠ 0) :
    let r₁ := rTarget τ eps θ φ η 0
    let r₂ := rTarget τ eps θ φ η 1
    (τ * eps / r₁) • unitDir φ + (τ * eps / r₂) • unitDir η = (4 * Real.sin θ) • e₁ := by
  intro r₁ r₂
  have hc₁ : τ * eps / r₁ = -(4 * Real.sin θ * Real.sin η) / Real.sin (φ - η) := by
    simp only [r₁, rTarget_zero]
    field_simp [hτ, heps, hsinθ, hsin_diff, hsinη]
  have hc₂ : τ * eps / r₂ = (4 * Real.sin θ * Real.sin φ) / Real.sin (φ - η) := by
    simp only [r₂, rTarget_one]
    field_simp [hτ, heps, hsinθ, hsin_diff, hsinφ]
  ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, unitDir_apply_zero, e₁_apply_zero, smul_eq_mul,
      hc₁, hc₂]
    have hsub : Real.sin (φ - η) = Real.sin φ * Real.cos η - Real.cos φ * Real.sin η :=
      Real.sin_sub φ η
    field_simp [hsin_diff]
    rw [hsub]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, unitDir_apply_one, e₁_apply_one, smul_eq_mul,
      hc₁, hc₂]
    field_simp [hsin_diff]
    ring

/-- Normal-jump identity along the central interface `\Sigma_1 \cap \Sigma_2`:
`(\nabla I_{\Delta_{1,k}^{b,\bar n_1}} - \nabla I_{\Delta_{2,k}^{b,\bar n_2}}) e_2 =
2 \sin\theta\, e_1 - (\tau\varepsilon / 2)((1/r_{\bar n_1}) b_1 + (1/r_{\bar n_2}) b_2)`. -/
theorem gradDeltaB_jump_e₂ (θ τ eps r₁Prev r₁Curr r₂Prev r₂Curr : ℝ)
    (hr₁ : r₁Prev ≠ 0) (hr₁_rel : r₁Curr = 2 * r₁Prev)
    (hr₂ : r₂Prev ≠ 0) (hr₂_rel : r₂Curr = 2 * r₂Prev)
    (b₁ b₂ t₁ t₂ : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℕ) :
    matMulVec (gradDeltaB 0 θ τ eps r₁Prev r₁Curr b₁ t₁ k₁) e₂ -
      matMulVec (gradDeltaB 1 θ τ eps r₂Prev r₂Curr b₂ t₂ k₂) e₂ =
      (2 * Real.sin θ) • e₁ -
        ((1 / 2 : ℝ) • ((τ * eps / r₁Curr) • b₁ + (τ * eps / r₂Curr) • b₂)) := by
  rw [gradDeltaB_eq 0 θ τ eps hr₁ hr₁_rel b₁ t₁ k₁,
    gradDeltaB_eq 1 θ τ eps hr₂ hr₂_rel b₂ t₂ k₂]
  ext <;> simp <;> ring

/-- Exact vanishing of the tangential jump along `\Sigma_1 \cap \Sigma_2` when `r_{\bar n_i}` are
chosen via `rTarget`. -/
theorem gradDeltaB_tangential_match_at_rTarget {τ lam eps θ φ η : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps)
    (hsinθ : 0 < Real.sin θ) (hsin_diff : 0 < Real.sin (φ - η))
    (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0)
    (hle₁ : 2 * lam * eps ≤ rTarget τ eps θ φ η 0)
    (hle₂ : 2 * lam * eps ≤ rTarget τ eps θ φ η 1)
    (t₁ t₂ : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℕ) :
    let r₀₁ := adjCoreRadius τ lam eps θ φ η 0
    let n₁ := dyadicDepth τ lam eps θ φ η 0
    let r₀₂ := adjCoreRadius τ lam eps θ φ η 1
    let n₂ := dyadicDepth τ lam eps θ φ η 1
    matMulVec
        (gradDeltaB 0 θ τ eps (dyadicRadius r₀₁ (n₁ - 1)) (dyadicRadius r₀₁ n₁)
          (unitDir φ) t₁ k₁) e₂ =
      matMulVec
        (gradDeltaB 1 θ τ eps (dyadicRadius r₀₂ (n₂ - 1)) (dyadicRadius r₀₂ n₂)
          (unitDir η) t₂ k₂) e₂ := by
  intro r₀₁ n₁ r₀₂ n₂
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hn₁ : 1 ≤ n₁ := one_le_dyadicDepth hle₁ hcore
  have hn₂ : 1 ≤ n₂ := one_le_dyadicDepth hle₂ hcore
  have hr₀₁_pos : 0 < r₀₁ :=
    (adjCoreRadius_mem_Ico (by linarith) hcore).1.trans_lt' hcore
  have hr₀₂_pos : 0 < r₀₂ :=
    (adjCoreRadius_mem_Ico (by linarith) hcore).1.trans_lt' hcore
  have hr₁_rel : dyadicRadius r₀₁ n₁ = 2 * dyadicRadius r₀₁ (n₁ - 1) := by
    have h : n₁ = (n₁ - 1) + 1 := (Nat.sub_add_cancel hn₁).symm
    conv_lhs => rw [h, dyadicRadius_succ]
  have hr₂_rel : dyadicRadius r₀₂ n₂ = 2 * dyadicRadius r₀₂ (n₂ - 1) := by
    have h : n₂ = (n₂ - 1) + 1 := (Nat.sub_add_cancel hn₂).symm
    conv_lhs => rw [h, dyadicRadius_succ]
  have hr₁_curr : dyadicRadius r₀₁ n₁ = rTarget τ eps θ φ η 0 :=
    dyadicRadius_adjCoreRadius_depth τ lam eps θ φ η 0
  have hr₂_curr : dyadicRadius r₀₂ n₂ = rTarget τ eps θ φ η 1 :=
    dyadicRadius_adjCoreRadius_depth τ lam eps θ φ η 1
  have hjump := gradDeltaB_jump_e₂ θ τ eps
    (dyadicRadius r₀₁ (n₁ - 1)) (dyadicRadius r₀₁ n₁)
    (dyadicRadius r₀₂ (n₂ - 1)) (dyadicRadius r₀₂ n₂)
    (ne_of_gt (dyadicRadius_pos hr₀₁_pos _)) hr₁_rel
    (ne_of_gt (dyadicRadius_pos hr₀₂_pos _)) hr₂_rel
    (unitDir φ) (unitDir η) t₁ t₂ k₁ k₂
  have hcompat := rankOneCompatibility_at_rTarget (ne_of_gt hτ) (ne_of_gt heps)
    (ne_of_gt hsinθ) (ne_of_gt hsin_diff) (ne_of_gt hsinφ) (ne_of_lt hsinη)
  dsimp only at hcompat
  rw [← hr₁_curr, ← hr₂_curr] at hcompat
  rw [hcompat] at hjump
  have hzero :
      (2 * Real.sin θ) • e₁ - (1 / 2 : ℝ) • ((4 * Real.sin θ) • e₁) = 0 := by
    ext
    · simp; ring
    · simp
  rw [hzero] at hjump
  exact sub_eq_zero.mp hjump

/-- Remark 2 (`e_1 \in \{b_1, b_2\}`): in the two-strip construction with `b_1 = b_2 = e_1`,
rank-one compatibility Eq. (13) across `\Sigma_1 \cap \Sigma_2` holds with
`r_{\bar n_1} = r_{\bar n_2} = \tau\varepsilon / (2\sin\theta)`. -/
theorem remark3_twoStrip_compatibility {τ eps θ : ℝ}
    (hτ : τ ≠ 0) (heps : eps ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    let r := τ * eps / (2 * Real.sin θ)
    (τ * eps / r) • e₁ + (τ * eps / r) • e₁ = (4 * Real.sin θ) • e₁ := by
  intro r
  have hc : τ * eps / r = 2 * Real.sin θ := by
    simp only [r]
    field_simp [hτ, heps, hsinθ]
  ext
  · simp [hc]; ring
  · simp

/-- Remark 2 (`e_1 \in \{b_1, b_2\}`): in the single-strip variant hosting the grain boundary
between `R_{-\theta}` and `R_\theta`, rank-one compatibility across `\Sigma_1 \cap \Sigma_\theta`
holds with `r_{\bar n_1} = \tau\varepsilon / (4\sin\theta)`. -/
theorem remark3_singleStrip_compatibility {τ eps θ rPrev rCurr : ℝ}
    (hτ : τ ≠ 0) (heps : eps ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hr : rPrev ≠ 0) (hr_rel : rCurr = 2 * rPrev)
    (hr_val : rCurr = τ * eps / (4 * Real.sin θ))
    (t : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    matMulVec (gradDeltaB 0 θ τ eps rPrev rCurr e₁ t k) e₂ =
      matMulVec (rotMat θ) e₂ := by
  rw [gradDeltaB_eq 0 θ τ eps hr hr_rel e₁ t k]
  have hc : τ * eps / (2 * rCurr) = 2 * Real.sin θ := by
    rw [hr_val]
    field_simp [hτ, heps, hsinθ]
    ring
  ext
  · simp [hc]
    ring
  · simp

/-- Counterexample for Remark 2's literal formula `r_{\bar n_1} = r_{\bar n_2} =
\tau\varepsilon / (4\sin\theta)` in the two-strip construction with `b_1 = b_2 = e_1`:
Eq. (13) evaluates to `8 \sin\theta\, e_1 \neq 4 \sin\theta\, e_1` whenever `\sin\theta \neq 0`. -/
theorem remark3_literal_discrepancy {τ eps θ : ℝ}
    (hτ : τ ≠ 0) (heps : eps ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    let r := τ * eps / (4 * Real.sin θ)
    (τ * eps / r) • e₁ + (τ * eps / r) • e₁ ≠ (4 * Real.sin θ) • e₁ := by
  intro r h
  have hc : τ * eps / r = 4 * Real.sin θ := by
    simp only [r]
    field_simp [hτ, heps, hsinθ]
  have h0 : 4 * Real.sin θ + 4 * Real.sin θ = 4 * Real.sin θ := by
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simpa only [PiLp.add_apply, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one, hc]
      using hcomp
  have hsin0 : Real.sin θ = 0 := by linarith
  exact hsinθ hsin0

end Papers.arxiv_2604_20287
