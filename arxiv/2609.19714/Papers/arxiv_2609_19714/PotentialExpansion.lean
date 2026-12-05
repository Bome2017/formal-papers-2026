module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.RowDrift

/-!
# Potential Expansion and Expected Drift (`eq:potential-expansion`, `eq:potential-drift`)

This module formalizes the centered martingale increment `walkZ`, second-order drift `walkD`,
pointwise potential Taylor bounds (`eq:potential-expansion`), and expected total potential drift
(`eq:potential-drift`) in Section 3.3 of Dylan J. Altschuler's paper *"Improved Algorithms for
Beck--Fiala with Bounded Sets"*.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Finite-Support `PMF.bind` Expectation Helper -/

section BindExpectation

/-- Expectation over `μ.bind κ` equals iterated expectation when `μ` and each `κ a` (on `μ.support`)
have finite support. -/
theorem tsum_bind_of_support_finite {α β : Type*} (μ : PMF α) (κ : α → PMF β)
    (hμ : μ.support.Finite) (hκ : ∀ a ∈ μ.support, (κ a).support.Finite) (g : β → ℝ) :
    ∑' b : β, ((μ.bind κ) b).toReal * g b =
      ∑' a : α, (μ a).toReal * ∑' b : β, (κ a b).toReal * g b := by
  classical
  let s : Finset α := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun a ha ↦ by simpa [s] using ha
  have hmem_s : ∀ a ∈ s, a ∈ μ.support := fun a ha ↦ by simpa [s] using ha
  let T : Finset β := s.biUnion fun a ↦
    if ha : a ∈ μ.support then (hκ a ha).toFinset else ∅
  have hT_sub : ∀ a ∈ s, (κ a).support ⊆ (T : Set β) := by
    intro a ha b hb
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩)
    rw [dite_eq_left (hmem_s a ha)]
    simpa using hb
  have hbind_sub : (μ.bind κ).support ⊆ (T : Set β) := by
    intro b hb
    rw [PMF.mem_support_bind_iff] at hb
    rcases hb with ⟨a, ha, hba⟩
    exact hT_sub a (hs ha) hba
  have hpoint : ∀ b : β, ((μ.bind κ) b).toReal =
      ∑ a ∈ s, (μ a).toReal * (κ a b).toReal := by
    intro b
    rw [PMF.bind_apply]
    have hts : (∑' a : α, μ a * κ a b) = ∑ a ∈ s, μ a * κ a b := by
      refine tsum_eq_sum fun a ha ↦ ?_
      have hnot : a ∉ μ.support := fun hm ↦ ha (Finset.mem_coe.mp (hs hm))
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    rw [hts, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top μ a)
      (PMF.apply_ne_top (κ a) b))]
    refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  rw [tsum_eq_sum_of_support_subset (μ.bind κ) hbind_sub,
    tsum_eq_sum_of_support_subset μ hs]
  simp_rw [hpoint, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  calc ∑ b ∈ T, (μ a).toReal * (κ a b).toReal * g b
      = (μ a).toReal * ∑ b ∈ T, (κ a b).toReal * g b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (μ a).toReal * ∑' b : β, (κ a b).toReal * g b := by
        rw [tsum_eq_sum_of_support_subset (κ a) (hT_sub a ha)]

end BindExpectation

/-! ### Martingale Increment `Z` and Drift `D` (`eq:drift`) -/

section DriftAndExpansion

/-- Centered linear increment `Z_l(ts, v)` at level `l` (`eq:drift`). -/
noncomputable def walkZLevel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n)
    (v : Fin n → ℝ) (l : ℕ) : ℝ :=
  (expP l * expLambda b l / walkK d l) *
    ∑ i ∈ trackedActiveRows A d b R ts.walk l,
      rowWeight A R i * trackedX A d b R ts i l * (rowGrad A d b ts.walk i ⬝ᵥ v)

/-- Definitional formula for `walkZLevel`. -/
theorem walkZLevel_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n)
    (v : Fin n → ℝ) (l : ℕ) :
    walkZLevel A d b R ts v l =
      (expP l * expLambda b l / walkK d l) *
        ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * trackedX A d b R ts i l * (rowGrad A d b ts.walk i ⬝ᵥ v) := by
  rfl

/-- Second-order negative drift `D_l(ts)` at level `l` (`eq:drift`). -/
noncomputable def walkDLevel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (l : ℕ) : ℝ :=
  (expP l * expLambda b l * expTheta d b l / (2 * walkK d l)) *
    ∑ i ∈ trackedActiveRows A d b R ts.walk l,
      rowWeight A R i * trackedX A d b R ts i l *
        (∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
          (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2)

/-- Definitional formula for `walkDLevel`. -/
theorem walkDLevel_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (l : ℕ) :
    walkDLevel A d b R ts l =
      (expP l * expLambda b l * expTheta d b l / (2 * walkK d l)) *
        ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * trackedX A d b R ts i l *
            (∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
              (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) := by
  rfl

/-- Total centered linear increment `Z(ts, v) = ∑_{l=0}^L Z_l(ts, v)`. -/
noncomputable def walkZ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (walkL d b + 1), walkZLevel A d b R ts v l

/-- Definitional formula for `walkZ`. -/
theorem walkZ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) :
    walkZ A d b R ts v =
      ∑ l ∈ Finset.range (walkL d b + 1), walkZLevel A d b R ts v l := by
  rfl

/-- Total second-order drift `D(ts) = ∑_{l=0}^L D_l(ts)`. -/
noncomputable def walkD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) : ℝ :=
  ∑ l ∈ Finset.range (walkL d b + 1), walkDLevel A d b R ts l

/-- Definitional formula for `walkD`. -/
theorem walkD_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    walkD A d b R ts = ∑ l ∈ Finset.range (walkL d b + 1), walkDLevel A d b R ts l := by
  rfl

/-- Nonnegativity of `walkDLevel` under `TrackedInvariant`. -/
theorem walkDLevel_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hd : 0 < d) (hb : 0 < b) (htrack : TrackedInvariant A d b z eps R ts) (l : ℕ) :
    0 ≤ walkDLevel A d b R ts l := by
  rw [walkDLevel_def]
  have h1 : 0 ≤ expP l * expLambda b l * expTheta d b l / (2 * walkK d l) :=
    div_nonneg (mul_nonneg (mul_nonneg (expP_pos l).le (expLambda_nonneg hb.le l))
      (expTheta_pos hd hb l).le) (mul_nonneg (by norm_num) (walkK_pos hd l).le)
  refine mul_nonneg h1 (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (rowWeight_nonneg A R i) (trackedX_pos htrack i l).le)
    (tsum_nonneg fun v ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- Nonnegativity of `walkD` under `TrackedInvariant`. -/
theorem walkD_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hd : 0 < d) (hb : 0 < b) (htrack : TrackedInvariant A d b z eps R ts) :
    0 ≤ walkD A d b R ts :=
  Finset.sum_nonneg fun l _ ↦ walkDLevel_nonneg hd hb htrack l

/-- Conditional mean zero of `walkZLevel`: `E[Z_l] = 0`. -/
theorem walkZLevel_mean_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (l : ℕ) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal * walkZLevel A d b R ts v l = 0 := by
  classical
  let μ := walkCovPMF A d b ts.walk
  let s : Finset (Fin n → ℝ) := (walkCovPMF_support_finite A d b ts.walk).toFinset
  have hs : μ.support ⊆ (s : Set (Fin n → ℝ)) := fun v hv ↦ by simpa [s] using hv
  rw [tsum_eq_sum_of_support_subset μ hs]
  calc ∑ v ∈ s, (μ v).toReal * walkZLevel A d b R ts v l
      = (expP l * expLambda b l / walkK d l) *
          ∑ v ∈ s, ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) *
              ((μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [walkZLevel_def]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (expP l * expLambda b l / walkK d l) *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) *
              ∑ v ∈ s, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    _ = 0 := by
        have hzero : ∀ i, ∑ v ∈ s, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) = 0 := by
          intro i
          rw [← tsum_eq_sum_of_support_subset μ hs]
          exact walkCovPMF_mean_zero A d b ts.walk (rowGrad A d b ts.walk i)
        simp [hzero]

/-- Conditional mean zero of `walkZ`: `E[Z] = 0`. -/
theorem walkZ_mean_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal * walkZ A d b R ts v = 0 := by
  classical
  let μ := walkCovPMF A d b ts.walk
  let s : Finset (Fin n → ℝ) := (walkCovPMF_support_finite A d b ts.walk).toFinset
  have hs : μ.support ⊆ (s : Set (Fin n → ℝ)) := fun v hv ↦ by simpa [s] using hv
  rw [tsum_eq_sum_of_support_subset μ hs]
  calc ∑ v ∈ s, (μ v).toReal * walkZ A d b R ts v
      = ∑ v ∈ s, ∑ l ∈ Finset.range (walkL d b + 1),
          (μ v).toReal * walkZLevel A d b R ts v l := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [walkZ_def, Finset.mul_sum]
    _ = ∑ l ∈ Finset.range (walkL d b + 1),
          ∑ v ∈ s, (μ v).toReal * walkZLevel A d b R ts v l := Finset.sum_comm
    _ = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [← tsum_eq_sum_of_support_subset μ hs]
        exact walkZLevel_mean_zero A d b R ts l

/-- Expansion of `trackedPsiLevelHat - trackedPsiLevel` over active rows `trackedActiveRows`. -/
theorem trackedPsiLevelHat_sub_trackedPsiLevel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n)
    (v : Fin n → ℝ) (l : ℕ) :
    trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l =
      (expP l / walkK d l) *
        ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) := by
  rw [trackedPsiLevelHat_def, trackedPsiLevel_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hsub : trackedActiveRows A d b R ts.walk l ⊆ indepRows A R :=
    trackedActiveRows_subset_indepRows A d b R ts.walk l
  symm
  calc ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l)
      = ∑ i ∈ indepRows A R,
          rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) := by
        refine Finset.sum_subset hsub fun i _ hnot ↦ ?_
        rw [trackedXHat_eq_trackedX_of_notMem A d b eps R ts v hnot, sub_self, mul_zero]
    _ = ∑ i ∈ indepRows A R,
          (rowWeight A R i * trackedXHat A d b eps R ts v i l -
            rowWeight A R i * trackedX A d b R ts i l) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise level Lipschitz bound `|widehat{Ψ}_l - Ψ_l| ≤ 6 * r * eps`. -/
theorem abs_trackedPsiLevelHat_sub_trackedPsiLevel_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support)
    {l : ℕ} (hl : l ≤ walkL d b) :
    |trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l| ≤
      6 * (R.card : ℝ) * eps := by
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  have hfac : 0 ≤ expP l / walkK d l := div_nonneg (expP_pos l).le (walkK_pos hd_pos l).le
  rw [trackedPsiLevelHat_sub_trackedPsiLevel, abs_mul, abs_of_nonneg hfac]
  calc (expP l / walkK d l) *
          |∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l)|
      ≤ (expP l / walkK d l) *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            |rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hfac
    _ ≤ (expP l / walkK d l) *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * (6 * trackedX A d b R ts i l * eps) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hfac
        rw [abs_mul, abs_of_nonneg (rowWeight_nonneg A R i)]
        exact mul_le_mul_of_nonneg_left
          (abs_trackedXHat_sub_trackedX_le hA hd hb_low hbd hd_col heps0 heps1 halive htrack
            hv i l)
          (rowWeight_nonneg A R i)
    _ = (6 * eps) * ((expP l / walkK d l) *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * trackedX A d b R ts i l) := by
        have hsum_eq :
            ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                rowWeight A R i * (6 * trackedX A d b R ts i l * eps) =
              (6 * eps) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                rowWeight A R i * trackedX A d b R ts i l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_eq]
        ring
    _ ≤ (6 * eps) * (R.card : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_trackedActiveRows_trackedX_le hd_pos hb_pos hd_col htrack hl)
          (mul_nonneg (by norm_num) heps0)
    _ = 6 * (R.card : ℝ) * eps := by ring

/-- Pointwise total Lipschitz bound `|widehat{Ψ} - Ψ| ≤ 6 * r * (L + 1) * eps`. -/
theorem abs_trackedPsiHat_sub_trackedPsi_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support) :
    |trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts| ≤
      6 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := by
  rw [trackedPsiHat_def, trackedPsi_def, ← Finset.sum_sub_distrib]
  calc |∑ l ∈ Finset.range (walkL d b + 1),
          (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l)|
      ≤ ∑ l ∈ Finset.range (walkL d b + 1),
          |trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range (walkL d b + 1), 6 * (R.card : ℝ) * eps := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        exact abs_trackedPsiLevelHat_sub_trackedPsiLevel_le hA hd hb_low hbd hd_col heps0 heps1
          halive htrack hv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    _ = 6 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Pointwise first-order residual bound `|widehat{Ψ} - Ψ - eps * Z| ≤ 5 * r * (L + 1) * eps^2`.
-/
theorem abs_trackedPsiHat_sub_trackedPsi_sub_eps_walkZ_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support) :
    |(trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) -
        eps * walkZ A d b R ts v| ≤
      5 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps ^ 2 := by
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  have hlevel : ∀ l ∈ Finset.range (walkL d b + 1),
      |(trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) -
          eps * walkZLevel A d b R ts v l| ≤ 5 * (R.card : ℝ) * eps ^ 2 := by
    intro l hl
    have hlL : l ≤ walkL d b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hfac : 0 ≤ expP l / walkK d l := div_nonneg (expP_pos l).le (walkK_pos hd_pos l).le
    have hdiff_eq :
        (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) -
            eps * walkZLevel A d b R ts v l =
          (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i *
              ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
                trackedX A d b R ts i l *
                  (eps * (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)))) := by
      rw [trackedPsiLevelHat_sub_trackedPsiLevel, walkZLevel_def]
      calc (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
            eps * ((expP l * expLambda b l / walkK d l) *
              ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                rowWeight A R i * trackedX A d b R ts i l * (rowGrad A d b ts.walk i ⬝ᵥ v))
          = (expP l / walkK d l) * (∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
              ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                rowWeight A R i * (trackedX A d b R ts i l *
                  (eps * (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v))))) := by
            rw [mul_sub]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i *
                ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
                  trackedX A d b R ts i l *
                    (eps * (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)))) := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hrow_pt : ∀ i ∈ trackedActiveRows A d b R ts.walk l,
        |(trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
            trackedX A d b R ts i l *
              (eps * (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)))| ≤
          5 * trackedX A d b R ts i l * eps ^ 2 := by
      intro i hi
      let u := expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)
      let q := expLambda b l * walkBeta d b l *
        ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2
      have hquad := abs_trackedXHat_sub_trackedX_quad_le hA hd hb_low hbd hd_col heps0 heps1
        halive htrack hv hi
      dsimp only at hquad
      obtain ⟨hlin, hq0, hq1⟩ :=
        abs_rowGrad_term_and_quad_term_le hA hd hb_low hbd hd_col halive htrack hv hi
      have hXpos := trackedX_pos htrack i l
      have hu2 : u ^ 2 / 2 ≤ 2 := by
        have hsq : u ^ 2 ≤ 4 := by
          rw [← sq_abs u]
          nlinarith [abs_nonneg u]
        linarith
      have hdiff_uq : |u ^ 2 / 2 - q| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg u]
      have htri := abs_sub_le
        ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
          trackedX A d b R ts i l * (eps * u))
        ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
          trackedX A d b R ts i l * (eps * u + eps ^ 2 * (u ^ 2 / 2 - q)))
        (0 : ℝ)
      have hid : ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
            trackedX A d b R ts i l * (eps * u)) -
            ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
              trackedX A d b R ts i l * (eps * u + eps ^ 2 * (u ^ 2 / 2 - q))) =
            trackedX A d b R ts i l * eps ^ 2 * (u ^ 2 / 2 - q) := by
        ring
      have h1 : |trackedX A d b R ts i l * eps ^ 2 * (u ^ 2 / 2 - q)| ≤
          2 * trackedX A d b R ts i l * eps ^ 2 := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hXpos.le (sq_nonneg eps))]
        calc trackedX A d b R ts i l * eps ^ 2 * |u ^ 2 / 2 - q|
            ≤ trackedX A d b R ts i l * eps ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hdiff_uq (mul_nonneg hXpos.le (sq_nonneg eps))
          _ = 2 * trackedX A d b R ts i l * eps ^ 2 := by ring
      have h2 : 7 * trackedX A d b R ts i l * eps ^ 3 ≤
          3 * trackedX A d b R ts i l * eps ^ 2 := by
        have h7 : 7 * eps ≤ 3 := by linarith
        have := mul_le_mul_of_nonneg_left h7 (mul_nonneg hXpos.le (sq_nonneg eps))
        linarith
      have h3 : |(trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
            trackedX A d b R ts i l * (eps * u)| ≤
          |trackedX A d b R ts i l * eps ^ 2 * (u ^ 2 / 2 - q)| +
            |(trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
              trackedX A d b R ts i l * (eps * u + eps ^ 2 * (u ^ 2 / 2 - q))| := by
        simpa only [sub_zero, hid] using htri
      linarith
    rw [hdiff_eq, abs_mul, abs_of_nonneg hfac]
    calc (expP l / walkK d l) * |∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i *
              ((trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
                trackedX A d b R ts i l *
                  (eps * (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v))))|
        ≤ (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * (5 * trackedX A d b R ts i l * eps ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)) hfac
          rw [abs_mul, abs_of_nonneg (rowWeight_nonneg A R i)]
          exact mul_le_mul_of_nonneg_left (hrow_pt i hi) (rowWeight_nonneg A R i)
      _ = (5 * eps ^ 2) * ((expP l / walkK d l) *
            ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * trackedX A d b R ts i l) := by
          have hsum_eq :
              ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                  rowWeight A R i * (5 * trackedX A d b R ts i l * eps ^ 2) =
                (5 * eps ^ 2) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                  rowWeight A R i * trackedX A d b R ts i l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq]
          ring
      _ ≤ (5 * eps ^ 2) * (R.card : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_trackedActiveRows_trackedX_le hd_pos hb_pos hd_col htrack hlL)
            (mul_nonneg (by norm_num) (sq_nonneg eps))
      _ = 5 * (R.card : ℝ) * eps ^ 2 := by ring
  rw [trackedPsiHat_def, trackedPsi_def, walkZ_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  calc |∑ l ∈ Finset.range (walkL d b + 1),
          ((trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) -
            eps * walkZLevel A d b R ts v l)|
      ≤ ∑ l ∈ Finset.range (walkL d b + 1),
          |(trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) -
            eps * walkZLevel A d b R ts v l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range (walkL d b + 1), 5 * (R.card : ℝ) * eps ^ 2 :=
        Finset.sum_le_sum hlevel
    _ = 5 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Pointwise bound on `walkZ`: `|walkZ A d b R ts v| ≤ 2 * r * (L + 1)`. -/
theorem abs_walkZ_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (halive : 100 < ts.walk.alive.card) (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support) :
    |walkZ A d b R ts v| ≤ 2 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) := by
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  have hlevel : ∀ l ∈ Finset.range (walkL d b + 1),
      |walkZLevel A d b R ts v l| ≤ 2 * (R.card : ℝ) := by
    intro l hl
    have hlL : l ≤ walkL d b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hfac : 0 ≤ expP l / walkK d l := div_nonneg (expP_pos l).le (walkK_pos hd_pos l).le
    have hZ_eq : walkZLevel A d b R ts v l = (expP l / walkK d l) *
        ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * trackedX A d b R ts i l *
            (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)) := by
      rw [walkZLevel_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hZ_eq, abs_mul, abs_of_nonneg hfac]
    calc (expP l / walkK d l) * |∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * trackedX A d b R ts i l *
              (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v))|
        ≤ (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * trackedX A d b R ts i l * 2 := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)) hfac
          have hlin :=
            (abs_rowGrad_term_and_quad_term_le hA hd hb_low hbd hd_col halive htrack hv hi).1
          rw [abs_mul, abs_of_nonneg (mul_nonneg (rowWeight_nonneg A R i)
            (trackedX_pos htrack i l).le)]
          exact mul_le_mul_of_nonneg_left hlin
            (mul_nonneg (rowWeight_nonneg A R i) (trackedX_pos htrack i l).le)
      _ = 2 * ((expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * trackedX A d b R ts i l) := by
          have hsum_eq :
              ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                  rowWeight A R i * trackedX A d b R ts i l * 2 =
                2 * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                  rowWeight A R i * trackedX A d b R ts i l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq]
          ring
      _ ≤ 2 * (R.card : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_trackedActiveRows_trackedX_le hd_pos hb_pos hd_col htrack hlL) (by norm_num)
  rw [walkZ_def]
  calc |∑ l ∈ Finset.range (walkL d b + 1), walkZLevel A d b R ts v l|
      ≤ ∑ l ∈ Finset.range (walkL d b + 1), |walkZLevel A d b R ts v l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range (walkL d b + 1), 2 * (R.card : ℝ) := Finset.sum_le_sum hlevel
    _ = 2 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Quadratic comparison `|(widehat{Ψ} - Ψ)^2 - eps^2 Z^2| ≤ 40 * r^2 * (L + 1)^2 * eps^3`. -/
theorem abs_sq_trackedPsiHat_sub_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support) :
    |(trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 -
        eps ^ 2 * (walkZ A d b R ts v) ^ 2| ≤
      40 * (R.card : ℝ) ^ 2 * ((walkL d b : ℝ) + 1) ^ 2 * eps ^ 3 := by
  let Δ := trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts
  let Z := walkZ A d b R ts v
  have h1 := abs_trackedPsiHat_sub_trackedPsi_le hA hd hb_low hbd hd_col heps0 heps1
    halive htrack hv
  have h2 := abs_trackedPsiHat_sub_trackedPsi_sub_eps_walkZ_le hA hd hb_low hbd hd_col heps0 heps1
    halive htrack hv
  have h3 := abs_walkZ_le hA hd hb_low hbd hd_col halive htrack hv
  have hsum : |Δ + eps * Z| ≤ 8 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := by
    have hepsZ : |eps * Z| ≤ 2 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := by
      rw [abs_mul, abs_of_nonneg heps0]
      calc eps * |Z| ≤ eps * (2 * (R.card : ℝ) * ((walkL d b : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h3 heps0
        _ = 2 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := by ring
    calc |Δ + eps * Z| ≤ |Δ| + |eps * Z| := abs_add_le _ _
      _ ≤ 6 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps +
            2 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := add_le_add h1 hepsZ
      _ = 8 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps := by ring
  have hid : Δ ^ 2 - eps ^ 2 * Z ^ 2 = (Δ - eps * Z) * (Δ + eps * Z) := by ring
  rw [show (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ^ 2 -
      eps ^ 2 * (walkZ A d b R ts v) ^ 2 = (Δ - eps * Z) * (Δ + eps * Z) from hid, abs_mul]
  calc |Δ - eps * Z| * |Δ + eps * Z|
      ≤ (5 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps ^ 2) *
          (8 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps) :=
        mul_le_mul h2 hsum (abs_nonneg _) (by positivity)
    _ = 40 * (R.card : ℝ) ^ 2 * ((walkL d b : ℝ) + 1) ^ 2 * eps ^ 3 := by ring

/-- Equation `eq:potential-drift`: expected total potential increment bound
`E[widehat{Ψ} - Ψ] ≤ -eps^2 * D + 7 * r * (L + 1) * eps^3`. -/
theorem trackedPsiHat_expected_drift_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
        (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) ≤
      -eps ^ 2 * walkD A d b R ts +
        7 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps ^ 3 := by
  classical
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  let μ := walkCovPMF A d b ts.walk
  let s : Finset (Fin n → ℝ) := (walkCovPMF_support_finite A d b ts.walk).toFinset
  have hs : μ.support ⊆ (s : Set (Fin n → ℝ)) := fun v hv ↦ by simpa [s] using hv
  have hlevel : ∀ l ∈ Finset.range (walkL d b + 1),
      ∑' v : Fin n → ℝ, (μ v).toReal *
          (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) ≤
        -eps ^ 2 * walkDLevel A d b R ts l + 7 * (R.card : ℝ) * eps ^ 3 := by
    intro l hl
    have hlL : l ≤ walkL d b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hfac : 0 ≤ expP l / walkK d l := div_nonneg (expP_pos l).le (walkK_pos hd_pos l).le
    rw [tsum_eq_sum_of_support_subset μ hs]
    have hswap :
        ∑ v ∈ s, (μ v).toReal *
            (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) =
          (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * ∑ v ∈ s, (μ v).toReal *
              (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) := by
      calc ∑ v ∈ s, (μ v).toReal *
              (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l)
          = (expP l / walkK d l) * ∑ v ∈ s, ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * ((μ v).toReal *
                (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [trackedPsiLevelHat_sub_trackedPsiLevel]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * ∑ v ∈ s, (μ v).toReal *
                (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    have hle :
        (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * ∑ v ∈ s, (μ v).toReal *
              (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) ≤
          (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * (-(expLambda b l * expTheta d b l / 2) *
              trackedX A d b R ts i l * eps ^ 2 *
                (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) +
              7 * trackedX A d b R ts i l * eps ^ 3) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hfac
      refine mul_le_mul_of_nonneg_left ?_ (rowWeight_nonneg A R i)
      rw [← tsum_eq_sum_of_support_subset μ hs]
      exact row_expected_drift_le hA hd hb_low hbd hd_col heps0 heps1 halive htrack hi
    have hsplit :
        (expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * (-(expLambda b l * expTheta d b l / 2) *
              trackedX A d b R ts i l * eps ^ 2 *
                (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) +
              7 * trackedX A d b R ts i l * eps ^ 3) =
          -eps ^ 2 * walkDLevel A d b R ts l +
            (7 * eps ^ 3) * ((expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * trackedX A d b R ts i l) := by
      rw [walkDLevel_def]
      have hterm_eq : ∀ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * (-(expLambda b l * expTheta d b l / 2) *
            trackedX A d b R ts i l * eps ^ 2 *
              (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) +
            7 * trackedX A d b R ts i l * eps ^ 3) =
          -(eps ^ 2 * (expLambda b l * expTheta d b l / 2)) *
            (rowWeight A R i * trackedX A d b R ts i l *
              (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2)) +
          (7 * eps ^ 3) * (rowWeight A R i * trackedX A d b R ts i l) := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, mul_add]
      congr 1 <;> ring
    have hact := sum_trackedActiveRows_trackedX_le hd_pos hb_pos hd_col htrack hlL
    have h7 : (7 * eps ^ 3) * ((expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
        rowWeight A R i * trackedX A d b R ts i l) ≤ 7 * (R.card : ℝ) * eps ^ 3 := by
      calc (7 * eps ^ 3) * ((expP l / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              rowWeight A R i * trackedX A d b R ts i l)
          ≤ (7 * eps ^ 3) * (R.card : ℝ) :=
            mul_le_mul_of_nonneg_left hact (mul_nonneg (by norm_num) (pow_nonneg heps0 3))
        _ = 7 * (R.card : ℝ) * eps ^ 3 := by ring
    linarith
  rw [tsum_eq_sum_of_support_subset μ hs]
  calc ∑ v ∈ s, (μ v).toReal * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts)
      = ∑ l ∈ Finset.range (walkL d b + 1),
          ∑ v ∈ s, (μ v).toReal *
            (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) := by
        have hid : ∀ v ∈ s,
            (μ v).toReal * (trackedPsiHat A d b eps R ts v - trackedPsi A d b R ts) =
              ∑ l ∈ Finset.range (walkL d b + 1), (μ v).toReal *
                (trackedPsiLevelHat A d b eps R ts v l - trackedPsiLevel A d b R ts l) := by
          intro v _
          rw [trackedPsiHat_def, trackedPsi_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_congr rfl hid, Finset.sum_comm]
    _ ≤ ∑ _l ∈ Finset.range (walkL d b + 1),
          (-eps ^ 2 * walkDLevel A d b R ts _l + 7 * (R.card : ℝ) * eps ^ 3) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [← tsum_eq_sum_of_support_subset μ hs]
        exact hlevel l hl
    _ = -eps ^ 2 * walkD A d b R ts + 7 * (R.card : ℝ) * ((walkL d b : ℝ) + 1) * eps ^ 3 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← walkD_def, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

end DriftAndExpansion

end Papers.arxiv_2609_19714
