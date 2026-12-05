module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19405.GeneratorSpectrum
public import Papers.arxiv_2606_19405.Stationary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Order.Compact

/-!
# Equilibrium Eigenvector, Stationary Distribution Bridge, and Active Semigroup Decay

This module formalizes the equilibrium distribution `π` of `generatorMatrix W θ` and its link to
the product-form solution and scalar eigenvalue equation of Section 2.3 (`prop:stationary-random`,
`prop:spectral-gap-random`) of `arXiv:2606.19405v1` under standard Lean axioms:

1. `rightEigvecRaw` and `stationaryDist`: strictly positive normalized right eigenvector `π` of
   `generatorMatrix W θ` for `dominantGrowthRate W θ`, obeying the step-ratio recursion
   (`stationaryDist_step_ratio`).
2. `normFreq`: normalized joint type frequency vector `p(t) = n(t) / ∑_{i,k} n_{i,k}(t)`.
3. Consistency bridge with `Stationary.lean`: `isExpectedCountODE_stationaryDist`,
   `eigenCharFun_dominantGrowthRate_eq_one`, and `stationaryDist_eq_stationaryWeight_div`.
4. `active_semigroup_exp_bound`: exponential convergence of the rescaled active semigroup
   `exp (-(r * t)) • exp (t • activeGeneratorMatrix W θ)` to `perronProjection`.
-/

public section

noncomputable section

open Filter Set
open scoped Matrix Topology Matrix.Norms.Operator

namespace Papers.arxiv_2606_19405

/-! ### 1. Right Perron eigenvector extension and normalized stationary distribution -/

private lemma activePerronData {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW₁ : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀) :
    let _ : Nonempty (ActiveType W) := nonempty_activeType_of_exists_pos_deg hW₁
    ∃ v w : ActiveType W → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
      activeGeneratorMatrix W θ *ᵥ v = (activeGeneratorMatrix W θ).frobeniusEig • v ∧
      (activeGeneratorMatrix W θ)ᵀ *ᵥ w = (activeGeneratorMatrix W θ).frobeniusEig • w ∧
      Matrix.vecMulVec v w =
        (activeGeneratorMatrix_isIrreducibleMetzler (W := W)
          (θ := θ) hβ).perronProjection :=
  let _ : Nonempty (ActiveType W) := nonempty_activeType_of_exists_pos_deg hW₁
  (activeGeneratorMatrix_isIrreducibleMetzler (W := W)
    (θ := θ) hβ).exists_normalized_perron_eigenvectors

private noncomputable def perronRightAct {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW₁ : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀) : ActiveType W → ℝ :=
  (activePerronData hβ hW₁).choose

private lemma perronRightAct_pos {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW₁ : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀) (a : ActiveType W) :
    0 < perronRightAct hβ hW₁ a :=
  (activePerronData hβ hW₁).choose_spec.choose_spec.1 a

private lemma activeGeneratorMatrix_mulVec_perronRightAct {W : DegreeDist}
    {θ : BranchingParams} (hβ : 0 < θ.β) (hW₁ : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀) :
    activeGeneratorMatrix W θ *ᵥ perronRightAct hβ hW₁ =
      dominantGrowthRate W θ • perronRightAct hβ hW₁ := by
  rw [dominantGrowthRate_def]
  exact (activePerronData hβ hW₁).choose_spec.choose_spec.2.2.2.1

/-- Unnormalized positive right eigenvector of `generatorMatrix W θ` for
`dominantGrowthRate W θ`, extending the active Frobenius right eigenvector from `ActiveType W`
to `SatType W`. -/
def rightEigvecRaw {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) : ℝ :=
  have hW₁ : ∃ k ≤ W.maxDeg, 1 ≤ k ∧ 0 < W.w k :=
    let ⟨k₀, hk₀, _, hw⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
    ⟨k₀, hk₀, by omega, hw⟩
  let r := dominantGrowthRate W θ
  let vAct := perronRightAct hβ hW₁
  if hlt : c.1.i < c.1.k then
    vAct ⟨c.1, c.2.1, c.2.2, hlt⟩
  else if hk0 : c.1.k = 0 then
    (W.w 0 / (θ.γ + r)) * ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * vAct b
  else
    (θ.β / (θ.γ + r)) *
      vAct ⟨⟨c.1.k - 1, c.1.k, Nat.sub_le _ _⟩, c.2.1, c.2.2,
        Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos⟩

private lemma rightEigvecRaw_active_eq {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (a : ActiveType W) :
    have hW₁ : ∃ k ≤ W.maxDeg, 1 ≤ k ∧ 0 < W.w k :=
      let ⟨k₀, hk₀, _, hw⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
      ⟨k₀, hk₀, by omega, hw⟩
    rightEigvecRaw hβ hW a.toSupported = perronRightAct hβ hW₁ a := by
  unfold rightEigvecRaw
  rw [ActiveType.toSupported_def]
  dsimp only
  have ha := a.2.2.2
  split_ifs; rfl

theorem rightEigvecRaw_pos {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) :
    0 < rightEigvecRaw hβ hW c := by
  obtain ⟨k₀, hk₀, _, hw₀⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  have hW₁ : ∃ k ≤ W.maxDeg, 1 ≤ k ∧ 0 < W.w k := ⟨k₀, hk₀, by omega, hw₀⟩
  have hr : 0 < θ.γ + dominantGrowthRate W θ := by
    linarith [neg_gamma_lt_dominantGrowthRate hβ hW]
  unfold rightEigvecRaw; dsimp only
  split_ifs with hlt hk0
  · exact perronRightAct_pos hβ hW₁ _
  · have hw0 : 0 < W.w 0 := hk0 ▸ c.2.2
    have hsum_pos : 0 < ∑ b : ActiveType W,
        θ.infRate b.1.k b.1.i * perronRightAct hβ hW₁ b := by
      have : Nonempty (ActiveType W) := nonempty_activeType_of_exists_pos_deg hW₁
      refine Finset.sum_pos (fun b _ => mul_pos ?_ (perronRightAct_pos hβ hW₁ b))
        Finset.univ_nonempty
      rw [BranchingParams.infRate_def]
      exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt b.2.2.2)) hβ
    exact mul_pos (div_pos hw0 hr) hsum_pos
  · exact mul_pos (div_pos hβ hr) (perronRightAct_pos hβ hW₁ _)

theorem generatorMatrix_mulVec_rightEigvecRaw {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    generatorMatrix W θ *ᵥ rightEigvecRaw hβ hW =
      dominantGrowthRate W θ • rightEigvecRaw hβ hW := by
  obtain ⟨k₀, hk₀, _, hw₀⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  have hW₁ : ∃ k ≤ W.maxDeg, 1 ≤ k ∧ 0 < W.w k := ⟨k₀, hk₀, by omega, hw₀⟩
  have hr_ne : θ.γ + dominantGrowthRate W θ ≠ 0 := by
    linarith [neg_gamma_lt_dominantGrowthRate hβ hW]
  have hact_val := rightEigvecRaw_active_eq hβ hW
  ext c
  by_cases hlt : c.1.i < c.1.k
  · let a : ActiveType W := ⟨c.1, c.2.1, c.2.2, hlt⟩
    have hc_eq : a.toSupported = c := by rw [ActiveType.toSupported_def]
    have hact_row := congrFun (activeGeneratorMatrix_mulVec_perronRightAct hβ hW₁) a
    have hfull_eq : (generatorMatrix W θ *ᵥ rightEigvecRaw hβ hW) c =
        (activeGeneratorMatrix W θ *ᵥ perronRightAct hβ hW₁) a := by
      rw [← hc_eq]
      simp only [Matrix.mulVec, dotProduct, activeGeneratorMatrix_apply]
      symm
      refine Finset.sum_of_injOn ActiveType.toSupported
        (fun _ _ _ _ h => ActiveType.toSupported_injective W h)
        (fun _ _ => Finset.mem_univ _) ?_ (fun b _ => by rw [hact_val b])
      intro b _ hb_not
      have hge' : b.1.k ≤ b.1.i := by
        by_contra hlt'; push Not at hlt'
        exact hb_not ⟨⟨b.1, b.2.1, b.2.2, hlt'⟩, Finset.mem_univ _,
          by rw [ActiveType.toSupported_def]⟩
      rw [generatorMatrix_active_row_sat_col_eq_zero W θ a b (le_antisymm b.1.hi hge'),
        zero_mul]
    rw [hfull_eq, hact_row, ← hc_eq]
    simp only [Pi.smul_apply, smul_eq_mul, hact_val a]
  · have hsat : c.1.i = c.1.k := le_antisymm c.1.hi (Nat.not_lt.mp hlt)
    by_cases hk0 : c.1.k = 0
    · have hi0 : c.1.i = 0 := hsat.trans hk0
      rw [generatorMatrix_mulVec_coord_zero W θ _ c hi0]
      have hsum_eq : ∑ b : ActiveType W,
          θ.infRate b.1.k b.1.i * rightEigvecRaw hβ hW b.toSupported =
          ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * perronRightAct hβ hW₁ b :=
        Finset.sum_congr rfl fun b _ => by rw [hact_val b]
      have hc_val : rightEigvecRaw hβ hW c =
          (W.w 0 / (θ.γ + dominantGrowthRate W θ)) *
            ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * perronRightAct hβ hW₁ b := by
        unfold rightEigvecRaw; dsimp only; split_ifs; rfl
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hsum_eq, hk0, hc_val, BranchingParams.exitRate_self]
      field_simp [hr_ne]; ring
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (hsat.symm ▸ hk0)
      have hik' : c.1.k = i' + 1 := hsat.symm.trans hi'
      have hi'_lt : i' < c.1.k := hik' ▸ Nat.lt_succ_self i'
      have hcoord := generatorMatrix_mulVec_coord_succ W θ (rightEigvecRaw hβ hW) c hi'
      dsimp only at hcoord; rw [hcoord]
      let aPrev : ActiveType W := ⟨⟨i', c.1.k, hi'_lt.le⟩, c.2.1, c.2.2, hi'_lt⟩
      have hprev_eq : (⟨⟨i', c.1.k, by have := c.1.hi; omega⟩,
          c.2.1, c.2.2⟩ : SupportedType W) = aPrev.toSupported := by
        rw [ActiveType.toSupported_def]
      have hc_val : rightEigvecRaw hβ hW c =
          (θ.β / (θ.γ + dominantGrowthRate W θ)) * perronRightAct hβ hW₁ aPrev := by
        unfold rightEigvecRaw; dsimp only; split_ifs
        congr 2; apply Subtype.ext
        dsimp only [aPrev]; simp only [ContactType.mk.injEq, and_true]; omega
      have hexit_eq : θ.exitRate c.1.k (i' + 1) = θ.γ := by
        rw [← hik', BranchingParams.exitRate_self]
      have hinf_eq : θ.infRate c.1.k i' = θ.β := by
        rw [BranchingParams.infRate_def, hik']; simp
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hprev_eq, hact_val aPrev, hc_val, hexit_eq, hinf_eq]
      field_simp [hr_ne]; ring

/-- Restriction of `rightEigvecRaw` to active types is a right Frobenius eigenvector of
`activeGeneratorMatrix W θ`. -/
theorem activeGeneratorMatrix_mulVec_rightEigvecRaw {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    activeGeneratorMatrix W θ *ᵥ (fun a : ActiveType W => rightEigvecRaw hβ hW a.toSupported) =
      dominantGrowthRate W θ •
        (fun a : ActiveType W => rightEigvecRaw hβ hW a.toSupported) := by
  ext a
  have hrow := congrFun (generatorMatrix_mulVec_rightEigvecRaw hβ hW) a.toSupported
  simp only [Pi.smul_apply, smul_eq_mul] at hrow ⊢
  rw [← hrow]
  simp only [Matrix.mulVec, dotProduct, activeGeneratorMatrix_apply]
  refine Finset.sum_of_injOn ActiveType.toSupported
    (fun _ _ _ _ h => ActiveType.toSupported_injective W h)
    (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
  intro b _ hb_not
  have hge : b.1.k ≤ b.1.i := by
    by_contra hlt; push Not at hlt
    exact hb_not ⟨⟨b.1, b.2.1, b.2.2, hlt⟩, Finset.mem_univ _,
      by rw [ActiveType.toSupported_def]⟩
  rw [generatorMatrix_active_row_sat_col_eq_zero W θ a b (le_antisymm b.1.hi hge), zero_mul]

/-- Value of `rightEigvecRaw` at the degree-0 saturated type `(0, 0)`. -/
theorem rightEigvecRaw_sat_zero {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) {c : SupportedType W} (hk0 : c.1.k = 0) :
    rightEigvecRaw hβ hW c =
      (W.w 0 / (θ.γ + dominantGrowthRate W θ)) *
        ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * rightEigvecRaw hβ hW b.toSupported := by
  have hi0 : c.1.i = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ c.1.hi)
  have hrow := congrFun (generatorMatrix_mulVec_rightEigvecRaw hβ hW) c
  rw [generatorMatrix_mulVec_coord_zero W θ _ c hi0, hk0, BranchingParams.exitRate_self] at hrow
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have hr_pos : 0 < θ.γ + dominantGrowthRate W θ := by
    linarith [neg_gamma_lt_dominantGrowthRate hβ hW]
  rw [div_mul_eq_mul_div, eq_div_iff hr_pos.ne', mul_comm]
  linarith

/-- Value of `rightEigvecRaw` at a positive-degree saturated type `(k, k)` (`k = i' + 1`). -/
theorem rightEigvecRaw_sat_succ {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) {c : SupportedType W} {i' : ℕ}
    (hsat : c.1.i = c.1.k) (hk : c.1.k = i' + 1) :
    let aPrev : ActiveType W :=
      ⟨⟨i', c.1.k, by omega⟩, c.2.1, c.2.2, by dsimp; omega⟩
    rightEigvecRaw hβ hW c =
      (θ.β / (θ.γ + dominantGrowthRate W θ)) * rightEigvecRaw hβ hW aPrev.toSupported := by
  intro aPrev
  have ha : c.1.i = i' + 1 := hsat.trans hk
  have hrow := congrFun (generatorMatrix_mulVec_rightEigvecRaw hβ hW) c
  have hcoord := generatorMatrix_mulVec_coord_succ W θ (rightEigvecRaw hβ hW) c ha
  dsimp only at hcoord; rw [hcoord] at hrow
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have hexit : θ.exitRate c.1.k (i' + 1) = θ.γ := by rw [← hk, BranchingParams.exitRate_self]
  have hinf : θ.infRate c.1.k i' = θ.β := by rw [BranchingParams.infRate_def, hk]; simp
  have hprev_eq : (⟨⟨i', c.1.k, by have := c.1.hi; omega⟩,
      c.2.1, c.2.2⟩ : SupportedType W) = aPrev.toSupported := by
    rw [ActiveType.toSupported_def]
  rw [hexit, hinf, hprev_eq] at hrow
  have hr_pos : 0 < θ.γ + dominantGrowthRate W θ := by
    linarith [neg_gamma_lt_dominantGrowthRate hβ hW]
  rw [div_mul_eq_mul_div, eq_div_iff hr_pos.ne', mul_comm]
  linarith

/-- Equilibrium joint type frequency vector `π = (π_{i,k})` on `SupportedType W` normalized by
`∑_{i,k} π_{i,k} = 1` (`prop:spectral-gap-random`, line 505). -/
def stationaryDist {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) : ℝ :=
  rightEigvecRaw hβ hW c / ∑ c' : SupportedType W, rightEigvecRaw hβ hW c'

theorem stationaryDist_def {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) :
    stationaryDist hβ hW c =
      rightEigvecRaw hβ hW c / ∑ c' : SupportedType W, rightEigvecRaw hβ hW c' := by
  unfold stationaryDist; rfl

theorem stationaryDist_pos {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) :
    0 < stationaryDist hβ hW c := by
  rw [stationaryDist_def]
  exact div_pos (rightEigvecRaw_pos hβ hW c)
    (Finset.sum_pos (fun c' _ => rightEigvecRaw_pos hβ hW c') Finset.univ_nonempty)

theorem stationaryDist_sum_one {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    ∑ c : SupportedType W, stationaryDist hβ hW c = 1 := by
  simp_rw [stationaryDist_def]
  rw [← Finset.sum_div]
  have hsum_pos : 0 < ∑ c' : SupportedType W, rightEigvecRaw hβ hW c' :=
    Finset.sum_pos (fun c' _ => rightEigvecRaw_pos hβ hW c') Finset.univ_nonempty
  exact div_self hsum_pos.ne'

theorem generatorMatrix_mulVec_stationaryDist {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    generatorMatrix W θ *ᵥ stationaryDist hβ hW =
      dominantGrowthRate W θ • stationaryDist hβ hW := by
  let Z := ∑ c' : SupportedType W, rightEigvecRaw hβ hW c'
  have hvec : stationaryDist hβ hW = Z⁻¹ • rightEigvecRaw hβ hW := by
    ext c; rw [stationaryDist_def, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  rw [hvec, Matrix.mulVec_smul, generatorMatrix_mulVec_rightEigvecRaw hβ hW, smul_comm]

/-- Equilibrium step-ratio identity (line 486 of `arXiv:2606.19405v1`): for `i ≥ 1`,
`π_{i,k} = ((k - i + 1) β / (γ + (k - i) β + r)) π_{i-1,k}`. -/
theorem stationaryDist_step_ratio {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) {i' : ℕ} (ha : c.1.i = i' + 1) :
    let cPrev : SupportedType W :=
      ⟨⟨i', c.1.k, by have := c.1.hi; omega⟩, c.2.1, c.2.2⟩
    stationaryDist hβ hW c =
      (θ.infRate c.1.k i' / (θ.exitRate c.1.k (i' + 1) + dominantGrowthRate W θ)) *
        stationaryDist hβ hW cPrev := by
  intro cPrev
  have hrow := congrFun (generatorMatrix_mulVec_stationaryDist hβ hW) c
  have hcoord := generatorMatrix_mulVec_coord_succ W θ (stationaryDist hβ hW) c ha
  dsimp only at hcoord; rw [hcoord] at hrow
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have hden_pos : 0 < θ.exitRate c.1.k (i' + 1) + dominantGrowthRate W θ := by
    rw [BranchingParams.exitRate_def]
    linarith [neg_gamma_lt_dominantGrowthRate hβ hW, θ.infRate_nonneg c.1.k (i' + 1)]
  rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_comm]
  linarith

/-- Normalized joint type frequency vector `p(t) = n(t) / ∑_{c'} n_{c'}(t)`
(`prop:spectral-gap-random`, line 513). -/
def normFreq (W : DegreeDist) (θ : BranchingParams) (n₀ : SupportedType W → ℝ)
    (t : ℝ) (c : SupportedType W) : ℝ :=
  (NormedSpace.exp (t • generatorMatrix W θ) *ᵥ n₀) c /
    ∑ c' : SupportedType W, (NormedSpace.exp (t • generatorMatrix W θ) *ᵥ n₀) c'

theorem normFreq_def (W : DegreeDist) (θ : BranchingParams) (n₀ : SupportedType W → ℝ)
    (t : ℝ) (c : SupportedType W) :
    normFreq W θ n₀ t c =
      (NormedSpace.exp (t • generatorMatrix W θ) *ᵥ n₀) c /
        ∑ c' : SupportedType W, (NormedSpace.exp (t • generatorMatrix W θ) *ᵥ n₀) c' := by
  unfold normFreq; rfl

/-! ### 2. Consistency bridge with `Stationary.lean` -/

/-- Zero-extension of `stationaryDist hβ hW` to all `(i, k) : ℕ × ℕ`. -/
def stationaryDistExt {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (i k : ℕ) : ℝ :=
  @dite ℝ (i ≤ k ∧ k ≤ W.maxDeg ∧ 0 < W.w k) (Classical.propDecidable _)
    (fun h => stationaryDist hβ hW ⟨⟨i, k, h.1⟩, h.2.1, h.2.2⟩)
    (fun _ => 0)

theorem stationaryDistExt_def {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (i k : ℕ) :
    stationaryDistExt hβ hW i k =
      @dite ℝ (i ≤ k ∧ k ≤ W.maxDeg ∧ 0 < W.w k) (Classical.propDecidable _)
        (fun h => stationaryDist hβ hW ⟨⟨i, k, h.1⟩, h.2.1, h.2.2⟩)
        (fun _ => 0) := by
  unfold stationaryDistExt; rfl

theorem stationaryDistExt_of_mem {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) {i k : ℕ}
    (hik : i ≤ k) (hk : k ≤ W.maxDeg) (hwk : 0 < W.w k) :
    stationaryDistExt hβ hW i k = stationaryDist hβ hW ⟨⟨i, k, hik⟩, hk, hwk⟩ := by
  rw [stationaryDistExt_def]
  split_ifs with h <;> [rfl; exact absurd ⟨hik, hk, hwk⟩ h]

theorem stationaryDistExt_of_not_mem {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) {i k : ℕ}
    (hnot : ¬ (i ≤ k ∧ k ≤ W.maxDeg ∧ 0 < W.w k)) :
    stationaryDistExt hβ hW i k = 0 := by
  rw [stationaryDistExt_def]
  split_ifs; rfl

@[simp]
theorem stationaryDistExt_of_supported {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) :
    stationaryDistExt hβ hW c.1.i c.1.k = stationaryDist hβ hW c :=
  stationaryDistExt_of_mem hβ hW c.1.hi c.2.1 c.2.2

private lemma sum_active_infRate_mul_stationaryDist {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    θ.β * ∑ k' ∈ Finset.range (W.maxDeg + 1),
        ∑ j ∈ Finset.range k', ((k' - j : ℕ) : ℝ) * stationaryDistExt hβ hW j k' =
      ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * stationaryDist hβ hW b.toSupported := by
  let P := (Finset.range (W.maxDeg + 1)).sigma (fun k' => Finset.range k')
  have h1 : ∑ k' ∈ Finset.range (W.maxDeg + 1),
      ∑ j ∈ Finset.range k', ((k' - j : ℕ) : ℝ) * stationaryDistExt hβ hW j k' =
      ∑ p ∈ P, ((p.1 - p.2 : ℕ) : ℝ) * stationaryDistExt hβ hW p.2 p.1 :=
    Finset.sum_sigma' (Finset.range (W.maxDeg + 1)) (fun k' => Finset.range k')
      (fun k' j => ((k' - j : ℕ) : ℝ) * stationaryDistExt hβ hW j k')
  rw [h1, Finset.mul_sum]; symm
  refine Finset.sum_of_injOn (fun b : ActiveType W => (⟨b.1.k, b.1.i⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro ⟨⟨i₁, k₁, _⟩, _⟩ _ ⟨⟨i₂, k₂, _⟩, _⟩ _ heq
    have hk : k₁ = k₂ := congrArg Sigma.fst heq
    have hi : i₁ = i₂ := congrArg Sigma.snd heq
    subst hk hi; rfl
  · intro b _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le b.2.1),
      Finset.mem_range.mpr b.2.2.2⟩
  · intro p hp hp_not
    simp only [P, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp
    have hnot_pos : ¬ (0 < W.w p.1) := fun hpos =>
      hp_not ⟨(⟨⟨p.2, p.1, hp.2.le⟩, hp.1, hpos, hp.2⟩ : ActiveType W), Finset.mem_univ _, rfl⟩
    simp [stationaryDistExt_of_not_mem hβ hW (fun h => hnot_pos h.2.2)]
  · intro b _; dsimp only
    rw [stationaryDistExt_of_mem hβ hW b.1.hi b.2.1 b.2.2.1, ← ActiveType.toSupported_def,
      BranchingParams.infRate_def]; ring

/-- The exponential stationary trajectory `t ↦ exp (dominantGrowthRate W θ * t) • π`
solves the expected type-count ODE system `IsExpectedCountODE W θ` from `Stationary.lean`. -/
theorem isExpectedCountODE_stationaryDist {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    IsExpectedCountODE W θ
      (fun i k t => Real.exp (dominantGrowthRate W θ * t) * stationaryDistExt hβ hW i k) := by
  let r := dominantGrowthRate W θ
  have hexp : ∀ (v t : ℝ),
      HasDerivAt (fun s => Real.exp (r * s) * v) (r * (Real.exp (r * t) * v)) t := by
    intro v t
    have hd := ((Real.hasDerivAt_exp (r * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul r)).mul_const v
    exact hd.congr_deriv (by ring)
  rw [isExpectedCountODE_def]
  refine ⟨fun k hk t => ?_, fun k hk i hi hik t => ?_⟩
  · by_cases hwk : 0 < W.w k
    · let c₀ : SupportedType W := ⟨⟨0, k, Nat.zero_le k⟩, hk, hwk⟩
      have hrow := congrFun (generatorMatrix_mulVec_stationaryDist hβ hW) c₀
      rw [generatorMatrix_mulVec_coord_zero W θ _ c₀ rfl] at hrow
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      have hpi0 := stationaryDistExt_of_mem hβ hW (Nat.zero_le k) hk hwk
      have hpull : ∑ k' ∈ Finset.range (W.maxDeg + 1), ∑ j ∈ Finset.range k',
            ((k' - j : ℕ) : ℝ) * (Real.exp (r * t) * stationaryDistExt hβ hW j k') =
          Real.exp (r * t) * ∑ k' ∈ Finset.range (W.maxDeg + 1), ∑ j ∈ Finset.range k',
            ((k' - j : ℕ) : ℝ) * stationaryDistExt hβ hW j k' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      refine (hexp (stationaryDistExt hβ hW 0 k) t).congr_deriv ?_
      rw [hpull, hpi0, show W.w k * θ.β * (Real.exp (r * t) *
          ∑ k' ∈ Finset.range (W.maxDeg + 1), ∑ j ∈ Finset.range k',
            ((k' - j : ℕ) : ℝ) * stationaryDistExt hβ hW j k') =
        Real.exp (r * t) * (W.w k * (θ.β *
          ∑ k' ∈ Finset.range (W.maxDeg + 1), ∑ j ∈ Finset.range k',
            ((k' - j : ℕ) : ℝ) * stationaryDistExt hβ hW j k')) by ring,
        sum_active_infRate_mul_stationaryDist hβ hW]
      calc r * (Real.exp (r * t) * stationaryDist hβ hW c₀)
          = Real.exp (r * t) * (r * stationaryDist hβ hW c₀) := by ring
        _ = -θ.exitRate k 0 * (Real.exp (r * t) * stationaryDist hβ hW c₀) +
              Real.exp (r * t) * (W.w k * ∑ b : ActiveType W,
                θ.infRate b.1.k b.1.i * stationaryDist hβ hW b.toSupported) := by
            rw [← hrow]; ring
    · have hw0 : W.w k = 0 := le_antisymm (not_lt.mp hwk) (W.w_nonneg k)
      have hpi0 := stationaryDistExt_of_not_mem hβ hW (i := 0) (k := k) (fun h => hwk h.2.2)
      refine (hexp (stationaryDistExt hβ hW 0 k) t).congr_deriv ?_
      simp [hpi0, hw0]
  · by_cases hwk : 0 < W.w k
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
      let c : SupportedType W := ⟨⟨i, k, hik⟩, hk, hwk⟩
      let cPrev : SupportedType W := ⟨⟨i', k, by omega⟩, hk, hwk⟩
      have hrow := congrFun (generatorMatrix_mulVec_stationaryDist hβ hW) c
      have hcoord := generatorMatrix_mulVec_coord_succ W θ (stationaryDist hβ hW) c hi'
      dsimp only at hcoord; rw [hcoord] at hrow
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      have hpic := stationaryDistExt_of_mem hβ hW hik hk hwk
      have hsub : i - 1 = i' := by omega
      have hpicP : stationaryDistExt hβ hW (i - 1) k = stationaryDist hβ hW cPrev := by
        rw [hsub]
        exact stationaryDistExt_of_mem hβ hW (by omega) hk hwk
      have hprev_eq : (⟨⟨i', c.1.k, by dsimp [c]; omega⟩,
          c.2.1, c.2.2⟩ : SupportedType W) = cPrev := rfl
      dsimp only [c] at hrow
      rw [hprev_eq, show i' + 1 = i by omega] at hrow
      refine (hexp (stationaryDistExt hβ hW i k) t).congr_deriv ?_
      rw [hpic, hpicP, hsub]
      calc r * (Real.exp (r * t) * stationaryDist hβ hW c)
          = Real.exp (r * t) * (r * stationaryDist hβ hW c) := by ring
        _ = -θ.exitRate k i * (Real.exp (r * t) * stationaryDist hβ hW c) +
              θ.infRate k i' * (Real.exp (r * t) * stationaryDist hβ hW cPrev) := by
            rw [← hrow]; ring
    · have hpi1 := stationaryDistExt_of_not_mem hβ hW (i := i) (k := k) (fun h => hwk h.2.2)
      have hpi2 := stationaryDistExt_of_not_mem hβ hW (i := i - 1) (k := k) (fun h => hwk h.2.2)
      refine (hexp (stationaryDistExt hβ hW i k) t).congr_deriv ?_
      simp [hpi1, hpi2]

/-- The Frobenius eigenvalue `dominantGrowthRate W θ` solves the scalar eigenvalue equation
`eigenCharFun W θ r = 1` (`eq:rnd-eigen-main`). -/
theorem eigenCharFun_dominantGrowthRate_eq_one {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    eigenCharFun W θ (dominantGrowthRate W θ) = 1 := by
  obtain ⟨k₀, hk₀, _, hw₀⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  have hnontriv : ∃ k ≤ W.maxDeg, ∃ i ≤ k, stationaryDistExt hβ hW i k ≠ 0 := by
    refine ⟨k₀, hk₀, 0, Nat.zero_le k₀, ?_⟩
    rw [stationaryDistExt_of_mem hβ hW (Nat.zero_le k₀) hk₀ hw₀]
    exact (stationaryDist_pos hβ hW _).ne'
  exact ode_exp_ansatz_implies_eigenCharFun W θ (neg_gamma_lt_dominantGrowthRate hβ hW)
    (isExpectedCountODE_stationaryDist hβ hW) hnontriv

/-- Identification of the Perron-Frobenius stationary distribution `stationaryDist hβ hW` with the
normalized product-form weights `stationaryWeight W θ (dominantGrowthRate W θ)` from
`Stationary.lean`. -/
theorem stationaryDist_eq_stationaryWeight_div {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) (c : SupportedType W) :
    stationaryDist hβ hW c =
      stationaryWeight W θ (dominantGrowthRate W θ) c.1.i c.1.k /
        ∑ c' : SupportedType W,
          stationaryWeight W θ (dominantGrowthRate W θ) c'.1.i c'.1.k := by
  let r := dominantGrowthRate W θ
  have hr : -θ.γ < r := neg_gamma_lt_dominantGrowthRate hβ hW
  let S : ℝ := ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * stationaryDist hβ hW b.toSupported
  have hprop : ∀ c' : SupportedType W,
      stationaryDist hβ hW c' = S * stationaryWeight W θ r c'.1.i c'.1.k := by
    intro c'
    have hprod := ode_exp_ansatz_implies_prodFactor W θ hr
      (isExpectedCountODE_stationaryDist hβ hW) c'.2.1 c'.1.hi
    rw [stationaryDistExt_of_supported] at hprod
    let c₀ : SupportedType W := ⟨⟨0, c'.1.k, Nat.zero_le _⟩, c'.2.1, c'.2.2⟩
    have hrow := congrFun (generatorMatrix_mulVec_stationaryDist hβ hW) c₀
    rw [generatorMatrix_mulVec_coord_zero W θ _ c₀ rfl, BranchingParams.exitRate_def,
      BranchingParams.infRate_zero] at hrow
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    have hden_pos : 0 < θ.γ + (c'.1.k : ℝ) * θ.β + r := by
      linarith [mul_nonneg (Nat.cast_nonneg c'.1.k) hβ.le]
    have h0 : stationaryDist hβ hW c₀ = (W.w c'.1.k / (θ.γ + (c'.1.k : ℝ) * θ.β + r)) * S := by
      exact ((eq_div_iff hden_pos.ne').mpr (by dsimp [S]; linarith)).trans
        (mul_div_right_comm _ _ _)
    rw [hprod, stationaryDistExt_of_mem hβ hW (Nat.zero_le _) c'.2.1 c'.2.2, h0,
      stationaryWeight_of_le W θ r c'.1.hi]
    ring
  have hsum_one : 1 = S * ∑ c' : SupportedType W, stationaryWeight W θ r c'.1.i c'.1.k := by
    calc (1 : ℝ) = ∑ c' : SupportedType W, stationaryDist hβ hW c' :=
          (stationaryDist_sum_one hβ hW).symm
      _ = ∑ c' : SupportedType W, S * stationaryWeight W θ r c'.1.i c'.1.k :=
          Finset.sum_congr rfl fun c' _ => hprop c'
      _ = S * ∑ c' : SupportedType W, stationaryWeight W θ r c'.1.i c'.1.k :=
          (Finset.mul_sum _ _ _).symm
  have hZ_ne : ∑ c' : SupportedType W, stationaryWeight W θ r c'.1.i c'.1.k ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hsum_one; exact one_ne_zero hsum_one
  rw [eq_div_iff hZ_ne]
  calc stationaryDist hβ hW c *
        ∑ c' : SupportedType W, stationaryWeight W θ r c'.1.i c'.1.k
      = (S * ∑ c' : SupportedType W, stationaryWeight W θ r c'.1.i c'.1.k) *
          stationaryWeight W θ r c.1.i c.1.k := by rw [hprop c]; ring
    _ = stationaryWeight W θ r c.1.i c.1.k := by rw [← hsum_one, one_mul]

/-! ### 3. Exponential decay of the rescaled active semigroup -/

private lemma exp_one_smul_mulVec_eig {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {v : n → ℝ} {r : ℝ} (hBv : B *ᵥ v = r • v) :
    NormedSpace.exp ((1 : ℝ) • B) *ᵥ v = Real.exp r • v := by
  let curve : ℝ → n → ℝ := fun s => Real.exp (r * s) • v
  have hcurve0 : curve 0 = v := by simp [curve]
  have hcurve_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt curve (B *ᵥ curve s) s := by
    intro s _; rw [hasDerivAt_pi]; intro a
    have hd := ((Real.hasDerivAt_exp (r * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul r)).mul_const (v a)
    have hrhs : (B *ᵥ curve s) a = (Real.exp (r * s) * r) * v a := by
      dsimp [curve]
      rw [Matrix.mulVec_smul, hBv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    exact hd.congr_deriv hrhs.symm
  have h1 := Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivAt hcurve0 hcurve_deriv zero_le_one
  simpa [curve, mul_one] using h1.symm

/-- Exponential convergence of the rescaled active semigroup
`Real.exp (-(r * t)) • NormedSpace.exp (t • activeGeneratorMatrix W θ)` to `perronProjection`. -/
theorem active_semigroup_exp_bound {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW₁ : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀) :
    let _ : Nonempty (ActiveType W) := nonempty_activeType_of_exists_pos_deg hW₁
    let hA := activeGeneratorMatrix_isIrreducibleMetzler (W := W) (θ := θ) hβ
    ∃ δ₁ > 0, ∃ C₁ > 0, ∀ t ≥ 0,
      ‖Real.exp (-(dominantGrowthRate W θ * t)) •
        NormedSpace.exp (t • activeGeneratorMatrix W θ) - hA.perronProjection‖ ≤
        C₁ * Real.exp (-δ₁ * t) := by
  have : Nonempty (ActiveType W) := nonempty_activeType_of_exists_pos_deg hW₁
  let Aact := activeGeneratorMatrix W θ
  have hA := activeGeneratorMatrix_isIrreducibleMetzler (W := W) (θ := θ) hβ
  let r := dominantGrowthRate W θ
  let P := hA.perronProjection
  let M : Matrix (ActiveType W) (ActiveType W) ℝ := NormedSpace.exp ((1 : ℝ) • Aact)
  have hM_pos : ∀ a b, 0 < M a b := fun a b => hA.exp_smul_pos zero_lt_one a b
  have hM_prim : M.IsPrimitive :=
    ⟨fun a b => (hM_pos a b).le, 1, Nat.one_pos, by simpa using hM_pos⟩
  obtain ⟨vAct, wAct, hvAct, hwAct, hwvAct, hAv', hAw', hProj⟩ :=
    hA.exists_normalized_perron_eigenvectors
  have hAv : Aact *ᵥ vAct = r • vAct := by
    dsimp [Aact, r]; rw [dominantGrowthRate_def]; exact hAv'
  have hAw : Aactᵀ *ᵥ wAct = r • wAct := by
    dsimp [Aact, r]; rw [dominantGrowthRate_def]; exact hAw'
  have hMv : M *ᵥ vAct = Real.exp r • vAct := exp_one_smul_mulVec_eig Aact hAv
  have hMw : Mᵀ *ᵥ wAct = Real.exp r • wAct := by
    have hMT : NormedSpace.exp ((1 : ℝ) • Aactᵀ) = Mᵀ := by
      dsimp [M]; rw [one_smul, one_smul, Matrix.exp_transpose]
    rw [← hMT]
    exact exp_one_smul_mulVec_eig Aactᵀ hAw
  have hM_root : M.perronRoot = Real.exp r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_prim.isIrreducible (Real.exp_pos r).le hvAct hMv
  have hM_proj : hM_prim.isIrreducible.perronProjection = P := by
    rw [← hM_prim.isIrreducible.vecMulVec_eq_perronProjection hvAct hwAct hMv hMw hwvAct]
    exact hProj
  obtain ⟨rM, _, hrM_eq, vM, wM, hvM, hwM, hwvM, ρ, hρ, C₀, hC₀, hMvM, hMwM,
    _, _, _, _, hexpM, _⟩ := hM_prim.exists_perronProjection_exp_bound
  have hrM_val : rM = Real.exp r := hrM_eq.trans hM_root
  have hP_val : Matrix.vecMulVec vM wM = P :=
    (hM_prim.isIrreducible.vecMulVec_eq_perronProjection hvM hwM hMvM hMwM hwvM).trans hM_proj
  let Cdisc : ℝ := C₀ + ‖(1 : Matrix (ActiveType W) (ActiveType W) ℝ) - P‖
  have hCdisc_pos : 0 < Cdisc := add_pos_of_pos_of_nonneg hC₀ (norm_nonneg _)
  let E : ℝ → Matrix (ActiveType W) (ActiveType W) ℝ :=
    fun s => Real.exp (-(r * s)) • NormedSpace.exp (s • Aact)
  have hE_add : ∀ s u : ℝ, E (s + u) = E s * E u := by
    intro s u; dsimp [E]
    have hcomm : Commute (s • Aact) (u • Aact) := ((Commute.refl Aact).smul_left s).smul_right u
    rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Real.exp_add]
    congr 2; ring
  have hE_nat : ∀ m : ℕ, E (m : ℝ) = ((Real.exp r)⁻¹ • M) ^ m := by
    intro m; induction m with
    | zero => simp [E, NormedSpace.exp_zero]
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, hE_add, ih, pow_succ]
      congr 1; dsimp [E, M]; rw [mul_one, Real.exp_neg]
  have hE_disc : ∀ m : ℕ, ‖E (m : ℝ) - P‖ ≤ Cdisc * ρ ^ m := by
    intro m; rw [hE_nat]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero]
      linarith [le_add_of_nonneg_left hC₀.le
        (a := ‖(1 : Matrix (ActiveType W) (ActiveType W) ℝ) - P‖)]
    · have h1 := (hexpM m hm).1
      rw [hrM_val, hP_val] at h1
      have hC_le : C₀ ≤ Cdisc := le_add_of_nonneg_right (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_right hC_le (pow_pos hρ.1 m).le]
  have hPE : ∀ τ : ℝ, P * E τ = P := by
    intro τ; dsimp [E]; rw [Matrix.mul_smul]
    have hPE_exp : P * NormedSpace.exp (τ • Aact) = Real.exp (r * τ) • P := by
      have hPA : P * Aact = r • P := by
        dsimp [P, Aact, r]; rw [dominantGrowthRate_def]; exact hA.perronProjection_mul
      have hpow : ∀ k : ℕ, P * (τ • Aact) ^ k = ((r * τ) ^ k) • P := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_smul, hPA,
            smul_smul, smul_smul, pow_succ]
          congr 1; ring
      have hsum : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (τ • Aact) ^ k)
          (NormedSpace.exp (τ • Aact)) := by
        rw [NormedSpace.exp_eq_tsum ℝ]
        have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • Aact)).hasSum
        simp_rw [NormedSpace.expSeries_apply_eq] at hs
        exact hs
      have hlim : Tendsto (fun N : ℕ =>
          ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • (P * (τ • Aact) ^ k))
          atTop (𝓝 (P * NormedSpace.exp (τ • Aact))) := by
        have hcont : Continuous (fun X : Matrix (ActiveType W) (ActiveType W) ℝ => P * X) :=
          continuous_const.mul continuous_id
        have h1 := (hcont.tendsto _).comp hsum.tendsto_sum_nat
        refine h1.congr fun N => ?_
        dsimp only [Function.comp_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul]
      have hsumR : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (r * τ) ^ k)
          (Real.exp (r * τ)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) (r * τ)).hasSum
        simp_rw [NormedSpace.expSeries_apply_eq, smul_eq_mul] at hs
        exact hs
      have hlim2 : Tendsto (fun N : ℕ =>
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * (r * τ) ^ k) • P)
          atTop (𝓝 (Real.exp (r * τ) • P)) := hsumR.tendsto_sum_nat.smul_const P
      have heq_seq : (fun N : ℕ =>
          ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • (P * (τ • Aact) ^ k)) =
          (fun N : ℕ => (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * (r * τ) ^ k) • P) := by
        funext N; rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ => by rw [hpow, smul_smul]
      rw [heq_seq] at hlim
      exact tendsto_nhds_unique hlim hlim2
    rw [hPE_exp, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hE_cont : Continuous (fun τ : ℝ => ‖E τ‖) := Continuous.norm
    (Continuous.smul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
  obtain ⟨τ₀, _, hτ₀⟩ := isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩)
    hE_cont.continuousOn
  let BE : ℝ := ‖E τ₀‖ + 1
  have hBE_pos : 0 < BE := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hBE_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖E τ‖ ≤ BE := fun τ hτ =>
    (hτ₀ hτ).trans (le_add_of_nonneg_right zero_le_one)
  let δ₁ : ℝ := -Real.log ρ
  have hδ₁_pos : 0 < δ₁ := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  let C₁ : ℝ := Cdisc * BE / ρ
  refine ⟨δ₁, hδ₁_pos, C₁, div_pos (mul_pos hCdisc_pos hBE_pos) hρ.1, fun t ht => ?_⟩
  let m : ℕ := Nat.floor t
  let τ : ℝ := t - (m : ℝ)
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hdiff : E t - P = (E (m : ℝ) - P) * E τ := by
    rw [show t = (m : ℝ) + τ by ring, hE_add, sub_mul, hPE τ]
  have hpow_le : ρ ^ m ≤ ρ ^ (t - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le (by linarith)
  have hrpow_eq : ρ ^ (t - 1) = ρ⁻¹ * Real.exp (-δ₁ * t) := by
    rw [Real.rpow_sub hρ.1, Real.rpow_one, Real.rpow_def_of_pos hρ.1,
      show Real.log ρ * t = -δ₁ * t by dsimp [δ₁]; ring, div_eq_mul_inv, mul_comm]
  calc ‖E t - P‖ = ‖(E (m : ℝ) - P) * E τ‖ := by rw [hdiff]
    _ ≤ ‖E (m : ℝ) - P‖ * ‖E τ‖ := norm_mul_le _ _
    _ ≤ (Cdisc * ρ ^ m) * BE :=
        mul_le_mul (hE_disc m) (hBE_bound τ ⟨by linarith, by linarith⟩) (norm_nonneg _)
          (mul_nonneg hCdisc_pos.le (pow_nonneg hρ.1.le m))
    _ ≤ (Cdisc * (ρ⁻¹ * Real.exp (-δ₁ * t))) * BE :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrpow_eq ▸ hpow_le) hCdisc_pos.le) hBE_pos.le
    _ = C₁ * Real.exp (-δ₁ * t) := by dsimp [C₁]; rw [div_eq_mul_inv]; ring

end Papers.arxiv_2606_19405
