module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14802.StabilityNorms

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-Time Tree Contraction and Ball Invariance for Time-Dependent Recursions

This module formalizes Subsection 3.3 and Proposition 1 of `arXiv:2608.14802v1`: the perturbation
estimates and tangent-space Fréchet derivative of the local spin-flip field map `H_t^{[k]}`,
asymptotic `1 + o(1)` Lipschitz control of `H_t^{[k]}` in the canonical `(Q, l)`-reversible norm
`‖·‖_l`, uniform long-time `d`-tree contraction of the time-dependent inhomogeneous recursions
`G_t^{[k]} = H_t^{[k]} ∘ F` around an `f`-stable fixed point `l`, the drift estimate on
`‖H_t^{[k]}(v) - v‖_l`, and eventual uniform invariance `G_t^{[k]}((U_r)^d) ⊆ U_r`.

## Main declarations

- `Papers.arxiv_2608_14802.spinFlipEpsMax`, `Papers.arxiv_2608_14802.sup'_abs_spinFlipEps_eq`,
  `Papers.arxiv_2608_14802.tendsto_spinFlipEpsMax_atTop_zero`,
  `Papers.arxiv_2608_14802.one_sub_spinFlipEpsMax_le`,
  `Papers.arxiv_2608_14802.l1Norm_spinFlipEps_mul_le_adaptedNorm`,
  `Papers.arxiv_2608_14802.abs_sum_spinFlipEps_mul_le_adaptedNorm`,
  `Papers.arxiv_2608_14802.l1Norm_one_add_spinFlipEps_mul_le`
- `Papers.arxiv_2608_14802.spinFlipFieldMapDiff`,
  `Papers.arxiv_2608_14802.spinFlipFieldMapDiff_apply`,
  `Papers.arxiv_2608_14802.spinFlipDiffBound`, `Papers.arxiv_2608_14802.spinFlipLipFactor`,
  `Papers.arxiv_2608_14802.adaptedOpNorm_spinFlipFieldMapDiff_le`,
  `Papers.arxiv_2608_14802.adaptedNorm_spinFlipFieldMap_sub_le`
- `Papers.arxiv_2608_14802.adaptedTimeDepInhomRecursion`,
  `Papers.arxiv_2608_14802.exists_thresholds_isTreeContractionOnWith_adaptedTimeDep`
- `Papers.arxiv_2608_14802.adaptedNorm_spinFlipFieldMap_sub_self_eq`,
  `Papers.arxiv_2608_14802.adaptedNorm_spinFlipFieldMap_sub_self_le`,
  `Papers.arxiv_2608_14802.exists_time_mapsTo_adaptedBall_adaptedTimeDep`,
  `Papers.arxiv_2608_14802.exists_radius_time_isTreeContractionOnWith_adaptedTimeDep`,
  `Papers.arxiv_2608_14802.exists_radius_time_contraction_adaptedSimplexBall`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{prop: time-dependent map: tree contraction}`,
`\label{eq: Estimate g_t^{[k]}(x)-x}`, `\label{eq: Representation g_t^{[k]}(v)-v}`, and
`\label{ineq: Invariance of G_t near BL arbitrary norm}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset Filter Topology

/-! ### 1. Spin-Flip Perturbation Norm `‖ε_t^{[k]}‖_{max}` and Norm Estimates `(3.18)`–`(3.21)` -/

section PerturbationEstimates

/-- Uniform coordinatewise maximum `(q - 1) exp(-(q / (q - 1)) t)` of `|spinFlipEps S t k i|`. -/
noncomputable def spinFlipEpsMax (S : Type*) [Fintype S] (t : ℝ) : ℝ :=
  ((Fintype.card S : ℝ) - 1) *
    Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t)

theorem spinFlipEpsMax_def (S : Type*) [Fintype S] (t : ℝ) :
    spinFlipEpsMax S t = ((Fintype.card S : ℝ) - 1) *
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) := rfl

variable {S : Type*} [Fintype S]

private theorem l1Norm_sub_le (u w : S → ℝ) : l1Norm (u - w) ≤ l1Norm u + l1Norm w := by
  have hneg : l1Norm (-w) = l1Norm w := by simp [l1Norm_def]
  simpa [sub_eq_add_neg, hneg] using l1Norm_add_le u (-w)

private theorem spinFlipDecayRate_pos [Nontrivial S] :
    0 < (Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1) := by
  have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  exact div_pos (by linarith) (by linarith)

/-- Strict positivity of `spinFlipEpsMax S t` for `[Nontrivial S]`. -/
theorem spinFlipEpsMax_pos [Nontrivial S] (t : ℝ) : 0 < spinFlipEpsMax S t := by
  have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  rw [spinFlipEpsMax_def]
  exact mul_pos (by linarith) (Real.exp_pos _)

/-- Diagonal attainment `spinFlipEps S t k k = spinFlipEpsMax S t`. -/
theorem spinFlipEps_self_eq_spinFlipEpsMax [Nonempty S] (t : ℝ) (k : S) :
    spinFlipEps S t k k = spinFlipEpsMax S t :=
  spinFlipEps_self t k

/-- Coordinatewise bound `|spinFlipEps S t k i| ≤ spinFlipEpsMax S t`. -/
theorem abs_spinFlipEps_le_spinFlipEpsMax [Nontrivial S] (t : ℝ) (k i : S) :
    |spinFlipEps S t k i| ≤ spinFlipEpsMax S t :=
  abs_spinFlipEps_le t k i

/-- Exact `ℓ^∞` identity `max_{i ∈ S} |ε_{t,i}^{[k]}| = spinFlipEpsMax S t` for all `k : S`. -/
theorem sup'_abs_spinFlipEps_eq [Nontrivial S] (t : ℝ) (k : S) :
    univ.sup' univ_nonempty (fun i ↦ |spinFlipEps S t k i|) = spinFlipEpsMax S t := by
  refine le_antisymm (sup'_le univ_nonempty _ fun i _ ↦ abs_spinFlipEps_le_spinFlipEpsMax t k i) ?_
  have hk := le_sup' (fun i ↦ |spinFlipEps S t k i|) (mem_univ k)
  rwa [spinFlipEps_self_eq_spinFlipEpsMax, abs_of_pos (spinFlipEpsMax_pos t)] at hk

/-- Exponential decay `spinFlipEpsMax S t → 0` as `t → ∞`. -/
theorem tendsto_spinFlipEpsMax_atTop_zero [Nontrivial S] :
    Tendsto (spinFlipEpsMax S) atTop (𝓝 0) := by
  have hrate := spinFlipDecayRate_pos (S := S)
  have hexp : Tendsto
      (fun t : ℝ ↦ Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t))
      atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)).congr
      fun t ↦ by simp [neg_mul]
  have h0 := hexp.const_mul ((Fintype.card S : ℝ) - 1)
  rw [mul_zero] at h0
  exact h0.congr fun t ↦ (spinFlipEpsMax_def S t).symm

/-- Diagonal multiplication bound `‖E_t^{[k]} u‖₁ ≤ spinFlipEpsMax S t * ‖u‖₁` on `S → ℝ`. -/
theorem l1Norm_spinFlipEps_mul_le [Nontrivial S] (t : ℝ) (k : S) (u : S → ℝ) :
    l1Norm (fun i ↦ spinFlipEps S t k i * u i) ≤ spinFlipEpsMax S t * l1Norm u := by
  rw [l1Norm_def, l1Norm_def, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_spinFlipEps_le_spinFlipEpsMax t k i) (abs_nonneg _)

/-- Inner-product bound `|⟨ε_t^{[k]}, u⟩| ≤ spinFlipEpsMax S t * ‖u‖₁` on `S → ℝ`. -/
theorem abs_sum_spinFlipEps_mul_le [Nontrivial S] (t : ℝ) (k : S) (u : S → ℝ) :
    |∑ j, spinFlipEps S t k j * u j| ≤ spinFlipEpsMax S t * l1Norm u :=
  (abs_sum_le_sum_abs _ _).trans (l1Norm_spinFlipEps_mul_le t k u)

/-- Simplex inner-product bound `|⟨ε_t^{[k]}, v⟩| ≤ spinFlipEpsMax S t` for `v ∈ simplex S`. -/
theorem abs_sum_spinFlipEps_mul_le_of_mem_simplex [Nontrivial S] (t : ℝ) (k : S)
    {v : S → ℝ} (hv : v ∈ simplex S) :
    |∑ j, spinFlipEps S t k j * v j| ≤ spinFlipEpsMax S t := by
  simpa [l1Norm_eq_one_of_mem_simplex hv] using abs_sum_spinFlipEps_mul_le t k v

/-- Denominator lower bound `1 - spinFlipEpsMax S t ≤ 1 + ⟨ε_t^{[k]}, v⟩` on `simplex S`. -/
theorem one_sub_spinFlipEpsMax_le [Nontrivial S] (t : ℝ) (k : S)
    {v : S → ℝ} (hv : v ∈ simplex S) :
    1 - spinFlipEpsMax S t ≤ 1 + ∑ j, spinFlipEps S t k j * v j := by
  have habs := neg_le_of_abs_le (abs_sum_spinFlipEps_mul_le_of_mem_simplex t k hv)
  linarith

/-- Strict positivity `0 < 1 + ⟨ε_t^{[k]}, v⟩` on `simplex S` whenever `spinFlipEpsMax S t < 1`. -/
theorem one_add_sum_spinFlipEps_mul_pos [Nontrivial S] {t : ℝ}
    (ht : spinFlipEpsMax S t < 1) (k : S) {v : S → ℝ} (hv : v ∈ simplex S) :
    0 < 1 + ∑ j, spinFlipEps S t k j * v j :=
  (sub_pos.mpr ht).trans_le (one_sub_spinFlipEpsMax_le t k hv)

/-- Tangent-space `E_t^{[k]} h` estimate
`‖E_t^{[k]} h‖₁ ≤ (1 / c₁) * spinFlipEpsMax S t * ‖h‖_l` for `h ∈ simplexTangent S`. -/
theorem l1Norm_spinFlipEps_mul_le_adaptedNorm [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    (t : ℝ) (k : S) {h : S → ℝ} (hh : h ∈ simplexTangent S) :
    l1Norm (fun i ↦ spinFlipEps S t k i * h i) ≤
      (1 / adaptedL1LowerConst hQ hl) * spinFlipEpsMax S t * adaptedNorm Q l h := by
  have hc₁_pos : 0 < adaptedL1LowerConst hQ hl := adaptedL1LowerConst_pos hQ hl
  have hl1 : l1Norm h ≤ (1 / adaptedL1LowerConst hQ hl) * adaptedNorm Q l h := by
    rw [one_div_mul_eq_div, le_div_iff₀' hc₁_pos]
    exact adaptedL1LowerConst_mul_l1Norm_le hQ hl hh
  exact ((l1Norm_spinFlipEps_mul_le t k h).trans
    (mul_le_mul_of_nonneg_left hl1 (spinFlipEpsMax_pos t).le)).trans_eq (by ring)

/-- Tangent-space pairing estimate `|⟨ε_t^{[k]}, h⟩| ≤ (1 / c₁) * spinFlipEpsMax S t * ‖h‖_l`
for `h ∈ simplexTangent S`. -/
theorem abs_sum_spinFlipEps_mul_le_adaptedNorm [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    (t : ℝ) (k : S) {h : S → ℝ} (hh : h ∈ simplexTangent S) :
    |∑ j, spinFlipEps S t k j * h j| ≤
      (1 / adaptedL1LowerConst hQ hl) * spinFlipEpsMax S t * adaptedNorm Q l h :=
  (abs_sum_le_sum_abs _ _).trans (l1Norm_spinFlipEps_mul_le_adaptedNorm hQ hl t k hh)

/-- Simplex numerator estimate `‖(I + E_t^{[k]}) v‖₁ ≤ 1 + spinFlipEpsMax S t` on `simplex S`. -/
theorem l1Norm_one_add_spinFlipEps_mul_le [Nontrivial S] (t : ℝ) (k : S)
    {v : S → ℝ} (hv : v ∈ simplex S) :
    l1Norm (fun i ↦ (1 + spinFlipEps S t k i) * v i) ≤ 1 + spinFlipEpsMax S t := by
  have heq : (fun i ↦ (1 + spinFlipEps S t k i) * v i) =
      v + fun i ↦ spinFlipEps S t k i * v i := by
    ext i; simp only [Pi.add_apply]; ring
  rw [heq]
  refine (l1Norm_add_le _ _).trans ?_
  have h1 := l1Norm_spinFlipEps_mul_le t k v
  rw [l1Norm_eq_one_of_mem_simplex hv, mul_one] at h1
  rw [l1Norm_eq_one_of_mem_simplex hv]
  linarith

end PerturbationEstimates

/-! ### 2. Tangent Differential `DH_t^{[k]}(v)` and Operator-Norm Estimate `(3.15)` -/

section FieldMapDifferential

variable {S : Type*} [Fintype S]

private theorem sum_spinFlipFieldMap_zero_or_one (t : ℝ) (k : S) (x : S → ℝ) :
    (∑ i, spinFlipFieldMap S t k x i) = 0 ∨ (∑ i, spinFlipFieldMap S t k x i) = 1 := by
  simp_rw [spinFlipFieldMap_apply, ← sum_div]
  by_cases h : ∑ j, spinFlipProb S t j k * x j = 0
  · left; simp [h]
  · right; exact div_self h

/-- The Fréchet derivative of `spinFlipFieldMap S t k` maps every vector into `simplexTangent S`. -/
theorem fderiv_spinFlipFieldMap_mem_simplexTangent (t : ℝ) (k : S) (v u : S → ℝ) :
    fderiv ℝ (spinFlipFieldMap S t k) v u ∈ simplexTangent S :=
  fderiv_mem_simplexTangent_of_sum_zero_or_one (spinFlipFieldMap S t k)
    (sum_spinFlipFieldMap_zero_or_one t k) v u

end FieldMapDifferential

/-- Tangent differential `DH_t^{[k]}(v) : simplexTangent S →L[ℝ] simplexTangent S` of
`spinFlipFieldMap S t k`. -/
noncomputable def spinFlipFieldMapDiff (S : Type*) [Fintype S] (t : ℝ) (k : S) (v : S → ℝ) :
    simplexTangent S →L[ℝ] simplexTangent S :=
  ((fderiv ℝ (spinFlipFieldMap S t k) v).domRestrict (simplexTangent S)).codRestrict
    (simplexTangent S) fun h ↦ fderiv_spinFlipFieldMap_mem_simplexTangent t k v h.1

/-- Open half-space `{v : S → ℝ | 0 < 1 + ⟨ε_t^{[k]}, v⟩}` on which the perturbation quotient
representation of `H_t^{[k]}` has positive denominator. -/
def posSpinFlipEpsSet (S : Type*) [Fintype S] (t : ℝ) (k : S) : Set (S → ℝ) :=
  {v : S → ℝ | 0 < 1 + ∑ j, spinFlipEps S t k j * v j}

section FieldMapDifferentialBody

variable {S : Type*} [Fintype S]

theorem spinFlipFieldMapDiff_def (t : ℝ) (k : S) (v : S → ℝ) (h : simplexTangent S) :
    (spinFlipFieldMapDiff S t k v h).1 = fderiv ℝ (spinFlipFieldMap S t k) v h.1 := rfl

@[simp] theorem coe_spinFlipFieldMapDiff_apply (t : ℝ) (k : S) (v : S → ℝ)
    (h : simplexTangent S) :
    (spinFlipFieldMapDiff S t k v h : S → ℝ) = fderiv ℝ (spinFlipFieldMap S t k) v h.1 := rfl

/-- Explicit Fréchet derivative of `spinFlipFieldMap S t k` at any `v` with nonzero denominator
`∑ j, spinFlipProb S t j k * v j ≠ 0`. -/
theorem hasFDerivAt_spinFlipFieldMap (t : ℝ) (k : S) {v : S → ℝ}
    (hden : ∑ j, spinFlipProb S t j k * v j ≠ 0) :
    HasFDerivAt (spinFlipFieldMap S t k)
      (ContinuousLinearMap.pi fun i ↦
        let Z := ∑ j : S, spinFlipProb S t j k * v j
        let num' : S → (S → ℝ) →L[ℝ] ℝ := fun j ↦
          spinFlipProb S t j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) j
        Z⁻¹ • num' i - ((spinFlipProb S t i k * v i) / Z ^ 2) • ∑ j : S, num' j) v := by
  rw [hasFDerivAt_pi]; intro i
  let num' : S → (S → ℝ) →L[ℝ] ℝ := fun j ↦
    spinFlipProb S t j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) j
  have hnum : ∀ j, HasFDerivAt (fun x : S → ℝ ↦ spinFlipProb S t j k * x j) (num' j) v :=
    fun j ↦ (num' j).hasFDerivAt
  have hsum : HasFDerivAt (fun x : S → ℝ ↦ ∑ j : S, spinFlipProb S t j k * x j)
      (∑ j : S, num' j) v :=
    (HasFDerivAt.sum fun j (_ : j ∈ (univ : Finset S)) ↦ hnum j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_apply])
  exact hasFDerivAt_div_real (hnum i) hsum hden

/-- Explicit Fréchet derivative of the perturbation quotient map
`v ↦ ((1 + ε_t^{[k]}) ⊙ v) / (1 + ⟨ε_t^{[k]}, v⟩)` at every `v ∈ posSpinFlipEpsSet S t k`. -/
theorem hasFDerivAt_spinFlipEpsQuotient (t : ℝ) (k : S) {v : S → ℝ}
    (hv : v ∈ posSpinFlipEpsSet S t k) :
    HasFDerivAt
      (fun x : S → ℝ ↦ fun i : S ↦
        ((1 + spinFlipEps S t k i) * x i) / (1 + ∑ j, spinFlipEps S t k j * x j))
      (ContinuousLinearMap.pi fun i ↦
        let D := 1 + ∑ j : S, spinFlipEps S t k j * v j
        let num' := (1 + spinFlipEps S t k i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i
        let den' := ∑ j : S, spinFlipEps S t k j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) j
        D⁻¹ • num' - (((1 + spinFlipEps S t k i) * v i) / D ^ 2) • den') v := by
  rw [hasFDerivAt_pi]; intro i
  let num' : (S → ℝ) →L[ℝ] ℝ := (1 + spinFlipEps S t k i) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i
  let denTerm : S → (S → ℝ) →L[ℝ] ℝ := fun j ↦
    spinFlipEps S t k j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) j
  have hden : HasFDerivAt (fun x : S → ℝ ↦ 1 + ∑ j : S, spinFlipEps S t k j * x j)
      (∑ j : S, denTerm j) v := by
    have hs : HasFDerivAt (fun x : S → ℝ ↦ ∑ j : S, spinFlipEps S t k j * x j)
        (∑ j : S, denTerm j) v :=
      (HasFDerivAt.sum fun j (_ : j ∈ (univ : Finset S)) ↦ (denTerm j).hasFDerivAt
        ).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_apply, denTerm])
    exact ((hasFDerivAt_const (1 : ℝ) v).add hs).congr_fderiv (zero_add _)
  exact hasFDerivAt_div_real num'.hasFDerivAt hden hv.ne'

/-- Coordinatewise tangent differential formula for `spinFlipFieldMapDiff S t k v h` at any
`v : S → ℝ` with `∑ j, v j = 1` and `0 < 1 + ⟨ε_t^{[k]}, v⟩`. -/
theorem spinFlipFieldMapDiff_apply [Nonempty S] (t : ℝ) (k : S) {v : S → ℝ}
    (hv_sum : ∑ j, v j = 1) (hpos : 0 < 1 + ∑ j, spinFlipEps S t k j * v j)
    (h : simplexTangent S) (i : S) :
    (spinFlipFieldMapDiff S t k v h).1 i =
      ((1 + spinFlipEps S t k i) * h.1 i) / (1 + ∑ j, spinFlipEps S t k j * v j) -
        (((1 + spinFlipEps S t k i) * v i) / (1 + ∑ j, spinFlipEps S t k j * v j) ^ 2) *
          (∑ j, spinFlipEps S t k j * h.1 j) := by
  set q : ℝ := (Fintype.card S : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  set Z : ℝ := ∑ j, spinFlipProb S t j k * v j
  set D : ℝ := 1 + ∑ j, spinFlipEps S t k j * v j
  have hD_eq : D = q * Z := by
    dsimp [D, Z]
    simp_rw [spinFlipEps_def, sub_mul, sum_sub_distrib, one_mul, hv_sum, mul_assoc, ← mul_sum]
    ring
  have hZ_ne : Z ≠ 0 := fun h0 ↦ hpos.ne' (by rw [hD_eq, h0, mul_zero])
  have hnum_i : ∀ u : S → ℝ, (1 + spinFlipEps S t k i) * u i = q * (spinFlipProb S t i k * u i) :=
    fun u ↦ by rw [spinFlipEps_def]; ring
  have hsum_h : ∑ j, spinFlipEps S t k j * h.1 j = q * ∑ j, spinFlipProb S t j k * h.1 j := by
    have hh0 : ∑ j, h.1 j = 0 := mem_simplexTangent_iff.mp h.2
    simp_rw [spinFlipEps_def, sub_mul, sum_sub_distrib, one_mul, hh0, mul_assoc, ← mul_sum]
    ring
  rw [spinFlipFieldMapDiff_def, (hasFDerivAt_spinFlipFieldMap t k hZ_ne).fderiv]
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sub, FunLike.coe_smul, sum_apply,
    Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  change Z⁻¹ * (spinFlipProb S t i k * h.1 i) -
    spinFlipProb S t i k * v i / Z ^ 2 * ∑ j, spinFlipProb S t j k * h.1 j =
    (1 + spinFlipEps S t k i) * h.1 i / D -
      (1 + spinFlipEps S t k i) * v i / D ^ 2 * ∑ j, spinFlipEps S t k j * h.1 j
  rw [hnum_i h.1, hnum_i v, hsum_h, hD_eq]
  field_simp [hq_ne, hZ_ne]

/-- Asymptotically vanishing upper bound on `‖DH_t^{[k]}(v) - I‖_l` across `v ∈ simplex S`. -/
noncomputable def spinFlipDiffBound {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) (t : ℝ) : ℝ :=
  (adaptedL1UpperConst Q l / adaptedL1LowerConst hQ hl) *
    (2 * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t) +
      (1 + spinFlipEpsMax S t) * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t) ^ 2)

/-- Uniform Lipschitz factor `ρ_t = 1 + spinFlipDiffBound hQ hl t` for `H_t^{[k]}` in `‖·‖_l`. -/
noncomputable def spinFlipLipFactor {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) (t : ℝ) : ℝ :=
  1 + spinFlipDiffBound hQ hl t

theorem spinFlipLipFactor_def {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) (t : ℝ) :
    spinFlipLipFactor hQ hl t = 1 + spinFlipDiffBound hQ hl t := rfl

/-- Nonnegativity of `spinFlipDiffBound` when `spinFlipEpsMax S t < 1`. -/
theorem spinFlipDiffBound_nonneg [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {t : ℝ} (ht : spinFlipEpsMax S t < 1) :
    0 ≤ spinFlipDiffBound hQ hl t := by
  have heps : 0 < spinFlipEpsMax S t := spinFlipEpsMax_pos t
  have h1 : 0 < 1 - spinFlipEpsMax S t := sub_pos.mpr ht
  have hc₁ : 0 < adaptedL1LowerConst hQ hl := adaptedL1LowerConst_pos hQ hl
  have hc₂ : 0 < adaptedL1UpperConst Q l := adaptedL1UpperConst_pos Q l
  rw [spinFlipDiffBound]
  positivity

/-- Lower bound `1 ≤ spinFlipLipFactor hQ hl t` when `spinFlipEpsMax S t < 1`. -/
theorem one_le_spinFlipLipFactor [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {t : ℝ} (ht : spinFlipEpsMax S t < 1) :
    1 ≤ spinFlipLipFactor hQ hl t := by
  linarith [spinFlipDiffBound_nonneg hQ hl ht, spinFlipLipFactor_def hQ hl t]

/-- Convergence `spinFlipDiffBound hQ hl t → 0` as `t → ∞`. -/
theorem tendsto_spinFlipDiffBound_atTop_zero [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S) :
    Tendsto (spinFlipDiffBound hQ hl) atTop (𝓝 0) := by
  have heps := tendsto_spinFlipEpsMax_atTop_zero (S := S)
  have hden : Tendsto (fun t ↦ 1 - spinFlipEpsMax S t) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub heps
    rw [sub_zero] at h
    exact h.congr fun _ ↦ rfl
  have ht1 := (heps.const_mul 2).div hden one_ne_zero
  rw [mul_zero, zero_div] at ht1
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add heps).mul heps
  rw [add_zero, mul_zero] at hnum
  have hsq := hden.pow 2
  rw [one_pow] at hsq
  have ht2 := hnum.div hsq one_ne_zero
  rw [zero_div] at ht2
  have htot := (ht1.add ht2).const_mul (adaptedL1UpperConst Q l / adaptedL1LowerConst hQ hl)
  rw [add_zero, mul_zero] at htot
  exact htot.congr fun _ ↦ rfl

/-- Convergence `spinFlipLipFactor hQ hl t → 1` as `t → ∞` uniformly in `k : S`. -/
theorem tendsto_spinFlipLipFactor_atTop_one [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S) :
    Tendsto (spinFlipLipFactor hQ hl) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_spinFlipDiffBound_atTop_zero hQ hl)
  rw [add_zero] at h
  exact h.congr fun _ ↦ rfl

/-- Pointwise identity-perturbation bound
`‖DH_t^{[k]}(v) h - h‖_l ≤ spinFlipDiffBound hQ hl t * ‖h‖_l` on `simplex S`. -/
theorem adaptedNorm_spinFlipFieldMapDiff_sub_self_le [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    {t : ℝ} (ht : spinFlipEpsMax S t < 1) (k : S) {v : S → ℝ} (hv : v ∈ simplex S)
    (h : simplexTangent S) :
    adaptedNorm Q l ((spinFlipFieldMapDiff S t k v h).1 - h.1) ≤
      spinFlipDiffBound hQ hl t * adaptedNorm Q l h.1 := by
  set εm : ℝ := spinFlipEpsMax S t
  set D : ℝ := 1 + ∑ j, spinFlipEps S t k j * v j
  have hεm_pos : 0 < εm := spinFlipEpsMax_pos t
  have h1m_pos : 0 < 1 - εm := sub_pos.mpr ht
  have hD_ge : 1 - εm ≤ D := one_sub_spinFlipEpsMax_le t k hv
  have hD_pos : 0 < D := h1m_pos.trans_le hD_ge
  let term₁ : S → ℝ := fun i ↦
    (spinFlipEps S t k i * h.1 i - (∑ j, spinFlipEps S t k j * v j) * h.1 i) / D
  let term₂ : S → ℝ := fun i ↦
    (((1 + spinFlipEps S t k i) * v i) / D ^ 2) * (∑ j, spinFlipEps S t k j * h.1 j)
  have hdecomp : (spinFlipFieldMapDiff S t k v h).1 - h.1 = term₁ - term₂ := by
    ext i
    simp only [Pi.sub_apply, spinFlipFieldMapDiff_apply t k (sum_eq_one_of_mem_simplex hv) hD_pos,
      term₁, term₂]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hD_def : 1 + ∑ j, spinFlipEps S t k j * v j = D := rfl
    rw [hD_def]; field_simp [hD_ne]; ring
  have hc₁_pos : 0 < adaptedL1LowerConst hQ hl := adaptedL1LowerConst_pos hQ hl
  have hl1_h : l1Norm h.1 ≤ (1 / adaptedL1LowerConst hQ hl) * adaptedNorm Q l h.1 := by
    rw [one_div_mul_eq_div, le_div_iff₀' hc₁_pos]
    exact adaptedL1LowerConst_mul_l1Norm_le hQ hl h.2
  have hterm₁_l1 : l1Norm term₁ ≤
      (1 / adaptedL1LowerConst hQ hl) * (2 * εm / (1 - εm)) * adaptedNorm Q l h.1 := by
    have hpull : term₁ = D⁻¹ • fun i ↦
        spinFlipEps S t k i * h.1 i - (∑ j, spinFlipEps S t k j * v j) * h.1 i := by
      ext i; simp [term₁, div_eq_inv_mul]
    have hnum_le : l1Norm (fun i ↦
        spinFlipEps S t k i * h.1 i - (∑ j, spinFlipEps S t k j * v j) * h.1 i) ≤
        (1 / adaptedL1LowerConst hQ hl) * (2 * εm) * adaptedNorm Q l h.1 := by
      have ha := l1Norm_spinFlipEps_mul_le_adaptedNorm hQ hl t k h.2
      have hb : l1Norm (fun i ↦ (∑ j, spinFlipEps S t k j * v j) * h.1 i) ≤
          (1 / adaptedL1LowerConst hQ hl) * εm * adaptedNorm Q l h.1 := by
        change l1Norm ((∑ j, spinFlipEps S t k j * v j) • h.1) ≤ _
        rw [l1Norm_smul]
        exact (mul_le_mul (abs_sum_spinFlipEps_mul_le_of_mem_simplex t k hv) hl1_h
          (l1Norm_nonneg h.1) hεm_pos.le).trans_eq (by ring)
      exact (l1Norm_sub_le _ _).trans (by dsimp [εm]; linarith)
    rw [hpull, l1Norm_smul, abs_of_pos (inv_pos.mpr hD_pos)]
    exact (mul_le_mul (inv_anti₀ h1m_pos hD_ge) hnum_le (l1Norm_nonneg _)
      (inv_nonneg.mpr h1m_pos.le)).trans_eq (by ring)
  have hterm₂_l1 : l1Norm term₂ ≤
      (1 / adaptedL1LowerConst hQ hl) * ((1 + εm) * εm / (1 - εm) ^ 2) * adaptedNorm Q l h.1 := by
    have hpull : term₂ = ((∑ j, spinFlipEps S t k j * h.1 j) / D ^ 2) •
        fun i ↦ (1 + spinFlipEps S t k i) * v i := by
      ext i; simp only [term₂, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpull, l1Norm_smul, abs_div, abs_of_pos (sq_pos_of_pos hD_pos)]
    have hnum_nonneg : 0 ≤ (1 / adaptedL1LowerConst hQ hl) * εm * adaptedNorm Q l h.1 :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr hc₁_pos.le) hεm_pos.le) (adaptedNorm_nonneg Q l _)
    have hsc : |∑ j, spinFlipEps S t k j * h.1 j| / D ^ 2 ≤
        ((1 / adaptedL1LowerConst hQ hl) * εm * adaptedNorm Q l h.1) / (1 - εm) ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (abs_sum_spinFlipEps_mul_le_adaptedNorm hQ hl t k h.2)
        (inv_anti₀ (sq_pos_of_pos h1m_pos) (pow_le_pow_left₀ h1m_pos.le hD_ge 2))
        (inv_nonneg.mpr (sq_pos_of_pos hD_pos).le) hnum_nonneg
    exact (mul_le_mul hsc (l1Norm_one_add_spinFlipEps_mul_le t k hv) (l1Norm_nonneg _)
      (div_nonneg hnum_nonneg (sq_pos_of_pos h1m_pos).le)).trans_eq (by ring)
  have hl1_tot : l1Norm ((spinFlipFieldMapDiff S t k v h).1 - h.1) ≤
      (1 / adaptedL1LowerConst hQ hl) *
        (2 * εm / (1 - εm) + (1 + εm) * εm / (1 - εm) ^ 2) * adaptedNorm Q l h.1 := by
    rw [hdecomp]
    exact (l1Norm_sub_le term₁ term₂).trans (by linarith)
  exact ((adaptedNorm_le_adaptedL1UpperConst_mul_l1Norm Q l _).trans
    (mul_le_mul_of_nonneg_left hl1_tot (adaptedL1UpperConst_pos Q l).le)).trans_eq
    (by rw [spinFlipDiffBound]; dsimp [εm]; ring)

/-- Operator-norm estimate `‖DH_t^{[k]}(v)‖_l ≤ spinFlipLipFactor hQ hl t` on `simplex S`. -/
theorem adaptedOpNorm_spinFlipFieldMapDiff_le [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    {t : ℝ} (ht : spinFlipEpsMax S t < 1) (k : S) {v : S → ℝ} (hv : v ∈ simplex S) :
    adaptedOpNorm Q l (spinFlipFieldMapDiff S t k v) ≤ spinFlipLipFactor hQ hl t := by
  refine adaptedOpNorm_le_bound hQ hl _
    (zero_le_one.trans (one_le_spinFlipLipFactor hQ hl ht)) fun h ↦ ?_
  have hsplit : (spinFlipFieldMapDiff S t k v h).1 =
      h.1 + ((spinFlipFieldMapDiff S t k v h).1 - h.1) := by abel
  rw [hsplit]
  exact ((adaptedNorm_add_le Q l _ _).trans (add_le_add le_rfl
    (adaptedNorm_spinFlipFieldMapDiff_sub_self_le hQ hl ht k hv h))).trans_eq
    (by rw [spinFlipLipFactor_def]; ring)

/-- Mean-value Lipschitz estimate `‖H_t^{[k]}(v) - H_t^{[k]}(w)‖_l ≤ ρ_t * ‖v - w‖_l` on
`simplex S` whenever `spinFlipEpsMax S t < 1`. -/
theorem adaptedNorm_spinFlipFieldMap_sub_le [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S)
    {t : ℝ} (ht : spinFlipEpsMax S t < 1) (k : S)
    {v w : S → ℝ} (hv : v ∈ simplex S) (hw : w ∈ simplex S) :
    adaptedNorm Q l (spinFlipFieldMap S t k v - spinFlipFieldMap S t k w) ≤
      spinFlipLipFactor hQ hl t * adaptedNorm Q l (v - w) := by
  let E_l : (S → ℝ) →L[ℝ] EuclideanSpace ℝ S := (adaptedEmbed Q l).toContinuousLinearMap
  let seg : ℝ → S → ℝ := fun s ↦ w + s • (v - w)
  let φ : ℝ → EuclideanSpace ℝ S := fun s ↦ E_l (spinFlipFieldMap S t k (seg s))
  let u : simplexTangent S := ⟨v - w, sub_mem_simplexTangent hv hw⟩
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ simplex S := fun s hs ↦ by
    have hconv := convex_simplex S hw hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have heq : (1 - s) • w + s • v = seg s := by
      ext i; simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rwa [heq] at hconv
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (E_l (spinFlipFieldMapDiff S t k (seg s) u).1) (Set.Icc 0 1) s := by
    intro s hs
    have hmem := hseg_mem s hs
    have hD_pos := one_add_sum_spinFlipEps_mul_pos ht k hmem
    have hZ_ne : ∑ j, spinFlipProb S t j k * seg s j ≠ 0 := fun h0 ↦
      hD_pos.ne' (by rw [one_add_sum_spinFlipEps_mul k hmem, h0, mul_zero])
    have hseg_d : HasDerivAt seg (v - w) s := by
      have h1 := ((hasDerivAt_id s).smul_const (v - w)).const_add w; rwa [one_smul] at h1
    have hf := hasFDerivAt_spinFlipFieldMap t k hZ_ne
    exact ((E_l.hasFDerivAt.comp (seg s)
      hf.differentiableAt.hasFDerivAt).comp_hasDerivAt s hseg_d).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖E_l (spinFlipFieldMapDiff S t k (seg s) u).1‖ ≤
        spinFlipLipFactor hQ hl t * adaptedNorm Q l (v - w) := fun s hs ↦
    (adaptedNorm_apply_le_adaptedOpNorm hQ hl _ u).trans
      (mul_le_mul_of_nonneg_right
        (adaptedOpNorm_spinFlipFieldMapDiff_le hQ hl ht k (hseg_mem s ⟨hs.1, hs.2.le⟩))
        (adaptedNorm_nonneg Q l _))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have h0 : seg 0 = w := by simp [seg]
  have h1 : seg 1 = v := by ext i; simp [seg]
  have hnorm_eq : ‖φ 1 - φ 0‖ =
      adaptedNorm Q l (spinFlipFieldMap S t k v - spinFlipFieldMap S t k w) := by
    simp only [φ, h0, h1, ← map_sub]; rfl
  rwa [← hnorm_eq]

end FieldMapDifferentialBody

/-! ### 3. Long-Time `d`-Tree Contraction on `U_r` -/

section LongTimeContraction

variable {S : Type*} [Fintype S]

/-- Lift of `timeDepInhomRecursion Q t k` to `AdaptedSimplex hQ hl` for `t ≥ 0`. -/
noncomputable def adaptedTimeDepInhomRecursion [Nontrivial S] {Q : S → S → ℝ} {l : S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S) {d : ℕ}
    {t : ℝ} (ht : 0 ≤ t) (k : S) (v : Fin d → AdaptedSimplex hQ hl) :
    AdaptedSimplex hQ hl :=
  ⟨timeDepInhomRecursion Q t k (fun r ↦ (v r).val),
    timeDepInhomRecursion_mem_simplex hQ ht k fun r ↦ (v r).property⟩

@[simp] theorem val_adaptedTimeDepInhomRecursion [Nontrivial S]
    {Q : S → S → ℝ} {l : S → ℝ} (hQ : ∀ a b, 0 < Q a b) (hl : l ∈ simplexRelInterior S)
    {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (k : S) (v : Fin d → AdaptedSimplex hQ hl) :
    (adaptedTimeDepInhomRecursion hQ hl ht k v).val =
      timeDepInhomRecursion Q t k (fun r ↦ (v r).val) := rfl

/-- Long-time `d`-tree contraction on `adaptedBall`: for `1 ≤ d`, `[Nontrivial S]`, a positive
symmetric transfer operator `Q`, an `f`-stable fixed point `l ∈ simplex S` of `homRecursion Q d`,
and `lamG ∈ (homSpectralRadius Q d l, 1)`, there exist `r₀ > 0` and `tStar ≥ 0` such that for every
`r ∈ (0, r₀)`, `adaptedInhomRecursion` preserves `adaptedBall hQ.pos hl_ri r` and contracts by
`lamG`, and for every `t ≥ tStar` and `k : S`, `adaptedTimeDepInhomRecursion` is a `d`-tree
contraction on `adaptedBall hQ.pos hl_ri r` with contraction constant `lamG`. -/
theorem exists_thresholds_isTreeContractionOnWith_adaptedTimeDep
    [Nontrivial S] {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {d : ℕ} (hd : 1 ≤ d)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) {lamG : ℝ}
    (hlamG : lamG ∈ Set.Ioo (homSpectralRadius Q d l) 1) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
    ∃ r₀ > 0, ∃ (tStar : ℝ) (htStar : 0 ≤ tStar), ∀ r ∈ Set.Ioo 0 r₀,
      IsTreeContractionOnWith d (adaptedBall hQ.pos hl_ri r) lamG
        (adaptedInhomRecursion hQ.pos hl_ri) ∧
      (∀ v : Fin d → AdaptedSimplex hQ.pos hl_ri,
        (∀ m, v m ∈ adaptedBall hQ.pos hl_ri r) →
          adaptedInhomRecursion hQ.pos hl_ri v ∈ adaptedBall hQ.pos hl_ri r) ∧
      ∀ (t : ℝ) (ht : tStar ≤ t) (k : S),
        IsTreeContractionOnWith d (adaptedBall hQ.pos hl_ri r) lamG
          (adaptedTimeDepInhomRecursion hQ.pos hl_ri (htStar.trans ht) k) := by
  intro hl_ri
  have hlam0 : 0 ≤ homSpectralRadius Q d l := homSpectralRadius_nonneg Q d l
  set lamF : ℝ := (homSpectralRadius Q d l + lamG) / 2
  have hlamF_pos : 0 < lamF := half_pos (add_pos_of_nonneg_of_pos hlam0 (hlam0.trans_lt hlamG.1))
  have hlam_lt_F : homSpectralRadius Q d l < lamF := left_lt_add_div_two.mpr hlamG.1
  have hlamF_lt_G : lamF < lamG := add_div_two_lt_right.mpr hlamG.1
  have hlamF_mem : lamF ∈ Set.Ioo (homSpectralRadius Q d l) 1 :=
    ⟨hlam_lt_F, hlamF_lt_G.trans hlamG.2⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    exists_radius_isTreeContractionOnWith_adaptedInhomRecursion hQ hd hl hl_fp hl_stab hlamF_mem
  have h1_lt_κ : 1 < lamG / lamF := (one_lt_div hlamF_pos).mpr hlamF_lt_G
  have hev : ∀ᶠ t in atTop,
      spinFlipEpsMax S t < 1 ∧ spinFlipLipFactor hQ.pos hl_ri t ≤ lamG / lamF :=
    ((tendsto_spinFlipEpsMax_atTop_zero (S := S)).eventually (gt_mem_nhds zero_lt_one)).and
      ((tendsto_spinFlipLipFactor_atTop_one hQ.pos hl_ri).eventually (ge_mem_nhds h1_lt_κ))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
  refine ⟨r₀, hr₀_pos, max t₀ 0, le_max_right _ _, fun r hr ↦ ?_⟩
  obtain ⟨hF_contr, hF_inv⟩ := hr₀ r hr
  refine ⟨hF_contr.mono hlamF_lt_G.le hlamG.2, hF_inv, fun t ht k ↦ ?_⟩
  obtain ⟨ht_eps, ht_lip⟩ := ht₀ t ((le_max_left _ _).trans ht)
  refine ⟨(hlamF_pos.trans hlamF_lt_G).le, hlamG.2, fun x y hx hy ↦ ?_⟩
  have hF_dist : adaptedNorm Q l
      ((adaptedInhomRecursion hQ.pos hl_ri x).val - (adaptedInhomRecursion hQ.pos hl_ri y).val) ≤
      lamF * maxTupleDist x y := by
    rw [← AdaptedSimplex.dist_eq]
    exact hF_contr.dist_le hx hy
  have hG_lip := adaptedNorm_spinFlipFieldMap_sub_le hQ.pos hl_ri ht_eps k
    (adaptedInhomRecursion hQ.pos hl_ri x).property
    (adaptedInhomRecursion hQ.pos hl_ri y).property
  have hGx : (adaptedTimeDepInhomRecursion hQ.pos hl_ri ((le_max_right t₀ 0).trans ht) k x).val =
      spinFlipFieldMap S t k (adaptedInhomRecursion hQ.pos hl_ri x).val := by
    ext i; rw [val_adaptedTimeDepInhomRecursion, timeDepInhomRecursion_apply,
      val_adaptedInhomRecursion]
  have hGy : (adaptedTimeDepInhomRecursion hQ.pos hl_ri ((le_max_right t₀ 0).trans ht) k y).val =
      spinFlipFieldMap S t k (adaptedInhomRecursion hQ.pos hl_ri y).val := by
    ext i; rw [val_adaptedTimeDepInhomRecursion, timeDepInhomRecursion_apply,
      val_adaptedInhomRecursion]
  rw [AdaptedSimplex.dist_eq, hGx, hGy]
  exact (hG_lip.trans (mul_le_mul ht_lip hF_dist (adaptedNorm_nonneg Q l _)
    (zero_le_one.trans h1_lt_κ.le))).trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ lamG hlamF_pos.ne'])

end LongTimeContraction

/-! ### 4. Drift Estimate, Ball Invariance, and Long-Time Contraction -/

section BallInvarianceAndMainProposition

variable {S : Type*} [Fintype S]

/-- Coordinatewise drift representation
`H_t^{[k]}(v)_i - v_i = (ε_{t,i}^{[k]} v_i - ⟨ε_t^{[k]}, v⟩ v_i) / (1 + ⟨ε_t^{[k]}, v⟩)`
for `v ∈ simplex S` when `1 + ⟨ε_t^{[k]}, v⟩ ≠ 0`. -/
theorem spinFlipFieldMap_sub_self_apply (t : ℝ) (k : S) {v : S → ℝ}
    (hv : v ∈ simplex S) (hden : 1 + ∑ j, spinFlipEps S t k j * v j ≠ 0) (i : S) :
    spinFlipFieldMap S t k v i - v i =
      (spinFlipEps S t k i * v i - (∑ j, spinFlipEps S t k j * v j) * v i) /
        (1 + ∑ j, spinFlipEps S t k j * v j) := by
  rw [spinFlipFieldMap_eq_eps_div t k hv i]
  field_simp [hden]; ring

/-- Norm drift representation
`‖H_t^{[k]}(v) - v‖_l = ‖E_t^{[k]} v - ⟨ε_t^{[k]}, v⟩ v‖_l / (1 + ⟨ε_t^{[k]}, v⟩)`
on `simplex S` whenever `spinFlipEpsMax S t < 1`. -/
theorem adaptedNorm_spinFlipFieldMap_sub_self_eq [Nontrivial S] (Q : S → S → ℝ) (l : S → ℝ)
    {t : ℝ} (ht : spinFlipEpsMax S t < 1) (k : S) {v : S → ℝ} (hv : v ∈ simplex S) :
    adaptedNorm Q l (spinFlipFieldMap S t k v - v) =
      adaptedNorm Q l
        (fun i ↦ spinFlipEps S t k i * v i - (∑ j, spinFlipEps S t k j * v j) * v i) /
        (1 + ∑ j, spinFlipEps S t k j * v j) := by
  have hD_pos := one_add_sum_spinFlipEps_mul_pos ht k hv
  have heq : spinFlipFieldMap S t k v - v =
      (1 + ∑ j, spinFlipEps S t k j * v j)⁻¹ •
        fun i ↦ spinFlipEps S t k i * v i - (∑ j, spinFlipEps S t k j * v j) * v i := by
    ext i
    rw [Pi.sub_apply, spinFlipFieldMap_sub_self_apply t k hv hD_pos.ne' i, Pi.smul_apply,
      smul_eq_mul, div_eq_inv_mul]
  rw [heq, adaptedNorm_smul, abs_of_pos (inv_pos.mpr hD_pos), inv_mul_eq_div]

/-- Uniform simplex drift estimate: for `v ∈ simplex S` and `spinFlipEpsMax S t < 1`,
`‖H_t^{[k]}(v) - v‖_l ≤ c₂ * (2 * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t))`. -/
theorem adaptedNorm_spinFlipFieldMap_sub_self_le [Nontrivial S] (Q : S → S → ℝ) (l : S → ℝ)
    {t : ℝ} (ht : spinFlipEpsMax S t < 1) (k : S) {v : S → ℝ} (hv : v ∈ simplex S) :
    adaptedNorm Q l (spinFlipFieldMap S t k v - v) ≤
      adaptedL1UpperConst Q l * (2 * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t)) := by
  set εm : ℝ := spinFlipEpsMax S t
  set D : ℝ := 1 + ∑ j, spinFlipEps S t k j * v j
  have hεm_pos : 0 < εm := spinFlipEpsMax_pos t
  have h1m_pos : 0 < 1 - εm := sub_pos.mpr ht
  have hD_ge : 1 - εm ≤ D := one_sub_spinFlipEpsMax_le t k hv
  have hD_pos : 0 < D := h1m_pos.trans_le hD_ge
  let num : S → ℝ := fun i ↦ spinFlipEps S t k i * v i - (∑ j, spinFlipEps S t k j * v j) * v i
  have hl1_num : l1Norm num ≤ 2 * εm := by
    have ha : l1Norm (fun i ↦ spinFlipEps S t k i * v i) ≤ εm := by
      simpa [l1Norm_eq_one_of_mem_simplex hv, εm] using l1Norm_spinFlipEps_mul_le t k v
    have hb : l1Norm (fun i ↦ (∑ j, spinFlipEps S t k j * v j) * v i) ≤ εm := by
      change l1Norm ((∑ j, spinFlipEps S t k j * v j) • v) ≤ εm
      rw [l1Norm_smul, l1Norm_eq_one_of_mem_simplex hv, mul_one]
      exact abs_sum_spinFlipEps_mul_le_of_mem_simplex t k hv
    exact (l1Norm_sub_le _ _).trans (by linarith)
  have hnum_norm : adaptedNorm Q l num ≤ adaptedL1UpperConst Q l * (2 * εm) :=
    (adaptedNorm_le_adaptedL1UpperConst_mul_l1Norm Q l num).trans
      (mul_le_mul_of_nonneg_left hl1_num (adaptedL1UpperConst_pos Q l).le)
  rw [adaptedNorm_spinFlipFieldMap_sub_self_eq Q l ht k hv, div_eq_mul_inv]
  exact (mul_le_mul hnum_norm (inv_anti₀ h1m_pos hD_ge) (inv_nonneg.mpr hD_pos.le)
    (mul_nonneg (adaptedL1UpperConst_pos Q l).le (by linarith))).trans_eq (by dsimp [εm]; ring)

/-- Fixed-point drift bound: at a fixed point `homRecursion Q d l = l`,
`‖G_t^{[k]}(l, …, l) - l‖_l ≤ c₂ * (2 * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t))`. -/
theorem adaptedNorm_timeDepInhomRecursion_const_sub_le [Nontrivial S] {Q : S → S → ℝ}
    {d : ℕ} {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {t : ℝ} (ht : spinFlipEpsMax S t < 1) (k : S) :
    adaptedNorm Q l (timeDepInhomRecursion Q (d := d) t k (fun _ : Fin d ↦ l) - l) ≤
      adaptedL1UpperConst Q l * (2 * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t)) := by
  have heq : timeDepInhomRecursion Q (d := d) t k (fun _ : Fin d ↦ l) =
      spinFlipFieldMap S t k l := by
    ext i; rw [timeDepInhomRecursion_apply, inhomRecursion_const, hl_fp]
  rw [heq]
  exact adaptedNorm_spinFlipFieldMap_sub_self_le Q l ht k hl

/-- Uniform ball invariance at large times: given `1 ≤ d`, `lamG ∈ (0, 1)`, `r > 0`, and
`tStar ≥ 0` such that every `adaptedTimeDepInhomRecursion` (`t ≥ tStar`, `k : S`) contracts on
`adaptedBall hQ.pos hl_ri r` with constant `lamG`, there exists `tR ≥ tStar` such that for all
`t ≥ tR` and all `k : S`, `adaptedTimeDepInhomRecursion` maps `(adaptedBall hQ.pos hl_ri r)^d` into
`adaptedBall hQ.pos hl_ri r`. -/
theorem exists_time_mapsTo_adaptedBall_adaptedTimeDep
    [Nontrivial S] {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {d : ℕ} (hd : 1 ≤ d)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {lamG : ℝ} (hlamG_pos : 0 < lamG) (hlamG_lt : lamG < 1)
    {r : ℝ} (hr_pos : 0 < r) {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hcontr : ∀ (t : ℝ) (ht : tStar ≤ t) (k : S),
      IsTreeContractionOnWith d
        (adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp) r) lamG
        (adaptedTimeDepInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp) (htStar.trans ht) k)) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
    ∃ (tR : ℝ) (htR : tStar ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t) (k : S)
      (v : Fin d → AdaptedSimplex hQ.pos hl_ri),
      (∀ m, v m ∈ adaptedBall hQ.pos hl_ri r) →
        adaptedTimeDepInhomRecursion hQ.pos hl_ri (htStar.trans (htR.trans ht)) k v ∈
          adaptedBall hQ.pos hl_ri r := by
  intro hl_ri
  have hmargin : 0 < (1 - lamG) * r := mul_pos (sub_pos.mpr hlamG_lt) hr_pos
  have heps := tendsto_spinFlipEpsMax_atTop_zero (S := S)
  have hdrift_tend : Tendsto
      (fun t ↦ adaptedL1UpperConst Q l * (2 * spinFlipEpsMax S t / (1 - spinFlipEpsMax S t)))
      atTop (𝓝 0) := by
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub heps
    rw [sub_zero] at hden
    have hdiv := ((heps.const_mul 2).div hden one_ne_zero).const_mul (adaptedL1UpperConst Q l)
    rw [mul_zero, zero_div, mul_zero] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((heps.eventually (gt_mem_nhds zero_lt_one)).and
      (hdrift_tend.eventually (ge_mem_nhds hmargin)))
  let tR : ℝ := max tStar t₁
  have htR : tStar ≤ tR := le_max_left _ _
  refine ⟨tR, htR, fun t ht k v hv ↦ ?_⟩
  obtain ⟨ht_eps, ht_drift⟩ := ht₁ t ((le_max_right _ _).trans ht)
  let base := AdaptedSimplex.basepoint hQ.pos hl_ri
  let lVec : Fin d → AdaptedSimplex hQ.pos hl_ri := fun _ ↦ base
  have hlVec_mem : ∀ m, lVec m ∈ adaptedBall hQ.pos hl_ri r :=
    fun _ ↦ by simp [lVec, base, adaptedBall_def, Metric.mem_ball, hr_pos]
  let Gt := adaptedTimeDepInhomRecursion (d := d) hQ.pos hl_ri (htStar.trans (htR.trans ht)) k
  have h1 : dist (Gt v) (Gt lVec) ≤ lamG * maxTupleDist v lVec :=
    (hcontr t (htR.trans ht) k).dist_le hv hlVec_mem
  have h2 : dist (Gt lVec) base ≤ (1 - lamG) * r := by
    rw [AdaptedSimplex.dist_eq]
    exact (adaptedNorm_timeDepInhomRecursion_const_sub_le hl hl_fp ht_eps k).trans ht_drift
  have hmax_lt : maxTupleDist v lVec < r := by
    rw [maxTupleDist_eq_sup'_of_pos hd, Finset.sup'_lt_iff]; exact fun m _ ↦ hv m
  rw [adaptedBall_def, Metric.mem_ball]
  exact ((dist_triangle (Gt v) (Gt lVec) base).trans (add_le_add h1 h2)).trans_lt
    ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hmax_lt hlamG_pos) le_rfl).trans_eq (by ring))

/-- Simultaneous long-time `d`-tree contraction and ball invariance: for `1 ≤ d`, `[Nontrivial S]`,
a positive symmetric transfer operator `Q`, an `f`-stable fixed point `l ∈ simplex S` of
`homRecursion Q d`, and `lamG ∈ (homSpectralRadius Q d l, 1)`, there exists `r₀ > 0` such that for
every `r ∈ (0, r₀)`, `adaptedInhomRecursion` contracts by `lamG` and preserves
`adaptedBall hQ.pos hl_ri r`, and there exists `tR ≥ 0` such that for all `t ≥ tR` and all `k : S`,
`adaptedTimeDepInhomRecursion` is a `d`-tree contraction on `adaptedBall hQ.pos hl_ri r` with
contraction constant `lamG` and maps `(adaptedBall hQ.pos hl_ri r)^d` into
`adaptedBall hQ.pos hl_ri r`. -/
theorem exists_radius_time_isTreeContractionOnWith_adaptedTimeDep
    [Nontrivial S] {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {d : ℕ} (hd : 1 ≤ d)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) {lamG : ℝ}
    (hlamG : lamG ∈ Set.Ioo (homSpectralRadius Q d l) 1) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      IsTreeContractionOnWith d (adaptedBall hQ.pos hl_ri r) lamG
        (adaptedInhomRecursion hQ.pos hl_ri) ∧
      (∀ v : Fin d → AdaptedSimplex hQ.pos hl_ri,
        (∀ m, v m ∈ adaptedBall hQ.pos hl_ri r) →
          adaptedInhomRecursion hQ.pos hl_ri v ∈ adaptedBall hQ.pos hl_ri r) ∧
      ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t) (k : S),
        IsTreeContractionOnWith d (adaptedBall hQ.pos hl_ri r) lamG
          (adaptedTimeDepInhomRecursion hQ.pos hl_ri (htR.trans ht) k) ∧
        ∀ v : Fin d → AdaptedSimplex hQ.pos hl_ri,
          (∀ m, v m ∈ adaptedBall hQ.pos hl_ri r) →
            adaptedTimeDepInhomRecursion hQ.pos hl_ri (htR.trans ht) k v ∈
              adaptedBall hQ.pos hl_ri r := by
  intro hl_ri
  have hlamG_pos : 0 < lamG := (homSpectralRadius_nonneg Q d l).trans_lt hlamG.1
  obtain ⟨r₀, hr₀_pos, tStar, htStar, hr₀⟩ :=
    exists_thresholds_isTreeContractionOnWith_adaptedTimeDep
      hQ hd hl hl_fp hl_stab hlamG
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  obtain ⟨hF_contr, hF_inv, hG_contr⟩ := hr₀ r hr
  obtain ⟨tR, htR_ge, hG_inv⟩ :=
    exists_time_mapsTo_adaptedBall_adaptedTimeDep
      hQ hd hl hl_fp hlamG_pos hlamG.2 hr.1 htStar hG_contr
  exact ⟨hF_contr, hF_inv, tR, htStar.trans htR_ge, fun t ht k ↦
    ⟨hG_contr t (htR_ge.trans ht) k, hG_inv t ht k⟩⟩

/-- Coordinatewise `adaptedSimplexBall Q l r` form of simultaneous long-time `d`-tree contraction
and ball invariance directly on `S → ℝ` for `inhomRecursion Q` and `timeDepInhomRecursion Q t k`. -/
theorem exists_radius_time_contraction_adaptedSimplexBall
    [Nontrivial S] {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {d : ℕ} (hd : 1 ≤ d)
    {l : S → ℝ} (hl : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) {lamG : ℝ}
    (hlamG : lamG ∈ Set.Ioo (homSpectralRadius Q d l) 1) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      (∀ v : Fin d → S → ℝ, (∀ m, v m ∈ adaptedSimplexBall Q l r) →
        inhomRecursion Q v ∈ adaptedSimplexBall Q l r) ∧
      (∀ v w : Fin d → S → ℝ, (∀ m, v m ∈ adaptedSimplexBall Q l r) →
        (∀ m, w m ∈ adaptedSimplexBall Q l r) →
        adaptedNorm Q l (inhomRecursion Q v - inhomRecursion Q w) ≤
          lamG * univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun m ↦ adaptedNorm Q l (v m - w m))) ∧
      ∃ tR : ℝ, 0 ≤ tR ∧ ∀ t ≥ tR, ∀ k : S,
        (∀ v : Fin d → S → ℝ, (∀ m, v m ∈ adaptedSimplexBall Q l r) →
          timeDepInhomRecursion Q t k v ∈ adaptedSimplexBall Q l r) ∧
        ∀ v w : Fin d → S → ℝ, (∀ m, v m ∈ adaptedSimplexBall Q l r) →
          (∀ m, w m ∈ adaptedSimplexBall Q l r) →
          adaptedNorm Q l (timeDepInhomRecursion Q t k v - timeDepInhomRecursion Q t k w) ≤
            lamG * univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
              (fun m ↦ adaptedNorm Q l (v m - w m)) := by
  let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl hl_fp
  obtain ⟨r₀, hr₀_pos, hprop⟩ :=
    exists_radius_time_isTreeContractionOnWith_adaptedTimeDep
      hQ hd hl hl_fp hl_stab hlamG
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  obtain ⟨hF_contr, hF_inv, tR, htR, hG⟩ := hprop r hr
  let liftVec : ∀ (v : Fin d → S → ℝ), (∀ m, v m ∈ adaptedSimplexBall Q l r) →
      Fin d → AdaptedSimplex hQ.pos hl_ri := fun v hv m ↦ ⟨v m, (hv m).1⟩
  have hlift_mem : ∀ (v : Fin d → S → ℝ) (hv : ∀ m, v m ∈ adaptedSimplexBall Q l r) (m : Fin d),
      liftVec v hv m ∈ adaptedBall hQ.pos hl_ri r :=
    fun v hv m ↦ mem_adaptedBall_iff.mpr (hv m)
  refine ⟨fun v hv ↦ mem_adaptedBall_iff.mp (hF_inv (liftVec v hv) (hlift_mem v hv)),
    fun v w hv hw ↦ ?_, tR, htR, fun t ht k ↦ ⟨fun v hv ↦
      mem_adaptedBall_iff.mp ((hG t ht k).2 (liftVec v hv) (hlift_mem v hv)),
      fun v w hv hw ↦ ?_⟩⟩
  · have hc := hF_contr.dist_le (hlift_mem v hv) (hlift_mem w hw)
    rw [AdaptedSimplex.dist_eq, maxTupleDist_eq_sup'_of_pos hd] at hc
    simpa only [val_adaptedInhomRecursion, AdaptedSimplex.dist_eq, liftVec] using hc
  · have hc := (hG t ht k).1.dist_le (hlift_mem v hv) (hlift_mem w hw)
    rw [AdaptedSimplex.dist_eq, maxTupleDist_eq_sup'_of_pos hd] at hc
    simpa only [val_adaptedTimeDepInhomRecursion, AdaptedSimplex.dist_eq, liftVec] using hc

end BallInvarianceAndMainProposition

/-! ### 5. Concrete Non-Vacuity Instantiation on the Ferromagnetic Ising Fixed Point -/

section IsingNonVacuity

/-- Concrete non-vacuity check of long-time ball invariance on the binary ferromagnetic Ising fixed
point (`S = Fin 2`, `d = 2`, `homSpectralRadius = 2 / 3`, `lamG = 5 / 6 ∈ (2 / 3, 1)`). -/
theorem exists_isingBenchmark_timeDepContraction :
    ∃ r > 0, ∃ tR : ℝ, 0 ≤ tR ∧ ∀ t ≥ tR, ∀ k : Fin 2,
      ∀ v : Fin 2 → Fin 2 → ℝ,
        (∀ m, v m ∈ adaptedSimplexBall isingBenchmarkTransfer isingBenchmarkLaw r) →
          timeDepInhomRecursion isingBenchmarkTransfer t k v ∈
            adaptedSimplexBall isingBenchmarkTransfer isingBenchmarkLaw r := by
  obtain ⟨hQ, hl, hl_fp, hrad, hstab⟩ := homSpectralRadius_isingBenchmark
  have hlamG : (5 / 6 : ℝ) ∈ Set.Ioo
      (homSpectralRadius isingBenchmarkTransfer 2 isingBenchmarkLaw) 1 := by
    rw [hrad]; constructor <;> norm_num
  obtain ⟨r₀, hr₀_pos, hprop⟩ :=
    exists_radius_time_contraction_adaptedSimplexBall
      hQ (by decide : 1 ≤ 2) hl hl_fp hstab hlamG
  have hr_mem : r₀ / 2 ∈ Set.Ioo 0 r₀ := ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  obtain ⟨_, _, tR, htR, hG⟩ := hprop (r₀ / 2) hr_mem
  exact ⟨r₀ / 2, half_pos hr₀_pos, tR, htR, fun t ht k v hv ↦ (hG t ht k).1 v hv⟩

end IsingNonVacuity

end Papers.arxiv_2608_14802
